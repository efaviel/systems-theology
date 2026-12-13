"""Verify the local TextLogic export and follow a claim through its declared links."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from completion import Coverage, dossier_summary
from interview import interview, summarize
from overlay_replay import Study, check, digest, index, wire

ROOT = Path(__file__).resolve().parents[1]
KERNEL = ROOT.parents[2] / "kernel/conclusions.json"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def grammar_hash():
    names = "Context Interp Json Lexicon LF Read Source Word".split()
    paths = [f"TextLogic/{name}.lean" for name in names]
    return digest("".join(path + "\0" + (ROOT / "lean" / path).read_text(encoding="utf-8") + "\0"
                          for path in paths))


def audit_sources(data, corpus):
    registry = (ROOT / "pipeline/all_ddf_scripture_sources.tsv").read_text(encoding="utf-8")
    check(digest(registry) == corpus["registrySha256"], "source registry digest")
    sources = index([s for s in data["sources"] if s["kind"] == "Scripture"])
    mapped = index(corpus["sources"])
    blocks = index(corpus["blocks"])
    rows = registry.splitlines()[1:]
    check(sources.keys() == mapped.keys() and len(rows) == len(mapped), "Scripture inventory")
    readings, dossiers = defaultdict(set), defaultdict(set)
    for r in data["readings"]:
        readings[r["sourceId"]].add(r["readingId"])
    for item in data["philology"]:
        for key in item["sourceIds"]:
            dossiers[key].add(item["dossierId"])
    used = []
    for number, line in enumerate(rows, 1):
        n, key, passage, parts, omitted, gaps = line.split("\t")
        s, src = mapped[key], sources[key]
        check(int(n) == s["number"] == number and s["sourceTitle"] == src["title"]
              and passage == s["passage"] == src["payload"]["passage"], key + " identity")
        check(set(s["readingIds"]) == readings[key] and set(s["dossiers"]) == dossiers[key],
              key + " reading or dossier links")
        check((omitted, gaps) == tuple(",".join(s[k]) or "-" for k in ("omitted", "gaps")),
              key + " edition gaps")
        check(s["status"] == ("variantOmitted" if s["omitted"] else "mapped"), key + " edition status")
        parts = parts.split(";")
        ids = [f"{number:04d}-{i}" for i in range(1, len(parts) + 1)]
        check(s["blocks"] == ids, key + " block IDs")
        used.extend(ids)
        for part, bid in zip(parts, ids):
            block = blocks[bid]
            book = block["ranges"][0].split()[0]
            ranges = ",".join(r.removeprefix(book + " ") for r in block["ranges"])
            check(part == f"{block['file']}|{book} {ranges}", bid + " ranges")
            check(sum(len(r["skipped"]) for r in block["raw"]) == block["skipped"], bid + " skips")
            for q in block["z3"]:
                check({"sat": "sat", "not-unsat": "sat", "unsat": "unsat"}[q["expect"]] == q["z3"],
                      bid + " recorded solver result")
    check(set(used) == blocks.keys(), "unregistered blocks")
    totals = {name: sum(len(b[k]) for b in blocks.values())
              for name, k in (("sentences", "raw"), ("forced", "forced"), ("steps", "steps"), ("z3", "z3"))}
    totals.update(sources=len(mapped), blocks=len(blocks),
                  models=len({b["modelTheorem"] for b in blocks.values()}),
                  variantOmitted=sum(bool(s["omitted"]) for s in mapped.values()),
                  skipped=sum(b["skipped"] for b in blocks.values()))
    check(totals == corpus["sourceTotals"], "source totals")
    totals["omittedVerseOccurrences"] = sum(len(s["omitted"]) for s in mapped.values())
    totals["forcedFailingAnAlternative"] = sum(any(not c["stands"] for c in f["choices"])
                                              for b in blocks.values() for f in b["forced"])
    return totals


def load_studies(data):
    bridge = data["textlogic_bridge"]
    corpus = bridge["corpus"]
    grammar = grammar_hash()
    check(grammar == bridge["grammarHash"] == corpus["grammarHash"], "grammar digest")
    overlay, agency = bridge["overlay"], corpus["agency"]
    chapter4 = dict(schema=1, catalog=bridge["sourceCatalog"], profiles=overlay["profiles"])
    check(overlay["catalogId"] == chapter4["catalog"]["catalogId"] and
          overlay["catalogHash"] == digest(wire(chapter4["catalog"])) and
          overlay["grammarHash"] == grammar and overlay["schema"] == 1, "chapter 4 metadata")
    check(overlay["invariants"] == [r["id"] for r in overlay["claims"] if r["profileInvariant"]],
          "chapter 4 invariant register")
    pairs = [("ch4", "chapter4_eden_to_emmaus", chapter4, overlay),
             ("ch5", "chapter5_agency_hardening_and_grace", agency["bundle"], agency)]
    dossiers = index(data["philology"], "dossierId")
    reports = index(corpus["dossiers"])
    check(dossiers.keys() == reports.keys() == {p.stem for p in (ROOT / "overlays/dossiers").glob("PHIL.*.json")},
          "dossier inventory")
    sources = index(data["sources"])
    readings = index(data["readings"], "readingId")
    for name, report in reports.items():
        binding = report["bundle"]["catalog"]["binding"]
        dossier = dossiers[name]
        check(binding["dossier"] == dossier and [s["id"] for s in binding["sources"]] == dossier["sourceIds"],
              name + " binding")
        for src in binding["sources"]:
            check(src["sourceDigest"] == digest(wire(sources[src["id"]])), name + " " + src["id"])
        ids = [r["readingId"] for r in dossier["readingVerdicts"] if r["readingId"]]
        check(binding["readings"] == [readings[k] for k in ids], name + " reading records")
        pairs.append((name, "dossiers/" + name, report["bundle"], report))
    for alias, stem, embedded, report in pairs:
        portable = read(ROOT / "overlays" / (stem + ".json"))
        check(portable == embedded and portable["catalog"]["catalogId"] == report.get("id", overlay["catalogId"]),
              stem + " differs from kernel")
        yield alias, Study(portable, report, grammar)


def interpretation_links(data, studies):
    conclusions = index(data["conclusions"])
    sources = index(data["sources"])
    dossiers = index(data["philology"], "dossierId")
    seen = set()
    for link in data["textlogic_bridge"]["provenance"]["interpretationLinks"]:
        key, did, cid = link["claim"], link["dossier"], link["conclusion"]
        matches = [alias for alias in ("ch4", "ch5") if key in studies[alias].claims]
        check(len(matches) == 1 and (key, did, cid) not in seen, "ambiguous or missing link " + key)
        seen.add((key, did, cid))
        co = conclusions[cid]
        check(co["leanDeclaration"] == link["original"], cid + " theorem mismatch")
        check(all(s["sourceId"] in sources for s in co["sourceBindings"]), cid + " unbound source")
        direct = {s["sourceId"] for s in co["sourceBindings"] if s["isDirectEvidence"]}
        shared = direct.intersection(dossiers[did]["sourceIds"])
        yield dict(link, study=matches[0], invariant=studies[matches[0]].results[key]["profileInvariant"],
                   sharedDirectSources=sorted(shared), title=co["title"], boundary=co["boundaryNote"],
                   sourceBindings=co["sourceBindings"])


def audit(data, studies):
    corpus = data["textlogic_bridge"]["corpus"]
    counts, losses = Counter(), []
    for study in studies.values():
        for key, result in study.results.items():
            replay = study.replay(key)
            counts.update(claims=1, comparisons=len(result["profiles"]), invariants=int(result["profileInvariant"]),
                          deletions=len(result["dependencies"]), worlds=replay["worlds"], masks=replay["masks"])
            if replay["intersectionLosses"]:
                losses.append(replay)
    links = list(interpretation_links(data, studies))
    groups = defaultdict(list)
    for row in links:
        kind = "invariant" if row["invariant"] else "conditional"
        kind += "Shared" if row["sharedDirectSources"] else "Unshared"
        groups[kind].append(row["conclusion"])
    return dict(grammar=grammar_hash(), corpus=audit_sources(data, corpus), studies=len(studies),
                replay=dict(counts), intersectionLosses=losses, interpretationLinks=len(links),
                linksByEvidence=dict(groups), interviews=summarize(studies))


def trace(data, studies, alias, key, profile):
    study = studies[alias]
    projection = study.replay(key)
    claim, result = study.claims[key], study.results[key]
    rows = index(result["profiles"], "profile")
    tags = [study.tags[t] for t in result["tagOrder"]]
    sites = {e["site"] for e in claim["evidence"]}
    for tag in tags:
        action, = tag["action"].values()
        sites.update(action[k] for k in ("site", "source", "target", "referent") if k in action)
    links = [r for r in interpretation_links(data, studies) if r["study"] == alias and r["claim"] == key]
    dossiers = {r["dossier"] for r in links}
    if alias not in ("ch4", "ch5"):
        dossiers.add(alias)
    bindings = {did: studies[did].catalog["binding"]["dossier"]["sourceIds"] for did in sorted(dossiers)}
    ids = set().union(*bindings.values())
    corpus = data["textlogic_bridge"]["corpus"]
    records = [s for s in corpus["sources"] if s["id"] in ids]
    blocks = {bid for s in records for bid in s["blocks"]}
    profiles = [rows[profile]] if profile else list(rows.values())
    return dict(projection=projection, claim=claim, witnesses=[study.sites[k] for k in sorted(sites)],
                tags=tags, supports=result["minimalSupports"], cuts=result["minimalHittingSets"],
                deletions=result["dependencies"],
                profiles=[dict(r, selected=study.profiles[r["profile"]]["selected"]) for r in profiles],
                links=links, dossierSources=bindings, scriptureRecords=records,
                blocks=[{k: b[k] for k in ("id", "ranges", "modelTheorem", "skipped", "forced", "steps")}
                        for b in corpus["blocks"] if b["id"] in blocks])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("audit", help="replay every portable experiment and check the source registry")
    follow = commands.add_parser("trace", help="show witnesses, assumptions, worlds and explicit links")
    follow.add_argument("study", help="ch4, ch5 or an exact PHIL.* dossier ID")
    follow.add_argument("claim", help="exact claim ID in that catalog")
    follow.add_argument("--profile", help="restrict displayed worlds to this profile")
    plan = commands.add_parser("interview", help="find optimal fixed and adaptive switch questions")
    plan.add_argument("study", help="ch4, ch5 or an exact PHIL.* dossier ID")
    plan.add_argument("claims", nargs="*", help="one or more claim IDs, defaults to all")
    plan.add_argument("--linked", action="store_true", help="use claims with explicit interpretation links")
    plan.add_argument("--entailment", action="store_true", help="recover only whether each claim follows")
    plan.add_argument("--catalog", action="store_true", help="allow questions outside the target projections")
    plan.add_argument("--allow", nargs="+", help="restrict questions to these in-scope tags")
    complete = commands.add_parser("completion", help="find a minimum supplement covering legal pairs and projections")
    complete.add_argument("study", help="ch4, ch5, an exact PHIL.* ID or dossiers for the entire register")
    complete.add_argument("--entailment", action="store_true", help="use yes/no instead of full verdict pairs")
    complete.add_argument("--details", action="store_true", help="list missing cells and zero-based witness indices")
    align = commands.add_parser("align", help="coordinate pairwise decision tests across all dossiers")
    align.add_argument("--within", action="store_true", help="require pairs only inside each dossier")
    align.add_argument("--separate", action="store_true", help="untie all repeated reading IDs")
    align.add_argument("--row", type=int, help="print the local selections for a zero-based round")
    align.add_argument("--details", action="store_true", help="include the complete design and user map")
    args = parser.parse_args()
    try:
        data = read(KERNEL)
        studies = dict(load_studies(data))
        if args.command == "audit":
            output = audit(data, studies)
        elif args.command == "align":
            from alignment import Alignment
            output = Alignment(studies, data, args.separate).report(args.within, args.row, args.details)
        elif args.command == "completion":
            if args.study == "dossiers":
                check(not args.details, "select one dossier ID for detailed witnesses")
                output = dossier_summary(studies, args.entailment)
            else:
                output = Coverage(studies[args.study], args.entailment).report(args.details)
        elif args.command == "interview":
            study = studies[args.study]
            keys = args.claims or list(study.claims)
            links = [r for r in interpretation_links(data, studies) if r["study"] == args.study]
            if args.linked:
                check(not args.claims, "choose claim IDs or --linked")
                linked = {r["claim"] for r in links}
                keys = [k for k in keys if k in linked]
                check(keys, "no linked chapter claims for this study")
            output = interview(study, keys, binary=args.entailment, catalog=args.catalog, allow=args.allow)
            output["linkedConclusions"] = {k: [r["conclusion"] for r in links if r["claim"] == k]
                                           for k in keys if any(r["claim"] == k for r in links)}
        else:
            output = trace(data, studies, args.study, args.claim, args.profile)
        print(json.dumps(output, indent=2))
    except (OSError, ValueError, KeyError, TypeError, IndexError) as err:
        parser.exit(1, f"TextLogic {args.command} failed ({type(err).__name__}): {err}\n")


if __name__ == "__main__":
    main()
