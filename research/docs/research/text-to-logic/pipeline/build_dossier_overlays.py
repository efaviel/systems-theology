"""Compile Stage 1 evidence and review decisions to portable, typed experiments.

Documentary observations describe the cited record. Choosing a sense, applying
a restriction or invoking an exclusion always costs a named assumption.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess

TL = Path(__file__).resolve().parents[1]
BASE = TL / "overlays/dossiers"
OUT = TL / "out/overlay/dossiers"
EXE = TL / "lean/.lake/build/bin" / ("textlogic.exe" if os.name == "nt" else "textlogic")
KERNEL = TL.parents[2] / "kernel/conclusions.json"


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def wire(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def corpus_sites(registry, used):
    # Locate the first available token of each contiguous block. The complete
    # block, including omissions and chapter boundaries, is bound separately.
    files = {}
    for sid in sorted(used & registry.keys()):
        for part in registry[sid][3].split(";"):
            file, refs = part.split("|")
            ref = refs.split(",")[0].split("-")[0]
            files.setdefault(file, {})[ref] = None
    for file, wanted in files.items():
        with (TL / "corpus" / file).open(encoding="utf8") as f:
            edition = next(f).split("\t")[2]
            for line in f:
                if "\tw\t" not in line:
                    continue
                attrs = dict(x.split("=", 1) for x in line.rstrip().split("\t")[3:] if "=" in x)
                ref = attrs.get("ref", "").split("!")[0]
                if ref in wanted and not wanted[ref] and attrs.get("lemma"):
                    wanted[ref] = (edition, attrs["id"], attrs["lemma"])
        require(all(wanted.values()), f"Unanchored block in {file}")
    return files


def compile_one(p, sources, readings, profiles, traditions, registry, tokens, grammar):
    did = p["dossierId"]
    cat = dict(catalogId=did, grammarHash=grammar, witnesses=[], tags=[], claims=[], licenses=[])
    binding = dict(dossier=p, sources=[], readings=[], traditionEntries=[])
    def witness(site, text, ref, passage=did, edition="DDF.Stage1", wid="document", token=None):
        a = dict(editionId=edition, witnessId=wid, passageId=passage,
                 startToken=token or site, endToken=token or site, sourceHash=digest(text))
        cat["witnesses"].append(dict(id=site, anchor=a, text=text, status="extant", editionRef=ref))
        return dict(site=site, status="extant", contains=[text])

    observations = [witness("phrase", p["originalPhrase"], did + " recorded expression"),
                    witness("basis", p["secondTempleAndManuscriptEvidence"], did + " documentary assessment")]
    locations = set()
    for j, sid in enumerate(p["sourceIds"]):
        src = sources[sid]
        info = dict(id=sid, kind=src["kind"], title=src["title"], sourceDigest=digest(wire(src)),
                    witnesses=src["payload"].get("witnesses", []))
        if sid in registry:
            row = registry[sid]
            info.update(blocks=row[3], variantOmitted=row[4], gaps=row[5])
            for k, part in enumerate(row[3].split(";")):
                file, refs = part.split("|")
                ref = refs.split(",")[0].split("-")[0]
                edition, tok, word = tokens[file][ref]
                if (file, tok) in locations:
                    continue
                locations.add((file, tok))
                observations.append(witness(f"S{j}B{k}", word, f"{sid}, MACULA {edition}, CC BY 4.0",
                                            ref, edition, "MT" if file.startswith("hbo") else "MACULA-Greek", tok))
        else:
            observations.append(witness(f"S{j}", src["title"], sid + " registered title", sid))
        binding["sources"].append(info)
    for t in traditions:
        matches = sorted(set(t["primarySourceIds"]) & set(p["sourceIds"]))
        if matches:
            binding["traditionEntries"].append(dict(id=t["id"], verdict=t["verdictStatus"], sharedSources=matches))

    def claim(i, label, obs, route):
        cat["claims"].append(dict(id=i, label=label, evidence=obs, routes=[route],
                                  controls=["record"] if route else []))
    claim("record", "Documented wording, evidence note and bound source locations", observations, [])
    def tag(i, action, kind, reason, cite, req):
        cat["tags"].append(dict(id=i, action=action, interventionKind=kind, justification=reason,
                                citation=cite, requires=req, conflictsWith=[], revision=1))

    experiments = [("Raw", "Documentary observations only", [])]
    selectable = {}
    exclusions = []
    for i, v in enumerate(p["readingVerdicts"], 1):
        rid = v["readingId"]
        key = rid or f"{did}.local.{i}"
        label, reason = v["readingLabel"], v["grammaticalReason"]
        ref = did + " verdict " + str(i) + ", " + key
        if rid:
            binding["readings"].append(readings[rid])
            ref += ", " + readings[rid]["sourceId"]
        else:
            ref += ", " + ", ".join(p["sourceIds"])
        excluded = v["status"] == "Linguistically Ruled Out"
        constrained = v["status"] == "Linguistically Constrained"
        require(excluded or constrained or v["status"] == "Linguistically Admissible", ref)
        site = f"decision{i}"
        obs = witness(site, p["originalPhrase"] + "\n" + v["status"] + "\n" + label + "\n" + reason, ref)
        claim(f"record{i}", f"Recorded as {v['status']}. {label}", [obs], [])
        required = []
        if constrained or excluded:
            k = ("V" if excluded else "Q") + str(i)
            tag(k, dict(selectWitness=dict(site=site, witnessId="document")), "discourseInterpretation",
                ("Apply the exclusion. " if excluded else "Retain this qualification. ") + reason, ref, [])
            required = [k]
        if excluded:
            action = required[0]
            exclusions.append(action)
            desc = "Apply exclusion of " + label
        else:
            action = f"R{i}"
            desc = ("Test subject to the recorded constraint. " if constrained else "Test reading. ") + label
            # Each decision is an independent review, not an assertion that
            # all alternative meanings of the expression hold simultaneously.
            tag(action, dict(selectSense=dict(site=site, lemmaName=p["originalPhrase"], senseId=key)),
                "lexicalInterpretation", reason, ref, required)
            if rid:
                selectable[rid] = required + [action]
        claim(f"apply{i}", desc, [obs, observations[0]], [action])
        experiments.append((f"Review{i}", desc, required if excluded else required + [action]))
    for profile in profiles:
        selection = exclusions + [a for rid in profile["activeReadings"] for a in selectable.get(rid, [])]
        experiments.append((profile["profileId"], "Local projection of " + profile["profileLabel"], selection))
    cat["binding"] = binding
    h = digest(wire(cat))
    return dict(schema=1, catalog=cat, profiles=[
        dict(id=i, description=s, selected=sel, grammarHash=grammar, catalogHash=h)
        for i, s, sel in experiments])


def documents(inventory=KERNEL):
    d = read(inventory)
    sources = {x["id"]: x for x in d["sources"]}
    readings = {x["readingId"]: x for x in d["readings"]}
    registry = {}
    for line in (TL / "pipeline/all_ddf_scripture_sources.tsv").read_text(encoding="utf8").splitlines():
        if not line.startswith("#"):
            row = line.split("\t")
            registry[row[1]] = row
    require(set(registry) == {s for s in sources if sources[s]["kind"] == "Scripture"}, "Scripture coverage")
    dossiers = d["philology"]
    require(len({p["dossierId"] for p in dossiers}) == len(dossiers) == 178, "Dossier inventory")
    sites = corpus_sites(registry, {sid for p in dossiers for sid in p["sourceIds"]})
    grammar = read(TL / "out/coverage.json")["rules_sha256"]
    return [compile_one(p, sources, readings, d["profiles"], d["christianTraditionsHistoricalMatrix"]["entries"],
                        registry, sites, grammar) for p in dossiers]

def inspect(doc, check, run):
    c = doc["catalog"]
    key = c["catalogId"]
    path = BASE / (key + ".json")
    data = json.dumps(doc, ensure_ascii=False, indent=1) + "\n"
    require(chr(8212) not in data, key)
    if check:
        require(path.read_text(encoding="utf8") == data, "Stale dossier " + key)
    else:
        path.write_text(data, encoding="utf8", newline="\n")
    dest = OUT / key
    if run:
        proc = subprocess.run([EXE, "overlay", path, "--out", dest, "--workers", "2"], capture_output=True,
                              timeout=120, env=dict(os.environ, LEAN_NUM_THREADS="1"))
        require(not proc.returncode, key + ": " + (proc.stderr or proc.stdout).decode("utf8")[:550])
    r = read(dest / "overlay_report.json")
    require(r["catalogHash"] == digest(wire(c)) and r["grammarHash"] == c["grammarHash"], key)
    claims = r["claims"]
    require([q["id"] for q in claims] == [q["id"] for q in c["claims"]], key)
    for q in claims:
        require([p["profile"] for p in q["profiles"]] == [p["id"] for p in doc["profiles"]], key)
        require(not any(p["errors"] for p in q["profiles"]), key)
        if not q["complete"]:
            continue
        tags = q["tagOrder"]
        require(q["minimalSupports"] == [tags] and q["profileInvariant"] == (not tags), key)
        require(sorted(q["minimalHittingSets"]) == sorted([t] for t in tags), key)
        require(sorted(w["remove"] for w in q["dependencies"]) == sorted(tags), key)
        for w in q["dependencies"]:
            require(set(w["counterexample"]) == set(tags) - {w["remove"]}, key)
    return dict(id=key, catalogHash=r["catalogHash"], runHash=r["runHash"],
                certificate=digest((dest / "OverlayCertificates.lean").read_text(encoding="utf8")),
                report=digest(wire(r)), profiles=len(r["profiles"]), claims=len(claims),
                decisions=len(c["binding"]["dossier"]["readingVerdicts"]),
                comparisons=sum(len(q["profiles"]) for q in claims),
                invariants=sum(q["profileInvariant"] is True for q in claims),
                counterexamples=sum(len(q["dependencies"]) for q in claims),
                hittingSets=sum(len(q["minimalHittingSets"]) for q in claims),
                unknown=[q["id"] for q in claims if not q["complete"]])


def build(check=False, workers=2, run=True, inventory=KERNEL):
    require(1 <= workers <= 2, "Worker cap")
    docs = documents(inventory)
    if not check:
        BASE.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(lambda x: inspect(x, check, run), docs))
    totals = {k: sum(r[k] for r in rows) for k in ("profiles", "claims", "decisions", "comparisons",
                                                  "invariants", "counterexamples", "hittingSets")}
    manifest = dict(grammarHash=docs[0]["catalog"]["grammarHash"], dossiers=rows,
                    totals=dict(totals, dossiers=len(rows), unknown=sum(len(x["unknown"]) for x in rows)))
    target = BASE / "manifest.json"
    require({x.stem for x in BASE.glob("*.json")} == {"manifest", *(x["id"] for x in rows)} - (
        {"manifest"} if not target.exists() else set()), "Stale catalogs")
    if check:
        require(read(target) == manifest, "Dossier manifest drift")
    else:
        target.write_text(json.dumps(manifest, indent=1) + "\n", encoding="utf8", newline="\n")
    print(manifest["totals"])
    return manifest


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, default=2, choices=range(1, 3))
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--inventory", type=Path, default=KERNEL, help="Staging inventory before the first compiler refresh")
    a = ap.parse_args()
    build(a.check, a.workers, inventory=a.inventory)
