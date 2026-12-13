"""Materialize verified, portable inputs for Lake. Run after the standalone gates."""
import argparse
import runpy
import hashlib
import json
import re
from pathlib import Path

DDF = Path(__file__).resolve().parent
TL = DDF.parents[1] / "docs/research/text-to-logic"
OUT = TL / "out"
DEST = DDF / "DDF/Kernel/TextLogic"
P = OUT / "reason/ddf"
O = OUT / "overlay/ch4"
# Passage-list keys are stable public IDs. DDF sometimes has a different segmentation.
SOURCES = {3: "OT.TH.GEN.9.5-6", 4: "SE1.GEN.9.20-27", 6: "OT.TH.EXOD.23.1-9",
           7: "SE1.LEV.25.35-46", 8: "CC.DEUT.23.15-16", 9: "SE1.DEUT.32.8-9",
           10: "SE3.JOB.4.7-9", 11: "SE3.JOB.42.7-17", 12: "CC.ECCL.9.11-12",
           13: "SE3.PS.137.1-9", 14: "OT.WP.EZEK.34.1-16", 18: "NT.SYN.MATT.22.34-40",
           21: "NT.JA.JOHN.9.1-7", 25: "CC.1TIM.1.8-11",
           33: "NT.PAUL.ROM.5.1-11 NT.ROM.5.12-21", 34: "NT.ROM.7.7-13"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(file):
    return json.loads(file.read_text(encoding="utf8"))


def require(test, reason):
    if not test:
        raise ValueError(reason)


def main(check):
    manifest = read(P / "ddf_bridge_manifest.json")
    om = read(O / "overlay_manifest.json")
    require(manifest["overlay"]["sha256"] == sha((O / "overlay_manifest.json").read_bytes()), "Stale manifest")
    require(om["kernel_checked"] and manifest["kernel_checked"] and om["exe_sha256"] == manifest["exe_sha256"]
            and om["rules_sha256"] == manifest["rules_sha256"], "Unverified or mixed runs")
    require(sha((P / manifest["module"]).read_bytes()) == manifest["module_sha256"], "Stale passage bundle")
    for name, digest in om["artifacts"].items():
        require(sha((O / name).read_bytes()) == digest, "Stale " + name)
    cat = TL / "overlays/chapter4_eden_to_emmaus.json"
    require(om["input_sha256"] == sha(cat.read_bytes()), "Stale study")
    files = {"Passages.lean": (P / manifest["module"]).read_text(encoding="utf8"),
             "Profiles.lean": (O / "OverlayCertificates.lean").read_text(encoding="utf8")}
    rows = []
    for p in manifest["passages"]:
        f = P / p["dir"] / "report.json"
        require(sha(f.read_bytes()) == p["sha256"]["report.json"], "Stale reading")
        ids = ["SRC." + k for k in SOURCES[p["number"]].split()] if p["number"] in SOURCES else [p["id"]]
        raw = [{k: s[k] for k in ("label", "refs", "text", "account", "rules", "skipped", "free_vars")}
               for s in read(f)["sentences"]]
        rows.append(dict(id=p["id"], sourceIds=ids, file=p["file"], verses=p["verses"], raw=raw, accounts=p["accounts"],
                         skipped=p["skipped_words"], verified=p["consistent"] and p["model_checked"],
                         corpusHash=p["corpus_sha256"], reportHash=p["sha256"]["report.json"],
                         modelTheorem=p["model_theorem"],
                         z3=[p["z3"]["agreed"], p["z3"]["total"]], theorems=p["theorems"]))
    diffs = {}
    speech = ["import TextLogic.Diff"]
    for key in ("question", "woman", "denial", "psalm", "one_flesh", "faith", "shema"):
        diff = OUT / "diff" / key
        doc = read(diff / "diff.json")
        code = (diff / "DiffCertificates.lean").read_text(encoding="utf8")
        wire = json.dumps(doc, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        ns = "TextLogic.DiffCertificates.C" + sha(wire.encode())
        expected = (f"import TextLogic.Diff namespace {ns} set_option maxHeartbeats 8000000 "
                    f"set_option maxRecDepth 16384 theorem exact_delta : TextLogic.Diff.delta "
                    f"({doc['before']} : List Nat) {doc['after']} = ({doc['removed']}, {doc['added']}) "
                    f":= by decide end {ns}")
        require(" ".join(code.split()) == expected, "Speech proof or digest mismatch for " + key)
        require(doc["grammarHash"] == om["rules_sha256"], "Stale diff")
        diffs[key] = dict(doc, theorem=ns + ".exact_delta")
        speech.append(code.removeprefix("import TextLogic.Diff\n"))
    files["Speech.lean"] = "\n".join(speech)
    report = read(O / "overlay_report.json")
    features = read(OUT / "allusion.json")
    require(features["query"] == read(TL / "overlays/eyes_opened_query.json"), "Stale concordance query")
    require(set(features["query"]["claims"]) <= {q["id"] for q in report["claims"]}, "Unknown echo claim")
    for lang, m in features["measurements"].items():
        require(re.fullmatch(r"[a-f0-9]{64}", m["normalized_sha256"]), "Missing stream digest")
        for field, refs in m["matches"].items():
            require(len(refs) == len(set(refs)) == m["counts"][field], "Inconsistent counts for " + lang)
    control = read(OUT / "faith.json")
    require(control["query"] == read(TL / "overlays/faith_query.json"), "Citation control drift")
    for lang, m in control["measurements"].items():
        require(m["normalized_sha256"] == features["measurements"][lang]["normalized_sha256"],
                "Mismatched concordance inputs")
        for field, refs in m["matches"].items():
            require(len(refs) == len(set(refs)) == m["counts"][field], "Invalid control measurement")
    study = dict(grammarHash=om["rules_sha256"], totals=manifest["totals"], passages=rows,
                 overlay=report, speechDiffs=diffs, allusion=features, citationControl=control)
    files["study.json"] = json.dumps(study, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
    snapshot = ['import TextLogic.Overlay.Portable', 'import DDF.Kernel.TextLogic.Profiles',
                'import DDF.Kernel.TextLogic.Passages', 'import DDF.Kernel.TextLogic.Speech',
                '', 'namespace DDF.Kernel.TextLogicBridge', 'open TextLogic.Overlay', 'open ' + om["namespace"],
                'def studyText := include_str "study.json"',
                'def catalogText := include_str "../../../../../docs/research/text-to-logic/overlays/chapter4_eden_to_emmaus.json"',
                'def studyHash := "' + sha(files["study.json"].encode()) + '"',
                'def runHash := "' + om["run_sha256"] + '"',
                'def rulesHash := "' + om["rules_sha256"] + '"',
                'structure Certified where', '  id : String', '  tags : List String', '  p : Problem',
                '  gs : List Bits', '  answer : Option Results', '  invariant : Bool',
                '  checked : solve p gs = answer', '  stable : profileInvariant p gs = invariant', '']
    snapshot += ["structure Grounded where", "  forms : List (TextLogic.PForm Nat)",
                 "  name : Lean.Name",
                 "  witness : ∃ v : Nat → Bool, ∀ f ∈ forms, TextLogic.PForm.eval v f = true", "",
                 "def groundings : List Grounded := ["]
    rows = []
    for i, p in enumerate(manifest["passages"], 1):
        ns = f"TextLogic.DDFCertificates.P{i:02d}"
        require(p["model_theorem"] == ns + ".has_model", "Missing model theorem")
        rows.append(f"  ⟨{ns}.grounding, ``{ns}.has_model, {ns}.has_model⟩")
    snapshot += [",\n".join(rows) + "]", ""]
    names = []
    for i, q in enumerate(report["claims"]):
        name = q["id"]
        names.append(name)
        require(re.fullmatch(r"[a-zA-Z0-9_]+", name) and all(re.fullmatch(r"[a-zA-Z0-9_]+", t)
                for t in q["tagOrder"]), "Non-identifier in study")
        tags = json.dumps(q["tagOrder"])
        stable = str(q["profileInvariant"]).lower()
        snapshot.append(f'def {name} : Certified := ⟨"{name}",{tags},p{i},profiles{i},answer{i},{stable},verified{i},invariant{i}⟩')
    snapshot += ["", "def certified : List Certified := [" + ", ".join(names) + "]",
                 "end DDF.Kernel.TextLogicBridge", ""]
    files["Snapshot.lean"] = "\n".join(snapshot)
    DEST.mkdir(exist_ok=True)
    for name, text in files.items():
        require(chr(8212) not in text and not re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide)\b", text),
                "Unexpected material in " + name)
        path = DEST / name
        if check:
            require(path.read_text(encoding="utf8") == text, "Drift in " + name)
        else:
            path.write_text(text, encoding="utf8", newline="\n")
        print(name, len(text.encode()), "bytes")


def check_export():
    """Read the public artifact as a consumer, independently of its producer."""
    doc = read(DDF.parents[1] / "kernel/conclusions.json")
    bridge = doc["textlogic_bridge"]
    full = read(DEST / "Corpus/full.json")
    require(bridge["corpus"] == full, "Full Explorer export drift")
    require([x["id"] for x in full["sources"]] == [x["id"] for x in doc["sources"] if x["kind"] == "Scripture"],
            "Full Scripture registry mismatch")
    require([x["bundle"]["catalog"]["binding"]["dossier"] for x in full["dossiers"]] == doc["philology"],
            "Full dossier registry mismatch")
    print("Full Explorer parity", full["sourceTotals"], full["overlayTotals"])
    snapshot = read(DEST / "study.json")
    require(all(bridge[k] == v for k, v in snapshot.items()), "Explorer snapshot drift")
    require(bridge["sourceCatalog"] == read(TL / "overlays/chapter4_eden_to_emmaus.json")["catalog"],
            "Explorer catalog drift")
    require(bridge["audit"] == {f"TL{i:03d}": True for i in range(1, 21)}, "Incomplete bridge audit")
    edges = bridge["provenance"]
    require(edges["snapshotHash"] == sha((DEST / "study.json").read_text(encoding="utf8").encode()),
            "Explorer fingerprint mismatch")
    sources = {r["id"] for r in doc["sources"]}
    readings = {r["readingId"]: r["sourceId"] for r in doc["readings"]}
    agency = full["agency"]
    require(agency["bundle"] == read(TL / "overlays/chapter5_agency_hardening_and_grace.json")
            and agency["allusion"] == read(TL / "out/dianoigo.json"), "Chapter 5 catalog drift")
    claims = {r["id"] for r in bridge["overlay"]["claims"] + agency["claims"]}
    require(len(edges["interpretationLinks"]) == 24, "Missing interpretation links")
    conclusions = {r["id"]: r for r in doc["conclusions"]}
    dossiers = {r["dossierId"]: r for r in doc["philology"]}
    passages = {r["id"]: r["sourceIds"] for r in bridge["passages"]}
    for row in edges["passageBindings"]:
        ids = row["sourceIds"]
        require(ids == passages[row["passage"]] and set(ids) <= sources, "Unknown passage source")
        require(all(readings[r] in ids for r in row["readingIds"]), "Mismatched reading and source")
    raw = edges["rawReadings"]
    require({r["readingId"] for r in raw} == {"R.TL." + p + "." + i for p, ids in passages.items() for i in ids},
            "Imported reading IDs do not cover the passage registry")
    for stage in edges["stage1"]:
        dossier = dossiers[stage["dossierId"]]
        require(dossier["witnessModuleName"] == "DDF.Kernel.TextLogic.Consequences", "Unexpected witness")
        require(all(set(passages[p]).intersection(dossier["sourceIds"]) for p in stage["passages"]),
                "Dossier and passage disagree")
    for link in edges["interpretationLinks"]:
        require(link["dossier"] in dossiers and link["claim"] in claims, "Dangling interpretive link")
        target = conclusions[link["conclusion"]]
        require(target["isTheorem"] and link["original"] == target["leanDeclaration"], "Wrong theorem link")
    print(f"Explorer graph checked for {len(passages)} passages, {len(raw)} imported readings, "
          f"{len(edges['stage1'])} dossiers and {len(edges['interpretationLinks'])} theorem links")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--check-export", action="store_true", help="Also validate the compiled Explorer graph")
    ap.add_argument("--workers", type=int, choices=(1, 2), default=2)
    ap.add_argument("--inventory", type=Path, help="Bootstrap a changed registry before compiling the kernel")
    args = ap.parse_args()
    if args.check_export and args.inventory:
        ap.error("--check-export always reads kernel/conclusions.json")
    main(args.check or args.check_export)
    corpus = runpy.run_path(str(DDF / "sync_corpus.py"))
    corpus["sync"](args.check or args.check_export, args.inventory or corpus["KERNEL"])
    if args.check_export:
        check_export()
