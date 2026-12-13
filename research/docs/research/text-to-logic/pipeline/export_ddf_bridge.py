"""Verify and package one default DDF run. Run after rule_report and check_smt.

Only the indexed passages and the current local inputs are accepted. The
numerical propositions are copied in a restricted syntax, then checked by
Lean again. Truth of the underlying interpretations is outside that proof.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "out"
DDF = OUT / "reason" / "ddf"
IMPORT = "import TextLogic.Reason.Prop"
NAMESPACE = "TextLogic.DDFCertificates"
BUNDLE = "DDFTextLogicCertificates.lean"
MANIFEST = "ddf_bridge_manifest.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fields(row, names):
    return {key: row[key] for key in names.split()}


def certificates(directory, report, row):
    """Accept only the closed grammar emitted by Finding.theoremText."""
    src = (directory / "Certificates.lean").read_text(encoding="utf-8")
    require(src.startswith(IMPORT + "\n") and "\nPassage: " + report["title"] + "\n" in src,
            "Wrong Lean input")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", src), "Unchecked proof")
    # Reject additional commands, imports and changes to the proof tactics.
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = "\n".join(line for line in code.splitlines() if line.strip())
    header = (IMPORT + "\nset_option maxRecDepth 100000\n"
              "namespace TextLogic.Certificate\nopen TextLogic\n")
    require(code.startswith(header) and code.endswith("end TextLogic.Certificate"), "Bad certificate module")
    body = code[len(header):-len("end TextLogic.Certificate")].strip()
    expected = {}
    for kind, items in [("forced", report["derived"]), ("step", [s["finding"] for s in report["steps"]])]:
        for index, f in enumerate(items, 1):
            if f["holds"] and f["confirmed"] and f["atoms"] <= 10:
                expected[f"{kind}_{index}"] = f
    require(len(expected) == row["kernel_theorems"], "Incomplete theorem index")
    lines = body.splitlines()
    require(len(lines) == 6 * len(expected), "Unexpected or missing declarations")
    ns = f"P{row['number']:02d}"
    witness = read(directory / "model.json")
    mask, formulas = witness["mask"], witness["premises"]
    require(re.fullmatch(r"[0-9]+", mask) and len(formulas) == len(report["premises"])
            and all(re.fullmatch(r"(?:[0-9 ()]|\.(?:atom|tt|ff|neg|and|or|imp))+", f) for f in formulas),
            "Unexpected model syntax or premise count")
    chunks = ["[" + ",\n    ".join(formulas[i:i+48]) + "]" for i in range(0, len(formulas), 48)]
    parts = [f"namespace {ns}", ""]
    for i, chunk in enumerate(chunks):
        parts.append(f"def block{i} : List (PForm Nat) :=\n  {chunk}")
    parts.extend(["", "def grounding : List (PForm Nat) :=",
             "  [" + ", ".join(f"block{i}" for i in range(len(chunks))) + "].flatten", "",
             "theorem has_model : ∃ v : Nat → Bool, ∀ f ∈ grounding, PForm.eval v f = true := by",
             f"  have h : grounding.all (PForm.eval ({mask} : Nat).testBit) = true := by decide +kernel",
             f"  exact ⟨({mask} : Nat).testBit, List.all_eq_true.mp h⟩"])
    names = {}
    for i, (name, f) in enumerate(expected.items()):
        block = lines[6*i:6*i+6]
        require(block[0] == f"theorem {name} :", f"Expected {name}")
        match = re.fullmatch(r"    PForm\.entails \((\[.*\]) : List \(PForm Nat\)\) (.*) = true := by decide",
                             block[1])
        require(match is not None, f"Bad decision procedure in {name}")
        premises, conclusion = match.groups()
        for fragment in (premises, conclusion):
            require(re.fullmatch(r"(?:[0-9 ()\[\],]|\.(?:atom|tt|ff|neg|and|or|imp))+", fragment),
                    f"Unexpected propositional syntax in {name}")
        require(block[2:] == [
            f"theorem {name}_meaning (v : Nat → Bool)",
            f"    (h : ∀ γ, γ ∈ ({premises} : List (PForm Nat)) → PForm.eval v γ = true) :",
            f"    PForm.eval v {conclusion} = true :=",
            f"  PForm.entails_sound {name} v h"], "Mismatched semantic theorem")
        require(f"/-- {f['statement']}\n" in src, "Conclusion label mismatch")
        names[name] = f"{NAMESPACE}.{ns}.{name}"
        parts.extend(["", *block[:2], "", *block[2:]])
    parts.append(f"end {ns}")
    return names, "\n".join(parts)


def check_smt(directory, report, supplement=()):
    problems, results = read(directory / "exports.json"), read(directory / "z3.json")
    for entry, text in supplement:
        require((directory / entry["file"]).read_text(encoding="utf8") == text, "Incorrect ground query")
        problems.append({k:v for k,v in entry.items() if k != "scope"})
    if supplement:
        order = lambda x: x["file"]
        problems.sort(key=order)
        results.sort(key=order)
    expected = [("premises", "together", "sat", "can the premises hold together?")]
    expected.extend((f"step_{i}", "step", "unsat" if s["finding"]["holds"] else "not-unsat",
                     f"{s['kind']}: {s['target']}") for i, s in enumerate(report["steps"], 1))
    expected.extend((f"forced_{i}", "forced", "unsat", f["statement"])
                    for i, f in enumerate(report["derived"], 1))
    if supplement:
        expected.sort(key=lambda x: x[0]+".smt2")
    require(len(expected) == len(problems) == len(results), "Missing SMT or Z3 result")
    checks = []
    for (name, kind, expect, what), problem, result in zip(expected, problems, results, strict=True):
        filename = name + ".smt2"
        require(problem == dict(file=filename, kind=kind, expect=expect, what=what)
                and all(result[k] == v for k, v in problem.items()), "Wrong SMT question")
        require(result["sha256"] == digest(directory / filename), "Stale Z3 verdict")
        require(result["outcome"] == "agree" and result["method"] == "direct"
                and result["direct"] == result["z3"] == ("unsat" if expect == "unsat" else "sat"),
                "Unconfirmed SMT verdict")
        checks.append(fields(result, "file kind expect z3 z3_version sha256 method"))
        if supplement:
            checks[-1]["scope"] = result.get("scope","firstOrder")
    if supplement:
        checks.sort(key=lambda q: q["kind"] != "together")
    return {"agreement": True, "agreed": len(checks), "total": len(checks), "queries": checks}


def passage(row, rules):
    d = DDF / row["dir"]
    for f in ("report.json", "Certificates.lean", "exports.json", "model.json"):
        require(digest(d / f) == row["sha256"][f], f"{f} changed after passage run")
    r = read(d / "report.json")
    sentences = r["sentences"]
    require(r["title"] == row["verses"] and sentences and not r["literal"] and not row["literal"]
            and not row["trust"], "Only default readings are eligible")
    # The CLI includes whole sentences. Extra edge verses are legitimate,
    # but a nonempty report must never hide a missing requested verse.
    chapter, limits = row["verses"].rsplit(":", 1)
    first, _, last = limits.partition("-")
    start, stop = int(first), int(last or first)
    covered = {v for s in sentences for v in s["refs"]}
    require(start <= stop and all(f"{chapter}:{i}" in covered for i in range(start, stop + 1)),
            "Incomplete passage range")
    require(r["consistent"] and r["model_checked"] and r["conflict"] is None, "Missing checked model")
    require(not any(s["free_vars"] for s in sentences), "Free variables in passage")
    require(all(row[k] == v for k, v in dict(
        sentences=len(sentences), accounts=r["accounts"], premises=len(r["premises"]),
        consistent=True, model_checked=True, rules_sha256=rules, kept_apart=len(r["kept_apart"]),
        forced=[f["statement"] for f in r["derived"]], steps_marked=len(r["steps"]),
        steps_that_go_through=sum(s["finding"]["holds"] for s in r["steps"])).items()), "Summary mismatch")
    names, section = certificates(d, r, row)
    choices = []
    for s in sentences:
        for c in s["choices"]:
            opts = [fields(o, "label rule") for o in c["options"]]
            require(c["taken"] in [o["label"] for o in opts], "Unlicensed choice")
            choices.append(dict(sentence=s["label"], options=opts, **fields(c, "kind anchor taken evidence")))
    conclusions = []
    for i, f in enumerate(r["derived"], 1):
        require(f["holds"] and f["confirmed"] and f["choices_checked"], "Unchecked conclusion")
        checks = [fields(c, "sentence kind anchor taken other rule stands") for c in f["choices"]]
        conclusions.append(dict(**fields(f, "statement confirmed atoms sentences figure_notes"),
                                support=[p["label"] for p in f["support"]], alternatives=checks,
                                theorem=names.get(f"forced_{i}")))
    info = fields(row, "number id verses label file dir rules_sha256 corpus_sha256 sentences accounts "
                       "consistent model_checked steps_marked steps_that_go_through kernel_theorems")
    info.update(open_choices=choices, skipped_words=sum(len(s["skipped"]) for s in sentences),
                figures_kept_apart=[fields(f, "label statement") for f in r["kept_apart"]],
                forced_conclusions=conclusions, z3=check_smt(d, r), theorem_declarations=2 * len(names) + 1,
                model_theorem=f"{NAMESPACE}.P{row['number']:02d}.has_model",
                theorems=[{"decision": n, "meaning": n + "_meaning"} for n in names.values()],
                sha256={**fields(row["sha256"], "report.json Certificates.lean exports.json model.json"),
                        "z3.json": digest(d / "z3.json")})
    return info, section


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    parser.add_argument("--overlay", action="store_true",
                        help="Recheck and link the standalone Chapter 4 overlay without adding raw premises")
    overlay = None
    if parser.parse_args().overlay:
        overlay = runpy.run_path(str(ROOT / "pipeline/check_overlay.py"))["verify"]()
        subprocess.run(["pwsh", "-NoProfile", "-Command", "Start-Sleep -Seconds 20"], check=True)
    coverage = read(OUT / "coverage.json")
    rules = coverage["rules_sha256"]
    current, files = runpy.run_path(str(ROOT / "pipeline/validate.py"))["rule_hash"](ROOT / "lean")
    require(current == rules, "Reading rules changed since coverage")
    exe = ROOT / "lean/.lake/build/bin/textlogic.exe"
    exe_hash = digest(exe)
    require(all((ROOT / "lean" / f).stat().st_mtime_ns <= exe.stat().st_mtime_ns for f in files),
            "Reading rules newer than executable")
    index = ROOT / "pipeline/ddf_passages.tsv"
    listed = [line.split("\t") for line in index.read_text(encoding="utf-8").splitlines()
              if line.strip() and not line.startswith("#")]
    rows = read(DDF / "summary.json")
    require(len(rows) == len(listed) and len(rows) >= 34 and len(set(r["id"] for r in rows)) == len(rows),
            "Incomplete or duplicate DDF inventory")
    passages, sources = [], {}
    parts = [IMPORT, "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000", "namespace " + NAMESPACE, "open TextLogic"]
    for i, (row, (number, ident, file, verses, label)) in enumerate(zip(rows, listed, strict=True), 1):
        directory = f"{i:02d}-" + re.sub(r"[^A-Za-z0-9]+", "-", verses).strip("-")
        require("error" not in row and int(number) == i and all(row[k] == v for k, v in dict(
            number=i, id=ident, file=file, verses=verses, label=label, dir=directory, exe_sha256=exe_hash
        ).items()), f"Passage list or executable mismatch at {ident}")
        if file not in sources:
            sources[file] = digest(ROOT / "corpus" / file)
        require(row["corpus_sha256"] == sources[file], f"Corpus changed for {ident}")
        try:
            info, section = passage(row, rules)
        except (KeyError, ValueError, OSError) as exc:
            raise ValueError(f"{ident} {exc}") from exc
        passages.append(info)
        parts.append(section)
    parts.append("end " + NAMESPACE)
    counts = {k: sum(p[k] for p in passages) for k in (
        "sentences", "skipped_words", "steps_marked", "steps_that_go_through", "kernel_theorems",
        "theorem_declarations")}
    counts.update({k: sum(len(p[k]) for p in passages) for k in (
        "open_choices", "figures_kept_apart", "forced_conclusions")})
    counts.update(passages=len(passages), model_theorems=len(passages), z3_agreed=sum(p["z3"]["agreed"] for p in passages),
                  z3_total=sum(p["z3"]["total"] for p in passages))
    # Stage both files locally. Publish the manifest last as the bundle's checksum record.
    with tempfile.TemporaryDirectory(dir=DDF) as tmp:
        bundle = Path(tmp) / BUNDLE
        bundle.write_text("\n\n".join(parts) + "\n", encoding="utf-8", newline="\n")
        subprocess.run(["pwsh", "-NoProfile", "-File", str(ROOT / "pipeline/lake-capped.ps1"), "env", "-j", "2", "lean", str(bundle)], cwd=ROOT / "lean", check=True)
        manifest = {"schema": 1, "rules_sha256": rules, "exe_sha256": exe_hash, "kernel_checked": True,
                    "coverage_sha256": digest(OUT / "coverage.json"), "list_sha256": digest(index),
                    "summary_sha256": digest(DDF / "summary.json"), "module": BUNDLE,
                    "module_sha256": digest(bundle), "namespace": NAMESPACE, "totals": counts,
                    "passages": passages}
        if overlay is not None:
            require(overlay["rules_sha256"] == rules and overlay["exe_sha256"] == exe_hash,
                    "Overlay and passage builds differ")
            base = OUT / "overlay/ch4"
            overlay_path = base / "overlay_manifest.json"
            manifest["overlay"] = dict(
                manifest=overlay_path.relative_to(OUT).as_posix(), sha256=digest(overlay_path),
                module=(base / "OverlayCertificates.lean").relative_to(OUT).as_posix(),
                namespace=overlay["namespace"], kernel_theorems=overlay["kernel_theorems"],
                run_sha256=overlay["run_sha256"])
        staged = Path(tmp) / MANIFEST
        staged.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
                          encoding="utf-8", newline="\n")
        bundle.replace(DDF / BUNDLE)
        staged.replace(DDF / MANIFEST)
    print(f"{MANIFEST} and {BUNDLE} verified")
    print(json.dumps(counts))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
