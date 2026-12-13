"""Reproduce an overlay export, check its source rows and compile its certificates.

The Lean executable is standalone. This optional distribution check uses
Python's standard library and the local TLR corpus for the Chapter 4 catalog.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import runpy
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
EXE = LEAN / ".lake/build/bin" / ("textlogic.exe" if os.name == "nt" else "textlogic")
CATALOG = ROOT / "overlays/chapter4_eden_to_emmaus.json"
DIRECTORY = ROOT / "out/overlay/ch4"
ARTIFACTS = ("overlay_report.json", "overlay_report.txt", "OverlayCertificates.lean")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def check_rows(witnesses, corpus):
    """Check only asserted local editions. Never extract dictionary fields."""
    local = [w for w in witnesses if w["anchor"]["editionId"].startswith("macula-")]
    pending = {w["id"] for w in local}
    inputs = {}
    for path in sorted(corpus.glob("*/*.tlr")):
        with path.open(encoding="utf-8") as f:
            header = f.readline().split("\t")
            if len(header) < 3:
                continue
            edition = header[2]
            by_ref = {}
            for w in local:
                a = w["anchor"]
                if a["editionId"] == edition and w["id"] in pending:
                    by_ref.setdefault(a["passageId"], []).append(w)
            if not by_ref:
                continue
            tokens = {}
            first_word = True
            for line in f:
                if "\tw\t" not in line:
                    continue
                fields = dict(k.split("=", 1) for k in line.rstrip("\r\n").split("\t")[3:]
                              if k.startswith(("id=", "ref=", "lemma=")))
                ref = fields["ref"].split("!")[0]
                if first_word:
                    first_word = False
                    if not any(r.split()[0] == ref.split()[0] for r in by_ref):
                        break
                if ref in by_ref:
                    tokens.setdefault(ref, []).append((fields["id"], fields["lemma"]))
            for ref, rows in tokens.items():
                for w in by_ref[ref]:
                    a = w["anchor"]
                    lo, hi = a["startToken"], a["endToken"]
                    span = sorted((i, x) for i, x in rows if lo <= i <= hi)
                    require(span and span[0][0] == lo and span[-1][0] == hi and
                            " ".join(x for _, x in span) == w["text"],
                            f"Local evidence differs at {ref} ({w['id']})")
                    pending.remove(w["id"])
        if tokens:
            inputs[path.relative_to(corpus).as_posix()] = digest(path)
    require(not pending, f"Unmatched local anchors {sorted(pending)}")
    return len(local), inputs


def verify(catalog=CATALOG, directory=DIRECTORY, corpus=ROOT / "corpus", workers=2):
    catalog, directory = catalog.resolve(), directory.resolve()
    source = read(catalog)["catalog"]
    rules, _ = runpy.run_path(str(ROOT / "pipeline/validate.py"))["rule_hash"](LEAN)
    require(source["grammarHash"] == rules, "Stale overlay grammar")
    row_count, inputs = check_rows(source["witnesses"], corpus)
    # Lake tracks the import graph and can reuse executable code after proof-only edits.
    subprocess.run(["pwsh", "-NoProfile", "-File", str(ROOT / "pipeline/lake-capped.ps1"),
                    "build", "-j", "2", "TextLogic", "textlogic"], cwd=LEAN, check=True,
                   stdout=subprocess.DEVNULL)
    subprocess.run(["pwsh", "-NoProfile", "-Command", "Start-Sleep -Seconds 20"], check=True)
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        stage = Path(tmp)
        subprocess.run([EXE, "overlay", catalog, "--out", stage, "--workers", "2"], check=True, stdout=subprocess.DEVNULL)
        subprocess.run(["pwsh", "-NoProfile", "-Command", "Start-Sleep -Seconds 20"], check=True)
        for name in ARTIFACTS:
            require((stage / name).read_bytes() == (directory / name).read_bytes(),
                    f"Stale or modified overlay artifact {name}")
        report = read(stage / ARTIFACTS[0])
        require(all(q["complete"] for q in report["claims"]), "Incomplete overlay enumeration")
        verdicts = Counter(p["classification"] for q in report["claims"] for p in q["profiles"])
        require(not verdicts["unknown"] and not verdicts["conflict"], "Unresolved profile audit")
        cert = stage / ARTIFACTS[2]
        declarations = re.findall(r"^theorem (verified\d+) :", cert.read_text(encoding="utf-8"), re.M)
        require(declarations == [q["theorem"] for q in report["claims"]], "Certificate index mismatch")
        invariants = re.findall(r"^theorem invariant(\d+) :", cert.read_text(encoding="utf-8"), re.M)
        require(invariants == [str(i) for i in range(len(declarations))], "Invariant index mismatch")
        require(report["invariants"] == [q["id"] for q in report["claims"] if q["profileInvariant"]],
                "Invariant disagreement")
        subprocess.run(["pwsh", "-NoProfile", "-File", str(ROOT / "pipeline/lake-capped.ps1"), "env", "-j", "2", "lean", str(cert)], cwd=LEAN, check=True)
        result = dict(schema=1, catalog_id=source["catalogId"], catalog_sha256=report["catalogHash"],
                      input_sha256=digest(catalog), rules_sha256=rules, run_sha256=report["runHash"],
                      exe_sha256=digest(EXE), kernel_checked=True, kernel_theorems=len(declarations) + len(invariants),
                      namespace="TextLogic.OverlayCertificates.C" + report["runHash"],
                      profiles=len(report["profiles"]), verdicts=verdicts, local_anchors=row_count,
                      other_anchors=len(source["witnesses"]) - row_count, corpus_sha256=inputs,
                      dependencies=sum(len(q["dependencies"]) for q in report["claims"]),
                      artifacts={name: digest(stage / name) for name in ARTIFACTS})
        manifest = stage / "overlay_manifest.json"
        manifest.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                            encoding="utf-8", newline="\n")
        manifest.replace(directory / manifest.name)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    parser.add_argument("--catalog", type=Path, default=CATALOG)
    parser.add_argument("--out", dest="directory", type=Path, default=DIRECTORY)
    parser.add_argument("--corpus", type=Path, default=ROOT / "corpus")
    print(json.dumps(verify(**vars(parser.parse_args())), indent=2))
