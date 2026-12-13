"""Run and check the reference comparisons. No grammar rules live here."""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
EXE = LEAN / ".lake/build/bin" / ("textlogic.exe" if os.name == "nt" else "textlogic")
GEN = "hbo/01-Gen.tlr"
CASES = [
    ("question", GEN, "GEN 2:16-17", GEN, "GEN 3:1"),
    ("woman", GEN, "GEN 2:16-17", GEN, "GEN 3:2-3"),
    ("denial", GEN, "GEN 2:16-17", GEN, "GEN 3:4"),
    ("one_flesh", GEN, "GEN 2:24", "grc/01-matthew.tlr", "MAT 19:5"),
    ("faith", GEN, "GEN 15:6", "grc/09-galatians.tlr", "GAL 3:6"),
    ("shema", "hbo/05-Deu.tlr", "DEU 6:5", "grc/01-matthew.tlr", "MAT 22:37"),
    ("psalm", "hbo/19-Psa.tlr", "PSA 91:11-12", "grc/03-luke.tlr", "LUK 4:10-11"),
]


def require(test, message):
    if not test:
        raise ValueError(message)


def check():
    proofs = ["import TextLogic.Diff"]
    for key, a, av, b, bv in CASES:
        d = ROOT / "out/diff" / key
        subprocess.run([EXE, "diff", ROOT / "corpus" / a, av, ROOT / "corpus" / b, bv,
                        "--out", d, "--workers", "2"], stdout=subprocess.DEVNULL, check=True)
        doc = json.loads((d / "diff.json").read_text(encoding="utf8"))
        cert = d / "DiffCertificates.lean"
        require(re.fullmatch(r"import TextLogic.Diff\nnamespace TextLogic.DiffCertificates.C[0-9a-f]{64}\n"
                             r"set_option maxHeartbeats \d+\nset_option maxRecDepth \d+\n"
                             r"theorem exact_delta : TextLogic.Diff.delta \([0-9\[\], \n]+ : List Nat\) "
                             r"[0-9\[\], \n]+ = \([0-9\[\], \n]+\) := by decide\n"
                             r"end TextLogic.DiffCertificates.C[0-9a-f]{64}\n",
                             cert.read_text(encoding="utf8")), f"Unexpected certificate format {key}")
        for side, opposite, change in [("before", "after", "removed"), ("after", "before", "added")]:
            ids = doc[side]
            require(len(set(ids)) == len(ids), "Ambiguous node address")
            require(doc[change] == [i for i in ids if i not in doc[opposite]], "Delta mismatch")
        added = [doc["nodes"][i] for i in doc["added"]]
        removed = [doc["nodes"][i] for i in doc["removed"]]
        if key in ('question', 'woman', 'denial'):
            require(any(n["kind"] == "exclusion" for n in removed) and
                    any(n["value"] == "MAY" for n in removed), "Missing permission or exclusion")
        if key == "woman":
            require(any(n["value"] == "נָגַע" and n["scope"][:2] == ["SAY:אִשָּׁה", "SAY:אֱלֹהִים"]
                        and n["scope"][-2:] == ["MUST", "NOT"] for n in added), "Lost embedded prohibition")
        if key == "question":
            require(any(n["kind"] == "question" for n in added), "Lost interrogative")
        if key == "denial":
            require(any(n["value"] == "מוּת" and "NOT" in n["scope"] for n in added), "Lost denial")
        if key == "psalm":
            require(any(n["kind"] == "holder" for n in added), "Lost citation account")
        proofs.append(cert.read_text(encoding="utf8").split("\n", 1)[1])
        print(key, len(removed), "removed", len(added), "added", hashlib.sha256(cert.read_bytes()).hexdigest())
    # The seven namespaced proofs share one import and one kernel invocation.
    bundle = ROOT / "out/diff/AllDiffCertificates.lean"
    bundle.write_text("\n".join(proofs), encoding="utf8", newline="\n")
    subprocess.run(["pwsh", "-NoProfile", "-File", str(ROOT / "pipeline/lake-capped.ps1"),
                    "env", "-j", "2", "lean", bundle], cwd=LEAN, check=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, choices=(1, 2), default=2)
    parser.parse_args()
    check()
