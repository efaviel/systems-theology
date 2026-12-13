"""Replay the ten-point positive certificate for a three-by-three sunflower grid."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
WORK = BASE / ".build"
POSITIVE = BASE.parent / "FCPositive"
TREE_SHA256 = "3a702f62922e3decfe2c81548717e67b58583c15d04eac4bc7f6ba2ebd8b8a5f"


def main():
    WORK.mkdir(exist_ok=True)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(POSITIVE))
    from TraceReplay import check

    blocks = sorted(1 | (1 << a) | (1 << (a+1)) | (1 << z)
                    for a in (1, 3, 5) for z in (7, 8, 9))
    weights = [6] + [3]*6 + [4]*3
    subject = " ".join(map(str, [10, len(blocks), *blocks, *weights]))
    raw = gzip.decompress((BASE / "SunGrid.tree.gz").read_bytes())
    if hashlib.sha256(raw).hexdigest() != TREE_SHA256 or len(raw.splitlines()) != 26235:
        raise ValueError("Unexpected grid certificate")
    tree = WORK / "SunGrid.tree"
    tree.write_bytes(raw)
    env = dict(os.environ, TEMP=str(WORK), TMP=str(WORK))
    exe = WORK / "SunGridCheck.exe"
    subprocess.run(["clang++", "-std=c++20", "-O3", str(POSITIVE / "proof.cpp"),
                    "-o", str(exe)], check=True, cwd=WORK, env=env)
    trace = WORK / "SunGrid.json"
    subprocess.run([exe, "trace", tree, trace], input=subject, text=True, check=True,
                   cwd=WORK, env=env)
    proof = json.loads(trace.read_bytes())
    if proof["n"] != 10 or sorted(proof["family"]) != blocks or proof["weights"] != weights:
        raise ValueError("Trace has the wrong family or weights")
    print("Independent grid replay, nodes, augmentations, arcs", *check(proof))


if __name__ == "__main__":
    main()
