"""Rebuild and independently check the P4 times three colors FC certificate."""
from pathlib import Path
import json
import os
import subprocess
import sys


BASE = Path(__file__).resolve().parent
WORK = BASE / ".build"
CHECKER = BASE.parent / "FCPositive"
GENERATORS = [43, 45, 51, 75, 77, 83, 139, 141, 147]
WEIGHTS = [18, 15, 9, 15, 9, 11, 11, 11]


def main():
    WORK.mkdir(exist_ok=True)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(CHECKER))
    from TraceReplay import check

    vertices = [0, 2, 3, 1, 4]
    path = list(zip(vertices[1:4], vertices[2:5]))
    reconstructed = sorted((1 << vertices[0]) | (1 << i) | (1 << j) | (1 << z)
                           for i, j in path for z in (5, 6, 7))
    if reconstructed != GENERATORS:
        raise ValueError("The numerical labels do not encode the stated path")

    env = dict(os.environ, TEMP=str(WORK), TMP=str(WORK))
    exe = WORK / "PathProof.exe"
    subprocess.run(["clang++", "-std=c++20", "-O3", str(CHECKER / "proof.cpp"),
                    "-o", str(exe)], check=True, cwd=WORK, env=env)
    data = " ".join(map(str, [8, len(GENERATORS), *GENERATORS, *WEIGHTS]))
    tree = WORK / "PathProof.tree"
    trace = WORK / "PathProof.json"
    for args in [("search", tree, "30000", "4"), ("trace", tree, trace)]:
        subprocess.run([exe, *args], input=data, text=True, check=True, cwd=WORK, env=env)
    certificate = json.loads(trace.read_bytes())
    if (certificate["n"] != 8 or sorted(certificate["family"]) != GENERATORS
            or certificate["weights"] != WEIGHTS):
        raise ValueError("The trace describes a different subject")
    print("Independent replay, nodes, augmentations, arcs", *check(certificate))


if __name__ == "__main__":
    main()
