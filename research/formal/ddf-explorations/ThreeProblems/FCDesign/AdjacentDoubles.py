"""Replay the common-satellite certificate for the adjacent doubled pairs."""
from pathlib import Path
import gzip
import os
import subprocess

ROOT = Path(__file__).resolve().parent
SCRATCH = ROOT / ".build"
POSITIVE = ROOT.parent / "FCPositive"
GENERATORS = sorted(e | 1 << (7+j) for e in [7,28,35,88] for j in range(3))
WEIGHTS = [6,6,8,6,6,4,4,7,7,7]
SUBJECT = " ".join(map(str, [10, len(GENERATORS), *GENERATORS, *WEIGHTS]))


def main():
    SCRATCH.mkdir(exist_ok=True)
    exe = SCRATCH / "ordinary-trace.exe"
    source = POSITIVE / "proof.cpp"
    head = POSITIVE / "FlowTrace.hpp"
    if not exe.is_file() or exe.stat().st_mtime < max(source.stat().st_mtime, head.stat().st_mtime):
        env = os.environ | {"TMP": str(SCRATCH), "TEMP": str(SCRATCH)}
        subprocess.run(["clang++","-std=c++20","-O3",str(source),"-o",str(exe)],
                       env=env, cwd=SCRATCH, check=True)
    tree = SCRATCH / "AdjacentDoubles.tree"
    tree.write_bytes(gzip.decompress((ROOT / "AdjacentDoubles.tree.gz").read_bytes()))
    replay = subprocess.run([str(exe),"check",str(tree)], input=SUBJECT, capture_output=True,
                            text=True, check=True)
    assert replay.stdout.startswith("PASS nodes 107921 "), replay.stdout
    print(replay.stdout.strip())


if __name__ == "__main__":
    main()

