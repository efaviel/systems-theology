"""Independently certify the nine-point claw's top-minus-bottom score.

Run natively from FCAsym with Python and clang++ on PATH. The branch search
and exact replay use FCPositive/proof.cpp with only the per-subset score
changed. All generated files are written inside FCAsym/.build.
"""
from pathlib import Path
import os
import subprocess


def main():
    base = Path(__file__).resolve().parent
    scratch = base / ".build"
    scratch.mkdir(exist_ok=True)
    original = base.parent / "FCPositive" / "proof.cpp"
    source = original.read_text()
    target = "            cost[a]=t;"
    assert source.count(target) == 1
    new = "            cost[a]=t-int(a==N-1)+int(a==0);"
    cpp = scratch / "ClawBoundary.cpp"
    cpp.write_text(source.replace(target, new))
    exe = scratch / "ClawBoundary.exe"
    env = os.environ | {"TMP": str(scratch), "TEMP": str(scratch)}
    subprocess.run(["clang++", "-std=c++20", "-O2", "-I", str(original.parent),
                    str(cpp), "-o", str(exe)], cwd=scratch, env=env, check=True)
    # Three arms 0,3,4; 1,5,6; 2,7,8 meet the central triple 0,1,2.
    data = "9 4 7 25 98 388 2 2 2 1 1 1 1 1 1"
    tree = str(scratch / "ClawBoundary.tree")
    for args in (["search", tree, "1500000", "1"], ["check", tree]):
        result = subprocess.run([str(exe), *args], input=data, text=True,
                                capture_output=True, check=True)
        assert result.stdout.startswith("PASS nodes "), result.stdout
        print(args[0], result.stdout.strip())


if __name__ == "__main__":
    main()

