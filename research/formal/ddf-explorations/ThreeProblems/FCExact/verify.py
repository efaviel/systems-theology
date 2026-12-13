"""Replay the local catalogue, the 21-block proof and the 20-block input filters.

Run offline with native Windows Python. The bundled V1 JSON index supplies
proposed inputs. Every mathematical exclusion is checked by exact integer search.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys

sys.dont_write_bytecode = True
from prepare import ROOT, WORK, catalogue, prepare

SURVIVORS = {
    (51, 53, 58, 60, 83, 92, 165, 170, 833, 834, 836, 840, 848, 864, 897,
     898, 900, 904, 912, 928, 960): (1,) * 10,
    (156, 172, 180, 184, 773, 774, 777, 778, 785, 786, 801, 802, 833, 834,
     836, 840, 848, 864, 897, 898, 960): (8, 8, 5, 5, 5, 5, 8, 4, 12, 12),
}


def build(name):
    source = ROOT / f"{name}.cpp"
    if name == "proof":
        source = ROOT.parent / "FCPositive" / "proof.cpp"
    env = dict(os.environ, TEMP=str(WORK), TMP=str(WORK))
    subprocess.run(["clang++", "-std=c++20", "-O3", "-march=native", str(source),
                    "-o", f"{name}.exe"], check=True, cwd=WORK, env=env)


def run(name, *args, **kwargs):
    return subprocess.run([str(WORK / (name + ".exe")), *map(str, args)],
                          check=True, text=True, cwd=WORK, **kwargs)


def read(name: str, n: int, count: int, m: int | None = None):
    result = []
    for line in (WORK / name).read_text().splitlines():
        size, *a = map(int, line.split())
        if (size != len(a) or (m is not None and size != m)
                or len(set(a)) != size
                or any(g < 0 or g >= 1 << n or g.bit_count() != 4 for g in a)):
            raise ValueError(f"Invalid family in {name}")
        result.append(tuple(a))
    if len(result) != count or len(set(result)) != count:
        raise ValueError(f"Expected {count} distinct families in {name}, got {len(result)}")
    return result


def problem(n, a, w):
    if len(w) != n or not all(type(x) is int and x >= 0 for x in w) or not any(w):
        raise ValueError("Invalid weights")
    return " ".join(map(str, (n, len(a), *a, *w))) + "\n"


def validate(name, jobs):
    (WORK / (name + ".jobs")).write_text("".join(jobs))
    report = WORK / (name + ".log")
    with report.open("w") as output:
        run("positive", name + ".jobs", stdout=output)
    lines = report.read_text().splitlines()
    if len(lines) != len(jobs) or any(
        row.split()[:2] != [str(i), "PASS"] for i, row in enumerate(lines, 1)
    ):
        raise ValueError(f"Positive test failed or incomplete in {name}")


def foundation():
    prepare()
    build("foundation")
    build("positive")
    run("foundation")
    weights = {(d["n"], tuple(d["A"])): d["integer_weights"]
               for d in catalogue() if d["status"] == "FC"}
    jobs = []
    for n, count in [(7, 344), (8, 939)]:
        for a in read(f"used{n}.txt", n, count):
            jobs.append(problem(n, a, weights[n, a]))
    validate("foundation", jobs)
    print("PASS. The 7- and 8-point lists cover every possible obstruction.", flush=True)


def widened():
    """Verify the 8- and 9-point thresholds with the enlarged 360-row seed."""
    prepare()
    build("foundation")
    run("foundation")
    weights = {(d["n"], tuple(d["A"])): d["integer_weights"]
               for d in catalogue() if d["status"] == "FC"}
    seven = read("used7.txt", 7, 344)
    eight = sorted(read("used8.txt", 8, 939))
    selected = {1, 9, 293, 306, 600, 934}
    jobs = [problem(7, a, weights[7, a]) for a in seven]
    jobs.extend(problem(8, a, weights[8, a]) for i, a in enumerate(eight)
                if len(a) <= 7 or len(a) == 12 or i in selected)
    if len(jobs) != 981:
        raise ValueError("Widened positivity input has the wrong size")
    build("positive")
    validate("weak", jobs)
    build("WeakUpper")
    run("WeakUpper")
    for m, count in ((9,360),(10,37),(11,11),(12,4),(13,1),(14,0)):
        read(f"weak8-{m}.txt", 8, count, m)
    read("weak9-16.txt", 9, 50, 16)
    for n, count, allowed in ((8, 4, {600,934}), (9, 50, {1,9,293,306,934})):
        lines = (WORK / f"weakhits{n}.txt").read_text().splitlines()
        covered = set()
        for line in lines:
            length, *values = map(int, line.split())
            row, index, labels = tuple(values[:length]), *values[length:]
            permutation = [(labels >> (4*i)) & 15 for i in range(n)]
            if sorted(permutation) != list(range(n)) or index not in allowed:
                raise ValueError("Invalid embedding data")
            image = {sum(1 << permutation[i] for i in range(n) if (a >> i) & 1)
                     for a in row}
            if not set(eight[index]) <= image:
                raise ValueError("Unverified positive containment")
            covered.add(row)
        target_name = "weak8-12.txt" if n == 8 else "weak9-16.txt"
        if len(lines) != count or covered != set(read(target_name, n, count)):
            raise ValueError("Incomplete residual table")
    print("PASS. The widened search proves FC(4,8) <= 12 and FC(4,9) <= 16.", flush=True)


def generate():
    build("augment")

    def layer(n, m, count, *params):
        run("augment", n, m, *params)
        read(f"o{n}_{m}.txt", n, count, m)

    layer(8, 7, 10924)
    layer(8, 8, 9002)
    # A minimum-degree deletion from 16 or 15 blocks has at least nine blocks.
    # Fourteen and thirteen allow an eight-block deletion as well.
    with ThreadPoolExecutor(max_workers=2) as workers:
        longest = workers.submit(layer, 9, 13, 55396, "o8_8.txt")
        layer(9, 16, 0)
        layer(9, 15, 14)
        layer(9, 14, 243, "o8_8.txt")
        longest.result()
    print("PASS. Generated nine-point boundary lists.", flush=True)


def supplement():
    build("reduce")
    build("positive")
    families, jobs = [], []
    for line in (ROOT / "Weights8.txt").read_text().splitlines():
        n, m, *data = map(int, line.split())
        if (n, m, len(data)) != (8, 8, 16):
            raise ValueError("Malformed supplement")
        a, w = tuple(data[:8]), data[8:]
        jobs.append(problem(n, a, w))
        families.append("8 " + " ".join(map(str, a)) + "\n")
    (WORK / "knownA.txt").write_text("".join(families))
    read("knownA.txt", 8, 1416, 8)
    validate("supplement", jobs)
    run("reduce")
    read("o9newA.txt", 9, 3803, 13)
    print("PASS. Reduced the 13-block input for the twenty-block search.", flush=True)


def twenty_one():
    for name in ("augment", "join", "proof"):
        build(name)
    run("augment", 10, 21, "o9_14.txt", "o9_15.txt")
    if set(read("o10_21.txt", 10, 2, 21)) != set(SURVIVORS):
        raise ValueError("Unexpected lower-degree survivors")
    run("join", "o9_13.txt")
    read("join21.txt", 10, 0)
    for i, (a, w) in enumerate(SURVIVORS.items(), 1):
        data = problem(10, a, w)
        name = f"case21_{i}.tree"
        run("proof", "search", name, 200000, input=data)
        run("proof", "check", name, input=data)
    print("PASS. The 21-block augmentations and the two positive trees were checked.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    steps = {"foundation": foundation, "generate": generate,
             "supplement": supplement, "twenty-one": twenty_one}
    parser.add_argument("--only", choices=[*steps, "widened"],
                        help="Run one component using existing prerequisite files")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    if args.only == "widened":
        widened()
    elif args.only:
        steps[args.only]()
        print("Partial run. The prerequisite files were not rebuilt.")
    else:
        for step in steps.values():
            step()
        print("PASS. FC(4,10) is at most 21. Inputs for the twenty-block check are ready.")


if __name__ == "__main__":
    main()
