"""Check the local link tables and regenerate the ten-label upper covers."""

import argparse
from collections import Counter
from functools import cache, reduce
import gzip
from itertools import combinations, permutations, product
import json
from operator import or_
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def check_record(record):
    """Test one allocation with a common positive integer denominator."""
    triples = tuple(record["J"])
    require(len(set(triples)) == len(triples) in (3, 4, 5), triples)
    require(all(type(t) is int and t > 0 and t.bit_count() == 3 for t in triples))
    n = max(triples).bit_length()
    require(reduce(or_, triples) == (1 << n) - 1, triples)
    eligible = [x for x in range(1 << n) if all(t & x != t for t in triples)]
    if "X" in record:
        require(record["X"] == eligible)
        masses = dict(zip(eligible, record["p"], strict=True))
    else:
        masses = {x: record["p"] for x in eligible}
    den = sum(masses[0])
    require(den > 0)
    for row in masses.values():
        require(len(row) == len(triples) and sum(row) == den)
        require(all(type(w) is int and w >= 0 for w in row))
    checks = 0
    # Four states per point encode B contained in S contained in y.
    for state in product(range(4), repeat=n):
        y, s, b = (sum(1 << j for j, v in enumerate(state) if v >= level)
                   for level in (1, 2, 3))
        if not s or any(t & y == t and t & s != s for t in triples):
            continue
        cost = 0
        for j, t in enumerate(triples):
            a = t & s
            while a:
                if b & a == b and y ^ a in masses:
                    cost += masses[y ^ a][j]
                a = (a - 1) & t & s
        require((1 + b.bit_count()) * cost <= den * (s.bit_count() + bool(b)),
                triples, y, s, b)
        checks += 1
    return checks


@cache
def key(triples):
    """Complete invariant under permutations of the used points and triples."""
    support = reduce(or_, triples)
    points = [1 << j for j in range(support.bit_length()) if support >> j & 1]
    return min(tuple(sorted(tuple(bool(t & point) for t in order)
                            for point in points)) for order in permutations(triples))


def shapes(neighbors, k):
    """All required types obtained by fixing the pair and then the leaves."""
    need = set()
    if k == 4:
        need.update((key((19, 21, 26, 28)), key((37, 42, 52, 56))))
    if k <= neighbors - 2:
        need.add(key(tuple(3 | (1 << j) for j in range(2, k + 2))))
    star = tuple(3 | (1 << j) for j in range(2, k + 1))
    # Two leaves of the exception can be used or unused by the star.
    for used in range(3):
        if 2 - used > neighbors - k - 1:
            continue
        leaves = list(range(2, 2 + used)) + list(range(k + 1, k + 3 - used))
        extra = 1 + sum(1 << j for j in leaves)
        need.add(key(tuple(sorted(star + (extra,)))))
    return need


def local():
    records = json.loads((DATA / "units.json").read_text(encoding="utf-8"))
    proofs = {key(tuple(sorted(row["J"]))) for row in records}
    checks = sum(map(check_record, records))
    require(len(records) == len(proofs) == 15 and checks == 102214)
    print("Source-dependent unit certificates", len(records), "inequalities", checks)
    prior = [(7,)]
    used = set()
    for k in range(2, 6):
        extensions = {}
        for row in prior:
            support = reduce(or_, row)
            choices = [1 << j for j in range(support.bit_length()) if support >> j & 1]
            choices += [1 << (support.bit_length() + j) for j in range(3)]
            for a, b, c in combinations(choices, 3):
                t = a | b | c
                if t not in row:
                    new = tuple(sorted(row + (t,)))
                    extensions[key(new)] = new
        prior = []
        count = Counter()
        for label, row in extensions.items():
            if label in proofs:
                used.add(label)
                count["direct"] += 1
            elif any(key(sub) in proofs for j in range(3, k) for sub in combinations(row, j)):
                count["inherited"] += 1
            else:
                prior.append(row)
        if k >= 4:
            require({key(row) for row in prior} == shapes(8, k), k, prior)
        print("triple count", k, "extensions", len(extensions), "direct", count["direct"],
              "inherited", count["inherited"], "uncovered", len(prior))
    require(used == proofs)


def pointed_tables():
    for prefix, n, sizes in (("link", 9, (4, 5, 6, 7)), ("wide", 9, (5, 6, 7)),
                             ("ten", 10, (7, 8))):
        for k in sizes:
            path = DATA / f"{prefix}{k}.txt"
            seen = set()
            for line in path.read_text(encoding="ascii").splitlines():
                size, *edges = map(int, line.split())
                require(size == k == len(edges) == len(set(edges)), line)
                bit = 1 << (n - 1)
                require(all(bit < e < 2 * bit and e.bit_count() == 4 for e in edges), line)
                seen.add(key(tuple(sorted(e ^ bit for e in edges))))
            need = shapes(n - 1, k)
            require(need <= seen, path.name, "missing pointed pattern")
            print(path.name, "required", len(need), "supplied", len(seen))


def replay(executable):
    args = [str(executable)]
    sibling = HERE.parent / "replay"
    if sibling.exists():
        args.append(str(sibling / "data"))
        print("Checking bundled tables and ../replay/data")
    else:
        print("Standalone run checking bundled tables only")
    print("Beginning exhaustive augmentation", flush=True)
    streams = ("earlier", "nineteen", "pre6", "nine12", "low18")
    with subprocess.Popen(args, cwd=DATA, stdin=subprocess.PIPE) as child:
        with child.stdin as pipe:
            for name in streams:
                with gzip.open(DATA / f"{name}.txt.gz", "rb") as source:
                    shutil.copyfileobj(source, pipe, length=65536)
        if child.wait():
            raise RuntimeError("C++ verification failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path, help="use a precompiled bases.cpp")
    opts = parser.parse_args()
    local()
    pointed_tables()
    if opts.exe:
        replay(opts.exe.resolve())
        return
    compiler = os.getenv("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not compiler:
        raise RuntimeError("Set CXX to a C++20 compiler or supply --exe")
    with tempfile.TemporaryDirectory(dir=HERE) as directory:
        exe = Path(directory) / ("bases.exe" if os.name == "nt" else "bases")
        env = dict(os.environ, TMP=directory, TEMP=directory, TMPDIR=directory)
        subprocess.run([compiler, "-std=c++20", "-O3", str(HERE / "bases.cpp"),
                        "-o", str(exe)], cwd=HERE, env=env, check=True)
        replay(exe)


if __name__ == "__main__":
    main()
