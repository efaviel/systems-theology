"""Replay all four-edge robust patterns using an independent integer oracle.

The source oracle is FCPositive/proof.cpp. Its only mathematical change is
subtracting the full-minus-empty boundary score for each generator from the
per-subset cost. The audit also enumerates all legal equality partitions of
the endpoints of four labelled simple edges.

Run with the native Python interpreter from FCAsym. A C++20 clang++ on PATH
is required. Generated binaries and branch trees stay under FCAsym/.build.
"""
from itertools import combinations, permutations, product
from pathlib import Path
from collections import Counter
import os
import subprocess


FOUR = [
    (5, [13, 19, 21, 25], [3, 1, 2, 2, 2]),
    (5, [7, 13, 19, 25], [3, 2, 2, 2, 2]),
    (6, [35, 37, 41, 49], [4, 2, 2, 2, 2, 4]),
    (6, [21, 25, 35, 49], [4, 2, 1, 1, 3, 3]),
    (6, [7, 13, 25, 35], [3, 2, 2, 2, 1, 1]),
    (6, [7, 11, 13, 49], [3, 2, 2, 2, 1, 1]),
    (7, [13, 19, 35, 67], [5, 4, 2, 2, 2, 2, 2]),
    (7, [13, 49, 67, 97], [5, 2, 2, 2, 2, 3, 3]),
    (7, [11, 21, 35, 81], [5, 3, 2, 2, 3, 2, 2]),
    (8, [13, 25, 97, 131], [5, 2, 2, 3, 2, 2, 2, 2]),
]

THREE = [
    (4, [11, 13, 14], [2, 2, 2, 3]),
    (5, [19, 25, 22], [3, 3, 2, 2, 4]),
    (6, [35, 38, 56], [9, 15, 11, 9, 9, 19]),
]


CONTINUATIONS = [
    (7, [7, 11, 19, 100], [8, 8, 7, 5, 5, 3, 3]),
    (6, [7, 11, 19, 44], [4, 4, 4, 4, 1, 2]),
    (5, [7, 11, 19, 28], [2, 2, 2, 2, 2]),
    (8, [7, 25, 97, 134], [11, 7, 7, 5, 5, 5, 5, 4]),
    (8, [7, 25, 97, 138], [5, 5, 3, 5, 3, 1, 1, 3]),
    (7, [7, 14, 25, 97], [5, 4, 4, 4, 2, 1, 1]),
    (7, [7, 25, 42, 97], [2, 2, 1, 2, 1, 2, 1]),
    (9, [7, 25, 97, 386], [19, 13, 9, 9, 9, 9, 9, 6, 6]),
]


CUBIC = [
    (5, [7, 11, 28], [4, 4, 5, 5, 3]),
    (8, [7, 25, 50, 196], [5, 5, 3, 3, 5, 3, 1, 1]),
    (7, [7, 25, 50, 100], [2, 2, 2, 1, 2, 2, 1]),
    (7, [7, 25, 26, 100], [6, 6, 4, 5, 5, 1, 1]),
    (6, [7, 25, 44, 50], [1, 1, 1, 1, 1, 1]),
    (7, [7, 11, 52, 88], [4, 4, 5, 5, 5, 3, 3]),
    (6, [7, 11, 52, 56], [4, 4, 5, 5, 4, 4]),
]

MARKED = [
    (9, [7, 56, 67, 140, 304], [14, 14, 20, 20, 14, 14, 9, 13, 9]),
    (9, [7, 35, 76, 152, 304], [4, 4, 5, 5, 5, 5, 3, 3, 3]),
    (10, [7, 35, 76, 152, 784], [24, 24, 34, 33, 25, 15, 22, 19, 12, 12]),
]


def partitions(unassigned, next_label):
    if not unassigned:
        yield ()
        return
    for label in range(next_label + 1):
        for tail in partitions(unassigned - 1, max(label + 1, next_label)):
            yield (label,) + tail


def degrees(edges):
    return Counter(v for e in edges for v in e)


def isomorphic(left, right):
    first, second = degrees(left), degrees(right)
    if sorted(first.values()) != sorted(second.values()):
        return False
    classes = sorted(set(first.values()))
    source = [[v for v, k in first.items() if k == d] for d in classes]
    targets = [[v for v, k in second.items() if k == d] for d in classes]
    for blocks in product(*(permutations(part) for part in targets)):
        mapping = {v: w for a, b in zip(source, blocks) for v, w in zip(a, b)}
        if {tuple(sorted((mapping[u], mapping[v]))) for u, v in left} == right:
            return True
    return False


def check_completeness():
    models = []
    for n, generators, _ in FOUR:
        assert all(g & 1 and g.bit_count() == 3 for g in generators)
        models.append({tuple(i - 1 for i in range(1, n) if (g >> i) & 1)
                       for g in generators})
    models.append({(0, 1), (2, 3), (4, 5), (6, 7)})
    counts = [0] * len(models)
    for p in partitions(8, 0):
        edges = {tuple(sorted((p[i], p[i + 1]))) for i in (0, 2, 4, 6)}
        if len(edges) < 4 or any(x == y for x, y in edges):
            continue
        matches = [i for i, m in enumerate(models) if isomorphic(edges, m)]
        if len(matches) != 1:
            raise AssertionError((edges, matches))
        counts[matches[0]] += 1
    assert counts == [192, 48, 16, 192, 192, 32, 32, 96, 48, 24, 1]
    print("Every legal endpoint partition has a unique model.", sum(counts))



def canonical_triples(edges):
    vertices = sorted({v for edge in edges for v in edge})
    deg = degrees(edges)
    groups = [[v for v in vertices if deg[v] == d]
              for d in sorted(set(deg.values()), reverse=True)]
    best = None
    for parts in product(*(permutations(group) for group in groups)):
        order = [v for part in parts for v in part]
        form = tuple(sorted(sum(1 << order.index(v) for v in edge)
                            for edge in edges))
        if best is None or form < best:
            best = form
    return best


def check_continuations():
    bases = [
        ([(0, 1, 2), (0, 1, 3), (0, 1, 4)], {0, 1}),
        ([(0, 1, 2), (0, 3, 4), (0, 5, 6)], {0}),
    ]
    models = [canonical_triples([tuple(i for i in range(n) if g >> i & 1)
                                 for g in generators])
              for n, generators, _ in CONTINUATIONS]
    assert len(set(models)) == len(models)
    counts = [0] * len(models)
    for base, core in bases:
        vertices = {v for edge in base for v in edge}
        fresh = tuple(range(max(vertices) + 1, max(vertices) + 3))
        for incumbents in range(1, 4):
            for part in combinations(sorted(vertices - core), incumbents):
                edge = part + fresh[:3-incumbents]
                counts[models.index(canonical_triples(base + [edge]))] += 1
    assert counts == [3, 3, 1, 3, 12, 12, 8, 6], counts
    print("Every rooted continuation has a unique model.", sum(counts))

def compile_oracle(base):
    scratch = base / ".build"
    scratch.mkdir(exist_ok=True)
    original = base.parent / "FCPositive" / "proof.cpp"
    source = original.read_text()
    token = "            cost[a]=t;"
    if source.count(token) != 1:
        raise ValueError("The per-subset cost change needs a fresh source review")
    replacement = "            for(int g : family) t -= int((a & g) == g) - int((a & g) == 0);"
    cpp = scratch / "RobustAlternate.cpp"
    cpp.write_text(source.replace(token, replacement + "\n" + token))
    exe = scratch / "RobustAlternate.exe"
    env = os.environ | {"TMP": str(scratch), "TEMP": str(scratch)}
    subprocess.run(["clang++", "-std=c++20", "-O2", "-I", str(original.parent),
                    str(cpp), "-o", str(exe)], cwd=scratch, env=env, check=True)
    return exe


def replay(exe, entries, label, mode=1):
    for i, (n, generators, weights) in enumerate(entries):
        assert len(weights) == n and all(w > 0 for w in weights)
        assert all(g < 1 << n and g.bit_count() == 3 for g in generators)
        data = " ".join(map(str, [n, len(generators), *generators, *weights]))
        tree = exe.parent / f"robust-{label}-{i}.tree"
        for args in (["search", str(tree), "500000", str(mode)], ["check", str(tree)]):
            result = subprocess.run([str(exe), *args], input=data, text=True,
                                    capture_output=True, check=True)
            assert result.stdout.startswith("PASS nodes "), result.stdout
        print(label, i, result.stdout.strip())


def check_tight_rows(n, generators, mults):
    scores = [0] * n
    bound = 0
    for i in range(n):
        family = [s for s in range(1 << n) if not (s >> i) & 1 or
                  any((g >> i) & 1 and (s & g) == g for g in generators)]
        for s in family:
            for j in range(n):
                scores[j] += mults[i] * (1 if (s >> j) & 1 else -1)
            bound += mults[i] * sum(int((s & g) == g) - int((s & g) == 0)
                                    for g in generators)
    assert scores == [0] * n and bound > 0, (scores, bound)
    print("Zero rows with positive pooled generator boundary.", n, bound)


if __name__ == "__main__":
    check_completeness()
    check_continuations()
    alternate = compile_oracle(Path(__file__).resolve().parent)
    replay(alternate, FOUR, "four")
    replay(alternate, THREE, "three")
    replay(alternate, CONTINUATIONS, "continuation")
    replay(alternate, CUBIC, "cubic")
    replay(alternate, MARKED[:2], "marked")
    replay(alternate, MARKED[2:], "long", mode=0)
    check_tight_rows(5, [25, 26, 28], [1, 1, 1, 6, 6])
    check_tight_rows(7, [73, 70, 112], [9, 9, 9, 9, 9, 9, 32])
    check_tight_rows(9, [7, 25, 98, 388], [8, 8, 8, 3, 3, 3, 3, 3, 3])
    cutoff = max(49 * 2**n * (sum(w) + 4) for n, _, w in FOUR)
    assert cutoff == 301056
    print("Common finite-defect threshold for the ten models.", cutoff)
    cutoff = max(49 * 2**n * (sum(w) + 4) for n, _, w in CONTINUATIONS)
    assert cutoff == 2333184
    print("Common finite-defect threshold for the continuations.", cutoff)
    cutoff = max(49 * 2**n * (sum(w) + len(g)) for n, g, w in THREE + CUBIC + MARKED)
    assert cutoff == 11289600
    print("Common finite-defect threshold for the sharp count.", cutoff)

