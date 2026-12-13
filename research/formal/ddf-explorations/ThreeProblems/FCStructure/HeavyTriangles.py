"""Seeded star and odd-cycle experiments with exact separator price constraints.

The constructed prices satisfy the relaxation only. A price assignment alone
does not assert a Poonen separator, which is why this tests an inference
from the price inequalities, not an alleged counterexample to Frankl forcing.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random

SEED = 495063731
TRIALS = 2000
rng = Random(SEED)


def key(i, j):
    return (min(i, j), max(i, j))


def sample():
    length = rng.choice([3, 5, 7])
    n = rng.randint(length + 3, 14)
    ring = list(range(2, 2 + length))
    leaves = list(range(length + 2, n))
    edges = {key(i, j) for i, j in zip(ring, ring[1:] + ring[:1])}
    density = rng.choice([0, 0.25, 0.75, 1])
    edges.update(e for e in combinations(ring, 2) if rng.random() < density)
    edges.update((2, i) for i in leaves)
    # Pair 01 is the base. Vertex 2 is the star center.
    mass = rng.choice([F(3, 2), F(7, 4)])
    low = F(3, 16)
    weight = defaultdict(lambda: F(1))
    price = defaultdict(lambda: F(0))
    price[(0, 1), 2] = mass
    for i in ring[1:]:
        price[(0, 1), i] = low
    price[(0, 2), 1] = price[(1, 2), 0] = F(2)
    for i in range(3, n):
        weight[(0, i)] = weight[(1, i)] = F(2)
        if i in ring:
            price[(0, i), 1] = price[(1, i), 0] = F(1)
        else:
            price[(0, i), 1] = price[(1, i), 2] = F(1, 2)
    for edge in edges:
        weight[edge] = mass if 2 in edge else 2 * low
        price[edge, 0] = 1 / weight[edge]
    blocks = [(0, 1, *e) for e in sorted(edges)]
    return n, blocks, price, weight


def check(n, blocks, p, L):
    totals = defaultdict(F)
    for (row, _), v in p.items():
        totals[row] += v
        if v < 0 or totals[row] >= 3:
            raise ValueError("Invalid row budget")
    heavy = Counter()
    hubs = Counter()
    correction = F(0)
    for block in blocks:
        for u in combinations(block, 2):
            q = tuple(i for i in block if i not in u)
            if L[q] > L[u] * sum(p[u, v] for v in q):
                raise ValueError("Invalid pair demand")
        sums = []
        for fourth in block:
            T = tuple(i for i in block if i != fourth)
            r = list(combinations(T, 2))
            inv = [p[s, next(i for i in T if i not in s)] for s in r]
            sums.append((sum(inv), T))
            for j, row in enumerate(r):
                x, y, z = inv[j], inv[(j+1) % 3], inv[(j+2) % 3]
                factor = (y+z) * (1-x/3) + y*z*(12-y-z)/9
                correction += p[row, fourth] * factor
        heavy[sum(t >= 1 for t, _ in sums)] += 1
        hubs[max(sums)[1]] += 1
    if correction >= 9*n*(n-1) or correction <= F(303, 100)*len(blocks):
        raise ValueError("Nonlinear test failed")
    return heavy, max(hubs.values())


def main():
    counts, peak = Counter(), 0
    for _ in range(TRIALS):
        h, u = check(*sample())
        counts.update(h)
        peak = max(peak, u)
    print(f"Seed {SEED}. Checked {TRIALS} families, {sum(counts.values())} blocks.")
    print("Numbers of blocks by heavy-triangle count", sorted(counts.items()))
    print("Maximum number of blocks sharing a highest-price triangle", peak)


if __name__ == "__main__":
    main()
