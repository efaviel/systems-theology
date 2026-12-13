"""Exact checks of the two small-rank reconstruction thresholds."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb


def four_rows(u):
    # e[i xor j] is the number of upper neighbors shared by rows i and j.
    e = (0, 4, 7, 8)
    columns = []
    for i in range(4):
        columns.extend([1 << i] * (3 - u[i]))
        columns.extend([15 ^ (1 << i)] * u[i])
    for i, j in combinations(range(4), 2):
        count = e[i ^ j] - sum(u) + u[i] + u[j]
        assert count >= 0
        columns.extend([(1 << i) | (1 << j)] * count)
    return tuple(sorted(columns))


CASES = (
    (3, 1, 2, (1, 1, 2, 3, 6, 6), (1, 1, 2, 5, 5, 6)),
    (4, 3, 3, four_rows((0, 2, 3, 1)), four_rows((0, 3, 1, 2))),
)


def project(columns, order):
    return tuple(sorted(
        sum(((x >> i) & 1) << j for j, i in enumerate(order)) for x in columns
    ))


@cache
def lower_type(columns, rows):
    return min(project(columns, p) for p in permutations(rows))


def lower_deck(columns, r, size):
    return Counter(lower_type(columns, rows) for rows in combinations(range(r), size))


@cache
def upper_type(columns, r):
    return min(tuple(sorted(
        sum(((x >> i) & 1) << j for j, x in enumerate(order)) for i in range(r)
    )) for order in permutations(columns))


def upper_deck(columns, r, size):
    return Counter(upper_type(p, r) for p in combinations(columns, size))


def joint(columns, r, low, high):
    return Counter(
        upper_type(project(p, rows), low)
        for rows in combinations(range(r), low)
        for p in combinations(columns, high)
    )


def observations(columns, r):
    h = len(columns)
    n = r + h + 2
    assert all(0 < x < (1 << r) for x in columns)
    pairs = {(i, r + j) for i in range(r) for j, x in enumerate(columns) if x >> i & 1}
    pairs |= {(n - 2, v) for v in range(n) if v != n - 2}
    pairs |= {(v, n - 1) for v in range(n) if v != n - 1}

    def profile(card):
        return tuple(sorted(
            (sum((x, y) in pairs for y in card), sum((y, x) in pairs for y in card))
            for x in card
        ))

    intervals = Counter(
        sum((x, z) in pairs and (z, y) in pairs for z in range(n)) for x, y in pairs
    )
    chains = Counter()
    for i, value in enumerate((1, r + h, sum(x.bit_count() for x in columns))):
        for j in range(3):
            chains[i + j] += value * comb(2, j)
    anti = Counter({1: 2})
    for s in range(1 << r):
        eligible = sum(x & s == 0 for x in columns)
        for j in range(eligible + 1):
            anti[s.bit_count() + j] += comb(eligible, j)
    triples = Counter(profile(t) for t in combinations(range(n), 3))
    return chains, intervals, anti, profile(range(n)), triples


def connected(columns, r):
    seen = 1
    while True:
        old = seen
        for c in columns:
            if seen & c:
                seen |= c
        if seen == old:
            return seen == (1 << r) - 1 and all(columns)


def verify(r, a, b, left, right):
    assert len(left) == len(right) and len(left) > r
    assert connected(left, r) and connected(right, r)
    assert lower_type(left, tuple(range(r))) != lower_type(right, tuple(range(r)))
    first = observations(left, r)
    assert first == observations(right, r)
    assert first[3] != tuple(sorted((y, x) for x, y in first[3]))
    for t in range(a + 1):
        x = lower_deck(left, r, t)
        assert x == lower_deck(right, r, t)
        assert sum(x.values()) == comb(r, t)
    for t in range(b + 1):
        x = upper_deck(left, r, t)
        assert x == upper_deck(right, r, t)
        assert sum(x.values()) == comb(len(left), t)
    x, y = (joint(c, r, a + 1, b + 1) for c in (left, right))
    assert x != y
    z = min(x - y)
    print(f"Rank {r}, bounded size {r + len(left) + 2}, agreement through {a+b+1}")
    print("Full opposite-rank restrictions matched", comb(r, a), comb(len(left), b))
    print("First differing colored size", a + b + 2, "type", z, "counts", x[z], y[z])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    for args in CASES:
        verify(*args)

