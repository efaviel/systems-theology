"""What remains in matched groups of pair counts? Python 3.10+, no network."""

import gzip
from fractions import Fraction
from itertools import combinations, product
from math import comb, sqrt
from pathlib import Path
from random import Random
from statistics import mean

from ibm_analysis import MASKS, TAU, WORDS, read_counts

ORDERED = Path(__file__).with_name("ibm-words.txt.gz")
SIZES = (4, 16, 64, 256, 1024)


def signs(word):
    """Three singleton signs, followed by the three complementary pair signs."""
    return tuple((-1) ** ((word & m).bit_count()) for m in (4, 2, 1, *MASKS))


SIGNS = tuple(signs(w) for w in range(8))


def compress(words, size):
    """Each of these six sums can be read from a pair table."""
    if not words or len(words) % size:
        raise ValueError("Incomplete group")
    return [
        tuple(map(sum, zip(*(SIGNS[w] for w in words[i : i + size]), strict=True)))
        for i in range(0, len(words), size)
    ]


def estimate(groups, size):
    """Estimate the empirical rate of odd parity. No access to words here."""
    n = len(groups) * size
    if len(groups) < 2:
        raise ValueError("One pooled table does not determine the rate")
    total = tuple(map(sum, zip(*groups, strict=True)))

    def dot(row):
        return sum(row[i] * row[i + 3] for i in range(3))

    cross = sum(map(dot, groups))
    return Fraction(1, 2) - Fraction(
        (n - 1) * cross - (size - 1) * dot(total), 6 * n * (n - size)
    )


def upper(n, size):
    """Variance bound on the odd rate conditional on any fixed list."""
    return Fraction((size - 1) * (n - 1) ** 2, 2 * n * (n - 3) * (n - size))


def rate(words):
    return Fraction(sum(w.bit_count() % 2 for w in words), len(words))


def test():
    # All parity moves through three shots require a negative count.
    for n in (1, 2, 3, 4):
        seen = {}
        for words in product(range(8), repeat=n):
            code = tuple(map(sum, zip(*(SIGNS[w] for w in words), strict=True)))
            seen.setdefault(code, set()).add(tuple(sorted(words)))
        if max(map(len, seen.values())) != (1 if n < 4 else 2):
            raise ArithmeticError("Wrong first collision")
    # Unordered partitions into two groups. Enumerate randomization exactly.
    for n in (4, 6, 8):
        for items in (list(range(n)), [0] * (n - 1) + [7], [0, 7] * (n // 2), [0] * n):
            m = n // 2
            vals = []
            for ix in combinations(range(n), m):
                seq = [items[i] for i in ix] + [
                    items[i] for i in range(n) if i not in ix
                ]
                vals.append(estimate(compress(seq, m), m))
            if len(vals) != comb(n, m) or mean(vals) != rate(items):
                raise ArithmeticError("Biased group estimator")
            if mean((v - rate(items)) ** 2 for v in vals) > upper(n, m):
                raise ArithmeticError("Invalid variance bound")
    # Sharp scalar energy examples, all singletons, pairs, and the total.
    for s in range(3, 8):
        z = {0: s - 2, **{1 << i: -1 for i in range(s - 1)}}
        h = max(
            abs(sum(c for w, c in z.items() if (w & m) == a))
            for m in range(1 << (s - 1))
            if m.bit_count() <= 2
            for a in {w & m for w in z}
        )
        if h != 1 or sum(v * v for v in z.values()) != (s - 2) ** 2 + s - 1:
            raise ArithmeticError("Incorrect scalar extremizer")
    print(
        "Exact checks passed for small fibers, group means, variance and five extremizers."
    )


def records():
    blocks = read_counts()
    with gzip.open(ORDERED, "rt", encoding="ascii") as f:
        for i in range(3):
            for j, (key, hist) in enumerate(blocks[f"main{i}"].items()):
                line = f.readline().strip()
                if (
                    len(line) != 8192
                    or tuple(line.count(str(w)) for w in range(len(WORDS))) != hist
                ):
                    raise ValueError(f"Shot counts differ in main{i}, row {j}")
                yield i, j, key, [int(x) for x in line]
        if f.readline():
            raise ValueError("Extra trials")


def replay():
    # One fixed shuffle per circuit. The same order is nested across sizes.
    by_size = {m: {} for m in SIZES}
    truth = {}
    for i, j, key, words in records():
        row = (i, *key)
        truth[row] = rate(words)
        Random(730000 + 36 * i + j).shuffle(words)
        for m in SIZES:
            by_size[m][row] = estimate(compress(words, m), m)

    def gap(data, t):
        return mean(data[i, t, 2, "Z+"] - data[i, t, 1, "Z+"] for i in range(3))

    print("Odd rates in percentage points, 108 main circuits. Gaps on Z+.")
    print("size  groups    RMSE   RMS cap     gaps at tau=0.20,0.10,0.05")
    for size, data in by_size.items():
        rmse = sqrt(mean((truth[k] - data[k]) ** 2 for k in truth))
        print(
            f"{size:4} {8192 // size:7} {100 * rmse:7.3f} {100 * sqrt(upper(8192, size)):9.3f}     ",
            " ".join(f"{100 * gap(data, t):7.3f}" for t in TAU),
        )
    print("Full words".ljust(37), " ".join(f"{100 * gap(truth, t):7.3f}" for t in TAU))


if __name__ == "__main__":
    test()
    replay()
