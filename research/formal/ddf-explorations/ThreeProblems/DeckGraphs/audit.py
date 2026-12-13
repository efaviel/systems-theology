"""Check the coverage of every rank split independently by Burnside's lemma."""

from collections import Counter
from functools import cache
from math import factorial, gcd, prod
from pathlib import Path
import sys

from verify import CASES, NINE


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for i in range(1, min(n, cap or n) + 1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


@cache
def cycle_types(n):
    def count(p):
        return factorial(n) // prod(factorial(t) * i**t for i, t in Counter(p).items())
    return [(p, count(p)) for p in partitions(n)]


@cache
def total(a, b):
    weighted = sum(x*y*(1 << sum(gcd(i, j) for i in p for j in q))
                   for p, x in cycle_types(a) for q, y in cycle_types(b))
    group = factorial(a)*factorial(b)
    assert weighted % group == 0
    return weighted // group


def active(a, b):
    return total(a, b) - total(a-1, b) - total(a, b-1) + total(a-1, b-1)


def main(files):
    if not __debug__:
        raise ValueError("Run without -O")
    cells, matches, extra = {}, [], []
    expected = {4: (5, 7), 5: (6, 9), 6: (7, 11), 7: (12, 13), 8: (13, 14)}
    for path in files:
        for line in Path(path).read_text(encoding="utf-8-sig").splitlines():
            if line.startswith("k n ") or not line:
                continue
            if line.startswith("MATCH "):
                dims, left, right = line.split("|")
                k, a, b = map(int, dims.split()[1:])
                assert a == 6 and (b == k or (k, b) == (9, 10))
                target = extra if (k, b) == (9, 10) else matches
                target.append((k, tuple(map(int, left.split())), tuple(map(int, right.split()))))
                continue
            k, n, a, b, count, ties, duals, hits = map(int, line.split()[:8])
            assert n == a+b and 1 <= a <= b
            assert (k, n, a) not in cells
            assert count == active(a, b), (k, n, a, b, count, active(a, b))
            assert ties >= hits and duals == 0
            if (k, n, a) == (9, 16, 6):
                assert hits == 7
            else:
                assert hits == sum(t == k and len(m) == a and b == k for t, m, _ in CASES)
            cells[k, n, a] = count
    if any(k == 9 for k, _, _ in cells):
        expected[9] = (15, 15)
    must = {(k, n, a) for k, (lo, hi) in expected.items()
            for n in range(lo, hi+1) for a in range(1, n//2+1)}
    if extra or any(n == 16 for _, n, _ in cells):
        must.update((9, 16, a) for a in range(1, 7))
        assert len(set(extra)) == len(extra) == 7
        assert NINE in extra
        print("Extended search at active order 16, smaller rank at most 6, passed.")
    assert set(cells) == must, set(cells) ^ must
    assert sorted(matches) == sorted(CASES)
    for k, (lo, hi) in expected.items():
        for n in range(lo, hi+1):
            print(f"k={k} active order={n} types={sum(cells[k, n, a] for a in range(1, n//2+1))}")
    print(f"PASS {len(cells)} rank splits and {len(matches)+len(extra)} witness pairs")


if __name__ == "__main__":
    main(sys.argv[1:])
