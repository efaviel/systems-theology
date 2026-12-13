"""Exact small-order experiment and an order-33 return to a flipped bit.

Use python -I -B KContinuum/GreedyChecks.py. This tests greatest gain over
all legal 01-preserving flips. See GreedyBound.txt for a restricted rule
with a proved quadratic bound.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import lcm


def scores(n):
    # Same telescoping formula as KSearch/BoundedSearch.py. For a fixed n,
    # each score equals L*(K - n + 3/2). The scale L includes all factors.
    L = 4 * lcm(*range(1, n + 1)) ** 2

    @lru_cache(None)
    def score(x):
        ps = [1] + [i + 2 for i in range(n - 3) if x >> i & 1] + [n - 1]
        k = len(ps)
        s = sum(ps)
        d = s - k * (k + 1) // 2
        v = k * (k - 1) * L // 4
        for i, p in enumerate(ps[:-1]):
            g = k * (k - 1)
            v += (2 * d * (s - d) - g * s) * (L // (g * (p + k)))
            k -= 1
            d -= k * (ps[i + 1] - p - 1)
        return F(v, s)

    def best(x):
        neighbors = [x ^ (1 << i) for i in range(n - 3)]
        peak = max(map(score, neighbors))
        return [] if peak <= score(x) else [y for y in neighbors if score(y) == peak]

    return best


def small(n):
    best = scores(n)

    @lru_cache(None)
    def walk(x):
        # The union of all bit masks below x lets us check every tie.
        used = length = 0
        for y in best(x):
            changed, steps = walk(y)
            if changed & (x ^ y):
                raise ArithmeticError(("repetition", n, x, y))
            used |= changed | (x ^ y)
            length = max(length, steps + 1)
        return used, length

    count = 1 << (n - 3)
    longest = max(walk(x)[1] for x in range(count))
    if longest != n - 3:
        raise ArithmeticError(("length", n, longest))
    return count


def witness():
    n = 33
    best = scores(n)
    x = sum(1 << (j - 2) for j in range(27, 32))
    flips = [7, 31, 30, 29, 28, 27, 6, 5, 4, 3, 2, 7]
    for j in flips:
        y = x ^ (1 << (j - 2))
        if best(x) != [y]:
            raise ArithmeticError(("nonunique best", x, j, best(x)))
        x = y
    if best(x):
        raise ArithmeticError(("nonterminal", x))
    return flips


if __name__ == "__main__":
    print("PASS through n=17, starts", sum(small(n) for n in range(4, 18)))
    print("PASS n=33, unique successive best flips", witness())
