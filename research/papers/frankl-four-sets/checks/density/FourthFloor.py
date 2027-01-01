"""Rebuild the four extremal examples and check their first two lifts."""
from itertools import combinations


def mask(items):
    return sum(1 << i for i in items)


def order(n):
    return (n * (n - 3) + (8, 10, 10, 12)[n % 4]) // 4


def profile(n, blocks):
    assert all(s.bit_count() == 4 and s < 1 << n for s in blocks)
    return tuple(min(sum(bool(s & mask(q)) for s in blocks)
                     for q in combinations(range(n), i)) for i in range(1, 5))


def seed(n):
    if n == 5:
        return {1 + mask(t) for t in combinations(range(1, 5), 3)}
    if n in (6, 7):
        return {3 + mask((x, y)) for x in (2, 3, 4) for y in range(2, n) if y != x}
    assert n == 8
    return {201, 202, 204, 209, 210, 212, 225, 226, 228, 232, 240}


def negative_balances(n, blocks):
    multiplicities = {
        5: (3, 2, 2, 2, 2), 6: (3, 3, 1, 1, 1, 1),
        7: (771, 771, 132, 132, 132, 8, 8),
        8: (24, 24, 24, 592, 592, 629, 3606, 3606),
    }[n]
    total = [0] * n
    for i, m in enumerate(multiplicities):
        triggers = {s for s in blocks if s & (1 << i)}
        if n == 7 and i in (0, 1):
            triggers.update((7, 11, 19))
        if n == 8 and i in (5, 6, 7):
            triggers.update((224,) if i == 5 else (200, 208, 224))
        assert all(s & (1 << i) for s in triggers)
        test = {s for s in range(1 << n)
                if not s & (1 << i) or any(s & t == t for t in triggers)}
        assert blocks <= test
        assert all(x | y in test for x in test for y in test)
        for k in range(n):
            total[k] += m * sum(1 if s & (1 << k) else -1 for s in test)
    assert max(total) < 0
    return tuple(total)


def lift(n, blocks):
    return blocks | {15 << n} | {(a << n) + (1 << x)
                                 for a in (7, 11) for x in range(n)}


def recurrence(n, values):
    d = (0, *values)
    return tuple(min(d[i] + 2 * i, n + i + d[i - 1], 2 * n + 1)
                 for i in range(1, 5))


if __name__ == "__main__":
    for t in range(5, 9):
        family = seed(t)
        count = len(family)
        start = profile(t, family)
        assert count == order(t) - 1
        print("seed", t, count, start, "balances", negative_balances(t, family))
        d = start
        for j in range(1, 1001):
            n = t + 4 * j
            d = recurrence(n - 4, d)
            count += 2 * (n - 4) + 1
            assert count == order(n) - 1
            assert d == (*(v + 2 * i * j for i, v in enumerate(start[:3], 1)),
                         2 * n - 7)
            if j <= 2:
                family = lift(n - 4, family)
                assert len(family) == count and profile(n, family) == d
                print(" direct", n, count, d)
            if j >= 2:
                assert d[0] >= 7 and d[1] >= n - 2 and d[2] >= n + 3
    print("PASS. Four negative certificates, eight explicit lifts, 4000 recurrence steps.")
