"""Short orders for the first-block argument. Keep check_prefix.py beside this file."""
from fractions import Fraction as Q
from itertools import product
import check_prefix as check


def m(n):
    return (n * (n - 3) + (4, 6, 6, 8)[n % 4]) // 4


def count():
    for n, expected in [(13, (6, 10, 15, 19)), (14, (6, 12, 16, 21)), (16, (6, 13, 19, 25))]:
        assert tuple(m(n) - m(n - i) for i in range(1, 5)) == expected
        assert m(n - 4) - m(n - 5) == 4
        assert m(n - 3) - m(n - 4) >= 4
        if expected[1] == n - 3:
            assert m(n - 6) - m(n - 7) >= 3
    cases = 0
    for t, e, r, j in product(range(2, 6), range(2), range(3), range(7)):
        excess = t + e + r - j - 5
        if excess < 0 or (t == 5 and j < 3):
            continue
        cases += 1
        if t >= 3 and not j and excess <= 1:
            continue
        if e and r == 2:
            assert t >= 4 or (not excess and j == t - 2)
            continue
        assert (t, j, excess, e + r) == (4, 1, 0, 2)
    return cases


def tests():
    # An old anchor uses three links even in the presence of price 15.
    check.split(3, 10, (15, 15, 15))
    # Full stars with d=2 leave at least two entirely internal links.
    check.split(2, Q(7, 2) - Q(9, 5), (Q(7, 2),) * 3)
    # If only one arm is used, c may occur again on three H-links.
    check.local('abc', [1], dict(a=3, b=3, c=1), 1)
    check.split(3, 2, (3, 3, 3))
    # At a pure tip, the final increase to 15 uses its pair alone.
    for a in range(21, 25):
        check.local('ab', [15], dict(a=a, b=45-a), 15)
    for graph in ['01 02 03 12', '01 02 03 14', '01 02 03 45']:
        graph, weights = graph.split(), [2, 2, 4, 4]
        degree = {v: sum(m for e, m in zip(graph, weights) if v in e)
                  for v in set(''.join(graph))}
        assert degree['0'] == 8
        assert max(degree[v] for v in degree if v != '0') <= 6
        assert all(degree[u] + degree[v] + m <= 16
                   for (u, v), m in zip(graph, weights))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(count(), 'count profiles before direct exclusions')
    tests()
    print(check.centres, 'allocations,', check.inequalities, 'nonempty tests,',
          check.rows, 'uniform split bounds, 3 graph patterns')
