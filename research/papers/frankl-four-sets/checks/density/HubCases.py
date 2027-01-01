"""Replay small hub allocations with exact arithmetic. Run python -B HubCases.py."""
from fractions import Fraction as Q
from itertools import combinations

counts = [0, 0]


def check(links, mass, price):
    """Every admissible test on the union of the selected link sets."""
    counts[0] += 1
    links = [set(t) for t in links]
    assert len(mass) == len(links) and min(mass) >= 0 and sum(mass) > 0
    points = sorted(set.union(*links))
    for size in range(1, len(points) + 1):
        for selection in combinations(points, size):
            s = set(selection)
            if any(t < s for t in links):
                continue
            counts[1] += 1
            lhs = sum(((1 << len(t & s)) - 1) * p for t, p in zip(links, mass))
            rhs = sum(price[i] for i in s)
            assert lhs <= rhs, (links, mass, price, s, lhs, rhs)


def block(B, D, scale, masses, single_low):
    edges = ['abx', 'abc', B, D]
    marks = 'abxc'
    mass = {i: [Q(u, scale) for u in row] for i, row in zip(marks, masses)}
    w = {i: sum(mass[i]) for i in marks}
    assert w['a'] + w['b'] + max(w['x'], w['c']) <= 16
    if D:
        assert all(w[i] >= v for i, v in zip(marks, (3, 3, 2, 4)))
    else:
        assert all(w[i] >= v for i, v in zip(marks, (3, 3, 2, 2)))
    outside = set(B + D) - set(marks)
    for low in sorted(outside) if single_low else [None]:
        prices = dict(w)
        prices.update({j: 2 if j == low else 3 for j in outside})
        for i in marks:
            check([t.replace(i, '') for t in edges if i in t], mass[i], prices)


def main():
    # B intersects the two virtual triples in bx, bc, or bxc.
    # Every overlap with D is represented. At most one exterior price is two.
    data = {
        'bx': (4, ((8, 9), (6, 9, 4), (10, 4), (12, 4))),
        'bc': (16, ((26, 36), (26, 28, 16), (44,), (41, 9, 14))),
        'bxc': (3, ((7, 8), (6, 7, 3), (9, 4), (9, 3, 3))),
    }
    for tag, (d, masses) in data.items():
        m = 4 - len(tag)
        B = tag + 'uv'[:m]
        for overlap in range(m + 1):
            D = 'c' + 'uv'[:overlap] + 'ijk'[overlap:]
            assert len(B) == len(D) == 4 and len((set(B) & set(D)) - {'c'}) == overlap
            block(B, D, d, masses, True)
    # The two choices with d_H(c)=0. Scale the unit-price no-U tests by three.
    block('bxuv', '', 16, ((30, 24), (21, 24, 18), (33, 18), (39,)), False)
    block('bxcu', '', 29, ((51, 51), (42, 42, 27), (60, 33), (60, 33)), False)
    print('extra edge', *counts)
    # Old star allocations. Weights at c here denote only the reserved prices.
    base = dict(a=3, b=3, x=2, c=4)
    check(['bx', 'bc'], [1, 2], base)
    check(['ax', 'ac'], [1, 2], base)
    check(['ab'], [2], base)
    check(['abx', 'abc'], [Q(13, 20), Q(23, 20)], base)
    check(['abx', 'abc'], [Q(3, 4)] * 2, dict(base, c=Q(3, 2)))
    check(['abx'], [1], base)
    check(['abc'], [1], dict(base, c=1))
    print('total centers and inequalities', *counts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
