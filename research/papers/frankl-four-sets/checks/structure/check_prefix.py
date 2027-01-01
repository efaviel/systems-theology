"""Check the additional local allocations used for the unique leading four-set.
Run with python -B check_prefix.py. Only the standard library is needed.
"""
from fractions import Fraction as Q
from itertools import combinations

centres = inequalities = rows = 0


def local(links, masses, price, total):
    global centres, inequalities
    centres += 1
    links = list(map(set, links.split()))
    assert len(links) == len(masses) and min(masses) >= 0 and sum(masses) == total
    vertices = sorted(set.union(*links))
    for k in range(1, len(vertices) + 1):
        for S in map(set, combinations(vertices, k)):
            if any(D < S for D in links):
                continue
            lhs = sum(a * ((1 << len(D & S)) - 1) for D, a in zip(links, masses))
            rhs = sum(price[t] for t in S)
            assert lhs <= rhs, (links, masses, S, lhs, rhs)
            inequalities += 1


def split(k, mass, prices, cap=None):
    """Uniform mass on k triples. Prices are the three smallest neighbor prices."""
    global rows
    rows += 1
    l, m, h = sorted(prices)
    cap = k if cap is None else cap
    assert mass <= l
    assert (1 + Q(2 * cap, k)) * mass <= l + m
    assert (3 + Q(4, k)) * mass <= l + m + h


def restricted():
    # s=0. The c-link at d is absent from all old triples.
    p = dict(a=85, b=148, x=107, c=112, d=140)
    local('bd xab', [76, 36], p, 112)
    local('bc xab', [68, 32], p, 100)
    split(3, 40, (112,) * 3)
    # s=1. Omitted pure y, anchors b,z.
    p = dict(a=16, x=16, b=21, z=19, y=12)
    local('ab byz', [Q(21, 2), Q(11, 2)], p, 16)
    local('ax yz', [Q(32, 3), Q(31, 3)], p, 21)
    local('bz', [12], p, 12)
    local('by', [10], p, 10)
    split(3, 9, (16,) * 3)
    # At z in the modified monotone offer.
    p = dict(a=18, b=18, c=24, x=12, y=15, u=12, v=12, w=12)
    for T in ('abx', 'uvw'):
        local('cy abc ' + T, [Q(57, 5), Q(24, 5), Q(24, 5)], p, 21)


def hubs():
    p = dict(a=3, b=3, x=2, c=4)
    local('abx abc', [Q(13, 20), Q(23, 20)], p, Q(9, 5))
    for t in ('abx', 'abc'):
        local(t, [Q(8, 7)], p, Q(8, 7))
        local(t, [1], dict(p, c=2), 1)
        # For B present and d>0 every price in the table is at least 11/4
        # on a,b,x,c. In a,b positions use the stronger lower bound 31/8.
        local(t, [Q(4, 3)], dict(a=Q(31, 8), b=Q(31, 8), x=Q(11, 4), c=4), Q(4, 3))
    split(3, 2, (3,) * 3)
    split(3, Q(5, 3), (2, 3, 3))
    # (d, uncovered list, one-arm list, two-arm price, c excludes a low point)
    table = [
        (1, [], [Q(13, 3)], Q(29, 6), False),
        (2, [], [Q(13, 4)] * 2, Q(7, 2), False),
        (2, [Q(5, 2)], [], Q(15, 4), False),
        (3, [Q(13, 6)], [3], Q(7, 2), True),
        (3, [Q(11, 4)], [Q(13, 4)], Q(19, 5), False),
    ]
    for d, bare, single, t, missing in table:
        q = bare + single + [t] * 4
        # At c the worst pair in the fourth row uses the uncovered point.
        if missing:
            assert 3 * 2 <= q[1] + q[2]
        split(d, 2, q[:3], d - 1 if missing else d)
        for j, value in enumerate(q[:-3]):
            others = (q[:j] + q[j + 1:])[:3]
            if j < len(bare) and d == 3 and not missing:
                # The six triples at the uncovered point have pair multiplicity at most four.
                split(6, value, others, 4)
            else:
                arm = 0 if j < len(bare) else Q(8, 7) if j < len(bare) + len(single) else Q(9, 5)
                split(3, value - arm, others)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    restricted()
    hubs()
    print(centres, 'link allocations,', inequalities, 'nonempty tests,', rows, 'uniform split checks')
