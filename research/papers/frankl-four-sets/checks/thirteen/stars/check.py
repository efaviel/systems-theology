"""Integer replay for two stars on thirteen labels. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
counts = Counter()
tests = Counter()


def check(name, weights, links, masses, target):
    """Mass ratios are normalized to the required center weight."""
    assert len(links) == len(masses) == len(set(links))
    assert type(target) is int and target > 0
    assert all(type(m) is int and m > 0 for m in masses)
    assert all(type(w) is int and w > 0 for w in weights)
    support = 0
    for e in links:
        assert 0 < e < 1 << len(weights) and e.bit_count() in (2, 3)
        support |= e
    s = support
    while True:
        if all(s == e or s & e != e for e in links):
            cost = sum(m * ((1 << (s & e).bit_count()) - 1)
                       for m, e in zip(masses, links))
            value = sum(v for j, v in enumerate(weights) if s >> j & 1)
            assert target * cost <= sum(masses) * value, (name, s, weights, links, masses)
            tests[name] += 1
        if not s:
            break
        s = (s - 1) & support
    counts[name] += 1


def unit_link(link):
    """Find a short unit distribution to be checked directly."""
    # A cycle in the graph of pairs meeting at most once.
    def extend(path):
        for e in link:
            if (e & path[-1]).bit_count() > 1:
                continue
            if e == path[0] and len(path) >= 3:
                return path
            if e not in path and (answer := extend(path + [e])):
                return answer
        return None

    for start in link:
        cycle = extend([start])
        if cycle:
            return cycle, [1] * len(cycle)
    # For two disjoint triples take any two more and orient near pairs.
    for a, b in combinations(link, 2):
        if a & b:
            continue
        c, d = [e for e in link if e not in (a, b)][:2]
        if (a & c).bit_count() != 2:
            a, b = b, a
        masses = [3, 4, 2, 2] if (a & d).bit_count() == 2 else [2, 2, 1, 1]
        return [a, b, c, d], masses
    raise AssertionError(link)


def covers():
    for size, rows, name in ((18, 31, 'c18.strict.txt'), (19, 4, 'c19.rem')):
        records = (HERE / name).read_text(encoding='utf-8-sig').splitlines()
        assert len(records) == rows
        pure = 0
        for line in records:
            h, *family = map(int, line.split())
            assert size == h == len(family) == len(set(family))
            assert all(0 < e < 1024 and e.bit_count() == 4 for e in family)
            tips = []
            for i in range(10):
                link = [e ^ (1 << i) for e in family if e >> i & 1]
                if len(link) < 6:
                    continue
                common = 1023
                for e in link:
                    common &= e
                if common.bit_count() == 2:
                    tips.append((i, common))
                else:
                    selected, masses = unit_link(link)
                    check('unit ' + str(size), [1] * 10, selected, masses, 1)
            assert len(tips) == 2 and tips[0][1] == tips[1][1]
            pure += len(tips)
        print(size, 'edges, rows', rows, 'pure tips of degree at least six', pure)


def inner():
    # Bits a,b,x,c,y,t,d. Test the inner anchor z with virtual pairs yd,td.
    # When c=t, the weight of t and the mask of the c-arm both change.
    for c in (3, 5):
        w = [6, 6, 4, 6, 6, 6, 9]
        w[c] = 8
        for arm in (7, 3 | (1 << c)):
            check('inner', w, [80, 96, arm], [2, 2, 1], 9)
        w[6] = 8
        check('inner', w, [80, 96, 7, 3 | (1 << c)], [35, 35, 12, 18], 10)
    check('inner', [6, 6, 4, 6, 6, 6, 8], [80, 96, 3], [7, 7, 6], 10)
    check('inner', [6, 6, 4, 6, 6, 6, 10], [80, 96], [1, 1], 8)


def block(name, edges, plans, weights):
    # Bits a,b,x,c followed by the possible uncovered point and fresh labels.
    assert len(plans) == 4
    for i, p in enumerate(plans):
        link = [e ^ (1 << i) for e in edges if e >> i & 1]
        assert sum(p) == weights[i]
        check(name, weights, link, p, weights[i])


def extra():
    # For a positive H-degree at c, each row gives the denominator,
    # the four weight numerators, and the masses in order abx,abc,R,U.
    data = {
        6: ((4, 17, 19, 14, 16), ((8, 9), (6, 9, 4), (10, 4), (12, 4))),
        10: ((16, 62, 70, 44, 64), ((26, 36), (26, 28, 16), (44,), (41, 9, 14))),
        14: ((3, 15, 16, 13, 15), ((7, 8), (6, 7, 3), (9, 4), (9, 3, 3))),
    }
    for tag, ((d, a, b, x, c), plans) in data.items():
        assert a >= 3*d and b >= 3*d and x >= 2*d and c >= 4*d
        assert a+b+max(x, c) <= 17*d
        w = [a, b, x, c, 2*d] + [3*d] * 8
        n = 4 - tag.bit_count()
        for i, j in product(range(2), repeat=2):
            for overlap in range(min(n-i, 3-j) + 1):
                R = tag | (16*i) | (((1 << (n-i)) - 1) << 5)
                U = 8 | (16*j) | (((1 << (3-j)) - 1) << (5+n-i-overlap))
                assert R.bit_count() == U.bit_count() == 4
                assert (R & U & ~31).bit_count() == overlap
                block('R and U', [7, 11, R, U], plans, w)

    # No H-incidence at c. Orient so R contains x. Here the unit is one.
    for R, d, plans in (
        (54, 16, ((10, 8), (7, 8, 6), (11, 6), (13,))),
        (30, 29, ((17, 17), (14, 14, 9), (20, 11), (20, 11))),
    ):
        w = list(map(sum, plans)) + [d, d]
        a, b, x, c = w[:4]
        assert min(a, b, x) >= d and 16*c >= 13*d and a+b+max(x, c) <= 4*d
        block('R only', [7, 11, R], plans, w)


def elementary():
    # For j equal masses on distinct H triples, the coefficient sums
    # for singletons, pairs, selected triples and all other tests of
    # size >= 3 are bounded by j,3j,3j+4,3j respectively.
    for j, m, lo in ((1, 6, [14]*3), (2, 3, [10]*3), (3, 2, [9]*3),
                     (4, 3, [16, 20, 24])):
        assert j*m <= lo[0] and 3*j*m <= sum(lo[:2])
        assert (3*j+4)*m <= sum(lo)

    # Common weights 9,9,6,12 in units 1/9, 1/10 or 1/14.
    w = [9, 9, 6, 12]
    for i, target in enumerate((9, 9, 6, 6)):
        link = [e ^ (1 << i) for e in (7, 11) if e >> i & 1]
        check('basic', w, link, [1, 2] if i < 2 else [1], target)
    # Covered point, one arm, reserving one unit of c if required.
    for e in (7, 11):
        check('basic', [3, 3, 2, 1], [e], [1], 1)
        check('basic', [27, 27, 18, 36], [e], [1], 10)
    check('basic', [27, 27, 18, 36], [7, 11], [1, 1], 14)
    check('basic', [12, 12, 8, 6], [7, 11], [1, 1], 6)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    covers()
    inner()
    extra()
    elementary()
    for key in counts:
        print(key, 'allocations', counts[key], 'admissible sets', tests[key])
    print('PASS', sum(counts.values()), 'allocations,', sum(tests.values()), 'integer inequalities')
