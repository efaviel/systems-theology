"""Explicit lower witnesses for the branch cutoffs. Uses direct cube enumeration."""

from collections import Counter
from math import comb
from patterns import subsets, load


# Key: (minimum leaves, actual common leaves, exact number of support labels).
# Value: (auxiliary labels, total extension rows, maximum signed balance).
CLAIMS = {
    (1, 0, 4): (4, 118, -4),
    (2, 0, 5): (5, 654, -2),
    (3, 1, 6): (9, 20536, -10),
    (4, 2, 7): (13, 644029, -5),
    (5, 0, 11): (14, 17187542, -56),
    (6, 1, 15): (21, 40734522288, -3342),
    (2, 1, 5): (7, 2744, -4),
    (2, 2, 6): (15, 1271037, -5),
    (4, 3, 8): (17, 20029173, -13),
    (4, 4, 9): (15, 10017534, -4),
    (5, 1, 11): (21, 2437071751, -123),
    (5, 2, 12): (18, 523128020, -260),
}


def verify(k, n, g, cores, mult, virtual, common=0):
    points = [1 << j for j in range(n)]
    assert len(mult) == n and min(mult) > 0
    assert all(e.bit_count() == 4 and 0 < e < (1 << n) for e in g)
    assert min(sum(t & e == t for e in g) for t in cores) == k
    assert tuple(cores) in {tuple(ts) for name, ts, _ in load() if name in {"M1", "M2"}}
    c = sum(all(not v & t and v | t in g for t in cores) for v in points)
    assert c >= common
    raw = {0}
    for e in g:
        raw |= {e | r for r in raw}
    assert (1 << n) - 1 in raw
    base = [2 * sum(bool(r & v) for r in raw) - len(raw) for v in points]
    balance = [0] * n
    middle = 0
    for j, v in enumerate(points):
        actions = [e for e in g if e & v] + [t for t in virtual.get(j + 1, ())]
        assert all(x & v for x in actions)
        # Each member with v already contains an action, persisting under union.
        test = {r for r in range(1 << n) if not r & v or any(t & r == t for t in actions)}
        assert raw <= test
        middle += mult[j] * len(test)
        for z, bit in enumerate(points):
            balance[z] += mult[j] * (2 * sum(bool(r & bit) for r in test) - len(test))
    assert max(balance) < 0
    factor = max(1, max(1 + b // -d for b, d in zip(base, balance)))
    final = [b + factor * d for b, d in zip(base, balance)]
    assert max(final) < 0
    copies = factor * sum(mult)
    tags = next(j for j in range(2, 50) if comb(j, j // 2) >= copies)
    full = sum(comb(tags, i) for i in range(1 + tags // 2, tags + 1)) << n
    rows = len(raw) + factor * middle + full
    assert all((rows + d) % 2 == 0 for d in final)
    key = (k, c, n)
    assert (tags, rows, max(final)) == CLAIMS[key]
    assert all(0 <= (rows+d)//2 < rows//2 + rows%2 for d in final)
    print(f"k={k} c={c} n={n}: {len(g)} generators, {tags} tags, "
          f"{copies} assigned, {rows} rows")
    print("   bare", len(raw), base)
    print("   tests", middle, balance)
    print("   factor", factor, "final", final)
    return key


def check_witnesses():
    seen = set()

    def check(*args, **kwargs):
        key = verify(*args, **kwargs)
        assert key not in seen
        seen.add(key)

    p = (7, 11, 19)
    interior = {15, 23, 27}
    pair = {1: (11, 19), 2: (11, 19), 4: (11,), 5: (19,)}
    check(1, 4, {15}, (7, 11, 13), [1] * 4, {})
    check(2, 5, interior, p, [2, 2, 1, 1, 1], {})
    check(3, 6, interior | {t | 32 for t in p}, p, [15, 15, 5, 5, 5, 5], {})
    check(4, 7, interior | {t | i for t in p for i in (32, 64)}, p,
          [474, 474, 107, 107, 107, 64, 64], {})
    g = interior | {7 | (1 << i) for i in range(5, 8)}
    g |= {t | (1 << i) for t in p[1:] for i in range(8, 11)}
    check(5, 11, g, p, [1066, 1066, 165, 202, 202, 21, 21, 21, 1, 1, 1], pair)
    g = {27} | {7 | (1 << i) for i in range(5, 11)}
    g |= {t | (1 << i) for t in p[1:] for i in range(10, 15)}
    check(6, 15, g, p, [111023, 111023, 18482, 18509, 18509] + [84] * 5 + [94] + [1] * 4,
          {**pair, 1: p, 2: p})

    star = (7, 11, 13)
    p = (7, 11, 19)

    def common(ts, c):
        initial = max(t.bit_length() for t in ts)
        return {t | (1 << (initial + j)) for t in ts for j in range(c)}

    check(2, 5, common(star, 1) | {15}, star, [10] + [6] * 4, {}, common=1)
    check(2, 6, common(star, 2), star, [1616] + [848] * 3 + [588] * 2, {}, common=2)
    check(4, 8, common(p, 3) | {23, 27}, p, [7212, 7212, 1184, 1184, 1258, 48, 48, 48],
          {1: p, 2: p, 5: (19,)}, common=3)
    check(4, 9, common(p, 4), p, [1800, 1800] + [297] * 3 + [18] * 4,
          {1: p, 2: p}, common=4)
    g = {15, 23, 11 | 32, 11 | 64}
    g |= {t | x for t in (7, 19) for x in (128, 256)}
    g |= {11 | 512, 19 | 512} | {t | 1024 for t in p}
    check(5, 11, g, p, [80633, 80633, 13584, 13357, 13456, 120, 120, 1, 1, 129, 134],
          {1: p, 2: p, 3: (7,), 5: (19,)}, common=1)
    g = {27} | {7 | (1 << i) for i in range(5, 10)}
    g |= {t | (1 << i) for t in (11, 19) for i in range(8, 12)}
    check(5, 12, g, p, [11948, 11948, 1982, 1994, 1994] + [18] * 3 + [20] * 2 + [1] * 2,
          {1: p, 2: p, 4: (11,), 5: (19,)}, common=2)
    assert seen == set(CLAIMS)
    return seen


# The independent private-leaf examples of the companion local paper.
def local_example(k,c,multiplicities,aux,expected):
    """Counts via exact local cubes and untagged unions, without listing tag layers."""
    d = k-c
    n = 5+c+3*d
    cores = (7,11,19)
    generators = tuple(t | (1 << i) for j,t in enumerate(cores)
                       for i in list(range(5,5+c)) + list(range(5+c+d*j,5+c+d*(j+1))))
    assert len(set(generators)) == 3*k
    bare = {0}
    for t in generators:
        bare |= {x|t for x in bare}
    balances = [sum(1 if x & (1 << i) else -1 for x in bare) for i in range(n)]
    center,tip,shared,private = multiplicities
    copies = [center]*2+[tip]*3+[shared]*c+[private]*(3*d)
    rank = aux//2
    assert sum(copies) <= comb(aux,rank)
    size = len(bare)+(2**n)*sum(comb(aux,j) for j in range(rank+1,aux+1))
    for i,b in enumerate(copies):
        v = 1 << i
        actions = cores if i < 2 else [e for e in generators if e&v]
        bits = [1 << r for r in range(n) if any((1 << r)&e for e in actions)]
        def allowed(x):
            return not x&v or any(x&e == e for e in actions)
        assert all(allowed(g) for g in generators) and allowed(0)
        rows = [sum(s) for s in subsets(bits) if allowed(sum(s))]
        seen = set(rows)
        assert all(x|y in seen for x in rows for y in rows)
        scale = b*(1 << (n-len(bits)))
        size += len(rows)*scale
        for j in bits:
            balances[j.bit_length()-1] += scale*sum(1 if x&j else -1 for x in rows)
    assert size == expected and max(balances) < 0
    print(f"k={k} c={c}, {n}+{aux} labels, {size} rows, balances {dict(Counter(balances))}")

def check_local_examples():
    local_example(6, 0, (1247, 208, 0, 1), 14, 72708259840)
    local_example(6, 1, (2677, 446, 7, 2), 16, 65087204448)
    local_example(5, 2, (1311, 218, 7, 2), 14, 575763592)
    local_example(4, 4, (1800, 297, 18, 0), 15, 10017534)
