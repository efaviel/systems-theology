"""Replay the classification at five through nine labels, Python 3.10+.

Give the published checks/bases/data directory as the only argument.
Upper inputs are Liu's two classifications and the two nine-label upper
lists from the upper-lists lemma in the four-set threshold paper.
All lower witnesses, orbit and prefix checks below use exact integers.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

# Canonical masks, independent symmetric factors (or one double swap),
# multiplicities by point, and extra triggers for individual facets.
TABLE = {
    "5": ((23,27,29,30), "0123", (3,3,3,3,5), {}),
    "6a": ((45,46,53,54,57,58), "01 234", (244,244,352,352,352,671), {}),
    "6b": ((39,45,54,57,58,60), "(01)(34)", (3520,3520,5248,5392,5392,10031), {}),
    "6c": ((43,53,54,57,58,60), "01", (34,34,36,53,73,101), {}),
    "6d": ((51,53,54,57,58,60), "0123 45", (3,3,3,3,10,10), {}),
    "7": ((101,102,105,106,108,113,114,116,120), "01 234 56",
          (28,28,47,47,47,209,209), {}),
    "8a": ((15,46,209,210,212,216,225,226,228,232,240), "123 67",
           (5,21,21,21,63,76,172,172), {4:(208,), 5:(224,), 6:(208,224), 7:(208,224)}),
    "8b": ((202,204,209,210,212,216,225,226,228,232,240), "12 45 67",
           (0,26,26,77,131,131,610,610), {4:(208,), 5:(224,), 6:(208,224), 7:(208,224)}),
    "8c": ((201,202,204,209,210,212,225,226,228,232,240), "012 34 67",
           (20,20,20,497,497,528,3028,3028), {5:(224,), 6:(200,208,224), 7:(200,208,224)}),
    "9": ((23,27,29,30,417,418,420,424,432,449,450,452,456,464,480), "0123 56 78",
          (3,3,3,3,5,13,13,35,35), {7:(416,448), 8:(416,448)}),
}


def load(path, n, count):
    buf = path.read_bytes().replace(b"\r\n", b"\n")
    rows = []
    for line in buf.splitlines():
        m, *f = map(int, line.split())
        assert m == len(f) == len(set(f))
        assert all(0 < e < 1 << n and e.bit_count() == 4 for e in f)
        rows.append(tuple(sorted(f)))
    assert len(rows) == len(set(rows)) == count
    return rows


def degrees(f, n):
    return [sum(e >> i & 1 for e in f) for i in range(n)]


def image(f, order):
    bits = [1 << i for i in order]
    return tuple(sorted(sum(1 << j for j, b in enumerate(bits) if b & e) for e in f))


def canonical(f, n):
    d = degrees(f, n)
    groups = [[i for i in range(n) if d[i] == k] for k in sorted(set(d))]
    orders = product(*(permutations(g) for g in groups))
    base = sum(map(tuple, groups), ())
    original = image(f, base)
    best, aut = None, set()
    for blocks in orders:
        p = sum(blocks, ())
        g = image(f, p)
        if best is None or g < best:
            best = g
        if g == original:
            aut.add(tuple(p[base.index(i)] for i in range(n)))
    return best, aut


def group(n, spec):
    identity = tuple(range(n))
    if spec == "(01)(34)":
        return {identity, (1,0,2,4,3,5)}
    result = {identity}
    for word in spec.split():
        block = tuple(map(int, word))
        result = {tuple(dict(zip(block, p)).get(i, old[i]) for i in range(n))
                  for old in result for p in permutations(block)}
    return result


def witness(f, n, mult, extra):
    assert len(mult) == n and min(mult) >= 0
    E = {0}
    for edge in f:
        E |= {x | edge for x in E}
    balance = [2*d - len(E) for d in degrees(E, n)] if n <= 8 else [0] * n
    missing = []
    for i, copies in enumerate(mult):
        b = 1 << i
        triggers = [e for e in f if b & e] + list(extra.get(i, ()))
        assert all(e & b and e < 1 << n for e in triggers)
        test = {x for x in range(1 << n)
                if not x & b or any(x & t == t for t in triggers)}
        assert E <= test
        missing.append((1 << n) - len(test))
        assert all(x | y in test for x in test for y in test)
        for j, d in enumerate(degrees(test, n)):
            balance[j] += copies * (2*d - len(test))
    if n <= 8:
        size = 1 << n
        delta = sum(x*y for x, y in zip(mult, missing))
        rho = sum((x % 13)*y for x, y in zip(mult, missing))
        assert sum((x+2047)//2048 for x in mult) <= 18
        assert sum(x//13 + x%13 for x in mult) <= 2599
        assert delta <= 11537*size and rho <= 21*size
    assert max(balance) < 0
    return balance


def prefixes(f, n):
    # For every pair of anchors in every four-label block, compare the
    # entire incident family with the prescribed lift, including the block.
    bits = [1 << i for i in range(n)]
    result = []
    for points in combinations(bits, 4):
        block = sum(points)
        incident = {e for e in f if e & block}
        for pair in combinations(points, 2):
            anchors = sum(pair)
            lifted = {block} | {anchors | t | y for t in points if t not in pair
                                for y in bits if not y & block}
            if incident == lifted:
                result.append((block, anchors))
    return result


def moment(f):
    return sum(comb(d, 2) for d in degrees(f, 9))


def upper(data):
    seven = load(data/"ten_input7.txt", 7, 309)
    eight = load(data/"ten_input8.txt", 8, 68)
    r14 = load(data/"roots14.txt", 9, 5)
    r15 = load(data/"roots15.txt", 9, 14)
    assert all(len(f) == 14 for f in r14) and all(len(f) == 15 for f in r15)
    result = {}
    for n in range(5, 9):
        rows = []
        k = max(7, n)
        for f in seven if k == 7 else eight:
            used = [i for i, d in enumerate(degrees(f, k)) if d]
            if len(used) <= n:
                rows.append(image(f, used))
        maximum = max(map(len, rows))
        result[n] = [f for f in rows if len(f) == maximum]
        print("Order", n, "support filter", sorted(Counter(map(len, rows)).items()))

    allowed = {moment(f) for f in r14}
    deleted = [moment(f[:-1]) for f in r15]
    print("Order 9 moments", sorted(allowed), "last-mask deletion", deleted)
    assert allowed == {165,166,178,229}
    assert deleted == [157,157,168,158,157,207,168,168,165,167,158,157,158,225]
    result[9] = [f for f in r15 if moment(f[:-1]) in allowed]
    assert result[9] == [r15[8]]

    # Independent cross-check using all deletions and exact orbit membership.
    targets = {canonical(f, 9)[0] for f in r14}
    counts = [sum(canonical(f[:i]+f[i+1:], 9)[0] in targets for i in range(15))
              for f in r15]
    print("Order 9 single deletions in upper list", counts)
    assert counts == [0,0,0,0,0,1,0,0,15,1,0,0,0,0]
    return result


def replay(data):
    rows = upper(data)
    for n in range(5, 10):
        types = {key: entry for key, entry in TABLE.items() if key.startswith(str(n))}
        found = {canonical(f, n)[0] for f in rows[n]}
        assert len(found) == len(rows[n]) == len(types)
        assert found == {entry[0] for entry in types.values()}
        total = 0
        for key, (f, factors, mult, extra) in types.items():
            assert min(degrees(f, n)) > 0
            rep, aut = canonical(f, n)
            assert rep == f and aut == group(n, factors)
            copies, rem = divmod(factorial(n), len(aut))
            assert rem == 0
            total += copies
            pref = prefixes(f, n)
            assert pref == ([(480,384)] if n == 9 else [])
            if n == 9:
                assert tuple(e for e in f if not e & 480) == TABLE["5"][0]
            bal = witness(f, n, mult, extra)
            print(key, "Aut", len(aut), "labeled", copies, "prefix", pref, "balance", bal)
        assert total == {5:5, 6:795, 7:210, 8:10080, 9:3780}[n]
        print("Order", n, "size", len(f), "orbits", len(types), "labeled", total)
    print("PASS ten types, ten strict negative witnesses, one ordered lift")


if __name__ == "__main__":
    replay(Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1] / "bases/data")
