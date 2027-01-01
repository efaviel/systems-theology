"""Integer checks for MixedProfile.tex. Python 3.10+, standard library."""
from itertools import permutations

FORBID = {
    29: ('445', '345', '233', '2222'),
    51: ('222', '000', '222', '1111'),
    53: ('8 10 12', '7 7 12', '699', '4000'),
    57: ('222', '112', '222', '1111'),
}

KEEP = {
    23: (29, 29, 22, 10, 9, 8),
    27: (55, 55, 37, 21, 16, 14),
    60: (34, 34, 30, 13, 14, 14),
}

def points(mask):
    return [i for i in range(6) if mask >> i & 1]

def image(mask, p):
    return sum(1 << p[i] for i in points(mask))

def unpack(code):
    return list(map(int, code.split() if ' ' in code else code))

def allocation(e):
    rows = [{} for _ in range(6)]
    edges = [7, 11, 52, 15, e]
    for t, code in zip(edges, (*FORBID[e][:3], '0000', FORBID[e][3]), strict=True):
        for i, z in zip(points(t), unpack(code), strict=True):
            assert z >= 0
            rows[i][t] = z
    w = [sum(r.values()) for r in rows]
    assert sum(w) > 0
    checked = 0
    for i, row in enumerate(rows):
        for s in range(64):
            if s >> i & 1:
                continue
            links = [t ^ (1 << i) for t in row]
            if any(l != s and l & s == l for l in links):
                continue
            cost = sum(((1 << (s & t).bit_count()) - 1) * z for t,z in row.items())
            assert cost <= sum(w[j] for j in points(s))
            checked += 1
    print("excluded", e, "weights", w, "tests", checked)
    return checked

def witness(e):
    edges = {7, 11, 52, 15, e}
    totals = [0] * 6
    for i, m in enumerate(KEEP[e]):
        assert m > 0
        test = {s for s in range(64)
                if not s >> i & 1 or any(t >> i & 1 and t & s == t for t in edges)}
        assert edges <= test
        assert all(x | y in test for x in test for y in test)
        for j in range(6):
            totals[j] += m * sum(2 * (s >> j & 1) - 1 for s in test)
    assert max(totals) < 0
    print("retained", e, "balances", totals)

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    aut = [p for p in permutations(range(6)) if {image(t,p) for t in (7,11,52)} == {7,11,52}]
    assert len(aut) == 4 and all(image(15,p) == 15 for p in aut)
    parts = {min(image(e,p) for p in aut)
             for e in range(64) if e.bit_count() == 4 and e != 15}
    assert set(FORBID).isdisjoint(KEEP) and parts == set(FORBID) | set(KEEP)
    print("D3 orbits", sorted(parts))
    print("total tests", sum(allocation(e) for e in FORBID))
    for e, size in zip(KEEP, (2,2,4), strict=True):
        assert sum(image(e,p) == e for p in aut) == size
        witness(e)

    # Supplementary sampling of closed formulas. The general proofs use algebra.
    for n in range(5,1001):
        r = n % 4
        t = n // 2
        m = (n*(n-3) + (8,10,10,12)[r]) // 4 - 1
        v = (4,1,6,3)[r]
        b = (1,0,2,0)[r]
        l = (n-v)//4
        assert v//2 + 2*l == t
        assert b + l*(2*v+1) + 4*l*(l-1) == m - (1,1,4,2)[r]
        if r == 3:
            assert (n+1)*(n-2)//4 + 1 - m == t - 1
        if not n % 2:
            assert t*t - (3*t + 5*(t%2))//2 == m - (1,1,4,2)[r]
    print("arithmetic samples", 996)

if __name__ == "__main__":
    main()
