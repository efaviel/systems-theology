"""Exact six-point census for mixed non-FC prefixes with at least three triples.

Run with standard Python 3.10 or newer. This is an independent integer check,
separate from the Lean lower-bound proofs. A block is a six-bit subset. A
collection of subsets is represented either by a tuple or by a 64-bit mask.

The complete non-FC list up to permutation is given by the subfamilies of
NONFC_MAXIMA that retain all three triples. In particular, no such prefix
supports four triples or three internal four-sets. This restricts the mixed
prefix construction and says nothing about all ten-point families.
"""

from itertools import combinations, permutations

POINTS = range(6)
CUBE = range(64)
TRIPLES = tuple(s for s in CUBE if s.bit_count() == 3)
QUADS = tuple(s for s in CUBE if s.bit_count() == 4)
BASE = (7, 11, 52)

# Each weight is checked against every union-closed, block-stable test.
FC_WEIGHTS = {
    (7, 11, 13): (1, 1, 1, 1, 0, 0),
    (7, 11, 19): (3, 3, 2, 2, 2, 0),
    (7, 11, 21): (4, 3, 3, 2, 2, 0),
    (7, 11, 28): (2, 2, 2, 2, 1, 0),
    (7, 11, 49): (10, 8, 6, 4, 5, 5),
    (7, 25, 42): (2, 2, 1, 2, 1, 1),
    (7, 11, 52, 56): (1, 1, 1, 1, 1, 1),
    (7, 11, 52, 29): (3, 2, 3, 2, 2, 1),
    (7, 11, 52, 51): (3, 3, 3, 2, 2, 2),
    (7, 11, 52, 53): (8, 7, 7, 5, 3, 3),
    (7, 11, 52, 57): (4, 3, 4, 3, 3, 3),
    (7, 11, 52, 23, 27): (6, 6, 8, 4, 7, 5),
    (7, 11, 52, 23, 39): (3, 3, 4, 2, 3, 3),
    (7, 11, 52, 23, 43): (3, 3, 4, 2, 3, 3),
    (7, 11, 52, 23, 60): (5, 5, 5, 5, 4, 3),
    (7, 11, 52, 27, 43): (3, 3, 4, 2, 3, 3),
    (7, 11, 52, 27, 60): (4, 4, 5, 3, 4, 3),
}

# The multipliers below combine the six point tests to give strict deficits.
NONFC_MAXIMA = {
    BASE + (15, 23): (29, 29, 22, 10, 9, 8),
    BASE + (15, 27): (55, 55, 37, 21, 16, 14),
    BASE + (15, 60): (34, 34, 30, 13, 14, 14),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def encode(subsets):
    mask = 0
    for s in subsets:
        mask |= 1 << s
    return mask


def verify_weight(blocks, w):
    """Check the signed weighted sum on every stable test by branching.

    The initial lower bound includes every negative charge and no positive
    charges. Excluding a negative set recovers its absolute charge. Including
    a positive set recovers its charge. Each descendant is explored until
    these recoveries meet the original deficit. Only negative sets need
    branching because all other optional sets can only raise the bound.

    F is the closed collection of required members, U the required absences.
    When a member x is added, its unions with all generator unions and with
    every member of F contain the whole required closure. Indeed F is already
    stable under generator unions, so x | f | g equals x | (f | g).
    """
    require(len(w) == 6 and min(w) >= 0 and sum(w) > 0, "Invalid weight")
    cost = [2 * sum(w[i] for i in bits(s)) - sum(w) for s in CUBE]
    neg = encode(s for s in CUBE if cost[s] < 0)
    pos = encode(s for s in CUBE if cost[s] > 0)

    def charge(mask):
        return sum(cost[s] for s in bits(mask))

    hull = {0}
    for block in blocks:
        hull |= {s | block for s in hull}
    required = [encode(x | g for g in hull) for x in CUBE]
    calls = 0

    def descend(F, U, need):
        nonlocal calls
        calls += 1
        while need > 0:
            candidates = neg & ~(F | U)
            require(candidates, ("Unresolved negative test", blocks, F))
            # The ordering affects performance only. A forced conflict rules
            # out the inclusion branch immediately.
            best = None
            conflict = False
            for x in bits(candidates):
                add = required[x] | encode(x | y for y in bits(F))
                if add & U:
                    conflict = True
                    break
                add &= ~F
                gain = charge(add & pos)
                key = (min(need, gain) - cost[x], -cost[x], add.bit_count(), x)
                if best is None or key > best:
                    best = key
                    choice = x, add, gain
            if not conflict:
                x, add, gain = choice
                if need > gain:
                    descend(F | add, U, need - gain)
            # The exclusion branch. Each excluded set is counted once.
            U |= 1 << x
            need += cost[x]

    descend(0, 0, -charge(neg))
    return calls


def verify_separator(blocks, m):
    require(len(m) == 6 and min(m) >= 0, "Invalid multiplier")
    margin = [0] * 6
    for i in POINTS:
        flag = 1 << i
        test = {s for s in CUBE if not s & flag or
                any(g & flag and g & s == g for g in blocks)}
        for s in test:
            require(all(s | t in test for t in test), "Union closure")
            require(all(s | g in test for g in blocks), "Stability")
        for j in POINTS:
            margin[j] += m[i] * sum(1 if s >> j & 1 else -1 for s in test)
    require(max(margin) < 0, ("Nonnegative margin", blocks, margin))


def relabelings():
    for p in permutations(POINTS):
        yield [sum(1 << p[i] for i in bits(s)) for s in CUBE]


def coverage():
    """Cover all larger families by FC subfamilies or non-FC superfamilies."""
    maps = list(relabelings())
    require(len(maps) == 720, "Permutation count")
    images = {encode(p[g] for g in family)
              for family in FC_WEIGHTS for p in maps}
    all_triples = encode(TRIPLES)
    core = encode(BASE)
    copies = {encode(p[g] for g in BASE) for p in maps}
    cores = [encode(h) for h in combinations(TRIPLES, 3)]
    for t in cores:
        require((t in images) != (t in copies), "Three-triple coverage")
    require(len(copies) == 180, "Unexpected number of non-FC cores")

    # Every family with at least four triples contains a four-triple family.
    for h in combinations(TRIPLES, 4):
        require(encode(h) in images or
                any(encode(t) in images for t in combinations(h, 3)),
                ("Four-triple coverage", h))

    # The sole surviving triple orbit can be transported back to BASE.
    # All 2^15 choices of four-sets above BASE are checked independently.
    forbid = [f ^ core for f in images if f & all_triples == core]
    maxima = {encode(p[g] for g in h) ^ core
              for h in NONFC_MAXIMA for p in maps
              if encode(p[g] for g in BASE) == core}
    counts = [0] * (len(QUADS) + 1)
    for subset in range(1 << len(QUADS)):
        q = encode(QUADS[i] for i in bits(subset))
        forced = any(q & f == f for f in forbid)
        separated = any(q & h == q for h in maxima)
        require(forced != separated, ("Mixed family coverage", subset))
        if separated:
            counts[subset.bit_count()] += 1
    require(counts == [1, 6, 5] + [0] * 13, "Unexpected mixed counts")
    return [len(copies) * n for n in counts[:3]]


def main():
    for family in (*FC_WEIGHTS, *NONFC_MAXIMA):
        require(len(set(family)) == len(family), "Repeated block")
        require(all(g in TRIPLES or g in QUADS for g in family), "Block rank")
    for h, m in NONFC_MAXIMA.items():
        require(h[:3] == BASE and all(q in QUADS for q in h[3:]), "Base")
        verify_separator(h, m)
    calls = sum(verify_weight(h, w) for h, w in FC_WEIGHTS.items())
    counts = coverage()
    print(f"Verified {len(FC_WEIGHTS)} FC weights in {calls} recursive calls.")
    print(f"Verified {len(NONFC_MAXIMA)} maximal non-FC certificates.")
    print(f"Labeled non-FC families with three triples and 0, 1, 2 quads: {counts}")
    print("No non-FC prefix has four triples, or three triples and three quads.")


if __name__ == "__main__":
    main()
