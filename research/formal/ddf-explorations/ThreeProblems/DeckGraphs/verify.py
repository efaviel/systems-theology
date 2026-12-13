"""Independent bounded-poset checks for the height-two census.

Use plain Python 3.10+ with assertions enabled. No external packages are needed.
Each set of row masks describes the actual comparisons from the minimal
interior vertices to the maximal interior vertices, bit zero first. All subsets
here are subsets of the bounded order, including the two global extrema.
"""

from collections import Counter
from functools import cache
from itertools import permutations
from math import comb
import sys


CASES = [
    (7, (120, 102, 85, 50, 25, 14), (120, 102, 85, 50, 41, 7)),
    (8, (240, 204, 163, 30, 73, 19), (240, 204, 163, 30, 81, 11)),
    (8, (248, 230, 209, 135, 60, 43), (248, 230, 209, 141, 58, 39)),
]


# An order-18 witness found in the 6 by 10 rank split.
NINE = (9, (960, 816, 652, 330, 166, 43),
        (960, 816, 652, 330, 178, 43))


def rotor_masks(k, reverse=False):
    """Cyclic missing core with three alternating arms from HeightTwo.tex."""
    if k < 8:
        raise ValueError("The three lengths are distinct for k >= 8")
    b = (k - 7) // 2 + 1
    lengths = [k - 7 - b, b, b + 1]
    if reverse:
        lengths[1], lengths[2] = lengths[2], lengths[1]
    # P_i misses A_i and B_i. Q_i misses A_i and all B_j except B_(i+1).
    rows = [(1 << i) | (8 << i) for i in range(3)]
    rows += [(1 << i) | (56 ^ (8 << ((i+1) % 3))) for i in range(3)]
    width = 6
    for i, length in enumerate(lengths):
        lower = i
        for j in range(length):
            if j % 2 == 0:
                rows[lower] |= 1 << width
                upper = width
                width += 1
            else:
                lower = len(rows)
                rows.append(1 << upper)
    assert len(rows) + width + 2 == (3*k + 11) // 2
    return tuple(((1 << width) - 1) ^ row for row in rows)


ROTOR9 = (9, rotor_masks(9), rotor_masks(9, True))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def transpose(rows, n):
    return tuple(sum(1 << i for i, r in enumerate(rows) if r >> j & 1)
                 for j in range(n))


def restrict(rows, selected):
    """Construct the actual induced adjacency matrix in increasing label order."""
    return tuple(sum(((rows[i] >> j) & 1) << t for t, j in enumerate(selected))
                 for i in selected)


@cache
def canonical(rows):
    """Canonical full directed card. Peel intrinsic extrema, then normalize
    the residual height-two relation using its intrinsic nonisolated ranks.
    Peeling starts with a least vertex whenever both extrema exist.
    """
    n = len(rows)
    if not any(rows):
        return ("empty", n)
    cols = transpose(rows, n)
    for tag, incidence in (("bottom", rows), ("top", cols)):
        for i, r in enumerate(incidence):
            if r.bit_count() == n - 1:
                rest = tuple(j for j in range(n) if j != i)
                return (tag, canonical(restrict(rows, rest)))
    assert all(not (x and y) for x, y in zip(rows, cols))
    small = tuple(i for i, x in enumerate(rows) if x)
    large = tuple(i for i, x in enumerate(cols) if x)
    direction = (len(small), len(large), n - len(small) - len(large))
    if len(small) > len(large):
        small, large, rows = large, small, cols
    # Only the smaller rank is permuted explicitly. The lexicographically
    # least ordering of the other rank is obtained by sorting its bitsets.
    best = min(tuple(sorted(sum(((rows[i] >> j) & 1) << t
                                for t, i in enumerate(order)) for j in large))
               for order in permutations(small))
    return ("height2", direction, best)


def bounded(masks, b):
    n = len(masks) + b + 2
    assert 0 < min(masks) and max(masks) < (1 << b)
    assert all(transpose(masks, b))
    return ((1 << n) - 2, 0) + tuple(2 | (x << (len(masks) + 2))
                                     for x in masks) + (2,) * b


def check_order(rows):
    n = len(rows)
    assert rows[0] == (1 << n) - 2 and rows[1] == 0
    assert all(r & 2 for i, r in enumerate(rows) if i != 1)
    for i, r in enumerate(rows):
        assert not (r >> i & 1)
        assert all((rows[j] | r) == r for j in bits(r))
    cols = transpose(rows, n)
    reached = 1 << 2
    for _ in range(n):
        for i in bits(reached):
            reached |= (rows[i] | cols[i]) & ~3
    assert reached == (1 << n) - 4
    lower = sum(r != 2 and i >= 2 for i, r in enumerate(rows))
    upper = sum(r != 1 and i >= 2 for i, r in enumerate(cols))
    assert lower + upper == n - 2
    return lower, upper


def statistics(rows, k):
    n = len(rows)
    cols = transpose(rows, n)
    degree = Counter((x.bit_count(), y.bit_count()) for x, y in zip(rows, cols))
    intervals = Counter((r & cols[j]).bit_count() for r in rows for j in bits(r))
    chain, anti, triples = Counter(), Counter(), Counter()
    decks = [Counter() for _ in range(k + 2)]
    for mask in range(1 << n):
        selected = tuple(bits(mask))
        t = len(selected)
        out = [(rows[i] & mask).bit_count() for i in selected]
        e = sum(out)
        if e == comb(t, 2):
            chain[t] += 1
        if not e:
            anti[t] += 1
        if t == 3:
            # Two edges with the same source and two with the same target
            # are distinct directed types.
            triples[e, max(out)] += 1
        if t <= k + 1:
            decks[t][canonical(restrict(rows, selected))] += 1
    for t, d in enumerate(decks):
        assert d.total() == comb(n, t)
    return (chain, intervals, anti, degree, triples), decks


def automorphisms(masks, b):
    """All columns are distinct, so a row permutation has at most one lift."""
    cols = sorted(transpose(masks, b))
    assert len(set(cols)) == b
    return sum(sorted(transpose(order, b)) == cols for order in permutations(masks))


def run():
    if not __debug__:
        raise ValueError("Run without -O")
    for k, a, b in CASES + [NINE] + ([ROTOR9] if "--rotor" in sys.argv else []):
        width = max(a).bit_length()
        x, y = bounded(a, width), bounded(b, width)
        assert check_order(x) == check_order(y) == (len(a), width)
        assert width != len(a)  # Duality would interchange the two rank sizes.
        left, dx = statistics(x, k)
        right, dy = statistics(y, k)
        assert left == right and dx[:-1] == dy[:-1]
        excess = dx[-1] - dy[-1]
        assert excess
        aut = automorphisms(a, width), automorphisms(b, width)
        assert aut == (1, 1)
        print(f"k={k} n={len(x)} ranks={(len(a), width)} automorphisms={aut}")
        print(f"  bounded class counts through k: {[len(d) for d in dx[:-1]]}")
        print(f"  size {k+1} positive excess: {excess.total()} cards")
        print(f"  a distinguishing class and its counts: "
              f"{next(iter(excess))} {dx[-1][next(iter(excess))]} "
              f"{dy[-1][next(iter(excess))]}")
        for name, hist in zip(("chain", "interval", "antichain", "degree", "triple"), left):
            print(f"  {name} {dict(sorted(hist.items()))}")
    # Reindexing used for the first right-hand order in Certificates.lean.
    k, _, raw = CASES[0]
    p = (2, 1, 0, 3, 4, 5)
    q = (3, 1, 2, 0, 5, 4, 6)
    assert tuple(sum(((raw[i] >> j) & 1) << t for t, j in enumerate(q))
                 for i in p) == (108, 86, 113, 50, 25, 14)
    q = (0, 1, 4, 3, 2, 5, 6, 7, 8, 9)
    assert tuple(sum(((x >> j) & 1) << t for t, j in enumerate(q))
                 for x in NINE[2]) == (960, 804, 664, 330, 166, 43)
    print("PASS")


if __name__ == "__main__":
    run()
