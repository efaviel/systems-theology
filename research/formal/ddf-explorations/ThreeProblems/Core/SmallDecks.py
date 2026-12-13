"""Independent exact replay of small connected bounded causal-set collisions.

Run in stock CPython. A decimal row mask encodes permitted lower-to-upper
comparisons with bit 0 first. We keep both colors, even on isolated points.
No graph library, numerical eigenvalue, hash comparison or unpublished data
is needed. Every interface to a bounded order is explained in the accompanying proof notes.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product, chain
from math import comb

PAIRS = [
    (7, 7, (120, 102, 85, 50, 25, 14), (120, 102, 85, 50, 41, 7)),
    (8, 8, (240, 204, 163, 30, 73, 19), (240, 204, 163, 30, 81, 11)),
    (8, 8, (246, 173, 91, 214, 229, 203, 127),
           (246, 173, 91, 214, 229, 203, 191)),
    (9, 10, (960, 816, 652, 330, 166, 43), (960, 816, 652, 330, 178, 43)),
]


def require(condition, context):
    if not condition:
        raise ValueError(context)


def column_masks(rows, w):
    return tuple(sum(1 << i for i, z in enumerate(rows) if z >> j & 1)
                 for j in range(w))


def normal(rows, w):
    """Exact normal form under independent row and column permutations.

    Permute the side with fewer points. Row degrees impose the same weak
    ordering for any isomorphism. Sort columns after every tie resolution.
    """
    if len(rows) > w:
        rows, w = column_masks(rows, w), len(rows)
    bins = defaultdict(list)
    for r in rows:
        bins[r.bit_count()].append(r)
    blocks = [permutations(bins[d]) for d in sorted(bins)]
    return min(tuple(sorted(column_masks(tuple(chain.from_iterable(p)), w)))
               for p in product(*blocks))


def connected(rows, w):
    left = 1
    right = 0
    while True:
        for i, row in enumerate(rows):
            if (left >> i) & 1:
                right |= row
        more = sum((1 << i) for i, r in enumerate(rows) if r & right)
        if more == left:
            return more == (1 << len(rows)) - 1 and right == (1 << w) - 1
        if not more:
            return False
        left = more


def full_invariants(rows, w):
    """Direct all-size histograms of the bounded strict order."""
    a = len(rows)
    n = a + w + 2
    top = n - 1
    comp = [(1 << n) - 2] + [(r << (1 + a)) | (1 << top) for r in rows]
    comp += [1 << top] * w + [0]
    past = column_masks(comp, n)
    degrees = sorted((x.bit_count(), y.bit_count()) for x, y in zip(comp, past))
    intervals = Counter((comp[x] & past[y]).bit_count()
                        for x in range(n) for y in range(n) if comp[x] >> y & 1)
    chains, antichains, three = Counter(), Counter(), Counter()
    for subset in range(1 << n):
        m = subset.bit_count()
        edges = 0
        bits = subset
        while bits:
            single = bits & -bits
            edges += (comp[single.bit_length() - 1] & subset).bit_count()
            bits ^= single
        if not edges:
            antichains[m] += 1
        if edges == m * (m - 1) // 2:
            chains[m] += 1
        if m == 3:
            deg = tuple(sorted(((comp[i] & subset).bit_count(),
                                (past[i] & subset).bit_count())
                               for i in range(n) if subset >> i & 1))
            three[deg] += 1
    require(sum(three.values()) == comb(n, 3), 'three-point count')
    return chains, intervals, antichains, degrees, three


def colored(rows, w, size):
    counts = Counter()
    for a in range(max(0, size - w), min(len(rows), size) + 1):
        b = size - a
        for upper in combinations(range(w), b):
            restricted = [sum(1 << j for j, col in enumerate(upper) if z >> col & 1)
                          for z in rows]
            for sub in combinations(restricted, a):
                counts[a, b, normal(sub, b)] += 1
    require(sum(counts.values()) == comb(len(rows) + w, size), 'card accounting')
    return counts


def replay(k, w, x, y):
    n = len(x) + w + 2
    for rows in (x, y):
        require(len(rows) == len(x) and all(0 < r < 1 << w for r in rows), 'input')
        require(connected(rows, w), 'connected')
    require(len(x) != w, 'unequal color sizes exclude a dual')
    require(normal(x, w) != normal(y, w), 'full directed isomorphism')
    facts = full_invariants(x, w)
    require(facts == full_invariants(y, w), 'five invariants')
    print(f'n={n}, k={k}, lower={len(x)}, upper={w}')
    print('chain, interval, antichain histograms:', *(dict(sorted(h.items())) for h in facts[:3]))
    classes = []
    for size in range(k + 1):
        a, b = colored(x, w, size), colored(y, w, size)
        require(a == b, ('colored deck mismatch', size, a - b, b - a))
        classes.append(len(a))
    print('equal colored classes, starting at size 0:', classes)
    print('bounded cards through k:', sum(comb(n, j) for j in range(k + 1)))
    print('PASS')


if __name__ == '__main__':
    for args in PAIRS:
        replay(*args)
