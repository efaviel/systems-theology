"""Finite search over three-port bipartite cores built from six circulant blocks."""

from collections import Counter, defaultdict
from itertools import chain, combinations, permutations, product

import time

BITS = tuple(tuple((x >> j) & 1 for j in range(3)) for x in range(8))
SHIFTS = tuple(tuple(sum(BITS[x][j] << ((j + shift) % 3) for j in range(3))
                     for x in range(8)) for shift in range(3))
REVERSE = tuple(sum(BITS[x][j] << (-j % 3) for j in range(3)) for x in range(8))


def reps():
    seen = set()
    for a in product(range(8), repeat=6):
        if a in seen:
            continue
        yield a
        for flip in (False, True):
            b = tuple(REVERSE[x] for x in a) if flip else a
            for ra, rb, sc, sd in product(range(3), repeat=4):
                c, d, x, e, f, y = (
                    SHIFTS[(j-i)%3][v] for v, i, j in
                    zip(b, (ra,ra,ra,rb,rb,rb), (sc,sd,0,sc,sd,0))
                )
                seen.update(((c,d,x,e,f,y), (d,c,x,f,e,y), (e,f,y,c,d,x), (f,e,y,d,c,x)))
    assert len(seen) == 8**6


def build(pattern, p):
    # Two lower and two upper core orbits, with X the first upper vertices on the arms.
    # The arm lengths are 0, p, p+1. A missing edge is a single set bit.
    rows = []
    for i in range(6):
        b = pattern[3*(i//3):3*(i//3)+3]
        r = sum(BITS[b[j//3]][(j-i)%3] << j for j in range(6))
        rows.append(r + (BITS[b[2]][(1-i)%3] << 6) + (BITS[b[2]][(2-i)%3] << 7))
    if p == 1:
        rows.append(1 << 7)
    else:
        assert p == 2
        rows.extend((1 << 6, (1 << 7) + (1 << 8)))
    return tuple(rows)


def transpose(rows, u):
    return tuple(sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in range(u))


def iso(a, b, u):
    """Test exact isomorphism preserving both colors, including isolated vertices."""
    if a == b:
        return True
    ac, bc = transpose(a, u), transpose(b, u)
    if sorted(a) == sorted(b) or sorted(ac) == sorted(bc):
        return True
    def classes(rows, cols):
        out = defaultdict(list)
        for i, x in enumerate(rows):
            key = tuple(sorted(y.bit_count() for j, y in enumerate(cols) if (x >> j) & 1))
            out[key].append(i)
        return out
    left, right = classes(a, ac), classes(b, bc)
    if {k:len(v) for k,v in left.items()} != {k:len(v) for k,v in right.items()}:
        return False
    source = tuple(chain.from_iterable(left.values()))
    def encode(cols, order):
        return tuple(sorted(sum(((x >> i) & 1) << j for j,i in enumerate(order)) for x in cols))
    goal = encode(ac, source)
    for parts in product(*(permutations(right[k]) for k in left)):
        if goal == encode(bc, tuple(chain.from_iterable(parts))):
            return True
    return False


def masks(n, k):
    for I in combinations(range(n), k):
        yield I, sum(1 << i for i in I)


def degrees(rows, cols, samples):
    result = Counter()
    for I, mask in samples:
        key = (tuple(sorted((rows[i] & mask).bit_count() for i in I)),
               tuple(sorted((cols[j] & mask).bit_count() for j in I)))
        result[key] += 1
    return result


def incidence(rows, u):
    t = len(rows)
    return tuple(x << t for x in rows) + (0,) * u, (0,) * t + transpose(rows, u)


def scan(p):
    n, k, u = 2*p+13, p+8, p+7
    sizes = list(masks(n,k))
    stats = Counter()
    survivors = []
    for a in reps():
        b = tuple(REVERSE[x] for x in a)
        m, w = build(a,p), build(b,p)
        stats['representatives'] += 1
        if iso(m,w,u):
            stats['isomorphic'] += 1
            continue
        variants = []
        for complement in (True, False):
            v = (1<<u)-1 if complement else 0
            g, h = tuple(x^v for x in m), tuple(x^v for x in w)
            if degrees(*incidence(g,u),sizes) == degrees(*incidence(h,u),sizes):
                variants.append(complement)
        if variants:
            print('candidate',p,a,variants,m,w,flush=True)
            survivors.append((a,variants))
        else:
            stats['degree split in both orders'] += 1
    print('p',p,'interior size',n,'k',k,'survivors',len(survivors),'statistics',stats,flush=True)


if __name__ == '__main__':
    start = time.monotonic()
    scan(1)
    scan(2)
    print('elapsed',round(time.monotonic()-start,2))
