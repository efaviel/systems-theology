"""Resolve every finite filter tie and independently recheck sampled inventories."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import re


MASK32 = 2**32 - 1
MASK64 = 2**64 - 1
SYMBOL = (873211, 9146773, 6240163, 604061)
EMPTY, LEAF = 0, 1
NODES = [('e', ()), ('x', ())]
SIZES = [0, 1]
CODES = dict(zip(NODES, range(2)))
EDGES = ((0, 2), (1, 2), (1, 3))


def combine(op, children):
    """Canonical flattened strong-module decomposition, with empty substitution."""
    if op == 'N':
        keep = tuple(i for i, h in enumerate(children) if h)
        if len(keep) != 4:
            if not keep:
                return EMPTY
            if len(keep) == 1:
                return children[keep[0]]
            if len(keep) == 2:
                return combine('S' if keep in EDGES else 'P', [children[i] for i in keep])
            a, b, c, d = children
            if not a:
                return combine('S', [b, combine('P', [c, d])])
            if not b:
                return combine('P', [combine('S', [a, c]), d])
            if not c:
                return combine('P', [a, combine('S', [b, d])])
            return combine('S', [combine('P', [a, b]), c])
    else:
        flat = []
        for child in children:
            if NODES[child][0] == op:
                flat.extend(NODES[child][1])
            elif child:
                flat.append(child)
        if not flat:
            return EMPTY
        if len(flat) == 1:
            return flat[0]
        children = sorted(flat) if op == 'P' else flat
    key = (op, tuple(children))
    if key not in CODES:
        CODES[key] = len(NODES)
        NODES.append(key)
        SIZES.append(sum(SIZES[c] for c in children))
    return CODES[key]


def parse(text):
    stream = iter(re.findall(r'[xPSN]', text))
    def one():
        op = next(stream)
        if op == 'x':
            return LEAF
        return combine(op, [one() for _ in range(4 if op == 'N' else 2)])
    value = one()
    if next(stream, None) is not None:
        raise ValueError("trailing nodes")
    return value


@cache
def rows(h):
    """Strict successor masks in topological order."""
    op, children = NODES[h]
    if op in ('e', 'x'):
        return (0,) * SIZES[h]
    offsets = []
    pos = 0
    for child in children:
        offsets.append(pos)
        pos += SIZES[child]
    out = []
    for i, child in enumerate(children):
        above = sum(((1 << SIZES[c]) - 1) << offsets[j] for j, c in enumerate(children)
                    if (op == 'S' and i < j) or (op == 'N' and (i, j) in EDGES))
        out.extend((w << offsets[i]) | above for w in rows(child))
    return tuple(out)


@cache
def degrees(h):
    r = rows(h)
    return tuple(sorted((sum((w >> i) & 1 for w in r), v.bit_count())
                        for i, v in enumerate(r)))


@cache
def delete(h):
    if h == LEAF:
        return {EMPTY: 1}
    op, children = NODES[h]
    out = Counter()
    for i, child in enumerate(children):
        for smaller, num in delete(child).items():
            out[combine(op, (*children[:i], smaller, *children[i+1:]))] += num
    if sum(out.values()) != SIZES[h]:
        raise AssertionError("bad one-card inventory")
    return out


@cache
def deck(h, k):
    n = SIZES[h]
    if k == n:
        return {h: 1}
    out = Counter()
    for sub, multiple in delete(h).items():
        for key, count in deck(sub, k).items():
            out[key] += multiple * count
    if any(count % (n-k) for count in out.values()):
        raise AssertionError("nonintegral card multiplicities")
    final = {key: v//(n-k) for key, v in out.items()}
    if sum(final.values()) != comb(n, k):
        raise AssertionError("wrong total card multiplicity")
    return final


def matrix(a, b):
    r, s, t, u = a
    v, w, x, y = b
    return tuple(z & MASK32 for z in (r*v+s*x, r*w+s*y, t*v+u*x, t*w+u*y))


def diagonal(a):
    p, q, r, s = a
    v = [p, s, p+q, s+r]
    for i,j,k,c in [(0,1,2,7),(3,0,1,11),(2,3,0,5),(1,2,3,13)]:
        v[i] += c*(v[j]-v[k])
    return [x & MASK32 for x in v]


def parallel(a, b):
    v = [x*y for x, y in zip(diagonal(a), diagonal(b))]
    for i,j,k,c in [(1,2,3,13),(2,3,0,5),(3,0,1,11),(0,1,2,7)]:
        v[i] -= c*(v[j]-v[k])
    return tuple(x & MASK32 for x in (v[0], v[2]-v[0], v[3]-v[1], v[1]))


@cache
def value(h):
    op, children = NODES[h]
    if h == LEAF:
        return SYMBOL
    if op in ('P','S'):
        v = (1,0,0,1)
        for child in children:
            v = (matrix if op == 'S' else parallel)(v, value(child))
        return v
    a,b,c,d = map(value, children)
    # Three ordinary series-parallel quotients with the indicated edges removed.
    first = parallel(a, matrix(b, parallel(c,d)))
    second = parallel(matrix(parallel(a,b), c), d)
    third = parallel(parallel(a, matrix(b,c)), d)
    return tuple((x+y-z) & MASK32 for x,y,z in zip(first, second, third))


def audit(h, expected, cards_only):
    polynomial = [0]*4
    for t, count in deck(h, 9).items():
        for i, a in enumerate(value(t)):
            polynomial[i] += count*a
    u, v, mod = ((0x92e6af81a2f46881, 0xc17e0dbdef4f3781, 2**63) if cards_only
                 else (0x92e6af81a2f468a5, 0xc17e0dbdef4f371b, 2**64))
    profile = sum(pow(u, a, mod)*pow(v, b, mod) for a, b in degrees(h)) % mod
    if cards_only:
        mixed = sum(sum(comb(p,a)*comb(q,b) for p,q in degrees(h))*(u-1)**a*(v-1)**b
                    for a in range(9) for b in range(9-a))
        if mixed % mod != profile:
            raise AssertionError("nine-card star expansion disagrees")
    if [x & MASK32 for x in polynomial] + [profile] != expected:
        raise AssertionError("independent direct-deck value disagrees")


@cache
def profile_moments(profile):
    return tuple(sum(comb(p, a)*comb(q, b) for p, q in profile)
                 for a in range(9) for b in range(9-a))


def filter_pair(h, g, cards_only):
    if h == g:
        raise AssertionError("enumerator emitted an isomorphic pair")
    if degrees(h) != degrees(g):
        if not cards_only:
            return 'joint degree'
        if profile_moments(degrees(h)) != profile_moments(degrees(g)):
            return 'nine-card rooted stars'
    def comps(v):
        return NODES[v][1] if NODES[v][0] == 'P' else (v,)
    diff = Counter(comps(h))
    diff.subtract(comps(g))
    different = {v for v, count in diff.items() if count}
    if different and max(map(SIZES.__getitem__, different)) <= 9:
        return 'largest differing connected component'
    if deck(h, 9) != deck(g, 9):
        return 'exact nine-deck'
    return 'unresolved'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('prefix', type=Path)
    ap.add_argument('--through', type=int, default=15)
    ap.add_argument('--cards-only', action='store_true')
    ap.add_argument('--sample-count', type=int, default=24)
    args = ap.parse_args()
    for n in range(9, args.through + 1):
        prefix = args.prefix.parent / (args.prefix.name + '_' + str(n))
        samples = prefix.with_suffix('.samples').read_text().splitlines()
        if len(samples) != 24:
            raise ValueError("incomplete samples")
        for row in samples[:args.sample_count]:
            shape, *key = row.split()
            audit(parse(shape), list(map(int, key)), args.cards_only)
        outcomes = Counter()
        for line in prefix.with_suffix('.ties').read_text().splitlines():
            group = [parse(t) for t in line.split()]
            for h,g in combinations(group, 2):
                reason = filter_pair(h, g, args.cards_only)
                outcomes[reason] += 1
                if reason == 'unresolved':
                    print('unresolved', n, line, flush=True)
        print(n, 'samples', min(len(samples), args.sample_count),
              'exact separation', dict(outcomes), flush=True)
        if outcomes['unresolved']:
            raise SystemExit(1)
        deck.cache_clear()


if __name__ == '__main__':
    main()
