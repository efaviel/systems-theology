"""Small exact checks for the coset switching obstruction. Python standard library."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial


def build(fibers, left, edges, compatible):
    vertices = [(u, x) for u, fiber in enumerate(fibers) for x in fiber]
    lower = [v for v in vertices if v[0] in left]
    upper = [v for v in vertices if v[0] not in left]
    nbrs = {x: set() for x in lower}
    for u, v in edges:
        for x, y in product(fibers[u], fibers[v]):
            if compatible(u, v, x, y):
                nbrs[u, x].add((v, y))
    return lower, upper, nbrs


def local_flow(left, edges, modulus, charge):
    v = 1 + max(max(e) for e in edges)
    around = [sorted(e for e in edges if u in e) for u in range(v)]
    fibers = [[x for x in product(range(modulus), repeat=len(around[u]))
               if sum(x) % modulus == 0] for u in range(v)]
    twisted = edges[0]

    def compatible(u, w, x, y):
        e = (u, w)
        # Both ranks list their edge values with the same sign convention.
        return (y[around[w].index(e)] - x[around[u].index(e)]) % modulus == (
            charge if e == twisted else 0)

    return build(fibers, left, edges, compatible)


def complement(graph):
    lower, upper, nbrs = graph
    return lower, upper, {x: set(upper) - nbrs[x] for x in lower}


def bounded(graph):
    left, right, nbrs = complement(graph)
    vertices = ['bottom', *left, *right, 'top']
    before = {(x, y) for x, ys in nbrs.items() for y in ys}
    before.update(('bottom', x) for x in vertices if x != 'bottom')
    before.update((x, 'top') for x in vertices if x != 'top')
    return vertices, before


def deck(ordered, k):
    vertices, before = ordered
    counts = Counter()
    saved = {}
    for chosen in combinations(vertices, k):
        raw = tuple(tuple((x, y) in before for y in chosen) for x in chosen)
        if raw not in saved:
            saved[raw] = min(tuple(raw[i][j] for i in p for j in p)
                             for p in permutations(range(k)))
        counts[saved[raw]] += 1
    return counts


def exact_separation(x, y, limit):
    first, second = bounded(x), bounded(y)
    for j in range(1, limit + 1):
        if deck(first, j) != deck(second, j):
            return j
    return None


def biclique_homs(graph, l, r):
    left, right, nbrs = graph
    total = 0
    for chosen in product(left, repeat=l):
        allowed = set(right)
        for x in chosen:
            allowed &= nbrs[x]
        total += len(allowed) ** r
    return total


def cycle_homs(graph, length):
    lower, upper, nbrs = graph
    rev = {y: {x for x in lower if y in nbrs[x]} for y in upper}
    total = 0
    for start in lower:
        ways = {start: 1}
        for i in range(length):
            nxt = Counter()
            for x, cnt in ways.items():
                for y in (rev if i % 2 else nbrs)[x]:
                    nxt[y] += cnt
            ways = nxt
        total += ways.get(start, 0)
    return total


def nonabelian_square(edges):
    s3 = list(permutations(range(3)))
    trans = (1, 0, 2)
    def comp(g, h):
        return tuple(g[h[i]] for i in range(3))
    def make(odd):
        def compatible(u, v, x, y):
            return (comp(trans, x) if odd and (u, v) == edges[0] else x) == y
        return build([s3] * 4, {0, 1}, edges, compatible)
    return make(False), make(True)


def run():
    for v in [3, 4, 5]:
        left = set(range(0, v, 2))
        edges = [(i, i+1) if i in left else (i+1, i) for i in range(v-1)]
        x, y = [local_flow(left, edges, 2, c) for c in (0, 1)]
        n = len(x[0]) + len(x[1]) + 2
        first = exact_separation(x, y, v)
        assert first == v and n == 2*v
        print(f'path {v}: n={n}, first bounded deck difference={first}')
    for d in (2, 3):
        edges = list(product(range(d), range(d, 2*d)))
        x, y = [local_flow(set(range(d)), edges, 2, c) for c in (0, 1)]
        raw = tuple(biclique_homs(g, d, d) for g in (x, y))
        pos = tuple(biclique_homs(complement(g), d, d) for g in (x, y))
        expected = factorial(d)**2 * 2**(d*d - 2*d + 1)
        assert raw[0] - raw[1] == expected
        assert pos[0] - pos[1] == (-1)**(d*d) * expected
        if d == 2:
            assert exact_separation(x, y, 4) == 4
        print(f'K{d},{d}: raw hom={raw}, strict interior hom={pos}')
    edges = list(product(range(2), range(2, 4)))
    x, y = nonabelian_square(edges)
    counts = tuple(biclique_homs(complement(g), 2, 2) for g in (x, y))
    assert counts[0] - counts[1] == 4*6
    print(f'S3 nonnormal diagonal: strict interior hom={counts}')
    x, y = [local_flow({0, 1}, edges, 4, c) for c in (2, 1)]
    counts = tuple(cycle_homs(complement(g), 8) for g in (x, y))
    assert counts[0] - counts[1] == 16
    print(f'Z/4 flux order 2 versus 4: strict interior C8 hom={counts}')


if __name__ == '__main__':
    run()
