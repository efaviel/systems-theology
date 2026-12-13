"""Finite self-tests for the oriented-subset construction of connected collars.

Standard Python 3.  The proof for all parameters is in Arms.tex.  This script
checks every possible choice of the two swapped labels and every cut in its
test cases. Checking all edges away from the gap simultaneously handles all
cards choosing that gap, including orders far too large to enumerate.
"""
from itertools import combinations
from collections import Counter


def check(p, msg):
    if not p:
        raise ValueError(msg)


def signed_vertices(t, parity):
    full = (1 << t) - 1
    for s in range(1, full):
        yield ('s', s, 0)
        yield ('s', s, 1)
    yield ('s', full, parity)


def bits(mask):
    while mask:
        l = mask & -mask
        yield l.bit_length() - 1
        mask ^= l


def build(t, L, parity):
    colors, graph = {}, {}

    def add(x, c):
        check(x not in colors, ('duplicate', x))
        colors[x] = c
        graph[x] = set()

    def edge(x, y):
        check(colors[x] != colors[y] and y not in graph[x], ('edge', x, y))
        graph[x].add(y)
        graph[y].add(x)

    for v in signed_vertices(t, parity):
        add(v, 0)
    for v in signed_vertices(t, parity):
        _, s, sign = v
        if s.bit_count() > 1:
            for r, i in enumerate(bits(s)):
                w = ('s', s ^ (1 << i), sign ^ (r & 1))
                u = ('e', s, sign, i)
                add(u, 1)
                edge(v, u)
                edge(w, u)
    for i in range(t):
        p, q = ('s', 1 << i, 0), ('s', 1 << i, 1)
        x = p
        for j in (1, 2, 3):
            y = ('b', i, j)
            add(y, j % 2)
            edge(x, y)
            x = y
        edge(x, q)
        x = p
        for j in range(1, L + i + 1):
            y = ('a', i, j)
            add(y, j % 2)
            edge(x, y)
            x = y
    return colors, graph


def transposition(a, b, g):
    def swap(i):
        return b if i == a else a if i == b else i

    def move(v):
        tag, x, y = v[:3]
        if tag == 'a':
            return (tag, swap(x) if y < g else x, y)
        if tag == 'b':
            return (tag, swap(x), y)
        image = [swap(i) for i in bits(x)]
        twist = sum(i > j for i, j in combinations(image, 2)) % 2
        z = (tag, sum(1 << i for i in image), y ^ twist)
        return z if tag == 's' else z + (swap(v[3]),)
    return move


def recover(colors, G, t, L):
    """Recover top sign without using vertex names or built-in level labels."""
    nodes = {v for v in G if len(G[v]) >= 3}
    near = {v: set() for v in nodes}
    pair = {}
    labels = {}
    for v in nodes:
        check(colors[v] == 0, 'branch color')
        for u in G[v]:
            x, y, length = v, u, 1
            while len(G[y]) == 2:
                x, y = y, next(iter(G[y] - {x}))
                length += 1
            if len(G[y]) == 1:
                check(0 <= length - L < t and v not in labels, 'leaf length')
                labels[v] = (1 << (length - L), 0)
            elif length == 4:
                check(v not in pair, 'pairing')
                pair[v] = y
            else:
                check(length == 2, 'facet path')
                near[v].add(y)
    check(len(labels) == t and len(set(labels.values())) == t, 'ports')
    frontier = set(labels)
    for v in list(frontier):
        labels[pair[v]] = (labels[v][0], 1)
        frontier.add(pair[v])
    for r in range(2, t + 1):
        nxt = set().union(*(near[x] for x in frontier)) - labels.keys()
        for y in nxt:
            parents = near[y] & frontier
            mask = 0
            for x in parents:
                mask |= labels[x][0]
            check(mask.bit_count() == len(parents) == r, 'rank')
            signs = set()
            for x in parents:
                v, sign = labels[x]
                drop = v ^ mask
                check(drop.bit_count() == 1, 'facet support')
                signs.add(sign ^ ((mask & (drop - 1)).bit_count() % 2))
            check(len(signs) == 1, 'facet orientation')
            labels[y] = (mask, signs.pop())
        frontier = nxt
    check(len(frontier) == 1 and set(labels) == nodes, 'unique top')
    return labels[next(iter(frontier))][1]


def test(t, L):
    A, B = [build(t, L, p) for p in (0, 1)]
    c, G = A
    d, H = B
    check(recover(c, G, t, L) == 0 and recover(d, H, t, L) == 1, 'rigidity')
    check(len(G) == (t + 2) * 2**t - 3 + t * L + t * (t - 1) // 2, 'order')
    check(Counter((c[v], len(G[v])) for v in G) ==
          Counter((d[v], len(H[v])) for v in H), 'bidegrees')
    for col, graph in (A, B):
        check(min(Counter(col.values()).values()) > 2 * (t + 1), 'complement connected')
        check(max(map(len, graph.values())) == t + 1, 'maximum degree')
        seen = set()
        for v in graph:
            if col[v] == 0:
                for y, z in combinations(graph[v], 2):
                    key = frozenset((y, z))
                    check(key not in seen, 'four-cycle')
                    seen.add(key)
    count = 0
    for g in range(1, L + 1):
        for a, b in combinations(range(t), 2):
            move = transposition(a, b, g)
            skip = {('a', a, g), ('a', b, g)}
            check({move(x) for x in G} == H.keys(), 'bijection')
            for x in G:
                y = move(x)
                check(move(y) == x and c[x] == d[y], 'inverse and sides')
                if x not in skip:
                    check({move(z) for z in G[x] - skip} == H[y] - skip,
                          ('restricted graph', a, b, g, x))
            count += 1
    print(f't={t} L={L} n={len(G)+2} k<={(t-1)*L-1} '
          f'all {count} cuts and swaps PASS')


if __name__ == '__main__':
    for pair in ((4, 1), (4, 9), (5, 4), (6, 2), (6, 24), (7, 6), (8, 2)):
        test(*pair)
