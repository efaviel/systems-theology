"""Deterministic finite checks of the folded signed-face construction.

The recovery routine takes only an opaque adjacency list and the two parameters.
The edge check at a cut simultaneously covers all induced cards avoiding its two slots.
Run with native Python, no external packages required.
"""

from collections import Counter, deque
from itertools import combinations, permutations
from math import ceil
from random import Random


def labels(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def prefixes(mask, i):
    return (mask & ((1 << i) - 1)).bit_count() & 1


def codes(t):
    m = (t - 1).bit_length()
    full = (1 << m) - 1
    pairs = [(i, full ^ i) for i in range(1 << (m - 1))]
    pairs.sort(key=lambda p: (2 * p[0].bit_count() != m, p[0]))
    chosen = sorted(y for p in pairs[:t // 2] for y in p)
    assert all(x in chosen for x in range(1 << m) if 2 * x.bit_count() == m)
    return chosen


def swapped(mask, a, b):
    return mask if ((mask >> a) ^ (mask >> b)) & 1 == 0 else mask ^ (1 << a) ^ (1 << b)


def transposition_sign(mask, a, b):
    left, right = (mask >> a) & 1, (mask >> b) & 1
    between = ((1 << b) - (1 << (a + 1))) & mask
    return (left & right) ^ ((left ^ right) & between.bit_count() & 1)


class Folded:
    def __init__(self, t, L, eps):
        assert t >= 8 and t % 4 == 0 and L >= 1
        self.t, self.L, self.eps = t, L, eps
        self.full = (1 << t) - 1
        self.odd = sum(1 << i for i in range(1, t, 2))
        self.code = codes(t)
        self.m = (t - 1).bit_length()
        self.adj, self.side = {}, {}
        for s in range(1, self.full):
            if (s.bit_count(), s) > ((self.full ^ s).bit_count(), self.full ^ s):
                continue
            for sign in range(1 if s.bit_count() == 1 else 2):
                self.add(('F', s, sign), s.bit_count() & 1)
        assert len(self.adj) == (1 << t) - t - 2
        for x in self.adj:
            _, s, sign = x
            if s.bit_count() < 2:
                continue
            reps = [(s, sign)]
            if s.bit_count() == t // 2:
                reps.append((self.full ^ s, sign ^ eps ^ self.parity(s)))
            for u, b in reps:
                for i in labels(u):
                    child = ('F', u ^ (1 << i), b ^ prefixes(u, i))
                    if child in self.adj:
                        self.join(x, child)
                    else:
                        assert child[1].bit_count() == 1 and child[2] == 1
        for j in range(self.m):
            self.add(('H', j), (L + 1) & 1)
        for i, code in enumerate(self.code):
            for d in range(1, L):
                self.add(self.slot(d, i), (d + 1) & 1)
                self.join(self.slot(d - 1, i), self.slot(d, i))
            for j in labels(code):
                self.join(self.slot(L - 1, i), ('H', j))
        assert len(self.adj) + 2 == (1 << t) + t * (L - 2) + self.m
        self.verify_graph()

    def add(self, x, side):
        assert x not in self.adj
        self.adj[x] = set()
        self.side[x] = side

    def join(self, x, y):
        assert self.side[x] != self.side[y] and x not in self.adj[y]
        self.adj[x].add(y)
        self.adj[y].add(x)

    def parity(self, s):
        return (s & self.odd).bit_count() & 1

    @staticmethod
    def slot(d, i):
        return ('F', 1 << i, 0) if d == 0 else ('T', d, i)

    def verify_graph(self):
        degree = {x: len(v) for x, v in self.adj.items()}
        assert all((degree[x] >= self.t - 1) == (x[0] == 'F') for x in self.adj)
        assert min(Counter(self.side.values()).values()) > 2 * max(degree.values())
        terminal = {self.slot(self.L - 1, i) for i in range(self.t)}
        terminal.update(('H', j) for j in range(self.m))
        seen = {}
        for center, nbrs in self.adj.items():
            for p, q in combinations(sorted(nbrs), 2):
                if (p, q) in seen:
                    assert {center, seen[p, q], p, q} <= terminal
                else:
                    seen[p, q] = center

    def transport(self, x, a, b, cut):
        if x[0] == 'H':
            return x
        if x[0] == 'T':
            _, d, i = x
            if d < cut:
                i = b if i == a else a if i == b else i
            return self.slot(d, i)
        _, s, sign = x
        sign ^= transposition_sign(s, a, b)
        s = swapped(s, a, b)
        if s.bit_count() == self.t // 2 and s > (self.full ^ s):
            sign ^= (1 ^ self.eps) ^ self.parity(s)
            s ^= self.full
        return ('F', s, sign)

    def verify_map(self, other, phi, omit):
        assert set(phi.values()) == other.adj.keys()
        assert {phi[x] for x in omit} == omit
        for x, nbrs in self.adj.items():
            assert self.side[x] == other.side[phi[x]]
            if x not in omit:
                assert {phi[y] for y in nbrs - omit} == other.adj[phi[x]] - omit

    def compare(self, other):
        assert Counter((self.side[x], len(y)) for x, y in self.adj.items()) == Counter(
            (other.side[x], len(y)) for x, y in other.adj.items())
        checked = 0
        for a, b in combinations(range(self.t), 2):
            for g in range(self.L):
                phi = {x: self.transport(x, a, b, g) for x in self.adj}
                omit = {self.slot(g, a), self.slot(g, b)}
                self.verify_map(other, phi, omit)
                checked += 1
            # Two labels coincide after deleting all the coordinates where they differ.
            phi = {x: self.transport(x, a, b, self.L) for x in self.adj}
            omit = {('H', j) for j in labels(self.code[a] ^ self.code[b])}
            self.verify_map(other, phi, omit)
            checked += 1
            # No selected rank-two face has its surviving endpoint at either port.
            phi = {x: self.transport(x, a, b, 0) if x[0] == 'F' and x[1].bit_count() >= 2
                   else x for x in self.adj}
            omit = {x for i in (a, b) for x in self.adj[self.slot(0, i)] if x[0] == 'F'}
            self.verify_map(other, phi, omit)
            checked += 1
            # Every selected support at this boundary avoids the transposition.
            for rank in range(3, self.t // 2):
                phi = {x: self.transport(x, a, b, 0) if x[0] == 'F' and x[1].bit_count() > rank
                       else x for x in self.adj}
                omit = {x for x in self.adj if x[0] == 'F' and x[1].bit_count() == rank and
                        x[1] & ((1 << a) | (1 << b))}
                self.verify_map(other, phi, omit)
                checked += 1
        omit = {x for x in self.adj if x[0] == 'F' and x[1].bit_count() == self.t // 2}
        self.verify_map(other, {x: x for x in self.adj}, omit)
        return checked + 1

    def opaque(self, seed):
        xs = list(self.adj)
        Random(seed).shuffle(xs)
        ids = {x: i for i, x in enumerate(xs)}
        return {ids[x]: {ids[y] for y in nbrs} for x, nbrs in self.adj.items()}


def distance(adj, starts, allowed):
    d = {x: 0 for x in starts}
    q = deque(starts)
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y in allowed and y not in d:
                d[y] = d[x] + 1
                q.append(y)
    assert d.keys() == allowed
    return d


def recover(adj, t, L):
    core = {x for x in adj if len(adj[x]) >= t - 1}
    depth = distance(adj, core, set(adj))
    hubs = sorted(x for x in adj if depth[x] == L)
    assert len(hubs) == (t - 1).bit_length()
    if L > 1:
        ports = {x for x in core if adj[x] - core}
    else:
        ports = {x for x in core if adj[x] - core or
                 (len(adj[x]) == t - 1 and all(len(adj[y]) == t - 1 for y in adj[x]))}
    assert len(ports) == t
    tips = {}
    for p in ports:
        x = p
        for d in range(1, L):
            x, = [y for y in adj[x] if depth[y] == d]
        tips[p] = x
    patterns = codes(t)
    for order in permutations(hubs):
        mask = {p: sum(1 << j for j, z in enumerate(order) if z in adj[x])
                for p, x in tips.items()}
        if sorted(mask.values()) == patterns:
            break
    else:
        raise AssertionError('No compatible hub labeling')
    face = {p: (1 << patterns.index(mask[p]), 0) for p in ports}
    rank = {x: d + 1 for x, d in distance(adj, ports, core).items()}

    def below(x):
        return [y for y in adj[x] & core if rank[y] == rank[x] - 1]

    triples = {}
    for z in core:
        if rank[z] == 3:
            a = {face[p][0] for y in below(z) for p in below(y)}
            assert len(a) == 3
            triples[z] = sum(a)

    def reconstruct(support, children):
        signs = set()
        for y in children:
            s, sign = face[y]
            assert s & support == s
            i, = labels(support ^ s)
            signs.add(sign ^ prefixes(support, i))
        sign, = signs
        return support, sign

    for x in core:
        if rank[x] == 2:
            s = (1 << t) - 1
            for y in adj[x] & core:
                if rank[y] == 3:
                    s &= triples[y]
            assert s.bit_count() == 2
            face[x] = reconstruct(s, below(x))
    for r in range(3, t // 2):
        for x in core:
            if rank[x] == r:
                s = 0
                for y in below(x):
                    s |= face[y][0]
                assert s.bit_count() == r
                face[x] = reconstruct(s, below(x))

    outputs = set()
    for x in core:
        if rank[x] == t // 2:
            low = below(x)
            a = [y for y in low if face[y][0] & 1]
            s = 0
            for y in a:
                s |= face[y][0]
            assert s.bit_count() == t // 2
            c = ((1 << t) - 1) ^ s
            _, b1 = reconstruct(s, [y for y in low if face[y][0] & s])
            _, b2 = reconstruct(c, [y for y in low if face[y][0] & c])
            outputs.add(b1 ^ b2 ^ (sum(labels(s)) & 1))
    bit, = outputs
    return bit


def run():
    for t, L in [(8, 1), (8, 2), (8, 5), (12, 1), (12, 3)]:
        g, h = Folded(t, L, 0), Folded(t, L, 1)
        for seed in range(3):
            assert recover(g.opaque(11 + seed), t, L) == 0
            assert recover(h.opaque(71 + seed), t, L) == 1
        checks = g.compare(h)
        bonus = t + g.m + sum(ceil((t - 1)/r) for r in range(3, t // 2))
        print(f't={t} L={L} n={len(g.adj) + 2} k_max={(t - 1)*L + bonus - 1} '
              f'cuts_and_swaps={checks} recoveries=6 PASS', flush=True)


if __name__ == '__main__':
    run()
