"""Enumerate the full automorphism group of the two-bit 4-port example.

The group is (C2 x C2) semidirect (Q8 semidirect C3). Its projection
to A4 kills the first C2 x C2 and the central involution of Q8.
No extension or graph library is needed.
"""

from collections import Counter, defaultdict
from itertools import product


def rotate(value, power):
    for _ in range(power % 3):
        value = (0, 2, 3, 1)[value]
    return value


def qmul(x, y):
    # 1, 2, 3, 4 stand for 1, i, j, k. Unit classes mod sign use xor.
    a, b = abs(x) - 1, abs(y) - 1
    sign = 1 if x * y > 0 else -1
    if a and b and (a == b or (a, b) in [(2, 1), (3, 2), (1, 3)]):
        sign = -sign
    return sign * ((a ^ b) + 1)


def mul(h, g):
    x, u, r = h
    y, v, s = g
    rotated = (1 if v > 0 else -1) * (rotate(abs(v) - 1, r) + 1)
    return (x ^ rotate(y, r), qmul(u, rotated), (r + s) % 3)


def base(h):
    _, u, r = h
    return (abs(u) - 1, r)


def right_coordinates(h):
    x, u, r = h
    return rotate(x, -r) + (4 if u < 0 else 0)


def bit(character, x):
    return (character & x).bit_count() % 2


def source_character(s, output):
    # Conjugating a kernel shift by s^{-1} rotates its first two bits.
    r = s[2]
    return sum(
        1 << j for j in range(3)
        if bit(output, (rotate((1 << j) & 3, -r) | ((1 << j) & 4)))
    )


def structure():
    elements = list(product(range(4), (1, -1, 2, -2, 3, -3, 4, -4), range(3)))
    generators = [(0, 2, 0), (0, 1, 1), (1, 1, 0)]
    bases = sorted({base(h) for h in elements})
    labels = []
    colors = []
    vertices = {}

    def add(key, color):
        vertices[key] = len(labels)
        labels.append(key)
        colors.append(color)

    for x in range(4):
        add(("P", x), 0)
    for q in bases:
        add(("Q", q), 1)
        for character in (1, 2, 3, 4):
            for b in range(2):
                add(("L", q, character, b), 1 + character)
        for z in range(4):
            add(("U", q, z), 6)

    relations = set()

    def relate(role, x, y):
        relations.add((role, vertices[x], vertices[y]))

    for q in bases:
        u, r = q
        for x in range(4):
            relate(("port", x), ("Q", q), ("P", u ^ rotate(x, r)))
        for character in (1, 2, 3, 4):
            for b in range(2):
                relate(("base", 0), ("L", q, character, b), ("Q", q))
        for z in range(4):
            relate(("base", 0), ("U", q, z), ("Q", q))
            for character in (1, 2, 3):
                relate(("projection", character), ("U", q, z), ("L", q, character, bit(character, z)))
    for h in elements:
        q, z = base(h), right_coordinates(h)
        for index, s in enumerate(generators):
            g = mul(h, s)
            w, y = base(g), right_coordinates(g)
            relate(("base multiplication", index), ("Q", q), ("Q", w))
            for output in (1, 2, 4):
                source = source_character(s, output)
                relate(
                    ("line multiplication", index, output),
                    ("L", q, source, bit(source, z)), ("L", w, output, bit(output, y)),
                )
    # Each lift of the nontrivial base translation has order four.
    for h in elements:
        if base(h) == (1, 0):
            assert mul(h, h) == (0, -1, 0)
    return labels, colors, relations


def automorphisms(colors, edges):
    ids = {r: j for j, r in enumerate(sorted({r for r, _, _ in edges}))}
    adj = [[] for _ in colors]
    for r, x, y in edges:
        adj[x].append((2 * ids[r], y))
        adj[y].append((2 * ids[r] + 1, x))
    maps = []
    nodes = 0

    def signatures(c):
        return [(c[x], tuple(sorted((role, c[y]) for role, y in adj[x]))) for x in range(len(c))]

    def search(a, b):
        nonlocal nodes
        nodes += 1
        while True:
            sa, sb = signatures(a), signatures(b)
            if Counter(sa) != Counter(sb):
                return
            alphabet = {s: j for j, s in enumerate(sorted(set(sa)))}
            na = [alphabet[s] for s in sa]
            nb = [alphabet[s] for s in sb]
            stable = len(alphabet) == len(set(a))
            a, b = na, nb
            if stable:
                break
        buckets_a, buckets_b = defaultdict(list), defaultdict(list)
        for x, (u, v) in enumerate(zip(a, b)):
            buckets_a[u].append(x)
            buckets_b[v].append(x)
        unresolved = [(len(v), k) for k, v in buckets_a.items() if len(v) > 1]
        if not unresolved:
            mapping = tuple(buckets_b[c][0] for c in a)
            assert {(r, mapping[x], mapping[y]) for r, x, y in edges} == edges
            maps.append(mapping)
            return
        _, c = min(unresolved)
        x = buckets_a[c][0]
        fresh = max(a) + 1
        for y in buckets_b[c]:
            left, right = a.copy(), b.copy()
            left[x] = right[y] = fresh
            search(left, right)

    search(colors, colors)
    return maps, nodes


def poset_cover_graph(colors, edges):
    """Replace directed incidences by a poset and recover colors from one fixed chain."""
    tags = [c + 1 for c in colors]
    middle = max(tags) + 1
    roles = sorted({r for r, _, _ in edges})
    top = {role: middle + 2 + j for j, role in enumerate(roles)}
    cover = set()
    for role, x, y in sorted(edges):
        left = len(tags)
        right, edge_point = left + 1, left + 2
        tags.extend([middle, middle + 1, top[role]])
        for a, b in [(x, left), (y, right), (left, edge_point), (right, edge_point)]:
            cover.add((0, a, b))
    chain_start = len(tags)
    chain_length = max(tags) + 4
    for x, tag in enumerate(tags):
        cover.add((0, chain_start + tag - 1, x))
    for j in range(chain_length - 1):
        cover.add((0, chain_start + j, chain_start + j + 1))
    return [0] * (chain_start + chain_length), cover


if __name__ == "__main__":
    vertices, colors, relations = structure()
    group, nodes = automorphisms(colors, relations)
    on_ports = {g[:4] for g in group}
    kernel = [g for g in group if g[:4] == tuple(range(4))]
    remaining = set(range(len(vertices)))
    orbit_sizes = Counter()
    while remaining:
        x = min(remaining)
        orbit = {g[x] for g in kernel}
        orbit_sizes[len(orbit)] += 1
        remaining -= orbit
    assert len(vertices) == 160 and len(group) == 96 and len(on_ports) == 12 and len(kernel) == 8
    assert all(sum(a > b for j, a in enumerate(g) for b in g[j + 1:]) % 2 == 0 for g in on_ports)
    assert orbit_sizes == {1: 16, 2: 48, 4: 12}
    print(f"PASS {len(vertices)} vertices, {len(relations)} directed labelled edges, {nodes} search nodes")
    print(f"PASS full group {len(group)}, port image {len(on_ports)}, port kernel {len(kernel)}")
    print(f"PASS kernel orbits by size {dict(sorted(orbit_sizes.items()))}, nonsplit involution test")

    import sys

    if "--poset" in sys.argv:
        bare, covers = poset_cover_graph(colors, relations)
        lifted, poset_nodes = automorphisms(bare, covers)
        assert {g[:len(vertices)] for g in lifted} == set(group)
        assert len(lifted) == len(group)
        print(f"PASS uncoloured poset: {len(bare)} vertices, {len(covers)} covers, {poset_nodes} nodes")
