"""Reconstruct the signed binary divergence core at four ports over F2."""
from collections import Counter
from itertools import combinations

from CheckTwoBit import automorphisms


def points_in(mask, t):
    return [i for i in range(t) if mask & (1 << i)]


def permute(mask, perm):
    return sum(1 << perm[i] for i in points_in(mask, len(perm)))


def model(t, p, top_sign):
    vertices, tags = [], []
    indices = {}
    relations = set()
    full = (1 << t) - 1

    def add(obj, role):
        indices[obj] = len(vertices)
        vertices.append(obj)
        tags.append(role)

    def relate(role, x, y):
        relations.add((role, indices[x], indices[y]))

    for i in range(t):
        add(("port", i), ("port",))
    for i in range(t):
        for s in range(1, full):
            if s & (1 << i):
                continue
            for b in range(p):
                marked = (s == full ^ (1 << i)) and b == int(i == 0)
                add(("sum", i, s, b), ("sum", marked))
            for j in range(t):
                if j != i and not s & (1 << j):
                    for b in range(p):
                        for c in range(p):
                            add(("cell", i, s, j, b, c), ("cell",))
    for s in range(1, full + 1):
        for b in range(2):
            add(("face", s, b), ("face", s.bit_count() == 1 and b == 0, s == full and b == top_sign))

    for obj in vertices:
        if obj[0] == "sum":
            _, i, s, b = obj
            relate("center", obj, ("port", i))
            for j in points_in(s, t):
                relate("member", obj, ("port", j))
            relate("successor", obj, ("sum", i, s, (b + 1) % p))
            if s.bit_count() == 1:
                j = s.bit_length() - 1
                relate("reverse", obj, ("sum", j, 1 << i, -b % p))
        elif obj[0] == "cell":
            _, i, s, j, b, c = obj
            relate("left", obj, ("sum", i, s, b))
            relate("addend", obj, ("sum", i, 1 << j, c))
            relate("result", obj, ("sum", i, s | (1 << j), (b + c) % p))
        elif obj[0] == "face":
            _, s, b = obj
            labels = points_in(s, t)
            for rank, j in enumerate(labels):
                relate("face member", obj, ("port", j))
                if len(labels) > 1:
                    relate("facet", obj, ("face", s ^ (1 << j), b ^ (rank % 2)))
    colors = {name: j for j, name in enumerate(sorted(set(tags)))}
    return vertices, indices, [colors[tag] for tag in tags], relations


def odd_sign_exchange(vertices, indices, left, right, edges):
    perm = (1, 0, 2, 3)

    def shift(i, s):
        return int(i in (0, 1) and s & (1 << (1 - i)) != 0)

    def act(obj):
        match obj:
            case ("port", i):
                return ("port", perm[i])
            case ("face", s, b):
                images = [perm[i] for i in points_in(s, 4)]
                inversions = sum(x > y for j, x in enumerate(images) for y in images[j + 1:])
                return ("face", permute(s, perm), b ^ (inversions % 2))
            case ("sum", i, s, b):
                u, v = perm[i], permute(s, perm)
                return ("sum", u, v, b ^ shift(u, v))
            case ("cell", i, s, j, b, c):
                u, v, w = perm[i], permute(s, perm), perm[j]
                return ("cell", u, v, w, b ^ shift(u, v), c ^ shift(u, 1 << w))
        raise ValueError(obj)

    mapping = [indices[act(v)] for v in vertices]
    assert len(set(mapping)) == len(vertices)
    assert all(left[x] == right[y] for x, y in enumerate(mapping))
    assert {(r, mapping[x], mapping[y]) for r, x, y in edges} == edges


if __name__ == "__main__":
    vertices, indices, pos, edges = model(4, 2, 0)
    other, _, neg, other_edges = model(4, 2, 1)
    assert vertices == other and edges == other_edges
    odd_sign_exchange(vertices, indices, pos, neg, edges)
    group, nodes = automorphisms(pos, edges)
    on_ports = {g[:4] for g in group}
    identity = tuple(range(len(vertices)))
    involutions = [g for g in group if all(g[g[x]] == x for x in range(len(g)))]
    a = [g for g in involutions if g[:4] == (1, 0, 3, 2)]
    b = [g for g in involutions if g[:4] == (2, 3, 0, 1)]
    assert a and b and not any(
        all(f[h[x]] == h[f[x]] for x in range(len(vertices))) for f in a for h in b
    )
    kernel = [g for g in group if g[:4] == identity[:4]]
    assert len(group) == 96 and len(on_ports) == 12 and len(kernel) == 8
    assert all(sum(x > y for j, x in enumerate(g) for y in g[j + 1:]) % 2 == 0 for g in on_ports)
    remaining, orbits = set(range(len(vertices))), Counter()
    while remaining:
        orbit = {g[min(remaining)] for g in kernel}
        orbits[len(orbit)] += 1
        remaining -= orbit
    assert max(orbits) == 4
    print(f"PASS {len(vertices)} vertices, {len(edges)} directed incidences, {nodes} search nodes")
    print(f"PASS group {len(group)}, port image {len(on_ports)}, kernel {len(kernel)}, orbits {dict(sorted(orbits.items()))}")
    print("PASS prescribed odd sign exchange and nonsplit Klein four lift check")
