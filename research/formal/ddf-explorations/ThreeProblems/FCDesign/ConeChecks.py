"""Check the integer separations of the small icosahedral subcones with Python 3."""
from itertools import combinations
from pathlib import Path
import json


def mask(labels):
    return sum(1 << v for v in labels)


def faces():
    out = set()
    for i in range(5):
        j = (i+1) % 5
        for vertices in [(10, i, j), (11, 5+i, 5+j), (i, j, 5+i), (5+i, 5+j, j)]:
            out.add(mask(vertices))
    return out


def symmetries(triangles):
    neighbors = [{y for y in range(12) if y != x and
                  any(f & mask((x, y)) == mask((x, y)) for f in triangles)}
                 for x in range(12)]

    def extend(p):
        if len(p) == 12:
            yield tuple(p[i] for i in range(12))
            return
        vertex = max((i for i in range(12) if i not in p),
                     key=lambda i: len(neighbors[i] & p.keys()))
        for dest in set(range(12)) - set(p.values()):
            if all((a in neighbors[vertex]) == (b in neighbors[dest]) for a, b in p.items()):
                yield from extend({**p, vertex: dest})

    group = list(extend({}))
    assert len(group) == len(set(group)) == 120
    for p in group:
        assert {mask(p[i] for i in range(12) if f >> i & 1) for f in triangles} == triangles
    return group


def induced(triangles, outer):
    keep = mask(outer)
    return [(1 << len(outer)) | mask(i for i, x in enumerate(outer) if f >> x & 1)
            for f in triangles if f & keep == f]


def certify(n, blocks, rows):
    margin = [0] * n
    for weight, pivot, basis in rows:
        assert weight > 0 and 0 <= pivot < n
        assert all(0 < q < (1 << n) and q >> pivot & 1 for q in basis)
        assert all(not g >> pivot & 1 or any(q & g == q for q in basis) for g in blocks)
        # Sets avoiding the pivot and sets containing a basis element form a
        # union-closed family. Coverage above puts every generator in it.
        test = [s for s in range(1 << n) if not s >> pivot & 1 or
                any(s & q == q for q in basis)]
        for i in range(n):
            margin[i] += weight * (2*sum(s >> i & 1 for s in test) - len(test))
    assert max(margin) < 0, (n, blocks, margin)


def main():
    triangles = faces()
    group = symmetries(triangles)
    records = json.loads(Path(__file__).with_name("ConeWitnesses.json").read_text(encoding="utf-8"))
    covered = {n: set() for n in (8, 9, 10)}
    for n, outer, witness in records:
        assert len(outer) == len(set(outer)) == n-1 and outer == sorted(outer)
        certify(n, induced(triangles, outer), witness)
        orbit = {tuple(sorted(p[x] for x in outer)) for p in group}
        assert not (covered[n] & orbit)
        covered[n].update(orbit)
    assert [len(covered[n]) for n in (8, 9, 10)] == [792, 405, 80]
    for n in covered:
        all_sets = list(combinations(range(12), n-1))
        sizes = [len(induced(triangles, outer)) for outer in all_sets]
        print(n, "points,", len(covered[n]), "strictly separated of", len(all_sets),
              "subcones,", max(sizes), "maximum blocks")


if __name__ == "__main__":
    main()

