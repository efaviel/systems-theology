"""Exhaustive, dependency-free replay of two directed deck collisions.

Run with an ordinary Python 3.12 interpreter. Counts use vertex subsets once,
including subsets with either or both global bounds. The input orders are
constructed from paths, independently of the Lean row masks.
"""

from collections import Counter
from itertools import combinations
from math import comb

B = (11, 12, 13)
C = (14, 15, 16)


def order(paths, vertices, sign):
    edges = {(0, j) for j in vertices if j != 0} | {(i, 1) for i in vertices if i != 1}
    for i, path in enumerate(paths):
        for d in range(0, len(path), 2):
            x = path[d]
            for j, other in enumerate(paths):
                for e in range(1, len(other), 2):
                    if i != j or abs(d - e) != 1:
                        edges.add((x, other[e]))
            higher = B + C if d else (B[i], C[i], C[(i + sign) % 3])
            edges.update((x, y) for y in higher)
        edges.add((B[i], C[i]))
    assert all((x, x) not in edges for x in vertices)
    assert all((x, z) in edges for x, y in edges for w, z in edges if w == y)
    interior = set(vertices[2:])
    reached = {2}
    while reached != interior:
        nxt = reached | {
            y for x in reached for y in interior if (x, y) in edges or (y, x) in edges
        }
        assert nxt != reached
        reached = nxt
    return edges


def plan(card, paths, vertices):
    """Return the ambient permutation for the first usable test."""
    perm = list(vertices)
    m = len(paths[0]) - 1
    p = len(paths[1]) - len(paths[0])

    def swap(i, j, through):
        for group in (B, C):
            perm[group[i]], perm[group[j]] = group[j], group[i]
        for d in range(through + 1):
            x, y = paths[i][d], paths[j][d]
            perm[x], perm[y] = y, x
        return tuple(perm)

    if paths[1][m + 1] not in card:
        return swap(0, 1, m)
    if paths[2][m + 1] not in card:
        return swap(0, 2, m)
    if paths[2][-1] not in card:
        return swap(1, 2, m + p)
    for d in range(m + p, m + 1, -1):
        if paths[1][d] not in card and paths[2][d] not in card:
            return swap(1, 2, d - 1)
    for d in reversed(range(m + 1)):
        for i, j in combinations(range(3), 2):
            if paths[i][d] not in card and paths[j][d] not in card:
                return swap(i, j, d - 1)
    if card.isdisjoint(B):
        for i in range(3):
            perm[C[i]] = C[i - 1]
    else:
        assert card.isdisjoint(C)
    return tuple(perm)


def check_cards(left, right, paths, vertices, k):
    counts = []
    for size in range(k + 1):
        images = set()
        for card in combinations(vertices, size):
            source = frozenset(card)
            perm = plan(source, paths, vertices)
            image = frozenset(perm[x] for x in source)
            assert len(image) == size and image not in images
            assert plan(image, paths, vertices) == perm
            assert all(
                ((x, y) in left) == ((perm[x], perm[y]) in right) for x in card for y in card
            )
            images.add(image)
        assert len(images) == comb(len(vertices), size)
        counts.append(len(images))
    return counts


def profile(edges, vertices):
    return tuple(sorted(
        (sum((x, y) in edges for y in vertices), sum((y, x) in edges for y in vertices))
        for x in vertices
    ))


def invariants(edges, vertices):
    intervals = Counter(
        sum((x, z) in edges and (z, y) in edges for z in vertices) for x, y in edges
    )
    chains, antichains, triples = Counter(), Counter(), Counter()
    for n in range(len(vertices) + 1):
        for card in combinations(vertices, n):
            if all((x, y) in edges or (y, x) in edges for x, y in combinations(card, 2)):
                chains[n] += 1
            if all((x, y) not in edges and (y, x) not in edges for x, y in combinations(card, 2)):
                antichains[n] += 1
            if n == 3:
                triples[profile(edges, card)] += 1
    return chains, intervals, antichains, profile(edges, vertices), triples


def shape_counts(edges, vertices, k):
    """Count all next-deck degree shapes with bitwise restriction of each row."""
    rows = [sum(1 << j for j in vertices if (i, j) in edges) for i in vertices]
    cols = [sum(1 << j for j in vertices if (j, i) in edges) for i in vertices]
    counts = Counter()
    for card in combinations(vertices, k + 1):
        mask = sum(1 << i for i in card)
        shape = tuple(sorted(
            ((mask & rows[i]).bit_count(), (mask & cols[i]).bit_count()) for i in card
        ))
        counts[shape] += 1
    return counts


def verify(paths):
    m = len(paths[0]) - 1
    p = len(paths[1]) - len(paths[0])
    assert m >= 1 and p >= 1 and len(paths[2]) == len(paths[1]) + 1
    vertices = tuple(range(3 * m + 2 * p + 12))
    assert sorted((0, 1) + B + C + sum(paths, ())) == list(vertices)
    k = 2 * m + p + 5
    left, right = (order(paths, vertices, sign) for sign in (1, -1))
    rows = [
        tuple(sum(1 << j for j in vertices if (i, j) in e) for i in vertices)
        for e in (left, right)
    ]
    if (m, p) == (1, 1):
        assert rows == [
            (131070, 0, 129202, 129106, 2, 2, 2, 2, 51426, 102578, 90226, 16386, 32770, 65538, 2, 2, 2),
            (131070, 0, 129202, 129106, 2, 2, 2, 2, 84194, 53426, 106610, 16386, 32770, 65538, 2, 2, 2),
        ]
    if (m, p) == (1, 2):
        assert rows == [
            (524286, 0, 129202, 260178, 2, 2, 2, 2, 182498, 233650, 221298, 16386, 32770, 65538, 2, 2, 2, 2, 260306),
            (524286, 0, 129202, 260178, 2, 2, 2, 2, 215266, 184498, 237682, 16386, 32770, 65538, 2, 2, 2, 2, 260306),
        ]
    counts = check_cards(left, right, paths, vertices, k)
    if m == 1:
        assert sum(counts) == 1 << (len(vertices) - 1)
    obs = invariants(left, vertices)
    assert obs == invariants(right, vertices)
    assert obs[3] != tuple(sorted((y, x) for x, y in obs[3]))
    first = shape_counts(left, vertices, k)
    second = shape_counts(right, vertices, k)
    assert first != second
    shape = min(first - second)
    if k == 8:
        shape = ((0, 3),) * 4 + ((0, 4), (3, 0), (4, 0), (4, 0), (5, 0))
        assert (first[shape], second[shape]) == (20, 18)
    if k == 9:
        shape = ((0, 3),) * 3 + ((0, 4), (0, 5), (2, 0), (3, 0), (4, 0), (4, 0), (5, 0))
        assert (first[shape], second[shape]) == (16, 15)
    print("Directed cards verified by size", counts)
    for label, value in zip(("chains", "intervals", "antichains", "degrees", "triples"), obs):
        print(label, value)
    print("Separating shape on", k + 1, "vertices", shape, "counts", first[shape], second[shape])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are enabled")
    verify(((8, 4), (9, 6, 2), (10, 7, 3, 5)))
    verify(((8, 4), (9, 6, 2, 17), (10, 7, 3, 5, 18)))
