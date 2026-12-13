"""Exact verification of the small parity construction, using the standard library."""

from itertools import combinations
from math import comb
from verify_rotor import invariants, shape_counts


def family(m):
    # R[i][0] faces i+1 and R[i][1] faces i-1 on the directed triangle.
    rows = ((2, 3), (4, 5), (6, 7))
    triples = (8, 9, 10, 11)
    matching = (12, 13, 14)
    arms = []
    next_label = 15
    for i in range(3):
        arms.append(tuple(range(next_label, next_label + m + i)))
        next_label += m + i
    vertices = tuple(range(next_label))
    low = {x for pair in rows for x in pair} | {x for arm in arms for x in arm[1::2]}
    high = set(vertices[2:]) - low

    def bits(p, b):
        return (p & 1, p >> 1, b ^ (p & 1) ^ (p >> 1))

    def order(b):
        missing = set()
        for i, (x, y) in enumerate(rows):
            missing.add((x, matching[i]))
            missing.add((y, matching[i - 1]))
            for j, c in enumerate(triples):
                missing.add((rows[i][bits(j, b)[i]], c))
            if arms[i]:
                missing.update(((x, arms[i][0]), (y, arms[i][0])))
            for d, (u, v) in enumerate(zip(arms[i], arms[i][1:])):
                missing.add((u, v) if d % 2 else (v, u))
        edges = {(x, y) for x in low for y in high} - missing
        assert min(sum((x, y) in edges for y in high) for x in low) * 2 > len(high)
        assert min(sum((x, y) in edges for x in low) for y in high) * 2 > len(low)
        return edges | {(0, j) for j in vertices[1:]} | {(i, 1) for i in vertices if i != 1}

    def plan(card, b):
        perm = list(vertices)

        def act(group, flip):
            for i in range(3):
                for bit in (0, 1):
                    perm[rows[i][bit]] = rows[group[i]][bit ^ flip[i]]
            for p, c in enumerate(triples):
                source = bits(p, b)
                target = [0, 0, 0]
                for i in range(3):
                    target[group[i]] = source[i] ^ flip[i]
                code = target[0] + 2 * target[1]
                assert bits(code, 1 - b) == tuple(target)
                perm[c] = triples[code]
            return tuple(perm)

        def reflect(i, j, depth):
            group = list(range(3))
            group[i], group[j] = j, i
            for u, v in zip(arms[i][:depth], arms[j][:depth]):
                perm[u], perm[v] = v, u
            for h, col in enumerate(matching):
                perm[col] = matching[group[(h + 1) % 3]]
            return act(group, (1, 1, 1))

        for u, i, j, d in ((arms[1][m], 0, 1, m), (arms[2][m], 0, 2, m),
                           (arms[2][-1], 1, 2, m + 1)):
            if u not in card:
                return reflect(i, j, d)
        for d in reversed(range(m)):
            for i, j in combinations(range(3), 2):
                if arms[i][d] not in card and arms[j][d] not in card:
                    return reflect(i, j, d)

        def flip_one(i):
            return act(range(3), tuple(int(j == i) for j in range(3)))

        if card.isdisjoint(triples):
            return tuple(perm)
        for i in range(3):
            if card.isdisjoint(rows[i]):
                return flip_one(i)
        if all(not set(pair) <= card for pair in rows):
            selected = tuple(int(pair[1] in card) for pair in rows)
            for i in range(3):
                if selected[i] == 0 and selected[(i + 1) % 3] == 1:
                    k = (i + 2) % 3
                    a, c = matching[k - 1], matching[k]
                    perm[a], perm[c] = c, a
                    return flip_one(k)
            assert len(set(selected)) == 1
            for i in range(3):
                perm[matching[i]] = matching[(i + 2 * selected[0] - 1) % 3]
            return act(range(3), (1, 1, 1))
        for i in range(3):
            if matching[i] not in card and matching[i - 1] not in card:
                return flip_one(i)
        raise AssertionError("The card exceeds the proved size bound")

    return vertices, order(0), order(1), plan


def verify(m):
    vertices, left, right, plan = family(m)
    k = 2 * m + 9
    assert len(vertices) == 3 * m + 18
    assert invariants(left, vertices) == invariants(right, vertices)
    total = 0
    for j in range(k + 1):
        for card in combinations(vertices, j):
            source = frozenset(card)
            p = plan(source, 0)
            image = frozenset(p[x] for x in source)
            inv = plan(image, 1)
            assert len(image) == j and all(inv[p[x]] == x for x in source)
            assert all(
                ((x, y) in left) == ((p[x], p[y]) in right) for x in card for y in card
            )
            total += 1
    assert total == sum(comb(len(vertices), j) for j in range(k + 1))
    print("Verified", total, "directed cards through size", k, "and all five invariants")
    first = shape_counts(left, vertices, k)
    second = shape_counts(right, vertices, k)
    print("Distinct next-deck degree counts", len(first - second))
    assert first != second
    shape = min(first - second)
    if m == 0:
        assert total == 155382
        shape = ((0, 2),) * 2 + ((0, 3), (0, 4), (0, 5)) + ((2, 0),) * 2 + ((4, 0),) * 3
        assert (first[shape], second[shape]) == (1, 0)
    print("Separating degree shape", shape, "counts", first[shape], second[shape])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are enabled")
    verify(0)

