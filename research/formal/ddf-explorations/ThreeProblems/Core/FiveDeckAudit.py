"""Count full induced five-deck collisions on five through nine points.

Exhaust the small triangular masks at sizes five and six, then read the
three larger coverage tables from DeckFour. Check the sharp witnesses at
ten and twelve points separately. The only comparison data here are the
ordinary directed induced five-cards with multiplicity.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import re


TABLES = Path(__file__).resolve().parents[1] / "DeckFour"


def unpack(size, count):
    """Read the 40-bit entries in the least-significant-bit-first WordTree."""
    source = (TABLES / f"FiveRows{size}.lean").read_text(encoding="utf-8-sig")
    nodes = {}

    def tree(tokens):
        token = next(tokens)
        if token == ".node":
            return tree(tokens), tree(tokens)
        if token == ".leaf":
            return int(next(tokens), 0)
        return nodes[token]

    for name, body in re.findall(r"^private def (\w+) : WordTree := (.+)$", source, re.M):
        tokens = iter(body.replace("(", " ").replace(")", " ").split())
        nodes[name] = tree(tokens)
        if next(tokens, None) is not None:
            raise ValueError(f"Unexpected term in {name}")
    root = nodes[f"get{size}_0_1"]
    seen = set()
    for i in range(count):
        q, offset = divmod(i, 16)
        node = root
        while isinstance(node, tuple):
            q, side = divmod(q, 2)
            node = node[side]
        code = (node >> (40 * offset)) % (1 << 40)
        if code in seen or code >= 1 << comb(size, 2):
            raise ValueError(f"Invalid or repeated catalogue code at {size}, {i}")
        seen.add(code)
        yield code


def columns(size, code):
    # Column j stores the predecessors of vertex j, all of which have lower labels.
    past = [(code >> comb(j, 2)) % (1 << j) for j in range(size)]
    return past


def transitive(past):
    return all(not row & (1 << j) or not past[j] & ~row
               for row in past for j in range(len(past)))


def small_representatives(size):
    """Every strict order is triangular along some linear extension."""
    pairs = [(i, j) for j in range(size) for i in range(j)]
    images = [[1 << (size * p[i] + p[j]) for i, j in pairs] for p in permutations(range(size))]
    seen = set()
    for code in range(1 << len(pairs)):
        if not transitive(columns(size, code)):
            continue
        used = [j for j in range(len(pairs)) if code & (1 << j)]
        canonical = min(sum(image[j] for j in used) for image in images)
        if canonical not in seen:
            yield code
            seen.add(canonical)


def card_ids():
    """Relabel every triangular five-point relation in all 120 ways."""
    pairs = [(i, j) for j in range(5) for i in range(j)]
    images = [[1 << (5 * p[i] + p[j]) for i, j in pairs] for p in permutations(range(5))]
    ids, result = {}, []
    for mask in range(1024):
        used = [j for j in range(10) if mask & (1 << j)]
        canonical = min(sum(image[j] for j in used) for image in images)
        result.append(ids.setdefault(canonical, len(ids)))
    return result


def restrictions(size):
    """Precompute each column's contribution to every induced five-point relation."""
    cache = {}

    def column(indices, j):
        if indices not in cache:
            shift = comb(len(indices), 2)
            cache[indices] = [
                sum(((row >> x) & 1) << (shift + i) for i, x in enumerate(indices))
                for row in range(1 << (size - 1))
            ]
        return j, cache[indices]

    return [tuple(column(vertices[:i], vertices[i]) for i in range(1, 5))
            for vertices in combinations(range(size), 5)]


def census(size, count, ids):
    # One radix digit per isomorphism class, larger than the total number
    # of cards. Equality of these integers is exact equality of histograms.
    width = comb(size, 5).bit_length()
    weight = [1 << (width * i) for i in ids]
    cards = restrictions(size)
    groups = {}
    rows = small_representatives(size) if size <= 6 else unpack(size, count)
    for code in rows:
        past = columns(size, code)
        if not transitive(past):
            raise ValueError(f"Nontransitive row {code}")
        key = sum(weight[a[past[i]] + b[past[j]] + c[past[k]] + d[past[l]]]
                  for (i, a), (j, b), (k, c), (l, d) in cards)
        groups.setdefault(key, []).append(code)
    multiplicities = Counter(map(len, groups.values()))
    print(f"{size} points: {count} rows, {len(groups)} full directed five-decks, "
          f"group sizes {dict(sorted(multiplicities.items()))}", flush=True)
    if multiplicities != {1: count}:
        tied = [codes for codes in groups.values() if len(codes) > 1]
        raise ValueError(f"Unexpected count or unresolved pairs: {tied[:5]}")


def witness(side, bounded):
    """Two rows of six slots, with two positions reserved for the bounds."""
    levels = [(level, row) for level in range(6) for row in (0, 1)]
    bottom, top = (0, 1 - side), (5, 0)
    interior = [v for v in levels if v not in (bottom, top)]
    middle = sorted(interior, key=lambda v: v[0] % 2)
    vertices = [bottom, *middle, top] if bounded else middle

    def before(x, y):
        if x == bottom or y == top:
            return x != y
        missing = x[1] == y[1] and abs(x[0] - y[0]) == 1
        return x[0] % 2 == 0 and y[0] % 2 == 1 and not missing

    return [[before(x, y) if i < j else False for j, y in enumerate(vertices)]
            for i, x in enumerate(vertices)]


def check_witness(bounded, ids):
    """Check the exact polynomial difference and connectivity of both interiors."""
    def projections(relation):
        vertices = range(len(relation))
        if not transitive([sum(relation[i][j] << i for i in vertices) for j in vertices]):
            raise ValueError("Witness is not transitive")
        if bounded and not all(relation[0][j] and relation[j - 1][-1] for j in vertices[1:]):
            raise ValueError("Missing universal bounds")
        interior = vertices[1:-1] if bounded else vertices
        reached = {interior[0]}
        while True:
            new = {y for x in reached for y in interior if relation[x][y] or relation[y][x]}
            if new <= reached:
                break
            reached.update(new)
        if reached != set(interior):
            raise ValueError("Disconnected interior")
        deck = Counter()
        for card in combinations(vertices, 5):
            mask = sum(relation[card[i]][card[j]] << (comb(j, 2) + i)
                       for j in range(5) for i in range(j))
            deck[ids[mask]] += 1
        six = Counter(sum(relation[i][j] for i, j in combinations(card, 2))
                      for card in combinations(vertices, 6))
        return deck, six

    left = witness(0, bounded)
    right = witness(1, bounded)
    a, u = projections(left)
    b, v = projections(right)
    # X^4 (1 - X)^5 for the difference of the two comparison polynomials.
    diff = {j: v[j] - u[j] for j in u.keys() | v.keys() if v[j] != u[j]}
    if diff != {4 + i: (-1) ** i * comb(5, i) for i in range(6)}:
        raise ValueError(f"Unexpected six-card coefficients {diff}")
    x, y = (sum(freq[degree] for degree in range(0, 16, 2)) for freq in (u, v))
    if a != b or sum(a.values()) != comb(len(left), 5) or y - x != 16:
        raise ValueError(f"Witness failed at size {len(left)}")
    print(f"{len(left)} points: equal five-decks ({len(a)} types, {sum(a.values())} cards), "
          f"even-comparison six-cards {x} versus {y}")


if __name__ == "__main__":
    ids = card_ids()
    for size, count in [(5, 63), (6, 318), (7, 2045), (8, 16999), (9, 183231)]:
        census(size, count, ids)
    check_witness(False, ids)
    check_witness(True, ids)
