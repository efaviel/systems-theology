"""Small, deterministic tests of the two frozen N8 proposals.

Run with python -B AstraBChecks.py. There is no order-13 global census here.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import prod
from random import Random


def make(n, edges):
    up = [0] * n
    for x, y in edges:
        assert x < y
        up[x] |= 1 << y
    for i in reversed(range(n)):
        for j in range(i + 1, n):
            if up[i] >> j & 1:
                up[i] |= up[j]
    down = [sum(((row >> j) & 1) << i for i, row in enumerate(up)) for j in range(n)]
    return tuple(zip(down, up))


def cycle_order():
    edges = []
    for i in range(4):
        edges.extend(((i, 4 + i), (4 + i, 8 + i),
                      (4 + i, 8 + (i + 1) % 4), (i, 12)))
    return make(13, edges)


def connected(p):
    seen = 1
    for _ in p:
        for i, (d, u) in enumerate(p):
            if seen >> i & 1:
                seen |= d | u
    return seen == (1 << len(p)) - 1


@cache
def catalog(h):
    """Triangular matrix to (directed class, automorphism count) for h <= 6."""
    ids = {}
    for rows in product(*(range(1 << i) for i in range(h))):
        if rows in ids:
            continue
        if any(rows[j] & ~rows[i] for i in range(h) for j in range(i)
               if rows[i] >> j & 1):
            continue
        orbit = Counter()
        for order in permutations(range(h)):
            used = 0
            for i in order:
                if rows[i] & ~used:
                    break
                used |= 1 << i
            else:
                q = tuple(sum(((rows[i] >> j) & 1) << pos
                              for pos, j in enumerate(order)) for i in order)
                orbit[q] += 1
        assert set(orbit.values()) == {orbit[rows]}
        for q in orbit:
            ids[q] = rows, orbit[rows]
    assert len(set(ids.values())) == (1, 1, 2, 5, 16, 63, 318)[h]
    return ids


def past_rows(p, subset):
    return tuple(sum(((p[x][0] >> y) & 1) << j for j, y in enumerate(subset[:i]))
                 for i, x in enumerate(subset))


@cache
def align(rows, canonical):
    """Unique map from a rigid canonical representative to the given rows."""
    if rows == canonical:
        return tuple(range(len(rows)))
    for perm in permutations(range(len(rows))):
        used = 0
        for i, x in enumerate(perm):
            if rows[x] & ~used:
                break
            if sum(((rows[x] >> perm[t]) & 1) << t for t in range(i)) != canonical[i]:
                break
            used |= 1 << x
        else:
            return perm
    raise AssertionError("card isomorphism not found")


def footprint(p, subset, reference, rows):
    image = [subset[i] for i in align(rows, reference)]
    outside = [x for x in range(len(p)) if x not in subset]
    colors = {}
    for x in outside:
        colors[x] = tuple(sum(((mask >> y) & 1) << i for i, y in enumerate(image))
                          for mask in p[x])
    # Uniformity means no internal edges in a class and a constant
    # relation (forward, backward, neither) for two distinct classes.
    if len({(colors[x], p[x]) for x in outside}) > len(set(colors.values())):
        return None
    relations = frozenset((colors[x], colors[y]) for x in outside for y in outside
                          if p[x][1] >> y & 1)
    return (tuple(sorted(colors.values())), relations)


def anchors(p, h=6):
    ids = catalog(h)
    groups = defaultdict(list)
    for subset in combinations(range(len(p)), h):
        rows = past_rows(p, subset)
        groups[ids[rows]].append((subset, rows))
    result = Counter()
    for (reference, aut), copies in groups.items():
        if len(copies) == 1:
            result["unique"] += 1
        if aut != 1:
            continue
        if len(copies) == 1:
            result["unique_rigid"] += 1
        first = footprint(p, copies[0][0], reference, copies[0][1])
        if first is None:
            continue
        if all(footprint(p, x, reference, r) == first for x, r in copies[1:]):
            result["saturated"] += 1
            if len(copies) == 1:
                result["raw"] += 1
            else:
                result["multiple"] += 1
    return result


def profile(p):
    return [(d.bit_count(), u.bit_count()) for d, u in p]


def blocks(p):
    colors = profile(p)
    return Counter((colors[x], colors[y]) for x, (_, u) in enumerate(p)
                   for y in range(len(p)) if u >> y & 1)


def powers(s, depth):
    if not s:
        yield ()
    else:
        for a in range(depth + 1):
            for rest in powers(s - 1, depth - a):
                yield (a,) + rest


PRIME = 65537


def echelon(rows, prime=PRIME):
    pivots = {}
    for row in rows:
        row = [x % prime for x in row]
        for j, x in enumerate(row):
            if not x:
                continue
            if j in pivots:
                base = pivots[j]
                for i in range(j, len(row)):
                    row[i] = (row[i] - x * base[i]) % prime
            else:
                inv = pow(x, -1, prime)
                pivots[j] = [(v * inv) % prime for v in row]
                if len(pivots) == len(row):
                    return pivots
                break
    return pivots


def moment_matrix(cells):
    for a, b, c, d in sorted(powers(4, 6), key=sum):
        yield [x[0]**a * x[1]**b * y[0]**c * y[1]**d for x, y in cells]


def residual(p):
    """Peel rows or columns in which every capacity is forced."""
    mult = Counter(profile(p))
    cells = {(x, y): mult[x] * mult[y] for x in mult for y in mult
             if x[0] < y[0] and x[1] > y[1]}
    want = [{x: mult[x] * x[1 - j] for x in mult} for j in range(2)]
    counts = blocks(p)
    while True:
        size = len(cells)
        for j in range(2):
            for color in mult:
                active = [c for c in cells if c[j] == color]
                cap = sum(cells[c] for c in active)
                demand = want[j][color]
                assert 0 <= demand <= cap
                if demand in (0, cap):
                    for c in active:
                        value = cells.pop(c) if demand else 0
                        if not demand:
                            del cells[c]
                        assert value == counts[c]
                        want[0][c[0]] -= value
                        want[1][c[1]] -= value
        if size == len(cells):
            break
    return cells


def sieve(p):
    cells = residual(p)
    counts = blocks(p)
    full = len(echelon(moment_matrix(cells))) == len(cells)
    uniform = all(counts[c] in (0, cap) for c, cap in cells.items())
    return full, full and uniform, len(cells)


def block_certificate(p):
    """Every admissible block difference lies in this modular kernel.

    Return False on a budget cutoff or an unexplained nonzero difference.
    Only True establishes uniqueness of the block counts.
    """
    cells = residual(p)
    rows = list(moment_matrix(cells))
    for i in range(2):
        for key in set(profile(p)):
            rows.append([int(cell[i] == key) for cell in cells])
    pivots = echelon(rows)
    free = sorted(set(range(len(cells))) - set(pivots))
    known = blocks(p)
    limits = [range(-known[c], cap - known[c] + 1) for c, cap in cells.items()]
    if prod(len(limits[t]) for t in free) > 10000:
        return False
    for values in product(*(limits[t] for t in free)):
        if not any(values):
            continue
        diff = [0] * len(cells)
        for j, z in zip(free, values):
            diff[j] = z
        for j in sorted(pivots, reverse=True):
            z = -sum(a * b for a, b in zip(diff, pivots[j])) % PRIME
            diff[j] = z if 2 * z < PRIME else z - PRIME
            if diff[j] not in limits[j]:
                break
        else:
            return False
    return True


def rank_obstruction():
    """An exact rational null vector survived even after margin peeling."""
    past = (0, 0, 1, 0, 7, 23, 0, 31, 15, 159, 69, 415, 2)
    p = make(13, ((i, j) for j, d in enumerate(past) for i in range(j) if d >> i & 1))
    assert tuple(d for d, _ in p) == past
    cells = residual(p)
    left, right = (1, 4, 7, 8), (1, 3, 4, 6, 7)

    def weights(points):
        den = {x: prod(x - y for y in points if y != x) for x in points}
        return {x: prod(den.values()) // den[x] for x in points}

    tensor = {((0, x), (y, 0)): a * b
              for x, a in weights(left).items() for y, b in weights(right).items()}
    assert tensor.keys() <= cells.keys()
    assert all(sum(row[j] * tensor.get(c, 0) for j, c in enumerate(cells)) == 0
               for row in moment_matrix(cells))
    for i in range(2):
        for key in set(profile(p)):
            assert sum(t for c, t in tensor.items() if c[i] == key) == 0
    assert len(cells) == 29 and len(echelon(moment_matrix(cells))) == 28
    assert block_certificate(p)
    return p


def completions(p, stats, cap=100000):
    """All order types with p's joint profile and block counts.

    This search is local to one profile. Sorting equal-color past rows
    and breaking ties between as yet identical earlier vertices preserve
    the lexicographically least labelling of every compatible order.
    """
    colors, remaining = sorted(profile(p)), blocks(p)
    n = len(colors)
    need = [b for _, b in colors]
    down, up = [0] * n, [0] * n
    options = []
    for j, target in enumerate(colors):
        allowed = [i for i in range(j) if remaining[colors[i], target]]
        candidates = []
        for choice in combinations(allowed, target[0]):
            bins = Counter((colors[i], target) for i in choice)
            if all(w <= remaining[c] for c, w in bins.items()):
                candidates.append((sum(1 << i for i in choice), choice, bins))
        options.append(candidates)

    def extend(j):
        stats["nodes"] += 1
        if stats["nodes"] > cap:
            raise OverflowError("local completion budget")
        if j == n:
            assert not any(remaining.values()) and not any(need)
            yield tuple(zip(down, up))
            return
        minimum = down[j - 1] if j and colors[j] == colors[j - 1] else 0
        twins = sum(1 << h for h in range(1, j)
                    if colors[h - 1] == colors[h] and down[h - 1] == down[h]
                    and up[h - 1] == up[h])
        for mask, choice, bins in options[j]:
            if mask < minimum or mask & twins & ~(mask << 1):
                continue
            if any(need[i] == 0 or down[i] & ~mask for i in choice):
                continue
            if any(w > remaining[c] for c, w in bins.items()):
                continue
            down[j] = mask
            for i in choice:
                up[i] |= 1 << j
                need[i] -= 1
            remaining.subtract(bins)
            yield from extend(j + 1)
            remaining.update(bins)
            for i in choice:
                up[i] ^= 1 << j
                need[i] += 1

    yield from extend(0)


def iso(p, q):
    groups = defaultdict(list)
    for j, c in enumerate(profile(q)):
        groups[c].append(j)
    colors = profile(p)
    image = [0] * len(p)

    def visit(i, used):
        if i == len(p):
            return True
        wanted = sum(image[h] for h in range(i) if p[i][0] >> h & 1)
        for j in groups[colors[i]]:
            if not (used >> j & 1) and q[j][0] == wanted:
                image[i] = 1 << j
                if visit(i + 1, used | image[i]):
                    return True
        return False

    return visit(0, 0)


def pair_sum(p):
    """A polynomial of degree six in one-point marks on a fixed pair."""
    def mark(x):
        d, u = p[x]
        return 23 * d.bit_count() + 53 * u.bit_count()
    total = 0
    for i, j in combinations(range(len(p)), 2):
        if p[i][1] >> j & 1:
            z = 17 + mark(i) + 71 * mark(j) + 199 * (p[i][1] & p[j][0]).bit_count()
        else:
            z = (37 + mark(i) + mark(j) + 241 * (p[i][0] & p[j][0]).bit_count()
                 + 401 * (p[i][1] & p[j][1]).bit_count())
        total += z**6
    return total


def card_score(p):
    """The induced degree profile enriched by degree sums on its neighbors."""
    def signature(vertices):
        mask = sum(1 << v for v in vertices)
        degree = {i: 16 * (p[i][0] & mask).bit_count() + (p[i][1] & mask).bit_count()
                  for i in vertices}
        return tuple(sorted((degree[i], sum(degree[j] for j in vertices if p[i][0] >> j & 1),
                             sum(degree[j] for j in vertices if p[i][1] >> j & 1))
                            for i in vertices))
    return Counter(signature(v) for v in combinations(range(len(p)), 8))


def certify(p):
    stats = Counter()
    if not block_certificate(p):
        return False, stats
    key, score = pair_sum(p), None
    try:
        for q in completions(p, stats):
            stats["completions"] += 1
            if pair_sum(q) != key:
                continue
            if iso(p, q):
                stats["iso"] += 1
                continue
            stats["card_checks"] += 1
            if score is None:
                score = card_score(p)
            if card_score(q) == score:
                return False, stats
    except OverflowError:
        return False, stats
    assert stats["iso"] > 0
    return True, stats


def uniform_layers(swap):
    """Two C8 layers with identical color refinement and different alignments."""
    edges = []
    perm = (0, 2, 1, 3) if swap else (0, 1, 2, 3)
    for i in range(4):
        edges.extend(((i, 4 + i), (i, 4 + (i + 1) % 4), (i, 12)))
        edges.extend((i, 8 + j) for j in range(4))
        edges.extend(((4 + perm[i], 8 + i), (4 + perm[i], 8 + (i + 1) % 4)))
    return make(13, edges)


def interval_profile(p):
    return Counter((u & v).bit_count() for _, u in p for i, (v, _) in enumerate(p)
                   if u >> i & 1)


def rank_split_pair():
    for masks in ((120, 102, 85, 50, 25, 14), (120, 102, 85, 50, 41, 7)):
        yield make(13, ((i, 6 + j) for i, mask in enumerate(masks)
                        for j in range(7) if mask >> j & 1))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    example = cycle_order()
    assert connected(example) and len(set(example)) == 13
    assert all((a | b).bit_count() < 12 for a, b in example)
    a = anchors(example)
    assert not a["unique"]
    print("C4 example", dict(a), "profile sieve", sieve(example), certify(example))
    obs = rank_obstruction()
    print("Rank obstruction", sieve(obs), certify(obs))

    p, q = uniform_layers(False), uniform_layers(True)
    assert all(connected(x) and len(set(x)) == 13 for x in (p, q))
    assert Counter(profile(p)) == Counter(profile(q)) and blocks(p) == blocks(q)
    assert interval_profile(p) != interval_profile(q)
    print("Two C8 layers", interval_profile(p), interval_profile(q))
    print("Layer anchors", dict(anchors(p)), dict(anchors(q)), certify(p), certify(q))

    p, q = rank_split_pair()
    assert blocks(p) == blocks(q) and Counter(profile(p)) == Counter(profile(q))
    print("Seven-deck witness", dict(anchors(p)), dict(anchors(q)), sieve(p),
          certify(p), certify(q))
    rng = Random(71813)
    totals = Counter()
    for probability in (0.10, 0.20, 0.30, 0.40, 0.50):
        local = Counter()
        for _ in range(20):
            p = make(13, ((i, j) for i in range(13) for j in range(i + 1, 13)
                          if rng.random() < probability))
            a = anchors(p)
            rank, uniform, _ = sieve(p)
            passed, stats = certify(p)
            local.update(tested=1, anchor=bool(a["raw"]), repeated=bool(a["multiple"]),
                         saturated=bool(a["saturated"]), block_rank=rank, uniform=uniform,
                         covered=bool(a["saturated"]) or uniform, completion=passed,
                         visited=stats["nodes"])
        print(f"p={probability:.2f}", dict(local))
        totals.update(local)
    print("Sample totals", dict(totals))


if __name__ == "__main__":
    main()
