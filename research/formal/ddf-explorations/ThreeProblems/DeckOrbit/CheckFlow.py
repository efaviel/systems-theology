"""Finite witnesses for the two arity bounds in Nonsplit.tex.

Run with a standard native Python interpreter. All calculations use integers.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from math import ceil
from random import Random


def edge(i, j):
    return (i, j) if i < j else (j, i)


def divergence(t, p, values):
    demand = [0] * t
    for (i, j), value in values.items():
        demand[i] += value
        demand[j] -= value
    return tuple(x % p for x in demand)


def complete_flow(t, p, prescribed, demand):
    """Route the remaining divergence along an unprescribed spanning tree."""
    current = divergence(t, p, prescribed)
    residual = [(a - b) % p for a, b in zip(demand, current)]
    queue = [0]
    parent = {0: None}
    for u in queue:
        for v in range(t):
            if v not in parent and edge(u, v) not in prescribed:
                parent[v] = u
                queue.append(v)
    assert len(queue) == t
    values = prescribed.copy()
    for v in reversed(queue[1:]):
        u = parent[v]
        values[edge(v, u)] = residual[v] if v < u else -residual[v] % p
        residual[u] = (residual[u] + residual[v]) % p
    assert residual[0] == 0
    assert divergence(t, p, values) == demand
    return values


def odd(perm):
    return sum(x > y for i, x in enumerate(perm) for y in perm[i + 1:]) % 2


def act(point, perm, values, p):
    if isinstance(point, int):
        return perm[point]
    i, j, b = point
    a, c = perm[i], perm[j]
    directed_value = b if a < c else -b
    return (*edge(a, c), (directed_value + values.get(edge(a, c), 0)) % p)


def correcting_pair(t, points):
    marked = {v for v in points if isinstance(v, int)}
    selected = Counter((i, j) for v in points if not isinstance(v, int) for i, j, _ in [v])
    neighbours = defaultdict(set)
    for i, j in selected:
        neighbours[i].add(j)
        neighbours[j].add(i)
    unused = sorted(set(range(t)) - marked - set(neighbours))
    if len(unused) >= 2:
        return unused[0], unused[1]
    return next(
        (
            (i, j)
            for (i, j), count in selected.items()
            if count == 1 and len(neighbours[i]) == len(neighbours[j]) == 1
            and i not in marked and j not in marked
        ),
        None,
    )


def check_patch(t, p, points, rho, original):
    image = tuple(act(v, rho, original, p) for v in points)
    sigma = list(rho)
    if odd(sigma):
        a, b = correcting_pair(t, points)
        sigma[a], sigma[b] = sigma[b], sigma[a]
    assert not odd(sigma)
    prescribed = {}
    for v, target in zip(points, image):
        if isinstance(v, int):
            assert sigma[v] == target
            continue
        i, j, b = v
        a, c, value = target
        x, y = sigma[i], sigma[j]
        assert edge(x, y) == (a, c)
        shift = (value - (b if x < y else -b)) % p
        assert prescribed.setdefault((a, c), shift) == shift
    demand = tuple((int(i == 0) - int(i == sigma[0])) % p for i in range(t))
    flow = complete_flow(t, p, prescribed, demand)
    assert tuple(act(v, sigma, flow, p) for v in points) == image


def domain(t, p):
    return list(range(t)) + [(i, j, b) for i, j in combinations(range(t), 2) for b in range(p)]


def threshold(t):
    return (2 * (t - 1) + 2) // 3


def witness(t):
    points = []
    for i in range(0, 3 * (t // 3), 3):
        points.extend([(i, i + 1, 0), (i + 1, i + 2, 0)])
    if t % 3 == 2:
        points.append(t - 2)
    assert len(points) == threshold(t)
    return points


def preserves_incidence(perm, points):
    for v in points:
        if isinstance(v, int):
            if perm[v] != v:
                return False
        else:
            i, j, _ = v
            if edge(perm[i], perm[j]) != (i, j):
                return False
    return True


def component_minimum(t):
    best = [0] + [t + 1] * t
    for total in range(1, t + 1):
        for c in range(1, total + 1):
            cost = c if c <= 2 else c - 1
            best[total] = min(best[total], best[total - c] + cost)
    return min(best[t - 1:])


def all_small(t, p):
    rng = Random(913 * t + p)
    rho = list(range(t))
    rho[0], rho[-1] = rho[-1], rho[0]
    shifts = {e: rng.randrange(p) for e in combinations(range(t), 2)}
    ntested = 0
    vertices = domain(t, p)
    for r in range(threshold(t)):
        for points in combinations_with_replacement(vertices, r):
            check_patch(t, p, points, rho, shifts)
            ntested += 1
    return ntested


def structured_tests():
    rng = Random(173927)
    checks = 0
    for t, p in [(7, 7), (9, 3), (10, 5), (12, 3), (15, 3), (21, 7)]:
        vertices = domain(t, p)
        all_edges = list(combinations(range(t), 2))
        for index in range(500):
            rho = list(range(t))
            rng.shuffle(rho)
            shifts = {e: rng.randrange(p) for e in all_edges}
            if index % 2:
                points = rng.choices(vertices, k=rng.randrange(threshold(t)))
            else:
                points = witness(t)
                del points[rng.randrange(len(points))]
                label_map = list(range(t))
                rng.shuffle(label_map)
                source_shift = {e: rng.randrange(p) for e in all_edges}
                points = [act(v, label_map, source_shift, p) for v in points]
            check_patch(t, p, points, rho, shifts)
            checks += 1
    return checks


if __name__ == "__main__":
    for n in range(4, 151):
        assert component_minimum(n) == threshold(n) == ceil(2 * (n - 1) / 3)
    print("PASS component optimization for t=4 through 150")
    for n in range(4, 10):
        fixed = sum(preserves_incidence(s, witness(n)) for s in permutations(range(n)))
        assert fixed == 1
    print("PASS exact separating support stabilizers for t=4 through 9")
    for n, p in [(6, 3), (7, 7)]:
        print(f"PASS t={n}, p={p}: {all_small(n, p):,} raw tuple multisets below threshold")
    print(f"PASS {structured_tests():,} threshold and random tuple tests through t=21")
