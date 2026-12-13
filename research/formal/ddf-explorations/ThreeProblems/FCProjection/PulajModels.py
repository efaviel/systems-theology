"""Audit the connected configurations sufficient for half-density in each fiber.

Graph vertices represent triples, a double edge represents two shared points,
and unused incidences belong to private points. A marked quotient vertex
expands to such a double edge. No Poonen search is performed here.
"""
import ast
from itertools import permutations, product
from pathlib import Path


def link(edges, i, j):
    pair = (min(i, j), max(i, j))
    return edges.get(pair, 0)


def add(edges, i, j, multiplicity=1):
    assert i != j
    pair = (min(i, j), max(i, j))
    edges[pair] = edges.get(pair, 0) + multiplicity


def path(weights, closed=False):
    n = len(weights) if closed else len(weights) + 1
    edges = {}
    for i, weight in enumerate(weights):
        add(edges, i, (i + 1) % n, weight)
    return n, edges


def triple_masks(graph):
    n, edges = graph
    masks = [0] * n
    point = 0
    for (i, j), weight in sorted(edges.items()):
        for _ in range(weight):
            masks[i] |= 1 << point
            masks[j] |= 1 << point
            point += 1
    for i in range(n):
        while masks[i].bit_count() < 3:
            masks[i] |= 1 << point
            point += 1
        assert masks[i].bit_count() == 3
    assert len(set(masks)) == n
    assert point == 3 * n - sum(edges.values())
    return masks, point


def canonical(edges, vertices):
    return min(
        tuple(link(edges, i, j) for z, i in enumerate(order) for j in order[z + 1:])
        for order in permutations(vertices)
    )


models = {
    "linear_claw": (4, {(0, 1): 1, (0, 2): 1, (0, 3): 1}),
    "adjacent_doubles": path([2, 1, 2]),
    "doubles_at_distance_two": path([2, 1, 1, 2]),
    "double_and_three_singles": path([2, 1, 1, 1]),
    "one_double_cycle_three": path([2, 1, 1, 1], closed=True),
    "one_double_cycle_four": path([2, 1, 1, 1, 1], closed=True),
    "two_parallel_quotient_edges": path([2, 1, 2, 1], closed=True),
    "short_overlap_already_robust": path([2, 1, 1], closed=True),
}
known = {canonical(edges, range(n)): name for name, (n, edges) in models.items()}
assert len(known) == len(models)


def expand(marked, closed):
    nodes = []
    edges = {}
    n = 0
    for double in marked:
        if double:
            add(edges, n, n + 1, 2)
            nodes.append((n, n + 1))
            n += 2
        else:
            nodes.append((n,))
            n += 1
    for i in range(len(nodes) if closed else len(nodes) - 1):
        add(edges, nodes[i][-1], nodes[(i + 1) % len(nodes)][0])
    return n, edges, nodes


def select(marked, nodes, closed):
    k = len(marked)
    marks = [i for i in range(k) if marked[i]]
    if len(marks) >= 2:
        segments = [(b - a, a) for a, b in zip(marks, marks[1:])]
        if closed:
            segments.append((k + marks[0] - marks[-1], marks[-1]))
        distance, start = min(segments)
        if distance <= 2:
            return [v for d in range(distance + 1) for v in nodes[(start + d) % k]]
    else:
        assert closed and marks
        start = marks[0]
        if k <= 4:
            return [v for group in nodes for v in group]
    return list(nodes[start]) + [nodes[(start + d) % k][0] for d in (1, 2, 3)]


def controls():
    root = Path(__file__).resolve().parent.parent
    rows = {}
    for node in ast.parse((root / "FCDesign" / "ScoreProofs.py").read_text(encoding="utf-8-sig")).body:
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in ("FOUR", "THREE", "EXTEND", "CUBIC", "PULAJ"):
                rows[name] = ast.literal_eval(node.value)
    assert set(rows) == {"FOUR", "THREE", "EXTEND", "CUBIC", "PULAJ"}
    thresholds = []
    for group in rows.values():
        for n, masks, weights in group:
            assert len(weights) == n and min(weights) >= 0
            assert all(m.bit_count() == 3 and m < 1 << n for m in masks)
            assert len(masks) == len(set(masks))
            thresholds.append(49 * (1 << n) * (len(masks) + sum(weights)))
    assert max(thresholds) == 11_289_600
    print("Largest certified-model promotion cutoff:", max(thresholds))
    residual = [
        ("short_overlap_already_robust", rows["CUBIC"][0]),
        ("one_double_cycle_three", rows["CUBIC"][-2]),
        ("two_parallel_quotient_edges", rows["CUBIC"][-1]),
        ("doubles_at_distance_two", rows["PULAJ"][0]),
        ("one_double_cycle_four", rows["PULAJ"][1]),
        ("double_and_three_singles", rows["PULAJ"][2]),
        ("adjacent_doubles", (7, [7, 28, 35, 88], [])),
        ("linear_claw", (9, [7, 25, 98, 388], [])),
    ]
    for expected, (n, masks, _) in residual:
        assert all(1 <= sum(bool(m & (1 << x)) for m in masks) <= 2 for x in range(n))
        graph = {(i, j): (a & b).bit_count() for i, a in enumerate(masks)
                 for j, b in enumerate(masks) if i < j}
        assert known[canonical(graph, range(len(masks)))] == expected
    print("All eight source-mask isomorphism checks passed.")
    assert 48 + 4 + (2 ** 10 * 12 - 1) + 2 == 12_341

def audit(max_size=10):
    used = {name: 0 for name in models}
    total = 0
    for closed in (False, True):
        for k in range(2 if closed else 1, max_size + 1):
            for marked in product((False, True), repeat=k):
                n, edges, nodes = expand(marked, closed)
                if sum(edges.values()) <= n:
                    continue
                vertices = select(marked, nodes, closed)
                key = canonical(edges, vertices)
                assert key in known, (marked, closed, vertices)
                used[known[key]] += 1
                total += 1
    for name, graph in models.items():
        masks, v = triple_masks(graph)
        print(name, "points", v, "masks", masks, "selected", used[name])
    print("Connected quotient encodings with positive excess:", total)


if __name__ == "__main__":
    controls()
    audit()
