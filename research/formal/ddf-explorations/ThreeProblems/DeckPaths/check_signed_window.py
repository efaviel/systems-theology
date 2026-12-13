"""Evaluate the bounded-card sign statistic on the relabeled unmarked graphs."""

from fractions import Fraction
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Core"))
from CheckArms import build


def anonymous(r, length, sign):
    _, graph = build(r, length, sign)
    vertices = list(graph)
    Random(101 * r + length + sign).shuffle(vertices)
    names = {v: i for i, v in enumerate(vertices)}
    return tuple(frozenset(names[n] for n in graph[v]) for v in vertices)


def corridor_prefix(graph, p, v, bound):
    for step in range(1, bound + 1):
        if len(graph[v]) != 2 or step == bound:
            return v, step
        p, v = v, next(iter(graph[v] - {p}))


def partial_rays(graph, r, length):
    assert {len(adjacent) for adjacent in graph} <= {1, 2, r - 1, r, r + 1}
    branch = {v for v, adjacent in enumerate(graph) if len(adjacent) >= 3}
    ordered = [None] * r
    partners = {}
    for p in branch:
        for v in graph[p]:
            terminal, depth = corridor_prefix(graph, p, v, 4)
            if depth == 4 and terminal in branch:
                partners[p] = terminal
            first = (depth < 4 and len(graph[terminal]) == 1) or (depth == 4 and terminal not in branch)
            if first:
                end, depth = corridor_prefix(graph, p, v, length + r - 2)
                label = depth - length if len(graph[end]) == 1 else r - 1
                assert 0 <= label < r and ordered[label] is None
                ordered[label] = p
    assert None not in ordered and len(set(ordered)) == r
    ordinary = {
        x: tuple(y for z in graph[x] for y in graph[z] if y in branch and y != x)
        for x in branch
    }
    assert all(len(set(adjacent)) == len(adjacent) for adjacent in ordinary.values())
    return ordinary, ordered, [partners[x] for x in ordered]


def step(edges, values):
    return {x: sum(values[j] for j in neighbors) for x, neighbors in edges.items()}


def walk_terms(r, length, sign):
    edges, positive, negative = partial_rays(anonymous(r, length, sign), r, length)
    starts = set(positive + negative)
    level = {x: int(x in starts) for x in edges}
    summed = level.copy()
    for _ in range(r - 2):
        level = step(edges, level)
        for x in edges:
            summed[x] += level[x]
    weights = {x: int(x == positive[0]) for x in edges}
    for label in range(1, r):
        membership = {x: int(x in (positive[label], negative[label])) for x in edges}
        for _ in range(label):
            membership = step(edges, membership)
        extended = step(edges, weights)
        weights = {x: extended[x] * membership[x] for x in edges}
    return summed, weights


def audit(r, length):
    terms = [walk_terms(r, length, sign) for sign in (0, 1)]
    values = {v for summed, _ in terms for v in summed.values() if v}
    assert len(values) <= 4 * r
    gate = {v: prod(1 - Fraction(v, a) for a in values) for v in values | {0}}
    results = tuple(
        sum(gate[summed[x]] * w for x, w in weights.items()) for summed, weights in terms
    )
    expected = prod(factorial(j) for j in range(1, r))
    assert results[comb(r, 2) % 2] == expected
    assert results[1 - comb(r, 2) % 2] == 0
    return len(values), expected


if __name__ == "__main__":
    for r in range(4, 10):
        short = audit(r, 2)
        long = audit(r, 9)
        assert short == long
        print(f"r={r}, L=2 and 9, positive gate values={short[0]}, nonzero statistic={short[1]}")
