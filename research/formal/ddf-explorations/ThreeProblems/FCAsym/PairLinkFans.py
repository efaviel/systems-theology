"""Exact propagation for the two five-neighbour, six-edge link profiles.

The input represents a triple of codegree three and the full pair links of
its three pairs. If their union uses fewer than nine vertices, its twelve
blocks already force FC. The three extra vertices in this replay are distinct.
"""
from functools import lru_cache
from itertools import combinations, product
from PairLinkProfiles import degree_profile

POINTS = range(9)
PAIRS = tuple(sum(1 << x for x in p) for p in combinations(POINTS, 2))
THRESHOLDS = ((5, 5), (6, 7), (7, 10), (8, 12))
PROFILES = (
    (((1, 3), 1), ((2, 3), 2), ((3, 3), 3)),
    (((2, 2), 1), ((2, 3), 4), ((3, 3), 1)),
)


def mask(s):
    return sum(1 << x for x in s)


SUBSETS = [(mask(s), bound) for n, bound in THRESHOLDS for s in combinations(POINTS, n)]


def enumerate_fans(profile):
    residuals = [r for r in combinations(combinations(range(4), 2), 3)
                 if degree_profile(r + tuple((4, j) for j in range(3))) == profile]
    for interiors in product(residuals, repeat=3):
        blocks = {7 | (1 << v) for v in (3, 4, 5)}
        for i, (pair, residual) in enumerate(zip(combinations(range(3), 2), interiors)):
            neighbours = (3, 4, 5, 6 + i)
            blocks.update(mask((*pair, neighbours[u], neighbours[v])) for u, v in residual)
        yield frozenset(blocks)


def verify(profile):
    @lru_cache(None)
    def links_on(vertices):
        pts = [v for v in POINTS if (vertices >> v) & 1]
        return [frozenset(mask(e) for e in graph)
                for graph in combinations(combinations(pts, 2), 6)
                if degree_profile(graph) == profile]

    @lru_cache(None)
    def possible(blocks):
        if any(sum(g & s == g for g in blocks) >= k for s, k in SUBSETS):
            return False
        best = None
        for pair in PAIRS:
            edges = frozenset(g ^ pair for g in blocks if g & pair == pair)
            vertices = 0
            for e in edges:
                vertices |= e
            if vertices.bit_count() > 5 or len(edges) > 6:
                return False
            if vertices.bit_count() == 5:
                choices = [g for g in links_on(vertices) if edges <= g]
                if not choices:
                    return False
                if len(edges) < 6 and (best is None or len(choices) < len(best[1])):
                    best = pair, choices
        if best is None:
            return True
        pair, choices = best
        return any(possible(blocks | frozenset(e | pair for e in graph)) for graph in choices)

    count = 0
    for seed in enumerate_fans(profile):
        count += 1
        if possible(seed):
            raise AssertionError(("unresolved fan", profile, sorted(seed)))
    return count, possible.cache_info().currsize


if __name__ == "__main__":
    for profile, expected_seeds in zip(PROFILES, (729, 216)):
        seeds, states = verify(profile)
        assert seeds == expected_seeds
        print("Profile", profile, "seeds", seeds, "states", states, "survivors", 0)
