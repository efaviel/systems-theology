"""Reproduce the two- versus three-draw tests for lossless reports.

Run python -B complexity.py from this directory. Standard library, Python 3.10+.
The tests use integer scores and count pairs. No optimizer or float arithmetic.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from examples import brute, check, constraints, direction, optimum

def small_counts(edges, n, h, x):
    """Map the additive pieces to small rational factors, preserving ties."""
    scale = 100*n*n*h*h

    def factor(u):
        return Fraction(scale+u, scale)

    t, one = (0 if n == 3 else 4*h), factor(1)
    centers = [factor(u if n == 3 else u+h) for u in x]
    pad = factor(t)
    negative = [pad**(1-n) / (u*u*one**3) for u in centers]
    negative.extend(pad**(1-n)/(centers[i]*centers[j]*one) for i, j in edges)
    positive = ([pad] if n > 3 else []) + [pad*u*v for u in centers for v in (1, one)]
    # Balance the two integer columns by row scaling only.
    a = sum(u.numerator-u.denominator for u in positive)
    b = sum(u.denominator-u.numerator for u in negative)
    check(a > 0 and b > 0, "balancing constants")
    return ([(a*u.numerator, a*u.denominator) for u in sorted(negative)] +
            [(b*u.numerator, b*u.denominator) for u in positive])


def unary_tests():
    tested = 0
    for d in range(1, 4):
        all_edges = list(combinations(range(d), 2))
        for k in range(len(all_edges)+1):
            for edges in combinations(all_edges, k):
                for n in (3, 4):
                    scores, counts, cuts = graph_laws(d, edges, n, unary=True)
                    forced = set(range(1, len(scores))) - set(cuts)
                    pairs = {(cuts[i], cuts[j]) for i, j in edges}
                    check(constraints(counts, n) == (forced, pairs), ("small counts", n, d, edges))
                    for w in combinations_with_replacement(range(len(scores)), n):
                        s = sum(scores[i] for i in w)
                        check(direction(counts, w) == (s > 0)-(s < 0), (n, d, edges, w, s))
                    tested += 1
    print(f"Small counts: all word signs and cut graphs in {tested} rational experiments.")


def graph_laws(d, edges, n=3, *, unary=False):
    """Return sorted base-two scores, (P,Q) counts and vertex cut positions."""
    if d < 1 or any(not (0 <= i < j < d) for i, j in edges):
        raise ValueError("Use d positive and distinct edges 0 <= i < j < d")
    b = 2*d*d + 1
    h = 6*(b*d + d*d + 1)
    x = [h + 6*(b*i + i*i) for i in range(d)]
    negative = [-(2*u + 3) for u in x] + [-(x[i]+x[j]+1) for i, j in edges]
    positive = [s for u in x for s in (u, u+1)]
    if n < 3:
        raise ValueError("the graph construction needs at least three draws")
    pad = int(n > 3)
    if pad:
        t = 4*h
        y = [u + h for u in x]
        offset = (n - 1)*t
        negative = [-(offset + 2*u + 3) for u in y]
        negative.extend(-(offset + y[i] + y[j] + 1) for i, j in edges)
        positive = [t] + [t + s for u in y for s in (u, u+1)]
    scores = sorted(negative) + positive
    check(len(set(scores)) == len(scores) == 3*d + len(edges) + pad, "score collision")
    if unary:
        return scores, small_counts(edges, n, h, x), [len(negative)+pad+2*i+1 for i in range(d)]
    a = sum((1 << s)-1 for s in positive)
    b = sum((1 << -s)-1 for s in negative)
    counts = [(a, a << -s) if s < 0 else (b << s, b) for s in scores]
    check(sum(p-q for p, q in counts) == 0, "unequal mass")
    return scores, counts, [len(negative)+pad+2*i+1 for i in range(d)]


def score_graph(scores, n):
    """Use tied multisets and strict changes in exact integer scores."""
    r = range(len(scores))
    forced, pairs = set(), set()
    for others in combinations_with_replacement(scores, n-1):
        t = -sum(others)
        forced.update(i for i in range(1, len(scores)) if scores[i-1] < t < scores[i])
    for w in combinations_with_replacement(r, n):
        if sum(scores[i] for i in w) == 0:
            for i, j in product(w, repeat=2):
                if i and j+1 < len(scores):
                    if i == j+1:
                        forced.add(i)
                    else:
                        pairs.add(tuple(sorted((i, j+1))))
    return forced, {(i, j) for i, j in pairs if i not in forced and j not in forced}


def two_draws():
    tested = 0
    for k in range(2, 12):
        for scores in combinations(range(-5, 6), k):
            if not scores[0] < 0 < scores[-1]:
                continue
            forced, pairs = score_graph(scores, 2)
            grid = sorted({0, *scores, *(-s for s in scores)})
            survivors = set(range(1, k)) - forced
            ranks = {i: grid.index(scores[i]) for i in survivors}
            for i in survivors:
                check(grid[ranks[i]-1] == scores[i-1], scores)
            for i, j in pairs:
                check((ranks[i] - ranks[j]) % 2 == 1, (scores, i, j))
            tested += 1
    print(f"Two draws: {tested} signed score sets passed the parity test.")


def three_draws():
    tested = exact = raw = 0
    for d in range(1, 6):
        all_edges = list(combinations(range(d), 2))
        for k in range(len(all_edges)+1):
            for edges in combinations(all_edges, k):
                scores, counts, cuts = graph_laws(d, edges)
                forced = set(range(1, len(scores))) - set(cuts)
                pairs = {(cuts[i], cuts[j]) for i, j in edges}
                check(score_graph(scores, 3) == (forced, pairs), (d, edges))
                tested += 1
                if d <= 3:
                    check(constraints(counts, 3) == (forced, pairs), ("products", d, edges))
                    exact += 1
                if d <= 2:
                    check(brute(counts, 3) == 2*d + k + int(bool(k)), ("partitions", d, edges))
                    raw += 1
    scores, counts, cuts = graph_laws(3, ((0, 1), (0, 2), (1, 2)))
    check(optimum(counts, 3) == 11, "triangle")
    print(f"Three draws: {tested} labelled graphs passed, including empty graphs.")
    print(f"Verified {exact} by rational products, {raw} by all partitions. Triangle minimum 11.")


def padded():
    tested = exact = 0
    for d in range(1, 5):
        all_edges = list(combinations(range(d), 2))
        for k in range(len(all_edges) + 1):
            for edges in combinations(all_edges, k):
                for n in (4, 5, 6):
                    scores, counts, cuts = graph_laws(d, edges, n)
                    forced = set(range(1, len(scores))) - set(cuts)
                    pairs = {(cuts[i], cuts[j]) for i, j in edges}
                    check(score_graph(scores, n) == (forced, pairs), (n, d, edges))
                    tested += 1
                    if n == 4 and d <= 2:
                        check(constraints(counts, n) == (forced, pairs), ("products", n, d, edges))
                        exact += 1
    print(f"Padding: {tested} graph/horizon tests. Verified {exact} by rational products.")


if __name__ == "__main__":
    two_draws()
    three_draws()
    padded()
    unary_tests()
