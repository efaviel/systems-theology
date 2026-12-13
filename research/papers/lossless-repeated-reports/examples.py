"""Exact checks for the lossless repeated reporting paper. Python 3.10+.

Run python -B examples.py in the paper directory. With --cards the check
starts from the two orders and computes their six-card decks.
"""
import itertools as it
import sys
from fractions import Fraction
from math import prod
from pathlib import Path


def direction(levels, word):
    a = prod(levels[i][0] for i in word)
    b = prod(levels[i][1] for i in word)
    if not (a or b):
        return None
    return (a > b) - (a < b)


def constraints(levels, n):
    """Boundary i lies between i-1 and i. The order is increasing."""
    if n < 1 or not levels:
        raise ValueError("positive horizon and nonempty alphabet required")
    keys = [Fraction(a, a + b) for a, b in levels]
    if keys != sorted(set(keys)):
        raise ValueError("merge proportional observations and sort by likelihood first")
    if sum(a for a, _ in levels) != sum(b for _, b in levels):
        raise ValueError("the two count columns must have equal totals")
    # Disjoint supports have just the two pure likelihood levels. With no
    # common symbol there is no feasible single-coordinate path between them.
    if not any(a and b for a, b in levels):
        return {1}, set()
    forced, pairs = set(), set()
    size = len(levels)
    for suffix in it.combinations_with_replacement(range(size), n - 1):
        signs = [direction(levels, suffix + (i,)) for i in range(size)]
        for i in range(1, size):
            if signs[i-1:i+1] == [-1, 1]:
                forced.add(i)
    for word in it.combinations_with_replacement(range(size), n):
        if direction(levels, word) == 0:
            down = {i for i in word if i}
            up = {i + 1 for i in word if i + 1 < size}
            pairs.update(tuple(sorted(edge)) for edge in it.product(down, up))
    forced.update(i for i, j in pairs if i == j)
    return forced, {(i, j) for i, j in pairs if not ({i, j} & forced)}


def optimum(levels, n):
    forced, edges = constraints(levels, n)
    vertices = sorted(set(it.chain.from_iterable(edges)))
    for k in range(len(vertices) + 1):
        for choice in it.combinations(vertices, k):
            if all(i in choice or j in choice for i, j in edges):
                return 1 + len(forced) + k
    raise AssertionError("no cover")


def partitions(m, prefix=(0,)):
    """All deterministic reports up to renaming, including noninterval cells."""
    if len(prefix) == m:
        yield prefix
    else:
        for new in range(max(prefix) + 2):
            yield from partitions(m, prefix + (new,))


def brute(levels, n):
    # Sum absolute integer likelihood differences separately in each cell.
    rows = []
    for word in it.product(range(len(levels)), repeat=n):
        delta = (prod(levels[i][0] for i in word)
                 - prod(levels[i][1] for i in word))
        if delta:
            rows.append((word, delta))
    full = sum(abs(d) for _, d in rows)
    best = len(levels)
    for encoding in partitions(len(levels)):
        k = max(encoding) + 1
        if k >= best:
            continue
        totals = {}
        for word, d in rows:
            msg = tuple(encoding[i] for i in word)
            totals[msg] = totals.get(msg, 0) + d
        if sum(abs(d) for d in totals.values()) == full:
            best = k
    return best


def check(condition, label):
    if not condition:
        raise ValueError(label)


def small_models():
    # Exhaustive symmetric integer count models, including pure symbols.
    tested = 0
    for m in range(2, 6):
        for total in range(m - 1, 8):
            for nums in it.combinations(range(total + 1), m):
                if 2 * sum(nums) != m * total:
                    continue
                levels = [(a, total - a) for a in nums]
                for n in range(1, 5):
                    check(optimum(levels, n) == brute(levels, n), (levels, n))
                    tested += 1
    print("Full partition comparisons", tested)


def oscillations():
    # Ratios 2^-q, 2^q, 2^(q+1), with equal column totals.
    for q in range(1, 8):
        t = 2 ** q
        levels = [(3*t-2, t*(3*t-2)), (t*(t-1), t-1), (2*t*(t-1), t-1)]
        for n in range(1, 4*q+7):
            m = (n - 1) // 2
            expected = 2 if m <= (q if n % 2 else 2*q) else 3
            check(optimum(levels, n) == expected, (q, n))
    print("Alternating thresholds checked for q from 1 through 7")


def card_experiments(recompute):
    if recompute:
        if Path(__file__).with_name("deck_design.py").is_file():
            from deck_design import counts, deck, likelihood_classes, witness
        else:
            sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
            from tools.research.deck_design import counts, deck, likelihood_classes, witness
    for capped in (False, True):
        t = 824 if capped else 110
        levels = [(0, 6), (8, 11), (20, 26), (8, 9), (t, t),
                  (16, 14), (5, 4), (24, 18), (18, 12), (1, 0)]
        if recompute:
            orders = [witness(5, side, capped) for side in (False, True)]
            check(deck(orders[0], 5) == deck(orders[1], 5), "five-deck")
            observed = likelihood_classes(counts(*(deck(order, 6) for order in orders)))
            check(levels == observed, observed)
        for n, want in enumerate((2, 7, 10), 1):
            check(optimum(levels, n) == want, (capped, n, "graph"))
            check(brute(levels, n) == want, (capped, n, "partitions"))
        print("Capped" if capped else "Uncapped", "minimum sizes 2, 7, 10")


if __name__ == "__main__":
    small_models()
    oscillations()
    card_experiments("--cards" in sys.argv)
