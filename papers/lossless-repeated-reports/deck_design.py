"""Exact tests on DDF's path-complement pair.

Rows are outgoing adjacency bit sets of strict orders. A draw is a uniform
subset of distinct vertices. Successive draws are independent, with replacement
of the whole card and no persistent vertex labels.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, permutations, product
from math import comb, gcd, prod


def witness(k, second=False, capped=False):
    """Build the two missing paths by their vertex ranges, then complement.

    The first row starts even in A and odd in B. The remaining row has the
    opposite starting parity. At k=5 the paths have sizes 5+5 or 4+6.
    """
    if k < 1:
        raise ValueError("k must be positive")
    if second not in (False, True):
        raise ValueError("choose A (False) or B (True)")
    offset = int(second)
    vertices = [(0, i) for i in range(offset, k)]
    vertices += [(1, i) for i in range(1 - offset, k + 1)]
    rows = tuple(
        sum(1 << j for j, (other, y) in enumerate(vertices)
            if x % 2 == 0 and y % 2 == 1 and (row != other or abs(x - y) != 1))
        for row, x in vertices
    )
    if not capped:
        return rows
    top = 1 << (len(rows) + 1)
    return (2 * top - 2, *(top | (row << 1) for row in rows), 0)


def induce(rows, vertices):
    return tuple(sum(((rows[i] >> j) & 1) << bit for bit, j in enumerate(vertices))
                 for i in vertices)


def reverse(rows):
    return tuple(sum(((row >> i) & 1) << j for j, row in enumerate(rows))
                 for i in range(len(rows)))


@lru_cache(maxsize=8192)
def canonical(rows):
    """A directed representative independent of labels.

    Sort degree pairs, then try every permutation within ties. If all members
    of a tied block have identical neighborhoods, they permute freely.
    """
    past = reverse(rows)

    def degrees(i):
        return rows[i].bit_count(), past[i].bit_count()

    blocks = []
    for _, group in groupby(sorted(range(len(rows)), key=degrees), key=degrees):
        block = tuple(group)
        twins = len({(rows[i], past[i]) for i in block}) == 1
        blocks.append([block] if twins else permutations(block))
    return min(induce(rows, sum(parts, ())) for parts in product(*blocks))


def deck(rows, size, fold=False):
    """Full directed multiplicities, optionally identifying a card with its dual."""
    if not 1 <= size <= len(rows):
        raise ValueError("choose a nonempty card contained in the order")
    counts = Counter()
    for vertices in combinations(range(len(rows)), size):
        card = induce(rows, vertices)
        key = canonical(card)
        if fold:
            key = min(key, canonical(reverse(card)))
        counts[key] += 1
    return counts


def edges(card):
    return sum(row.bit_count() for row in card)


def walk_score(card):
    """Length-three walks in the undirected comparability graph, less edges."""
    degree = [(future | past).bit_count() for future, past in zip(card, reverse(card))]
    return sum(2 * degree[i] * degree[j] - 1
               for i, row in enumerate(card) for j in range(len(card)) if row >> j & 1)


def counts(a, b):
    """One count pair per possible observation under equal sampling budgets."""
    if sum(a.values()) != sum(b.values()) or not a:
        raise ValueError("the two decks must have the same positive size")
    return [(a[x], b[x]) for x in sorted(a.keys() | b.keys())]


def odds(pair):
    x, y = pair
    d = gcd(x, y)
    return x // d, y // d


def likelihood_classes(pairs):
    """Merge proportional count pairs, including those with one zero."""
    weights = Counter()
    for x, y in pairs:
        if x or y:
            weights[odds((x, y))] += gcd(x, y)
    ordered = sorted(weights, key=lambda p: Fraction(p[0], sum(p)))
    return [(x * weights[x, y], y * weights[x, y]) for x, y in ordered]


def score_table(a, b):
    """Check losslessness against every directed class, without a prior."""
    table = {}
    for card in a.keys() | b.keys():
        value = walk_score(card)
        ratio = odds((a[card], b[card]))
        if table.setdefault(value, ratio) != ratio:
            raise ValueError(f"score {value} loses likelihood information")
    return dict(sorted(table.items()))


def iid_tv(pairs, draws):
    """Total variation for independent reports by exact likelihood recursion."""
    if draws < 1:
        raise ValueError("at least one draw is required")
    base = likelihood_classes(pairs)
    n = sum(a for a, _ in base)
    if n == 0 or n != sum(b for _, b in base):
        raise ValueError("two probability laws must have equal positive mass")
    joint = [(1, 1)]
    for _ in range(draws):
        joint = likelihood_classes((a * x, b * y) for a, b in joint for x, y in base)
    return Fraction(sum(max(0, a - b) for a, b in joint), n**draws)


def attainable_counts(pairs):
    """Map each deterministic bit's hit counts to its fewest accepted types."""
    states = {(0, 0): 0}
    for x, y in pairs:
        for (a, b), cost in list(states.items()):
            hit = a + x, b + y
            if hit not in states or cost + 1 < states[hit]:
                states[hit] = cost + 1
    return states


def best_bit(states, draws):
    """Optimize a fixed one-bit map reused on every draw, then decide jointly.

    Report hits for the less frequent answer under the equal-prior mixture.
    Among optimizers prefer a smaller list of accepted reversal classes.
    """
    if draws < 1:
        raise ValueError("at least one draw is required")
    n = max(states)[0]
    # Complementing all answers has no effect on TV.
    candidates = [(x, y, size) for (x, y), size in states.items() if x + y <= n]
    values = {m for x, y, _ in candidates for m in (x, y)}
    laws = {m: [comb(draws, i) * m**i * (n - m)**(draws - i)
                for i in range(draws + 1)] for m in values}
    gain, cost, a, b = max(
        (sum(max(0, u - v) for u, v in zip(laws[x], laws[y])), -size, x, y)
        for x, y, size in candidates
    )
    return Fraction(gain, n**draws), (a, b), -cost


def report_certificate(pairs, draws):
    """Sharp alphabet certificate for this pair at the requested horizon.

    An opposing suffix witnesses that no codeword can cover a cut in the
    likelihood order. Merging all remaining neighbors supplies a matching
    upper bound, checked by exact product TV. For three or more draws use
    two-card suffixes and pad with equal-likelihood observations.
    """
    levels = likelihood_classes(pairs)
    ratios = list(map(odds, levels))
    if draws < 1 or (1, 1) not in ratios:
        raise ValueError("positive horizon and a neutral type required")
    if draws == 1:
        # The extreme levels need opposite answers. Put ties on the A side.
        cut = next(i for i, (a, b) in enumerate(ratios) if a >= b)
        if not (ratios[0][0] < ratios[0][1] and ratios[-1][0] > ratios[-1][1]):
            raise ValueError("a one-bit lower bound needs distinct laws")
        cuts = {cut: ()}
    else:
        cuts = {}
        for suffix in combinations_with_replacement(range(len(ratios)), min(draws - 1, 2)):
            a = prod(ratios[i][0] for i in suffix)
            b = prod(ratios[i][1] for i in suffix)
            signs = [a * x - b * y for x, y in ratios]
            for i in range(1, len(signs)):
                if signs[i - 1] < 0 < signs[i]:
                    cuts.setdefault(i, suffix)
    bounds = [0, *sorted(cuts), len(levels)]
    merged = [tuple(map(sum, zip(*levels[i:j]))) for i, j in zip(bounds, bounds[1:])]
    if draws > 3 and len(merged) != len(levels):
        raise ValueError("longer horizons require a full separation certificate")
    if draws <= 3 and iid_tv(merged, draws) != iid_tv(levels, draws):
        raise ValueError("the proposed upper and lower bounds do not meet")
    return bounds, dict(sorted(cuts.items()))


def analyze(capped):
    orders = [witness(5, side, capped) for side in (False, True)]
    if deck(orders[0], 5) != deck(orders[1], 5):
        raise ValueError("expected a directed five-deck collision")
    a, b = [deck(order, 6) for order in orders]
    folded = counts(*(deck(order, 6, fold=True) for order in orders))
    levels = likelihood_classes(counts(a, b))
    if levels != likelihood_classes(folded):
        raise ValueError("reversal erased information")
    n = sum(a.values())
    even = tuple(sum(m for card, m in d.items() if edges(card) % 2 == 0) for d in (a, b))
    states = attainable_counts(folded)
    print(f"{len(orders[0])} events, {n} cards, {len(counts(a, b))} directed types, "
          f"{len(folded)} reversal classes, {len(states)} binary count pairs")
    print("even counts", even, "likelihood classes", levels)
    print("informative scores", {k: r for k, r in score_table(a, b).items() if r != (1, 1)})
    for draws in (1, 2, 3):
        bounds, cuts = report_certificate(levels, draws)
        optimal, hits, size = best_bit(states, draws)
        parity = iid_tv([even, tuple(n - x for x in even)], draws)
        print(f"draws={draws} TV={iid_tv(levels, draws)} reports={len(bounds)-1} "
              f"cuts={cuts} parity={parity} bestBit={optimal} hits={hits} types={size}")


if __name__ == "__main__":
    for cap in (False, True):
        analyze(cap)
