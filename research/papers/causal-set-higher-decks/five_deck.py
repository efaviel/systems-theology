"""Exhaust the directed reconstruction ranges without stored order tables.

A tuple records strict predecessor masks in a linear extension. The construction
never merges two orders on the evidence of a hash or a deck equality alone.
This file needs only Python 3.10 or newer and its standard library.
Use --small for the separate census of card sizes 1 through 4.
"""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb


def canonical(past):
    """Least predecessor tuple among labelings sorted by the degree pair."""
    n = len(past)
    future = [0] * n
    for j, bits in enumerate(past):
        while bits:
            bit = bits & -bits
            future[bit.bit_length() - 1] |= 1 << j
            bits -= bit
    groups = {}
    for i, (p, f) in enumerate(zip(past, future)):
        groups.setdefault((p.bit_count(), f.bit_count()), []).append(i)
    choices = []
    for _, group in sorted(groups.items()):
        # If the whole class consists of twins then its order has no effect.
        a = group[0]
        if all(past[i] == past[a] and future[i] == future[a] for i in group):
            choices.append((group,))
        else:
            choices.append(permutations(group))
    best = None
    for blocks in product(*choices):
        order = [i for block in blocks for i in block]
        bit = [0] * n
        for j, i in enumerate(order):
            bit[i] = 1 << j
        candidate = tuple(
            sum(bit[x] for x in range(n) if past[i] & (1 << x)) for i in order
        )
        if best is None or candidate < best:
            best = candidate
    return best


def extend(orders):
    """Delete a vertex with largest strict past in reverse."""
    result = set()
    for past in orders:
        minimum = max(map(int.bit_count, past), default=0)
        for down in range(1 << len(past)):
            if down.bit_count() < minimum:
                continue
            if all(not down & (1 << j) or not row & ~down
                   for j, row in enumerate(past)):
                result.add(canonical(past + (down,)))
    return result


def deck_keys(n):
    """Group the triangular 5-card masks by exact isomorphism, then use one digit per type."""
    types, score = {}, []
    width = comb(n, 5).bit_length()
    for mask in range(1024):
        past = tuple((mask >> comb(j, 2)) & ((1 << j) - 1) for j in range(5))
        key = canonical(past)
        score.append(1 << (width * types.setdefault(key, len(types))))
    parts = {}

    def column(vertices):
        if vertices not in parts:
            shift = comb(len(vertices), 2)
            parts[vertices] = [
                sum(((row >> x) & 1) << (shift + i) for i, x in enumerate(vertices))
                for row in range(1 << (n - 1))
            ]
        return parts[vertices]

    cards = [tuple((v[j], column(v[:j])) for j in range(1, 5))
             for v in combinations(range(n), 5)]

    def key(past):
        return sum(score[a[past[i]] + b[past[j]] + c[past[k]] + d[past[l]]]
                   for (i, a), (j, b), (k, c), (l, d) in cards)
    return key


def small_census():
    """Use literal sorted tuples of cards and check every repeated deck."""
    orders = {()}
    for n in range(1, 8):
        orders = extend(orders)
        for k in range(1, 5):
            if not k <= n <= 2*k - 1:
                continue
            groups = defaultdict(list)
            for past in orders:
                cards = []
                for vertices in combinations(range(n), k):
                    selected = tuple(
                        sum(1 << j for j, y in enumerate(vertices) if past[x] & (1 << y))
                        for x in vertices
                    )
                    cards.append(canonical(selected))
                groups[tuple(sorted(cards))].append(past)
            ties = [sorted(g) for g in groups.values() if len(g) > 1]
            print(f"k={k}, n={n}, orders={len(orders)}, decks={len(groups)}")
            if len(ties) != int(k >= 2 and n == 2*k - 1):
                raise ValueError("Unexpected number of repeated decks")
            for pair in ties:
                if len(pair) != 2:
                    raise ValueError("More than two orders have this deck")
                a, b = pair
                transpose = tuple(
                    sum(1 << j for j, row in enumerate(a) if row & (1 << i))
                    for i in range(n)
                )
                if canonical(transpose) != b:
                    raise ValueError("The tied orders are inequivalent under duality")
                print(f"  dual pair: {a}, {b}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--small", action="store_true", help="check k=1 through 4 only")
    if parser.parse_args().small:
        small_census()
        return
    orders = {()}
    for n in range(1, 10):
        orders = extend(orders)
        if n >= 5:
            deck = deck_keys(n)
            distinct = len({deck(past) for past in orders})
            print(f"{n} points, {len(orders)} orders, {distinct} directed five-decks", flush=True)
            if len(orders) != distinct:
                raise ValueError("Two nonisomorphic orders have equal decks")


if __name__ == "__main__":
    main()
