"""Verify the boundary-word law against induced orders on actual vertex sets."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def ordinal_sum(parts):
    order = []
    n = sum(map(len, parts))
    for part in parts:
        start = len(order)
        above = (1 << n) - (1 << (start + len(part)))
        order.extend((row << start) | above for row in part)
    return tuple(order)


def inflate(rows, parts):
    starts = [sum(len(p) for p in parts[:i]) for i in range(len(parts))]
    result = []
    for i, part in enumerate(parts):
        above = sum(((1 << len(other)) - 1) << starts[j]
                    for j, other in enumerate(parts) if rows[i] >> j & 1)
        result.extend((row << starts[i]) | above for row in part)
    return tuple(result)


@cache
def canonical_component(rows):
    n = len(rows)
    return n, min(
        sum(((rows[x] >> y) & 1) << (i * n + j)
            for i, x in enumerate(order) for j, y in enumerate(order))
        for order in permutations(range(n))
    )


def card_type(rows, subset):
    result = []
    vertices = set(subset)
    while vertices:
        # All input orders use a linear extension as their labeling.
        seed = min(vertices)
        vertices.remove(seed)
        component = [seed]
        for x in component:
            incomparable = [y for y in vertices
                            if not (rows[x] >> y & 1 or rows[y] >> x & 1)]
            component.extend(incomparable)
            vertices.difference_update(incomparable)
        component.sort()
        part = tuple(sum(((rows[x] >> y) & 1) << j
                         for j, y in enumerate(component)) for x in component)
        result.append(canonical_component(part))
    return tuple(result)


def decks(rows, stop):
    return [Counter(card_type(rows, subset)
                    for subset in combinations(range(len(rows)), j))
            for j in range(min(stop, len(rows)) + 1)]


def first_difference(left, right):
    return next(i for i, (a, b) in enumerate(zip(left, right)) if a != b)


def formal_expansion(word):
    result = Counter({(): 1})
    for bit in word:
        nxt = result.copy()
        for monomial, count in result.items():
            nxt[monomial + (0,)] += count
            if bit:
                nxt[monomial + (1,)] += count
        result = nxt
    return result


def positional_moment(left, right):
    return next(j for j in range(len(left))
                if sum((x - y) * comb(i, j) for i, (x, y) in enumerate(zip(left, right))))


def check_words(a, b, words):
    for rows in (a, b):
        for x, row in enumerate(rows):
            assert row >> len(rows) == 0 and row % (1 << (x + 1)) == 0
            for y in range(len(rows)):
                if row >> y & 1:
                    assert rows[y] & ~row == 0
    r = first_difference(decks(a, len(a)), decks(b, len(b)))
    pairs = list(combinations(words, 2))
    largest = max(r + positional_moment(u, v) for u, v in pairs)
    actual = {u: decks(ordinal_sum([a if bit else b for bit in u]), largest)
              for u in words}
    expansions = {u: formal_expansion(u) for u in words}
    for u, v in pairs:
        p = positional_moment(u, v)
        left, right = expansions[u], expansions[v]
        weight = min(len(term) + (r - 1) * sum(term)
                     for term in (left.keys() | right.keys()) if left[term] != right[term])
        observed = first_difference(actual[u], actual[v])
        assert weight == observed <= r + p, (u, v, r, p, weight, observed)
        if p <= r:
            assert observed == r + p
    return len(pairs)


if __name__ == "__main__":
    cases = 0
    for length in (2, 3, 4):
        cases += check_words((2, 0), (0, 0), list(product((0, 1), repeat=length)))
    for a, b in [
        ((6, 0, 0), (4, 4, 0)),
        ((14, 8, 8, 0), (14, 0, 0, 0)),
    ]:
        cases += check_words(a, b, list(product((0, 1), repeat=3)))
    thue_morse = (0, 1, 1, 0, 1, 0, 0, 1)
    opposite = tuple(1 - bit for bit in thue_morse)
    cases += check_words((2, 0), (0, 0), [thue_morse, opposite])
    # An arbitrary unequal-size middle poset plus common outer factors.
    a, b = (6, 0, 0), (4, 4, 0)
    m = (2, 0)
    left = ordinal_sum([(0,), a, m, b, (0,)])
    right = ordinal_sum([(0,), b, m, a, (0,)])
    assert first_difference(decks(left, 4), decks(right, 4)) == 4
    fence = (4, 12, 0, 0)
    unit = (0,)
    both = inflate(fence, [unit, a, b, unit])
    exchanged = inflate(fence, [unit, b, a, unit])
    assert first_difference(decks(both, 4), decks(exchanged, 4)) == 4
    twin = (0, 0)
    low = inflate(fence, [unit, twin, unit, unit])
    high = inflate(fence, [unit, unit, twin, unit])
    fork = card_type((6, 0, 0), (0, 1, 2))
    low_deck, high_deck = decks(low, 3), decks(high, 3)
    assert low_deck[:3] == high_deck[:3]
    assert low_deck[3][fork] - high_deck[3][fork] == -2
    print(f"{cases} binary pairs, the middle-order exchange, and both fence checks passed.")
