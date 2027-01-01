"""Check every local test of Lemma all-one. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations


def cases():
    # Each record gives its class, center, nondefault prices, ordered link
    # members as masks, and mass ratios in the corresponding order.
    a, b, x, y, z, t, u, v, w = (1 << i for i in range(9))

    # The full pure star, at a and a tip of the remaining ground set.
    yield 'full pure', a, {b: 21, x: 13, a: 18}, [b|x, u|v|w], (5, 3)
    yield 'full pure', y, {b: 21, x: 13, a: 18}, [b|z, x|a|b], (5, 3)

    # The exceptional tip x. The b-sharing tests also apply at other
    # centers with the same pattern and no lower neighbor prices.
    for Y, Z in [(16, 16), (15, 18)]:
        yield 'through a', x, {a: 17, b: 20, y: Y, z: Z}, [a|b, a|y|z], (21, 11)
        yield 'through b', x, {b: 20, y: Y, z: Z}, [a|b, b|y|z], (5, 3)
    yield 'through b', x, {b: 23, y: 12}, [a|b, b|y|z], (2, 1)

    # The distinguished anchor a. With the exception through a, the
    # additional triple may include any of the named labels except a,x.
    yield 'outside at a', a, {b: 20, y: 12}, [b|x, y|u|v], (2, 1)
    for F in combinations([b, u, v, y, z, t, w], 3):
        yield 'shared a', a, {a: 17, b: 20, y: 12}, [b|x, x|u|v, sum(F)], (5, 2, 2)
    for F in combinations([b, y, z, u, v, w], 3):
        price = {a: 17, b: 20, y: 15, z: 18}
        yield 'shared a', a, price, [b|x, x|y|z, sum(F)], (5, 2, 2)

    # The omitted tip y has anchors b,z and shares z with its exception.
    yield 'shared z', y, {b: 21, z: 17}, [b|z, z|u|v], (2, 1)
    for P in [x|a, x|u, a|u, u|v]:
        yield 'shared z', z, {b: 21, z: 17}, [b|y, x|a|b, y|P], (4, 2, 1)

    # The omitted tip y is pure with anchors b,z.
    yield 'pure with b', z, {b: 23, y: 12}, [b|y, x|a|b], (19, 13)
    for F in [z|u|v, u|v|w]:
        yield 'pure with b', b, {b: 23, y: 12}, [x|a, y|z, F], (6, 4, 3)

    # The omitted tip y has both anchors z,t outside the original star.
    price = {b: 20, y: 15, z: 18, t: 18}
    yield 'outside tip', y, price, [z|t, z|u|v], (2, 1)
    yield 'outside partner', z, price, [y|t, x|a|b], (3, 2)
    for F in combinations([a, b, x, t, u, v, w], 3):
        if sum(F) != x|a|b:
            price = {b: 20, y: 12, z: 18, t: 18}
            yield 'pure partner', z, price, [y|t, x|a|b, sum(F)], (3, 2, 1)


def check(center, weights, link, masses):
    if not (len(masses) == len(link) == len(set(link)) and
            all(type(t) is int and t > 0 for t in masses)):
        raise ValueError('invalid link or masses')
    support = 0
    for e in link:
        if e & center or e.bit_count() not in (2, 3):
            raise ValueError('invalid link member')
        support |= e
    s = support
    tests = 0
    while True:
        # An admissible test may equal a selected member, but may not
        # properly contain one. This includes the empty test.
        if not any(e != s and s & e == e for e in link):
            cost = sum(q * ((1 << (s & e).bit_count()) - 1)
                       for q, e in zip(masses, link))
            budget = sum(weights.get(1 << i, 16)
                         for i in range(s.bit_length()) if s >> i & 1)
            if weights.get(center, 16) * cost > sum(masses) * budget:
                raise ValueError((center, weights, link, masses, s))
            tests += 1
        if not s:
            return tests
        s = (s - 1) & support


def main():
    counts, tests = Counter(), Counter()
    for name, center, weights, link, masses in cases():
        counts[name] += 1
        tests[name] += check(center, weights, link, masses)
    for name in counts:
        print(name, counts[name], tests[name])
    totals = sum(counts.values()), sum(tests.values())
    if totals != (107, 4359):
        raise ValueError(totals)
    print('total', *totals)


if __name__ == '__main__':
    main()
