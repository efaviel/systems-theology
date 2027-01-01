"""Extra integer tests for the remaining anchors at every order n >= 13."""
from collections import Counter
from itertools import combinations, product

counts = Counter()
tests = Counter()


def verify(tag, target, neighbors, link, units):
    assert len(set(link)) == len(link) == len(units)
    assert all(t.bit_count() in (2, 3) and 0 < t < 1 << len(neighbors) for t in link)
    assert all(type(m) is int and m >= 0 for m in units) and sum(units)
    counts[tag] += 1
    for s in range(1 << len(neighbors)):
        if any(t != s and s & t == t for t in link):
            continue
        price = sum(v for i, v in enumerate(neighbors) if s >> i & 1)
        cost = sum(m * ((1 << (s & t).bit_count()) - 1) for t, m in zip(link, units))
        assert target * cost <= sum(units) * price, (tag, target, neighbors, s)
        tests[tag] += 1


def run():
    # At a, the first positions are b,x. In the nested case P has mask
    # 28 and the chosen graph triple uses b and the first two labels of P.
    for w in product((12, 15, 16, 18, 20), repeat=3):
        if sum(w) >= 48:
            verify("nested", 18, (20, 12) + w, (3, 28, 13), (10, 6, 2))
    for pair in ((13, 21), (13, 49)):
        # Insert xuv on graph labels or up to two fresh positions.
        n = max(pair).bit_length()
        for i, j in combinations(range(2, n + 2), 2):
            if j == n + 1 and i < n:
                continue
            e = 2 | (1 << i) | (1 << j)
            w = tuple(15 if e >> z & 1 else 12 for z in range(2, max(n, j + 1)))
            verify("exception", 18, (20, 15) + w, (3, e) + pair, (17, 7, 6, 6))
    # An endpoint pair costs at least 28. For adjacent edges a center
    # of price 15 or less cannot be adjacent to a price-12 endpoint.
    for w in product((12, 15, 16, 18, 20), repeat=3):
        if min(w[0] + w[1], w[0] + w[2]) >= 28:
            verify("lowered adjacent", 16, (20, 12) + w, (3, 13, 21), (8, 4, 4))
    verify("lowered disjoint", 16, (20,) + (12,) * 5, (3, 13, 49), (8, 4, 4))
    # At b, positions are a,x,y,z,u. The graph edge yu uses a and
    # is the exception at y. The other graph edge is yz.
    verify("other partner", 20, (16, 12, 15, 16, 12), (3, 12, 21), (9, 10, 1))
    for tag in counts:
        print(tag, counts[tag], tests[tag])
    print("TOTAL", sum(counts.values()), sum(tests.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
