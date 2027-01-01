"""Monotone variant of the center checks in ../eleven/double_stars.py."""
from fractions import Fraction as Q
from itertools import combinations

counts = {}


def sets(s, minimum=0):
    for i in range(minimum, len(s) + 1):
        for items in combinations(s, i):
            yield set(items)


def test(name, amount, weights, links, masses):
    links = [set(t) for t in links.split()]
    masses = list(map(Q, masses.split()))
    assert len(masses) == len(links) and sum(masses) == amount and min(masses) >= 0
    union = set().union(*links)
    values = {p: weights.get(p, 12) for p in union}
    entry = counts.setdefault(name, [0, 0])
    entry[0] += 1
    for s in sets(union, 1):
        if any(t < s for t in links):
            continue
        lhs = sum(m * ((1 << len(s & t)) - 1) for m, t in zip(masses, links))
        rhs = sum(values[p] for p in s)
        assert lhs <= rhs, (name, amount, values, links, masses, s, lhs, rhs)
        entry[1] += 1


def main():
    # One crossing. The new price at c is 20.
    partner = "13/2 9 9/2"
    for x, crossing in [
            (15, "xuv"),
            (12, "cuv"),
            (15, "xcu")]:
        w = dict(a=18, b=20, x=x, c=20)
        test("one crossing", 18, w, "bx bc", "7 11")
        test("one crossing", 20, w, "ax ac " + crossing, partner)
        if x == 12:
            test("one crossing", 12, w, "ab", "12")
        else:
            test("one crossing", 15, w, "ab b" + crossing[1:], "21/2 9/2")
        test("one crossing", 12, w, "ab", "12")

    w = dict(a=18, b=18, x=12, c=24)
    test("no crossing", 18, w, "bx bc", "6 12")
    test("no crossing", 12, w, "ab", "12")
    for t in ("yuv", "zuv", "uvw"):
        test("second tip and extra", 12, dict(y=12, z=16), "yz " + t, "8 4")
    w = dict(c=24, y=15, z=21)
    test("common second tip", 12, w, "yz", "12")
    test("common second tip", 15, w, "cz", "15")
    test("common second tip", 13, w, "cy", "13")

    w = dict(c=24, z=18)
    test("shared pair, disjoint", 18, w, "cz uvw", "14 4")
    for t in ("cuv", "zuv"):
        for r in ("c", "z"):
            for suffix in ("uv", "uw", "wl"):
                u = r + suffix
                if t != u:
                    test("shared pair, two", 18, w, "cz " + t + " " + u, "12 3 3")
    for name, (centers, inequalities) in counts.items():
        print(name, centers, "checks,", inequalities, "admissible inequalities")
    print("Total", sum(c[0] for c in counts.values()), "centers,",
          sum(c[1] for c in counts.values()), "inequalities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
