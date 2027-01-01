"""Integer replay for the zero residual degree lemma. Python 3.10+."""
from itertools import combinations


def verify(label, center, neighbors, rows):
    """Each row consists of the link member and its actual mass."""
    if not all(type(w) is int and w > 0 for w in neighbors.values()):
        raise ValueError("invalid point weight")
    members = {frozenset(t): p for t, p in rows}
    if len(members) != len(rows) or set().union(*members) != set(neighbors):
        raise ValueError("duplicate link or incorrect support")
    if not all(len(t) in (2, 3) and type(p) is int and p > 0
               for t, p in members.items()):
        raise ValueError("invalid link or mass")
    if sum(members.values()) != center:
        raise ValueError("incorrect mass sum")
    count = 0
    for size in range(len(neighbors) + 1):
        for subset in combinations(neighbors, size):
            s = frozenset(subset)
            if any(t < s for t in members):
                continue
            cost = sum(((1 << len(t & s)) - 1) * p for t, p in members.items())
            available = sum(neighbors[v] for v in s)
            if cost > available:
                raise ValueError(label, subset, cost, available)
            count += 1
    print(label, count)
    return count


def main():
    tests = 0
    tests += verify("x at xauv", 48, dict(a=48, b=64, u=48, v=48),
                    [("ab", 32), ("auv", 16)])
    tests += verify("a at xbuv", 85, dict(x=107, b=148),
                    [("xb", 85)])
    tests += verify("x at xbuv", 107, dict(a=85, b=148, u=112, v=112),
                    [("ab", 63), ("buv", 44)])
    tests += verify("b with common pair", 148, dict(a=85, x=107, c=126, d=126),
                    [("ax", 64), ("cd", 84)])
    for t in ("duv", "uvw"):
        w = dict(b=148, d=126, x=107, a=85)
        for v in t:
            w.setdefault(v, 112)
        tests += verify("c with " + t, 126, w,
                        [("bd", 72), ("xab", 36), (t, 18)])
    print("PASS six local allocations, admissible subsets", tests)


if __name__ == "__main__":
    main()
