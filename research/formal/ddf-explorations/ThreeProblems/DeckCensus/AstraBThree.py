"""Exhaustive order-13 search for height at least three and at most three
joint degree colors. This is a bounded subclass check, separate from samples.
"""

from collections import Counter, defaultdict
from itertools import combinations
from AstraBChecks import blocks, card_score, iso, pair_sum, profile


def profiles():
    for x in range(1, 12):
        for y in range(1, 13 - x):
            z = 13 - x - y
            for b in range(1, x + 1):
                for c in range(1, z + 1):
                    for t in range(b * c, x * z + 1):
                        a, r = divmod(y * b + t, x)
                        d, s = divmod(y * c + t, z)
                        if r or s or a < c + 1 or d < b + 1 or a > y + z or d > x + y:
                            continue
                        if (x, y, z, b, c, a, d) <= (z, y, x, c, b, d, a):
                            yield x, y, z, b, c, a, d, t


def profile_spec(case):
    x, y, z, b, c, a, d, t = case
    lo, mid, hi = (0, a), (b, c), (d, 0)
    return ([lo] * x + [mid] * y + [hi] * z,
            Counter({(lo, mid): y*b, (mid, hi): y*c, (lo, hi): t}))


def generate(case, stats):
    """Visit all compatible rows with a bitset index on the row options."""
    x, y, z, b, c, a, d, _ = case
    n = x + y + z
    down, up = [0] * n, [0] * n
    need = [a] * x + [c] * y
    choices = {}
    for stop, size in ((x, b), (x+y, d)):
        rows = sorted((sum(1 << t for t in v), v) for v in combinations(range(stop), size))
        contains = [0] * stop
        for j, (_, vertices) in enumerate(rows):
            for t in vertices:
                contains[t] |= 1 << j
        choices[stop] = rows, contains

    def extend(i, first):
        stats["nodes"] += 1
        if i == n:
            assert not any(need)
            yield tuple(zip(down, up))
            return
        stop = x if i < x+y else x+y
        rows, contains = choices[stop]
        possible = (1 << len(rows)) - (1 << first)
        for h in range(stop):
            if need[h] < 0 or need[h] > n - i:
                return
            if need[h] == n - i:
                possible &= contains[h]
            if need[h] == 0 or (stop == x and need[h] <= c):
                possible &= ~contains[h]
            if h != 0 and h != x and down[h] == down[h-1] and up[h] == up[h-1]:
                possible &= ~(contains[h] & ~contains[h-1])
            if h >= x:
                # Choosing a middle point forces all its predecessors.
                for t in range(x):
                    if down[h] >> t & 1:
                        possible &= ~(contains[h] & ~contains[t])
        while possible:
            bit = possible & -possible
            possible -= bit
            j = bit.bit_length() - 1
            mask, vertices = rows[j]
            down[i] = mask
            for h in vertices:
                up[h] |= 1 << i
                need[h] -= 1
            yield from extend(i+1, 0 if i+1 == x+y else j)
            for h in vertices:
                up[h] ^= 1 << i
                need[h] += 1

    yield from extend(x, 0)


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    stats = Counter()
    for case in profiles():
        colors, counts = profile_spec(case)
        by_value = defaultdict(list)
        stats["profiles"] += 1
        for p in generate(case, stats):
            assert profile(p) == colors and blocks(p) == counts
            stats["records"] += 1
            reps = by_value[pair_sum(p)]
            if not any(iso(p, q) for q in reps):
                reps.append(p)
                stats["types"] += 1
        if by_value:
            stats["realized"] += 1
        for group in by_value.values():
            if len(group) <= 1:
                continue
            stats["tied_groups"] += 1
            cards = [card_score(p) for p in group]
            for i, j in combinations(range(len(group)), 2):
                stats["candidate_pairs"] += 1
                if cards[i] == cards[j]:
                    raise AssertionError(("unresolved", case, group[i], group[j]))
    print("PASS up to simultaneous reversal", dict(stats))


if __name__ == "__main__":
    run()
