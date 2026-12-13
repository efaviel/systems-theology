"""Independent finite checks of PendantLower.tex using undirected graph cards."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product


def edge(rows, x, y):
    rows[x] |= 1 << y
    rows[y] |= 1 << x


def arms(cycles, layout):
    h = sum(cycles)
    rows = [0] * (h + sum(length for _, length in layout))
    start = 0
    for cycle in cycles:
        for i in range(cycle):
            edge(rows, start + i, start + (i + 1) % cycle)
        start += cycle
    nxt = h
    for root, length in layout:
        for _ in range(length):
            edge(rows, root, nxt)
            root, nxt = nxt, nxt + 1
    return tuple(rows)


def induced(rows, subset):
    return tuple(
        sum(((rows[x] >> y) & 1) << j for j, y in enumerate(subset))
        for x in subset
    )


@cache
def canonical(rows, tags=()):
    """Exact code after partition refinement and within-cell permutations."""
    colors = [(tags[i] if tags else 0, row.bit_count()) for i, row in enumerate(rows)]
    while True:
        keys = [
            (colors[i], tuple(sorted(colors[j] for j in range(len(rows)) if row >> j & 1)))
            for i, row in enumerate(rows)
        ]
        rank = {key: pos for pos, key in enumerate(sorted(set(keys)))}
        nxt = [rank[key] for key in keys]
        if len(set(colors)) == len(rank):
            break
        colors = nxt
    cells = defaultdict(list)
    for i, c in enumerate(nxt):
        cells[c].append(i)
    best = None
    for parts in product(*(permutations(cells[c]) for c in sorted(cells))):
        order = [x for part in parts for x in part]
        code = (tuple(tags[x] for x in order) if tags else (), induced(rows, order))
        if best is None or code < best:
            best = code
    return best


def deck(rows, k, tags=()):
    return Counter(
        canonical(induced(rows, subset), tuple(tags[x] for x in subset) if tags else ())
        for subset in combinations(range(len(rows)), k)
    )


def exhaustive_extensions(cycles, layout, k):
    """Enumerate every labeled extension of a single fixed k-card of the target."""
    target = arms(cycles, layout)
    n = len(target)
    degrees = sorted(row.bit_count() for row in target)
    lengths = [length for _, length in layout]
    s = k - sum(cycles)
    assert s >= 4 and sum(lengths) < 2 * s and s >= sum(lengths) - max(lengths) + len(lengths)
    # All moments of the degree histogram through max(degree)+1 are given by stars.
    assert degrees[-1] + 2 <= k
    card = induced(target, range(k))
    available = [(i, j) for j in range(k, n) for i in range(j)]
    edges_needed = (sum(degrees) - sum(row.bit_count() for row in card)) // 2
    expected = deck(target, k)
    target_code = canonical(target)
    tested = matching = 0
    for chosen in combinations(available, edges_needed):
        rows = list(card) + [0] * (n - k)
        for i, j in chosen:
            edge(rows, i, j)
        if sorted(row.bit_count() for row in rows) != degrees:
            continue
        tested += 1
        rows = tuple(rows)
        if deck(rows, k) == expected:
            matching += 1
            assert canonical(rows) == target_code
    assert matching
    return tested, matching


def components(n, kinds):
    """Multisets of rooted, unattached, doubly attached and cyclic components."""
    allowed = [
        (kind, length)
        for length in range(1, n + 1)
        for kind, minimum in kinds
        if length >= minimum
    ]

    def generate(remaining, start):
        if not remaining:
            yield ()
        for j in range(start, len(allowed)):
            kind, length = allowed[j]
            if length > remaining:
                break
            for tail in generate(remaining - length, j):
                yield ((kind, length),) + tail

    return generate(n, 0)


def topology_signature(parts, s):
    roots = tuple(length for tag, length in parts if tag == "R")
    loose = tuple(length for tag, length in parts if tag == "P")
    bridges = tuple(length for tag, length in parts if tag == "B")
    cycles = tuple(length for tag, length in parts if tag == "C")
    return (
        len(roots) + 2 * len(bridges),
        len(roots) + 2 * len(loose),
        tuple(length for length in loose if length <= s - 2),
        tuple(length for length in bridges if length <= s),
        tuple(length for length in cycles if length <= s),
        tuple(
            sum(length >= j for length in roots) + 2 * sum(length > j for length in bridges)
            for j in range(1, s + 1)
        ),
    )


def check_topology():
    matches = total = 0
    all_kinds = (("R", 1), ("P", 2), ("B", 2), ("C", 3))
    for n in range(4, 15):
        ordinary = list(components(n, (("R", 1),)))
        for s in range(max(4, n // 2 + 1), min(n + 1, n // 2 + 4)):
            expected = {topology_signature(parts, s): parts for parts in ordinary}
            assert len(expected) == len(ordinary)
            for parts in components(n, all_kinds):
                total += 1
                key = topology_signature(parts, s)
                if key in expected:
                    matches += 1
                    assert parts == expected[key]
    return total, matches


def check_independent_flips():
    rows = arms((4, 4), ((0, 1), (1, 3), (4, 1), (5, 5)))
    tags = {}
    components = {}
    for i in range(len(rows)):
        if i in tags:
            continue
        tags[i] = 0
        stack = [i]
        while stack:
            x = stack.pop()
            components[x] = i
            for j in range(len(rows)):
                if rows[x] >> j & 1:
                    if j not in tags:
                        tags[j] = 1 - tags[x]
                        stack.append(j)
                    assert tags[j] != tags[x]
    first = tuple(tags[x] for x in range(len(rows)))
    second = tuple(c ^ (components[x] == 4) for x, c in enumerate(first))
    assert sorted((c, row.bit_count()) for c, row in zip(first, rows)) == sorted(
        (c, row.bit_count()) for c, row in zip(second, rows)
    )
    assert canonical(rows, first) != canonical(rows, second)
    assert canonical(rows, first) != canonical(rows, tuple(1 - c for c in second))
    assert deck(rows, 17, first) != deck(rows, 17, second)


if __name__ == "__main__":
    cases = [
        ((3,), ((0, 4), (1, 1)), 7),
        ((3,), ((0, 3), (1, 2)), 7),
        ((3,), ((0, 5), (0, 1)), 7),
        ((4,), ((0, 4), (1, 1), (3, 1)), 9),
        ((4,), ((0, 4), (0, 1), (2, 1)), 9),
        ((4, 4), ((0, 4), (4, 1)), 12),
    ]
    for core, layout, k in cases:
        tested, mates = exhaustive_extensions(core, layout, k)
        print(f"core={core}, arms={layout}, k={k}: {tested} degree matches, {mates} deck matches, all isomorphic")
    total, matches = check_topology()
    print(f"{total} outside topologies and card sizes, {matches} matched pendant configurations")
    check_independent_flips()
    print("separated independent orientation reversal on two four-cycle cores at k=17")
