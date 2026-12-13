"""Exact pair-link profiles. The proof is in SingletonReduction.txt."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def degree_profile(edges):
    degree = Counter(x for edge in edges for x in edge)
    if not edges or max(degree.values()) > 6:
        return None
    return tuple(sorted(Counter(tuple(sorted((degree[u], degree[v])))
                                for u, v in edges).items()))


def possible_profiles():
    result = set()
    # An integral cover of size at most two.
    for a, b, common, joined in product(range(7), range(7), range(7), range(2)):
        edges = [(0, 1)] if joined else []
        edges.extend((0, 2 + i) for i in range(a))
        edges.extend((1, 2 + a + i) for i in range(b))
        for i in range(common):
            v = 2 + a + b + i
            edges.extend([(0, v), (1, v)])
        result.add(degree_profile(edges))
    # One unit-weight vertex and three half-weight vertices forming a triangle.
    for links, outside in product(range(8), range(7)):
        edges = [(1, 2), (1, 3), (2, 3)]
        edges.extend((0, j + 1) for j in range(3) if (links >> j) & 1)
        edges.extend((0, 4 + j) for j in range(outside))
        result.add(degree_profile(edges))
    # At most five half-weight vertices; all remaining vertices are isolated.
    pairs = list(combinations(range(5), 2))
    for mask in range(1, 1 << len(pairs)):
        result.add(degree_profile([e for i, e in enumerate(pairs) if (mask >> i) & 1]))
    result.discard(None)
    return result


def nonnegative_solution(columns, target):
    """Enumerate supports of independent columns with a nonnegative solution."""
    for size in range(1, min(len(columns), len(target)) + 1):
        for chosen in combinations(columns, size):
            rows = [[Fraction(col[i]) for col in chosen] + [Fraction(target[i])]
                    for i in range(len(target))]
            for k in range(size):
                pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
                if pivot is None:
                    break
                rows[k], rows[pivot] = rows[pivot], rows[k]
                divisor = rows[k][k]
                rows[k] = [a / divisor for a in rows[k]]
                for i, row in enumerate(rows):
                    if i != k:
                        multiple = row[k]
                        rows[i] = [a - multiple * b for a, b in zip(row, rows[k])]
            else:
                if any(row[-1] for row in rows[size:]):
                    continue
                solution = [row[-1] for row in rows[:size]]
                if all(a >= 0 for a in solution):
                    assert all(sum(a * col[i] for a, col in zip(solution, chosen)) == val
                               for i, val in enumerate(target))
                    return True
    return False


def consistent(profile):
    target = dict(profile)
    labels = sorted({v for e in target for v in e})
    columns = []
    for block in combinations_with_replacement(labels, 4):
        counts = Counter(combinations(block, 2))
        if all(e in target for e in counts):
            columns.append([counts[e] for e in target])
    return nonnegative_solution(columns, list(target.values()))


def main():
    profiles = possible_profiles()
    passed = sorted((sum(val for _, val in p), p) for p in profiles if consistent(p))
    assert len(profiles) == 155
    assert Counter(m for m, _ in passed) == {1:1, 2:1, 3:1, 4:3, 5:2, 6:3, 7:1, 8:1, 10:1}
    assert [(m, p) for m, p in passed if m >= 7] == [
        (7, (((2, 3), 2), ((3, 3), 5))),
        (8, (((3, 3), 4), ((3, 4), 4))),
        (10, (((4, 4), 10),)),
    ]
    print("Exact profiles before and after block consistency:", len(profiles), len(passed))
    for m, p in passed:
        print(m, p)


if __name__ == "__main__":
    main()
