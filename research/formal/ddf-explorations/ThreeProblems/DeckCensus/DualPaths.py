"""Replay the dual path appendix using only the Python standard library.

The verification enumerates all induced cards through order k+1. It uses
the full strict relation, including transitive edges crossing a deletion.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb


def alternating(r):
    return ("DU" * r)[:r]


def closure(word):
    n = len(word) + 1
    future = [0] * n
    for i, letter in enumerate(word):
        if letter == "U":
            future[i] |= 1 << (i + 1)
        else:
            future[i + 1] |= 1 << i
    for i in range(n):
        for j in range(n):
            if future[j] & (1 << i):
                future[j] |= future[i]
    return future


def transpose(future):
    return [sum(((row >> i) & 1) << j for j, row in enumerate(future))
            for i in range(len(future))]


@cache
def canonical(word):
    # The two ways to traverse a Hasse path read opposite orientations.
    return min(word, word[::-1].translate(str.maketrans("DU", "UD")))


def comparisons(future):
    n = len(future)
    return [["U" if future[i] & (1 << j) else
             "D" if future[j] & (1 << i) else ""
             for j in range(n)] for i in range(n)]


def card(matrix, selected):
    # Between consecutive selected vertices, a comparison is a cover.
    # An incomparable consecutive pair separates distinct components
    # since any longer monotone interval would include this pair.
    if not selected:
        return ()
    components, word = [], ""
    for i, j in zip(selected, selected[1:]):
        step = matrix[i][j]
        if step:
            word += step
        else:
            components.append(canonical(word))
            word = ""
    components.append(canonical(word))
    return tuple(sorted(components))


def deck(matrix, j):
    return Counter(card(matrix, c) for c in combinations(range(len(matrix)), j))


def run(k):
    word = alternating(k - 3) + "UU" + alternating(k - 1)
    n = 2 * k - 1
    p, q = closure(word), closure(word[::-1])
    assert len(p) == n
    # Duality by reversing the vertex labels.
    assert all(((p[i] >> j) & 1) == ((q[n - 1 - j] >> (n - 1 - i)) & 1)
               for i in range(n) for j in range(n))
    assert canonical(word) != canonical(word[::-1])
    degree = Counter((x.bit_count(), y.bit_count()) for x, y in zip(p, transpose(p)))
    assert degree == Counter((x.bit_count(), y.bit_count()) for x, y in zip(q, transpose(q)))
    x, y = comparisons(p), comparisons(q)
    for j in range(k + 1):
        a, b = deck(x, j), deck(y, j)
        assert a.total() == comb(n, j) and a == b, (k, j)
    a, b = deck(x, k + 1), deck(y, k + 1)
    special = (canonical("UU" + alternating(k - 2)),)
    assert (a[special], b[special]) == (1, 0)
    print(f"PASS k={k}, m={n}, k-card count={comb(n, k)}, "
          f"separating (k+1)-card counts={(a[special], b[special])}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run this check.")
    for size in (4, 6, 8, 10):
        run(size)
