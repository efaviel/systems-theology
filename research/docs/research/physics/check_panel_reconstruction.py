"""Exact rational checks for the examples in panel-reconstruction.md.

An effect (w,x,y,z) means wI + xX + yY + zZ. This is an independent
matrix check, including positivity, normalization, rank, tomography and
all one-reader deletions. Python 3.10+ needs no third-party packages.
"""
from fractions import Fraction as F
from itertools import product
from math import comb


ZERO = (F(0),) * 4
ONE = (F(1), F(0), F(0), F(0))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(t, a):
    return tuple(t * x for x in a)


def total(rows):
    result = ZERO
    for row in rows:
        result = add(result, row)
    return result


def rank(effect):
    w, x, y, z = effect
    assert all(isinstance(t, F) for t in effect)
    det = w*w - x*x - y*y - z*z
    assert w >= 0 and det >= 0
    return int(w > 0) + int(det > 0)


def span(rows):
    """Dimension over the reals of the span of the four Pauli columns."""
    basis = {}
    for row in rows:
        for i, pivot in sorted(basis.items()):
            row = add(row, scale(-row[i], pivot))
        for i, x in enumerate(row):
            if x:
                basis[i] = scale(1 / x, row)
                break
    return len(basis)


def check(table, size, dimension):
    assert total(table.values()) == ONE
    assert sum(rank(e) for e in table.values()) == size
    assert span(table.values()) == dimension


def proper_agreement(m, table, other):
    """Equal effects for all patterns with any one bit omitted suffice."""
    assert table != other
    for w in range(1 << m):
        for j in range(m):
            bit = 1 << j
            if not w & bit:
                assert add(table[w], table[w | bit]) == add(other[w], other[w | bit])


def parity(w):
    return (-1) ** w.bit_count()


def hidden(m, direction):
    # Rank-one when direction is +1 or -1. The missing Y component is
    # zero when direction = 0, so the detector then has a blind direction.
    return {
        w: scale(F(1, 1 << m),
                 (1, F(2 * (-1)**(w & 1), 3), F(direction * parity(w), 3),
                  F(2 * (-1)**((w >> 1) & 1), 3)))
        for w in range(1 << m)
    }


def split_seed(m, seed, side):
    """Divide one base effect among words of the prescribed parity."""
    size = 1 << m
    piece = scale(F(2, size), seed[0])
    table = {w: piece if parity(w) == side else ZERO for w in range(size)}
    odds = [w for w in range(size) if parity(w) < 0]
    assert len(odds) >= len(seed) - 1
    for w, e in zip(odds, seed[1:]):
        table[w] = add(table[w], e)
    return table


def pole_probs(table, sign):
    return {w: e[0] + sign * e[2] for w, e in table.items()}


def check_poles(m, table):
    plus, minus = (pole_probs(table, sign) for sign in (1, -1))
    assert plus != minus
    for law in (plus, minus):
        assert sum(law.values()) == 1 and min(law.values()) > 0
    for w in plus:
        for j in range(m):
            z = w ^ (1 << j)
            assert plus[w] + plus[z] == minus[w] + minus[z]
    mean = sum(parity(w) * p for w, p in plus.items())
    assert mean == F(1, 3)


def check_incidence():
    # Bits are membership in the three named events. Multiple entries
    # for the same cause are impossible here because words are distinct.
    star = (1, 2, 4, 7)
    triangle = (0, 3, 5, 6)
    def count(model, mask):
        return sum(w & mask == mask for w in model)
    for mask in range(7):
        assert count(star, mask) == count(triangle, mask)
    assert (count(star, 7), count(triangle, 7)) == (1, 0)
    table = hidden(3, 1)
    for sign, even_weight in ((1, F(2, 3)), (-1, F(1, 3))):
        probs = pole_probs(table, sign)
        for w in probs:
            assert probs[w] == (even_weight if w in triangle else 1 - even_weight) / 4


def check_hidden_profile_count():
    # All nonnegative integer allocations that could give a counterexample
    # to the qubit counting step with at most L+2 units of rank.
    # Each pair consists of the cost and number of non-P words in a cell.
    cases = 0
    for j in (1, 2):
        for charged in range(j + 1):
            for costs in product(range(1, 5), repeat=j):
                if sum(costs) > 2 + charged:
                    continue
                if any(c < 2 for c in costs[:charged]):
                    continue
                for sizes in product(*(range(1, c + 1) for c in costs)):
                    if sum(sizes) < 3:
                        continue
                    cases += 1
                    # Equality forces only rank-one non-P words in that cell.
                    assert any(costs[i] == sizes[i] and (sizes[i]-1)+(j-1) <= 2
                               for i in range(charged))
    return cases


def majority_error(n):
    """Error for two fixed opposite poles with fresh, independent preparations."""
    assert n > 0 and n % 2 == 1
    return sum(F(comb(n, j) * 2**j, 3**n) for j in range(n//2 + 1))


def main():
    projectors = [(F(1, 2), F(0), F(0), F(s, 2)) for s in (1, -1)]
    frame = list(hidden(2, 1).values())
    for m in range(2, 9):
        n = 1 << m
        plus, minus, flat = (hidden(m, t) for t in (1, -1, 0))
        check(plus, n, 4)
        check(minus, n, 4)
        check(flat, 2*n, 3)
        proper_agreement(m, plus, minus)
        proper_agreement(m, plus, flat)
        check_poles(m, plus)
        for base in (projectors, frame) if m >= 3 else (projectors,):
            a, b = (split_seed(m, base, side) for side in (1, -1))
            for table in (a, b):
                check(table, n//2 + len(base)-1, len(base))
            proper_agreement(m, a, b)
        print(f"{m} readers, {n} words passed")
    check_incidence()
    assert all(majority_error(n) > F(1, 20) for n in range(1, 23, 2))
    assert majority_error(23) < F(1, 20)
    print(f"Parity majority error at n=23 is {float(majority_error(23)):.6%}")
    cases = check_hidden_profile_count()
    assert cases > 0
    print(f"Star and triangle match both pole laws. Checked {cases} exceptional-cell allocations.")


if __name__ == "__main__":
    main()
