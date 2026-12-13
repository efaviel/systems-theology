"""Exact error table for the three-level sensor. Python 3.10+, standard library.

Run python -B sensor.py. The first calculation groups words by symbol counts.
The cross-check applies each of the three binary encoders to every ordered word.
No sampling, fitted data, or floating-point comparisons enter the proof.
"""
from fractions import Fraction
from itertools import product
from math import comb, prod

P, Q = (7, 9, 16), (28, 2, 2)
R = [Fraction(p, q) for p, q in zip(P, Q)]


def pooled_error(p, q, n):
    """Equal prior Bayes error for arbitrary nonnegative integer counts."""
    if len(p) != len(q) or min((*p, *q)) < 0 or min(sum(p), sum(q)) <= 0:
        raise ValueError("Supply two count vectors with common support labels and positive totals")

    def overlap(i, left, a, b):
        if i == len(p)-1:
            return min(a*p[i]**left, b*q[i]**left)
        return sum(comb(left, k)*overlap(i+1, left-k, a*p[i]**k, b*q[i]**k)
                   for k in range(left+1))

    # Scale both rows to the common total sum(p) * sum(q).
    return Fraction(overlap(0, n, sum(q)**n, sum(p)**n), 2*(sum(p)*sum(q))**n)


def exhaustive(n):
    """Pool every ordered raw word at each deterministic nonconstant one-bit map."""
    cells = [{} for _ in P]
    full = 0
    for w in product(range(3), repeat=n):
        a, b = prod(P[i] for i in w), prod(Q[i] for i in w)
        full += min(a, b)
        for i, groups in enumerate(cells):
            key = tuple(symbol == i for symbol in w)
            mass = groups.setdefault(key, [0, 0])
            mass[0] += a
            mass[1] += b
    den = 2*sum(P)**n
    return [Fraction(full, den)] + [Fraction(sum(min(mass) for mass in groups.values()), den)
                                    for groups in cells]


def binary(row, i):
    return row[i], sum(row)-row[i]


def main():
    print("n  full error (%)  best bit (%)  minimum messages")
    for n in (7, 8, 9):
        full = pooled_error(P, Q, n)
        bits = [pooled_error(binary(P, i), binary(Q, i), n) for i in range(3)]
        if [full, *bits] != exhaustive(n) or min(bits) != bits[0]:
            raise ArithmeticError("independent error calculations disagree")
        if (full == min(bits)) != (n == 8):
            raise ArithmeticError("unexpected lossless horizon")
        if any((R[0]**(n-k)*R[1]**k < 1 < R[0]**(n-k)*R[2]**k)
               for k in range(n+1)) != (full < bits[0]):
            raise ArithmeticError("likelihood endpoint test failed")
        print(f"{n}  {100*float(full):.6f}        {100*float(min(bits)):.6f}          "
              f"{2 if min(bits) == full else 3}")
    # If every individual ratio moves by at most a multiplicative factor
    # rho, the product moves by at most rho^8. Both bounds are inclusive.
    lower = R[0]**4 * R[1]**4
    upper = R[0]**5 * R[2]**3
    if not (upper == Fraction(1, 2) and lower == Fraction(9, 8)**4 and lower < 1/upper):
        raise ArithmeticError("margin calculation failed")
    print("Allowed multiplicative factor per ratio up to sqrt(9/8).")


if __name__ == "__main__":
    main()
