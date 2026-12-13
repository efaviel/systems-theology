"""Finite supplement for the median deletion versus first insertion.

Cross-references under ThreeProblems: KLocal/Median.lean (pairTest,
pair_affine, slope_sum_lower) and KContinuum/MedianAscent.lean
(packed_four_fifths). No data files, floating point, or external packages.
Run with python -I -B Core/FiniteMedian.py. See Kemeny.tex for the proof.
"""
from fractions import Fraction as F
from math import isqrt

Z = 1 << 23


def tri(n):
    return n * (n + 1) // 2


def coarse(R, q, K, G, lo, hi, d0):
    """Check the minimum of a piecewise affine lower bound on q*Q*pairTest."""
    Q = R + 1
    H = Q + G
    j = H - K
    A = F(Q + 1 - q, Q + 1)
    B = F(2 * G, H) + F(q * Q * (R - K) * (R - K + 1),
                        (K - 1) * H * (H - 1) * j) - A
    if B <= 0:
        raise ArithmeticError(("slope", R, q, G, B))
    base = -F(q * K * Q, H * (H - 1)) - F(q * (R + q + 2), R + 2)
    c = F(4, 5) - A

    def lower(u):
        return base + c * u + B * max(d0 - u, 0)

    return all(lower(u) > 0 for u in (lo, hi, min(hi, max(lo, d0))))


def zterm(S, P, r, y, sign=1):
    """Floor of sign * Z * zeroTerm. All denominator factors are positive."""
    return (sign * 2 * Z * (P * S - (P - tri(r)) ** 2)) // (r * y * (y + 1))


def cost(S, j, P, r, y):
    """A lower bound for Z * gapCorrection with separate directed roundings."""
    return (zterm(S - j, P, r - 1, y - 1)
            + zterm(S, P, r, y, -1)
            + (2 * Z * j * (S - P + 2 * tri(r))) // (r * y * (y + 1)))


def dp(R, q, K, G, a, b):
    """Bound Z*j*pairTest for d*=max(d0,U) in [a,b]. Evaluate at D=a.

    A state records the last rank and running sum. For fixed old sum w,
    all last ranks >= r allow the same next step at r, with identical
    prefix mass and cost. Maintain their minimum while scanning down.
    """
    Q = R + 1
    H = Q + G
    j = H - K
    S = tri(R) + a
    states = {q: {q: cost(S, j, tri(R - q), q, Q)}}
    for g in range(1, G):
        next_states = {}
        best = {}
        for r in range(q, K - 1, -1):
            for w, value in states.get(r, {}).items():
                if w not in best or value < best[w]:
                    best[w] = value
            row = {}
            for w, value in best.items():
                # Even the smallest possible continuation would exceed b.
                if w + r + (G - g - 1) * K > b:
                    continue
                P = tri(R - r) + w - g * r
                row[w + r] = value + cost(S, j, P, r, Q + g)
            next_states[r] = row
        states = next_states
    # Floor the negative term as written, also when the division is exact.
    constant = (Z * (Q - 3 * j)) // 2
    constant += (-Z * j * (q * (R + q + 2) + a * (R - q + 2))) // (q * Q * (Q + 1))
    return min(constant + zterm(S - j, tri(R - K) + u - G * K, K - 1, H - 1) + v
               for row in states.values() for u, v in row.items())


def certify(R, q, K, G, a, b):
    score = dp(R, q, K, G, a, b)
    if score > 0:
        return 1, score
    if a == b:
        raise ArithmeticError(("unresolved", R, q, G, a, score))
    mid = (a + b) // 2
    n1, s1 = certify(R, q, K, G, a, mid)
    n2, s2 = certify(R, q, K, G, mid + 1, b)
    return 1 + n1 + n2, min(s1, s2)


def main():
    fast = slow = calls = 0
    weakest = None
    for R in range(10, 66):
        d0 = isqrt(R**3 // 4) + 1
        dmax = tri(R) - 1
        for q in range((R + 2) // 3, R):
            K = q - (q - 1) // 2
            # G gaps contribute at least q+(G-1)K to the excess.
            for G in range(1, 2 + (dmax - q) // K):
                lo, hi = q + K * (G - 1), min(q * G, dmax)
                if coarse(R, q, K, G, lo, hi, d0):
                    fast += 1
                    continue
                slow += 1
                steps, score = certify(R, q, K, G, max(d0, lo), max(d0, hi))
                calls += steps
                record = (score, R, q, G)
                if weakest is None or record < weakest:
                    weakest = record
    print("PASS 10 <= R <= 65, R <= 3q, R^3 < 4D^2, D < T(R)")
    print("triples", fast + slow, "coarse", fast, "DP", slow, "intervals tested", calls)
    print("smallest accepted DP lower bound (units of 2^-23), R, q, G", weakest)


if __name__ == "__main__":
    main()
