"""Two exact corrections replace the finite median dynamic program.

Use the notation of Core/Kemeny.tex and run with
    python -I -B KContinuum/MedianTwoGaps.py

At packed volume T(R)+U, the proof of packed_four_fifths discards the
nonnegative slack gapCorrection - charge for each earlier zero. Recover
the first slack at r=q, p=T(R-q), y=Q. For the second zero its rank r
determines p=T(R-r)+q-r and y=Q+1. The remaining G-2 ranks are at least
K. Thus its slack is at least the value at S=T(R)+q+r+(G-2)K, since
correctionSlope is positive and charge is independent of S. Take the
minimum over the possible ranks. All later gaps retain their old bound.

The original lower bound B on qQ times the slope of Y-X used
P*=T(R-K) and discarded all prefix mass terms from correctionSlope.
Restore the exact P*=T(R-K)+U-GK and the first mass T(R-q). Both
improvements are nonnegative. The resulting slope is affine increasing
in U, hence multiplying it by max(d0-U,0) gives a concave quadratic
below d0 and zero above. The first slack and the other terms are affine
in U. The endpoints and the kink therefore suffice, even for real U.

This is an external finite check using rational arithmetic. The Lean
proofs for the local charge and slope are in KContinuum/ChargeBound.lean,
KContinuum/PackedBound.lean and KLocal/Median.lean.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt


def tri(n):
    return n * (n + 1) // 2


def zterm(S, P, r, y):
    return F(2 * (P * S - (P - tri(r)) ** 2), r * y * (y + 1))


def slack(S, j, P, r, y, Q, q, H, K):
    corr = (zterm(S - j, P, r - 1, y - 1) - zterm(S, P, r, y)
            + F(2 * j * (S - P + 2 * tri(r)), r * y * (y + 1)))
    M = tri(y - r - 1) - P
    charge = (F(Q * H, 2 * y * (y + 1))
              + F((2 * y + 2 + K) * (y - r), y * (y + 1))
              - F(2 * (y + K + 1) * M, y * (y - 1) * (y + 1))
              + F(4 * j * H * r, 5 * q * y * (y + 1)))
    return F(q * Q, j) * (corr - charge)


def certify(R, q, G, K, d0, lo, hi):
    Q = R + 1
    H = Q + G
    j = H - K
    A = F(R - q + 2, R + 2)
    B = (F(2 * G, H)
         + F(q * Q * (R - K) * (R - K + 1), (K - 1) * H * (H - 1) * j) - A)
    if B <= 0:
        raise ArithmeticError(("slope", R, q, G, B))
    base = -F(q * K * Q, H * (H - 1)) - F(q * (R + q + 2), R + 2)
    c = F(4, 5) - A
    points = {lo, hi, min(hi, max(lo, d0))}
    if min(base + c * u + B * max(d0 - u, 0) for u in points) > 0:
        return 0

    def first(u):
        P = tri(R - q)
        gain = slack(tri(R) + u, j, P, q, Q, Q, q, H, K)
        slope = B + F(2 * q * Q, j) * (
            F(u - G * K, (K - 1) * H * (H - 1))
            + P * (F(1, (q - 1) * (Q - 1) * Q) - F(1, q * Q * (Q + 1))))
        return base + c * u + gain + slope * max(d0 - u, 0)

    lower = min(map(first, points))
    if lower > 0:
        return 1
    if G < 2:
        raise ArithmeticError(("first gap", R, q, G, lower))
    gain = min(slack(tri(R) + q + r + K * (G - 2), j, tri(R - r) + q - r,
                     r, Q + 1, Q, q, H, K) for r in range(K, q + 1))
    if lower + gain <= 0:
        raise ArithmeticError(("second gap", R, q, G, lower + gain))
    return 2


def main():
    counts = Counter()
    trials = 0
    for R in range(10, 66):
        d0 = isqrt(R ** 3 // 4) + 1
        dmax = tri(R) - 1
        for q in range((R + 2) // 3, R):
            K = q // 2 + 1
            for G in range(1, 2 + (dmax - q) // K):
                lo, hi = q + K * (G - 1), min(q * G, dmax)
                level = certify(R, q, G, K, d0, lo, hi)
                counts[level] += 1
                if level == 2:
                    trials += q - K + 1
    print("PASS", sum(counts.values()), "triples,", counts[0], "original,",
          counts[1], "first,", counts[2], "second,", trials, "second ranks")


if __name__ == "__main__":
    main()
