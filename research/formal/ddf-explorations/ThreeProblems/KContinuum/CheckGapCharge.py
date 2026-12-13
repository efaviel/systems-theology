"""Supplementary checks of two rates in the packed-gap argument.

Use native Python with SymPy. No floating point, enumeration of graph sizes,
or external solver is used. The stronger constant rate 4/5 used for the
large-rank theorem is proved directly in Lean by GapPolynomial.lean and
GapEven.lean. Neither of the two checks below is required for that proof.

Let R be the count of ones after the initial zero. Write q for the count
after the first one-run and Q = R+1. The chosen one is at position H-K
with K remaining, where 2K-q is either 1 or 2. An earlier zero is at y-r
with r remaining, and P is the sum of the earlier one positions. Put
c = y-Q and e = H-y-1. The c earlier zeros have ranks between r and q,
so P is between T(Q-r-1) and T(Q-r-1) + c(q-r). The e later zeros
before the chosen one have rank at least K. Hence the sum S of all one
positions is at least P+r(y-r)+T(r)+K e. The gap correction is increasing
in S, since its slope is

    2P [1/((r-1)(y-1)y) - 1/(r y(y+1))] + 2(H-K)/(r y(y+1)).

It therefore suffices to check the lower endpoint for S. The resulting
numerator is affine in P, so both P endpoints suffice. Two ranges are
checked. For R <= 3q the gain coefficient is 1/16 as in MedianGain.lean.
For R <= 4q the same calculation works with coefficient zero.
"""

from functools import lru_cache

import sympy as sp

P, Q, y, r, q, K, e = sp.symbols("P Q y r q K e")
x, w, c, u = sp.symbols("x w c u")
variables = (x, w, c, u, e)


def tri(t):
    return t * (t + 1) / 2


def zero_term(S, rank, coord):
    return 2 * (P * S - (P - tri(rank)) ** 2) / (rank * coord * (coord + 1))


def numerator(delta):
    H = y + 1 + e
    j = H - K
    z = y - r
    S = P + r * z + tri(r) + K * e
    gain = (
        zero_term(S - j, r - 1, y - 1)
        - zero_term(S, r, y)
        + 2 * j * (S - P + 2 * tri(r)) / (r * y * (y + 1))
    )
    missing = tri(z - 1) - P
    rate = j * ((Q - q + 1) / (Q + 1) + delta) / (q * Q)
    charge = (
        Q * H / (2 * y * (y + 1))
        + (2 * y + 2 + K) * z / (y * (y + 1))
        - 2 * (y + K + 1) * missing / (y * (y - 1) * (y + 1))
        + rate * Q * H * r / (y * (y + 1))
    )
    expr = sp.cancel((gain - charge) * y * (y + 1))
    num, den = expr.as_numer_denom()
    scale = sp.cancel(den / (q * r * (Q + 1) * (r - 1) * (y - 1)))
    if not (scale.is_Rational and scale > 0):
        raise ArithmeticError("Unexpected sign or factors in denominator")
    poly = sp.Poly(num, P, Q, y, r, q, K, e, domain=sp.ZZ)
    if poly.degree(P) != 1:
        raise ArithmeticError("The interpolation in P requires affinity")
    return poly


def check(poly, top, parity, endpoint):
    """Substitute x = r-K, w = q-r, c = y-Q, e = H-y-1.

    To range Q between q+2 and top*q+1 use a weighted average with
    weights 1 and u. Clearing (1+u)^degree gives the full homogeneous
    coefficient list with the first interpolation weight set to one.
    Its leading coefficient covers the endpoint with first weight zero.
    """
    def p(expr):
        return sp.Poly(expr, *variables, domain=sp.ZZ)

    rank = p(2 * x + w + parity)
    target = p(x + w + parity)
    count = p(2 * x + 2 * w + parity)
    scale = p(1 + u)
    start = count + 2 + (top * count + 1) * p(u)
    coord = start + p(c) * scale
    # Twice the endpoint for P, homogenized to degree two.
    pref = (start - rank * scale) * (start - (rank + 1) * scale)
    pref += p(2 * endpoint * c * w) * scale**2
    values = (pref, start, coord, rank, count, target, p(e), scale)
    terms = poly.terms()
    degree = max(2 * i[0] + i[1] + i[2] for i, _ in terms)

    @lru_cache(None)
    def power(i, n):
        return values[i] ** n

    total = p(0)
    for indices, coeff in terms:
        a, b, d, *_ = indices
        # Multiply the complete numerator by 2 to clear the one factor 1/2.
        term = p(coeff * (2 if a == 0 else 1))
        for i, n in enumerate((*indices, degree - 2 * a - b - d)):
            if n:
                term *= power(i, n)
        total += term
    if total.is_zero or any(v < 0 for v in total.coeffs()):
        raise ArithmeticError((top, parity, endpoint, "coefficient check failed"))
    return len(total.terms())


if __name__ == "__main__":
    for limit, extra in ((3, sp.Rational(1, 16)), (4, sp.S.Zero)):
        source = numerator(extra)
        sizes = [check(source, limit, b, t) for b in (1, 2) for t in (0, 1)]
        print(f"PASS R <= {limit}q, delta = {extra}, nonzero terms {sizes}")

