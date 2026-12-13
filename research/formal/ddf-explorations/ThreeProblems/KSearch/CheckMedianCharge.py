"""Exact polynomial checks for the earlier-zero inequality in MedianGain.lean.

Requires SymPy. Run this file directly. This external calculation is separate
from the formal Lean replay. It tests four rates, including the 4/5 rate used
with RawSlope.lean. The 5/6 rate is certified here only for the local charge.

Use Q=R+1, q the remaining count at the first gap, K the remaining count
at the target one, y the coordinate of an earlier zero, and r its remaining
count. Assume q+1 <= R <= 3q, 2K-q in {1,2}, 2 <= K <= r <= q.
Write c=y-Q, e=H-y-1, and let P be the preceding sum of one positions.
The earlier c zeros each have remaining count between r and q, giving

    tri(Q-r-1) <= P <= tri(Q-r-1) + c(q-r).

At least K ones follow each of the e later zeros before the target.
Use the lower endpoint S=P+r(y-r)+tri(r)+K*e. Increasing S only increases
the gain since both terms of its slope in S are nonnegative. At that lower
endpoint the expression is affine in P, so it suffices to test both endpoints.
"""

from functools import lru_cache

import sympy as sp


P, Q, y, r, q, K, e = sp.symbols("P Q y r q K e")
x, w, c, u = sp.symbols("x w c u")
VARS = (x, w, c, u, e)


def tri(n):
    return n * (n + 1) / 2


def term(s, k, h):
    return 2 * (P * s - (P - tri(k)) ** 2) / (k * h * (h + 1))


def clear(rate):
    h = y + 1 + e
    j = h - K
    z = y - r
    s = P + r * z + tri(r) + K * e
    correction = (
        term(s - j, r - 1, y - 1)
        - term(s, r, y)
        + 2 * j * (s - P + 2 * tri(r)) / (r * y * (y + 1))
    )
    charge = (
        Q * h / (2 * y * (y + 1))
        + (2 * y + 2 + K) * z / (y * (y + 1))
        - 2 * (y + K + 1) * (tri(z - 1) - P) / (y * (y - 1) * (y + 1))
        + rate * j * h * r / (q * y * (y + 1))
    )
    num, den = sp.cancel((correction - charge) * y * (y + 1)).as_numer_denom()
    scale = sp.cancel(den / (q * r * (r - 1) * (y - 1)))
    if not scale.is_Rational:
        scale = sp.cancel(scale / (Q + 1))
    if not (scale.is_Rational and scale > 0):
        raise ArithmeticError("Unexpected denominator")
    result = sp.Poly(num, P, Q, y, r, q, K, e, domain=sp.ZZ)
    if result.degree(P) != 1:
        raise ArithmeticError("The endpoint check requires affinity in P")
    return result


def interpolate(poly, parity, upper):
    # Put x=r-K and w=q-r. The homogenized Q variable runs between
    # q+2 and 3q+1. Its second endpoint is the leading coefficient in u.
    def p(expr):
        return sp.Poly(expr, *VARS, domain=sp.ZZ)

    rank = p(2 * x + w + parity)
    target = p(x + w + parity)
    count = p(2 * x + 2 * w + parity)
    scale = p(1 + u)
    start = count + 2 + (3 * count + 1) * p(u)
    coord = start + p(c) * scale
    pref = (start - rank * scale) * (start - (rank + 1) * scale)
    if upper:
        pref += p(2 * c * w) * scale**2
    args = (pref, start, coord, rank, count, target, p(e), scale)
    terms = poly.terms()
    degree = max(2 * a + b + d for (a, b, d, *_), _ in terms)

    @lru_cache(None)
    def power(i, n):
        return args[i] ** n

    out = p(0)
    for idx, coeff in terms:
        a, b, d, *_ = idx
        part = p(coeff if a else 2 * coeff)  # pref is twice P.
        for i, n in enumerate((*idx, degree - 2 * a - b - d)):
            if n:
                part *= power(i, n)
        out += part
    return out, degree


def certify(poly, degree):
    if not poly.is_zero and min(poly.coeffs()) >= 0:
        return len(poly.terms()), "coefficients"
    # The exceptional terms form a quadratic A*c² + B*c + C multiplied
    # by u^degree. If A vanishes, the discriminant condition forces B=0.
    block = poly.as_expr().subs({w: 0, e: 0}).coeff(u, degree)
    a, b, d = (block.coeff(c, i) for i in (2, 1, 0))
    rest = poly - sp.Poly((a * c**2 + b * c + d) * u**degree, *VARS, domain=sp.ZZ)
    tests = [rest] + [sp.Poly(v, x, domain=sp.ZZ) for v in (a, d, 4 * a * d - b**2)]
    if any(min(test.coeffs()) < 0 for test in tests):
        raise ArithmeticError("A negative coefficient remained after completing the square")
    return len(poly.terms()), "square"


if __name__ == "__main__":
    for factor in (
        sp.Rational(4, 5),
        sp.Rational(5, 6),
        (Q - q + 1 + 2 * q / 5) / (Q + 1),
        (Q - q + 1 + q / 2) / (Q + 1),
    ):
        raw = clear(factor)
        results = [certify(*interpolate(raw, b, t)) for b in (1, 2) for t in (0, 1)]
        print(f"PASS relative rate {factor}  {results}", flush=True)

