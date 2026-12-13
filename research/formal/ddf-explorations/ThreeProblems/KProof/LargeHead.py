"""Exact long-initial-run certificate for the threshold-code flip problem.

This is a symbolic and finite certificate, independent of Lean elaboration.
For the derivation, see the module comment in LargeHead.lean. R counts ones,
q counts ones after the first gap, and Q=R+1. In this range R >= 3q, q >= 2.
No graph counts or loop bounds depend on the order of the input graph.
"""

from fractions import Fraction as F
from math import isqrt


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def tri(n):
    return n * (n + 1) // 2


def triangle(p):
    import sympy as sp

    return (p * (p + 1)).mul_ground(sp.Rational(1, 2))


def nonnegative(poly, name):
    bad = [(m, v) for m, v in poly.terms() if v < 0]
    require(not bad, (name, bad[:4]))
    print(f"{name} passed with {len(poly.terms())} nonzero coefficients", flush=True)


def check_correction():
    """Check the lower endpoints in S and both endpoints in the prefix sum.

    x = rank - K, w = q - rank, k = K - 2 - h, v = Q - 3q - 1.
    c and e count earlier and later prefix zeros, respectively.
    """
    import sympy as sp

    variables = sp.symbols("k x w v c e")
    k, x, w, v, c, e = (sp.Poly(z, *variables, domain=sp.QQ) for z in variables)
    h = x + w
    K = k + h + 2
    r = K + x
    q = r + w
    Q = 3 * q + 1 + v
    y = Q + c
    H = y + 1 + e
    z = y - r
    j = H - K
    # Verify that the cleared difference before interpolation is affine in P.
    # Each zero numerator contains P*S - (P - tri(rank))^2. The P^2 terms
    # cancel because S = P + r*z + tri(r) + K*e.
    for endpoint in (0, 1):
        P = triangle(Q - r - 1) + endpoint * c * w
        S = P + r * z + triangle(r) + K * e
        M = triangle(z - 1) - P
        # N/Z is y(y+1) times the gap correction less the charge.
        A = 2 * (y + 1) * (P * (S - j) - (P - triangle(r - 1)) ** 2)
        B = -2 * (P * S - (P - triangle(r)) ** 2) + 2 * j * (S - P + 2 * triangle(r))
        C = -(Q * H).mul_ground(sp.Rational(1, 2)) - (2 * y + 2 + K) * z
        D = 2 * (y + K + 1) * M
        E = -j * H * r * (Q - q + 1)
        Z = q * (Q + 1) * r * (r - 1) * (y - 1)
        N = q * (Q + 1) * (A * r + (r - 1) * (B * (y - 1) + C * r * (y - 1) + D * r))
        N += E * r * (r - 1) * (y - 1)
        # Compare against Q(5e-c)/2 - (Q-4q)Hh/q - Q y h(e+1)/(q(q-1)).
        residue = (N - (Z * Q * (5 * e - c)).mul_ground(sp.Rational(1, 2))) * q * (q - 1)
        residue += Z * ((Q - 4 * q) * H * h * (q - 1) + Q * y * h * (e + 1))
        nonnegative(residue, f"gap correction at prefix endpoint {endpoint}")


def check_slope():
    """Verify the stated lower bound on the slope of j times the pair test."""
    import sympy as sp

    variables = sp.symbols("k h v g")
    k, h, v, g = (sp.Poly(z, *variables, domain=sp.QQ) for z in variables)
    K = k + h + 2
    q = K + h
    Q = 3 * q + 1 + v
    G = g + 1
    H = Q + G
    j = H - K
    Z = (K - 1) * (H - 1) * H * q * Q * (q - 1) * (Q - 1) * (Q + 1)
    A = (Q - K - 1) * (Q - K) * q * Q * (q - 1) * (Q - 1) * (Q + 1)
    B = 2 * j * G * (K - 1) * (H - 1) * (q - 1) * (Q - 1) * (Q + 1)
    C = (Q - q - 1) * (Q - q) * G * (q * Q * H - (q - 1) * (Q - 1) * (H - 1))
    C *= (K - 1) * (Q + 1)
    D = j * (Q - q + 1) * (K - 1) * (H - 1) * H * (q - 1) * (Q - 1)
    nonnegative(4 * q**2 * H * (A + B + C - D) - Z * Q * (2 * h + 2 * G + 1), "pair slope")


def coarse_positive(R, q, h, n, m, D):
    """Check H*j*pair lower bound at rational G=n/m with positive integers.

    The common multiplier is 12 R q^2(q-1) Q m^3. No rounding occurs.
    """
    Q = R + 1
    H = Q * m + n
    multiplier = 12 * R * q**2 * (q - 1) * Q
    value = multiplier * n * (n - m) * m
    value -= (multiplier // (R * q)) * (R - 3 * q) * h * n * H * m
    value -= (multiplier // (2 * q * (q - 1))) * h * H * n * (n + m)
    value -= (multiplier // (3 * Q)) * 4 * H**2 * m
    value += (multiplier // (4 * q**2)) * Q * ((2 * h + 1) * m + 2 * n) * max(D * m - q * n, 0) * m
    return value > 0


def fine_positive(R, q, h, G, D):
    """Use the full slope and constant from the two coefficient certificates."""
    Q, K = R + 1, q - h
    H = Q + G
    j = H - K
    B = F(j * K, H * (H - 1)) + F((Q + q + 1) * j, Q * (Q + 1))
    slope = F((Q - K - 1) * (Q - K), (K - 1) * (H - 1) * H) + F(2 * j * G, q * Q * H)
    slope += (Q - q - 1) * (Q - q) * (F(G, (q - 1) * (Q - 1) * (H - 1)) - F(G, q * Q * H))
    slope -= F(j * (Q - q + 1), q * Q * (Q + 1))
    total = F(G * (G - 1), H) - F((Q - 4 * q) * h * G, Q * q) - F(h * G * (G + 1), 2 * q * (q - 1))
    return total - B + slope * max(D - q * G, 0) > 0


def direct_pair(R, q, h, G, D, first_gap):
    """Evaluate j times the exact pair test for either of the first two ranks."""
    Q, K = R + 1, q - h
    H = Q + G
    j = H - K
    S = tri(R) + D
    A = tri(R - q)
    P = A + (R - q + 1 + first_gap) * h
    threshold = F(3, 2) + F((R + q + 2) * q + D * (R - q + 2), q * Q * (Q + 1))
    result = F(Q, 2) - j * threshold
    result += F(2 * (P * (S - j) - (P - tri(K - 1)) ** 2), (K - 1) * (H - 1) * H)
    for count, rank, start, pref in ((first_gap, q, Q, A), (G - first_gap, K, Q + first_gap, P)):
        # Sum the terms 1/(y(y+1)) over the consecutive zero positions.
        result += F(2 * count * (pref * (S - j) - (pref - tri(rank - 1)) ** 2),
                    (rank - 1) * (start - 1) * (start + count - 1))
        result += F(2 * count * (j * (S - pref + 2 * tri(rank)) - pref * S + (pref - tri(rank)) ** 2),
                    rank * start * (start + count))
    return result


def direct_check(R, q, D):
    # D(actual) < qR was certified first, so these two loops are exhaustive.
    for b in range(1, R):
        if direct_pair(R, q, 0, b, max(D, q * b), b) > 0:
            continue
        require(q >= 4, ("insufficient remaining ones", R, q, b))
        for G in range(b, (q * R - 1 - b) // (q - 1) + 1):
            minimum = max(D, b + (q - 1) * G)
            one = direct_pair(R, q, 0, b, minimum, b)
            two = direct_pair(R, q, 1, G, minimum, b)
            require(max(one, two) > 0, ("direct prefix", R, q, b, G, minimum, one, two))


def finite():
    counts = [0, 0, 0, 0]
    direct = []
    for R in range(9, 900):
        D = isqrt(R**3 // 4) + 1
        for q in range(2, R // 3 + 1):
            require(all(coarse_positive(R, q, 0, G, 1, q * R) for G in (1, R)),
                    ("first rank upper bound", R, q))
            if D >= q * R:
                counts[0] += 1
                continue
            center = max(0, (isqrt((14 * q**2) ** 2 // R**3) - 1) // 2)
            candidates = [center, center - 1, center - 2, center + 1, center + 2]
            if any(0 <= 2 * h <= q - 2 and
                   all(coarse_positive(R, q, h, n, m, D) for n, m in ((1, 1), (D, q), (2 * R, 1)))
                   for h in candidates):
                counts[1] += 1
                continue
            if any(all(fine_positive(R, q, h, G, D) for G in range(1, (q * R - 1) // (q - h) + 1))
                   for h in range((q - 2) // 2 + 1)):
                counts[2] += 1
                continue
            direct_check(R, q, D)
            direct.append((R, q))
            counts[3] += 1
    print(f"Finite check passed for {sum(counts)} parameter pairs, counts {counts}")
    print(f"Direct prefix checks {direct}")


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--finite", action="store_true",
                        help="run only the finite certificate, using the standard library")
    if not parser.parse_args().finite:
        check_correction()
        check_slope()
    finite()

