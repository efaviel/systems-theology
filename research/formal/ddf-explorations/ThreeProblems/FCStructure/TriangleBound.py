"""Exact certificate for the nonlinear triangle charge.

This is an integer and rational computation. No optimization package is needed.
Run with Python 3.10 or newer. A failure raises an exception even under -O.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, lcm

TARGET = F(3033, 1000)
POINTS = range(4)
PAIRS = tuple(combinations(POINTS, 2))
COMPLEMENTS = tuple(tuple(i for i in POINTS if i not in p) for p in PAIRS)
ORDERS = tuple(permutations(POINTS))


def pair(i, j):
    return PAIRS.index(tuple(sorted((i, j))))


def relabel(digits, perm):
    """Digits 0 through 3 are the degree-three Bernstein split indices."""
    result = [None] * 6
    for r, (i, j) in enumerate(PAIRS):
        k, ell = COMPLEMENTS[r]
        result[pair(perm[i], perm[j])] = digits[r] if perm[k] < perm[ell] else 3 - digits[r]
    return tuple(result)


def terms():
    """For each fourth point ell, sum all three outward charges on the triangle."""
    for i, j, k, ell in ORDERS:
        x = (pair(i, j), k)
        y = (pair(j, k), i)
        z = (pair(i, k), j)
        out = (pair(i, k), ell)
        yield F(1), (x, out)
        yield -F(1, 3), (x, out, z)
        yield F(2, 3), (x, out, y)
        yield -F(1, 9), (x, x, out, y)


def split_polynomial(digits):
    """Extract one tensor Bernstein coefficient, a polynomial in the six row totals."""
    coeff = defaultdict(F)
    coeff[(0,) * 6] -= TARGET
    for value, factors in terms():
        exponents = [0] * 6
        upper = [0] * 6
        for row, vertex in factors:
            exponents[row] += 1
            upper[row] += COMPLEMENTS[row].index(vertex)
        for j, degree, b in zip(digits, exponents, upper):
            if degree > 2:
                raise ValueError("Row degree exceeds the split basis")
            if not 0 <= j - b <= 3 - degree:
                value = F(0)
                break
            value *= F(comb(3 - degree, j - b), comb(3, j))
        coeff[tuple(exponents)] += value
    for exponents, value in coeff.items():
        if max(exponents) == 2 and value > 0:
            raise ValueError("Separate concavity failed")
    return {k: v for k, v in coeff.items() if v}


def reduce_totals(poly, free):
    """Either both opposite rows equal 3, or the two rows equal u/3 and 3/u.

    Multiply by a positive factor u^2 for each free coordinate, clearing the
    reciprocal denominators. The u coordinates range independently from 1 to 9.
    """
    out = defaultdict(F)
    for ex, value in poly.items():
        power = []
        for i in range(3):
            a, b = ex[i], ex[5-i]
            if i in free:
                power.append(2 + a - b)
                value *= F(3) ** (b-a)
            else:
                value *= F(3) ** (a+b)
        out[tuple(power)] += value
    return {k: v for k, v in out.items() if v}


@lru_cache(None)
def bernstein_row(degree, j):
    """Twelve times the jth degree-four Bernstein coefficient of (1+8t)^degree."""
    if not 0 <= degree <= 4:
        raise ValueError("Incorrect polynomial degree")
    return (12 // comb(4, j)) * sum(
        comb(degree, b) * (9 ** b) * comb(4-degree, j-b)
        for b in range(degree + 1) if 0 <= j-b <= 4-degree)


@lru_cache(None)
def tensor(powers):
    result = [1]
    for exponent in powers:
        result = [c * bernstein_row(exponent, j) for c in result for j in range(5)]
    return tuple(result)


def coefficients(poly, dim):
    scale = lcm(*(q.denominator for q in poly.values()))
    coeff = [0] * (5 ** dim)
    for powers, q in poly.items():
        multiple = q.numerator * (scale // q.denominator)
        for i, c in enumerate(tensor(powers)):
            coeff[i] += multiple * c
    return tuple(coeff)


def halves(coeff, stride):
    """de Casteljau subdivision at one half, both children scaled by sixteen."""
    left, right = [0] * len(coeff), [0] * len(coeff)
    for base in range(0, len(coeff), 5 * stride):
        for pos in range(base, base + stride):
            vec = [coeff[pos + j * stride] for j in range(5)]
            for level in range(5):
                left[pos + level * stride] = vec[0] << (4-level)
                right[pos + (4-level) * stride] = vec[-1] << (4-level)
                vec = [a + b for a, b in zip(vec, vec[1:])]
    return tuple(left), tuple(right)


def certify(coeff, dim, depth=0):
    if min(coeff) > 0:
        return 1, depth
    if not dim or depth >= 48 or max(coeff) <= 0:
        raise ValueError(("Uncertified cell", depth, min(coeff), max(coeff)))
    children = halves(coeff, 5 ** (depth % dim))
    a, x = certify(children[0], dim, depth + 1)
    b, y = certify(children[1], dim, depth + 1)
    return a + b, max(x, y)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="check every split without symmetry")
    args = parser.parse_args()
    digits = product(range(4), repeat=6)
    if args.full:
        classes = Counter(digits)
    else:
        classes = Counter(min(relabel(d, p) for p in ORDERS) for d in digits)
    if len(classes) != (4096 if args.full else 176) or sum(classes.values()) != 4096:
        raise ValueError("Unexpected orbit count")
    total = cells = max_depth = 0
    for digits in sorted(classes):
        p = split_polynomial(digits)
        for flags in product(range(2), repeat=3):
            free = [i for i in range(3) if flags[i]]
            q = reduce_totals(p, free)
            try:
                leaves, depth = certify(coefficients(q, len(free)), len(free))
            except ValueError as exc:
                raise ValueError((digits, free)) from exc
            total += 1
            cells += leaves
            max_depth = max(max_depth, depth)
    print(f"PASS. {sum(classes.values())} split coefficients in {len(classes)} cases.")
    print(f"{total} endpoint cases, {cells} positive cells, maximum depth {max_depth}.")
    print(f"Every block costs more than {TARGET}. The quadratic coefficient is at most {9 / TARGET}.")


if __name__ == "__main__":
    main()
