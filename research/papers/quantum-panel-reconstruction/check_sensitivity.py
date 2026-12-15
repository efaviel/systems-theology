"""Certified two-sided sensitivity bounds for the fixed four-level SIC.

Run with Python 3.10+ without -O. The gzip file holds integer candidates,
not solver results to trust. All acceptance tests use integers or fractions.
See the paper for the conversion from these inequalities to error bounds.
"""

import gzip
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import check_photonic as p
from check_photonic import S, eye, mm, positive, sq, sub, times

REPS = (0, 1, 4, 5)
FOUR = (3, 6, 10, 12)
SIX = (3, 5, 6, 9, 10, 12)
# Entries of the real orthonormal basis are diagonal 1 or off-diagonal
# 1/sqrt(2), with the imaginary coefficient positive above the diagonal.
ROOT = 7071067812
DIAG = (0, 7, 12, 15)


def blocks(xs, n=16):
    assert len(xs) == n * 16 and all(type(x) is int for x in xs)
    it = iter(xs)
    for _ in range(n):
        mat = eye(4, 0)
        for j in range(4):
            mat[j][j] = (next(it), 0)
            for k in range(j + 1, 4):
                mat[j][k] = (next(it), next(it))
                mat[k][j] = p.conj(mat[j][k])
        yield mat


def total(xs):
    return [[p.plus_all(v) for v in zip(*rows)] for rows in zip(*xs)]


def lower(q, keep, data, L, n=None):
    # Enforce zero total exactly, including after rounding.
    d = list(blocks(data, 15))
    d.append(times(-1, total(d)))
    neg = False
    for D, Q in zip(d, q):
        assert sq(D) < (1000 * S) ** 2
        if n is None:
            # Strict compression on ker M. The perturbation from Q0 to Q
            # costs less than 4e-6 in operator norm.
            t = mm(mm(Q, D), Q)
            positive(sub(t, times(S**2, sub(Q, eye(4, S - S // 100000)))))
        else:
            # Direct, finite error. Check M^0 + D/n > 10^-8 I.
            positive(sub(times(4, D), times(n, sub(Q, eye(4, S - 400)))))
        for sign in (1, -1):
            a, b = p.determinant(sub(eye(4, int(L * S)), times(sign, D)))
            assert b == 0
            neg |= a < 0
    assert neg
    for k in keep:
        for j in range(16):
            if j & k != j:
                continue
            cell = total([D for i, D in enumerate(d) if i & k == j])
            for sign in (1, -1):
                positive(sub(eye(4, S), times(sign, cell)))


def cost(q, weights, w, i, sign, data):
    # The stored Y0 need not be exactly compressed. Q Y0 Q is positive
    # because Y0 + (I-Q) is positive. Bound the rounding debt globally.
    z = list(blocks(data))
    leakage = 0
    assert sum(map(sq, z)) < (1000 * S) ** 2
    for y, Q in zip(z, q):
        positive(sub(y, sub(Q, eye(4, S - 100))))
        leakage += sq(sub(times(S * S, y), mm(mm(Q, y), Q)))
    assert leakage * 10**10 <= S**6
    v = [0] * 16
    v[i] = sign * (S if i in DIAG else ROOT)
    z[w] = sub(z[w], next(blocks([-t for t in v], 1)))
    # Orthogonal Walsh transform, omitting the uncharged constant.
    for step in (1, 2, 4, 8):
        for j in range(16):
            if j & step:
                continue
            x, y = z[j], z[j + step]
            z[j], z[j + step] = total([x, y]), sub(x, y)
    scale = (4 * S) ** 2
    assert sum(sq(z[b]) for b in range(1, 16) if b not in weights) * 10**12 <= scale
    return sum(Fraction(sq(z[b]), d * scale) for b, d in weights.items())


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert S == 10**10 and 2 * (ROOT - 1) ** 2 < S * S < 2 * (ROOT + 1) ** 2
    q = list(map(p.hermitian, p.projections()))
    p.enclose(q)
    with gzip.open(
        Path(__file__).with_name("sensitivity.json.gz"), "rt", encoding="utf-8"
    ) as f:
        data = json.load(f)
    # Work in increasing mask order. The first matrix in each bundle is
    # a feasible direction. Four additional rows, if present, are signed
    # coordinate certificates for the four inequivalent low-bit labels.
    allowed = {(3, 6, 10, 12): 83, (5, 6, 9, 10): 73, (6, 9, 10, 12): 92}
    five = {
        3: (20, 49),
        5: (25, 60),
        6: (63, 166),
        9: (24, 61),
        10: (26, 60),
        12: (19, 47),
    }
    for m in (4, 5, 6):
        for keep in combinations(SIX, m):
            if m == 4:
                L, U = allowed.get(keep, 190), 167 if keep == FOUR else None
            elif m == 5:
                (missing,) = set(SIX) - set(keep)
                L, U = five[missing]
            else:
                L, U = 12, 34
            key = "_".join(map(str, keep))
            lo, *rows = data[key]
            lower(q, keep, lo, L)
            if m == 4:
                lower(q, keep, rows.pop(0), Fraction(69, 2), 1000)
                lower(q, keep, rows.pop(0), 58, 10000)
            if U is None:
                assert not rows
                continue
            weights = {b: sum(b & k == b for k in keep) for b in (1, 2, 4, 8, *keep)}
            assert min(weights.values()) > 0
            for w, row in zip(REPS, rows, strict=True):
                assert len(row) == 32
                a2 = sum(
                    max(
                        cost(q, weights, w, i, s, row[2 * i + j])
                        for j, s in enumerate((1, -1))
                    )
                    for i in range(16)
                )
                assert 4 * m * a2 < (U * (1 - Fraction(4, 5000))) ** 2, (w, a2)
            print(f"masks {keep}: {L} < worst-case multiplier < {U}")
    print("Every four-pair design exceeds 34.5 at 0.001 and 58 at 0.0001.")
    print("All 15 four-pair choices exceed 73. All except three exceed 190.")


if __name__ == "__main__":
    verify()
