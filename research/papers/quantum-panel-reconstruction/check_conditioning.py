"""Pair-only conditioning in the binary marginals paper. Run with Python 3.12 or newer.
All measurement counts here are simulated. Only pair tables go to infer().
The six probes are ordered Z+, Z-, X+, X-, Y+, Y- up to axis convention.
"""

from math import sqrt, log, copysign
from fractions import Fraction as F
from random import Random
from statistics import median
from itertools import combinations
from collections import Counter


if not __debug__:
    raise RuntimeError("Checks require Python assertions. Run without -O.")


even = (0, 3, 5, 6)


def sign(i):
    return (-1) ** i.bit_count()


keep = (0, 1, 2, 3, 4, 5, 6)
masks = (3, 5, 6)
cells = [(m, i) for m in masks for i in range(8) if i & m == i]


def panels(v):
    return {(m, i): sum(v[j] for j in range(8) if j & m == i) for m, i in cells}


def project(p):
    # The name of the hidden direction is not used in the inversion.
    c = {
        k: sum(sign(i & k) * p[m, i] for m, i in cells if m & k == k)
        / sum(m & k == k for m in masks)
        for k in keep
    }
    return [sum(sign(k & j) * c[k] for k in keep) / 8 for j in range(8)]


for j in range(8):
    v = [F(i == j) for i in range(8)]
    assert project(panels(v)) == [x - F(sign(i) * sign(j), 8) for i, x in enumerate(v)]
# Test the projected Gram matrix in (a,b,u,v) for 25 rational floors.


def response(t):
    A = [[F(0) for i in range(4)] for w in range(8)]
    for w, (x, y) in zip(even, [(1, 0), (-1, 0), (0, 1), (0, -1)]):
        A[w] = [F(1, 4), t * t, t * x, t * y]
    A[7][1] = 1 - 4 * t * t
    return A


for k in range(1, 26):
    t = F(k, 100)
    G = [project(panels(v)) for v in zip(*response(t))]
    gr = [[sum(a * b for a, b in zip(u, v)) for v in G] for u in G]
    a = F(1, 8)
    q = t * t
    b = F(7, 8) - 6 * q + 12 * q * q
    assert gr == [[a, a, 0, 0], [a, b, 0, 0], [0, 0, 2 * q, 0], [0, 0, 0, 2 * q]]
    assert (a - q) * (b - q) > a * a and (a - q) > 0
print("Identity checked on 8 basis vectors. 25 exact rational cases.")


def sigma(cols):
    # symmetric Jacobi rotations, no external packages
    g = [[sum(a * b for a, b in zip(u, v)) for v in cols] for u in cols]
    for _ in range(80):
        i, j = max(combinations(range(4), 2), key=lambda ij: abs(g[ij[0]][ij[1]]))
        a, d, b = g[i][i], g[j][j], g[i][j]
        if abs(b) < 1e-14:
            break
        tau = (d - a) / (2 * b)
        h = copysign(1, tau) / (abs(tau) + sqrt(1 + tau * tau))
        c = 1 / sqrt(1 + h * h)
        s = h * c
        for k in set(range(4)) - {i, j}:
            x, y = g[k][i], g[k][j]
            g[k][i] = g[i][k] = c * x - s * y
            g[k][j] = g[j][k] = s * x + c * y
        g[i][i], g[j][j] = a - h * b, d + h * b
        g[i][j] = g[j][i] = 0.0
    assert abs(b) < 1e-14
    return sqrt(max(0, min(g[i][i] for i in range(4))))


def probes(t):
    for a, b, x, y in [
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0.5, 0.5, 0.5, 0),
        (0.5, 0.5, -0.5, 0),
        (0.5, 0.5, 0, 0.5),
        (0.5, 0.5, 0, -0.5),
    ]:
        probs = [float(c * a + d * b + u * x + v * y) for c, d, u, v in response(t)]
        assert min(probs) >= 0 and abs(sum(probs) - 1) < 1e-13
        yield probs


def estimate(z):
    cols = [[sum(row) / (3 * sqrt(2)) for row in zip(*z)]]
    for i in (0, 2, 4):
        cols.append([(x - y) / sqrt(2) for x, y in zip(z[i], z[i + 1])])
    return sigma(cols)


def infer(pairs):
    return estimate([project(p) for p in pairs])


rng = Random(20261214)


def frequencies(v, m):
    # Binomial chain for counts from independent identically prepared trials.
    left, remain = m, 1.0
    freq = []
    for p in v[:-1]:
        c = rng.binomialvariate(left, min(1, p / remain)) if left and p > 0 else 0
        left -= c
        remain -= p
        freq.append(c / m)
    return freq + [left / m]


def draw(v, m):
    return panels(frequencies(v, m))


print("Finite-sample comparison for the symmetric family")
for t in (0.0, 0.01, 0.05, 0.1, 0.2, 0.25):
    v = list(probes(t))
    assert abs(infer(map(panels, v)) - t) < 1.0e-7
    for m in (10000, 100000):
        eps = (sqrt(2.5) + sqrt(10 * log(20) / 3)) / sqrt(m)
        vals = [infer(draw(p, m) for p in v) for _ in range(200)]
        bounds = [max(0, e - eps) for e in vals]
        print(
            "tau, shots/state, est median, 95% lower median, positive, misses:",
            t,
            m,
            round(median(vals), 6),
            round(median(bounds), 6),
            sum(z > 0 for z in bounds),
            sum(z > t for z in bounds),
        )


# Minimum separating families classify the cells available to each paired readout.
# Keep every row labelled, while disregarding coordinate order and flips.
def separates(cols, allset):
    parts = [allset]
    for b in cols:
        parts = [a for p in parts for a in (b & p, p & ~b) if a]
    return len(parts) == allset.bit_count()


def verify(s):
    u = (1 << s) - 1
    # Complement each column to have last bit zero, discard constant/repeated columns.
    pool = range(1, 1 << (s - 1))
    counts = Counter()
    for r in range((s - 1).bit_length(), s):
        for cols in combinations(pool, r):
            if not separates(cols, u):
                continue
            if any(separates(cols[:j] + cols[j + 1 :], u) for j in range(r)):
                continue
            cells = {u, *cols, *(u ^ c for c in cols)}
            for x, y in combinations(cols, 2):
                cells.update({x & y, x & (u ^ y), y & (u ^ x), u ^ (x | y)})
            cost = []
            for j in range(s):
                jbit = 1 << j
                if jbit in cells:
                    cost.append(1)
                elif any((p ^ jbit) in cells for p in cells):
                    cost.append(2)
                else:
                    # cell sum minus already isolated singletons
                    cost.append(
                        min(
                            p.bit_count()
                            for p in cells
                            if p & jbit
                            and all(
                                (1 << k) in cells
                                for k in range(s)
                                if k != j and (1 << k) & p
                            )
                        )
                    )
            assert sum(c * c for c in cost) <= 21
            counts[sum(c * c for c in cost)] += 1
    print(s, sum(counts.values()), sorted(counts.items()))
    return sum(counts.values())


print("Support size, separating families, distribution of squared bounds")
assert sum(verify(s) for s in range(1, 7)) == 7405
# Extremal scalar example on five bits, with the all-zero word plus five singletons.
z = {0: 4, **{1 << j: -1 for j in range(5)}}
assert sum(x * x for x in z.values()) == 21
assert (
    max(
        abs(sum(x for w, x in z.items() if (w & m) == b))
        for m in range(32)
        if m.bit_count() <= 2
        for b in range(32)
    )
    == 1
)
print("All exact checks passed.")


# A blinded comparison on nonsymmetric complex isometries.
# Generate two orthonormal columns over a random set of active labels.
def random_probs(size):
    def gaussian():
        return [complex(rng.gauss(), rng.gauss()) for _ in range(size)]

    def unit(v):
        norm = sqrt(sum(abs(x) ** 2 for x in v))
        return [x / norm for x in v]

    first = unit(gaussian())
    y = gaussian()
    c = sum(a.conjugate() * b for a, b in zip(first, y))
    second = unit([b - c * a for a, b in zip(first, y)])
    labels = rng.sample(range(8), size)
    result = []
    for a, b in [(1, 0), (0, 1), (1, 1), (1, -1), (1, 1j), (1, -1j)]:
        p = [0.0] * 8
        for w, x, y in zip(labels, first, second):
            p[w] = abs(a * x + b * y) ** 2 / (abs(a) ** 2 + abs(b) ** 2)
        assert abs(sum(p) - 1) < 1.0e-12
        result.append(p)
    return result


def nonsymmetric():
    m = 10000
    radius = (sqrt(2.5) + sqrt(10 * log(20) / 3)) / sqrt(m)
    for s in (5, 6, 7, 8):
        ratios, errors, full_errors = [], [], []
        positive = full_positive = misses = 0
        for _ in range(250):
            p = random_probs(s)
            true = estimate(p)
            exact = infer(map(panels, p))
            assert sqrt(1 - s / 8) * true - 1e-9 <= exact <= true + 1e-9
            ratios.append(exact / true)
            data = [frequencies(v, m) for v in p]
            full = estimate(data)
            projected = infer(map(panels, data))
            errors.append(abs(projected - true))
            full_errors.append(abs(full - true))
            positive += projected > radius
            full_positive += full > (sqrt(35 / 12) + sqrt(10 * log(20) / 3)) / sqrt(m)
            misses += projected - radius > true
        print(
            f"{s} words, 250 frames. Min/median retained fraction {min(ratios):.5f} / {median(ratios):.5f}, "
            f"median absolute error pairs/full {median(errors):.5f} / {median(full_errors):.5f}, "
            f"lower bound positive pairs/full {positive} / {full_positive}, pair overclaims {misses}"
        )


nonsymmetric()
