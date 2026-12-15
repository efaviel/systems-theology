"""Algebra checks for the binary marginals paper. Python 3.10+, standard library."""

from check_threshold import X, Y, EVEN, ODD, rank, scale, diff, marginal, stats, table
from fractions import Fraction as F


def val(w, i):
    return 1 - 2 * ((w >> i) & 1)


def vec(w):
    return [1] + [val(w, i) for i in range(4)]


def det(M):
    if not M:
        return 1
    return sum(
        (-1) ** i * y * det([z[:i] + z[i + 1 :] for z in M[1:]])
        for i, y in enumerate(M[0])
        if y
    )


def mul(m, n):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*n)] for r in m]


def add(m, n):
    return [[x + y for x, y in zip(r, c)] for r, c in zip(m, n)]


def adj(m):
    return [
        [
            (-1) ** (i + j) * det([z[:i] + z[i + 1 :] for z in m[:j] + m[j + 1 :]])
            for j in range(len(m))
        ]
        for i in range(len(m))
    ]


def sign(w):
    return (-1) ** w.bit_count()


def incidence(w):
    return [sign(w) * x for x in vec(w)]


groups = [[0, 1, 2, 4, 8], [3, 5, 6, 9, 11], [7, 10, 12, 13, 14, 15]]
weights = [
    [0, 0, 0, 1, 0, 1, 1, 3, 0, 1, 1, 3, 1, 3, 3, 6],
    [5, 1, 2, 0, 1, 0, 0, 1, 3, 0, 1, 0, 1, 1, 1, 3],
    [3, 3, 1, 1, 2, 1, 1, 0, 1, 2, 0, 1, 0, 0, 0, 0],
]


def coeff(v):
    M = [incidence(i) for i in v]
    d = det(M)
    if not d:
        return
    return [
        [F(x, d) for x in z] for z in mul([incidence(i) for i in range(16)], adj(M))
    ]


def qutrit():
    assert sorted(sum(groups, [])) == list(range(16))
    for g, t in zip(groups, weights):
        assert all((t[w] == 0 if w in g else t[w] > 0) for w in range(16))
        assert sum(t) <= 24
        assert all(
            sum(t[w] * incidence(w)[j] for w in range(16)) == 0 for j in range(5)
        )
        f = coeff(g[:5])
        assert max(sum(map(abs, row)) for row in f) == 7
        assert mul(f, [incidence(w) for w in g[:5]]) == [
            incidence(w) for w in range(16)
        ]
    # Coordinates: 3 diagonals, 3 cyclic real entries, 3 cyclic imaginary entries.
    for t in (F(1, 2048), F(1, 4096), F(1, 10000)):
        effects = {}
        for j, g in enumerate(groups):
            for w, (x, y) in zip(g, [(1, 0), (-1, 0), (0, 1), (0, -1)]):
                row = [F(0)] * 9
                row[j] = 1
                row[(j + 1) % 3] = t * t
                row[3 + j] = x * t
                row[6 + j] = y * t
                effects[w] = row
            for w in g[4:]:
                row = [F(0)] * 9
                row[j] = F(2, len(g) - 4)
                effects[w] = row
        assert list(map(sum, zip(*effects.values()))) == [6 + 4 * t * t] * 3 + [0] * 6
        assert rank(effects.values()) == 9
        # A left inverse for the full response exists. Any scalar invisible
        # difference really is a combination of these five high characters.
        L = [
            [int(w & mask == cell) for w in range(16)]
            for mask in range(16)
            if mask.bit_count() <= 2
            for cell in range(16)
            if cell & mask == cell
        ]
        high = list(map(incidence, range(16)))
        assert rank(L) == 11 and rank(high) == 5 and not any(map(any, mul(L, high)))
    print("All three weight identities, interpolators and IC qutrit examples passed.")


def times(x, m):
    return [[x * v for v in row] for row in m]


def trace(m):
    return sum(row[i] for i, row in enumerate(m))


def total(ms):
    it = iter(ms)
    v = next(it)
    for m in it:
        v = add(v, m)
    return v


def residual(m):
    return add(mul(m, m), times(-trace(m), m))


def identity(d):
    return [[F(i == j) for j in range(d)] for i in range(d)]


def frame(d, n, offset):
    # Orthogonal reflection, truncated to d orthonormal columns.
    v = [1 + (offset * i + i * i) % 13 for i in range(n)]
    A = add(
        identity(n),
        times(F(-2, sum(x * x for x in v)), [[x * y for y in v] for x in v]),
    )
    return [[[x * y for y in row[:d]] for x in row[:d]] for row in A]


def gram_inversion():
    checks = 0
    for d in range(2, 7):
        unit = identity(d)
        n = 8
        for k in (1, 2, 3):
            M = frame(d, n, k)
            assert total(M) == unit
            for s in ([sign(w) for w in range(n)], [1, 2, 3, 4, 5, 6, 7, -28]):
                # Projection depends only on contrasts, with no use of the missing coefficient.
                H = times(
                    F(1, sum(x * x for x in s)),
                    total(times(x, m) for x, m in zip(s, M)),
                )
                C = [add(m, times(-x, H)) for m, x in zip(M, s)]
                data = total(times(F(1, x), residual(c)) for x, c in zip(s, C))
                h = trace(data) / (2 * d - 2)
                assert h == trace(H)
                t = [trace(c) + x * h for c, x in zip(C, s)]
                assert t == list(map(trace, M))
                if d > 2:
                    assert times(F(1, d - 2), add(data, times(-h, unit))) == H
                for i in range(n):
                    for j in range(n):
                        contrast = add(times(s[j], C[i]), times(-s[i], C[j]))
                        cross = (
                            (s[j] * t[i]) ** 2
                            + (s[i] * t[j]) ** 2
                            - trace(mul(contrast, contrast))
                        )
                        assert cross == 2 * s[i] * s[j] * trace(mul(M[i], M[j]))

                # Contamination breaks purity. The signed residual still predicts the bias.
                def defect(ms):
                    return total(times(F(1, x), residual(m)) for x, m in zip(s, ms))

                S = [add(times(F(9, 10), m), times(F(1, 10 * n), unit)) for m in M]
                B = [add(m, times(-x, H)) for m, x in zip(S, s)]
                assert defect(B) == add(data, defect(S))
                checks += 1
    print(
        f"{checks} exact inversions or Gram recoveries and signed bias identities in dimensions 2 to 6."
    )


def improved_gap():
    for k in (5, 8, 10, 20, 100):
        tau = F(1, k)
        for delta in (tau**2 / 4, tau**3, tau**4):
            T = tau + 3 * delta
            assert T <= F(1, 4)
            r = 1 + delta / T**2

            def evens(q):
                return [
                    (w, (F(1, 4) / q, T * T * q, T * u / 2, T * v / 2))
                    for w, (u, v) in zip(EVEN, ((1, 0), (-1, 0), (0, 1), (0, -1)))
                ]

            M = table(
                evens(F(1))
                + [(7, scale(1 - 4 * T * T - 2 * delta, Y)), (0, scale(2 * delta, Y))]
            )
            N = table(
                evens(r)
                + [(w, scale((1 - 1 / r) / 4, X)) for w in ODD]
                + [(7, scale(1 - 4 * T * T * r, Y))]
            )
            assert stats(M) == (6, 4) and stats(N)[1] == 4
            errors = [
                diff(a, b)
                for mask in range(7)
                for a, b in zip(marginal(M, mask), marginal(N, mask))
            ]
            assert (
                all(a == u == v == 0 for a, _, u, v in errors)
                and max(abs(b) for _, b, _, _ in errors) == delta
            )
            assert (
                sum(abs(a[0] - b[0]) for a, b in zip(M, N)) / 2
                == delta / (T**2 + delta)
                > delta / (3 * tau**2 + delta)
            )
    print("15 six-row improvements over the five-row lower example passed.")


if not __debug__:
    raise RuntimeError("Checks require Python assertions. Run without -O.")


if __name__ == "__main__":
    qutrit()
    gram_inversion()
    improved_gap()
