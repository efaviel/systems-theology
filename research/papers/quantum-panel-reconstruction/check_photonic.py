"""Four-bit certificate for the ideal d=4 measurement of Yan et al. (2026).

Equations S39 to S44 of arXiv:2603.20085. Run with Python 3.10+,
without -O. No scientific packages or laboratory counts are needed.
Floating point proposes a dual table and approximate inverse. Only
integer tests and outward enclosures are used to accept the proof.
"""

from math import sqrt, pi, acos, asin
from cmath import exp
from itertools import product
from math import isqrt


def projections():
    a = acos(2 / sqrt(5 + sqrt(5)))
    b = asin(2 / sqrt(5))
    r0 = sqrt(1 - 1 / sqrt(5)) / (2 * sqrt(2 - sqrt(2)))

    def c(s):
        return (
            sqrt(1 + 1 / sqrt(5) + s * sqrt(1 / 5 + 1 / sqrt(5)))
            / 2
            * exp(1j * (s * a / 2 + b / 4 + pi / 4))
        )

    v = [r0, c(1), 1j * (sqrt(2) - 1) * r0, c(-1)]
    psi = [
        [(1j ** (j * ((i - k) % 4))) * v[(i - k) % 4] for i in range(4)]
        for j in range(4)
        for k in range(4)
    ]
    for i, z in enumerate(psi):
        for j, r in enumerate(psi):
            assert (
                abs(
                    abs(sum(x.conjugate() * y for x, y in zip(z, r))) ** 2
                    - (1 if i == j else 1 / 5)
                )
                < 1.0e-12
            )
    return [
        [
            [int(i == j) - x * y.conjugate() for j, y in enumerate(z)]
            for i, x in enumerate(z)
        ]
        for z in psi
    ]


def inverse(a):
    n = len(a)
    R = [r + [int(i == j) for j in range(n)] for i, r in enumerate(a)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(R[k][i]))
        R[i], R[p] = R[p], R[i]
        assert abs(R[i][i]) > 1.0e-11, (i, R[i][i])
        R[i] = [x / R[i][i] for x in R[i]]
        for j in range(n):
            if j == i:
                continue
            f = R[j][i]
            R[j] = [x - f * y for x, y in zip(R[j], R[i])]
    return [z[n:] for z in R]


lo = range(4)


def characters(masks):
    return [[(-1) ** ((w & m).bit_count()) for m in masks] for w in range(16)]


def mul(A, B):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def subtract(X, Y, c=1):
    return [
        [[x - c * y for x, y in zip(r, s)] for r, s in zip(g, p)] for g, p in zip(X, Y)
    ]


# A rounded search direction from Douglas-Rachford projections between
# the compressed low-frequency subspace and the cone Y >= Q on each block.
# Upper triangles in row order, real and imaginary parts for off-diagonals.
# This seed is not trusted. The verification below accepts any valid witness.
seed = [
    [
        822,
        402,
        206,
        -363,
        791,
        -645,
        -266,
        317,
        19,
        538,
        -453,
        -73,
        1147,
        -117,
        738,
        869,
    ],
    [981, 402, 206, -397, 684, -645, -266, 458, 19, 538, -553, 8, 805, -117, 738, 1258],
    [
        1147,
        -117,
        738,
        -363,
        -791,
        19,
        -538,
        869,
        -645,
        266,
        -453,
        73,
        822,
        402,
        206,
        317,
    ],
    [
        805,
        -117,
        738,
        -397,
        -684,
        19,
        -538,
        1258,
        -645,
        266,
        -553,
        -8,
        981,
        402,
        206,
        458,
    ],
    [379, 335, 70, 537, 38, -135, 322, 341, 529, -50, -38, 359, 1053, -184, 601, 466],
    [538, 335, 70, 502, -69, -135, 322, 483, 529, -50, -138, 440, 711, -184, 601, 855],
    [1053, -184, 601, 537, -38, 529, 50, 466, -135, -322, -38, -359, 379, 335, 70, 341],
    [711, -184, 601, 502, 69, 529, 50, 855, -135, -322, -138, -440, 538, 335, 70, 483],
    [
        822,
        -402,
        -206,
        -363,
        791,
        645,
        266,
        317,
        -19,
        -538,
        -453,
        -73,
        1147,
        117,
        -738,
        869,
    ],
    [
        981,
        -402,
        -206,
        -397,
        684,
        645,
        266,
        458,
        -19,
        -538,
        -553,
        8,
        805,
        117,
        -738,
        1258,
    ],
    [
        1147,
        117,
        -738,
        -363,
        -791,
        -19,
        538,
        869,
        645,
        -266,
        -453,
        73,
        822,
        -402,
        -206,
        317,
    ],
    [
        805,
        117,
        -738,
        -397,
        -684,
        -19,
        538,
        1258,
        645,
        -266,
        -553,
        -8,
        981,
        -402,
        -206,
        458,
    ],
    [379, -335, -70, 537, 38, 135, -322, 341, -529, 50, -38, 359, 1053, 184, -601, 466],
    [
        538,
        -335,
        -70,
        502,
        -69,
        135,
        -322,
        483,
        -529,
        50,
        -138,
        440,
        711,
        184,
        -601,
        855,
    ],
    [
        1053,
        184,
        -601,
        537,
        -38,
        -529,
        -50,
        466,
        135,
        322,
        -38,
        -359,
        379,
        -335,
        -70,
        341,
    ],
    [
        711,
        184,
        -601,
        502,
        69,
        -529,
        -50,
        855,
        135,
        322,
        -138,
        -440,
        538,
        -335,
        -70,
        483,
    ],
]


def starting_point(q):
    result = []
    for p, row in zip(q, seed, strict=True):
        it = iter(row)
        z = [[0] * 4 for _ in lo]
        for i in lo:
            for j in range(i, 4):
                z[i][j] = complex(next(it), next(it) if i != j else 0) / 10000
                z[j][i] = z[i][j].conjugate()
        result.append(mul(mul(p, z), p))
    return result


def propose(q, masks):
    f = characters(masks)
    indices = list(product(range(len(masks)), lo, lo))
    B = [
        [
            sum(e[a] * e[b] * p[i][k] * p[n][j] for e, p in zip(f, q)) / 16
            for b, k, n in indices
        ]
        for a, i, j in indices
    ]
    R = inverse(B)

    def solve(A):
        z = [sum(e[a] * p[i][j] for e, p in zip(f, A)) / 16 for a, i, j in indices]
        u = [sum(x * y for x, y in zip(row, z)) for row in R]
        return [
            [[u[16 * a + 4 * i + j] for j in lo] for i in lo] for a in range(len(masks))
        ]

    def remove(A):
        u = solve(A)
        d = [
            [[sum(e[a] * p[i][j] for a, p in enumerate(u)) for j in lo] for i in lo]
            for e in f
        ]
        g = [mul(mul(p, z), p) for p, z in zip(q, d)]
        return subtract(A, g)

    if masks[-2:] == (5, 10):
        return solve(q)
    if masks[-2:] == (5, 9):
        y = remove(starting_point(q))
    else:
        y = remove(q)
        g = subtract(q, y)
        y = subtract(y, remove([mul(p, mul(p, p)) for p in g]), -0.75)
    return R, y


# Gaussian integers. A common denominator is tracked outside each matrix.
S = 10**10


def pair(z):
    return round(z.real * S), round(z.imag * S)


def conj(z):
    return z[0], -z[1]


def prod(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def scale(k, x):
    return k * x[0], k * x[1]


def plus_all(pairs):
    a = b = 0
    for x, y in pairs:
        a += x
        b += y
    return a, b


def mm(X, Y):
    return [
        [plus_all(prod(x, y) for x, y in zip(row, col)) for col in zip(*Y)] for row in X
    ]


def sub(X, Y):
    return [[minus(x, y) for x, y in zip(row, col)] for row, col in zip(X, Y)]


def times(k, X):
    return [[scale(k, x) for x in row] for row in X]


def eye(n, d):
    return [[(d * int(i == j), 0) for j in range(n)] for i in range(n)]


def sq(X):
    return sum(a * a + b * b for row in X for a, b in row)


def hermitian(A):
    M = [
        [pair((x + A[j][i].conjugate()) / 2) for j, x in enumerate(row)]
        for i, row in enumerate(A)
    ]
    assert all(M[i][j] == conj(M[j][i]) for i in range(len(M)) for j in range(len(M)))
    return M


# Independent enclosures for the exact fiducial. An interval (lower,upper)
# denotes [lower/J, upper/J]. The upper endpoint always rounds outwards.
J = 10**20


def integer(n):
    return J * n, J * n


def divide(x, k):
    assert k > 0
    return x[0] // k, -((-x[1]) // k)


def neg(x):
    return -x[1], -x[0]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mult(x, y):
    v = [a * b for a in x for b in y]
    return divide((min(v), max(v)), J)


def root(x):
    assert x[0] >= 0
    return isqrt(J * x[0]), isqrt(J * x[1]) + 1


def inv(x):
    assert x[0] > 0
    return J * J // x[1], J * J // x[0] + 1


def cm(x, y):
    a, b = x
    c, d = y
    return add(mult(a, c), neg(mult(b, d))), add(mult(a, d), mult(b, c))


def half(c):
    return root(divide(add(integer(1), c), 2)), root(divide(add(integer(1), neg(c)), 2))


def enclose(q):
    one = integer(1)
    u = inv(root(integer(5)))
    rt = root(integer(2))
    r0 = divide(mult(root(add(one, neg(u))), inv(root(add(integer(2), neg(rt))))), 2)
    r1 = mult(r0, add(rt, neg(one)))
    ca, sa = half(mult(integer(2), inv(root(add(integer(5), root(integer(5)))))))
    cb, sb = half(half(u)[0])
    v = inv(rt)

    def side(s):
        radius = divide(
            root(add(add(one, u), mult(integer(s), root(add(divide(one, 5), u))))), 2
        )
        return cm(
            (radius, integer(0)), cm((ca, mult(integer(s), sa)), cm((cb, sb), (v, v)))
        )

    fid = [(r0, integer(0)), side(1), (integer(0), r1), side(-1)]
    for w in range(16):
        j, k = divmod(w, 4)
        v = []
        for i in lo:
            m = (i - k) % 4
            x, y = fid[m]
            v.append([(x, y), (neg(y), x), (neg(x), neg(y)), (y, neg(x))][j * m % 4])
        for i, col_index in product(lo, repeat=2):
            x, y = cm(v[i], (v[col_index][0], neg(v[col_index][1])))
            for interval, estimate in zip(
                (add(integer(int(i == col_index)), neg(x)), neg(y)), q[w][i][col_index]
            ):
                assert all(abs(a * S - estimate * J) <= J for a in interval)
    # 32 real components per matrix. Squared Frobenius error <= 32/S^2.
    assert 32 * 10**18 < S * S


def determinant(m):
    if not m:
        return 1, 0
    return plus_all(
        scale(
            (-1) ** j, prod(v, determinant([row[:j] + row[j + 1 :] for row in m[1:]]))
        )
        for j, v in enumerate(m[0])
    )


def positive(m):
    for k in range(1, 5):
        a, b = determinant([row[:k] for row in m[:k]])
        assert b == 0 and a > 0


def inverse_test(q, f, r, limit):
    indices = list(product(range(len(f[0])), lo, lo))
    assert sq(r) < (limit * S) ** 2
    # Denominator 16*S^2 for the rounded compression Gram matrix.
    b0 = [
        [
            plus_all(scale(e[a] * e[b], prod(p[i][k], p[n][j])) for e, p in zip(f, q))
            for b, k, n in indices
        ]
        for a, i, j in indices
    ]
    res = sub(eye(len(indices), 16 * S**3), mm(r, b0))
    assert sq(res) * 10**12 < (16 * S**3) ** 2


def certify(q, projs, masks):
    f = characters(masks)
    inv, trial = propose(projs, masks)
    y = [hermitian(p) for p in trial]
    all_six = len(masks) == 5
    inverse_test(q, f, hermitian(inv), 29 if all_six else 74)
    high = [
        [
            plus_all(scale(e[a], p[i][j]) for e, p in zip(f, y))
            for i, j in product(lo, repeat=2)
        ]
        for a in range(len(masks))
    ]
    assert sq(high) * 10**12 < (4 * S) ** 2
    if all_six:
        assert sum(sq(sub(g, eye(4, S))) for g in y) * 4 < (11 * S) ** 2
    else:
        assert sum(sq(g) for g in y) * 100 < (11 * S) ** 2
    res2 = 0
    for p, g in zip(q, y):
        if all_six:
            z = sub(p, g)
            assert 16 * sq(mm(z, z)) < 9 * S**4
        else:
            # Y0 + (I-Q0) strictly exceeds 1/150 times the identity.
            positive(sub(times(150, sub(g, p)), times(-149, eye(4, S))))
        res2 += sq(sub(mm(mm(p, g), p), times(S * S, g)))
    assert res2 * 10**12 < S**6
    print(
        "Unique with retained pair masks",
        sorted(set((3, 5, 6, 9, 10, 12)) - set(masks)),
    )


def alternative(q, projs, masks):
    # Delta = sum_a f_a U_a / 200. Hermitian coefficients rounded once.
    u = [hermitian(p) for p in propose(projs, masks)]
    h = [
        [[plus_all(scale(s, z[i][j]) for s, z in zip(e, u)) for j in lo] for i in lo]
        for e in characters(masks)
    ]
    for mask in (0, 3, 6, 9, 12):
        for c in range(16):
            for i, j in product(lo, repeat=2):
                assert plus_all(
                    m[i][j] for w, m in enumerate(h) if (w & mask) == c
                ) == (0, 0)
    for p, d in zip(q, h):
        # (I-Q0)/4+Delta > I/10000 by Sylvester's criterion.
        a = sub(times(50, sub(eye(4, S), p)), times(-1, d))
        positive(sub(times(50, a), eye(4, S)))
    assert 64 * sum(sq(x) for x in h) < (200 * S) ** 2
    assert 25 * sum(abs(m[1][1][0]) for m in h) > 200 * S
    # The added pair 13 has exactly zero bias on all four basis inputs.
    for cell in (0, 2, 8, 10):
        for i in lo:
            assert sum(d[i][i][0] for w, d in enumerate(h) if w & 10 == cell) == 0

    # A coherent input (1, i, 1, -i)/2. Numerators use denominator 4*200*S.
    phase = [(1, 0), (0, 1), (1, 0), (0, -1)]

    def expectation(d):
        real, imag = plus_all(
            prod(prod(conj(phase[i]), d[i][j]), phase[j])
            for i, j in product(lo, repeat=2)
        )
        assert imag == 0
        return real

    change = [expectation(d) for d in h]
    denominator = 800 * S
    assert 1000 * sum(map(abs, change)) > 2 * 74 * denominator
    agree = [w for w in range(16) if (w & 10) in (0, 10)]
    gap = sum(change[w] for w in agree)
    assert 1000 * gap > 42 * denominator
    # For the ideal probability sum over eight labels the grid uncertainty
    # is at most 8 * 1e-9 / 4. Keep much larger margins here.
    base = 50 * sum(expectation(sub(eye(4, S), q[w])) for w in agree)
    assert 100000 * base < 42699 * denominator
    assert 100000 * (base + gap) > 46901 * denominator
    print("Ambiguous with pair masks [3, 6, 9, 12]. Basis-state TV exceeds 2%.")
    print(
        "Coherent input TV exceeds 7.4%. Pair 13 agreement increases by more than 4.2 points."
    )


def verify():
    projs = projections()
    q = [hermitian(p) for p in projs]
    enclose(q)
    # The rounded Gram entries check the SIC convention independently.
    projectors = [sub(eye(4, S), block) for block in q]
    for i, p in enumerate(projectors):
        for j, v in enumerate(projectors):
            product_matrix = mm(p, v)
            real, imag = plus_all(product_matrix[k][k] for k in lo)
            assert imag == 0
            assert abs(5 * real - (5 if i == j else 1) * S**2) * 10**8 < 5 * S**2
    high = (7, 11, 13, 14, 15)
    certify(q, projs, high)
    certify(q, projs, high + (5, 9))
    alternative(q, projs, high + (5, 10))
    print("All exact grid inequalities and fiducial enclosures passed.")


if not __debug__:
    raise RuntimeError("Checks require Python assertions. Run without -O.")


if __name__ == "__main__":
    verify()
