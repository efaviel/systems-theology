"""Independent exact checks for the qubit examples and scalar boundary.

Run with Python 3.10 or newer. All ranks use exact elimination. The
exhaustive test uses affine hulls of four Boolean points, independently
of the Fourier argument in the paper. Bits are numbered from the right.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from itertools import combinations, product


def rank(rows):
    """Fraction-free row reduction, including non-integral input."""
    basis = {}
    for row in rows:
        a = list(row)
        for j in range(len(a)):
            if not a[j]:
                continue
            if j not in basis:
                basis[j] = a
                break
            b = basis[j]
            a = [b[j]*x - a[j]*y for x, y in zip(a, b)]
            if len(a) > 11 and all(isinstance(x, int) for x in a):
                factor = gcd(*a)
                if factor > 1:
                    a = [x//factor for x in a]
    return len(basis)


# Coordinates (upper diagonal, lower diagonal, Re and Im of upper right).
ZERO = (0, 0, 0, 0)
UNIT = (1, 1, 0, 0)
X = (1, 0, 0, 0)
Y = (0, 1, 0, 0)
EVEN = (0, 3, 5, 6)
ODD = (7, 1, 2, 4)
B = ((0, 0), (1, 0), (0, 1), (-1, -1))


def scale(t, a):
    return tuple(t*x for x in a)


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def diff(a, b):
    return plus(a, scale(-1, b))


def effect_rank(e):
    a, b, x, y = e
    det = a*b - x*x - y*y
    assert min(a, b, det) >= 0
    return int(e != ZERO) + int(det > 0)


def table(records):
    out = [ZERO]*8
    for w, e in records:
        out[w] = plus(out[w], e)
    return out


def marginal(effects, mask):
    return table((w & mask, e) for w, e in enumerate(effects))


def stats(effects):
    assert marginal(effects, 0)[0] == UNIT
    return sum(map(effect_rank, effects)), rank(effects)


def frame(t):
    # Rows (1, t b)/2. Entries are rational, including the square t^2.
    return [scale(F(1, 4), (1, t*t*(p*p+q*q), t*p, t*q)) for p, q in B]


def exact_pair():
    extras = list(zip((1, 2, 4), frame(1)[1:]))

    def at(cls, share):
        return [(w, scale(share*F(1, 16), X)) for w in cls]

    left = table(at(EVEN, 1) + extras)
    right = table(at(ODD, 1) + extras)
    assert stats(left) == stats(right) == (7, 4)
    assert [sum(e != ZERO for e in t) for t in (left, right)] == [7, 4]
    assert left[0][0] == F(1, 16) and right[0] == ZERO
    for j in range(17):
        t = F(j, 16)
        mid = table(at(EVEN, 1-t) + at(ODD, t) + extras)
        assert stats(mid) == (7 if j in (0, 16) else 11, 4)
        for mask in range(7):
            assert marginal(mid, mask) == marginal(left, mask)
        assert mid[0][0] == (1-t)/16
        assert (mid[0][0] + mid[0][1])/2 == (1-t)/32
    print("Sharp example: 7 rows on each side, 7 versus 4 nonzero words.")
    print("17 points of the ambiguity segment checked, including both endpoints.")


def rank_two_boundary():
    # Upper-right phase z has four possible values on each parity side.
    phase = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    sides = []
    for flip in (False, True):
        terms = []
        for odd, words in enumerate((EVEN, ODD)):
            a, b = (1, 4) if odd ^ flip else (4, 1)
            for w, (p, q) in zip(words, phase):
                terms.append((w, scale(F(1, 20), (a, b, 2*p, 2*q))))
        sides.append(table(terms))
    a, b = sides
    assert stats(a) == stats(b) == (8, 4)
    for mask in range(7):
        assert marginal(a, mask) == marginal(b, mask)
    for w in range(8):
        assert diff(a[w], b[w]) == scale(F(3 if w in EVEN else -3, 20), diff(X, Y))
    print("Eight rows: IC on both sides and rank-two differences at all eight words.")


def noise_example():
    # The fifth row is represented by its effect, so no radical is rounded.
    for q in (2, 3, 4, 10, 100, 1000, 10000):
        t = F(1, q)
        common = [(0, scale(1-t*t, Y))]
        a, b = [table(list(zip(cls, frame(t))) + common) for cls in (EVEN, ODD)]
        assert stats(a) == stats(b) == (5, 4)
        assert sum(abs(x[0]-y[0]) for x, y in zip(a, b)) == 2
        for mask in (3, 5, 6):
            for u, v in zip(marginal(a, mask), marginal(b, mask)):
                # The Loewner inequalities -t I <= u-v <= t I.
                for s in (-1, 1):
                    effect_rank(plus(scale(t, UNIT), scale(s, diff(u, v))))
    print("Instability: 7 rational perturbations, pair TV <= 2t, full TV = 1.")


def quadratic_conditioning():
    """Five-row reference against an unrestricted nine-row competitor.

    In coordinates X=(a,b,u+iv), the Hilbert-Schmidt metric is
    diag(1,1,2,2). Certify the frame floor by exact elimination.
    """
    for denominator in (2, 3, 4, 7, 16, 100, 1000, 10000):
        t = F(1, denominator)
        ref = table(list(zip(EVEN, frame(t))) + [(7, scale(1-t*t, Y))])
        changed = [(w, (a/2, 2*b, u, v)) for w, (a, b, u, v) in zip(EVEN, frame(t))]
        changed += [(w, scale(F(1, 8), X)) for w in ODD]
        changed.append((7, scale(1-2*t*t, Y)))
        alt = table(changed)
        assert stats(ref) == (5, 4) and stats(alt) == (9, 4)
        assert all(isinstance(v, (int, F)) for a in alt for v in a)
        obs = [(a, b, 2*u, 2*v) for a, b, u, v in ref]
        gram = [[sum(z[i]*z[j] for z in obs) -
                 ((t/11)**2 * (1, 1, 2, 2)[i] if i == j else 0)
                 for j in range(4)] for i in range(4)]
        # The real off-diagonal direction also shows sigma <= t.
        assert sum(z[2]**2 for z in obs) <= 2*t*t
        for i in range(4):
            assert gram[i][i] > 0
            for j in range(i+1, 4):
                ratio = gram[j][i] / gram[i][i]
                gram[j] = [a-ratio*b for a, b in zip(gram[j], gram[i])]
        for weight in (F(1), F(1, 3), F(1, 20)):
            comp = [plus(scale(weight, b), scale(1-weight, a)) for a, b in zip(ref, alt)]
            assert stats(comp)[1] == 4
            assert sum(abs(a[0]-b[0]) for a, b in zip(ref, comp))/2 == weight/2
            for mask in range(7):
                for a, b in zip(marginal(ref, mask), marginal(comp, mask)):
                    for sign in (-1, 1):
                        effect_rank(plus(scale(weight*t*t, UNIT), scale(sign, diff(a, b))))
    print("Conditioning: 24 exact cases, sigma >= t/11, panel error <= weight*t^2.")


def symmetric_conditioning():
    """Check the exact floor and the actual maximum cell error independently."""
    cases = 0
    for denom in (4, 5, 8, 10, 22, 100, 1000, 10000):
        tau = F(1, denom)
        def device(alpha):
            r = 1 + alpha
            phases = ((1, 0), (-1, 0), (0, 1), (0, -1))
            return table([(w, (F(1, 4)/r, tau*tau*r, tau*u/2, tau*v/2))
                          for w, (u, v) in zip(EVEN, phases)] +
                         [(w, scale(alpha/(4*r), X)) for w in ODD] +
                         [(7, scale(1-4*tau*tau*r, Y))])
        ref = device(F(0))
        assert stats(ref) == (5, 4)
        obs = [(a, b, 2*u, 2*v) for a, b, u, v in ref]
        gram = [[sum(z[i]*z[j] for z in obs) -
                 (tau**2*(1, 1, 2, 2)[i] if i == j else 0)
                 for j in range(4)] for i in range(4)]
        assert all(gram[i][j] == 0 for i in range(4) for j in (2, 3))
        assert gram[0][0] > 0 and gram[0][0]*gram[1][1] > gram[0][1]**2
        for delta in (F(0), tau**4, tau**2, 3*tau**2, F(3, 4), F(1)):
            alpha = min((1-4*tau**2)/(4*tau**2), delta/(3*tau**2))
            alt = device(alpha)
            assert stats(alt)[1] == 4
            gap = min(1-4*tau**2, delta/(delta+3*tau**2))
            assert sum(abs(a[0]-b[0]) for a, b in zip(ref, alt))/2 == gap
            errors = [diff(a, b) for mask in range(7)
                      for a, b in zip(marginal(ref, mask), marginal(alt, mask))]
            assert all(a == u == v == 0 for a, _, u, v in errors)
            assert max(abs(e[1]) for e in errors) == 3*tau**2*alpha <= delta
            for m in (0, 1, 2, 5, 100, 10000):
                flip = min(F(1), m*delta/2)
                assert max(gap, flip) >= min(1, (m+3+1/tau**2)*delta)/7
            cases += 1
    print(f"Symmetric family: {cases} exact cases, sigma = tau, maximal cell error and TV.")


def counter_sharpness():
    """Both coefficients simultaneously, including either coordinate axis."""
    cases = 0
    for s in (F(1), F(9, 8), F(1, 5), F(1, 100)):
        q = 1 - 3*s*s/4
        extra = [(w, (s*s*a, b, s*x, s*y))
                 for w, (a, b, x, y) in zip(EVEN[1:], frame(1)[1:])]
        for share in (F(0), F(1, 100), F(1, 2), F(3, 4), F(1)):
            c, delta = q*share/4, q*(1-share)/6
            def make(words):
                return table(extra + [(w, scale(c + (7 ^ w).bit_count()*delta, X))
                                      for w in words])
            left, right = make(EVEN), make(ODD)
            assert stats(left) == (7, 4)
            assert stats(right) == (7 if c else 6, 4)
            assert left[7] == ZERO and right[7] == scale(c, X)
            for mask in range(7):
                for w, (a, b) in enumerate(zip(marginal(left, mask), marginal(right, mask))):
                    expected = delta if mask.bit_count() == 2 and w & mask == w else 0
                    assert diff(a, b) in (scale(expected, X), scale(-expected, X))
            tv = sum(abs(x[0]-y[0]) for x, y in zip(left, right))/2
            assert tv == q == 8*(c/2) + 6*delta
            for least in (F(1, 2), F(1, 5), F(1, 100)):
                p = right[7][0]*least + right[7][1]*(1-least)
                assert tv == 4*p/least + 6*delta
            cases += 1
    print(f"Sharp counter: {cases} joint budgets, three probe spectra each.")


def counter_test():
    """The counter at 111 saturates the three-bit bound on the exact segment."""
    left = table([(w, scale(F(1, 16), X)) for w in EVEN]
                 + list(zip((1, 2, 4), frame(1)[1:])))
    assert left[7] == ZERO
    for j in range(17):
        t = F(j, 256)
        candidate = [plus(a, scale(t if w in ODD else -t, X)) for w, a in enumerate(left)]
        assert stats(candidate)[1] == 4
        p_out = sum(candidate[7][:2])/2
        assert sum(abs(a[0]-b[0]) for a, b in zip(left, candidate))/2 == 8*p_out
        assert all(marginal(left, mask) == marginal(candidate, mask) for mask in range(7))
    assert F(31, 32)**95 < F(1, 20) <= F(31, 32)**94
    # Zero unexpected words in 10,000 trials. Evaluate without floating point.
    assert F(9997, 10000)**10000 < F(1, 20)
    assert 8*F(3, 10000) + 6*F(1, 10000) == F(3, 1000)
    print("Counter: 17 saturation checks and both finite-shot claims verified.")


def hermitian(v):
    """Real coordinates for v v*, with v in the Gaussian integers."""
    return tuple(p*p + q*q for p, q in v) + tuple(
        a for (p, q), (r, s) in combinations(v, 2) for a in (p*r + q*s, q*r - p*s))


def spanning_frame(d, k):
    # Work before the common invertible normalization. Centering and scaling
    # by L keep the augmented columns integral. The lower block is positive
    # definite because the centered vectors span the whole lower space.
    r, L = d-1, 2**k
    assert L >= d*d
    pts = [[0j]*r]
    for i in range(r):
        for z in (1, -1, 1j):
            a = [0j]*r
            a[i] = z
            pts.append(a)
    for i, j in combinations(range(r), 2):
        for z in (1, 1j):
            a = [0j]*r
            a[i], a[j] = 1, z
            pts.append(a)
    assert len(pts) == d*d
    pts.extend([[0j]*r]*(L-len(pts)))
    # The literals above represent only 0, +/-1 and i.
    cols = [[(int(z.real), int(z.imag)) for z in col] for col in zip(*pts)]
    for j, col in enumerate(cols):
        p, q = map(sum, zip(*col))
        cols[j] = [(L*x-p, L*y-q) for x, y in col]
        assert tuple(map(sum, zip(*cols[j]))) == (0, 0)
    centered = list(zip(*cols))
    assert rank([hermitian(((1, 0),) + v) for v in centered]) == d*d
    # Use epsilon = 1/q in the general family. Here all common lower
    # directions are grouped at one even word. Multiplication by q^2
    # and a common congruence on both tables preserve the tested identities.
    zero = (0,)*(d*d)
    covariance = tuple(map(sum, zip(*(hermitian(((0, 0),) + v) for v in centered))))
    for q in (4, 32):
        effects = [hermitian(((q, 0),) + v) for v in centered]
        fixed = scale(q*q-1, covariance)
        total = plus(tuple(map(sum, zip(*effects))), fixed)
        assert total == plus((L*q*q,) + zero[1:], scale(q*q, covariance))
        assert rank(effects) == d*d
        assert rank([plus(effects[0], fixed)] + effects[1:]) == d*d
        assert all(a[0] == q*q for a in effects) and fixed[0] == 0
    print(f"d={d}, k={k}: IC frames and centered perturbations span {d*d} dimensions.")

def embedded_sides(n):
    """All constant, copied or complemented coordinates on a 3-cube."""
    sides = set()
    for pattern in product(range(8), repeat=n):
        # 0 and 1 are constant. 2j and 2j+1 are bit j and its complement.
        if len({c//2 for c in pattern if c >= 2}) != 3:
            continue
        def embed(x):
            return sum(((c & 1) ^ (0 if c < 2 else (x >> (c//2-1)) & 1)) << j
                       for j, c in enumerate(pattern))
        sides.add(tuple(sorted(map(embed, EVEN))))
    return sides


@lru_cache(maxsize=4096)
def affine_extension(base, col):
    """Which 3-bit locations can carry each value of a fourth bit?"""
    rows = [b + (y,) for b, y in zip(base, col)]
    return {(p, y) for p in product((0, 1), repeat=3) for y in (0, 1)
            if rank(rows + [(1,) + p + (y,)]) == 4}


def boundary(n):
    """Test every possible four-point positive support without a solver.

    A matching negative law is supported in the affine hull because
    squared affine equations are known from pairs. In affine dimension
    at most two the Boolean hull contains at most four points. In dimension
    three we test the actual quadratic moment matrix on that hull.
    """
    points = list(range(2**n))
    affine = [(1,) + tuple((x >> j) & 1 for j in range(n)) for x in points]
    quadratic = [a + tuple(p*q for p, q in combinations(a[1:], 2)) for a in affine]
    # Cache the affine hyperplane determined by each independent projection.
    projections = list(combinations(range(n), 3))
    proj = [[tuple(a[j+1] for j in J) for a in affine] for J in projections]
    independent = {s for s in combinations(product((0, 1), repeat=3), 4)
                   if rank([(1,) + p for p in s]) == 4}
    found = set()
    tested = 0
    for s in combinations(points, 4):
        tested += 1
        J = next((i for i, p in enumerate(proj)
                  if tuple(sorted(p[x] for x in s)) in independent), None)
        if J is None:
            continue
        # Each omitted coordinate must be affine in the three chosen ones.
        base = tuple((1,) + proj[J][x] for x in s)
        tests = [(j, affine_extension(base, tuple(affine[x][j+1] for x in s)))
                 for j in range(n) if j not in projections[J]]
        hull = [x for x in points if all((proj[J][x], affine[x][j+1]) in allowed
                                         for j, allowed in tests)]
        nullity = len(hull) - rank([quadratic[x] for x in hull])
        if not nullity:
            continue
        assert len(hull) == 8 and nullity == 1
        sides = [tuple(x for x in hull if sum(proj[J][x]) % 2 == p) for p in (0, 1)]
        assert all(sum(quad[x] for x in sides[0]) == sum(quad[x] for x in sides[1])
                   for quad in zip(*quadratic))
        if s in sides:
            found.add(s)
    assert found == embedded_sides(n)
    print(f"{n} readers: {len(found)} of {tested} four-point sets permit a change.")
    return len(found)


if __name__ == "__main__":
    exact_pair()
    rank_two_boundary()
    noise_example()
    quadratic_conditioning()
    symmetric_conditioning()
    counter_test()
    counter_sharpness()
    for d, k in ((2, 2), (3, 4), (4, 4), (5, 5)):
        spanning_frame(d, k)
    assert [boundary(n) for n in (3, 4, 5)] == [2, 40, 520]
