"""Exact checks for the fifth statistic in paired binary records.

Run with Python 3.10 or later. Inputs are fractions. The two- and three-row
tests are complete under the measurement convention in fifth-statistic.md.
A supplied sector split certifies feasibility without a numerical optimizer.
"""
from fractions import Fraction as F
from itertools import product


def sectors(a, b, d, r):
    return ((1-d, 1-r, 1-a-b), (d, r, a-b))


def allowed(a, b, d, r):
    return all(0 <= x <= 1 for x in (a, b, d, r)) and all(
        k*k <= p*q for p, q, k in sectors(a, b, d, r)
    )


def ellipse(det, x, z, k, u):
    """Test positive semidefiniteness of det I + vv^T - ww^T."""
    a, b, c = det+x*x-k*k, x*z-k*u, det+z*z-u*u
    return det >= 0 and a >= 0 and c >= 0 and a*c >= b*b


def four_witness(a, b, d, r, t, s, u):
    """s is the real agreement overlap. u is its contribution to t."""
    if not allowed(a, b, d, r):
        return False
    for (p, q, k), x, v in zip(sectors(a,b,d,r), (s,-s), (u,t-u)):
        if not ellipse(p*q-x*x, x, (p-q)*F(1,2), k, v):
            return False
    return True


def three(a, b, d, r, t):
    if not allowed(a, b, d, r):
        return False
    data = sectors(a,b,d,r)
    for j, (p,q,k) in enumerate(data):
        if p+q > 1:
            continue
        z = (p-q)*F(1,2)
        for sign in (-1,1):
            if ellipse(1-p-q, sign*k, z, data[1-j][2], t-sign*z):
                return True
    return False


def two(a,b,d,r,t):
    if not allowed(a,b,d,r):
        return False
    k0, k1 = 1-a-b, a-b
    if d == r and d in (0,1):
        return k0*k0+k1*k1+t*t <= 1
    if d+r != 1:
        return False
    z = (r-d)*F(1,2)
    return any(k1 == -i*j*k0 and t == (i-j)*z for i,j in product((-1,1),repeat=2))


def physical_cases():
    """Construct exact two-column isometries independently of the ellipse test."""
    checks = 0
    # A Householder reflection gives orthogonal columns. Rephase the second
    # column by a unit complex number with the indicated real part.
    for n in (2, 3, 4):
        v = range(1, n + 1)
        scale = F(2, sum(i*i for i in v))
        x = [int(i == 1) - scale*i for i in v]
        y = [int(i == 2) - 2*scale*i for i in v]
        assert sum(p*p for p in x) == sum(q*q for q in y) == 1
        assert sum(p*q for p, q in zip(x, y)) == 0
        for real in (0, F(3, 5), 1):
            rows = [(p*p, q*q, real*p*q) for p, q in zip(x, y)]
            for labels in product(((0, 1), (0, -1), (1, 1), (1, -1)), repeat=n):
                d, r, s = 0, 0, 0
                u, k = [0, 0], [0, 0]
                for (j, sign), (p, q, cross) in zip(labels, rows):
                    if j == 1:
                        d += p
                        r += q
                    else:
                        s += cross
                    k[j] += sign*cross
                    u[j] += sign*(p-q)/2
                a, b = (1-k[0]+k[1])/2, (1-k[0]-k[1])/2
                t = sum(u)
                assert four_witness(a, b, d, r, t, s, u[0])
                if n <= 3:
                    assert three(a, b, d, r, t)
                if n == 2:
                    assert two(a, b, d, r, t)
                checks += 1
    return checks


def check():
    # Independent projection check. Forget t and recover the paper's row counts.
    feasible = 0
    for a,b,d,r in product((F(i,16) for i in range(17)), repeat=4):
        if not allowed(a,b,d,r):
            continue
        feasible += 1
        slabs = sectors(a,b,d,r)
        # The first coordinate of each ellipse has radius sqrt(det+x^2).
        can_three = any(p+q <= 1 and slabs[1-j][2]**2 <= 1-p-q+k*k
                        for j,(p,q,k) in enumerate(slabs))
        can_two = any(two(a,b,d,r,t) for t in (0,r-d,d-r))
        m, c = (d+r)/2, a+b-2*a*b
        old = 2 if m in (0,1) or m == c == F(1,2) else (
            4 if (m-c)*(m-F(1,2)) < 0 else 3)
        assert old == (2 if can_two else 3 if can_three else 4)
    assert feasible == 20489
    # Two examples, including a case missed by a test using d, r and t alone.
    balanced = F(1,5),F(1,2),F(1,2),F(1,2)
    assert two(*balanced,0) and not three(*balanced,F(4,5))
    assert four_witness(*balanced,F(4,5),0,F(2,5))
    strict = F(1,4),F(1,4),F(3,8),F(3,8)
    assert three(*strict,0) and not two(*strict,0)
    assert not three(*strict,F(1,4)) and four_witness(*strict,F(1,4),0,0)
    assert F(1,4)**2 <= abs(1-strict[2]-strict[3])
    checks = 0
    for a,b,d,r,t in product((F(i,8) for i in range(9)),repeat=5):
        if not allowed(a,b,d,r):
            continue
        assert not two(a,b,d,r,t) or three(a,b,d,r,t)
        if three(a,b,d,r,t):
            assert t*t <= abs(d-r)*abs(t)+abs(1-d-r)
        assert three(a,b,d,r,t) == three(a,b,d,r,-t)
        assert two(a,b,d,r,t) == two(a,b,d,r,-t)
        checks += 1
    assert checks == 12537
    physical = physical_cases()
    assert physical == 1008
    print(f"{physical:,} physical cases, {feasible:,} original feasible tuples, {checks:,} response checks, both examples passed")


if __name__ == "__main__":
    check()
