"""Exact distance bounds for finite readers. Only Python's standard library is needed.

A primal table bounds distance from above. A separating hyperplane with
one two-by-two PSD test for each coloring gives the lower bound. Coefficients
can come from any source. Floating point decisions are never trusted.
"""
from fractions import Fraction as F
from itertools import combinations

if __package__:
    from .records import verify_cells
else:
    from records import verify_cells


def exact(values):
    if any(type(x) not in (int, F, str) for x in values):
        raise TypeError("Use integers, rational strings or Fraction")
    return tuple(map(F, values))


def signs(mask, n):
    return tuple(1 - 2*((mask >> i) & 1) for i in range(n))


def cuts(mask, n):
    return tuple((1-a*b)//2 for a, b in combinations(signs(mask, n), 2))


def dot(xs, ys):
    return sum(x*y for x, y in zip(xs, ys, strict=True))


def bound(n, observed, normal, caps, cells):
    """Order a_i, d_ij, r_ij, pairs lexicographic. All perturbations are absolute."""
    y, w = exact(observed), exact(normal)
    if n < 1 or len(y) != n*n or len(w) != n*n or not any(w) or min(y) < 0 or max(y) > 1:
        raise ValueError("Invalid rates or supporting normal")
    beta, gamma = exact(caps)
    k = n + n*(n-1)//2
    for mask in range(1 << (n-1)):
        delta = cuts(mask, n)
        left = beta - dot(w[n:k], delta)
        right = gamma - dot(w[k:], delta)
        coupling = dot(w[:n], signs(mask, n))/2
        if min(left, right) < 0 or coupling**2 > 4 * left * right:
            raise ValueError(f"Dual witness fails at mask {mask}")
    lower = (dot(w, y) - sum(w[:n])/2 - beta - gamma)/sum(map(abs, w))
    if len(cells) != 1 << (n-1):
        raise ValueError("Supply exactly one row per complementary pair")
    rows = {m: exact(row) for m, row in enumerate(cells)}
    a = [(1-sum(signs(m,n)[i]*u for m, (_,_,u) in rows.items()))/2 for i in range(n)]
    d, r = [[sum(cuts(m,n)[j]*row[t] for m,row in rows.items()) for j in range(k-n)] for t in (0,1)]
    if not verify_cells(a, d, r, rows):
        raise ValueError("The proposed nearby table fails its signed cell test")
    actual = tuple(a+d+r)
    upper = max(abs(x-b) for x,b in zip(actual, y, strict=True))
    if lower > upper:
        raise ArithmeticError("Incompatible bounds")
    return max(F(0), lower), upper, actual


# Search used Clarabel 0.11.1, with the cone (p+q,p-q,2u) for each cell,
# two mass normalizations and one two-sided absolute tolerance per rate.
# These integers, corrected slightly toward the interior, are all that the
# independent verification below consumes.
RATES = tuple(F(x,32) for x in (8,12,13,6, 14,22,15,18,21,11, 15,17,11,22,10,20))
NORMAL = (-18471512239594,-9398511657840,-9864431121410,-18005592776093,
          -465761086351,6593904951367,2580541076238,-4621775867871,8655214568085,-3683578948479,
          472844160682,2182094396003,7139023468109,4603341871289,777709613397,2484162191963)
CAPS = (13207884727809+200,14702169349059+200)
P = (8794167597216,12789479849897,16497184955683,26961462491409,13372184955887,1872702829,15044167596986,6539479850094)
Q = (7900354315054,11723703343524,17973703343620,484944103570,36723703343350,12984944103653,3609944103800,8598703343430)
U = (8335288832671,12245001742685,17219625675343,1659673537627,22160238116309,-155938903338,7369437163993,-7498736376974)


def nearby():
    eps = F(1, 10**10)
    return [((1-eps)*p/sum(P) + eps/8, (1-eps)*q/sum(Q) + eps/8, (1-eps)*u/10**14)
            for p,q,u in zip(P,Q,U,strict=True)]


if __name__ == "__main__":
    lo, hi, _ = bound(4, RATES, NORMAL, CAPS, nearby())
    print("Certified lower and upper bounds on the common absolute error")
    print(lo, hi)
    print(f"{float(lo):.13f} to {float(hi):.13f}")
