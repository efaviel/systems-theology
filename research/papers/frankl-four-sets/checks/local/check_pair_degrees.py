"""Fraction checks for the inequalities in PairDegrees.tex. No solver or local imports."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

checked = Counter()


def check(label, result, *data):
    if not result:
        raise AssertionError((label, *data))
    checked[label] += 1


def x(d):
    return min(Q(2), Q(7 * d, 3 * d + 4))


def point(w, f, *data):
    check("point tests", 2 * f <= w, *data, w, f)


def edge(w, z, h, *data):
    check("edge tests", 2 * h <= w + z, *data, w, z, h)


def uniform(m, top, total, excluded=(), boosted=False):
    f = Q(total, m)
    for p in range(1, top + 1):
        point(x(p), p * f, m, top, p)
        for q in range(1, p + 1):
            if (p, q) in excluded:
                continue
            z = Q("1.95") if boosted and p == q == 6 else x(p)
            edge(z, z if boosted and p == q == 6 else x(q),
                 (p + q + 1) * f, m, top, p, q)


def three_units():
    uniform(20, 6, 3, boosted=True)
    uniform(18, 5, 3)
    check("boosted weights", 22 * Q("1.95") <= 36 + 5 + x(6))
    check("boosted weights", 19 * Q("1.882") <= 30 + 4 + x(5))
    for d in range(1, 7):
        for h in range(d + 1):
            w = min(Q(2), Q(7 * d + h, 3 * d + 4))
            check("projection weights", 1 <= w <= 2 and (3*d+4)*w <= 7*d+h)
            if h:
                floor = Q(8, 5) if h >= 2 else (Q(3, 2) if d >= 2 else Q(8, 7))
                check("neighbor floors", w >= floor)
    price = Q(".171")
    for p in range(1, 6):
        point(x(p), p * price)
        for q in range(1, p + 1):
            z = Q("1.882") if p == q == 5 else x(p)
            edge(z, z if p == q == 5 else x(q), (p + q + 1)*price)
    for t, m in [(1, 18), (1, 19), (2, 19)]:
        for j in range(t):
            check("remaining mass", (3 - Q(".95")*t)/(m - 6*t + j) <= price)
            for leaves in range(3, 7-j):
                f = (Q(".95") - Q(".1")*(6 - j - leaves))/leaves
                check("pendant masses", 0 <= f <= Q(".25"))
                point(x(1), f)
                edge(x(1), x(6), Q(".95") + 2*f)
        for p in range(2, 6):
            edge(x(6), x(p), Q("1.15")+(p-1)*price)
    point(x(6), Q(".95"))
    edge(x(6), x(6), Q("1.90"))


def two_units():
    uniform(11, 4, 2)
    uniform(12, 5, 2)
    uniform(13, 6, 2, ((6, 6),))
    # Each bound for unnamed vertices uses only the degree, except for
    # the fourth row where no vertex of degree five sees a four or five.
    table = [
        (11, 5, 0, 0, 0, ".17", 0, "23/120", 4),
        (11, 5, 5, 0, 0, ".18", ".18", ".20", 3),
        (11, 5, 5, 1, 0, ".205", ".205", ".18", 4),
        (12, 6, 0, 0, 0, ".15", 0, "11/60", 5),
        (12, 6, 5, 1, ".10", ".16", ".185", ".18", 4),
        (13, 6, 6, 1, 0, ".17", ".17", ".15", 4),
    ]
    for row, (m, du, dv, j, uv, u, v, b, top) in enumerate(table, 1):
        uv, u, v, b = map(Q, (uv, u, v, b))
        largest = max(u, v, b)
        fu, fv = (du-j)*u+uv, (dv-j)*v+uv if dv else 0
        check("row totals", fu+fv-uv+(m-du-dv+j)*b == 2, row)

        def cap(p):
            return p*largest if row != 3 else p*b+(u-b)*min(p, 2)

        for p in range(1, top+1):
            point(x(p), cap(p), row, p)
            for q in range(1, p+1):
                if row == 4 and p == 5 and q >= 4:
                    continue
                edge(x(p), x(q), cap(p)+cap(q)+b, row, p, q)
        if j:
            edge(x(du), x(dv), fu+fv+uv, row)
        for d, a, f in ((du, u, fu), (dv, v, fv)):
            if not d:
                continue
            point(x(d), f)
            for p in range(1, min(top, 4)+1):
                paid = cap(p) if row == 3 else a+(p-1)*largest
                edge(x(p), x(d), paid+f+a, row, d, p)


def order_bound():
    w = [Q(0), Q(0), Q(20, 13), Q(22, 13), Q(9, 5)]
    for d in range(2, 9):
        base = w[3] if d == 2 else w[2]
        check("tip tests", (3*d+4)*w[min(d, 4)] <= d*(6+base))
    check("tip tests", 3*w[2]+2*w[3] >= 8 and 6*w[2] >= 8)
    for missing in (0, 1, 2):
        f = Q(2, 8+missing)
        for p, q, a, b in product(range(1, 5), range(1, 5), range(2), range(2)):
            if not (2 <= p+a <= 4 and 2 <= q+b <= 4 and 2-a-b <= missing):
                continue
            point(w[p+a], p*f)
            point(w[q+b], q*f)
            edge(w[p+a], w[q+b], (p+q+1)*f, missing, p, q, a, b)
    for p in range(1, 4):
        point(x(p), Q(p, 4))
        for q in range(1, 4):
            if p+q <= 5:
                edge(x(p), x(q), Q(p+q+1, 4))
    point(Q("1.8"), Q(2, 3))
    point(Q("1.95"), Q(13, 15))
    edge(Q("1.8"), Q("1.95"), Q(28, 15))
    edge(Q("1.95"), Q("1.95"), Q(29, 15))


def sixes():
    check("boosted weights", 19*Q("1.88") <= 34 + x(6))
    for h, b in product(range(3), range(2)):
        if not h+b:
            continue
        f = Q(".17")*h + Q(".30")*b
        point(x(h+b), f)
        if h:
            edge(x(6), x(h+b), Q(".85")+Q(".17")+f)
        if b:
            point(x(h+b), f+Q(".15"))
    for t, l, B, f, values in [
        (2, 6, Q(".95"), Q(11, 60), (Q(1, 228), Q(37, 3300), Q(17, 150))),
        (3, 1, Q(".90"), Q(".30"), (Q(1, 5), Q(101, 440), Q(1, 10))),
    ]:
        check("row totals", t*B + l*f == 3)
        for pendant in range(3, 7):
            for other_sixes in range(min(6-pendant, t-1)+1):
                share = (B-Q(".10")*(6-pendant-other_sixes))/pendant
                point(x(1), share)
                edge(x(6), x(1), B+2*share)
        slack = {}
        for h, p in product(range(t+1), range(l+1)):
            if 1 <= h+p <= 5:
                w = Q("1.88") if h+p == 5 and h else x(h+p)
                slack[h, p] = w/2 - Q(".10")*h - f*p
        s1 = min(slack.values())
        s2 = min(s+x(6)/2-B-Q(".10") for (h,p), s in slack.items() if h)
        s3 = min(s+z-f for (h,p), s in slack.items() for (k,q), z in slack.items()
                 if p and q and p+q <= l+1)
        check("supplement table", values == (s1, s2, s3) and min(values) >= 0)


def six_intermediate():
    check("seventeen receipts", 3*Q(8, 7)+2*Q(3, 2)+Q(22, 13) > 8)
    point(x(6), Q(".95"))
    point(x(1), Q(".95")/4)
    edge(x(6), x(1), Q("1.425"))
    w = {2: Q("1.5"), 3: Q("1.5"), 4: Q(15, 8), 5: Q(75, 38)}
    for d in range(2, 6):
        check("boosted weights", (3*d+4)*w[d] <= Q("7.5")*d)
        point(w[d], d*Q("2.05")/11)
        for z in range(2, d+1):
            if (d, z) != (5, 5):
                edge(w[d], w[z], (d+z+1)*Q("2.05")/11)
    uniform(17, 5, 3, ((5, 5),))
    f, eps = Q(3, 17), Q(16, 323)
    check("boosted weights", 19*11*f <= 31+x(5)+3*x(2))
    for i,j in product(range(2), repeat=2):
        first = 11*f if not i else x(5)
        second = 11*f if not j else x(5)
        shared = f-(i+j)*eps
        check("mass transfer", shared > 0)
        edge(first, second, 10*f+shared)
    for pendant in range(2, 6):
        share = f+(5-pendant)*eps/pendant
        point(x(1), share)
        edge(x(5), x(1), 5*f+2*share)


def covers():
    score = lambda e, a, b, c: e + Q(4*a, 7) + Q(11*b, 13) + Q(24*c, 25)
    valid = set()
    for e, a, b, c in product(range(3), range(8), range(8), range(8)):
        s = a+b+c
        if score(e, a, b, c) >= 4:
            continue
        check("deficient scores", s <= 6)
        if e+s == 6:
            check("overlap limits", (e == 1 and a == 5) or (e == 0 and b+2*c <= 2))
        if s >= 5:
            check("incidence limits", e-a+c <= (0 if s == 5 else -4))
            valid.add((s, e, a, c))
    listing = {(5, 1, 5, 0), (5, 0, 1, 0), (6, 0, 4, 0)}
    listing |= {(5, 0, a, c) for a in (2, 3, 4, 5) for c in range(min(2, 5-a)+1)}
    listing |= {(6, 0, a, c) for a in (5, 6) for c in range(7-a)}
    check("full score table", listing == valid, listing ^ valid)
    for k in range(3, 9):
        a, c = (0, 4) if k <= 5 else ((3, 2) if k <= 7 else (5, 1))
        check("witness", score(0, a, 0, c) < 4 and k >= 3+a)
        for s, e, z, h in valid:
            for j in (0, 1):
                check("combined bound", min(s-j, 2*k-6+j+e-z+h) <= a+c)


if __name__ == "__main__":
    order_bound()
    three_units()
    two_units()
    sixes()
    six_intermediate()
    covers()
    for key in sorted(checked):
        print(key, checked[key])
    print("All checks", sum(checked.values()))
