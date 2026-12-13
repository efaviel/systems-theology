"""Exact joint feasibility for any number of exchangeable binary readers.

Run python -B -m tools.research.panels N error ordinary phase, or use
'horizon' in place of N for the smallest impossible panel. The witness
stores total masses per minority count. No cuts or amplitudes are expanded.
"""

import argparse
import json
from fractions import Fraction as F
from itertools import product
from math import isqrt

if __package__:
    from .records import rational
else:
    from records import rational


def rates(a, d, r):
    values = tuple(map(rational, (a, d, r)))
    if any(x < 0 or x > 1 for x in values):
        raise ValueError("Each rate must lie in [0,1]")
    return values


def knot(n, k):
    """Squared average of signs when k of n readers are in the minority."""
    return F((n - 2*k)**2, n*n)


def moments(n, a, d, r):
    if type(n) is not int or n < 2:
        raise ValueError("A panel needs at least two readers")
    a, d, r = rates(a, d, r)
    scale = F(2*(n-1), n)
    return (1-2*a)**2, 1-scale*d, 1-scale*r


def bracket(n, x):
    # Smallest integer at least n*sqrt(x), computed without floating point.
    root = 1+isqrt((n*n*x.numerator-1)//x.denominator) if x else 0
    upper = min(n//2-1, (n-root)//2)
    return upper, upper+1


def mixture(n, pair, x):
    i, j = pair
    b, c = knot(n, i), knot(n, j)
    return {i: (x-c)/(b-c), j: (b-x)/(b-c)}


def within(t2, first, second):
    """Compare sqrt(t2) to the sum of two nonnegative square roots."""
    gap = t2 - first - second
    return gap <= 0 or gap**2 <= 4*first*second


def solve(n, a, d, r):
    """Return a constant size certificate for the sharp bias limit or an arm obstruction."""
    t2, ordinary, phase = moments(n, a, d, r)
    x, y = sorted((ordinary, phase))
    ends = (0, n//2)
    low = knot(n, ends[1])
    if x < low:
        return dict(feasible=False, regime="arm", arm="ordinary" if ordinary < low else "phase",
                    maximumRate=str(F(2*(n//2)*(n-n//2), n*(n-1))))
    near = bracket(n, x)
    b, c = (knot(n, k) for k in near)
    # Work with X*Y, including X=0. The two endpoints are the least
    # and greatest possible second moments at fixed first moment X.
    lower, upper = (b+c)*x-b*c, (1+low)*x-low
    if lower <= x*y <= upper:
        regime = "plateau"
        # Tilt by 1-s. The remaining mean z lies below the first
        # nonconstant knot. Two adjacent knots and unanimity suffice.
        p = {}
        if x < 1:
            z = x*(1-y)/(1-x)
            tilted = mixture(n, bracket(n, z), z)
            p = {k: (1-x)*v/(1-knot(n, k)) for k, v in tilted.items() if v}
        p[0] = 1-sum(p.values(), F(0))
        q = ({k: knot(n, k)*value/x for k, value in p.items()} if x
             else mixture(n, ends, y))
        limit = (x, F(0))
    else:
        regime, pair = ("adjacent", near) if x*y < lower else ("endpoints", ends)
        p, q = mixture(n, pair, x), mixture(n, pair, y)
        limit = tuple(knot(n, k)*p[k]*q[k] for k in pair)
    if phase < ordinary:
        p, q = q, p
    support = [dict(minority=k, ordinary=str(p.get(k, 0)), phase=str(q.get(k, 0)))
               for k in sorted(p.keys() | q.keys()) if p.get(k) or q.get(k)]
    return dict(feasible=within(t2, *limit), regime=regime,
                support=support, squaredTerms=list(map(str, limit)), squaredBias=str(t2))


def verify(n, a, d, r, answer):
    """Check the masses and optimality conditions without reconstructing a solution.

    The adjacent case uses the sign of the secant slopes. The endpoint
    case reverses the sign. On the plateau we check equality in Cauchy.
    """
    t2, ordinary, phase = moments(n, a, d, r)
    try:
        if type(answer["feasible"]) is not bool:
            return False
        if answer["regime"] == "arm":
            bound = F(2*(n//2)*(n-n//2), n*(n-1))
            observed = {"ordinary": rational(d), "phase": rational(r)}
            return (not answer["feasible"] and observed[answer["arm"]] > bound
                    and rational(answer["maximumRate"]) == bound)
        rows = answer["support"]
        if not 1 <= len(rows) <= 3 or rational(answer["squaredBias"]) != t2:
            return False
        keys = [v["minority"] for v in rows]
        if any(type(k) is not int or not 0 <= k <= n//2 for k in keys) or keys != sorted(set(keys)):
            return False
        knots = [knot(n, k) for k in keys]
        arms = []
        for arm, target in (("ordinary", ordinary), ("phase", phase)):
            values = [rational(v[arm]) for v in rows]
            if min(values) < 0 or sum(values) != 1 or sum(s*w for s, w in zip(knots, values)) != target:
                return False
            arms.append(values)
        x, y = sorted((ordinary, phase))
        p, q = arms if ordinary <= phase else arms[::-1]
        triples = list(zip(knots, p, q, strict=True))
        if answer["regime"] == "plateau":
            if not all(s*u == x*v for s, u, v in triples):
                return False
            limit = (x, F(0))
        else:
            b, c = knots
            sign = x*(b+c-y)-b*c
            if answer["regime"] == "adjacent":
                if keys[1] != keys[0]+1 or sign <= 0:
                    return False
            elif answer["regime"] == "endpoints":
                if keys != [0, n//2] or sign >= 0:
                    return False
            else:
                return False
            limit = tuple(s*u*v for s, u, v in triples)
        return (tuple(map(rational, answer["squaredTerms"])) == limit
                and answer["feasible"] == within(t2, *limit))
    except (TypeError, KeyError, ValueError, ZeroDivisionError):
        return False


def bounds(n, lower, upper):
    """Exact existential and universal decisions for closed boxes of symmetric rates.

    Each endpoint is a triple (error, ordinary, phase). The existential
    answer also covers heterogeneous entries sharing these respective bounds.
    """
    lo, hi = rates(*lower), rates(*upper)
    if any(x > y for x, y in zip(lo, hi, strict=True)):
        raise ValueError("Each lower endpoint must be at most its upper endpoint")
    # The set of feasible rate triples is convex. Every vertex suffices
    # for the universal check. A box may meet that set only in its interior.
    counterexample = next((v for v in product(*zip(lo, hi, strict=True))
                           if not solve(n, *v)["feasible"]), None)
    result = dict(allSymmetric=counterexample is None, some=False)
    if counterexample is not None:
        result["infeasibleRates"] = list(map(str, counterexample))

    a = min(max(F(1, 2), lo[0]), hi[0])
    _, dmax, rmax = moments(n, *lo)
    _, dmin, rmin = moments(n, *hi)
    low = knot(n, n//2)
    if min(dmax, rmax) < low:
        result["obstruction"] = "arm"
        return result
    # Maximize the smaller of the two upper moments, then choose the
    # other arm as close to the Cauchy equality interval as permitted.
    x, top = sorted((dmax, rmax))
    bottom = max(low, rmin if dmax <= rmax else dmin)
    b, c = (knot(n, i) for i in bracket(n, x))
    aim = b+c-b*c/x if x else low
    y = min(max(aim, bottom), top)
    m, v = (x, y) if dmax <= rmax else (y, x)
    scale = F(2*(n-1), n)
    best = (a, (1-m)/scale, (1-v)/scale)
    certificate = solve(n, *best)
    if (not all(left <= z <= right for left, z, right in zip(lo, best, hi, strict=True))
            or not verify(n, *best, certificate)):
        raise ArithmeticError("Invalid interval witness")
    result.update(some=certificate["feasible"], bestRates=list(map(str, best)),
                  bestCertificate=certificate)
    return result


def horizon(a, d, r):
    """Return the first rejected size or None for extendibility to every finite size."""
    a, d, r = rates(a, d, r)
    loss = 2*max(d, r)
    deficit = (1-2*a)**2 - (1-loss)
    if deficit <= 0:
        return None
    # Any n above loss/deficit violates the one-arm bound. Restriction
    # of a feasible panel to any subset preserves all three rates.
    good, bad = 1, loss//deficit+1
    while good+1 < bad:
        mid = (good+bad)//2
        if solve(mid, a, d, r)["feasible"]:
            good = mid
        else:
            bad = mid
    return bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", help="reader count or horizon")
    parser.add_argument("error")
    parser.add_argument("ordinary")
    parser.add_argument("phase")
    parser.add_argument("--upper", nargs=3, metavar=("ERROR", "ORDINARY", "PHASE"),
                        help="Use the positional rates as lower bounds and supply upper bounds")
    args = parser.parse_args()
    try:
        data = rates(args.error, args.ordinary, args.phase)

        def checked(n):
            answer = solve(n, *data)
            if not verify(n, *data, answer):
                raise ArithmeticError("Panel certificate did not replay")
            return answer

        if args.upper:
            if args.size == "horizon":
                parser.error("--upper needs a fixed reader count")
            result = bounds(int(args.size), data, args.upper)
        elif args.size == "horizon":
            n = horizon(*data)
            result = dict(firstImpossible=n, allFiniteSizes=n is None)
            if n is not None:
                result["rejected"] = checked(n)
                if n > 2:
                    result["lastFeasible"] = checked(n-1)
        else:
            result = checked(int(args.size))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
