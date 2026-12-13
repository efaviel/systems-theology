"""Exact certificates for four binary readers of a common quantum instrument.

Supply 4 calibration errors followed by 6 ordinary and 6 phase disagreements,
each in pair order 01,02,03,12,13,23. Use fractions, integers or decimal strings.
The last reader is fixed at zero. Cell m uses bit i for reader i.

YES contains eight rational (p,q,u) cells. NO supplies an empty classical arm
interval or a breadth-first cover by strict support inequalities. UNKNOWN is
not a certificate. Increase --bits or --max-boxes to refine a search.
"""
import argparse
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import gcd, isqrt
import sys

if __package__:
    from .records import dot, verify_cells
else:
    from records import dot, verify_cells


PAIRS = tuple(combinations(range(4), 2))
COLUMNS = tuple(tuple(1 - 2 * ((m >> i) & 1) for i in range(4)) for m in range(8))
PARITY = tuple((-1) ** m.bit_count() for m in range(8))
EXAMPLE = tuple(tuple(F(n, 32) for n in row) for row in (
    (8, 12, 13, 6),
    (14, 22, 15, 18, 21, 11),
    (15, 17, 11, 22, 10, 20),
))
CONFLICT = (
    tuple(F(x, 64) for x in (30, 14, 15, 20)),
    tuple(F(x, 32) for x in (16, 17, 8, 15, 12, 13)),
    tuple(F(x, 32) for x in (24, 18, 16, 12, 14, 20)),
)


def _det3(x, y, z):
    a, b, c = x
    d, e, f = y
    g, h, i = z
    return a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)


def normals():
    """Primitive normals up to sign from every independent column triple."""
    result = set()
    for triple in combinations(COLUMNS, 3):
        v = tuple((-1)**k * _det3(*(x[:k] + x[k+1:] for x in triple)) for k in range(4))
        scale = gcd(*v)
        if scale:
            if next(x for x in v if x) < 0:
                scale = -scale
            result.add(tuple(x // scale for x in v))
    return tuple(sorted(result))


NORMALS = normals()
PROJECTIONS = tuple(tuple(dot(n, s) for s in COLUMNS) for n in NORMALS)
ABS_PROJECTIONS = tuple(tuple(map(abs, row)) for row in PROJECTIONS)


def _rational(x):
    if isinstance(x, (bool, float)) or not isinstance(x, (int, str, F)):
        raise TypeError("Use integer, fraction or decimal strings for exact arithmetic")
    return F(x)


def _vector(values, size):
    if isinstance(values, (str, bytes, dict)):
        raise TypeError("Each vector must be a sequence of exact numbers")
    v = tuple(map(_rational, values))
    if len(v) != size:
        raise ValueError(f"Expected {size} entries")
    return v


def _rates(values, size):
    v = _vector(values, size)
    if any(x < 0 or x > 1 for x in v):
        raise ValueError("All rates must lie in [0,1]")
    return v


def _inputs(errors, ordinary, phase):
    return _rates(errors, 4), _rates(ordinary, 6), _rates(phase, 6)


def _arm(rates):
    # The six measured moments are the six nonconstant sign products of
    # degree at most two. The sole unmeasured coefficient multiplies parity.
    corr = tuple(1 - 2*d for d in rates)
    middle = tuple((1 + dot(corr, (s[i] * s[j] for i, j in PAIRS))) / 8 for s in COLUMNS)
    # Recenter so the parameter is exactly the mass of mask zero.
    base = tuple(x - sign * middle[0] for x, sign in zip(middle, PARITY))
    return base, (max(-x for x, s in zip(base, PARITY) if s > 0),
                  min(x for x, s in zip(base, PARITY) if s < 0))


def arm_interval(rates):
    """Range of the unanimous cell. Reversed endpoints certify infeasibility."""
    return _arm(_rates(rates, 6))[1]


def _at(base, x):
    return tuple(c + s*x for c, s in zip(base, PARITY))


def arm_law(rates, unanimous):
    """Recover all eight arm probabilities from the six rates and p[0]."""
    base, (lo, hi) = _arm(_rates(rates, 6))
    x = _rational(unanimous)
    if not lo <= x <= hi:
        raise ValueError("Unanimous probability outside the feasible interval")
    return _at(base, x)


def _sqrt(x, scale):
    # Exact rational roots keep rational boundary witnesses accessible.
    n, d = x.numerator, x.denominator
    a, b = isqrt(n), isqrt(d)
    if a*a == n and b*b == d:
        return F(a, b), F(a, b)
    k = isqrt((n * scale * scale) // d)
    return F(k, scale), F(k+1, scale)


def sqrt_bounds(x, bits=48):
    """Closed rational enclosure of sqrt(x), width at most 2^(-bits)."""
    if type(bits) is not int or bits < 1:
        raise ValueError("bits must be a positive integer")
    return _sqrt(_rational(x), 1 << bits)


def support_bounds(errors, ordinary, phase, p0, q0, *, bits=48):
    """Map each primitive normal to (lower support, required, upper support).

    A lower bound at least the requirement certifies this direction.
    An upper bound strictly below the requirement excludes this point.
    """
    a, d, r = _inputs(errors, ordinary, phase)
    target = tuple(1-2*x for x in a)
    p, q = arm_law(d, p0), arm_law(r, q0)
    lo, hi = zip(*(sqrt_bounds(x*y, bits) for x, y in zip(p, q)))
    return {n: (dot(w, lo), abs(dot(n, target)), dot(w, hi))
            for n, w in zip(NORMALS, ABS_PROJECTIONS)}


def _witness(target, p, q, scale):
    # Shorten every segment using a lower bound. At each step subtract one
    # segment and choose a coefficient that leaves the residual in the rest.
    radii = [_sqrt(x*y, scale)[0] for x, y in zip(p, q)]
    need = [dot(n, target) for n in NORMALS]
    room = [dot(w, radii) for w in ABS_PROJECTIONS]
    if any(abs(t) > h for t, h in zip(need, room)):
        return None
    cells = []
    for j, bound in enumerate(radii):
        lower, upper = -bound, bound
        for i, row in enumerate(PROJECTIONS):
            k = row[j]
            if k:
                room[i] -= abs(k)*bound
                center, width = need[i]/k, room[i]/abs(k)
                lower, upper = max(lower, center-width), min(upper, center+width)
        if lower > upper:
            raise ArithmeticError("Inconsistent residual support constraints")
        u = (lower+upper)/2
        cells.append([str(p[j]), str(q[j]), str(u)])
        for i, row in enumerate(PROJECTIONS):
            need[i] -= u * row[j]
    if any(need):
        raise ArithmeticError("Residual signed mass after reconstruction")
    return cells


def _mid(interval):
    return (interval[0] + interval[1])/2


def _split(box, axis):
    lo, hi = box[axis]
    if lo >= hi:
        raise ValueError("Cannot split a point")
    mid = (lo + hi)/2
    return tuple(box[:axis] + (part,) + box[axis+1:] for part in ((lo, mid), (mid, hi)))


def _coarse(x, y):
    if y > 2*x:
        return F(2)
    if x > 2*y:
        return F(1, 2)
    return F(1)


def _exclude(box, p, q, requirements, scale):
    # The bound sqrt(x*y) <= (k*x + y/k)/2 holds for every k > 0.
    # Its weighted sum is affine on the entire box. Check the four vertices.
    # First try small rational slopes, then slopes near the center tangents.
    dp, dq = ((hi-lo)/2 for lo, hi in box)
    limits = tuple(_sqrt((x+dp)*(y+dq), scale)[1] for x, y in zip(p, q))
    for i, need in requirements:
        if dot(ABS_PROJECTIONS[i], limits) < need:
            return dict(normal=list(NORMALS[i]), upper=list(map(str, limits)))
    for coarse in (True, False):
        slopes = tuple(_coarse(x, y) if coarse or not x or not y else _sqrt(y/x, scale)[1]
                       for x, y in zip(p, q))
        # For each cell its two linear coefficients are positive. Center
        # and signed derivatives give the maximum of their weighted sum.
        center = tuple(k*x + y/k for k, x, y in zip(slopes, p, q))
        dx = tuple(s*k for s, k in zip(PARITY, slopes))
        dy = tuple(s/k for s, k in zip(PARITY, slopes))
        for i, need in requirements:
            w = ABS_PROJECTIONS[i]
            cap = dot(w, center) + dp*abs(dot(w, dx)) + dq*abs(dot(w, dy))
            if cap < 2*need:
                return dict(normal=list(NORMALS[i]),
                            slopes=[str(k) if v else "1" for k, v in zip(slopes, w)])
    return None


def solve(errors, ordinary, phase, *, bits=48, max_boxes=4095):
    """Search over both arm laws. Only YES and NO carry proofs.

    The queue starts at the full rectangle. 'p' or 'q' replaces the next
    box by its two closed halves, lower then upper, at the end of the queue.
    Every other entry certifies the exclusion of one whole box.
    """
    a, d, r = _inputs(errors, ordinary, phase)
    if type(bits) is not int or bits < 1 or type(max_boxes) is not int or max_boxes < 1:
        raise ValueError("bits and max_boxes must be positive integers")
    scale = 1 << bits
    target = tuple(1-2*x for x in a)
    left, right = _arm(d), _arm(r)
    for name, (_, (lo, hi)) in zip(("ordinary", "phase"), (left, right)):
        if lo > hi:
            return dict(status="NO", arm=name, bounds=[str(lo), str(hi)])
    bases, root = (left[0], right[0]), (left[1], right[1])
    requirements = [(i, abs(dot(n, target))) for i, n in enumerate(NORMALS) if dot(n, target)]
    queue = deque([root])
    cover = []
    unresolved = 0
    while queue and len(cover) < max_boxes:
        box = queue.popleft()
        p, q = (_at(b, _mid(span)) for b, span in zip(bases, box))
        # Closed faces can be feasible even when every interior point fails.
        points = [dict.fromkeys([mid, *(_at(base, z) for z in limits if z in outer)])
                  for mid, base, limits, outer in zip((p, q), bases, box, root)]
        for x, y in product(*points):
            cells = _witness(target, x, y, scale)
            if cells is not None:
                return dict(status="YES", cells=cells)
        leaf = _exclude(box, p, q, requirements, scale)
        if leaf is not None:
            cover.append(leaf)
            continue
        widths = tuple(hi-lo for lo, hi in box)
        if max(widths) <= F(1, scale):
            unresolved += 1
            cover.append(None)
            continue
        axis = int(widths[1] > widths[0])
        cover.append("pq"[axis])
        queue.extend(_split(box, axis))
    if unresolved or queue:
        return dict(status="UNKNOWN", visited=len(cover), unresolved=unresolved + len(queue))
    return dict(status="NO", cover=cover)


def _verify_leaf(target, bases, box, leaf):
    # Replay independently at the corners. Validity needs only the supplied
    # separating direction, irrespective of how the algorithm found it.
    if not isinstance(leaf, dict):
        return False
    normal = _vector(leaf["normal"], 4)
    need = abs(dot(normal, target))
    weights = tuple(abs(dot(normal, s)) for s in COLUMNS)
    corners = [(_at(bases[0], x), _at(bases[1], y)) for x, y in product(*box)]
    if set(leaf) == {"normal", "upper"}:
        upper = _vector(leaf["upper"], 8)
        return (min(upper) >= 0 and dot(weights, upper) < need
                and all(z*z >= x*y for p, q in corners for z, x, y in zip(upper, p, q)))
    if set(leaf) == {"normal", "slopes"}:
        slopes = _vector(leaf["slopes"], 8)
        return (min(slopes) > 0 and all(
            sum(w*(k*x + y/k) for w, k, x, y in zip(weights, slopes, p, q)) < 2*need
            for p, q in corners))
    return False


def _replay_arm(rates):
    """Derive the replay rectangle by inclusion-exclusion on the first three bits.

    Fixing the last reader at zero makes d[i,3] the probability that i is one.
    The resulting single and pair masses leave just the mass of 111 free.
    Here we solve for 111 when the mass of 000 is zero.
    """
    d = dict(zip(PAIRS, rates, strict=True))
    single = {1 << i: d[i, 3] for i in range(3)}
    pair = {(1 << i) | (1 << j): (d[i, 3] + d[j, 3] - d[i, j])/2
            for i, j in combinations(range(3), 2)}
    base = [F(0)]*8
    base[7] = 1 - sum(single.values()) + sum(pair.values())
    for mask, mass in pair.items():
        base[mask] = mass - base[7]
    for bit, mass in single.items():
        base[bit] = mass - sum(x for mask, x in pair.items() if bit & mask) + base[7]
    return tuple(base), (max(-base[i] for i in (0, 3, 5, 6)), min(base[i] for i in (1, 2, 4, 7)))


def verify(errors, ordinary, phase, answer):
    """Replay a certificate without running the search or evaluating roots."""
    a, d, r = _inputs(errors, ordinary, phase)
    try:
        if not isinstance(answer, dict):
            return False
        if answer["status"] == "YES":
            if set(answer) != {"status", "cells"} or not isinstance(answer["cells"], list):
                return False
            cells = {j: _vector(v, 3) for j, v in enumerate(answer["cells"])}
            return len(cells) == 8 and verify_cells(a, d, r, cells)
        if answer["status"] != "NO":
            return False
        (b, x), (c, y) = _replay_arm(d), _replay_arm(r)
        if set(answer) == {"status", "arm", "bounds"}:
            bounds = {"ordinary": x, "phase": y}[answer["arm"]]
            return bounds[0] > bounds[1] and _vector(answer["bounds"], 2) == bounds
        if set(answer) != {"status", "cover"} or not isinstance(answer["cover"], list):
            return False
        if x[0] > x[1] or y[0] > y[1]:
            return False
        target = tuple(1-2*t for t in a)
        queue = deque([(x, y)])
        for node in answer["cover"]:
            if not queue:
                return False
            box = queue.popleft()
            if node in ("p", "q"):
                queue.extend(_split(box, int(node == "q")))
            elif not _verify_leaf(target, (b, c), box, node):
                return False
        return not queue
    except (KeyError, ValueError, TypeError, ZeroDivisionError, OverflowError):
        return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rates", nargs="*", help="4 errors, 6 ordinary rates, 6 phase rates")
    samples = parser.add_mutually_exclusive_group()
    samples.add_argument("--example", action="store_true", help="Run the single-direction obstruction")
    samples.add_argument("--conflict", action="store_true", help="Run the conflict between two directions")
    parser.add_argument("--bits", type=int, default=48)
    parser.add_argument("--max-boxes", type=int, default=4095)
    parser.add_argument("--verify", metavar="FILE", help="Check a JSON certificate, or - for stdin")
    args = parser.parse_args()
    v = args.rates
    if args.example or args.conflict:
        if v:
            parser.error("Use the example switches separately from explicit rates")
        inputs = EXAMPLE if args.example else CONFLICT
    else:
        if len(v) != 16:
            parser.error("Choose --example, --conflict or supply sixteen exact rates")
        inputs = v[:4], v[4:10], v[10:]
    try:
        if args.verify:
            if args.verify == "-":
                answer = json.load(sys.stdin)
            else:
                with open(args.verify, encoding="utf-8-sig") as stream:
                    answer = json.load(stream)
            if not verify(*inputs, answer):
                parser.error("Certificate rejected or unresolved")
            print(json.dumps(dict(verified=True, status=answer["status"])))
        else:
            answer = solve(*inputs, bits=args.bits, max_boxes=args.max_boxes)
            if answer["status"] != "UNKNOWN" and not verify(*inputs, answer):
                raise ArithmeticError("Certificate did not replay")
            print(json.dumps(answer, indent=2))
    except (OSError, TypeError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
