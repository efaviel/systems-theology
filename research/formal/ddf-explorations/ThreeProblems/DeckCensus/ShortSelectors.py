"""Exact nine-deck reconstruction tests using small rooted induced orders."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from random import Random

from AstraBChecks import catalog, connected, make, past_rows


@cache
def rooted(h):
    """All canonical rooted types for each naturally labelled strict order."""
    ordinary = catalog(h)
    labels = {}
    dimension = 0
    for representative in sorted({v[0] for v in ordinary.values()}):
        transforms = []
        for perm in permutations(range(h)):
            if any(representative[perm[i]] >> perm[j] & 1
                   for i in range(h) for j in range(i + 1, h)):
                continue
            word = tuple(sum(((representative[perm[i]] >> perm[j]) & 1) << j
                             for j in range(i)) for i in range(h))
            transforms.append((word, perm))
        autos = [perm for word, perm in transforms if word == representative]
        orbit = [min(perm[i] for perm in autos) for i in range(h)]
        ids = {x: dimension + j for j, x in enumerate(sorted(set(orbit)))}
        dimension += len(ids)
        for word, perm in transforms:
            value = tuple(ids[orbit[i]] for i in perm)
            assert labels.setdefault(word, value) == value
    assert set(ordinary) == set(labels)
    return dimension, labels


def features(p, h):
    dimension, labels = rooted(h)
    rows = [[0] * dimension for _ in p]
    for subset in combinations(range(len(p)), h):
        for i, label in zip(subset, labels[past_rows(p, subset)]):
            rows[i][label] += 1
    return rows


def gcd_coeffs(a, b):
    """Positive gcd and Bezout coefficients for a positive first argument."""
    r, s, x, y = a, abs(b), 1, 0
    while s:
        q, rem = divmod(r, s)
        r, s, x, y = s, rem, y, x - q*y
    return r, x, (r-a*x)//b


def lattice(rows):
    """Column lattice basis with positive increasing pivots; exact over Z."""
    n = len(rows)
    basis = [None] * n

    def reduce_tail(v, start):
        for i in range(start, n):
            b = basis[i]
            if b is not None and v[i]:
                q = v[i] // b[i]
                if q:
                    for j in range(i, n):
                        v[j] -= q * b[j]

    for col in zip(*rows):
        v = list(col)
        changed = False
        for i in range(n):
            a = v[i]
            if a == 0:
                continue
            b = basis[i]
            if b is None:
                basis[i] = v if a > 0 else [-x for x in v]
                changed = True
                break
            p = b[i]
            if a % p == 0:
                q = a // p
                for j in range(i, n):
                    v[j] -= q * b[j]
                continue
            g, x, y = gcd_coeffs(p, a)
            basis[i], v = ([x*e + y*f for e, f in zip(b, v)],
                           [(-a//g)*e + (p//g)*f for e, f in zip(b, v)])
            reduce_tail(basis[i], i+1)
            changed = True
        if changed:
            for j in reversed(range(n)):
                if basis[j] is not None:
                    reduce_tail(basis[j], j+1)
            if all(b is not None and b[i] == 1 for i, b in enumerate(basis)):
                break
    return basis


def contains(basis, target):
    v = list(target)
    for i, b in enumerate(basis):
        if v[i]:
            if b is None or v[i] % b[i]:
                return False
            q = v[i] // b[i]
            for j in range(i, len(v)):
                v[j] -= q*b[j]
    return True


def units(basis):
    return {i for i in range(len(basis))
            if contains(basis, (int(i == j) for j in range(len(basis))))}


def groups(rows):
    by_value = {}
    for i, row in enumerate(rows):
        by_value.setdefault(tuple(row), []).append(i)
    return list(by_value.values())


def merge(left, right):
    return [x + y for x, y in zip(left, right)]


def localized(rows, color):
    """A rational orthogonal conjugacy fixing ones must permute each group."""
    for block in groups(color):
        while len(block) > 2:
            fixed = units(lattice([rows[i] for i in block]))
            if not fixed:
                return False
            block = [v for i, v in enumerate(block) if i not in fixed]
    return True


def forced_blocks(p, classes, cheap):
    sizes = [len(c) for c in classes]
    degree = [(p[c[0]][0].bit_count(), p[c[0]][1].bit_count()) for c in classes]
    left = [b*s for (_, b), s in zip(degree, sizes)]
    right = [a*s for (a, _), s in zip(degree, sizes)]
    unknown = {}
    for i, ((a, b), c) in enumerate(zip(degree, classes)):
        for j, ((d, e), s) in enumerate(zip(degree, sizes)):
            if a >= d or b <= e:
                continue
            cap = sizes[i]*s
            if i in cheap or j in cheap:
                val = cap if p[c[0]][1] & (1 << classes[j][0]) else 0
                left[i] -= val
                right[j] -= val
            else:
                unknown[i, j] = cap
    while unknown:
        before = len(unknown)
        for side, margins in enumerate((left, right)):
            for idx, demand in enumerate(margins):
                cells = [c for c in unknown if c[side] == idx]
                cap = sum(unknown[c] for c in cells)
                assert 0 <= demand <= cap
                if demand in (0, cap):
                    for i, j in cells:
                        capacity = unknown.pop((i, j))
                        val = capacity if demand else 0
                        left[i] -= val
                        right[j] -= val
        if len(unknown) == before:
            return False
    return True


def classify(p, max_card=5):
    small = merge(merge(features(p, 1), features(p, 2)), features(p, 3))
    rows = merge(small, features(p, 4))
    cls = groups(p)
    reduced = [rows[c[0]] for c in cls]
    b = lattice(reduced)
    cheap = units(b)
    out = {"n": len(p), "classes": len(cls),
           "cheap_groups": len(groups(small)), "integer_four": len(cheap),
           "rank_four": sum(x is not None for x in b)}
    if len(cheap) == len(cls):
        out["verdict"] = "integer-four"
        return out
    if len(p) == out["rank_four"] and localized(rows, small):
        out["verdict"] = "orthogonal"
        return out
    if max_card == 5:
        rows = merge(rows, features(p, 5))
        strong = units(lattice([rows[c[0]] for c in cls]))
        out["integer_five"] = len(strong)
        if len(strong) == len(cls) and forced_blocks(p, cls, cheap):
            out["verdict"] = "integer-five"
            return out
    out["verdict"] = "open"
    return out


def random_order(n, kind, rng):
    if kind == "growth":
        density = rng.choice([0.10, 0.15, 0.20, 0.25, 0.30])
        edges = [(i, j) for i in range(n) for j in range(i+1, n)
                 if rng.random() < density]
    elif kind == "layers":
        lo = rng.randrange(3, 6)
        mid = rng.randrange(3, n-lo-2)
        layers = [0]*lo + [1]*mid + [2]*(n-lo-mid)
        density = rng.choice([0.25, 0.40, 0.55, 0.70])
        edges = [(i, j) for i in range(n) for j in range(i+1, n)
                 if layers[i] < layers[j] and rng.random() < density]
    else:
        raise ValueError(kind)
    return make(n, edges)


def interior_core(p):
    if not connected(p) or sum(bool(d and u) for d, u in p) < 3:
        return False
    # The incomparability graph is connected iff there is no nontrivial
    # ordinal sum decomposition.
    seen = 1
    all_v = (1 << len(p))-1
    for _ in p:
        for j, (d, u) in enumerate(p):
            if seen >> j & 1:
                seen |= all_v ^ (d | u)
    return seen == all_v


def stress(n):
    # Three cyclic ranks, a fixed incidence pattern with nontrivial rotations.
    third = n//3
    edges = [(base+i, base+third+(i+s)%third)
             for base in (0, third) for i in range(third) for s in (0, 1)]
    edges += [(i, j) for i in range(third) for j in range(3*third, n)]
    return make(n, edges)


def sample(count, case_path=None):
    import hashlib
    import json
    rng = Random(20261207)
    cases = []
    for n in (14, 15):
        for kind in ("growth", "layers"):
            outcomes = Counter()
            digest = hashlib.sha256()
            while outcomes.total() < count:
                p = random_order(n, kind, rng)
                if not interior_core(p):
                    continue
                digest.update(b"".join(d.to_bytes(2, "little") for d, _ in p))
                decision = classify(p)["verdict"]
                outcomes[decision] += 1
                if decision == "open":
                    cases.append({"label": f"{n}-{kind}-{outcomes.total()}",
                                  "down": [d for d, _ in p]})
            print(n, kind, sorted(outcomes.items()), digest.hexdigest(), flush=True)
        p = stress(n)
        print(n, "cyclic", interior_core(p), classify(p), flush=True)
        cases.append({"label": f"{n}-cyclic", "down": [d for d, _ in p]})
    if case_path:
        with open(case_path, "w", encoding="ascii", newline="\n") as dest:
            for case in cases:
                dest.write(json.dumps(case, separators=(",", ":")) + "\n")


def audit_lattice():
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form
    rng = Random(9021)
    matrices = decisions = 0
    for n in range(1, 9):
        for k in range(1, 12):
            for _ in range(6):
                rows = [[rng.randrange(-8, 9) for _ in range(k)] for _ in range(n)]
                basis = lattice(rows)
                exact = Matrix(rows)
                expected = hermite_normal_form(exact)
                found = Matrix([v for v in basis if v is not None]).T
                assert hermite_normal_form(found) == expected
                matrices += 1
                for _ in range(3):
                    v = [rng.randrange(-2, 3) for _ in range(n)]
                    assert contains(basis, v) == (hermite_normal_form(exact.row_join(Matrix(v))) == expected)
                    decisions += 1
    print("Hermite cross-check", matrices, "matrices and", decisions, "membership decisions")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=25)
    parser.add_argument("--audit-lattice", action="store_true", help="also cross-check with SymPy")
    parser.add_argument("--case-file", help="write the unresolved sample and cyclic control past masks")
    args = parser.parse_args()
    if args.audit_lattice:
        audit_lattice()
    sample(args.count, args.case_file)
