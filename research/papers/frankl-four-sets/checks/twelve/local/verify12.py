"""Exact checks for the local part of the twelve-point threshold. Python 3.10+."""
from functools import cache, reduce
from itertools import combinations, permutations, product
import json
from operator import or_
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PRICE = (12, 15, 16, 18, 20)


def read(name):
    return json.loads((ROOT / (name + "12.json")).read_text(encoding="utf-8"))


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


def bits(mask):
    return [1 << i for i in range(mask.bit_length()) if mask >> i & 1]


def weight(mask, w):
    return sum(v for i, v in enumerate(w) if mask >> i & 1)


def witnesses():
    # The trigger cone above i, together with all rows omitting i,
    # is union-closed and contains the empty-trace family.
    cases = read("witness")
    check(len(cases) == 3)
    for index, case in enumerate(cases):
        G, extras, multiplicity = (case[k] for k in ("edges", "extra", "multiplicity"))
        check(len(G) == len(set(G)) == 28)
        check(all(type(e) is int and 0 < e < 4096 and e.bit_count() == 4 for e in G))
        check(len(extras) == len(multiplicity) == 12)
        check(all(type(m) is int and m > 0 for m in multiplicity))
        C = {0}
        for e in G:
            C.update({r | e for r in C})
        b = [0] * 12
        for i in range(12):
            bit = 1 << i
            cone = {e for e in G if e & bit} | set(extras[i])
            check(all(type(e) is int and 0 < e < 4096 and e & bit for e in cone))
            B = {r for r in range(4096) if not r & bit or any(r & e == e for e in cone)}
            check(C <= B)
            for j in range(12):
                b[j] += multiplicity[i] * (2 * sum(r >> j & 1 for r in B) - len(B))
        if index == 0:
            check(b == [-3328] * 12)
        final = [2 * b[j] + 2 * sum(r >> j & 1 for r in C) - len(C) for j in range(12)]
        check(max(final) < 0)
        print("Witness: multiplicities", sum(multiplicity), "max balance", max(b),
              "including empty trace at twice the multiplicities", max(final))


# Enumerate ordinary five-triple links. Row permutations on at most five
# triples suffice, since columns with the same incidence pattern are twins.
def canonical(H):
    points = bits(reduce(or_, H))
    return min(tuple(sorted(sum(1 << i for i, t in enumerate(row) if t & p)
                            for p in points)) for row in permutations(H))


def tip(H):
    for i, j in combinations(bits(reduce(or_, H)), 2):
        pair = i | j
        if all(t & pair for t in H) and sum(t & pair != pair for t in H) <= 1:
            return True
    return False


@cache
def fixed_vectors(n):
    patterns = [(1,) * k for k in range(3, n + 1)] + [(3, 4, 2, 2), (2, 2, 1, 1)]
    return sorted({v for p in patterns if len(p) <= n
                   for v in permutations(p + (0,) * (n - len(p)))
                   if 11 * max(v) <= 4 * sum(v)})


def fixed(H):
    # Empty, singleton and unseen pairs are automatic. Every admissible
    # nonmember of size at least three has coefficients at most three.
    pairs = {t ^ b for t in H for b in bits(t)}
    tests = [(s.bit_count(), [(1 << (s & t).bit_count()) - 1 for t in H])
             for s in set(H) | pairs]
    return any(all(sum(a * m for a, m in zip(row, v)) <= k * sum(v) for k, row in tests)
               for v in fixed_vectors(len(H)))


def ordinary_links():
    bases = [(7,)]
    for size in range(2, 6):
        generated = {}
        for H in bases:
            n = max(H).bit_length()
            for k in range(min(3, 11 - n) + 1):
                new = ((1 << k) - 1) << n
                for old in combinations(range(n), 3 - k):
                    t = new | sum(1 << j for j in old)
                    if t not in H:
                        J = tuple(sorted(H + (t,)))
                        generated[canonical(J)] = J
        bases = [H for H in generated.values() if not fixed(H)]
        print("Ordinary links: size", size, "generated", len(generated),
              "remaining after fixed tests", len(bases))
    return {canonical(H) for H in bases if not tip(H)}


def prices(H):
    for w in product(PRICE, repeat=max(H).bit_length()):
        if any(weight(t, w) < 48 for t in H):
            continue
        for i, v in enumerate(w):
            if v >= 16:
                continue
            incident = [t for t in H if t >> i & 1]
            if len(incident) > (1 if v == 12 else 2):
                break
            if len(incident) == 2:
                other = (incident[0] & incident[1]) ^ (1 << i)
                if any(v + cost < 33 and other >> j & 1 for j, cost in enumerate(w)):
                    break
        else:
            yield w


def adaptive(record):
    H, w, X, D, table = (record[k] for k in ("H", "w", "X", "D", "p"))
    n = len(w)
    check(len(H) == len(set(H)) == 5 and reduce(or_, H) == (1 << n) - 1)
    check(all(type(t) is int and t > 0 and t.bit_count() == 3 for t in H))
    check(type(D) is int and D > 0 and all(type(v) is int and v in PRICE for v in w))
    check(sorted(X) == [x for x in range(1 << n) if all(x & t != t for t in H)])
    check(len(X) == len(table))
    for row in table:
        check(len(row) == len(H) and sum(row) == 16 * D)
        check(all(type(a) is int and a >= 0 for a in row))
    p = dict(zip(X, table))
    tests = 0
    # Enumerate all nested triples B subset S subset Y of masks.
    for state in product(range(4), repeat=n):
        Y, S, B = [sum(1 << i for i, s in enumerate(state) if s >= z) for z in (1, 2, 3)]
        if not S or any(t & Y == t and t & S != S for t in H):
            continue
        tests += 1
        bill = 0
        A = S
        while A:
            if A & B == B:
                bill += sum(m for t, m in zip(H, p[Y ^ A]) if t & A == A)
            A = (A - 1) & S
        check((B.bit_count() + 1) * bill <= D * (weight(S, w) + (16 if B else 0)),
              H, w, Y, S, B)
    return tests


def ordinary():
    pending = ordinary_links()
    data = read("ordinary")
    tests = sum(adaptive(row) for row in data)
    links = {tuple(row["H"]) for row in data}
    w_count = 0
    for H in sorted(links):
        pending.remove(canonical(H))
        minima = [row["w"] for row in data if tuple(row["H"]) == H]
        for w in prices(H):
            check(any(all(a >= b for a, b in zip(w, z)) for z in minima), H, w)
            w_count += 1
    check(not pending, pending)
    print("Adaptive: links", len(links), "weight vectors", w_count, "certificates", len(data),
          "integer inequalities", tests)


def minimal(weights, floors):
    # Each free coordinate takes the five prices, in increasing order.
    seen = []
    for w in product(*(q if isinstance(q, tuple) else (q,) for q in weights)):
        if all(weight(t, w) >= k for t, k in floors):
            if not any(all(a <= b for a, b in zip(v, w)) for v in seen):
                yield w
                seen.append(w)


def placements(H, low, ordinary):
    # b and x are bits zero and one. Place the two free positions of xuv
    # on graph vertices, including either one or two unused positions.
    k = max(H).bit_length()
    for i, j in combinations(range(2, k + 2), 2):
        if j == k + 1 and i < k:
            continue
        e = 2 | 1 << i | 1 << j
        w = tuple(low if e >> s & 1 else ordinary for s in range(2, max(j + 1, k)))
        yield 18, (3, e) + H, (18, 15) + w, ()


def templates():
    # Each row gives target, link masks, neighbor prices and triple floors.
    # The first two positions are usually the other anchor and the tip.
    u = PRICE
    yield 15, (3, 13), (18, 18, 12, 12), ()
    yield 15, (3, 13), (20, 16, 12, 12), ()
    yield 18, (3, 12), (16, 12, 16, 12), ()
    for f in (224, 112, 56):
        yield 18, (3, 28, f), (18, 12) + (u,) * (f.bit_length() - 2), ((28, 45), (f, 45))
    for f in (97, 49):
        yield 18, (3, 28, f), (18, 12) + (u,) * (f.bit_length() - 2), ((28, 45),)
    yield 18, (3, 5, 25), (18, 12, 15, 12, 15), ()
    yield 16, (3, 5), (20, 12, 12), ()
    yield 20, (3, 5, 56), (16, 12, 12, u, u, u), ((56, 45),)
    yield 20, (3, 5, 24), (16, 12, 12, 12, 12), ()
    yield 20, (3, 5, 12), (16, 12, 16, 12), ()
    # Two outside edges after introducing two virtual triples.
    for x in (12, 15):
        for e, f in ((28, 44), (28, 100), (14, 28), (14, 52), (26, 28), (26, 44), (26, 100)):
            if (e | f) & 2 and x == 12:
                continue
            w = (16, x, 16) + (u,) * ((e | f).bit_length() - 3)
            yield 20, (3, 5, e, f), w, ((e, 45), (f, 45))
    for f in (28, 44, 100):
        yield 20, (3, 5, 26, f), (16, 15, 15) + (15,) * (f.bit_length() - 3), ()
    # One outside triple containing the selected graph, or another partner.
    yield 18, (3, 28, 13, 21, 25), (18, 12, u, u, u), ((28, 45),)
    yield 18, (3, 28, 13, 21), (18, 15, u, u, u), ((28, 45),)
    yield 18, (3, 28, 13), (18, 15, 16, 16, 16), ()
    yield 18, (3, 28, 13, 21), (18, 12, 16, 16, 16), ()
    yield 20, (3, 12, 25), (16, 12, 12, 16, 12), ()
    yield 20, (3, 12, 49), (16, 12, 12, 16, 12, 12), ()
    # Three-edge and two-edge graphs, with or without an exception.
    for H in ((13, 21, 37), (13, 21, 25), (13, 25, 49), (13, 21, 97), (13, 49, 193)):
        yield 16, (3,) + H, (20, 12) + (12,) * (max(H).bit_length() - 2), ()
        yield from placements(H, 15, 12)
    for H in ((13, 21), (13, 49)):
        yield 16, (3,) + H, (20, 15) + (12,) * 4, ()
        yield from placements(H, 16, 15)
    # Star with an extra graph edge, then the two direct exclusions.
    for f in (25, 137, 385):
        yield 18, (3, 13, 21, 37, 69, f), (20, 12, 16) + (12,) * 6, ()
    for f in (25, 73, 193):
        yield 18, (3, 13, 21, 37, f), (18, 12) + (16,) * 6, ()
    yield 3, (3, 5, 25), (3, 2, 2, 3, 3), ()
    yield 42, (3, 5), (42, 28, 56), ()
    yield 42, (3, 13, 21, 25), (42, 28, 48, 48, 48), ()
    yield 42, (3, 13, 49), (42, 28, 48, 48, 48, 48), ()


def anchors():
    data = read("anchor")
    table = {(v, tuple(L), tuple(w)): p for v, L, w, p in data}
    check(len(table) == len(data))
    tests = 0
    for target, L, bounds, floors in templates():
        for w in minimal(bounds, floors):
            p = table.pop((target, L, w))
            check(len(p) == len(L) == len(set(L)))
            check(all(0 < t < 1 << len(w) and t.bit_count() in (2, 3) for t in L))
            check(all(type(m) is int and m >= 0 for m in p) and sum(p))
            for s in range(1 << len(w)):
                if any(t != s and t & s == t for t in L):
                    continue
                bill = sum(m * ((1 << (s & t).bit_count()) - 1) for m, t in zip(p, L))
                check(target * bill <= sum(p) * weight(s, w), target, L, w, s)
                tests += 1
    check(not table)
    print("Local: certificates", len(data), "integer inequalities", tests)


if __name__ == "__main__":
    witnesses()
    ordinary()
    anchors()
    print("All local twelve-point checks passed.")
