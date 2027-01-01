"""Exact charging inequalities, overlap recurrence and full profile checks."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache, reduce
from operator import or_
from pathlib import Path
import json

from patterns import load


def subsets(mask):
    r = mask
    while r:
        yield r
        r = (r - 1) & mask
    yield 0


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def tables(ts, a, stats):
    V = reduce(or_, ts)
    w = {v: sum(z for (u, t), z in a.items() if u == v) for v in bits(V)}
    assert min(w.values()) > 0
    weight = {s: sum(w[v] for v in bits(s)) for s in subsets(V)}
    for v in bits(V):
        inc = [t for t in ts if t & v]
        for s in subsets(V ^ v):
            if any(t & (s | v) == t and t != s | v for t in inc):
                continue
            cost = sum(a[v, t] * ((1 << (t & s).bit_count()) - 1) for t in inc)
            assert cost <= weight[s]
            stats["allocation tests"] += 1
    cap = {e: max(sum(z << ((t & e).bit_count() - 1)
                          for (u, t), z in a.items() if u == v)
                  for v in bits(e)) for e in ts}
    for e in ts:
        assert cap[e] <= weight[e] <= 7 * min(w.values())
        stats["triple tests"] += 1
        stats["strict cap improvement"] += cap[e] < weight[e]
    # Use a uniform split on any selected nonempty collection of incident triples.
    p = {}
    for mask in range(1, 1 << len(ts)):
        chosen = [t for j, t in enumerate(ts) if mask >> j & 1]
        tests = []
        for s in subsets(reduce(or_, chosen)):
            if not s or any(t & s == t and t != s for t in chosen):
                continue
            denominator = sum((1 << (t & s).bit_count()) - 1 for t in chosen)
            tests.append(Q(len(chosen) * weight[s], denominator))
            stats["exterior tests"] += 1
        p[mask] = max([min(tests)] + [p[mask ^ b] for b in bits(mask) if b != mask])
    for j, t in enumerate(ts):
        assert 7 * p[1 << j] == weight[t]
    return V, w, weight, cap, p


def per_cause(ts, target, p):
    others = [1 << i for i, t in enumerate(ts) if t != target]
    own = 1 << ts.index(target)

    @cache
    def dp(r, demand):
        if not r:
            assert not any(demand)
            return Q()
        forced = sum(b for b, d in zip(others, demand) if d == r)
        optional = sum(b for b, d in zip(others, demand) if 0 < d < r)
        best = None
        for extra in subsets(optional):
            chosen = own | forced | extra
            cost = p[chosen] + dp(r - 1, tuple(d - int(bool(chosen & b))
                                               for b, d in zip(others, demand)))
            if best is None or cost < best:
                best = cost
        return best

    def score(r, d):
        return dp(r, (d,) * len(others) if isinstance(d, int) else d)

    return score


def replay(ts, known, a, out, stats, n=13, k=6, blocked=()):
    V = reduce(or_, ts)
    m = V.bit_count()
    assert len(set(known)) == len(known)
    assert len(set(blocked)) == len(blocked)
    assert not set(known).intersection(blocked)
    assert all(e & V == e and e.bit_count() == 4 and any(e & t == t for t in ts)
               for e in blocked)
    assert all(k <= n - m + sum((t | v) not in blocked for v in bits(V ^ t))
               for t in ts)
    assert set(a) == {(v,e) for e in ts + known for v in bits(e)}
    assert all(e & V == e and e.bit_count() == 4 and any(e & t == t for t in ts)
               for e in known)
    weights = {v: sum(x for (i, t), x in a.items() if i == v) for v in bits(V)}
    assert min(weights.values()) > 0
    assert all(type(x) is int and x >= 0 for x in (*a.values(), *out))
    volume = {r: sum(weights[v] for v in bits(r)) for r in subsets(V)}
    # Full support tests on every subset, including sets equal to a link.
    for v in bits(V):
        incident = [t for t in ts + known if v & t]
        for r in subsets(V ^ v):
            if any((t ^ v) & r == (t ^ v) and t ^ v != r for t in incident):
                continue
            total = sum(((1 << (r & t).bit_count()) - 1) * a[v, t] for t in incident)
            assert total <= volume[r]
            stats["internal tests"] += 1
    charges = {}
    for t in ts:
        charges[t] = max(sum((1 << ((f & t).bit_count() - 1)) * x
                             for (v, f), x in a.items() if v == center)
                         for center in bits(t))
        assert charges[t] <= volume[t]
        stats["improved cost"] += charges[t] < volume[t]
    # Exterior points use any subcollection of their incident triples.
    prices = {}
    data = iter(out)
    for p in range(1, 1 << len(ts)):
        chosen = [t for j, t in enumerate(ts) if p >> j & 1]
        extra = [next(data) for t in chosen] if len(chosen) > 1 and out else []
        available = []
        for r in subsets(reduce(or_, chosen)):
            if not r or any(t & r == t and t != r for t in chosen):
                continue
            cost = [(1 << (t & r).bit_count()) - 1 for t in chosen]
            if extra:
                assert sum(x * c for x, c in zip(extra, cost)) <= volume[r]
            available.append(Q(len(chosen) * volume[r], sum(cost)))
            stats["exterior tests"] += 1
        prices[p] = max([min(available), Q(sum(extra))]
                        + [prices[p ^ i] for i in bits(p) if i != p])
    assert next(data, None) is None
    # Sum the cheapest forced and optional interior leaves, then the cheapest
    # possible distribution of the other triples among selected exterior leaves.
    for t in ts:
        score = per_cause(ts, t, prices)
        fixed = [weights[v] for v in bits(V ^ t) if t | v in known]
        rest = sorted(weights[v] for v in bits(V ^ t) if t | v not in known and t | v not in blocked)
        assert len(fixed) <= k
        for r in range(max(0, k - len(fixed) - len(rest)), min(k - len(fixed), n - m) + 1):
            allowed = k - len(fixed) - r
            assert 0 <= allowed <= len(rest)
            overlap = tuple(max(0, r + k - (n - m) - sum(u | v not in blocked for v in bits(V ^ u)))
                            for u in ts if u != t)
            assert all(d <= r for d in overlap)
            revenue = sum(fixed) + sum(rest[:allowed]) + score(r, overlap)
            assert revenue >= charges[t], (ts, known, t, r, revenue, charges[t])
            stats["revenue tests"] += 1
    stats["rows"] += 1


SMALL = {"M1", "M2", "M3", "M4", "M5", "T1", "T2"}


def small_cases(ts, a, stats):
    V, w, weight, cap, p = tables(ts, a, stats)
    outside = 14 - V.bit_count()
    exts = sorted({t | v for t in ts for v in bits(V ^ t)})
    assert len(exts) <= 12 and outside >= 6
    score = {t: per_cause(ts, t, p) for t in ts}
    for mask in range(1 << len(exts)):
        known = [e for j, e in enumerate(exts) if mask >> j & 1]
        r = {t: 6 - sum(t & e == t for e in known) for t in ts}
        stats["small profiles"] += 1
        assert all(0 <= q <= outside for q in r.values())
        for t in ts:
            internal = sum(w[v] for v in bits(V ^ t) if (t | v) in known)
            d = tuple(max(0, r[t] + r[s] - outside) for s in ts if s != t)
            if internal + score[t](r[t], d) < cap[t]:
                yield known, sorted(set(exts) - set(known))
                break


def joint_eleven():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = json.loads((Path(__file__).parent / "common11.json").read_text(encoding="utf8"))
    extra = {(name, tuple(known)): (hidden, masses, split)
             for name, known, hidden, masses, split in data}
    assert len(data) == len(extra) == 6
    stats = Counter()
    pooled_patterns = set()
    profiles = {}
    for name, ts, a in load():
        V, w, W, cap, prices = tables(ts, a, stats)
        u = 11 - V.bit_count()
        if u < 2:
            print(name, "fewer than two exterior labels")
            continue
        full = (1 << len(ts)) - 1
        pooled = Q(5 * max(W[t] for t in ts), 21)
        if pooled > prices[full]:
            assert name in ("M1", "M2", "M3")
            prices[full] = pooled
            pooled_patterns.add(name)
        assert all(prices[s] <= prices[s | b] for s in prices for b in bits(full))
        assert all(7*min(w.values()) >= W[t] for t in ts)
        common = 2 * prices[full]
        if all(common + 3 * prices[1 << j] >= cap[t] for j, t in enumerate(ts)):
            print(name, "two common plus three ordinary prices")
            continue
        assert name in ("M1", "M2", "M3", "M4", "T1")
        exts = sorted({t | v for t in ts for v in bits(V ^ t)})
        assert len(exts) <= 8
        score = {t: per_cause(ts, t, prices) for t in ts}
        used = 0
        for mask in subsets((1 << len(exts)) - 1):
            known = [e for j, e in enumerate(exts) if mask >> j & 1]
            stats["profiles"] += 1
            r = {t: 5 - sum(e & t == t for e in known) for t in ts}
            assert min(r.values()) >= 2 and max(r.values()) <= u
            for t in ts:
                cost = sum(w[v] for v in bits(V ^ t) if (v | t) in known) + common
                demand = tuple(max(0, r[t] + r[s] - u - 2) for s in ts if s != t)
                cost += score[t](r[t] - 2, demand)
                if cost < cap[t]:
                    hidden, masses, split = extra.pop((name, tuple(known)))
                    assert hidden == sorted(set(exts) - set(known))
                    incidence = ((v, z) for z in ts + known for v in bits(z))
                    replay(ts, known, dict(zip(incidence, masses, strict=True)), split,
                           stats, 11, 5, hidden)
                    used += 1
                    break
        profiles[name] = (1 << len(exts), used)
        print(name, 1 << len(exts), "profiles", used, "conditional allocations")
    assert not extra
    assert pooled_patterns == {"M1", "M2", "M3"}
    assert profiles == {"M1": (2,0), "M2": (8,0), "M3": (16,5),
                        "M4": (256,0), "T1": (32,1)}
    assert (stats["profiles"], stats["rows"], stats["internal tests"],
            stats["exterior tests"], stats["revenue tests"]) == (314, 6, 364, 23005, 18)
    print("Joint totals", dict(sorted(stats.items())))

def cover_profiles(ts, n, k, branches):
    """Exclude an uncovered interior assignment by an independent binary tree.

    A leaf of this tree either violates a necessary interior degree or satisfies
    all the requirements of a checked branch. No witness-search code is used.
    """
    V = reduce(or_, ts)
    groups = [{t | v for v in bits(V ^ t)} for t in ts]
    need = max(0, k - (n - V.bit_count()))
    all_edges = set().union(*groups)

    def visit(included, excluded, remaining):
        if any(len(group - excluded) < need for group in groups):
            return 1
        undecided = []
        counts = Counter()
        for yes, no in remaining:
            if yes & excluded or no & included:
                continue
            if yes <= included and no <= excluded:
                return 1
            undecided.append((yes, no))
            counts.update((yes - included) | (no - excluded))
        # If no branch remains, taking all unexcluded edges yields a missed input.
        assert counts, ("uncovered interior profile", ts, sorted(all_edges - excluded))
        edge = min(counts, key=lambda e: (-counts[e], e))
        assert edge not in included | excluded
        return (1 + visit(included | {edge}, excluded, undecided)
                + visit(included, excluded | {edge}, undecided))

    return visit(set(), set(), branches)


def check_support(n, k):
    assert (n, k) in {(10, 5), (14, 6)}
    rows = json.loads(Path(__file__).with_name(f"support{n}.json").read_text(encoding="utf8"))
    certificates = {}
    for row in rows:
        if n == 10:
            name, yes, masses, split = row
            no = []
        else:
            name, yes, no, masses, split = row
        assert all(type(x) is int for x in yes + no)
        key = (tuple(sorted(yes)), tuple(sorted(no)))
        dest = certificates.setdefault(name, {})
        assert key not in dest
        dest[key] = (yes, no, masses, split)
    stats = Counter()
    total_nodes = 0
    for name, ts, base in load():
        V = reduce(or_, ts)
        supplied = certificates.pop(name, {})
        if V.bit_count() > n:
            assert not supplied and name == "P" and n == 10
            print(name, "support too large")
            continue
        old = stats["small profiles"]
        branches = []

        def test(yes, no, masses=None, split=()):
            if masses is None:
                a = dict(base)
                a.update({(v, t): 0 for t in yes for v in bits(t)})
            else:
                indices = ((v, t) for t in ts + yes for v in bits(t))
                a = dict(zip(indices, masses, strict=True))
            replay(ts, yes, a, split, stats, n, k, no)
            branches.append((set(yes), set(no)))

        for cert in supplied.values():
            test(*cert)
        if n == 14 and name in SMALL:
            # All profiles, including those covered by the base table alone.
            failed = {(tuple(y), tuple(z)) for y, z in small_cases(ts, base, stats)}
            assert failed == set(supplied), (name, failed ^ set(supplied))
            nodes = 0
        else:
            if n == 10 and name == "M2":
                extensions = sorted({t | v for t in ts for v in bits(V ^ t)})
                assert len(extensions) == 3
                for mask in range(8):
                    yes = [e for i, e in enumerate(extensions) if mask >> i & 1]
                    test(yes, [e for e in extensions if e not in yes])
            elif n == 10 and name == "M4":
                # Either a certified interior edge is present or all are absent.
                assert len(supplied) == 4
                test([], sorted(set().union(*(yes for yes, _ in branches))))
            elif not supplied:
                test([], [])
            nodes = cover_profiles(ts, n, k, branches)
        total_nodes += nodes
        print(f"{name}: {stats['small profiles']-old} exact profiles, "
              f"{len(branches)} branch checks, {nodes} coverage nodes")
    assert not certificates
    expected = {10: (52, 34413, 40439, 475, 0, 0), 14: (219, 329508, 415530, 4283, 4922, 810)}
    assert tuple(stats[key] for key in ("rows", "internal tests", "exterior tests",
                                       "revenue tests", "small profiles", "allocation tests")) == expected[n]
    print(f"{n} labels, {k} leaves: {len(rows)} supplied rows, {total_nodes} coverage nodes")
    print("Support totals", dict(sorted(stats.items())))
