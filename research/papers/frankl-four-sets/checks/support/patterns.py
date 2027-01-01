"""Integer table, classification and prices from Faviel's local-threshold paper.

The triple list is C. D. Long's Table 2. The optional source comparison
allows a separate positive rescaling of each incidence table.
"""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Use Python without -O. The verifier uses assertions.")

def subsets(V):
    for n in range(len(V)+1):
        yield from map(frozenset, combinations(sorted(V), n))

def triples(text):
    return tuple(frozenset(int(x, 12) for x in word) for word in text.split())

TABLE = r"""
M1 & 123 124 134 & 0,1,1 / 1,1,1 / 1,1,1 \\
M2 & 123 124 125 & 1,1,2 / 1,1,2 / 1,1,2 \\
M3 & 123 134 145 & 3,5,3 / 3,4,4 / 2,3,5 \\
M4 & 123 134 156 & 19,32,22 / 17,20,28 / 18,27,27 \\
M5 & 123 145 167 & 2,3,3 / 2,3,3 / 2,3,3 \\
T1 & 123 124 345 & 6,9,10 / 9,6,8 / 8,10,12 \\
T2 & 123 345 156 & 4,6,5 / 4,6,4 / 5,5,6 \\
X & 127 348 569 789 & 3,3,2 / 3,3,2 / 3,3,2 / 4,4,4 \\
D & 125 346 578 678 & 3,3,2 / 3,3,2 / 4,3,3 / 4,3,3 \\
E & 123 124 356 567 & 2,2,2 / 1,1,2 / 2,2,2 / 1,1,2 \\
4 & 135 237 458 678 & 6,5,5 / 6,4,4 / 6,4,4 / 6,5,5 \\
E1 & 123 124 356 467 & 9,9,10 / 6,6,8 / 8,12,10 / 10,8,12 \\
E2 & 123 124 356 456 & 3,3,4 / 3,3,2 / 2,3,3 / 4,3,3 \\
P & 123 345 567 789 9ab & 6,6,4 / 8,9,7 / 8,9,8 / 7,9,8 / 4,6,6 \\
Z & 123 124 356 678 79a & 24,24,24 / 12,12,24 / 33,39,32 / 28,32,36 / 16,24,24 \\
Y & 124 346 578 678 129 & 2,2,2 / 2,2,2 / 2,1,1 / 2,2,2 / 1,1,2 \\
C & 123 345 567 789 19a & 4,6,5 / 4,6,4 / 5,6,4 / 5,6,4 / 5,5,6 \\
"""


def parse(raw=TABLE):
    entries = {}
    for line in raw.splitlines():
        if re.match(r"^[A-Z0-9]+ & [0-9ab]{3} ", line):
            name, words, numbers = line.split(" & ")
            edges = triples(words)
            groups = numbers.rstrip("\\ ").split(" / ")
            assert len(edges) == len(groups) and name not in entries
            a = {}
            for e, g in zip(edges, groups):
                xs = list(map(int, g.split(",")))
                assert len(e) == len(xs) == 3 and min(xs) >= 0
                for v,x in zip(sorted(e), xs):
                    a[v,e] = x
            entries[name] = (edges, a)
    assert len(entries) == 17
    return entries

def signature(es):
    """Canonical incidence columns, independent of point labels."""
    V = frozenset().union(*es)
    return min(tuple(sorted(sum(1 << j for j,t in enumerate(p) if v in t)
                            for v in V)) for p in permutations(es))

def classify(entries):
    paths = [triples("123 345 567 789")[:j] for j in range(1,5)]
    paths += [triples("123 124 356 678")[:j] for j in range(2,5)]
    good = {signature(es) for es in paths}
    excluded = {signature(es) for es,_ in entries.values()}
    assert len(excluded) == 17 and len(good) == 7 and good.isdisjoint(excluded)
    count = 0
    for es in paths:
        V = frozenset().union(*es)
        for t in map(frozenset, combinations(sorted(V | {20,21}), 3)):
            if t in es:
                continue
            trial = es + (t,)
            assert signature(trial) in good or any(
                signature(sub) in excluded for j in range(3,len(trial)+1)
                for sub in combinations(trial,j))
            count += 1
    assert count == 471
    print("Connected single-edge extensions checked:", count)

# I, overspent triples, 63u, deficit per overspent row, 63L(I), fallback.
SPECIAL = {
    "M1": ("1", "123 124 134", 30,12,36,66),
    "M2": ("12","123 124 125", 40,16,18,69),
    "M3": ("1", "134",110,44,174,205)
}

def positive(entries):
    ordinary = shared = 0
    for name,(es,a) in entries.items():
        V = frozenset().union(*es)
        w = {v:sum(a[v,t] for t in es if v in t) for v in V}
        def weight(S):
            return sum(w[v] for v in S)
        assert min(w.values()) > 0
        for v in V:
            link = [t for t in es if v in t]
            for S in subsets(V-{v}):
                if any(t-{v} < S for t in link):
                    continue
                assert sum(((1 << len(S&t))-1)*a[v,t] for t in link) <= weight(S)
                ordinary += 1
        M = max(map(weight, es))
        assert 7*min(w.values()) >= M
        for t in es:
            for J in subsets(t):
                assert 7*weight(J) >= (2**len(J)-1)*weight(t)
        L = {S:21*len(es)*weight(S) - 5*M*sum(2**len(S&t)-1 for t in es)
             for S in subsets(V) if S and not any(t < S for t in es)}
        shared += len(L)
        if name not in SPECIAL:
            assert min(L.values()) >= 0
            continue
        raw, bad, unit, deficit, central, fallback = SPECIAL[name]
        I, = triples(raw)
        assert len(es) == 3 and I == frozenset.intersection(*es)
        assert 5*M == unit > deficit
        assert L[I] == central
        assert min(l for s,l in L.items() if not I <= s) == fallback
        excess = {s:l for s,l in L.items() if l < 0}
        assert excess == {s:-deficit for s in triples(bad)}
        assert fallback >= -sum(excess.values())
        for t in excess:
            assert t in es
            assert all(any(u != t and u <= (t|{i}) for u in es) for i in V-t)
            unions = {t.union(*p) for k in range(len(es)+1) for p in combinations(es,k)}
            donors = {s for s in unions if t < s and
                      frozenset.intersection(*(u for u in es if u <= s)) == I}
            assert central*len(donors) >= -sum(excess.values())
        slice_check(name, es, V, L)
    assert ordinary == 20546 and shared == 3754
    print("Vertex inequalities:", ordinary, "Common-leaf tests:", shared)
    print("Three exceptional patterns checked, including pooled slack.")

def slice_check(name, triples, V, slack):
    """Independently check all possible antichains of nonempty minimal rows."""
    def visit(options, chosen=()):
        yield chosen
        for j, x in enumerate(options):
            yield from visit([y for y in options[j+1:] if not x <= y], chosen+(x,))

    slack[frozenset()] = 0
    total = valid = 0
    minimum = None
    for roots in visit([s for s in subsets(V) if s]):
        total += 1
        if not all(any(b <= t for b in roots) for t in triples):
            continue
        valid += 1
        rows = set()
        for t in (*roots, *triples):
            rows |= {t} | {r | t for r in rows}
        value = sum(slack[frozenset.intersection(*(b for b in roots if b <= r))]
                    for r in rows)
        assert value >= 0
        minimum = value if minimum is None else min(minimum, value)
    assert total == {4: 167, 5: 7580}[len(V)]
    assert valid == {"M1": 122, "M2": 3699, "M3": 3564}[name]
    print(f"{name} pooled slices: {valid} covering antichains of {total}, "
          f"minimum slack in table scale {minimum}/63")


def load():
    """Convert public one-based labels to bit masks for all branch checks."""
    for name, (ts, a) in parse().items():
        edges = [sum(1 << (v-1) for v in t) for t in ts]
        assert len(set(edges)) == len(ts)
        weights = {(1 << (v-1), e): a[v, t] for t, e in zip(ts, edges) for v in t}
        yield name, edges, weights


def compare_source(path):
    embedded = parse()
    public = parse(path.read_text(encoding="utf-8"))
    assert public.keys() == embedded.keys()
    for name, (edges, weights) in embedded.items():
        ts, values = public[name]
        assert ts == edges and weights.keys() == values.keys()
        pivot = next(i for i in weights if weights[i])
        scale = Fraction(values[pivot], weights[pivot])
        assert scale > 0 and all(values[i] == scale*weights[i] for i in weights), name
    return len(public)


def check_patterns():
    source = Path(__file__).resolve().parent.parent / "local" / "main.tex"
    if source.exists():
        assert compare_source(source) == 17
    entries = parse()
    assert {key for key, (ts, _) in entries.items()
            if len(frozenset().union(*ts)) == 4} == {"M1"}
    assert all(len(frozenset().union(*ts)) >= 4 for ts, _ in entries.values())
    print("Local table: 17 patterns, unique four-point pattern M1")
    classify(entries)
    positive(entries)
