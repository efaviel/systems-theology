"""Replay the integer certificates read from main.tex. No external packages."""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Use Python without -O. The verifier uses assertions.")

def subsets(V):
    for n in range(len(V)+1):
        yield from map(frozenset, combinations(sorted(V), n))

def triples(text):
    return tuple(frozenset(int(x, 12) for x in word) for word in text.split())

def parse():
    raw = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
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
    assert shared == 3754
    print("Vertex inequalities:", ordinary, "Common-leaf tests:", shared)
    print("Three exceptional patterns checked, including pooled slack.")

def example(k,c,multiplicities,aux,expected):
    """Counts via exact local cubes and untagged unions, without listing tag layers."""
    d = k-c
    n = 5+c+3*d
    cores = (7,11,19)
    generators = tuple(t | (1 << i) for j,t in enumerate(cores)
                       for i in list(range(5,5+c)) + list(range(5+c+d*j,5+c+d*(j+1))))
    assert len(set(generators)) == 3*k
    bare = {0}
    for t in generators:
        bare |= {x|t for x in bare}
    balances = [sum(1 if x & (1 << i) else -1 for x in bare) for i in range(n)]
    center,tip,shared,private = multiplicities
    copies = [center]*2+[tip]*3+[shared]*c+[private]*(3*d)
    rank = aux//2
    assert sum(copies) <= comb(aux,rank)
    size = len(bare)+(2**n)*sum(comb(aux,j) for j in range(rank+1,aux+1))
    for i,b in enumerate(copies):
        v = 1 << i
        actions = cores if i < 2 else [e for e in generators if e&v]
        bits = [1 << r for r in range(n) if any((1 << r)&e for e in actions)]
        def allowed(x):
            return not x&v or any(x&e == e for e in actions)
        assert all(allowed(g) for g in generators) and allowed(0)
        rows = [sum(s) for s in subsets(bits) if allowed(sum(s))]
        seen = set(rows)
        assert all(x|y in seen for x in rows for y in rows)
        scale = b*(1 << (n-len(bits)))
        size += len(rows)*scale
        for j in bits:
            balances[j.bit_length()-1] += scale*sum(1 if x&j else -1 for x in rows)
    assert size == expected and max(balances) < 0
    print(f"k={k} c={c}, {n}+{aux} labels, {size} rows, balances {dict(Counter(balances))}")

if __name__ == "__main__":
    patterns = parse()
    classify(patterns)
    positive(patterns)
    example(6,0,(1247,208,0,1),14,72708259840)
    example(6,1,(2677,446,7,2),16,65087204448)
    example(5,2,(1311,218,7,2),14,575763592)
    example(4,4,(1800,297,18,0),15,10017534)
