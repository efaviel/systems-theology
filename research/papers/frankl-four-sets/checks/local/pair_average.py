"""Independent integer replay for PairAverage.tex using the displayed paper table.

Run from this directory as python -B pair_average.py [path-to-main.tex].
No imports from the public checker or external packages.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import re
import sys

DEFAULT = Path(__file__).resolve().with_name("main.tex")


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s


def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b


def card(s):
    return s.bit_count()


def g(s):
    return (1 << card(s))-1


def parse(path):
    names = []
    for line in path.read_text(encoding='utf8').splitlines():
        match = re.fullmatch(r'([A-Z0-9]+) & ([0-9ab ]+) & ([0-9/, ]+)\\\\', line)
        if not match:
            continue
        name, triples, groups = match.groups()
        names.append(name)
        ts, w = [], Counter()
        for word, group in zip(triples.split(), groups.strip().split(' / '), strict=True):
            vertices = [1 << (int(x, 12)-1) for x in word]
            assert len(set(vertices)) == len(vertices) == 3
            ts.append(sum(vertices))
            for v, z in zip(vertices, map(int, group.split(',')), strict=True):
                assert z >= 0
                w[v] += z
        assert min(w.values()) > 0 and len(ts) == len(set(ts)) >= 3
        yield name, ts, w
    assert len(names) == len(set(names)) == 17


def profile_check(path):
    counts = Counter()
    for name, ts, w in parse(path):
        m = len(ts)
        weight = lambda u: sum(w[v] for v in bits(u))
        # All prices are integer numerator-denominator pairs.
        offers = {}
        for j, T in enumerate(ts):
            offers[1 << j] = weight(T), 7
            for S in subsets(T):
                assert 7*weight(S) >= g(S)*weight(T)
                counts["singleton_tests"] += 1
        for i, j in combinations(range(m), 2):
            T, U = ts[i], ts[j]
            h = g(T & U)
            a, b = 7*weight(T)-h*weight(U), 7*weight(U)-h*weight(T)
            denom = 49-h*h
            assert min(a,b) >= 0 and denom > 0
            assert (a+b)*(7+h) == denom*(weight(T)+weight(U))
            offers[(1<<i)|(1<<j)] = a+b, denom
            counts["pairs"] += 1
            for J in subsets(T|U):
                if any(J & v == v and J != v for v in (T,U)):
                    continue
                assert a*g(J&T)+b*g(J&U) <= denom*weight(J), (name,i,j,J)
                counts["pair_tests"] += 1
        for P in range(1,(1<<m)-1):
            largest = max(weight(T) for j,T in enumerate(ts) if (P>>j)&1)
            base = (3*(m-1)+2*(card(P)-1))*largest
            assert any((P&E)==E and 21*(m-1)*num >= base*den
                       for E,(num,den) in offers.items()), (name,P)
            counts["proper_profiles"] += 1
        counts["systems"] += 1
    print("Pair prices",dict(sorted(counts.items())))


def trace_check():
    core = (7,11,13)
    counts, maxima = Counter(), {}
    special = {(1,2,3),(1,4,5),(2,4,6)}
    # Directly inspect every subset of the 16 potential core rows.
    for mask in range(1<<16):
        B = [x for x in range(16) if mask >> x & 1]
        if any(not (mask >> (x|z) & 1) for x,z in combinations(B,2)):
            continue
        D, causes = 0, {}
        for X in B:
            forced = X
            for Z in B:
                if X|Z == X:
                    forced &= Z
            D += 4-2*card(X)+card(forced)
            for j,T in enumerate(core):
                Y = X|T
                if not (mask >> Y & 1):
                    causes[Y] = causes.get(Y,0) | (1<<j)
        signature = tuple(sorted(causes.values()))
        key = len(causes),signature in special
        counts[key] += 1
        maxima[key] = max(maxima.get(key,-100), D)
        assert D <= (8 if signature in special else 2*len(causes))
    assert sum(counts.values()) == 4960
    for T,U in combinations(core,2):
        for J in subsets(T|U):
            if (T & J == T and J != T) or (U & J == U and J != U):
                continue
            assert 2*(g(J&T)+g(J&U)) <= 7*card(J)
    print("M1 traces (missing rows, exceptional), number, maximum adjusted deficit")
    for key in sorted(counts):
        print(key, counts[key], maxima[key])


def small_examples():
    for k, coefficients in ((1,[2,1,1,1,2]),(2,[143,75,75,75,52,52])):
        n = k+4
        quad = {t|y for t in (7,11,13) for y in bits((1<<n)-16)}
        balance = [0]*n
        for v,c in enumerate(coefficients):
            B = {x for x in range(1<<n) if not (x >> v & 1) or
                 any((e >> v & 1) and x&e == e for e in quad)}
            assert quad <= B and all((x|y) in B for x in B for y in B)
            for i in range(n):
                balance[i] += c*sum(1 if x>>i&1 else -1 for x in B)
        assert max(balance) < 0
        print("M1 common",k,"balance",balance)


def common_three():
    # Integer blocking flows on a layered residual network. This rechecks
    # Liu's positive weight row on the stated generators without a catalogue.
    weights = (15,12,12,12,8,8,8)
    core = (7,11,13)
    gens = {t|y for t in core for y in (16,32,64)}
    N = 128
    cost = [sum(w if (x>>j)&1 else -w for j,w in enumerate(weights))
            for x in range(N)]
    target = sum(-z for z in cost if z<0)
    source,sink = N,N+1
    count = Counter()

    def negative_cut(inside,outside):
        graph = [[] for _ in range(N+2)]
        def edge(u,v,c):
            forward = [v,c,len(graph[v])]
            back = [u,0,len(graph[u])]
            graph[u].append(forward)
            graph[v].append(back)
        for x,z in enumerate(cost):
            if z<0: edge(source,x,-z)
            if z>0: edge(x,sink,z)
            for h in sorted(gens|inside):
                if x|h != x:
                    edge(x,x|h,target)
        for x in inside: edge(source,x,target)
        for x in outside: edge(x,sink,target)
        flow = 0
        while flow<target:
            level = [-1]*(N+2)
            level[source]=0
            queue=[source]
            for x in queue:
                for y,c,_ in graph[x]:
                    if c and level[y]<0:
                        level[y]=level[x]+1
                        queue.append(y)
            if level[sink]<0:
                cut = set(queue)-{source}
                assert inside<=cut and cut.isdisjoint(outside)
                assert all(x|h in cut for x in cut for h in gens|inside)
                assert sum(cost[x] for x in cut)==flow-target <0
                return cut
            step = [0]*(N+2)
            def push(x, amount):
                if x==sink: return amount
                while step[x] < len(graph[x]):
                    e = graph[x][step[x]]
                    y,remaining,back = e
                    if remaining and level[y]==level[x]+1:
                        f = push(y,min(remaining,amount))
                        if f:
                            e[1]-=f
                            graph[y][back][1]+=f
                            return f
                    step[x]+=1
                return 0
            while flow<target and (add:=push(source,target-flow)):
                flow += add
        return None

    def branch(inside,outside):
        count['nodes'] += 1
        cut = negative_cut(inside,outside)
        if cut is None:
            count['certified'] += 1
            return
        conflicts = {x:sum((x|y) not in cut for y in cut) for x in cut}
        x = max(cut,key=lambda v:(conflicts[v],-v))
        assert conflicts[x]>0 and x not in inside|outside, (cut,x)
        branch(inside|{x},outside)
        branch(inside,outside|{x})
    branch(set(),set())
    assert count['nodes']==2*count['certified']-1
    print("M1 three common, target",target,"nodes",count['nodes'],"sufficient flows",count['certified'])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    profile_check(Path(sys.argv[1]) if len(sys.argv)>1 else DEFAULT)
    trace_check()
    small_examples()
    common_three()
