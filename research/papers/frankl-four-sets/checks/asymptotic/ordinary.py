"""Standalone rational certificate checker for the ordinary-path lemma.

Run python -B ordinary.py with ordinary_data.json beside it.
No numerical solver or third-party imports are used.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run the verifier without -O")
DATA = json.loads(Path(__file__).with_name("ordinary_data.json").read_text())
NEED = (13, 16, 16, 16, 7)
DOUBLE = ((0, 1, 2), (0, 1, 3), (2, 4, 5), (5, 6, 7))


def subsets(points):
    for k in range(len(points)+1):
        yield from map(frozenset, combinations(sorted(points), k))


def local(edges, inside, masses, outside=None, trace=False):
    """Return prices and masses, checking all local tests by integer arithmetic."""
    masses = list(map(F, masses))
    assert min(masses) >= 0
    den = lcm(*(x.denominator for x in masses))
    slots = [(v, e) for e in edges for v in sorted(e & inside)]
    a = dict(zip(slots, (int(x*den) for x in masses), strict=True))
    assert len(slots) == len(a)
    w = {v: q*den for v, q in (outside or {}).items()}
    w.update({v: sum(a[v, e] for e in edges if v in e) for v in inside})
    for v in inside:
        inc = [e for e in edges if v in e]
        for S in subsets(set.union(set(), *inc)-{v}):
            if any(e-{v} < S and not (trace and e == edges[-1]) for e in inc):
                continue
            cost = sum(((1 << len(S & e))-1)*a[v, e] for e in inc)
            assert cost <= sum(w[y] for y in S)
    return {v: F(q, den) for v, q in w.items()}, {k: F(q, den) for k, q in a.items()}


def double_parts(size):
    for j in (2, 3, 4):
        for q in combinations(range(2*j), size):
            if (1 in q and 0 not in q) or (2*j-1 in q and 2*j-2 not in q):
                continue
            if q not in DOUBLE[:j]:
                yield j, sum(1 << i for i in q)


def active():
    rows = iter(DATA["active"])
    count = 0
    for shape in ((1,), (2,), (1,1), (3,), (2,1), (1,1,1)):
        for cfg in product(*(double_parts(k) for k in shape)):
            if any(i == j and x > y for i,j,x,y in zip(shape, shape[1:], cfg, cfg[1:])):
                continue
            n, p, edges = 0, set(), []
            for j, mask in cfg:
                edges.extend(frozenset(n+i for i in e) for e in DOUBLE[:j])
                p.update(n+i for i in range(2*j) if (mask >> i) & 1)
                n += 2*j
            outside = {k:3 for k in range(n,n+4-len(p))}
            edges.append(frozenset(p | set(outside)))
            w, _ = local(edges, set(range(n)), next(rows), outside)
            assert min(w.values()) >= 1 and min(w[i] for i in p) >= 2
            count += 1
    assert next(rows,None) is None and count == 852
    print("active crossing arrays",count)


def problems():
    for j in (2,3,4):
        n=2*j
        # An ordinary partner is external or the terminal attachment.
        partners=[n]
        if j<4:
            partners.append(n-1)
        for v in partners:
            for x in range(n):
                if x==v or x==1 or (x==n-1 and v==n):continue
                yield j,x,v


def canonical(n,graph):
    pool=sorted({i for edge in graph for i in edge if i>n})
    def relabel(order):
        d=dict(zip(pool,order))
        return tuple(sorted(tuple(sorted(d.get(x,x) for x in e)) for e in graph))
    return min(relabel(p) for p in permutations(range(n+1,n+len(pool)+1)))


def upgrades(j,x,v,prior):
    n=2*j
    cores=tuple(map(set,DOUBLE[:j]))
    next_free=max([n]+[a for e in prior for a in e])+1
    labels=[i for i in range(n) if i not in (v,x)]
    labels+=list(range(n+1,next_free))
    for edge in list(combinations(labels,2))+[(y,next_free) for y in labels]+[(next_free,next_free+1)]:
        E=set(edge)|{v,x}
        if edge in prior or any(t<=E for t in cores) or (v<n and max(edge)<n):continue
        yield canonical(n,prior+(edge,))


def tips():
    # The original arrays include an additional kind of partner, v<n.
    # Only v=n is required, but the whole table is checked.
    rows = iter(DATA["tips"])
    counts = [0]*4
    for j,x,v in problems():
        n = 2*j
        cores = list(map(frozenset, DOUBLE[:j]))
        prev = {()}
        for k in range(1,4):
            graphs = {g for z in prev for g in upgrades(j,x,v,z)}
            todo = set()
            for g in sorted(graphs):
                if any(canonical(n,g[:i]+g[i+1:]) not in prev for i in range(k)):
                    continue
                counts[k] += 1
                edges = cores+[frozenset(e+(v,x)) for e in g]
                outside = {y:2 for e in g for y in e if y > n}
                outside[v] = 3
                w, _ = local(edges,set(range(n))-{v},next(rows),outside)
                if w[x] < 3:
                    todo.add(g)
            if k >= 4-sum(x in t for t in cores):
                assert not todo
            prev = todo
    assert next(rows,None) is None and counts[1:] == [257,22,2]
    print("point upgrades by number of crossing sets",counts[1:])


def paths(j):
    n = 2*j+1
    points = set(range(n))
    triples = [frozenset((2*i,2*i+1,2*i+2)) for i in range(j)]
    arrays = []
    for k in range(1,5):
        for q in combinations(range(n),k):
            P = frozenset(q)
            if any(t <= P for t in triples):
                continue
            name = f"P{j}/"+"".join(str(i+1) for i in q)
            w,a = local(triples+[P],points,DATA["paths"][name],trace=(k<4))
            assert min(w.values()) >= 3 and max(w.values()) <= F(15,2)
            if k < 4:
                assert all(a[v,P] <= 4 for v in P)
            if j == 0:
                assert a[0,P] == 3
            arrays.append((P,w,a))
    print("P"+str(j),"traces",len(arrays))
    return points,triples,arrays


def floor(k):
    return 1 if k<=2 else 2 if k==3 else 3


@lru_cache(None)
def lines(d):
    rows = [(F(d,3),F(0)), (F(3),F(1)), (1+F(d,6),F(1,3))]
    for y,z in combinations_with_replacement(range(1,7),2):
        if y+z-1>d:
            continue
        slope = F(d,d+2*(y+z+1))
        rows.append((slope*(3+floor(y)+floor(z)),slope))
    return rows


@lru_cache(None)
def vertices(d,l,r):
    xs = {l,r}
    for a,b in lines(d):
        if b and l < (3-a)/b < r:
            xs.add((3-a)/b)
    return [(z,max(F(3),min(a+b*z for a,b in lines(d)))) for z in xs]


def long_paths(j, points, triples, arrays):
    m = NEED[j]
    checks = 0
    for v in points:
        rows = []
        for P,w,a in arrays:
            if v not in P or len(P)==4:
                continue
            for t in range(len(P)):
                for h in range(1,5-len(P)):
                    c = a[v,P]*(1<<t)*((1<<h)-1)/h
                    rows.append((t+h, c, w[v]-3))
        for d in range(1,m+1):
            for f in (0,1):
                r = min(d-f,10) if f else d
                def bound(b):
                    def mx(counts):
                        return max(c-b*u for k,c,u in rows if k in counts)
                    return f*mx([3])+r*mx([1,2])+(d-f-r)*mx([1])
                if bound(0) <= m*floor(d):
                    continue
                assert d>=4
                for a,b in lines(d):
                    assert bound(b) <= m*a, (j,v,d,f,a,b,bound(b)-m*a)
                    checks += 1
    print("P"+str(j),"pointwise affine inequalities",checks)

@lru_cache(None)
def uniform(W,d):
    return max(F(3),min(a+b*(W-3) for a,b in lines(d)))


@lru_cache(None)
def pooled(W,s,D):
    """The minimum total of s uniform prices at total graph size D."""
    if not 4*s<=D<=18*s:
        return F(1000)
    if not s:
        return F(0)
    return min(uniform(W,d)+pooled(W,s-1,D-d) for d in range(4,19))


@lru_cache(None)
def stars(u,r,W,A,B):
    """Maximize price using fixed proportions on one or two lists."""
    assert W >= 2 and A >= 3 and B >= 3
    if not u+r:
        return F(0)
    if not u:
        return stars(r,0,W,B,A)
    if not r:
        return min(W,A,F(u),(W+A)/3,(W+A+2)/(3+F(4,u)))
    n = min(u,r)
    best = F(0)
    for h in (1,2,3):
        p,q = F(h,4),F(4-h,4)
        x,y = p/u,q/r
        # x,y are the individual masses for a unit price.
        bound = min(
            W,1/x,1/y,A/p,B/q,
            (W+A)/(1+2*p),(W+B)/(1+2*q),(W+A+B)/3,
            (W+A+2)/(1+2*(p+2*x+y)),(W+B+2)/(1+2*(q+2*y+x)),
            (A+2*n)/(p+n*(2*x+y)),(B+2*n)/(q+n*(2*y+x)),
            (A+B+2*n)/(1+2*n*(x+y)),(W+2*n)/(1+2*n*(x+y)))
        best = max(best,bound)
    return best


def triangles(s,eta,f,a,b):
    if s == 3:
        # The three counts on exterior pairs can be put in sorted order.
        for x in range(7-f):
            for y in range(x,7-f):
                z = b-x-y
                if y<=z<=6-f:
                    yield ((x,y),(y,z),(z,x))
    else:
        assert s == 2 and eta == 1
        for x in range(7-f):
            if x<=a-x<=6-f:
                yield ((x,b),(a-x,b))


def possible_parts(edges,b,j):
    """Distribute j singleton projections among b exterior doubles."""
    if len(edges)==2:
        yield ((0,j),(0,j))
    else:
        x,y,z = (part[0] for part in edges)
        assert x+y+z==b
        for p in range(x+1):
            for q in range(y+1):
                r = j-p-q
                if 0<=r<=z:
                    yield ((p,q),(q,r),(r,p))


def price_check(limit,W,V,edges,split,skip):
    s = len(edges)
    q = [F(3)]*s
    for _ in range(3):
        for i,(u,r) in enumerate(edges):
            A = V if s==2 else q[(i-1)%s]
            B = q[(i+1)%s]
            q[i] = max(q[i],stars(u,r,W,A,B))
            if split and i != skip:
                g,h = split[i]
                q[i] = max(q[i],1+stars(g,h,W-1,A,B))
            if sum(q)>=limit:
                return True
    return False

def counts(m,eta,s,miss=None):
    for f in range(1+int(s+eta==3)):
        cap = (6-f)*s*eta if miss is None else eta*(5*s+miss-2*f)
        for a in range(min(m-f,cap)+1):
            for b in range(min(m-f-a,(6-f)*s*(s-1)//2)+1):
                for t in range(m-f-a-b+1):
                    D = s*f + a + 2*b + t
                    if 4*s<=D<=m*s:
                        yield f,a,b,t,D


def first_path(profile):
    points,triples,arrays = profile
    for P,w,a in arrays:
        for v in points:
            assert a[v,triples[0]] == (3 if v not in P else 2 if len(P)==1 else F(3,2))
            if v in P:
                assert a[v,P] == (4 if len(P)==1 else 3)
    for m,miss in ((16,0),(17,1),(18,None)):
        total = hard = splits = extra = 0
        for eta,s in product(range(2),range(1,4)):
            for f,a,b,t,D in counts(m,eta,s,miss):
                V = 3+F(3*(a+f),2*m)
                for j in range(b+1):
                    for k in range(t+1):
                        total += 1
                        W = 3+F(3*(a+b+t+f+j+k+(1-eta)*f),2*m)
                        if eta:
                            C = 6*a+18*f+F(15*b+3*t+7*j+3*k,2)
                        else:
                            C = 28*f+9*b+3*t+3*j+k
                        D1 = D+(s-miss if miss is not None else 0)
                        if C<=3*m*s or C<=m*pooled(W,s,D1):
                            continue
                        hard += 1
                        assert s==3 or (s==2 and eta)
                        for edges in triangles(s,eta,f,a,b):
                            for skip in (range(s) if miss==1 else [-1]):
                                if s==2 and miss is not None and any(
                                        i!=skip and e[0]+f>5 for i,e in enumerate(edges)):
                                    continue
                                splits += 1
                                bound = F(C,m)
                                if price_check(bound,W,V,edges,None,skip):
                                    continue
                                assert miss is not None
                                for parts in possible_parts(edges,b,j):
                                    extra += 1
                                    assert price_check(bound,W,V,edges,parts,skip), (
                                        m,eta,s,f,a,b,t,D,j,k,W,V,C,edges,parts,skip)
        print('P1',m,'rows',total,'star rows',hard,'pairs',splits,'partitions',extra,flush=True)

def two_profiles(profile):
    points,triples,base = profile
    yield 0,triples,base
    data = iter(DATA['extra'])
    extra_edges = [frozenset(points-{i}) for i in (4,3,1,0)]
    for cfg in ((0,), (0,1), (0,2), (0,1,2)):
        edges = triples + [extra_edges[i] for i in cfg]
        arrays = []
        for P,_,_ in base:
            w,a = local(edges+[P],points,next(data),trace=len(P)<4)
            assert min(w.values()) >= 3
            if len(P)<4:
                assert max(a[v,P] for v in P) <= (4,F(42,13),F(12,5),F(17,30))[len(cfg)]
            arrays.append((P,w,a))
        yield len(cfg),edges,arrays
    assert next(data,None) is None


def traces(arrays,v,Y,s):
    """For every hit type return cost and price increment pairs."""
    groups = [set() for _ in range(4)]
    for P,w,a in arrays:
        if v not in P or len(P)==4:
            continue
        t = len(Y&P)
        slack = sum(w[i] for i in Y) - sum(
            ((1<<len(T&Y))-1)*z for (y,T),z in a.items() if y == v)
        assert slack >= 0
        for h in range(1,min(s,4-len(P))+1):
            if t+h==3 and len(Y)+s!=3:
                continue
            c = a[v,P]*(1<<t)*((1<<h)-1)-slack
            group = 0 if h+t==3 else 1 if t else 2 if h==2 else 3
            groups[group].add((max(F(0),c),w[v]-3))
    return groups


def pareto(points):
    """Larger fee with smaller increment is the more demanding comparison."""
    out = []
    for c,u in sorted(set(points),key=lambda p:(p[1],-p[0])):
        if not out or c>out[-1][0]:
            out.append((c,u))
    return tuple(out)


@lru_cache(20000)
def combine(left,right):
    return pareto((c+d,u+v) for c,u in left for d,v in right)


@lru_cache(None)
def copies(group,r):
    if not r:
        return ((F(0),F(0)),)
    return combine(copies(group,r-1),group)


@lru_cache(None)
def total_stars(W,V,pair):
    q = [F(3)]*len(pair)
    for _ in range(3):
        for i,(u,r) in enumerate(pair):
            A = V if len(pair) == 2 else q[i-1]
            B = q[(i+1)%len(pair)]
            q[i] = max(q[i],stars(u,r,W,A,B))
    return sum(q)


def second_path(profile):
    for i,edges,arrays in two_profiles(profile):
        m = (16,15,14,12)[i]
        total = hard = splits = 0
        for v in range(5):
            for Y in subsets(set(range(5))-{v}):
                if any(e-{v} <= Y for e in edges if v in e):
                    continue
                for s in (1,2,3):
                    groups = [pareto(g) for g in traces(arrays,v,Y,s)]
                    peak = [max((c for c,u in g),default=0) for g in groups]
                    if max(peak) <= 3*s:
                        continue
                    for f,a,b,t,D in counts(m,len(Y),s):
                        hist = (f,a,b,t)
                        if any(z and not g for z,g in zip(hist,groups)):
                            continue
                        if sum(z*p for z,p in zip(hist,peak)) <= 3*m*s:
                            continue
                        terms = copies((),0)
                        for k in (3,1,2,0):
                            terms = combine(terms,copies(groups[k],hist[k]))
                        for C,u in terms:
                            total += 1
                            W = 3+u/m
                            if C <= 3*m*s or C <= m*pooled(W,s,D):
                                continue
                            hard += 1
                            assert s==3 or (s==2 and len(Y)==1)
                            V = F(3)
                            if s==2:
                                y, = Y
                                for h,num in ((1,a),(2,f)):
                                    if num:
                                        V += num*min(w[y]-3 for P,w,_ in arrays
                                                     if {v,y}<=P and h+len(P)<=4)/m
                            for pair in triangles(s,len(Y),f,a,b):
                                splits += 1
                                assert C <= m*total_stars(W,V,pair), (
                                    i,m,v,Y,s,f,a,b,t,C,W,pair)
        print('P2',m,'extra',i,'rows',total,'star rows',hard,'pairs',splits,flush=True)


def three_extensions(profile):
    points,triples,_ = profile
    extensions = [t|{x} for t in triples for x in sorted(points-t)]
    assert len(set(extensions))==12
    forbidden = []
    for key,values in DATA['seven'].items():
        idx = tuple(map(int,key.split(',')))
        assert len(idx) in (2,3) and len(set(idx))==len(idx)
        assert all(0<=i<12 for i in idx)
        w,a = local(triples+[extensions[i] for i in idx],points,values)
        assert min(w.values())>=1
        forbidden.append(set(idx))
    for choice in combinations(range(12),3):
        assert any(e <= set(choice) for e in forbidden)
    print('P3 internal exclusions',len(forbidden),'covering all 220 triples')


def main():
    active()
    tips()
    paths(0)
    first_path(paths(1))
    second_path(paths(2))
    p = paths(3)
    three_extensions(p)
    long_paths(3,*p)
    long_paths(4,*paths(4))
    print('Path verification passed')


if __name__ == '__main__':
    main()
