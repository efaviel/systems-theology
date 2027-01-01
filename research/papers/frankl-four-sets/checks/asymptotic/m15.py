"""Rational supplement for the three-point case of the sharp ordinary lemma.

Place this file beside the sharp ordinary.py and ordinary_data.json.
"""
import ordinary as o
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product


def tips():
    # The original arrays include an additional kind of partner, v<n.
    # Only v=n is required, but the whole table is checked.
    rows = iter(o.DATA["tips"])
    counts = [0]*4
    for j,x,v in o.problems():
        n = 2*j
        cores = list(map(frozenset, o.DOUBLE[:j]))
        prev = {()}
        for k in range(1,4):
            graphs = {g for z in prev for g in o.upgrades(j,x,v,z)}
            todo = set()
            for g in sorted(graphs):
                if any(o.canonical(n,g[:i]+g[i+1:]) not in prev for i in range(k)):
                    continue
                counts[k] += 1
                edges = cores+[frozenset(e+(v,x)) for e in g]
                outside = {y:2 for e in g for y in e if y > n}
                outside[v] = 3
                w, _ = o.local(edges,set(range(n))-{v},next(rows),outside)
                if v == n and k >= 3-sum(x in t for t in cores):
                    assert w[x] >= F(5,2)
                if w[x] < 3:
                    todo.add(g)
            if k >= 4-sum(x in t for t in cores):
                assert not todo
            prev = todo
    assert next(rows,None) is None and counts[1:] == [257,22,2]
    print("point upgrades by number of crossing sets",counts[1:])


@lru_cache(None)
def omitted(d):
    # Graph vertices have price at least 3/4 + (3/8)*degree.
    return min((F(3*k,4)+F(3*r,8))/(r+min(d,k*(k-1)//2,r//2))
               for k in range(1,2*d+1)
               for r in range(k,min(6*k,d+k*(k-1)//2,2*d)+1))


SAT = (None,F(3,2),F(3,2),F(5,2),F(3),F(3),F(3))


@lru_cache(None)
def plain(W,d,mate=0,V=0):
    caps=[d*omitted(d), W]
    caps.append((W+F(d,2))/3)
    for i,j in combinations_with_replacement(range(1,7),2):
        if i+j-1>d:
            continue
        prices=[]
        if i+j <= d-mate+3:
            prices.append(SAT[i]+SAT[j])
        if i == mate:
            prices.append(V+SAT[j])
        if j == mate:
            prices.append(V+SAT[i])
        if prices:
            caps.append(d*(W+min(prices))/(d+2*(i+j+1)))
    return max(F(3),min(caps))


@lru_cache(maxsize=40000)
def pair_offer(u,v,W,A,B,mode,g):
    W=W-g
    A=A-2*g*mode
    # Split between two disjoint lists of edges, sharing at most min(u,v) leaves.
    if u+v==0:return F(3)
    best=F(3)
    for r in ((F(0),) if u==0 else (F(1),) if v==0 else (F(1,6),F(1,5),F(1,4),F(5,16),F(8,25),F(11,26),F(1,3),F(2,5),F(1,2),F(3,5),F(2,3),F(3,4),F(4,5),F(5,6))):
        a=r
        b=1-a
        x,y=(a/u if u else F(0)),(b/v if v else F(0))
        n=min(u,v)
        price=min(
            W,(1/x if x else 100),(1/y if y else 100),(A/a if a else 100),(B/b if b else 100),
            (W+A)/(1+2*a),(W+B)/(1+2*b),(W+A+B)/3,
            (W+A+2)/(1+2*(a+2*x+y)),(W+B+2)/(1+2*(b+2*y+x)),
            ((A+2*n)/(a+n*(2*x+y)) if a else 100), ((B+2*n)/(b+n*(x+2*y)) if b else 100),
            (A+B+2*n)/(1+n*(2*x+2*y)), (W+2*n)/(1+n*(2*x+2*y)))
        if not g:
            best=max(best,price)
            continue
        coef=(1+2*a+2*y) if mode else 1+2*(min(u,2)*x+min(v,2)*y)
        price=min(price,(12-7*g)/coef)
        best=max(best,price+g)
    return best


@lru_cache(None)
def pooled(W,s,D):
    if not 4*s<=D<=18*s:
        return F(1000)
    if not s:
        return F(0)
    return min(plain(W,d)+pooled(W,s-1,D-d) for d in range(4,19))


def assignments(s,t):
    for i in range(t+1):
        if s==2:
            yield (i,t-i)
        else:
            for j in range(t+1-i):
                yield (i,j,t-i-j)


def verify(m,miss):
    total=hard=residual=checks=0
    for eta,s in product(range(2),range(1,4)):

        for f,a,b,t,D in o.counts(m,eta,s,miss):
            V = 3+F(3*(a+f),2*m)
            for j,k in product(range(b+1),range(t+1)):
                total+=1
                W = 3+F(3*(a+b+t+f+j+k+(1-eta)*f),2*m)
                C = 6*a+18*f+F(15*b+3*t+7*j+3*k,2) if eta else 28*f+9*b+3*t+3*j+k
                D1 = D+(s-miss if miss is not None else 0)
                if C<=3*m*s or C<=m*pooled(W,s,D1):
                    continue
                if eta and s==1 and C<=m*plain(W,D1,a+D1-D,V):continue
                assert s==3 or (s==2 and eta)
                hard+=1
                for edges in o.triangles(s,eta,f,a,b):
                    for skip in (range(s) if miss==1 else [-1]):
                        if s==2 and miss is not None and any(
                                i!=skip and e[0]+f>5 for i,e in enumerate(edges)):
                            continue
                        bound=F(C,m)
                        if o.price_check(bound,W,V,edges,None,skip):continue
                        if miss is not None and all(o.price_check(bound,W,V,edges,parts,skip) for parts in o.possible_parts(edges,b,j)):continue
                        residual+=1
                        extra=[int(miss is not None and z!=skip) for z in range(s)]
                        for rest in assignments(s,D-s*f-2*b-(a if s==2 else 0)):
                            ds=[sum(e)+f+r for e,r in zip(edges,rest)]
                            if min(ds)<4 or max(ds)>m:continue
                            checks+=1
                            q=[plain(W,d+x,e[0]+f+x if s==2 else 0,V) for d,x,e in zip(ds,extra,edges)]
                            for _ in range(4):
                                if C<=m*sum(q):break
                                for z,(u,r) in enumerate(edges):
                                    A=V if s==2 else q[z-1]
                                    B=q[(z+1)%s]
                                    q[z]=max(q[z],pair_offer(u,r,W,A,B,int(s==2),F(0)))
                                    if extra[z]:q[z]=max(q[z],pair_offer(u,r,W,A,B,int(s==2),F(1,2)))
                            assert C<=m*sum(q), (C,W,V,D,edges,ds,extra)
    print("m",m,"count profiles, star profiles, residual triangles, degree tuples",
          total,hard,residual,checks)


if __name__ == "__main__":
    tips()
    for m,miss in ((15,0),(16,1),(17,None)):
        verify(m,miss)
    print("three-point refinement passed")
