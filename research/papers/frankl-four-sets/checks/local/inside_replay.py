"""Pure integer conditional-allocation checks for overlaps that include interior choices."""
from pair_average import DEFAULT, bits, subsets, g, card, parse
from collections import Counter
from functools import reduce, lru_cache
from operator import or_
from pathlib import Path
import sys
import json


@lru_cache(None)
def tests(links):
    V=reduce(or_,links)
    return tuple((S,tuple(g(S&t) for t in links)) for S in subsets(V)
                 if all(t&S!=t or S==t for t in links))


def checked_tree(ts,V,public_weights,tree,strong=False):
    checks=Counter()
    m=len(ts)
    target=7*m if strong else 21*(m-1)

    def branch(A,B,node):
        assert not set(A)&set(B)
        assert len(set(A+B))==len(A)+len(B)
        assert node is not None,(A,B)
        def units(r):return m+r-1 if strong else 3*(m-1)+2*(r-1)
        def bound(v):return units(sum(not u&v and u|v not in B for u in ts))
        if node=='table':
            # The exterior-only profile proof already applies. Check every
            # remaining possible interior leaf against its worst multiplicity.
            assert not A
            for t in ts:
                for v in bits(V^t):
                    if t|v in B: continue
                    assert target*public_weights[v]>=bound(v)*sum(public_weights[x] for x in bits(t))
                    checks['base tests']+=1
            checks['base leaves']+=1
            return
        if len(node)==3:
            h,yes,no=node
            assert h&V==h and card(h)==4 and any(h&t==t for t in ts)
            checks['branches']+=1
            branch(A+[h],B,yes)
            branch(A,B+[h],no)
            return

        assert all(type(x)==int and x>=0 for x in node)
        it=iter(node)
        edges=ts+A
        mass={(v,t):next(it) for t in edges for v in bits(t)}
        q={t:next(it) for t in ts}
        w={v:sum(mass[v,t] for t in edges if v&t) for v in bits(V)}
        assert min(w.values())>0
        weight={0:0}
        for s in range(1,V+1):
            if s&V==s:
                weight[s]=weight[s&(s-1)]+w[s&-s]
        for v in bits(V):
            links=tuple(t^v for t in edges if v&t)
            a=[mass[v,t|v] for t in links]
            for S,c in tests(links):
                assert sum(x*y for x,y in zip(c,a))<=weight[S], ('core',A,B,v,S)
                checks['core tests']+=1
        for P in range(1,1<<m):
            incident=tuple(t for i,t in enumerate(ts) if (P>>i)&1)
            pays=[next(it) for _ in incident]
            assert sum(pays)>=units(card(P))*max(q[t] for t in incident),('profile',A,B,P)
            checks['profiles']+=1
            for S,c in tests(incident):
                assert sum(x*y for x,y in zip(c,pays))<=weight[S],('exterior',A,B,P,S)
                checks['exterior tests']+=1
        assert list(it)==[]
        for t in ts:
            guaranteed=0
            remaining=target
            for v in bits(V^t):
                if t|v in A:
                    guaranteed+=w[v]
                    remaining-=bound(v)
                elif t|v not in B:
                    assert w[v]>=bound(v)*q[t],('interior',A,B,v,t)
                    checks['interior tests']+=1
            revenue=guaranteed+max(remaining,0)*q[t]
            cap=max(sum(mass[v,s]<<(card(s&t)-1) for s in edges if s&v) for v in bits(t))
            assert revenue>=cap,('revenue',A,B,t,revenue,cap)
            checks['triple tests']+=1
        checks['certificates']+=1

    branch([],[],tree)
    assert checks['branches']+1==checks['base leaves']+checks['certificates']
    return checks
