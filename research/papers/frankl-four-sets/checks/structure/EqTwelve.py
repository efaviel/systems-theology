"""Exact local checks for the order twelve small-anchor proof."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations

count = Counter()


def test(name, center, prices, links):
    links = tuple((frozenset(e), mass) for e, mass in links)
    assert all(m >= 0 for _,m in links)
    assert sum(m for _,m in links)==center
    support=sorted(set().union(*(e for e,_ in links)))
    for k in range(len(support)+1):
        for S in map(frozenset,combinations(support,k)):
            if any(e<S for e,m in links):
                continue
            cost=sum(((1<<len(e&S))-1)*m for e,m in links)
            pay=sum(prices[j] for j in S)
            assert cost<=pay,(name,prices,links,S,cost,pay)
            count[name]+=1


def equal_triples(name,n,total,W,least):
    # All but one old price are at least W, the other at least least.
    # Partial tests use zero, one or at least two neighbors.
    assert W>=least
    assert total<=least and 3*total<=W+least
    assert (3*n+4)*total<=n*(2*W+least)
    count[name]+=3


def full():
    for normal in (True,False):
        X,B,W=(13,18,14) if normal else (24,34,30)
        w=dict.fromkeys('ijklu',W)
        w.update(x=X,a=X,b=B)
        if normal:
            w['u']=11
        p,q=(9,4) if normal else (17,7)
        for e in ('aui','bui','uij'):
            test('x,a',X,w,[('ab',p),(e,q)])
        n,m=(3,Q(26,3)) if normal else (2,16)
        test('b virtual',m,w,[('xa',m)])
        equal_triples('b old',n,B-m,W,W)
        if normal:
            for k,weight,r in ((2,11,3),(3,14,5)):
                assert r<=X and 3*r<=X+r and 7*r+weight-r<=2*X+B
                equal_triples('covered old',k,weight-r,W,min(W,B-r))
                count['arm']+=3
        else:
            test('regular arm',10,w,[('xab',10)])
            equal_triples('regular old',3,W-10,W,W)
        assert 2*X+B<=8*W


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Please enable Python assertions.")
    full()
    print(dict(count),sum(count.values()))
