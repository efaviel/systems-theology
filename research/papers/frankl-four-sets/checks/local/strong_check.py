"""Check the sharp average-overlap bound with every shared choice included."""
from inside_replay import checked_tree,tests
from pair_average import DEFAULT, parse, bits, card, g
from pair_cover import graph, score, witness
from pathlib import Path
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
import json
import sys


def exterior(name,ts,w):
    m=len(ts)
    counters=Counter()
    def weight(S):return sum(w[v] for v in bits(S))
    for p in range(1,1<<m):
        P=tuple(t for i,t in enumerate(ts) if (p>>i)&1)
        req=F(m+len(P)-1,7*m)*max(weight(t) for t in P)
        counters['profiles']+=1
        if len(P)==m==3:
            # The original common-leaf pooling proof applies at exactly this price.
            assert req==F(5,21)*max(weight(t) for t in P)
            counters['pooled']+=1
            continue
        works=False
        for T in P:
            if weight(T)>=7*req:
                assert all(weight(s)>=req*c[0] for s,c in tests((T,)))
                works=True
        for T,U in combinations(P,2):
            h=g(T&U)
            b=F(7*weight(T)-h*weight(U),49-h*h)
            d=F(7*weight(U)-h*weight(T),49-h*h)
            assert min(b,d)>=0
            assert all(b*c[0]+d*c[1]<=weight(s) for s,c in tests((T,U)))
            if b+d>=req:works=True
        if works:
            counters['singleton or pair']+=1
            continue
        charge=req/len(P)
        for s,c in tests(P):
            assert charge*sum(c)<=weight(s),(name,p,s)
            counters['uniform tests']+=1
        counters['uniform']+=1
        print(name,'uniform split needed on profile mask',p,'charge',charge)
    return counters


def average_threshold():
    for m in (3,4,5):
        for k,r in ((5,F(5,2)),(6,F(1))):
            first=int(r*(m-1))+1
            assert m*k+first>=7*m
    examples=((4,4,[7]*4),(5,F(5,2),[7,7,3,6,6,1,1,4]),(6,1,[7]+[1]*5+[6]*5))
    for k,b,profiles in examples:
        N=graph(0,profiles)
        avgs=[F(sum(len(N[i]&N[j]) for j in range(3) if i!=j),2) for i in range(3)]
        assert min(avgs)==b and set(len(N[i]) for i in range(3))=={k}
        assert score(N,0)<4 and len(N)+2=={4:9,5:13,6:16}[k]
        witness(N,0)
        print('Sharp example',k,'leaves, minimum average',b,'score',score(N,0))


def main(path):
    total=Counter();outside=Counter()
    for name,ts,w in parse(path):
        outside.update(exterior(name,ts,w))
        tree='table'
        if name in ('X','D','E','P','Z','Y'):
            tree=json.loads(Path(__file__).with_name('strong_'+name+'.json').read_text(encoding='ascii'))
        counts=checked_tree(ts,sum(w),w,tree,strong=True)
        total.update(counts)
        print(name,'integer certificates',counts['certificates'])
    print('Exterior base',dict(outside))
    print('Interior branches',dict(sorted(total.items())))
    average_threshold()


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    main(Path(sys.argv[1]) if len(sys.argv)>1 else DEFAULT)
