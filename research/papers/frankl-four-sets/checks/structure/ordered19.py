"""Identify all 19-block upper-list rows under arbitrary relabelling."""
from itertools import permutations, combinations
from math import comb, factorial
from pathlib import Path
import sys

# Rows 6a through 6d from the small-maxima theorem.
TAILS = ((45,46,53,54,57,58), (39,45,54,57,58,60),
         (43,53,54,57,58,60), (51,53,54,57,58,60))


def image(F, points):
    return frozenset(sum(1<<v for i,v in enumerate(points) if t>>i&1) for t in F)


def main(path):
    types = {}
    for name,F in zip('abcd',TAILS):
        orbit={image(F,p) for p in permutations(range(6))}
        assert types.keys().isdisjoint(orbit)
        order=4*factorial(6)//len(orbit)
        print('6'+name,'tails',len(orbit),'automorphisms',order,'lifts',factorial(10)//order)
        types.update(dict.fromkeys(orbit,name))
    eligible=set()
    for F in combinations((t for t in range(64) if t.bit_count()==4),6):
        degrees=[sum(t>>i&1 for t in F) for i in range(6)]
        if min(degrees)>=3 and max(degrees)==6:
            eligible.add(frozenset(F))
    assert types.keys()==eligible and len(eligible)==795
    seen=[]
    for row in path.read_text().splitlines():
        if not row.strip(): continue
        size,*blocks=map(int,row.split())
        G=set(blocks)
        assert size==len(G)==len(blocks)==19
        assert all(0<t<1024 and t.bit_count()==4 for t in G)
        A=[v for v in range(10) if sum(t>>v&1 for t in G)==13]
        a=sum(1<<v for v in A)
        link=[t^a for t in G if t&a==a]
        B=[v for v in range(10) if sum(t>>v&1 for t in link)==7]
        assert len(A)==len(B)==2
        old=sorted(set(range(10))-set(A+B))
        expected={a|sum(1<<v for v in B)}|{a|(1<<x)|(1<<v) for x in old for v in B}
        assert expected=={t for t in G if t&a}
        tail=frozenset(sum(1<<i for i,v in enumerate(old) if t>>v&1) for t in G-expected)
        name=types[tail]
        p=next(p for p in permutations(old) if image(TAILS['abcd'.index(name)],p)==G-expected)
        print('6'+name,'centers',A,'second pair',B,'tail images',p)
        seen.append(name)
    assert sorted(seen)==list('abcd')
    print('Labelled maximum families',comb(10,2)*comb(8,2)*len(eligible))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    here=Path(__file__).resolve().parent
    main(Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'bases/data/c19.rem')
