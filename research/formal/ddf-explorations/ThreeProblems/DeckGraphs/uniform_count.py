"""Independent Burnside counts for every fixed and one-exception rank profile."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial
from pathlib import Path
import re
import sys

from audit import active, cycle_types


@cache
def stratum(a,b,w,v=None):
    # a equal-weight rows, or a-1 equal weights plus a distinguished
    # row of different weight v.
    if w>b:
        return 0
    subsets=[sum(1<<v for v in x) for x in combinations(range(b),w)]
    total=0
    for typ,mult in cycle_types(b):
        perm=[]
        i=0
        for t in typ:
            perm+=list(range(i+1,i+t))+[i]
            i+=t
        seen=set()
        lens=Counter()
        for x in subsets:
            if x in seen:
                continue
            t=0
            while x not in seen:
                seen.add(x)
                t+=1
                x=sum(1<<perm[i] for i in range(b) if x>>i&1)
            lens[t]+=1
        F=[1]+[0]*a
        for size,num in lens.items():
            for _ in range(num):
                for i in range(size,a+1):
                    F[i]+=F[i-size]
        if v is None:
            total+=mult*F[a]
        else:
            fix=[1]+[0]*b
            for t in typ:
                for i in range(b,t-1,-1):
                    fix[i]+=fix[i-t]
            total+=mult*F[a-1]*fix[v]
    assert total%factorial(b)==0
    return total//factorial(b)


def audit_files(files,complete=False):
    seen=set()
    unrestricted={}
    totals=Counter()
    for f in files:
        for line in Path(f).read_text(encoding="utf-8-sig").splitlines():
            if line.startswith("uniform "):
                a,b,w,count,*rest=map(int,re.findall(r"\d+",line))
                v=None
            elif line.startswith("exception "):
                a,b,w,v,count,*rest=map(int,re.findall(r"\d+",line))
            elif line.startswith("all_profiles "):
                a,b,count,*rest=map(int,re.findall(r"\d+",line))
                assert count==active(a,b),(a,b,count,active(a,b))
                assert rest[-1]==0,(a,b,rest)
                assert (a,b) not in unrestricted
                unrestricted[a,b]=count
                continue
            else:
                continue
            actual=stratum(a,b,w,v)
            assert (a,b,w,v) not in seen
            seen.add((a,b,w,v))
            assert count==actual,(a,b,w,v,count,actual)
            assert rest[-1]==0,(a,b,w,v,rest)
            totals[a+b,v is not None]+=count
    if complete:
        required={(a,m-a,w,None) for m in (16,17) for a in range(5,m-4)
                  for w in range(2,(m-a)//2+1)}
        required.update((6,11,w,v) for w in range(1,6) for v in range(12) if v!=w)
        assert seen==required,seen^required
        assert set(unrestricted)=={(5,12)},unrestricted
    print("Independent cell counts pass",len(seen),"strata",dict(totals))
    if unrestricted:
        print("Independent unrestricted active counts pass",unrestricted)


if __name__=="__main__":
    if sys.argv[1:2]==["--complete"]:
        audit_files(sys.argv[2:],complete=True)
    elif len(sys.argv)>1:
        audit_files(sys.argv[1:])
    else:
        for a in range(5,13):
            b=17-a
            values=[stratum(a,b,w) for w in range(2,b//2+1)]
            print(a,b,values,sum(values))
