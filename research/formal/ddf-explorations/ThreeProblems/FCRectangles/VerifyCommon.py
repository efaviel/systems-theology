"""Verify the three-satellite claw in labeled masks with integer arithmetic."""
from collections import Counter
from itertools import permutations,product
import json
from pathlib import Path


HERE=Path(__file__).resolve().parent
TRIPLES=(7,25,98,388)


def group(t):
    for legs in permutations(range(3)):
        for flips in product((0,1),repeat=3):
            for sat in permutations(range(t)):
                p=[0]*(9+t)
                for i,j in enumerate(legs):
                    p[i]=j
                    p[3+2*i]=3+2*j+flips[i]
                    p[4+2*i]=4+2*j-flips[i]
                for i,j in enumerate(sat):p[9+i]=9+j
                yield p


def verify(proof):
    w=proof['weights']
    t=len(w)-9
    n=len(w);N=1<<n
    if t<0 or any(type(x) is not int or x<0 for x in w) or not any(w):
        raise ValueError("invalid weights")
    d=proof['scale']
    if type(d) is not int or d<=0:raise ValueError("invalid scale")
    A=[s | (1<<i) for s in TRIPLES for i in range(9,n)]
    raw=Counter()
    for a,b,v,k in proof['terms']:
        if any(type(s) is not int for s in (a,b,v,k)) or not 0<=min(a,b,v) or max(a,b,v)>=N or k<=0:
            raise ValueError("invalid transport")
        cover=0
        for g in A:
            if g|v==v:cover|=g
        if a|cover!=v or b|cover!=v:raise ValueError("unreachable common upper")
        raw[a]-=k;raw[b]-=k;raw[a|b]+=k;raw[v]+=k
    residual=[0]*N
    count=0
    src=[(s,v) for s,v in raw.items() if v]
    for p in group(t):
        if any(w[i]!=w[p[i]] for i in range(n)):
            raise ValueError("weights vary over the group")
        count+=1
        im=[0]*N
        for s in range(1,N):
            low=s&-s
            im[s]=im[s^low] | (1<<p[low.bit_length()-1])
        if set(im[g] for g in A)!=set(A):raise ValueError("generator symmetry failure")
        for s,v in src:residual[im[s]]+=v
    for s in range(N):
        if residual[s]!=d*count*sum(x if s>>i&1 else -x for i,x in enumerate(w)):
            raise ValueError("nonzero labeled coefficient")
    return count


if __name__=='__main__':
    data=json.loads((HERE/'Claw3.json').read_bytes())
    print('verified',len(data['terms']),'positive transfers at integer scale',data['scale'],
          'over',verify(data),'coordinate permutations and all',2**len(data['weights']),'labeled masks')

