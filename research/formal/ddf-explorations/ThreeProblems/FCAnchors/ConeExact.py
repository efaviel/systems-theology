"""Recover and verify a primitive integer certificate from a floating-point LP support."""
from pathlib import Path
from math import gcd,lcm
from functools import reduce
import json
import sys
import time

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.path.insert(0,str(WORK/"exactlib"))


def recover(row):
    from flint import fmpz_mat,nmod_mat
    n=len(row["weights"])
    N=1<<n
    terms=[p for p,v in row["proof"] if v>0]
    active=[i for i,w in enumerate(row["weights"]) if w>1e-8]
    columns=[]
    for p in terms:
        z=[0]*(N+1)
        if len(p)==2:
            a,b=p
            z[a]-=1;z[b]+=1
        else:
            a,b,c,v=p
            z[a]-=1;z[b]-=1;z[c]+=1;z[v]+=1
        columns.append(z)
    for i in active:
        columns.append([(-1 if a>>i&1 else 1) for a in range(N)]+[1])
    ncol=len(columns)
    T=nmod_mat(columns,65521)
    R,r=T.rref()
    assert r==ncol,(r,ncol)
    pivots=[]
    j=0
    for i in range(r):
        while not R[i,j]:j+=1
        pivots.append(j)
        j+=1
    matrix=fmpz_mat([[c[i] for c in columns] for i in pivots])
    rhs=fmpz_mat([[int(i==N)] for i in pivots])
    sol=matrix.solve(rhs)
    den=lcm(*(int(sol[i,0].denominator) for i in range(r)))
    nums=[int(sol[i,0].numerator)*(den//int(sol[i,0].denominator)) for i in range(r)]
    assert min(nums)>=0 and all(sum(x*c[i] for x,c in zip(nums,columns))==den*(i==N) for i in range(N+1))
    div=reduce(gcd,nums)
    nums=[x//div for x in nums]
    w=[0]*n
    for i,v in zip(active,nums[len(terms):]):w[i]=v
    out=[]
    for p,v in zip(terms,nums):
        if not v:continue
        if len(p)==2:
            a,b=p
            out.append([a,b,b,v])
        else:
            a,b,c,x=p
            assert c==a|b
            out.append([a,b,x,v])
    return dict(family=row["family"],weights=w,terms=out)


def verify(row):
    f,w,terms=row["family"],row["weights"],row["terms"]
    n=len(w)
    N=1<<n
    assert len(set(f))==len(f) and all(type(a)==int and 0<=a<N for a in f)
    assert n>0 and all(type(a)==int and a>=0 for a in w) and sum(w)>0
    coeff=[0]*N
    for a,b,v,k in terms:
        assert all(type(j)==int and 0<=j<N for j in (a,b,v)) and type(k)==int and k>0
        h=reduce(int.__or__,(g for g in f if g|v==v),0)
        assert a|h==v and b|h==v
        coeff[a]-=k;coeff[b]-=k;coeff[a|b]+=k;coeff[v]+=k
    assert coeff==[sum(s if a>>i&1 else -s for i,s in enumerate(w)) for a in range(N)]


if __name__=="__main__":
    for j in sys.argv[1:]:
        start=time.monotonic()
        r=recover(json.loads((WORK/f"cone{j}.json").read_bytes()))
        verify(r)
        (WORK/f"integer{j}.json").write_text(json.dumps(r,separators=(",",":")))
        print(j,len(r["terms"]),max(v.bit_length() for v in r["weights"]),
              round(time.monotonic()-start,2),flush=True)

