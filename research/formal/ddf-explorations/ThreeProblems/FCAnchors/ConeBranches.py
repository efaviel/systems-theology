"""Look for short case splits on exceptions to the homogeneous union cone."""
import gzip,json,sys,time,warnings
from pathlib import Path
from functools import reduce
from math import lcm,gcd
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag,csc_matrix,hstack,vstack
from ConeSearch import program
from ConeExact import verify as verify_plain

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.path.insert(0,str(WORK/"exactlib"))
from flint import fmpz_mat,nmod_mat


def context(f,yes,no,n=9):
    N=1<<n
    roots=list(dict.fromkeys(f+yes))
    rules,old,_=program(roots,n)
    terms=[(a,b,b) if len(r)==2 else (r[0],r[1],r[3]) for r in rules for a,b in [r[:2]]]
    active=set(terms)
    for s in yes:
        for a in range(N):
            item=(a,a|s,s)
            if a!=s and item not in active:terms.append(item);active.add(item)
        for a in range(N):
            for b in range(a+1,N):
                u=a|b
                if u==a or u==b:continue
                item=(a,b,s)
                if item not in active:terms.append(item);active.add(item)
    for s in no:
        for v in range(N):
            item=(s,s|v,v)
            if s!=v and item not in active:terms.append(item);active.add(item)
    I=[];J=[];vals=[]
    for i,(a,b,v) in enumerate(terms):
        I.extend((a,b,a|b,v));J.extend((i,i,i,i));vals.extend((-1,-1,1,1))
    return terms,csc_matrix((vals,(I,J)),shape=(N,len(terms)))


def exact(f,reps,num,wraw,xblocks):
    N=1<<9
    B=len(reps)
    m=B*N
    active=[i for i,q in enumerate(wraw) if q>1e-8]
    cols=[];groups=[]
    for j,((terms,_),xs) in enumerate(zip(reps,xblocks)):
        group=[]
        for t,k in zip(terms,xs):
            if k<=1e-9:continue
            a,b,v=t;c=[0]*(m+1);off=j*N
            c[off+a]-=1;c[off+b]-=1;c[off+(a|b)]+=1;c[off+v]+=1
            group.append((t,len(cols)));cols.append(c)
        groups.append(group)
    for i in active:
        cols.append([(-1 if a>>i&1 else 1) for _ in range(B) for a in range(N)]+[1])
    T=nmod_mat(cols,65521)
    rr,rank=T.rref()
    if rank!=len(cols):raise ValueError(("dependent support",rank,len(cols)))
    piv=[];pos=0
    for i in range(rank):
        while not rr[i,pos]:pos+=1
        piv.append(pos);pos+=1
    mat=fmpz_mat([[c[z] for c in cols] for z in piv])
    rhs=fmpz_mat([[int(z==m)] for z in piv])
    q=mat.solve(rhs)
    den=lcm(*(int(q[i,0].denominator) for i in range(rank)))
    v=[int(q[i,0].numerator)*(den//int(q[i,0].denominator)) for i in range(rank)]
    assert min(v)>=0 and all(sum(a*c[z] for a,c in zip(v,cols))==den*(z==m) for z in range(m+1))
    d=reduce(gcd,v);v=[a//d for a in v];w=[0]*9
    for i,a in zip(active,v[-len(active):]):w[i]=a
    rows=[[[*t,v[k]] for t,k in group if v[k]] for group in groups]
    return dict(family=f,weights=w,split=num,rows=rows)


def verify(row):
    f,w,s=row["family"],row["weights"],row["split"]
    assert all(x>=0 for x in w) and sum(w)>0 and 0<=s<512 and len(row["rows"])==2
    for branch,terms in enumerate(row["rows"]):
        yes=[s] if branch==0 else []
        no=[] if branch==0 else [s]
        roots=f+yes
        counts=[0]*512
        for a,b,v,k in terms:
            assert all(0<=x<512 for x in (a,b,v)) and k>0
            upper=reduce(int.__or__,(g for g in roots if g|v==v),0)
            assert (a|upper==v and b|upper==v) or v in yes or (a|b==b and a in no)
            counts[a]-=k;counts[b]-=k;counts[a|b]+=k;counts[v]+=k
        assert counts==[sum(j if a>>i&1 else -j for i,j in enumerate(w)) for a in range(512)]


def solve_row(j,data):
    f=data["family"]
    tried=[]
    for token in data["tree"]:
        if token<=0 or token in tried:continue
        tried.append(token)
        s=token-1;start=time.monotonic()
        reps=[context(f,[s],[]),context(f,[],[s])]
        P=csc_matrix([[1 if a>>i&1 else -1 for i in range(9)] for a in range(512)])
        M=hstack([block_diag([v for _,v in reps],format="csc"),vstack([-P,-P])],format="csc")
        cols=M.shape[1]
        eq=vstack([M,csc_matrix(np.r_[np.zeros(cols-9),np.ones(9)][None,:])],format="csc")
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            res=linprog(np.zeros(cols),A_eq=eq,b_eq=np.r_[np.zeros(1024),1],method="highs",
                       options={"threads":1,"time_limit":100})
        print("branch",j,s,res.status,round(time.monotonic()-start,2),flush=True)
        if res.success:
            pivot=len(reps[0][0])
            row=exact(f,reps,s,res.x[-9:],[res.x[:pivot],res.x[pivot:-9]])
            verify(row)
            (WORK/"cones"/f"split{j:03d}.json").write_text(json.dumps(row,separators=(",",":")))
            print("EXACT SPLIT",j,s,[len(t) for t in row["rows"]],flush=True)
            return
        if len(tried)>=2:return


if __name__=="__main__":
    data=json.loads(gzip.decompress((HERE/"DirectSources.json.gz").read_bytes()))["records"]
    for k in map(int,sys.argv[1:]):solve_row(k,data[k])

