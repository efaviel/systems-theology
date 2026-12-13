"""Price homogeneous union inequalities with up to three inputs on nine-point sources."""
import argparse
import ctypes
import gzip
import itertools
import json
from collections import Counter,defaultdict
from pathlib import Path
import sys
import warnings

ROOT=Path(__file__).resolve().parent
ANCHOR=ROOT.parent/"FCAnchors"
WORK=ROOT/".build"/"ThreeInputExceptions"
sys.dont_write_bytecode=True
sys.path[:0]=[str(ROOT.parent/".build"/"py"),str(ANCHOR),str(ANCHOR/".build"/"exactlib")]
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,hstack,vstack
from ConeSearch import program


def permutations(f):
    fset=set(f)
    cells=defaultdict(list)
    for i in range(9):cells[sum(g>>i&1 for g in f)].append(i)
    groups=sorted(cells.values())
    flat=sum(groups,[])
    result=[]
    for parts in itertools.product(*(itertools.permutations(g) for g in groups)):
        p=[0]*9
        for i,j in zip(flat,itertools.chain.from_iterable(parts)):p[i]=j
        def image(g):
            return sum(1<<p[i] for i in range(9) if g>>i&1)
        if all(image(g) in fset for g in f): result.append([image(a) for a in range(512)])
    return np.array(result,dtype=np.int32)


def orbit_ids(reps):
    ordinals={a:i for i,a in enumerate(sorted(set(reps)))}
    return [ordinals[a] for a in reps]


def counter(r):
    h=len(r)//2
    c=Counter(r[h:])
    c.subtract(r[:h])
    return tuple(sorted((i,v) for i,v in c.items() if v))


class ConstraintSpace:
    def __init__(self,f):
        self.family=list(f)
        group=permutations(f)
        self.group=group
        self.ids=orbit_ids(group.min(axis=0))
        self.pointids=orbit_ids([self.ids[1<<i] for i in range(9)])
        self.dim=max(self.ids)+1
        self.nw=max(self.pointids)+1
        self.sources={}
        self.columns=[]
        self.terms=[]
        for t in program(f,9)[0]: self.add(t)
        p=np.zeros((self.dim,self.nw),dtype=np.int32)
        for a in range(512):
            for i in range(9):p[self.ids[a],self.pointids[i]]+=1 if a>>i&1 else -1
        self.P=p
        self.ws=np.bincount(self.pointids)
    def add(self,r):
        r=tuple(map(int,r))
        key=counter([self.ids[x] for x in r])
        if key and key not in self.sources:
            self.sources[key]=len(self.terms)
            self.terms.append(r)
            self.columns.append(key)
            return True
        return False
    def matrix(self):
        rows=[];vals=[];cols=[]
        for j,col in enumerate(self.columns):
            for i,v in col:rows.append(i);cols.append(j);vals.append(v)
        return csc_matrix((vals,(rows,cols)),shape=(self.dim,len(self.terms)))
    def dual(self):
        matrix=self.matrix()
        n=matrix.shape[1]
        A=vstack([hstack([-matrix.T,csc_matrix((n,1))]),
                  hstack([csc_matrix(self.P.T),self.ws[:,None]])],format="csc")
        result=lp(np.r_[np.zeros(self.dim),-1.],A_ub=A,b_ub=np.zeros(n+self.nw),
                  bounds=[(0,1)]*self.dim+[(0,None)])
        if not result.success: raise ValueError(result.message)
        return result.x[-1],np.ascontiguousarray(result.x[:-1][self.ids])
    def exact(self):
        from flint import fmpz_mat,nmod_mat
        from math import lcm,gcd
        from functools import reduce
        mat=self.matrix()
        nt=len(self.terms)
        A=vstack([hstack([mat,csc_matrix(-self.P)]),
                  csc_matrix(np.r_[np.zeros(nt),self.ws][None,:])],format="csc")
        result=lp(np.r_[np.array([int(len(r)==6) for r in self.terms]),np.zeros(self.nw)],
                  A_eq=A,b_eq=np.r_[np.zeros(self.dim),1.])
        if not result.success: raise ValueError(("primal",result.message))
        for eps in [1e-9,1e-8,1e-11,1e-13]:
            keep=np.where(result.x>eps)[0]
            cols=A[:,keep].toarray().T.astype(int).tolist()
            R,rank=nmod_mat(cols,65521).rref()
            if rank!=len(cols):continue
            piv=[];i=0
            for j in range(rank):
                while not R[j,i]:i+=1
                piv.append(i);i+=1
            F=fmpz_mat([[c[i] for c in cols] for i in piv])
            rhs=fmpz_mat([[int(i==self.dim)] for i in piv])
            sol=F.solve(rhs)
            den=lcm(*(int(sol[j,0].denominator) for j in range(rank)))
            num=[int(sol[j,0].numerator)*(den//int(sol[j,0].denominator)) for j in range(rank)]
            if min(num)<0 or any(sum(c[i]*v for c,v in zip(cols,num))!=den*int(i==self.dim)
                                  for i in range(self.dim+1)):continue
            div=reduce(gcd,num)
            ws=[0]*self.nw;terms=[]
            for j,v in zip(keep,num):
                if v==0:continue
                if j<nt:terms.append([*self.terms[j],v//div])
                else:ws[j-nt]=v//div
            out={"family":self.family,"weights":[ws[i] for i in self.pointids],"terms":terms}
            verify(out)
            return out
        raise ValueError("exact support reconstruction failed")


def lp(c,**kwargs):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return linprog(c,method="highs-ds",options={"threads":1,"time_limit":45},**kwargs)


def verify(proof):
    """Check subset implications, then expand every orbit and compare exact coordinates."""
    f=proof["family"];w=proof["weights"];terms=proof["terms"]
    assert len(w)==9 and all(type(x)==int and x>=0 for x in w) and sum(w)>0
    closure={0}
    for g in f:closure|={x|g for x in closure}
    reach=[{x|g for g in closure} for x in range(512)]
    group=permutations(f).tolist()
    vec=[0]*512
    for *r,k in terms:
        assert type(k)==int and k>0 and len(r) in (2,4,6)
        n=len(r)//2
        for m in range(1,1<<n):
            unions={0}
            for i in range(n):
                if m>>i&1:unions|={x|r[i] for x in unions}
            active=set()
            for i in range(n):
                if m>>i&1:active.update(reach[r[i]])
            for u in unions-{0}:active.update(reach[u])
            assert sum(o in active for o in r[n:])>=m.bit_count(),(f,r,m)
        for g in group:
            for a in r[:n]:vec[g[a]]-=k
            for a in r[n:]:vec[g[a]]+=k
    assert vec==[len(group)*sum(v if a>>i&1 else -v for i,v in enumerate(w)) for a in range(512)]


def solve_on(f,ident,samples,rounds,full):
    lib=ctypes.CDLL(str(WORK/"price.dll"))
    ptr=ctypes.c_void_p
    lib.prepare.argtypes=[ctypes.c_int,ptr]
    lib.price.argtypes=[ptr,ctypes.c_int,ctypes.c_uint,ctypes.c_int,ptr,ctypes.c_double]
    inp=np.asarray(f,dtype=np.int32)
    lib.prepare(len(f),inp.ctypes.data)
    model=ConstraintSpace(f)
    rows=np.empty((14000,6),dtype=np.int32)
    print("model",ident,"mask orbits",model.dim,"point orbits",model.nw,"pair columns",len(model.terms),flush=True)
    for j in range(rounds):
        margin,y=model.dual()
        print("margin",ident,j,margin,"columns",len(model.terms),flush=True)
        if margin<1e-8:
            proof=model.exact()
            out=WORK/(str(ident)+".json")
            out.write_text(json.dumps(proof,separators=(",",":")),encoding="ascii")
            print("EXACT",ident,"terms",len(proof["terms"]),"three",sum(len(r)==7 for r in proof["terms"]),
                  "weights",proof["weights"],flush=True)
            return True
        n=lib.price(y.ctypes.data,samples,1937001+j,len(rows),rows.ctypes.data,1e-7)
        if not n and full:n=lib.price(y.ctypes.data,0,0,len(rows),rows.ctypes.data,1e-7)
        if not n:
            print("NO PRICED COLUMN",ident,"full",full,flush=True)
            return False
        for r in rows[:n]:model.add(r)
    return False


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("indices",type=int,nargs="*")
    ap.add_argument("--samples",type=int,default=400000)
    ap.add_argument("--rounds",type=int,default=35)
    ap.add_argument("--full",action="store_true")
    ap.add_argument("--anchors",action="store_true")
    ap.add_argument("--verify")
    args=ap.parse_args()
    if args.verify:
        doc=json.loads(gzip.decompress(Path(args.verify).read_bytes())) if args.verify.endswith(".gz") else json.loads(Path(args.verify).read_bytes())
        for k,v in doc.get("proofs",{"source":doc}).items():verify(v);print("verified",k)
        return
    if args.anchors:
        files=[ROOT.parent/"FCExact"/".build"/p for p in ("o9_14.txt","o9newA.txt")]
        fs=[list(map(int,l.split()[1:])) for f in files for l in f.read_text().splitlines()]
        for j in args.indices:solve_on(fs[j-1],"anchor"+str(j),args.samples,args.rounds,args.full)
    else:
        src=json.loads(gzip.decompress((ANCHOR/"DirectSources.json.gz").read_bytes()))["records"]
        for j in args.indices:solve_on(src[j]["family"],j,args.samples,args.rounds,args.full)


if __name__=="__main__":main()
