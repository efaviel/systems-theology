"""Project the homogeneous two-source inequalities to the claw shape orbits."""

import argparse
import time
from fractions import Fraction
from pathlib import Path
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix, vstack
from Claw import Claw


def solve(t, seconds):
    start = time.perf_counter()
    C = Claw(t)
    N = C.size
    _, singles = np.unique(C.diag, return_inverse=True)
    m = int(singles.max())+1
    single = singles.tolist()
    closure = {0}
    for g in C.family:
        closure |= {a|g for a in closure}
    reach = [sum(1<<s for s in {a|g for g in closure}) for a in range(N)]
    terms = {}
    zero = m
    def add(a,b,u,v,source):
        h,i = sorted((a,b))
        j,k = sorted((u,v))
        if (h,i)!=(j,k):
            terms.setdefault((h,i,j,k),source)
    for a in range(N):
        for g in C.family:
            add(single[a],zero,single[a|g],zero,(a,g))
    swap = C.ordered(C.a,C.q)
    for q0,a0 in zip(C.q[np.arange(len(swap))<=swap], C.a[np.arange(len(swap))<=swap]):
        q,a=int(q0),int(a0)
        u=q|a
        if (reach[q] | reach[a]) >> u & 1:
            continue
        common=reach[q]&reach[a]
        while common:
            v=(common&-common).bit_length()-1
            add(single[q],single[a],single[u],single[v],(q,a,v))
            common &= ~reach[v]
    R=np.array(list(terms),dtype=np.int32)
    vals=np.tile(np.array([1.,1.,-1.,-1.]),len(R))
    vals[R.ravel()==zero]=0
    M=coo_matrix((vals,(np.repeat(np.arange(len(R)),4),R.ravel())),shape=(len(R),m+1)).tocsr()
    M.eliminate_zeros()
    scores=np.zeros((3,m+1))
    for s in range(N):
        for k,mask in enumerate((7,504,N-512)):
            scores[k,single[s]]+=(2*(s&mask).bit_count()-mask.bit_count())/mask.bit_count()
    scores[:,-1]=-1
    extra=np.zeros((t,m+1))
    for k in range(1,t+1):
        sat=((1<<k)-1)<<9
        for a in range(512):
            extra[k-1,single[a|sat]]-=2*(2*(a&7).bit_count()+(a&504).bit_count())-12+(a==0)-(a==511)
    b=np.column_stack([np.zeros(m+1),np.ones(m+1)])
    b[-1]=[-N,N]
    b[single[-1]]=[1,1]
    cost=np.zeros(m+1); cost[-1]=1.
    print(f"t={t}: {m} singleton classes; {len(terms)} distinct upper inequalities; "
          f"{time.perf_counter()-start:.2f}s precalculation",flush=True)
    for use_extra in (True,False):
        rows=vstack([M,scores,extra] if use_extra else [M,scores],format="csr")
        out=linprog(cost,A_ub=rows,b_ub=np.zeros(rows.shape[0]),bounds=b,method="highs-ds",
                    options={"time_limit":seconds,"threads":1})
        print(t,"corrected slices",use_extra,"status",out.status,"value",out.fun,flush=True)
        if out.success and out.fun>=-1.e-8:
            import pickle
            scratch=Path(__file__).resolve().parent/'.build'
            scratch.mkdir(exist_ok=True)
            with (scratch/f'claw_common{t}.pickle').open('wb') as f:
                pickle.dump((R,list(terms.values()),single,scores,extra if use_extra else [],out),f)
            print('class multipliers',[-Fraction(v).limit_denominator(10**5)
                  for v in out.ineqlin.marginals[len(R):len(R)+3]],flush=True)
            break
        if out.success and out.fun < -1.e-7:
            break


if __name__=="__main__":
    warnings.filterwarnings("ignore",category=OptimizeWarning)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('t',nargs='+',type=int,choices=[2,3,4])
    p.add_argument('--seconds',type=int,default=40)
    args=p.parse_args()
    for t in args.t:
        solve(t,args.seconds)

