"""Find and exactly check branch-free integer forcing certificates.

A family member containing two sets also contains their union. An extension
containing either source reaches any common upper image obtained by adjoining
the generators. Together these facts license a two-source transfer.
"""

import argparse
import ctypes
import gzip
import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from time import monotonic
import warnings

for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
sys.dont_write_bytecode=True
from Collect import BASE,HERE,WORK,load_subjects
sys.path.insert(0,str(BASE/".build"/"py"))
import gmpy2
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
from scipy.sparse import coo_matrix,csc_matrix,hstack,vstack

warnings.filterwarnings("ignore",category=OptimizeWarning)


def candidates(n,family):
    N=1<<n
    closure={0}
    for g in family:
        closure|={g|b for b in closure}
    reach=[sum(1<<b for b in {a|g for g in closure}) for a in range(N)]
    arcs={}
    for a in range(N):
        for g in family:
            if a|g!=a:
                arcs.setdefault((a,a|g),g)
    rules=[(a,g) for (a,_),g in arcs.items()]
    for a in range(N):
        for b in range(a+1,N):
            u=a|b
            if ((reach[a]|reach[b])>>u)&1:
                continue
            common=reach[a]&reach[b]
            while common:
                v=(common&-common).bit_length()-1
                rules.append((a,b,v))
                common&=~reach[v]
    return rules


def column(rule):
    if len(rule)==2:
        a,g=rule
        return ((a,-1),(a|g,1))
    a,b,v=rule
    return ((a,-1),(b,-1),(a|b,1),(v,1))


def recover(rows,rhs,variable_count):
    """Recover an independent basic LP solution by sparse exact substitution."""
    eqs=[{k:gmpy2.mpq(v) for k,v in row.items() if v} for row in rows]
    right=list(map(gmpy2.mpq,rhs))
    live=set(range(len(eqs)))
    history=[]
    for _ in range(variable_count):
        uses=Counter(k for i in live for k in eqs[i])
        avail=[i for i in live if eqs[i]]
        if not avail:
            raise ValueError("LP support is dependent")
        i=min(avail,key=lambda i: (len(eqs[i]),min(uses[k] for k in eqs[i])))
        eq=eqs[i]
        p=min(eq,key=lambda k:(uses[k],abs(eq[k])!=1))
        leading=eq.pop(p)
        normalized={k:v/leading for k,v in eq.items()}
        right_i=right[i]/leading
        history.append((p,normalized,right_i))
        live.remove(i)
        for j in live:
            factor=eqs[j].pop(p,0)
            if factor:
                right[j]-=factor*right_i
                for k,v in normalized.items():
                    a=eqs[j].get(k,0)-factor*v
                    if a:
                        eqs[j][k]=a
                    else:
                        eqs[j].pop(k,None)
    if any(eqs[i] or right[i] for i in live):
        raise ValueError("inconsistent active LP support")
    result=[0]*variable_count
    for p,coef,r in reversed(history):
        result[p]=r-sum((v*result[k] for k,v in coef.items()),0)
    return result


def exact_solution(active,matrix,rhs,coeffs):
    rows=[dict() for _ in rhs]
    m=matrix.tocsc()
    for q,k in enumerate(active):
        for pos in range(m.indptr[k],m.indptr[k+1]):
            v=int(m.data[pos])
            if v:
                rows[int(m.indices[pos])][q]=v
    # Most solutions with prescribed integral weights have small denominators.
    guess=[Fraction(float(coeffs[k])).limit_denominator(10000) for k in active]
    if all(sum((v*guess[k] for k,v in row.items()),0)==b for row,b in zip(rows,rhs)):
        return guess
    return recover(rows,rhs,len(active))


def verify(n,family,weights,moves):
    N=1<<n
    if len(weights)!=n or min(weights)<0 or not any(weights):
        raise ValueError("invalid point weights")
    cover=[0]*N
    for v in range(N):
        for g in family:
            if g|v==v:
                cover[v]|=g
    row=[0]*N
    for record in moves:
        transfer=record[:-1]
        amount=record[-1]
        if amount<=0 or max(transfer)>=N or min(transfer)<0:
            raise ValueError("invalid vertex or multiplier")
        if len(transfer)==2:
            a,g=transfer
            if g not in family:
                raise ValueError("invalid ordinary implication")
        else:
            a,b,v=transfer
            if a|cover[v]!=v or b|cover[v]!=v:
                raise ValueError("invalid common upper image")
        for i,sign in column(transfer):
            row[i]+=amount*sign
    if any(row[a]!=sum(w if a>>i&1 else -w for i,w in enumerate(weights)) for a in range(N)):
        raise ValueError("integer multipliers do not equal the point-weight row")


def solve(n,family,old_weights):
    N=1<<n
    rules=candidates(n,family)
    rr=[];cc=[];xx=[]
    for j,r in enumerate(rules):
        for i,v in column(r):
            rr.append(i);cc.append(j);xx.append(v)
    m=coo_matrix((xx,(rr,cc)),shape=(N,len(rules)),dtype=float).tocsc()
    P=np.array([[1 if a>>i&1 else -1 for i in range(n)] for a in range(N)],dtype=int)
    for mode in ("fixed","free"):
        if mode=="fixed":
            eq=m
            rhs=(P@old_weights).tolist()
            cost=np.ones(len(rules))
        else:
            eq=vstack((hstack((m,csc_matrix(-P))),csc_matrix([[0]*len(rules)+[1]*n])),format="csc")
            rhs=[0]*N+[1]
            cost=np.r_[np.ones(len(rules)),np.zeros(n)]
        sol=linprog(cost,A_eq=eq,b_eq=rhs,method="highs",options={"threads":1})
        if sol.status==2:
            continue
        if not sol.success:
            raise RuntimeError(sol.message)
        active=[int(k) for k in np.flatnonzero(sol.x>1e-9)]
        try:
            amounts=exact_solution(active,eq,rhs,sol.x)
        except ValueError:
            active=[int(k) for k in np.flatnonzero(sol.x>0)]
            amounts=exact_solution(active,eq,rhs,sol.x)
        den=math.lcm(*(int(x.denominator) for x in amounts))
        values={k:int(x*den) for k,x in zip(active,amounts) if x}
        if min(values.values())<0:
            raise ValueError("negative reconstructed multiplier")
        if mode=="fixed":
            weights=[v*den for v in old_weights]
        else:
            weights=[values.get(len(rules)+i,0) for i in range(n)]
        moves=[[*rules[k],v] for k,v in values.items() if k<len(rules)]
        common=math.gcd(*weights,*(r[-1] for r in moves))
        weights=[w//common for w in weights]
        for r in moves:
            r[-1]//=common
        verify(n,family,weights,moves)
        return dict(n=n,family=family,weights=weights,moves=moves,mode=mode)
    return None


def run(ids):
    rows=load_subjects()
    out=WORK/"cones"
    out.mkdir(exist_ok=True)
    for i in dict.fromkeys(ids):
        file=out/f"{i:04d}.json.gz"
        if file.exists():
            continue
        st=monotonic()
        result=solve(*rows[i-1])
        if result is None:
            print(i,"NO",round(monotonic()-st,2),flush=True)
            continue
        payload=json.dumps(result,separators=(",",":")).encode()
        pending=file.with_name(f".{i:04d}.{os.getpid()}.tmp")
        pending.write_bytes(gzip.compress(payload,compresslevel=5,mtime=0))
        pending.replace(file)
        print(i,result["mode"],len(result["moves"]),max(result["weights"]).bit_length(),
              round(monotonic()-st,2),flush=True)


if __name__=="__main__":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--row",type=int,nargs="+",default=[])
    p.add_argument("--first",type=int)
    p.add_argument("--last",type=int)
    p.add_argument("--priority",action="store_true")
    args=p.parse_args()
    ids=args.row
    if args.priority:
        from Priority import index
        a,b=index()
        ids+=list(a)+list(b)
    if args.first is not None:
        ids+=list(range(args.first,args.last+1))
    run(ids)
