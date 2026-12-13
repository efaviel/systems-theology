"""Search for weights that close every flow relaxation near the top of a tree.

Linear programming only proposes integer prices. The ordinary flow and Lean
certificate checkers remain responsible for proving any successful shortcut.
"""

import argparse
import ctypes
from fractions import Fraction
from functools import reduce
from math import gcd,lcm
import os
import sys
import warnings
from pathlib import Path

for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[var]="1"
sys.dont_write_bytecode=True
from Factor import BASE,HERE,WORK,action,read_subject
sys.path.insert(0,str(BASE/".build"/"py"))
from scipy.optimize import OptimizeWarning,linprog
from scipy.sparse import coo_matrix
warnings.filterwarnings("ignore",category=OptimizeWarning)


def frontier(cert,depth):
    n=cert["n"]
    group=[action(n,p) for p in cert["group"]]
    nodes=iter(cert["tree"])
    result=[]
    def go(yes,no,grp,k):
        token,_=next(nodes)
        if k==0 or not token:
            if k>=0:
                result.append((yes,no))
            k=-1
        if token:
            a=token-1
            o={p[a] for p in grp}
            go(yes|{a},no,[p for p in grp if p[a]==a],k-1)
            go(yes,no|o,[p for p in grp if all(p[x] in o for x in o)],k-1)
    go(set(),set(),group,depth)
    return result


def candidate(cert,depth):
    n=cert["n"];N=1<<n;family=set(cert["family"])
    row=[];col=[];vals=[]
    eq=nvar=0
    def post(r,c,v):
        row.append(r);col.append(c);vals.append(v)
    for i in range(n):
        post(0,i,1)
    eq=1;nvar=n
    for code in cert["group"]:
        for i in range(n):
            j=(code>>(4*i))&15
            if i<j:
                post(eq,i,1);post(eq,j,-1)
                eq+=1
    for yes,no in frontier(cert,depth):
        base=eq
        F=N;T=N+int(bool(no))
        eq+=N+int(bool(no))+int(bool(yes))
        def edge(a,b):
            nonlocal nvar
            post(base+a,nvar,1);post(base+b,nvar,-1);nvar+=1
        for a in range(N):
            for i in range(n):
                post(base+a,i,1 if a>>i&1 else -1)
            for b in {a|g for g in family|yes}-{a}:
                edge(a,b)
            if no:
                edge(F,a)
            if yes:
                edge(a,T)
        for x in no:
            edge(x,F)
        for x in yes:
            edge(T,x)
    matrix=coo_matrix((vals,(row,col)),shape=(eq,nvar)).tocsc()
    sol=linprog([0]*nvar,A_eq=matrix,b_eq=[1]+[0]*(eq-1),bounds=(0,None),
                method="highs",options={"threads":1})
    if not sol.success:
        if sol.status!=2:
            raise RuntimeError(sol.message)
        return None
    q=[Fraction(float(v)).limit_denominator(1000000) for v in sol.x[:n]]
    scale=lcm(*(x.denominator for x in q))
    w=[round(x*scale) for x in q]
    unit=reduce(gcd,w)
    return [v//unit for v in w]


if __name__=="__main__":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--row",type=int,nargs="*",default=[])
    p.add_argument("--first",type=int)
    p.add_argument("--last",type=int)
    p.add_argument("--step",type=int,default=1)
    p.add_argument("--depth",type=int,nargs="+",default=[0])
    a=p.parse_args()
    ids=a.row
    if a.first is not None:
        ids+=list(range(a.first,a.last+1,a.step))
    for i in ids:
        if i in (1,1284):
            continue
        c=read_subject(WORK/"trees"/f"{i:04d}.json.gz")
        for depth in a.depth:
            w=candidate(c,depth)
            print(i,depth,"YES "+" ".join(map(str,w)) if w else "NO",flush=True)
            if w:
                break
