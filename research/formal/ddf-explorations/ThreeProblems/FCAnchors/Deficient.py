"""Certify strict negative coordinate sums for rejected nine-point anchors."""
from __future__ import annotations
import json
from pathlib import Path
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from TestWeights import ROOT as HERE, COST, EXE, POINTS, SUPER, Pivot, load, score
import subprocess


def basic_cases(fam):
    samples={}
    gaps=[]
    for i,p in enumerate(POINTS):
        d=p
        for g in fam:
            if g & (1<<i):
                d &= ~SUPER[g]
        gaps.append(d)
        samples[score(d)]=d
        for core in range(1,512):
            if core&(1<<i) and 2<=core.bit_count()<=3:
                z=d&~SUPER[core]
                samples[score(z)]=z
    for i,d in enumerate(gaps):
        for h in gaps[:i]:
            z=d|h
            samples[score(z)]=z
    return samples


def dual(fam,samples):
    rows=list(samples)
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options")
        ans=linprog(np.ones(len(rows)),A_ub=np.array(rows).T,b_ub=-np.ones(9),
                    bounds=(0,None),method="highs",options={"threads":1})
    if not ans.success:
        return None
    for factor in (1,2,4,8,16,64,100,1000,1000000):
        weights=[round(x*factor) for x in ans.x]
        sums=[sum(w*r[i] for w,r in zip(weights,rows)) for i in range(9)]
        if max(sums)<0:
            return dict(family=fam, holes=[(w,hex(samples[r])) for w,r in zip(weights,rows) if w],
                        sums=sums)


def certificate(fam):
    samples=basic_cases(fam)
    domain=[]
    for i,p in enumerate(POINTS):
        for g in fam:
            if g & (1<<i):
                p &= ~SUPER[g]
        domain.append(p)
    pivots=[Pivot(i,d) for i,d in enumerate(domain)]
    for turn in range(40):
        result=dual(fam,samples)
        if result:
            return result
        rows=list(samples)
        A=np.array([*rows,[1]*9])
        low=np.array([0]*len(rows)+[1])
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message="Unrecognized options")
            ans=milp(np.ones(9),integrality=np.ones(9),bounds=Bounds(0,100000),constraints=LinearConstraint(A,low,np.inf),options={"threads":1})
        if not ans.success:
            raise RuntimeError("dual/primal both infeasible")
        w=[round(x) for x in ans.x]
        c=COST @ np.array(w)
        found=False
        for i,p in enumerate(pivots):
            z=p.max_ideal(c)
            r=score(z)
            if sum(a*b for a,b in zip(r,w))<0:
                samples[r]=z
                found=True
            for d in domain:
                co=c.copy()
                co[[s for s in range(512) if d>>s & 1]]=0
                z=d|p.max_ideal(co)
                r=score(z)
                if sum(a*b for a,b in zip(r,w))<0:
                    samples[r]=z
                    found=True
        if found:
            continue
        tree=HERE/".build"/"screen.tree"
        inp=" ".join(map(str,[9,len(fam),*fam,*w]))
        z=subprocess.run([EXE,"search",tree,"200000","2"],input=inp,text=True,capture_output=True)
        print("exact check",turn,w,z.stdout.splitlines()[-1],flush=True)
        if z.stdout.startswith("COUNTEREXAMPLE "):
            total,sz,*sets=map(int,z.stdout.splitlines()[0].split()[1:])
            holes=((1<<512)-1)^sum(1<<s for s in sets)
            r=score(holes)
            assert sum(a*b for a,b in zip(r,w))==total<0 and len(sets)==sz
            samples[r]=holes
        else:
            break
    return None


def verify(rec):
    fam=rec["family"]
    signed=[0]*9
    allsets=(1<<512)-1
    for w,hs in rec["holes"]:
        holes=int(hs,16)
        assert w>0 and 0<=holes<=allsets
        members={a for a in range(512) if not (holes>>a)&1}
        assert all((x|y) in members for x in members for y in members)
        assert all((x|g) in members for x in members for g in fam)
        for i in range(9):
            signed[i]+=w*(2*sum(bool(x & (1<<i)) for x in members)-len(members))
    assert signed==rec["sums"] and max(signed)<0


def main():
    fams=load(HERE.parent/"FCExact"/".build"/"o9_14.txt")
    rows=[]
    for idx in (22,56,187,215):
        r=certificate(fams[idx-1])
        if r:
            verify(r)
            rows.append(dict(anchor=idx,**r))
            print(idx,len(r["holes"]),r["sums"],flush=True)
    if rows:
        (HERE/"Deficient14.json").write_text(json.dumps(rows,indent=1),encoding="ascii")


if __name__=="__main__":
    main()
