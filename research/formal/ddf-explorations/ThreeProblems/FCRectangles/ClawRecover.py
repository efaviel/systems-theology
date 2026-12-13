"""Recover a small exact common-upper proof of the three-satellite claw."""

from collections import Counter
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
import json
from pathlib import Path
import pickle
import sys
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix

HERE=Path(__file__).resolve().parent


def solve(t, weight_vectors):
    from Claw import Claw
    with (HERE/'.build'/f'claw_common{t}.pickle').open('rb') as f:
        R, raw, single, scores, extra, _ = pickle.load(f)
    C=Claw(t)
    m=max(single)+1
    # The upper and lower bound multipliers at empty and top are equivalent
    # to this ordinary transitive generator implication.
    R=np.vstack([R,[single[0],m,single[-1],m]])
    raw=raw+[(0,C.size-1,C.size-1)]
    vals=np.tile(np.array([-1.,-1.,1.,1.]),len(R))
    target=R.ravel()!=m
    M=coo_matrix((vals[target],(R.ravel()[target],np.repeat(np.arange(len(R)),4)[target])),
                 shape=(m,len(R))).tocsc()
    M.sum_duplicates();M.eliminate_zeros()
    sys.path.insert(0,str(HERE.parent/'FCBulk'))
    from UnionCone import exact_solution
    for core,wing,sat in weight_vectors:
        weights=[core]*3+[wing]*6+[sat]*t
        rhs=[0]*m
        for a,j in enumerate(single):
            rhs[j]+=sum(w if (a>>i)&1 else -w for i,w in enumerate(weights))
        opt=linprog(np.ones(len(R)),A_eq=M,b_eq=rhs,bounds=(0,None),method='highs-ds',
                    options={'time_limit':60,'threads':1})
        print(t,(core,wing,sat),opt.status,opt.message,flush=True)
        if not opt.success:
            continue
        active=np.flatnonzero(opt.x>1.e-8).tolist()
        rationals=exact_solution(active,M,rhs,opt.x)
        d=lcm(*(int(f.denominator) for f in rationals))
        coeff=[int(f*d) for f in rationals]
        if min(coeff)<0:raise ValueError("negative rational recovery")
        div=reduce(gcd,coeff,d)
        d//=div
        out=[]
        for j,num in zip(active,coeff):
            if not num:continue
            spec=raw[j]
            if len(spec)==2:
                a,g=spec;b=a|g;v=b
            else:
                a,b,v=spec
            out.append([a,b,v,num//div])
        proof=dict(scale=d,weights=weights,terms=out)
        from VerifyCommon import verify
        verify(proof)
        (HERE/f'Claw{t}.json').write_text(json.dumps(proof,separators=(',',':'))+'\n',encoding='ascii')
        print(f"exact K claw t={t}, {len(out)} terms, scale has {d.bit_length()} bits",flush=True)
        return


if __name__=='__main__':
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    solve(3,[(2,1,2),(2,1,1),(126,63,124)])

