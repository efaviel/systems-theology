"""Integer replay of the perturbed claw certificate, with optional LP recovery."""

from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path
import argparse
import json


HERE = Path(__file__).resolve().parent
GEN = [7,25,98,388]


def key(a,b):
    def oriented(x,y):
        def digit(i):
            return 2*((x>>i)&1)+((y>>i)&1)
        return tuple(sorted((digit(i),*sorted((digit(3+2*i),digit(4+2*i)))) for i in range(3)))
    return min(oriented(a,b),oriented(b,a))


def terms(kind,q,a,g):
    one=(512,512)
    if kind==0:return [(a,a)],[(q,a)]
    if kind==1:return [one,(q,a)],[(q,q),(a,a)]
    if kind==2:return [(q,q|a)],[(q,a)]
    if kind in (4,5):
        if g not in GEN:raise ValueError("invalid generator")
        if kind==4:return [(q,a|g)],[(q,a)]
        return [(a|g,a|g),(q,a)],[(a,a),(q,a|g)]
    if kind==6 and q==511:return [(q,q)],[one]
    if kind==7:return [one],[(q,q)]
    raise ValueError("invalid rule")


def verify(cert):
    if type(cert["scale"]) is not int or cert["scale"]<=0:raise ValueError("invalid integer scale")
    acc=Counter()
    for r,k,q,a,g in cert["proof"]:
        if any(type(x) is not int for x in (r,k,q,a,g)) or min(q,a,g)<0 or max(q,a,g)>=512 or r<=0:
            raise ValueError("invalid integer row")
        plus,minus=terms(k,q,a,g)
        for sign,ps in [(1,plus),(-1,minus)]:
            for u,v in ps:acc[None if u==512 else key(u,v)]+=sign*r
    for s in range(512):
        cost=2*(2*(s&7).bit_count()+(s&504).bit_count())-12
        acc[key(s,s)]-=cert["scale"]*(cost+(s==0)-(s==511))
    if any(acc.values()):raise ValueError("nonzero symbolic remainder")
    return len(acc)


def extract():
    import pickle
    import numpy as np
    from Claw import Claw
    claw=Claw(0)
    R,c,o=pickle.load(open(HERE/'.build/margin.pickle','rb'))
    target={tuple(R[j]):(j,Fraction(-float(v)).limit_denominator(1_000_000))
            for j,v in enumerate(o.ineqlin.marginals) if v < -1e-8}
    pos=claw.q; a=claw.a; zero=np.full_like(a,claw.z)
    ys=claw.pair_ids; xq=claw.diag[pos]; xa=claw.diag[a]; top=np.full_like(a,claw.diag[-1])
    selected={}
    def harvest(l,m,r,s,ruleKind,g=0):
        for i,t in enumerate(zip(np.minimum(l,m),np.maximum(l,m),np.minimum(r,s),np.maximum(r,s))):
            if t in target and t not in selected:
                selected[t]=(target[t][1],[ruleKind,int(pos[i]),int(a[i]),g])
    harvest(ys,zero,xa,zero,0)
    harvest(xa,xq,ys,top,1)
    harvest(ys,zero,claw.key(pos,pos|a),zero,2)
    for g in GEN:
        t=a|g
        j=claw.key(pos,t)
        harvest(ys,zero,j,zero,4,g);harvest(xa,j,claw.diag[t],ys,5,g)
    assert set(selected)==set(target)
    rows=list(selected.values())
    extra=sum(v for v,rule in rows if rule[0]==1)
    for j in np.flatnonzero(abs(o.lower.marginals)>1e-8):
        assert j==claw.diag[-1]
        extra+=Fraction(float(o.lower.marginals[j])).limit_denominator(1_000_000)
    if extra:rows.append((extra,[6,511,0,0]))
    for j in np.flatnonzero(abs(o.upper.marginals)>1e-8):
        a=int(np.flatnonzero(claw.diag==j)[0])
        rows.append((Fraction(-float(o.upper.marginals[j])).limit_denominator(1_000_000),[7,a,0,0]))
    d=lcm(*(v.denominator for v,_ in rows))
    return dict(scale=d,proof=[[int(v*d),*r] for v,r in rows])


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--extract',action='store_true')
    args=p.parse_args()
    path=HERE/'ClawMargin.json'
    if args.extract:
        cert=extract()
        verify(cert)
        path.write_text(json.dumps(cert,separators=(',',':'))+'\n',encoding='ascii')
    cert=json.loads(path.read_bytes())
    print('claw',len(cert['proof']),'nonnegative inequalities; scale',cert['scale'],
          '; moment classes',verify(cert),'; exact integer remainder 0')

