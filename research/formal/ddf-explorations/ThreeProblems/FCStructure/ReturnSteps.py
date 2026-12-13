"""Seeded checks and exact orbit arithmetic for the return-step argument."""
from itertools import combinations, permutations, product
from random import Random
from fractions import Fraction
from collections import Counter
from math import sqrt

SEED = 1495720133
rng = Random(SEED)
points = range(4)
rows = list(combinations(points,2))
thirds = [sorted(set(points) - set(p)) for p in rows]
index = lambda i,j: rows.index(tuple(sorted((i,j))))
paths = [(index(i,j),k,index(i,k),l,index(j,k),i) for i,j,k,l in permutations(points)]
exps = [(1,0,0),(0,1,0),(0,0,1),(0,0,-1),(0,-1,0),(-1,0,0)]
def mon(*ids):
    return tuple(sum(exps[i][j] for i in ids) for j in range(3))
def relabel(d,p):
    m=[None]*6
    for (i,j),v in zip(rows,d): m[index(p[i],p[j])]=p[v]
    return tuple(m)
def orbits():
    dirs = list(product(*thirds))
    rng.shuffle(dirs)
    orbs = Counter(min(relabel(d,p) for p in permutations(points)) for d in dirs)
    req = {
        '211000':[(1,0,1),(1,-1,0),(-1,1,0),(-1,0,1)],
        '211020':[(1,0,1),(0,-1,-1),(-1,1,0)],
        '211300':[(1,0,1),(-1,0,-1),(1,-1,0),(-1,1,0)],
        '211301':[(1,0,1),(-1,-1,0),(0,1,-1)]}
    assert len(orbs)==4 and sum(orbs.values())==64
    for key,wanted in req.items():
        d = tuple(map(int,key))
        base,rebate=Counter(),Counter()
        for u,k,v,l,w,i in paths:
            if d[u]==k and d[v]==l:base[mon(u,v)]+=1
            if d[u]==k and d[v]==l and d[w]==i:rebate[mon(u,v,w)]+=1
        assert not Counter(wanted)-base and orbs[d]
        if key=='211000':assert rebate[(1,-1,1)]>=2
        print(key,orbs[d],'base',dict(base),'cubic',dict(rebate))
    assert 4*Fraction(11,9) > (Fraction(23,8)-Fraction(2,3))**2
def profile(a,b,c,direction,splits):
    h = [a,b,c,1/c,1/b,1/a]
    p = [[0.]*4 for _ in rows]
    for n,((x,y),z) in enumerate(zip(thirds,direction)):
        p[n][z] = h[n]*(1-splits[n])
        p[n][x+y-z] = h[n]*splits[n]
    return p
def cost(p,cap):
    return sum(p[u][k]*p[v][l]*(1+min(cap,p[w][i])/cap)
        for u,k,v,l,w,i in paths)
def back(p):
    return sum(p[u][k]*p[w][i] for u,k,v,l,w,i in paths)
def random_test():
    dirs=list(product(*thirds))
    cutoffs=[1,1.25,1.5,2,2.5,3]
    best={c:1e9 for c in cutoffs}
    diluted=1e9
    for t in range(24000):
        a,b,c = [3**rng.uniform(-1,1) for _ in range(3)]
        direction=rng.choice(dirs)
        if t%6==0:
            direction=(2,1,1,0,0,0)
            a,b,c=1+rng.uniform(-.05,.05),1+rng.uniform(-.05,.05), (1+rng.random()*.005)/3
        splits = [rng.random() for _ in range(6)] if t%3 else [0.]*6
        p=profile(a,b,c,direction,splits)
        rng.shuffle(cutoffs)
        for cap in cutoffs:best[cap]=min(best[cap],cost(p,cap))
        diluted=min(diluted,sum(p[u][k]*p[v][l] for u,k,v,l,w,i in paths)+back(p)/200)
    print('seed',SEED,'24000 profiles','min at cap',sorted(best.items()),'diluted',round(diluted,8))
if __name__=='__main__':
    orbits()
    random_test()
