"""Discard a pattern only after finding an exact strictly negative mixture of pivot rows."""
import argparse
import json
from pathlib import Path
import numpy as np
from TestWeights import WORK,POINTS,SUPER,score


def exact_dual(rows):
    matrix=np.array(rows,dtype=float)
    try:
        y=np.linalg.solve(matrix.T, -np.ones(9))
    except np.linalg.LinAlgError:
        return False
    if min(y)<0 or max(y)>1e5:
        return False
    a=[round(v*1000000) for v in y]
    return a if min(a)>=0 and max(sum(a[i]*rows[i][j] for i in range(9)) for j in range(9))<0 else None


def rejection(f):
    # The complement of the i-th canonical test is precisely these holes.
    rows=[]
    holes=[]
    for i,p in enumerate(POINTS):
        for g in f:
            if g&(1<<i):
                p &= ~SUPER[g]
        holes.append(p)
        rows.append(score(p))
    dual=exact_dual(rows)
    if dual:
        return [0]*9,dual
    cores=[core for core in range(1,512) if 2<=core.bit_count()<=3 and sum(g&core==core for g in f)>=2]
    lists=[[0,*(t for t in cores if t&(1<<i))] for i in range(9)]
    rules=[[score(holes[i] if t==0 else holes[i]&~SUPER[t]) for t in lists[i]] for i in range(9)]
    matrices=[]
    for i,rs in enumerate(rules):
        m=np.array(rs,dtype=float)
        denom=-m[:,i].copy()
        m[:,i]=0
        matrices.append(m/denom[:,None])
    weights=np.ones(9)
    tested=set()
    for _ in range(35):
        values=[m @ weights for m in matrices]
        key=tuple(int(v.argmin()) for v in values)
        if key not in tested:
            dual=exact_dual([rules[i][j] for i,j in enumerate(key)])
            if dual:
                return [lists[i][j] for i,j in enumerate(key)],dual
            tested.add(key)
        next_weight=(weights+np.array([v.min() for v in values]))/2
        weights=next_weight/max(next_weight)
    return False


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("size",type=int)
    p.add_argument("--end",type=int,default=100000000)
    args=p.parse_args()
    seen=0
    count=0
    keep=WORK/f"live{args.size}.txt"
    with (WORK/f"patterns{args.size}.txt").open() as inp, keep.open("w",encoding="ascii") as out:
        for idx,line in enumerate(inp,1):
            if idx>args.end:
                break
            seen=idx
            m,*f=map(int,line.split())
            assert len(f)==m==args.size
            if not rejection(f):
                out.write(f"{idx}\n")
                count+=1
    print(args.size,"total",seen,"exactly screened",seen-count,"retained",count,flush=True)


if __name__=="__main__":
    main()
