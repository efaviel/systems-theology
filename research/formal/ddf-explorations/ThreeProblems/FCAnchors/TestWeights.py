"""Find Poonen weights for nine-point families and test each using integer flow.

The floating-point relaxation proposes weights only. A positive label requires
a full branch-tree proof on the original family and a separate replay.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import time
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_array
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"
EXE = ROOT.parent / "FCPositive" / ".build" / "proof.exe"
SUPER = tuple(sum(1 << t for t in range(512) if t & s == s) for s in range(512))
POINTS = tuple(SUPER[1 << j] for j in range(9))


def score(holes):
    size = holes.bit_count()
    return tuple(size - 2 * (holes & point).bit_count() for point in POINTS)


def slices(family):
    holes = []
    rows = set()
    for i, point in enumerate(POINTS):
        gap = point
        for edge in family:
            if edge & (1 << i):
                gap &= ~SUPER[edge]
        holes.append(gap)
        rows.add(score(gap))
        for core in range(1, 512):
            if core & (1 << i) and 2 <= core.bit_count() <= 3 and sum(edge & core == core for edge in family) >= 3:
                rows.add(score(gap & ~SUPER[core]))
    for i, x in enumerate(holes):
        for y in holes[:i]:
            rows.add(score(x | y))
    return sorted(rows), holes


COST = 2*((np.arange(512)[:,None] >> np.arange(9)) & 1)-1


class Pivot:
    def __init__(self, i, d):
        self.nodes = np.array([s for s in range(512) if (d>>s)&1])
        idx = {int(s):k for k,s in enumerate(self.nodes)}
        self.n = n = len(idx)
        edges = [(k,idx[int(s)^(1<<j)]) for k,s in enumerate(self.nodes)
                 for j in range(9) if j!=i and int(s)&(1<<j)]
        ends = edges + [(n,k) for k in range(n)] + [(k,n+1) for k in range(n)]
        self.origins, self.ends = np.array(ends).T
        self.cap = np.array([2000000000]*len(edges)+[0]*(2*n), dtype=np.int32)

    def max_ideal(self,cost):
        n=self.n
        weight=cost[self.nodes]
        self.cap[-2*n:-n]=np.maximum(weight,0)
        self.cap[-n:]=np.maximum(-weight,0)
        graph=csr_array((self.cap,(self.origins,self.ends)),shape=(n+2,n+2),dtype=np.int32)
        flow=maximum_flow(graph,n,n+1)
        residual=graph-flow.flow
        residual.eliminate_zeros()
        reach=breadth_first_order(residual,n,return_predecessors=False)
        return sum(1<<int(s) for s in self.nodes[reach[1:]])


def fit(rows):
    constraints = LinearConstraint(np.array(rows), 0, np.inf)
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options")
        ans = milp(np.ones(9), integrality=np.ones(9), bounds=Bounds(1, 10000),
                   constraints=constraints, options={"threads":1, "time_limit":1})
    if not ans.success:
        return None
    weights = tuple(round(x) for x in ans.x)
    return weights if min(weights) > 0 and all(sum(a*b for a,b in zip(r,weights)) >= 0 for r in rows) else None


def load(path):
    families = []
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        size,*masks=map(int,line.split())
        assert len(set(masks)) == len(masks) == size and all(0 < g < 512 and g.bit_count()==4 for g in masks)
        families.append(tuple(sorted(masks)))
    return families


def run(cases, label, budget, start, end, mode, retry=None, skip=None, only=None):
    families = load(cases)
    base = WORK / label
    base.mkdir(parents=True, exist_ok=True)
    allowed = set(map(int, only.read_text().split())) if only else None
    excluded = set(map(int, skip.read_text().split())) if skip else set()
    count = {}
    started = time.monotonic()
    for i,f in enumerate(families, 1):
        if i < start or i > end or i in excluded or (allowed is not None and i not in allowed):
            continue
        if retry:
            prev=retry / f"{i:04d}.json"
            if not prev.exists() or json.loads(prev.read_text())["status"] not in ("budget","retry"):
                continue
        target = base / f"{i:04d}.json"
        if target.exists():
            continue
        rows, holes = slices(f)
        pivots = [Pivot(i,d) for i,d in enumerate(holes)]
        tree = base / f"{i:04d}.tree"
        status = "retry"
        for k in range(16):
            w=fit(rows)
            if w is None:
                status="screen"
                break
            cost = COST @ np.array(w)
            cuts = [p.max_ideal(cost) for p in pivots]
            violations = [score(d) for d in cuts if d and sum(a*b for a,b in zip(score(d),w)) < 0]
            if violations:
                rows.extend(violations)
                continue
            for pivot_i,d in enumerate(holes):
                union_cost=cost.copy()
                union_cost[[s for s in range(512) if d>>s & 1]]=0
                for j,p in enumerate(pivots):
                    if j==pivot_i:
                        continue
                    h=d|p.max_ideal(union_cost)
                    r=score(h)
                    if sum(a*b for a,b in zip(r,w))<0:
                        violations.append(r)
            if violations:
                rows.extend(violations)
                continue
            data=" ".join(map(str,[9,len(f),*f,*w]))
            proc = subprocess.run([EXE,"search",tree,str(budget),str(mode)], input=data, capture_output=True,text=True)
            lines=proc.stdout.splitlines()
            if lines[-1].startswith("PASS "):
                ck = subprocess.run([EXE,"check",tree],input=data,capture_output=True,text=True,check=True)
                assert ck.stdout.startswith("PASS ")
                status="pass"
                print("PASS",label,i,w,ck.stdout.strip(),flush=True)
                break
            if lines[-1].startswith("UNRESOLVED"):
                status="budget"
                break
            if lines[0].startswith("COUNTEREXAMPLE "):
                total,sz,*sets=map(int,lines[0].split()[1:])
                assert total<0 and len(sets)==sz
                counter_holes = ((1 << 512)-1) ^ sum(1 << x for x in sets)
                r=score(counter_holes)
                assert sum(a*b for a,b in zip(r,w))==total
                rows.append(r)
                continue
            raise RuntimeError(str(lines))
        target.write_text(json.dumps(dict(status=status,family=f,weights=w,tries=k+1)), encoding="utf-8")
        count[status]=count.get(status,0)+1
        if i%50==0:
            print(label,i,count,round(time.monotonic()-started,2),flush=True)
    print("done",label,count,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("cases",type=Path)
    p.add_argument("label")
    p.add_argument("--budget",type=int,default=1600)
    p.add_argument("--start",type=int,default=1)
    p.add_argument("--end",type=int,default=10000)
    p.add_argument("--mode",type=int,default=2)
    p.add_argument("--retry",type=Path)
    p.add_argument("--skip",type=Path)
    p.add_argument("--only",type=Path)
    a=p.parse_args()
    run(a.cases,a.label,a.budget,a.start,a.end,a.mode,a.retry,a.skip,a.only)

