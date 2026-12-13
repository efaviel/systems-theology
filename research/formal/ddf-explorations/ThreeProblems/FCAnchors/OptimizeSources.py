"""Select exact positive subpatterns for the residual obligations in the anchor maps."""
from collections import Counter
import argparse
import ctypes
import gzip
import json
from pathlib import Path
import sys
import warnings

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
from Inputs import catalogue_bytes
from Portfolio import sources
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,linprog,milp
from scipy.sparse import csc_matrix


def masks(bits):
    while bits:
        low=bits&-bits
        yield low.bit_length()-1
        bits^=low


def indexed_sources():
    old={}
    names={}
    for k in (13,14):
        data=json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))
        for r in data["records"]:
            old[tuple(r["family"])]=r
        for i,line in enumerate(catalogue_bytes(k).decode().splitlines(),1):
            names[tuple(map(int,line.split()[1:]))]=i+(243 if k==13 else 0)
    base={f for f in old if f not in names}
    direct={f for f in old if f in names}
    pool=sources()
    already=0
    for f in base:
        already|=pool[f][0]
    indices=sorted(names[f] for f in direct if not already>>names[f]&1)
    needed=sum(1<<i for i in indices)
    return old,base,pool,indices,needed


def known(choices,mask,f,w,tree):
    if not mask:
        return
    cost=len(tree.read_bytes().split())
    if mask not in choices or cost<choices[mask][0]:
        choices[mask]=(cost,list(f),list(w),tree)


def load_initial(pool,needed):
    choices={}
    for family,(bits,weights,tree) in pool.items():
        known(choices,bits&needed,family,weights,tree)
    return choices


def trials(choices,needed,rows):
    tried=set()
    rates=Counter()
    files=[("targetnew",WORK/"target-trials.json")]
    files.extend((f"adaptive{i}",WORK/f"adaptive{i}.ids.json") for i in range(30))
    for folder,meta in files:
        if not meta.exists():
            continue
        indices=json.loads(meta.read_bytes())
        for path in (WORK/folder).glob("*.json"):
            k,i=indices[int(path.stem)-1][:2]
            obj=json.loads(path.read_bytes())
            tried.add((k,i))
            status=obj["status"]
            if status=="pass":
                known(choices,rows[k,i]&needed,obj["family"],obj["weights"],path.with_suffix(".tree"))
            rates[k,status]+=1
    for j in (WORK/"p6sym").glob("*.json"):
        if not j.stem.isdigit():
            continue
        key=(6,int(j.stem))
        obj=json.loads(j.read_bytes())
        if key in rows:
            tried.add(key)
            if obj["status"]=="pass":
                known(choices,rows[key]&needed,obj["family"],obj["weights"],j.with_suffix(".tree"))
    return tried,rates


def matrix(choices,ids):
    columns=list(choices)
    row_of={v:i for i,v in enumerate(ids)}
    row=[]
    col=[]
    for j,b in enumerate(columns):
        for i in masks(b):
            col.append(j)
            row.append(row_of[i])
    return columns,csc_matrix((np.ones(len(row)),(row,col)),shape=(len(ids),len(columns)))


def solve(choices,ids,base,final):
    columns,A=matrix(choices,ids)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",RuntimeWarning)
        lp=linprog(np.ones(len(columns)),A_ub=-A,b_ub=-np.ones(len(ids)),bounds=(0,None),
                method="highs",options={"threads":1})
        assert lp.success
        w=-lp.ineqlin.marginals
        if final:
            cost=np.array([1e7+choices[c][0] for c in columns])
            sol=milp(cost,integrality=np.ones(len(columns)),bounds=Bounds(0,1),
                     constraints=LinearConstraint(A,np.ones(len(ids)),np.inf),
                     options={"threads":1,"time_limit":90})
            picks=[j for j,v in enumerate(sol.x) if v>.5]
            assert min(A[:,picks]@np.ones(len(picks)))>=1
            selected=[]
            for j in picks:
                m=columns[j]
                cost,f,wt,t=choices[m]
                selected.append(dict(family=f,weights=wt,tree=str(t.relative_to(WORK)),coverage=hex(m)))
            (WORK/"adaptive-picks.json").write_text(json.dumps(selected,separators=(",",":")))
            print("sources",len(base)+len(picks),"fixed",len(base),"added",len(picks),"tree nodes of additions",
                  sum(choices[columns[j]][0] for j in picks),"lower bound",sol.mip_dual_bound,flush=True)
    print("fractional additional source lower bound",round(lp.fun,3),flush=True)
    return dict(zip(ids,w))


def select(available,tried,rates,prices,size,round_id):
    cap={k:(rates[k,"pass"]+2)/(sum(count for (z,_),count in rates.items() if z==k)+4)
         for k in range(6,13)}
    rows=[]
    for (k,i),m in available.items():
        if (k,i) in tried:
            continue
        keys=[j for j in masks(m) if j in prices]
        val=sum(prices[j] for j in keys)
        if val<=1.001:
            continue
        rows.append((k,i,keys,val))
    batch=[]
    discounted=prices.copy()
    for _ in range(min(size,len(rows))):
        best=max(range(len(rows)),key=lambda n:
            (cap[rows[n][0]]**0.6)*(sum(discounted[j] for j in rows[n][2])-.4))
        k,i,keys,_=rows.pop(best)
        batch.append((k,i))
        for j in keys:
            discounted[j]*=.87
    family_rows={k:(WORK/f"patterns{k}.txt").read_text().splitlines() for k in range(6,13)}
    stem=WORK/f"adaptive{round_id}"
    stem.with_suffix(".txt").write_text("\n".join(family_rows[k][i-1] for k,i in batch)+"\n")
    (WORK/f"adaptive{round_id}.ids.json").write_text(json.dumps(batch))
    return batch


def main():
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds",type=int,default=0)
    parser.add_argument("--size",type=int,default=36)
    parser.add_argument("--start",type=int,default=0)
    args=parser.parse_args()
    _,base,pool,ids,needed=indexed_sources()
    allrows=json.loads((WORK/"target-candidates.json").read_bytes())
    rows={(k,i):int(mask,16) for k,i,_,s,mask in allrows}
    new={(k,i):int(mask,16) for k,i,_,s,mask in allrows if s=="new"}
    initial=load_initial(pool,needed)
    for epoch in range(args.start,args.start+args.rounds+1):
        choices=initial.copy()
        tried,rates=trials(choices,needed,rows)
        prices=solve(choices,ids,base,True)
        if epoch==args.start+args.rounds:
            break
        meta=WORK/f"adaptive{epoch}.ids.json"
        if meta.exists():
            batch=json.loads(meta.read_bytes())
        else:
            batch=select(new,tried,rates,prices,args.size,epoch)
        print("batch",epoch,"new candidates",len(batch),"sizes",dict(Counter(k for k,i in batch)),flush=True)
        from TestWeights import run
        run(WORK/f"adaptive{epoch}.txt",f"adaptive{epoch}",60000,1,len(batch),2)


if __name__=="__main__":
    main()

