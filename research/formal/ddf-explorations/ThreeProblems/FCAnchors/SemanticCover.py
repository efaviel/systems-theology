"""Minimize the joint obligations on the exact original thirteen and fourteen lists."""
import gzip
import json
from pathlib import Path
import sys
import warnings
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp
from scipy.sparse import csc_matrix

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
sys.path[:0]=[str(HERE.parent/"FCSearch"/".build"),str(HERE.parent/"FCDual")]
from embed9 import contained
from Inputs import catalogue_bytes
from Portfolio import sources


def all_positive():
    pool=sources()
    inputs={}
    def add(path,k,i):
        obj=json.loads(path.read_bytes())
        if obj["status"]=="pass":
            inputs[k,i]=(tuple(obj["family"]),obj["weights"],path.with_suffix(".tree"))
    for path in (WORK/"p6sym").glob("*.json"):
        if path.stem.isdigit():add(path,6,int(path.stem))
    files=[("targetnew",WORK/"target-trials.json")]
    files.extend((f"adaptive{i}",WORK/f"adaptive{i}.ids.json") for i in range(30))
    for folder,meta in files:
        if meta.exists():
            ids=json.loads(meta.read_bytes())
            for p in (WORK/folder).glob("*.json"):
                k,i=ids[int(p.stem)-1][:2]
                add(p,k,i)
    for k in range(6,13):
        keys={i for t,i in inputs if t==k}
        if not keys:continue
        for i,line in enumerate((WORK/f"coverage{k}.txt").open(),1):
            if i not in keys:continue
            n,*nums=map(int,line.split())
            bits=sum(1<<a for a in nums[:n])+sum(1<<(a+243) for a in nums[n+1:])
            f,w,t=inputs[k,i]
            if f not in pool or t.stat().st_size<pool[f][2].stat().st_size:pool[f]=(bits,w,t)
    return pool


def obligations():
    occ={}
    assigned={}
    native={}
    for k in (13,14):
        for i,line in enumerate(catalogue_bytes(k).decode().splitlines(),1):
            native[tuple(map(int,line.split()[1:]))]=i+(243 if k==13 else 0)
    start=1
    for k in (13,14):
        rows=json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))["records"]
        for j,r in enumerate(rows,start):
            f=tuple(r["family"])
            occ[f]=occ.get(f,0)|(1<<j)
            h=assigned.get(f,0)
            for i,_ in r["maps"]:h|=1<<(i+(243 if k==13 else 0))
            assigned[f]=h
        start+=len(rows)
    return list(occ),occ,assigned,native


def indices(bits):
    while bits:
        lo=bits&-bits
        yield lo.bit_length()-1
        bits^=lo


def main():
    pool=all_positive()
    old,occ,assigned,native=obligations()
    req=[(j,g,assigned[g]) for j,g in enumerate(old) if g not in native]
    direct=sum(1<<native[g] for g in old if g in native)
    bit_to_target={native[g]:i for i,g in enumerate(old) if g in native}
    options={}
    memo={}
    cache=WORK/"semantic-subsets.json"
    if cache.is_file():memo=json.loads(cache.read_bytes())
    for f,(hits,w,tree) in pool.items():
        cover=sum(1<<bit_to_target[j] for j in indices(hits&direct))
        if len(f)<=12:
            sig=",".join(map(str,f))
            if sig not in memo:
                found=[]
                for j,g,needs in req:
                    if len(f)>len(g) or needs&~hits:continue
                    if f==g or (len(f)<len(g) and contained(list(f),list(g)) is not None):
                        found.append(j)
                memo[sig]=found
            cover|=sum(1<<j for j in memo[sig])
        if cover:
            nodes=len(tree.read_bytes().split())
            if cover not in options or nodes<options[cover][0]:
                options[cover]=(nodes,f,w,tree)
    cache.write_text(json.dumps(memo,separators=(",",":")))
    keys=list(options)
    ri=[];ci=[]
    for i,key in enumerate(keys):
        for j in indices(key):
            ri.append(j);ci.append(i)
    A=csc_matrix((np.ones(len(ri)),(ri,ci)),shape=(len(old),len(options)))
    costs=np.array([1e7+options[k][0] for k in keys])
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",RuntimeWarning)
        result=milp(costs,integrality=np.ones(len(costs)),bounds=Bounds(0,1),
                 constraints=LinearConstraint(A,np.ones(len(old)),np.inf),
                 options={"threads":1,"time_limit":120})
    who=[i for i,v in enumerate(result.x) if v>.5]
    assert min(A[:,who]@np.ones(len(who)))>=1
    selected=[]
    for h in who:
        mask=keys[h]
        cost,f,w,t=options[mask]
        allhits=sum(occ[old[j]] for j in indices(mask))
        selected.append(dict(family=list(f),weights=w,tree=str(t.relative_to(WORK)),sourceTargets=hex(allhits)))
    dest=WORK/f"compact-semantic-{len(who)}.json"
    dest.write_text(json.dumps(selected,separators=(",",":")))
    print("full target source count",len(old),"retained sources",len(who),"candidate columns",len(options),
          "nodes",sum(options[keys[i]][0] for i in who),"fractional MILP gap",result.mip_gap,"written",dest.name,flush=True)


if __name__=="__main__":
    main()

