"""Verify an anchor census by exact point maps, deficient tests and integral flows.

The paths mode checks every branch and residual arc with the independent
FCPositive/TraceReplay.py checker. Keeping output receipts permits restart.
The tree mode replays all decisions using C++ integral flow from scratch.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path
from Inputs import catalogue_bytes
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
ROOT=HERE.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/"FCPositive"))
from TraceReplay import check


def negative_tests(rec):
    family=rec["family"]
    summed=[0]*9
    for weight,h in rec["holes"]:
        z=int(h,16)
        assert type(weight)==int and weight>0 and 0<=z<1<<512
        members={s for s in range(512) if not z>>s&1}
        assert all((a|b) in members for a in members for b in members)
        assert all((a|g) in members for a in members for g in family)
        for i in range(9):
            summed[i]+=weight*sum(1 if s>>i&1 else -1 for s in members)
    assert summed==rec["sums"] and max(summed)<0


def proof(arg):
    num,record,mode,fresh=arg
    f,w,t=record["family"],record["weights"],record["tree"]
    assert len(set(f))==len(f) and all(0<g<512 and g.bit_count()==4 for g in f)
    assert len(w)==9 and all(type(x)==int and 0<=x<=100000 for x in w) and sum(w)>0
    assert t and all(type(v)==int and 0<=v<=512 for v in t)
    inp=" ".join(map(str,[9,len(f),*f,*w]))
    stamp=sha256(inp.encode()).hexdigest()
    receipt=WORK/"path-receipts"/(stamp+".json")
    if mode=="paths" and not fresh and receipt.exists():
        return num,"paths-reused"
    root_record=WORK/"replayed"/("_".join(map(str,f))+"-"+"_".join(map(str,w))+".json")
    if mode=="paths" and not fresh and root_record.exists():
        assert json.loads(root_record.read_text())["confirmation"].startswith("PASS nodes ")
        return num,"root"
    with tempfile.TemporaryDirectory(dir=WORK) as td:
        tree=Path(td)/"decisions.tree"
        tree.write_text("\n".join(map(str,t))+"\n",encoding="ascii")
        exe=ROOT/"FCPositive"/".build"/"proof.exe"
        if mode=="tree":
            proc=subprocess.run([exe,"check",tree],input=inp,text=True,check=True,capture_output=True)
            assert proc.stdout.startswith(f"PASS nodes {len(t)} ")
        else:
            raw=Path(td)/"trace.json"
            proc=subprocess.run([exe,"trace",tree,raw],input=inp,text=True,check=True,capture_output=True)
            assert proc.stdout.startswith(f"PASS nodes {len(t)} ")
            data=json.loads(raw.read_bytes())
            assert data["n"]==9 and data["weights"]==w and data["family"]==sorted(f)
            counts=check(data)
            assert counts[0]==len(t)
            receipt.write_text(json.dumps(dict(nodes=counts[0],paths=counts[1],arcs=counts[2])),encoding="ascii")
    return num,mode


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("size",type=int,choices=(13,14))
    p.add_argument("--mode",choices=("tree","paths"),default="tree")
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--fresh",action="store_true",help="recompute every flow without reusing receipts")
    p.add_argument("--lean-input",action="store_true",help="read the literal catalogues from FCNineCover")
    args=p.parse_args()
    k=args.size
    cert=json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))
    assert cert["size"]==k
    raw=catalogue_bytes(k,args.lean_input)
    assert cert["inputs"]==sha256(raw).hexdigest()
    families=[]
    for line in raw.decode("utf-8-sig").splitlines():
        m,*f=map(int,line.split())
        assert m==len(f)==len(set(f))==k and all(0<g<512 and g.bit_count()==4 for g in f)
        families.append(set(f))
    pos=set()
    for r in cert["records"]:
        for idx,perm in r["maps"]:
            assert 1<=idx<=len(families) and idx not in pos and sorted(perm)==list(range(9))
            target=families[idx-1]
            assert all(sum(1<<perm[i] for i in range(9) if a>>i&1) in target for a in r["family"])
            pos.add(idx)
    neg=set()
    for r in cert["negative"]:
        i=r["anchor"]
        assert 1<=i<=len(families) and set(r["family"])==families[i-1] and i not in pos|neg
        negative_tests(r)
        neg.add(i)
    assert pos|neg==set(range(1,len(families)+1))
    print(k,"checked maps",len(pos),"negative",len(neg),"sources",len(cert["records"]),flush=True)
    (WORK/"path-receipts").mkdir(parents=True,exist_ok=True)
    jobs=[(i,r,args.mode,args.fresh) for i,r in enumerate(cert["records"],1)]
    counts={}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for i,kind in pool.map(proof,jobs):
            counts[kind]=counts.get(kind,0)+1
            if i%100==0:
                print(k,i,counts,flush=True)
    print("verified",k,len(pos),len(neg),counts,flush=True)


if __name__=="__main__":
    main()

