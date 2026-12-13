"""Check a direct joint positive cover for the thirteen and fourteen-block anchor catalogues."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
from Inputs import catalogue_bytes
from VerifyAnchors import proof


def catalogues():
    raw=[catalogue_bytes(k) for k in (14,13)]
    targets=[list(map(int,line.split()[1:])) for d in raw for line in d.decode().splitlines()]
    neg=set()
    for k in (14,13):
        cert=json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))
        neg.update(r["anchor"]+(243 if k==13 else 0) for r in cert["negative"])
    return targets,neg,[sha256(d).hexdigest() for d in raw]


def create(picks,targets,neg,hashes):
    sys.path[:0]=[str(HERE.parent/"FCSearch"/".build"),str(HERE.parent/"FCDual")]
    from embed9 import contained
    chosen=json.loads(picks.read_bytes())
    by_id=[]
    records=[]
    for row in chosen:
        f=row["family"]
        t=list(map(int,(WORK/row["tree"]).read_bytes().split()))
        records.append(dict(family=f,weights=row["weights"],tree=t,maps=[]))
        by_id.append(int(row["direct"],16))
    for i,g in enumerate(targets,1):
        if i in neg:continue
        candidate=[j for j,b in enumerate(by_id) if b>>i&1]
        j=min(candidate,key=lambda h:(len(records[h]["tree"]),h))
        f=records[j]["family"]
        perm=list(range(9)) if f==g else contained(f,g)
        assert perm is not None
        records[j]["maps"].append([i,list(perm)])
    assert all(r["maps"] for r in records)
    return dict(inputs=hashes,records=records)


def validate(bundle,targets,neg,hashes):
    assert bundle["inputs"]==hashes
    codes=[0]*len(targets)
    for j,row in enumerate(bundle["records"]):
        for i,p in row["maps"]:
            assert 1<=i<=len(targets) and i not in neg and not codes[i-1] and sorted(p)==list(range(9))
            assert all(sum(1<<p[v] for v in range(9) if f>>v&1) in targets[i-1] for f in row["family"])
            inverse=[p.index(v) for v in range(9)]
            codes[i-1]=(j<<36)+sum(x<<(4*n) for n,x in enumerate(inverse))
    assert {i for i,c in enumerate(codes,1) if not c}==neg
    return codes


def emit(records,codes):
    sources=",\n  ".join("["+",".join(map(str,r["family"]))+"]" for r in records)
    data=f"""import FCAnchors.Join

/-! One joint source table for all positive anchors. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def directSources : Array (List ℕ) := #[{sources}]

theorem direct_source_count : directSources.size = {len(records)} := by decide +kernel
"""
    for k,name,part in [(14,"fourteen",codes[:243]),(13,"thirteen",codes[243:])]:
        nums=",\n  ".join(",".join(map(hex,part[i:i+12])) for i in range(0,len(part),12))
        data+=f"""
private def directCodes{k} : List ℕ := [{nums}]

private theorem direct_checked{k} :
    checkRows directSources deficient{k}Rows keep{k}.toList directCodes{k} = true := by decide +kernel

theorem direct_{name}_complement
    (verified : ∀ f ∈ directSources, ¬HasDeficientExtension (maskFamily 9 f))
    (row : List ℕ) (h : row ∈ keep{k}) (hn : row ∉ deficient{k}Rows) :
    ¬HasDeficientExtension (maskFamily 9 row) :=
  reduce_checked direct_checked{k} verified row (by simpa using h) hn

theorem direct_{name}
    (verified : ∀ f ∈ directSources, ¬HasDeficientExtension (maskFamily 9 f))
    (row : List ℕ) (h : row ∈ keep{k}) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient{k}Rows := by
  refine ⟨fun bad => ?_, deficient{k}_sound row⟩
  by_contra hn
  exact direct_{name}_complement verified row h hn bad

#print axioms direct_{name}
"""
    (HERE/"DirectCover.lean").write_text(data+"\nend ThreeProblems.FCAnchors\n",encoding="utf-8")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--picks",type=Path,help="replace the published direct source selection")
    p.add_argument("--verify",choices=("tree","paths"))
    p.add_argument("--fresh",action="store_true")
    p.add_argument("--jobs",type=int,default=1)
    args=p.parse_args()
    targets,neg,hashes=catalogues()
    dest=HERE/"DirectSources.json.gz"
    if args.picks:
        bundle=create(args.picks,targets,neg,hashes)
        validate(bundle,targets,neg,hashes)
        dest.write_bytes(gzip.compress(json.dumps(bundle,separators=(",",":")).encode(),compresslevel=7,mtime=0))
    else:
        bundle=json.loads(gzip.decompress(dest.read_bytes()))
    codes=validate(bundle,targets,neg,hashes)
    records=bundle["records"]
    emit(records,codes)
    print("positive sources",len(records),"direct positive anchors",len(codes)-len(neg),
          "nodes",sum(len(r["tree"]) for r in records),flush=True)
    if args.verify:
        (WORK/"path-receipts").mkdir(exist_ok=True,parents=True)
        counts={}
        jobs=[(j,r,args.verify,args.fresh) for j,r in enumerate(records,1)]
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for j,kind in pool.map(proof,jobs):
                counts[kind]=counts.get(kind,0)+1
                if j%30==0:print("verified",j,counts,flush=True)
        print("all direct sources verified",counts,flush=True)


if __name__=="__main__":
    main()

