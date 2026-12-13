"""Reduce the published anchor source lists to a second finite set of FC patterns."""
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


def upstream():
    records=[]
    hashes=[]
    for k in (13,14):
        blob=(HERE/f"Anchors{k}.json.gz").read_bytes()
        hashes.append(sha256(blob).hexdigest())
        records.extend(json.loads(gzip.decompress(blob))["records"])
    return records,hashes


def selected(picks,old,hashes):
    from Portfolio import sources
    sys.path[:0]=[str(HERE.parent/"FCSearch"/".build"),str(HERE.parent/"FCDual")]
    from embed9 import contained
    picked=json.loads(picks.read_bytes())
    if all("sourceTargets" in r for r in picked):
        masks=[int(r["sourceTargets"],16) for r in picked]
        compact=[dict(family=r["family"],weights=r["weights"],tree=list(map(int,(WORK/r["tree"]).read_bytes().split())),maps=[]) for r in picked]
        for i,original in enumerate(old,1):
            candidates=[j for j,m in enumerate(masks) if m>>i&1]
            j=min(candidates,key=lambda a:(len(compact[a]["tree"]),a))
            f=compact[j]["family"]
            g=original["family"]
            perm=list(range(9)) if f==g else contained(f,g)
            assert perm is not None
            compact[j]["maps"].append([i,list(perm)])
        assert all(r["maps"] for r in compact)
        return dict(upstream=hashes,records=compact)
    catalogue={}
    for k in (13,14):
        for i,line in enumerate(catalogue_bytes(k).decode().splitlines(),1):
            catalogue[tuple(map(int,line.split()[1:]))]=i+(243 if k==13 else 0)
    base={tuple(r["family"]):r for r in old if tuple(r["family"]) not in catalogue}
    pool=sources()
    records=[]
    covers=[]
    originals={}
    for f,r in base.items():
        originals[f]=len(records)
        records.append(dict(family=list(f),weights=r["weights"],tree=r["tree"],maps=[]))
        covers.append(pool[f][0])
    for r in picked:
        records.append(dict(family=r["family"],weights=r["weights"],
                tree=list(map(int,(WORK/r["tree"]).read_bytes().split())),maps=[]))
        covers.append(int(r["coverage"],16))
    for num,r in enumerate(old,1):
        g=tuple(r["family"])
        if g in originals:
            j=originals[g]
            perm=list(range(9))
        else:
            ident=catalogue[g]
            candidates=[j for j,mask in enumerate(covers) if mask>>ident&1]
            j=min(candidates,key=lambda p:(len(records[p]["tree"]),p))
            f=records[j]["family"]
            perm=list(range(9)) if tuple(f)==g else contained(f,list(g))
            assert perm is not None
        records[j]["maps"].append([num,list(perm)])
    assert all(r["maps"] for r in records)
    return dict(upstream=hashes,records=records)


def validate(bundle,old,hashes):
    assert bundle["upstream"]==hashes
    records=bundle["records"]
    codes=[0]*len(old)
    for j,r in enumerate(records):
        f=r["family"]
        for i,p in r["maps"]:
            assert sorted(p)==list(range(9)) and 1<=i<=len(old) and not codes[i-1]
            g=old[i-1]["family"]
            assert all(sum(1<<p[t] for t in range(9) if a>>t&1) in g for a in f)
            inverse=[p.index(x) for x in range(9)]
            codes[i-1]=(j<<36)+sum(t<<(4*n) for n,t in enumerate(inverse))
    assert all(codes)
    return codes


def emit(records,codes):
    source=",\n  ".join("["+",".join(map(str,r["family"]))+"]" for r in records)
    code=",\n  ".join(",".join(map(hex,codes[i:i+10])) for i in range(0,len(codes),10))
    content=f"""import FCAnchors.Join

/-! Containment certificates for the smaller set of anchor source obligations. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def compactSources : Array (List ℕ) := #[{source}]

theorem compact_source_count : compactSources.size = {len(records)} := by decide +kernel

private def compactCodes : List ℕ := [{code}]

private theorem compact_checked :
    checkRows compactSources [] (positive13Rows.toList ++ positive14Rows.toList) compactCodes = true :=
  by decide +kernel

theorem compact_source_sufficient
    (verified : ∀ s ∈ compactSources, ¬HasDeficientExtension (maskFamily 9 s))
    (f : List ℕ) (h : f ∈ positive13Rows ∨ f ∈ positive14Rows) :
    ¬HasDeficientExtension (maskFamily 9 f) := by
  exact reduce_checked compact_checked verified f (by simpa using h) (by simp)

theorem compact_thirteen
    (verified : ∀ s ∈ compactSources, ¬HasDeficientExtension (maskFamily 9 s))
    (row : List ℕ) (h : row ∈ keep13) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient13Rows :=
  exact_thirteen_classification (fun f hf => compact_source_sufficient verified f (Or.inl hf)) row h

theorem compact_fourteen
    (verified : ∀ s ∈ compactSources, ¬HasDeficientExtension (maskFamily 9 s))
    (row : List ℕ) (h : row ∈ keep14) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient14Rows :=
  exact_fourteen_classification (fun f hf => compact_source_sufficient verified f (Or.inr hf)) row h

#print axioms compact_thirteen
#print axioms compact_fourteen

end ThreeProblems.FCAnchors
"""
    (HERE/"CompactCover.lean").write_text(content,encoding="utf-8")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--picks",type=Path,help="replace the frozen source set with this exact local selection")
    parser.add_argument("--verify",choices=("tree","paths"))
    parser.add_argument("--fresh",action="store_true")
    parser.add_argument("--jobs",type=int,default=1)
    args=parser.parse_args()
    old,hashes=upstream()
    dest=HERE/"CompactSources.json.gz"
    if args.picks:
        bundle=selected(args.picks,old,hashes)
        validate(bundle,old,hashes)
        dest.write_bytes(gzip.compress(json.dumps(bundle,separators=(",",":")).encode(),compresslevel=7,mtime=0))
    else:
        bundle=json.loads(gzip.decompress(dest.read_bytes()))
    codes=validate(bundle,old,hashes)
    records=bundle["records"]
    emit(records,codes)
    print("positive sources",len(records),"inclusions",len(codes),"native tree nodes",sum(len(r["tree"]) for r in records),flush=True)
    if args.verify:
        (WORK/"path-receipts").mkdir(exist_ok=True,parents=True)
        jobs=[(i,r,args.verify,args.fresh) for i,r in enumerate(records,1)]
        counts={}
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for i,kind in pool.map(proof,jobs):
                counts[kind]=counts.get(kind,0)+1
                if i%40==0:print("verified",i,counts,flush=True)
        print("all sources verified",counts,flush=True)


if __name__=="__main__":
    main()

