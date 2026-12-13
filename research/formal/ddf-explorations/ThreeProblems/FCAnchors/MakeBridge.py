"""Build a checked containment table and a self-contained proof bundle."""
import argparse
from hashlib import sha256
import gzip
import heapq
import json
from pathlib import Path
from Inputs import catalogue_bytes
import sys

from Portfolio import WORK,HERE,OFFSET,sources


def choose(records,k,pos):
    lo=0 if k==14 else OFFSET
    expected=sum(1<<(i+lo) for i in pos)
    remain=expected
    heap=[]
    for f,(coverage,w,t) in records.items():
        b=coverage & expected
        if not b:
            continue
        count=b.bit_count()
        heapq.heappush(heap,(-count,t.stat().st_size,f))
    result=[]
    while remain:
        if not heap:
            raise ValueError("incomplete positive coverage")
        nc,size,f=heapq.heappop(heap)
        coverage,w,t=records[f]
        fresh=coverage&remain
        if not fresh:
            continue
        if -nc!=fresh.bit_count():
            heapq.heappush(heap,(-fresh.bit_count(),size,f))
            continue
        result.append((f,w,t,[i for i in pos if fresh>>(i+lo)&1]))
        remain &= ~fresh
    return result


def rowcheck(x):
    if x<0:raise ValueError("negative relabelling")
    return hex(x)


def write_lean(k,negative,records,codes):
    fmt=lambda v:"["+",".join(map(str,v))+"]"
    ename="Fourteen" if k==14 else "Thirteen"
    text=f"""import FCAnchors.Reduction
import FCNineCover.Data{k}

/-! Nine-point positive subfamilies and the exact permutation for each covered anchor. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def deficient{k}Rows : List (List ℕ) := [{', '.join(fmt(r['family']) for r in negative)}]

def positive{k}Rows : Array (List ℕ) := #[{',\n  '.join(fmt(r['family']) for r in records)}]

private def codes{k} : List ℕ := [{',\n  '.join(','.join(map(rowcheck,codes[i:i+16])) for i in range(0,len(codes),16))}]

private theorem checked{k} :
    checkRows positive{k}Rows deficient{k}Rows keep{k}.toList codes{k} = true := by decide +kernel

theorem {ename.lower()}_complement
    (verified : ∀ f ∈ positive{k}Rows, ¬ HasDeficientExtension (maskFamily 9 f)) :
    ∀ row ∈ keep{k}, row ∉ deficient{k}Rows → ¬ HasDeficientExtension (maskFamily 9 row) := by
  intro row hr hn
  exact reduce_checked checked{k} verified row (by simpa using hr) hn

#print axioms {ename.lower()}_complement

end ThreeProblems.FCAnchors
"""
    (HERE/f"{ename}Cover.lean").write_text(text,encoding="utf-8")


def generate(k,raw,targets):
    sys.path[:0]=[str(HERE.parent/"FCDual"),str(HERE.parent/"FCSearch"/".build")]
    from embed9 import contained
    if k==14:
        negative=json.loads((HERE/"Deficient14.json").read_text())
    else:
        negative=json.loads(gzip.decompress((HERE/"Deficient13.json.gz").read_bytes()))
    negids={r["anchor"] for r in negative}
    assert len(negids)==(4 if k==14 else 18)
    assert all(r["family"]==targets[r["anchor"]-1] for r in negative)
    pos=sorted(set(range(1,len(targets)+1))-negids)
    r=sources()
    chosen=choose(r,k,pos)
    bundle=[]
    reps=[]
    for idx,(family,w,tree,assigned) in enumerate(chosen):
        src=list(family)
        maps=[]
        for i in assigned:
            tar=targets[i-1]
            perm=tuple(range(9)) if tar==src else contained(src,tar)
            assert perm is not None and sorted(perm)==list(range(9))
            for a in src:
                assert sum(1<<perm[j] for j in range(9) if a>>j&1) in tar
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size",type=int,choices=(13,14))
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--from-bundle",dest="from_bundle",action="store_true",help="replay the published assignments (default)")
    modes.add_argument("--reselect",dest="from_bundle",action="store_false",help="replace the source selection using all local search results")
    parser.set_defaults(from_bundle=True)
    parser.add_argument("--lean-input",action="store_true",help="read the literal catalogues from FCNineCover")
    args=parser.parse_args()
    k=args.size
    raw=catalogue_bytes(k,args.lean_input)
    targets=[list(map(int,line.split()[1:])) for line in raw.decode("utf-8-sig").splitlines()]
    if args.from_bundle:
        out=json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))
    else:
        out=generate(k,raw,targets)
    assert out["inputs"]==sha256(raw).hexdigest() and out["size"]==k
    codes=[0]*len(targets)
    negative=out["negative"]
    records=out["records"]
    negids={r["anchor"] for r in negative}
    assert len(negids)==len(negative) and all(r["family"]==targets[r["anchor"]-1] for r in negative)
    for idx,r in enumerate(records):
        for i,perm in r["maps"]:
            assert 1<=i<=len(targets) and sorted(perm)==list(range(9))
            assert i not in negids and codes[i-1]==0
            for block in r["family"]:
                assert sum(1<<perm[j] for j in range(9) if block>>j & 1) in targets[i-1]
            inverse=[perm.index(j) for j in range(9)]
            codes[i-1]=(idx<<36)|sum(x<<(4*j) for j,x in enumerate(inverse))
    assert {i for i,code in enumerate(codes,1) if not code}==negids
    write_lean(k,negative,records,codes)
    print(k,"positive",len(codes)-len(negids),"negative",len(negids),"sources",len(records),
          "tree nodes",sum(len(r["tree"]) for r in records),flush=True)


if __name__=="__main__":
    main()

