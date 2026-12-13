"""Generate one strict Lean source or the final conjunction for the direct anchor table."""
import argparse
import gzip
import json
from pathlib import Path
import sys
from MatrixSource import prepare

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.dont_write_bytecode=True


def subject(records,i,mode,budget,checkpoints):
    r=records[i]
    name=f"DirectSource{i:03d}"
    if i==0:
        known=[78,102,113,393,394,404,432]
        assert r["family"]==known
        data=f"""import FCAnchors.Anchor13Source0

namespace ThreeProblems.FCAnchors.{name}

abbrev generators := FCPositive.Anchor13Source0.generators

theorem positive :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
        (ThreeProblems.FCDual.maskFamily 9 generators) :=
  FCPositive.Anchor13Source0.positive

#print axioms positive

end ThreeProblems.FCAnchors.{name}
"""
        (HERE/f"{name}.lean").write_text(data,encoding="utf-8")
        return
    prepare(9,i,r,mode,3,True,name=name,piece_budget=budget,checkpoints=checkpoints)


def join(records):
    modules=[f"DirectSource{i:03d}" for i in range(len(records))]
    missing=[m for m in modules if not (ROOT/".build"/"FCAnchors"/(m+".olean")).is_file()]
    if missing:
        raise RuntimeError("sources awaiting strict replay: "+", ".join(missing))
    imports="\n".join("import FCAnchors."+m for m in modules)
    terms=",\n    ".join(m+".positive" for m in modules)
    contents=f"""import FCAnchors.DirectCover
{imports}

/-! Every direct anchor source has a kernel-checked positive transfer certificate. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open ThreeProblems.FCNineCover
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def checkedList : List (List ℕ) → Prop
  | [] => True
  | f::fs => ¬HasDeficientExtension (maskFamily 9 f) ∧ checkedList fs

private theorem checked_mem {{l : List (List ℕ)}} (hl : checkedList l)
    (f : List ℕ) (hf : f ∈ l) : ¬HasDeficientExtension (maskFamily 9 f) := by
  induction l with
  | nil => simp at hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with rfl | h
    · exact hl.1
    · exact ih hl.2 h

private theorem validated : checkedList directSources.toList :=
  ⟨{terms}, True.intro⟩

theorem all_direct_sources (f : List ℕ) (hf : f ∈ directSources) :
    ¬HasDeficientExtension (maskFamily 9 f) :=
  checked_mem validated _ (by simpa using hf)

theorem all_thirteen (row : List ℕ) (h : row ∈ keep13) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient13Rows :=
  direct_thirteen all_direct_sources row h

theorem all_fourteen (row : List ℕ) (h : row ∈ keep14) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient14Rows :=
  direct_fourteen all_direct_sources row h

#print axioms all_thirteen
#print axioms all_fourteen

end ThreeProblems.FCAnchors
"""
    (HERE/"DirectAll.lean").write_text(contents,encoding="utf-8")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("indices",type=int,nargs="*")
    p.add_argument("--mode",type=int,default=6)
    p.add_argument("--piece-budget",type=int,default=850)
    p.add_argument("--join",action="store_true")
    p.add_argument("--checkpoints",action="store_true")
    p.add_argument("--order",action="store_true")
    a=p.parse_args()
    records=json.loads(gzip.decompress((HERE/"DirectSources.json.gz").read_bytes()))["records"]
    if a.order:
        front=[0,24,20,44]
        rest=sorted((i for i in range(len(records)) if i not in front),key=lambda i:(-len(records[i]["maps"])/len(records[i]["tree"]),len(records[i]["tree"]),i))
        order=sorted(front+rest,key=lambda i:(ROOT/".build"/"FCAnchors"/f"DirectSource{i:03d}.olean").is_file())
        print(" ".join(map(str,order)))
    for i in a.indices:
        if i<0 or i>=len(records):raise ValueError("source index outside frozen direct table")
        subject(records,i,a.mode,a.piece_budget,a.checkpoints)
    if a.join:join(records)


if __name__=="__main__":
    main()

