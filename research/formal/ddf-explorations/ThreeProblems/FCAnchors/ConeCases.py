"""Emit small groups of exact homogeneous union certificates and their final theorem."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
COUNT=113
def groups(certificates):
    ordered=sorted(certificates)
    parts=[ordered[:8],ordered[8:16]]
    parts.extend(ordered[first:first+30] for first in range(16,len(ordered),30))
    return [part for part in parts if part]


def records(require_bundle):
    direct=(HERE/"DirectSources.json.gz").read_bytes()
    inputs=json.loads(gzip.decompress(direct))["records"]
    frozen=HERE/"ConeSources.json.gz"
    if frozen.is_file():
        doc=json.loads(gzip.decompress(frozen.read_bytes()))
        assert doc["direct"]==sha256(direct).hexdigest()
        certificates={int(j):v for j,v in doc["sources"].items()}
    elif not require_bundle:
        certificates={int(p.stem):json.loads(p.read_bytes()) for p in (WORK/"cones").glob("*.json") if p.stem.isdigit()}
    else:
        raise RuntimeError("the branch-free archive has not yet been collected")
    assert len(inputs)==COUNT
    return inputs,certificates


def nums(xs):
    return "["+",".join(map(str,xs))+"]"


def module(ids,name,inputs,certs):
    imports=["import FCBulk.ConeRadix"]
    pieces=[]
    for j in ids:
        good=certs.get(j)
        if good is None and j in {82,86,88,91,98,105,108,111}:
            package="import FCProjection.ThreeInputExceptionsAll"
            if package not in imports:imports.append(package)
            pieces.append(f"""
def family{j:03d} : List Nat := {nums(inputs[j]["family"])}

theorem source{j:03d} : ¬HasDeficientExtension (maskFamily 9 family{j:03d}) :=
  exception{j:03d}

#print axioms source{j:03d}
""")
            continue
        if good is None:
            imported=f"DirectSource{j:03d}"
            if not (ROOT/".build"/"FCAnchors"/(imported+".olean")).is_file():
                raise RuntimeError(f"source {j} still requires a checked branching certificate")
            imports.append(f"import FCAnchors.{imported}")
            pieces.append(f"""
abbrev family{j:03d} := ThreeProblems.FCAnchors.{imported}.generators

theorem source{j:03d} : ¬HasDeficientExtension (maskFamily 9 family{j:03d}) :=
  ThreeProblems.FCAnchors.{imported}.positive
""")
            continue
        from ConeExact import verify
        verify(good)
        assert good["family"]==inputs[j]["family"]
        amount=max(k.bit_length() for _,_,_,k in good["terms"])
        width=(sum(good["weights"])+4*sum(t[-1] for t in good["terms"])).bit_length()
        bits=27+amount
        data=sum((a+(b<<9)+(v<<18)+(k<<27))<<(bits*i) for i,(a,b,v,k) in enumerate(good["terms"]))
        pieces.append(f"""
def family{j:03d} : List Nat := {nums(good["family"])}

private def weights{j:03d} : List Nat := {nums(good["weights"])}

private def terms{j:03d} : List UnionCone.Term :=
  coneTerms% 9 {amount} {len(good["terms"])} {hex(data)}

theorem source{j:03d} : ¬HasDeficientExtension (maskFamily 9 family{j:03d}) :=
  ThreeProblems.FCBulk.ConeRadix.forces (width := {width}) (w := weights{j:03d})
    (ts := terms{j:03d}) (by decide +kernel)

#print axioms source{j:03d}
""")
    header="""
/-! Exact nonnegative term decompositions of nine-point Poonen weights. -/

namespace ThreeProblems.FCAnchors.ConeCertificate

open ThreeProblems.FCDual
open ThreeProblems.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0
"""
    content="\n".join(imports)+"\n"+header+"".join(pieces)+"\nend ThreeProblems.FCAnchors.ConeCertificate\n"
    (HERE/f"{name}.lean").write_text(content,encoding="utf-8")
    print(name,"sources",len(ids),"source bytes",len(content.encode()),flush=True)


def joint(certs):
    batch_names=[f"ConeBatch{i:02d}" for i in range(len(groups(certs)))]
    if len(certs)<COUNT:batch_names.append("ConeExceptions")
    missing=[m for m in batch_names if not (ROOT/".build"/"FCAnchors"/(m+".olean")).is_file()]
    if missing:raise RuntimeError("unverified batches: "+", ".join(missing))
    imports="\n".join("import FCAnchors."+m for m in batch_names)
    items=",\n    ".join(f"ConeCertificate.source{j:03d}" for j in range(COUNT))
    text=f"""import FCAnchors.DirectCover
{imports}

/-! The complete nine-point source table and the two anchor classifications. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open ThreeProblems.FCNineCover
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def positiveList : List (List ℕ) → Prop
  | [] => True
  | f::fs => ¬HasDeficientExtension (maskFamily 9 f) ∧ positiveList fs

private theorem positive_mem {{l : List (List ℕ)}} (hl : positiveList l)
    (f : List ℕ) (hf : f ∈ l) : ¬HasDeficientExtension (maskFamily 9 f) := by
  induction l with
  | nil => simp at hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with rfl | h
    · exact hl.1
    · exact ih hl.2 h

private theorem checked : positiveList directSources.toList :=
  ⟨{items}, True.intro⟩

theorem all_direct_sources (f : List ℕ) (hf : f ∈ directSources) :
    ¬HasDeficientExtension (maskFamily 9 f) :=
  positive_mem checked _ (by simpa using hf)

theorem all_thirteen (row : List ℕ) (h : row ∈ keep13) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient13Rows :=
  direct_thirteen all_direct_sources row h

theorem all_fourteen (row : List ℕ) (h : row ∈ keep14) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient14Rows :=
  direct_fourteen all_direct_sources row h

theorem thirteen_class_sizes :
    (keep13.toList.filter (fun r => decide (r ∈ deficient13Rows))).length = 18 ∧
    (keep13.toList.filter (fun r => decide (r ∉ deficient13Rows))).length = 3785 := by decide +kernel

theorem fourteen_class_sizes :
    (keep14.toList.filter (fun r => decide (r ∈ deficient14Rows))).length = 4 ∧
    (keep14.toList.filter (fun r => decide (r ∉ deficient14Rows))).length = 239 := by decide +kernel

#print axioms all_direct_sources
#print axioms all_thirteen
#print axioms all_fourteen
#print axioms thirteen_class_sizes
#print axioms fourteen_class_sizes

end ThreeProblems.FCAnchors
"""
    (HERE/"DirectAll.lean").write_text(text,encoding="utf-8")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch",type=int,nargs="*")
    parser.add_argument("--sample",type=int)
    parser.add_argument("--join",action="store_true")
    parser.add_argument("--exceptions",action="store_true")
    parser.add_argument("--groups",action="store_true")
    args=parser.parse_args()
    rows,certs=records(args.join)
    if args.sample is not None:
        module([args.sample],"ConeProbe",rows,certs)
    if args.batch is not None:
        for i in args.batch:
            plan=groups(certs)
            if i>=len(plan):
                raise SystemExit("The frozen checkpoint plan now ends at group "+str(len(plan)-1)+". All previous groups remain valid.")
            assert i>=0
            module(plan[i],f"ConeBatch{i:02d}",rows,certs)
    if args.exceptions:module([j for j in range(COUNT) if j not in certs],"ConeExceptions",rows,certs)
    if args.groups:print(len(groups(certs)))
    if args.join:joint(certs)


if __name__=="__main__":
    main()

