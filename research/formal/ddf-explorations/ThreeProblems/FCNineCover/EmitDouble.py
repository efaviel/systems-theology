"""Emit page-indexed Lean data for the two distinguished point calculation."""

from ast import literal_eval
from pathlib import Path
import re

from Generate import HERE, SOURCE, list_nat


def records(path):
    return [list(map(int,l.split())) for l in path.read_text().splitlines()]


def tagged_lists(rows):
    return "#["+",\n  ".join(map(list_nat,rows))+"]"


def write_data():
    path=HERE/".build"/"double"
    corpus=records(path/"cores.txt")
    cores=[s[1:1+s[0]] for s in corpus]
    groups=[s[2+s[0]:] for s in corpus]
    assert all(len(gs)==r[r[0]+1] for gs,r in zip(groups,corpus))
    marks=records(path/"normalized.txt")
    s="""import FCNineCover.DoubleCharts

/-! # The seven-point cores, marked charts and pair classes for sixteen blocks -/

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

"""
    s+="def cores : Array (List Nat) := "+tagged_lists(cores)+"\n"
    s+="\ndef groups : Array (Array Nat) := #["+ ",\n  ".join("#"+list_nat(g) for g in groups)+"]\n"
    s+="\ndef marks : Array Mark := #["+ ",\n  ".join(f"⟨{r[0]},{list_nat(r[2:])}⟩" for r in marks)+"]\n"
    pairs=records(path/"pairs.txt")
    digits=[r[0]+sum(x<<(9+7*i) for i,x in enumerate(r[2:])) for r in pairs]
    assert all(len(r[2:])==r[1] and len(r[2:])<=12 and r[0]<512 for r in pairs)
    pnames=[]
    for j in range(0,len(digits),128):
        name=f"packed{j//128}"
        pnames.append(name)
        block=digits[j:j+128]
        s+=f"\nprivate def {name} : Array Nat := #["+ ",\n  ".join(",".join(map(hex,block[i:i+8])) for i in range(0,len(block),8))+"]\n"
    s+="\ndef pairCodes : Array (Array Nat) := #["+ ",".join(pnames)+"]\n"
    s+="""
def rowWord : Nat → Nat → List Nat
  | 0, _ => []
  | d+1, w => if w=0 then [] else w%128 :: rowWord d (w >>> 7)

def decodePair (w : Nat) : Nat × List Nat := (w%512,rowWord 12 (w >>> 9))

def pairPage (i : Nat) : List (Nat × List Nat) :=
  (pairCodes[i]?.getD #[]).toList.map decodePair

def pairs : Array (Nat × List Nat) :=
  ((List.range pairCodes.size).flatMap pairPage).toArray

def pairAt (i : Nat) : Option (Nat × List Nat) :=
  ((pairCodes[i/128]?.getD #[])[i%128]?).map decodePair

theorem mem_pairAt {i : Nat} {p : Nat × List Nat} (h : pairAt i = some p) :
    p ∈ pairs := by
  unfold pairAt at h
  cases hp : pairCodes[i/128]? with
  | none => simp [hp] at h
  | some page =>
    rw [hp] at h
    change Option.map decodePair (page[i%128]?) = some p at h
    obtain ⟨w,hi,hw⟩ := Option.map_eq_some_iff.mp h
    have ih := Array.getElem?_eq_some_iff.mp hp
    have hm : p ∈ pairPage (i/128) := by
      unfold pairPage
      rw [hp]
      exact List.mem_map.mpr ⟨w,by simpa using Array.mem_of_getElem? hi,hw⟩
    simpa only [pairs,List.mem_toArray,List.mem_flatMap,List.mem_range] using
      (show ∃ n < pairCodes.size, p∈pairPage n from ⟨_,ih.1,hm⟩)

end ThreeProblems.FCNineCover.Double
"""
    (HERE/"DoubleData.lean").write_text(s,encoding="utf-8",newline="\n")
    study=Path(SOURCE).parent/"EightData.lean"
    text=study.read_text(encoding="utf-8")
    raw=[tuple(map(int,l.split()[1:])) for l in (SOURCE/"n8.txt").read_text().splitlines()]
    entries={(k,j,y):(m,p) for k,j,y,m,p in records(path/"marks.txt")}
    s="""import FCNineCover.DoubleData
import FCExact.EightData

namespace ThreeProblems.FCNineCover.Double

open ThreeProblems.FCExact

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
    for k in (9,10,11):
        chain=list(map(tuple,literal_eval(re.search(rf'def keep{k} : Array \(List Nat\) := #(\[.*?\]\])',text,re.S)[1])))
        orig=[r for r in raw if len(r)==k]
        vals=[]
        for row in chain:
            j=orig.index(row)
            for y in range(8):
                m,p=entries[k,j,y];vals.append(m+(p<<10))
        s+=f"\nprivate def words{k} : Array Nat := #"+list_nat(vals)+"\n"
        s+=f"theorem chart{k} : checkMarks Eight.keep{k} cores marks words{k} := by decide +kernel\n"
    s+="\nend ThreeProblems.FCNineCover.Double\n"
    (HERE/"DoubleRoots.lean").write_text(s,encoding="utf-8",newline="\n")


if __name__=="__main__":
    write_data()
