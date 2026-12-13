"""Generate checked source rows required by the three ten-point degree cases."""

import argparse
import re
import sys
sys.dont_write_bytecode=True
from Batches import BASE,HERE,WORK,produce,read_subject


def sources(name):
    text=(BASE/"FCSearch"/(name+"Facts.lean")).read_text(encoding="utf-8")
    matches=re.findall(r"^def references : List (?:Five\.)?Source := \[(.*?)\]$",text,re.M)
    if len(matches)!=1:
        raise ValueError(f"could not identify concrete {name} references")
    return {int(i)+(345 if tag=="eight" else 1284) for tag,i in
            re.findall(r"\.(eight|supp) ([0-9]+)",matches[0])}


def index():
    five,six,seven=[sources(n) for n in ("Five","Six","Seven")]
    rest=(six|seven)-five
    if tuple(map(len,(five,six,seven,rest)))!=(153,72,213,122):
        raise ValueError("source counts changed")
    return sorted(five), sorted(rest)


def natlist(xs):
    return "["+",".join(map(str,xs))+"]"


def write_data(five,rest):
    (HERE/"PriorityData.lean").write_text(f"""import FCExact.EightData
import FCBulk.Supplement

namespace ThreeProblems.FCBulk

set_option maxRecDepth 200000

/-- One-based ordinals 345 through 1283 are rows of the eight-point
foundation. Ordinals 1284 through 2699 refer to the supplement. -/
def smallEightRow (id : Nat) : List Nat :=
  if id < 1284 then FCExact.Eight.positive[id-345]?.getD []
  else supplement[id-1284]?.getD []

def degreeFiveEightIDs : List Nat := {natlist(five)}

def smallEightIDs : List Nat := degreeFiveEightIDs ++ {natlist(rest)}

end ThreeProblems.FCBulk
""",encoding="utf-8")


def chunks(five,rest,limit=9):
    return [ids[j:j+limit] for ids in (five,rest) for j in range(0,len(ids),limit)]


def export_piece(j,ids,budget):
    mod=f"PriorityPart{j:02d}"
    source=["import FCBulk.MatrixPieces","import FCBulk.PriorityData"]
    refs=[]
    small=(833,1024,1165,1182,1184,1185,1189,1196,1197,1247)
    for i in ids:
        if i==1283:
            source.insert(0,"import FCBulk.EightLargest")
            refs.append("_root_.FCBulk.Checked1283")
        elif i==1284:
            source.insert(0,"import FCDual.WeightCase1284")
            refs.append("_root_.FCDual.WeightCase1284")
        elif i in small:
            imp=f"import FCBulk.EightSmall{small.index(i)//2:02d}"
            if imp not in source:
                source.insert(0,imp)
            refs.append(f"_root_.FCBulk.Vector{i:04d}")
        else:
            name=f"FCBulk.Priority{i:04d}"
            code,stats=produce(read_subject(WORK/"trees"/f"{i:04d}.json.gz"),name,3,True,budget)
            source.append(code.split("\n",1)[1])
            refs.append("_root_."+name)
    source+=["","namespace ThreeProblems.FCBulk."+mod,
        "open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny",
        "open ThreeProblems.FCDual","set_option maxRecDepth 200000","set_option maxHeartbeats 0","",
        "def ids : List Nat := "+natlist(ids),"",
        "theorem checked (i : Nat) (h : i ∈ ids) : ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) := by",
        "  simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at h"]
    if len(ids)>1:
        source+=["  rcases h with "+" | ".join("rfl" for _ in ids)]
        source+=["  · exact "+r+".positive" for r in refs]
    else:
        source+=["  subst i","  exact "+refs[0]+".positive"]
    source+=["","#print axioms checked","end ThreeProblems.FCBulk."+mod,""]
    out=HERE/(mod+".lean")
    out.write_text("\n".join(source),encoding="utf-8")
    print(mod,len(ids),out.stat().st_size,flush=True)


def aggregate(part_ids,name,idsname,lem):
    names=[f"PriorityPart{j:02d}" for j in part_ids]
    source=["import FCBulk."+part for part in names]+["","namespace ThreeProblems.FCBulk",
        "open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny",
        "open ThreeProblems.FCDual","set_option maxRecDepth 200000","set_option maxHeartbeats 0","",
        "private def shards : List (List Nat) := ["+",".join(p+".ids" for p in names)+"]",
        "private theorem lookup : "+idsname+" = shards.flatten := by decide +kernel","",
        "theorem "+lem+" (i : Nat) (h : i ∈ "+idsname+") :",
        "    ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) := by",
        "  rw [lookup,List.mem_flatten] at h","  obtain ⟨s,hs,hi⟩ := h",
        "  simp only [shards,List.mem_cons,List.not_mem_nil,or_false] at hs",
        "  rcases hs with "+" | ".join("rfl" for p in names)]
    source+=["  · exact "+p+".checked i hi" for p in names]
    source+=["","#print axioms "+lem,"end ThreeProblems.FCBulk",""]
    (HERE/(name+".lean")).write_text("\n".join(source),encoding="utf-8")


def compact_piece(j,ids):
    """Retain the public shard and row theorem names using the shorter cone proofs."""
    module=f"PriorityPart{j:02d}"
    catalogue="ConeDegreeFive" if j<17 else "ConePriority"
    selected="degreeFiveEightIDs" if j<17 else "smallEightIDs"
    pre="DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension"
    parts=[f"import FCBulk.{catalogue}","","set_option maxRecDepth 200000","set_option maxHeartbeats 0",""]
    for i in ids:
        parts.extend([f"namespace FCBulk.Priority{i:04d}","open ThreeProblems.FCBulk",
            f"def generators : List Nat := smallEightRow {i}",
            f"theorem positive : ¬{pre} (ThreeProblems.FCDual.maskFamily 8 generators) :=",
            f"  {catalogue}.checked {i} (by decide +kernel)",f"end FCBulk.Priority{i:04d}",""])
    parts.extend([f"namespace ThreeProblems.FCBulk.{module}",f"def ids : List Nat := {natlist(ids)}",
        f"private theorem subset : ids.all (fun i => {selected}.contains i) = true := by decide +kernel",
        "theorem checked (i : Nat) (h : i ∈ ids) :",
        f"    ¬{pre} (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=",
        f"  {catalogue}.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))",
        "#print axioms checked",f"end ThreeProblems.FCBulk.{module}",""])
    (HERE/(module+".lean")).write_text("\n".join(parts),encoding="utf-8")


def compact_aggregate(name,idsname,lem,catalogue):
    path=HERE/(name+".lean")
    path.write_text(f"""import FCBulk.{catalogue}

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem {lem} (i : Nat) (hi : i ∈ {idsname}) :
    ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) := {catalogue}.checked i hi

#print axioms {lem}
end ThreeProblems.FCBulk
""",encoding="utf-8")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data",action="store_true")
    parser.add_argument("--part",nargs="+",type=int,default=[])
    parser.add_argument("--all",action="store_true")
    parser.add_argument("--budget",type=int,default=850)
    parser.add_argument("--compact",action="store_true")
    opts=parser.parse_args()
    five,rest=index()
    sets=chunks(five,rest)
    if opts.data or (opts.all and not opts.compact):
        write_data(five,rest)
    todo=range(len(sets)) if opts.all else opts.part
    for j in todo:
        if opts.compact:
            if j:
                compact_piece(j,sets[j])
            continue
        export_piece(j,sets[j],opts.budget)
    if opts.all and opts.compact:
        compact_aggregate("DegreeFiveEight","degreeFiveEightIDs","degreeFiveEight_checked","ConeDegreeFive")
        compact_aggregate("SmallEight","smallEightIDs","smallEight_checked","ConePriority")
    elif opts.all:
        first=(len(five)+8)//9
        aggregate(range(first),"DegreeFiveEight","degreeFiveEightIDs","degreeFiveEight_checked")
        aggregate(range(len(sets)),"SmallEight","smallEightIDs","smallEight_checked")
