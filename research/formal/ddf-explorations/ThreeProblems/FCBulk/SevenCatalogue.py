"""Generate the remaining seven-point proofs in disjoint independently checked shards."""

import sys
sys.dont_write_bytecode=True
from Bundle import export
from Collect import HERE,load_subjects


def main():
    records=load_subjects()[:344]
    if any(n!=7 for n,_,_ in records):
        raise ValueError("seven-point records out of order")
    five={i+1 for i,(_,f,_) in enumerate(records) if len(f)==5}
    other=[i+1 for i in range(len(records)) if i+1 not in five|{1,2}]
    # The seven- and ten-generator groups finish as separate unconditional
    # size classes before the longer six-generator group.
    sets=[]
    for count,chunk in [(10,1),(7,18),(6,25)]:
        ids=[i for i in other if len(records[i-1][1])==count]
        sets.extend((count,ids[j:j+chunk]) for j in range(0,len(ids),chunk))
    if sorted(i for _,ids in sets for i in ids)!=sorted(other):
        raise ValueError("uncovered seven-point record")
    handles={1:"_root_.FCDual.WeightCase0001",2:"_root_.FCBulk.Subject0002"}
    for i in five:
        handles[i]=f"_root_.FCBulk.{'Subject' if i in (60,207,273) else 'Checked'}{i:04d}"
    for j,(count,ids) in enumerate(sets):
        name=f"SevenRows{j:02d}"
        export(name,ids,2200)
        for i in ids:
            handles[i]=f"_root_.FCBulk.Checked{i:04d}"
    groups={k:[] for k in (5,6,7,10)}
    for i,(_,f,_) in enumerate(records):
        groups[len(f)].append(handles[i+1])
    for cardinality in (6,7,10):
        hdr=[f"import FCBulk.SevenRows{j:02d}" for j,(m,_) in enumerate(sets) if cardinality==m]
        if cardinality==6:
            hdr+=["import FCDual.WeightCase0001","import FCBulk.Subject0002"]
        use=groups[cardinality]
        hdr+=["import FCExact.SevenData","", "namespace ThreeProblems.FCBulk",
              "open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny",
              "open ThreeProblems.FCExact.Catalogue","set_option maxRecDepth 200000","set_option maxHeartbeats 0",""]
        # Short list-membership proofs keep each local disjunction small.
        segment=16
        defs=[]
        for p in range(0,len(use),segment):
            part=use[p:p+segment]; name=f"part{p//segment}"
            hdr.append(f"private def {name} : List (List Nat) := ["+",".join(s+".generators" for s in part)+"]")
            hdr+=["",f"private theorem {name}_ok (A : List Nat) (h : A ∈ {name}) : ¬HasDeficientExtension (unpack 7 A) := by",
                f"  simp only [{name}, List.mem_cons, List.not_mem_nil, or_false] at h"]
            if len(part)==1:
                hdr+=["  subst A","  exact "+part[0]+".positive",""]
            else:
                hdr+=["  rcases h with "+" | ".join("rfl" for _ in part)]
                hdr+=["  · exact "+ns+".positive" for ns in part];hdr+=[""]
            defs.append(name)
        hdr+=["private def segments : List (List (List Nat)) := ["+",".join(defs)+"]","",
            f"private theorem covered : FCExact.Seven.positive.toList.filter (fun l => l.length == {cardinality}) = segments.flatten := by decide +kernel",
            "",f"theorem seven_{cardinality}_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) (hsize : A.length = {cardinality}) :",
            "    ¬HasDeficientExtension (unpack 7 A) := by",
            "  have h : A ∈ segments.flatten := by","    rw [←covered,List.mem_filter]",
            "    exact ⟨by simpa using hm, by simp [hsize]⟩","  obtain ⟨s,hs,ha⟩ := List.mem_flatten.mp h",
            "  simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at hs"]
        if len(defs)==1:
            hdr+=["  subst s","  exact part0_ok A ha"]
        else:
            hdr+=["  rcases hs with "+" | ".join("rfl" for _ in defs)]
            hdr+=["  · exact "+s+"_ok A ha" for s in defs]
        hdr+=["",f"#print axioms seven_{cardinality}_checked","","end ThreeProblems.FCBulk",""]
        (HERE/f"SevenCard{cardinality}.lean").write_text("\n".join(hdr),encoding="utf-8")
    (HERE/"SevenAll.lean").write_text("""import FCBulk.SevenFive
import FCBulk.SevenCard6
import FCBulk.SevenCard7
import FCBulk.SevenCard10

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem sizes : FCExact.Seven.positive.all (fun A => [5,6,7,10].contains A.length) = true := by decide +kernel

theorem seven_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have hit := Array.all_eq_true_iff_forall_mem.mp sizes A hm
  simp only [List.contains_iff_mem, List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h | h | h | h
  · exact seven_five_checked A hm h
  · exact seven_6_checked A hm h
  · exact seven_7_checked A hm h
  · exact seven_10_checked A hm h

#print axioms seven_checked
end ThreeProblems.FCBulk
""",encoding="utf-8")


if __name__=="__main__":
    main()
