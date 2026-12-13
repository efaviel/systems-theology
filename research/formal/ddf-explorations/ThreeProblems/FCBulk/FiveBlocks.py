"""Export the five-block part of the seven-point foundation catalogue."""
import sys
sys.dont_write_bytecode = True
from Factor import HERE, WORK, factor, lean, load_subjects, read_subject
from Bundle import export


def main():
    rows = [(i+1,n,f,w) for i,(n,f,w) in enumerate(load_subjects()) if n==7 and len(f)==5]
    if len(rows)!=11:
        raise ValueError("unexpected number of five-block subjects")
    includes=[]
    elems=[]
    previous={60,207,273}
    remaining=[]
    for i,n,f,w in rows:
        key=f"Subject{i:04d}"
        cert=read_subject(WORK/"trees"/f"{i:04d}.json.gz")
        if (n,f,w)!=(cert["n"],cert["family"],cert["weights"]):
            raise ValueError("factor subject mismatch")
        if i in previous:
            tree,_=factor(cert)
            ns="FCBulk."+key
            (HERE/(key+".lean")).write_text(lean(tree,n,f,w,cert["group"],ns),encoding="utf-8")
            includes.append("import FCBulk."+key)
        else:
            remaining.append(i)
            ns=f"FCBulk.Checked{i:04d}"
        elems.append(ns)
    export("SevenFiveRest",remaining,2200)
    includes.append("import FCBulk.SevenFiveRest")
    pre="\n".join(includes)+"""
import FCExact.SevenData

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def rows : List (List Nat) :=
  ["""+",".join("_root_."+name+".generators" for name in elems)+"""]

private theorem match_five : FCExact.Seven.positive.toList.filter (fun l => l.length == 5) = rows :=
  by decide +kernel

theorem seven_five_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) (h5 : A.length = 5) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have hf : A ∈ rows := by
    rw [← match_five, List.mem_filter]
    exact ⟨by simpa using hm, by simp [h5]⟩
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with """+" | ".join("rfl" for _ in elems)+"""
"""
    pre+="".join("  · exact _root_."+name+".positive\n" for name in elems)
    pre+="\n#print axioms seven_five_checked\n\nend ThreeProblems.FCBulk\n"
    (HERE/"SevenFive.lean").write_text(pre,encoding="utf-8")
    print(" ".join(str(i) for i,_,_,_ in rows))


if __name__=="__main__":
    main()
