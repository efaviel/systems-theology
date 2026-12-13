"""Replay the entire five-generator part of the eight-point foundation array."""

import sys
sys.dont_write_bytecode=True
from Batches import HERE,WORK,produce,read_subject
from Collect import load_subjects


def main():
    rows=[i+1 for i,(n,f,w) in enumerate(load_subjects()[:1283]) if n==8 and len(f)==5]
    if len(rows)!=10:
        raise ValueError("unexpected number of five-block families")
    for j in range(0,len(rows),2):
        name=f"EightSmall{j//2:02d}"
        source=["import FCBulk.MatrixPieces",""]
        for i in rows[j:j+2]:
            ns=f"FCBulk.Vector{i:04d}"
            code,profile=produce(read_subject(WORK/"trees"/f"{i:04d}.json.gz"),ns,3,True,850)
            source.append(code.split("\n",1)[1])
            print(i,dict(profile),flush=True)
        (HERE/(name+".lean")).write_text("\n".join(source),encoding="utf-8")
    imports=[f"import FCBulk.EightSmall{j:02d}" for j in range(5)]
    labels=[f"_root_.FCBulk.Vector{i:04d}" for i in rows]
    source=imports+["import FCExact.EightData","","namespace ThreeProblems.FCBulk",
        "open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny",
        "open ThreeProblems.FCExact.Catalogue","set_option maxRecDepth 200000","set_option maxHeartbeats 0","",
        "private def smallRows : List (List Nat) := ["+",".join(n+".generators" for n in labels)+"]",
        "", "private theorem eight_small_rows : FCExact.Eight.positive.toList.filter (fun a => a.length == 5) = smallRows := by decide +kernel",
        "", "theorem eight_five_checked (A : List Nat) (hm : A ∈ FCExact.Eight.positive) (hs : A.length = 5) :",
        "    ¬HasDeficientExtension (unpack 8 A) := by",
        "  have hit : A ∈ smallRows := by","    rw [←eight_small_rows,List.mem_filter]",
        "    exact ⟨by simpa using hm, by simp [hs]⟩",
        "  simp only [smallRows,List.mem_cons,List.not_mem_nil,or_false] at hit",
        "  rcases hit with "+" | ".join("rfl" for _ in labels)]
    source+=["  · exact "+n+".positive" for n in labels]
    source+=["","#print axioms eight_five_checked","end ThreeProblems.FCBulk",""]
    (HERE/"EightFive.lean").write_text("\n".join(source),encoding="utf-8")


if __name__=="__main__":
    main()
