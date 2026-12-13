"""Emit bounded paired-root checks and the semantic case dispatch."""
from pathlib import Path

HERE=Path(__file__).resolve().parent

def save(name,body):
    p=HERE/(name+".lean")
    if not p.is_file() or p.read_text(encoding="utf-8")!=body:
        p.write_text(body,encoding="utf-8")

def main():
    blocks=[]
    step=12
    for start in range(0,198,step):
        name=f"PairFacts{start//step:02d}"
        rows=range(start,min(start+step,198))
        out=["import FCPositive.PairData\nimport FCPositive.PairModel\n",
             "namespace FCPositive.Paired\n\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n"]
        for i in rows:
            out.append(f"theorem genuine{i:03d} : Genuine mark{i:03d} := by\n  constructor <;> decide +kernel\n")
            out.append(f"theorem pair{i:03d} : ∀ j : Fin 198, checkPair mark{i:03d} (root j) = true := by\n  decide +kernel\n")
        out.append("end FCPositive.Paired\n")
        save(name,"\n".join(out)); blocks.append(name)
    intro="\n".join(f"import FCPositive.{m}" for m in blocks)+"\nimport FCSearch.SixData\nimport FCSearch.SevenData\n"
    out=[intro,"namespace FCPositive\n\nopen ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual\nopen DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny\nopen DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity\nopen Paired\n\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0\n"]
    out.append("private theorem good (i : Fin 198) : Genuine (root i) := by\n  fin_cases i\n"+"\n".join(f"  · exact genuine{i:03d}" for i in range(198))+"\n")
    out.append("private theorem pairs (i j : Fin 198) : checkPair (root i) (root j) = true := by\n  fin_cases i\n"+"\n".join(f"  · exact pair{i:03d} j" for i in range(198))+"\n")
    for d,ns in [(6,'Six'),(7,'Seven')]:
        out.append(f"private theorem locate{ns} : ∀ A ∈ {ns}.bases, ∀ y : Fin 9, ∃ i : Fin 198,\n    (root i).degree = {d} ∧ (root i).marker = y ∧ (root i).base = A := by\n  decide +kernel\n")
    out.append("""private theorem locate {d : ℕ} {A : List ℕ} (y : Fin 9)
    (h : (d = 6 ∧ A ∈ Six.bases) ∨ (d = 7 ∧ A ∈ Seven.bases)) :
    ∃ i : Fin 198, (root i).degree = d ∧ (root i).marker = y ∧ (root i).base = A := by
  rcases h with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · exact locateSix A ha y
  · exact locateSeven A ha y

theorem pairSides_cover (d dy : ℕ) (A B : List ℕ) (y b : Fin 9) (e : Equiv.Perm (Fin 8))
    (ha : (d=6 ∧ A ∈ Six.bases) ∨ (d=7 ∧ A ∈ Seven.bases))
    (hb : (dy=6 ∧ B ∈ Six.bases) ∨ (dy=7 ∧ B ∈ Seven.bases))
    (le : d ≤ dy) (sm : vertexDegree (maskFamily 9 A) y ≤ dy)
    (de : d + vertexDegree (maskFamily 9 A) y = dy + vertexDegree (maskFamily 9 B) b)
    (iso : rename e (deleteVertexFamily b (maskFamily 9 B)) = deleteVertexFamily y (maskFamily 9 A)) :
    ∃ p ∈ pairSides, p.base=A ∧ p.marker=y.val ∧ p.degree=dy ∧
      maskFamily 10 p.extra = ((incident b (maskFamily 9 B)).map e.finsetCongr.toEmbedding).image
        (fun t : Finset (Fin 8) => markedBlock (t.map y.succAboveEmb)) := by
  obtain ⟨i,di,yi,ai⟩ := locate y ha
  obtain ⟨j,dj,bj,aj⟩ := locate b hb
  subst d dy y b A B
  have va := good i
  have vb := good j
  change vertexDegree (actual (root i)) (root i).marker ≤ (root j).degree at sm
  change (root i).degree + vertexDegree (actual (root i)) (root i).marker =
    (root j).degree + vertexDegree (actual (root j)) (root j).marker at de
  change rename e (deleteVertexFamily (root j).marker (actual (root j))) =
    deleteVertexFamily (root i).marker (actual (root i)) at iso
  rw [va.degree] at sm de
  rw [vb.degree] at de
  rw [va.core,vb.core] at iso
  obtain ⟨o,ho,deg,img⟩ := checkPair_sound va vb e le sm de iso (pairs i j)
  refine ⟨side (root i) o,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨o,ho,rfl⟩⟩,rfl,rfl,deg,img⟩

#print axioms pairSides_cover

end FCPositive
""")
    draft="\n".join(out)
    preamble=draft[draft.index("namespace FCPositive\n"):draft.index("private theorem good")]
    lookup_start=draft.index("private theorem locateSix")
    thm_start=draft.index("theorem pairSides_cover")
    proof_start=draft.index(" := by\n  obtain ⟨i,di",thm_start)
    title=draft[thm_start:proof_start]
    bridge=draft[lookup_start:].replace("theorem pairSides_cover (d dy", """theorem pairSides_from_checks (good : ∀ i, Genuine (root i))
    (pairs : ∀ i j, checkPair (root i) (root j) = true) (d dy""").replace("#print axioms pairSides_cover","#print axioms pairSides_from_checks")
    save("PairSound","import FCPositive.PairData\nimport FCPositive.PairKernel\nimport FCSearch.SixData\nimport FCSearch.SevenData\n\n"+preamble+bridge)
    final=draft[:lookup_start].replace("import FCSearch.SixData\nimport FCSearch.SevenData","import FCPositive.PairSound")
    final+=title+" :=\n  pairSides_from_checks good pairs d dy A B y b e ha hb le sm de iso\n\n"
    final+="theorem pairSides_count : pairSides.length = 3337 := by decide +kernel\n\n#print axioms pairSides_cover\n\nend FCPositive\n"
    save("PairCover",final)

if __name__=="__main__":
    main()
