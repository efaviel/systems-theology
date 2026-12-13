import FCPositive.PairData
import FCPositive.PairKernel
import FCSearch.SixData
import FCSearch.SevenData

namespace FCPositive

open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open Paired

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem locateSix : ∀ A ∈ Six.bases, ∀ y : Fin 9, ∃ i : Fin 198,
    (root i).degree = 6 ∧ (root i).marker = y ∧ (root i).base = A := by
  decide +kernel

private theorem locateSeven : ∀ A ∈ Seven.bases, ∀ y : Fin 9, ∃ i : Fin 198,
    (root i).degree = 7 ∧ (root i).marker = y ∧ (root i).base = A := by
  decide +kernel

private theorem locate {d : ℕ} {A : List ℕ} (y : Fin 9)
    (h : (d = 6 ∧ A ∈ Six.bases) ∨ (d = 7 ∧ A ∈ Seven.bases)) :
    ∃ i : Fin 198, (root i).degree = d ∧ (root i).marker = y ∧ (root i).base = A := by
  rcases h with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · exact locateSix A ha y
  · exact locateSeven A ha y

theorem pairSides_from_checks (good : ∀ i, Genuine (root i))
    (pairs : ∀ i j, checkPair (root i) (root j) = true) (d dy : ℕ) (A B : List ℕ) (y b : Fin 9) (e : Equiv.Perm (Fin 8))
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

#print axioms pairSides_from_checks

end FCPositive
