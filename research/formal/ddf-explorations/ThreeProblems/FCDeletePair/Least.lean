import FCDeletePair.Pair
import FCNineCover.Seed

/-! Simultaneous normalization of the two least degrees of the original family. -/

namespace ThreeProblems.FCDeletePair

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment
open ThreeProblems.FCNineCover

/-- An arbitrary family on nine points admits a common seven-point labeling for
its two least-degree deletions. Tied degrees may be selected in either order. -/
theorem least_pair_form (H : Family (Fin 9)) :
    ∃ (e : Equiv.Perm (Fin 9)) (C Y X W : Family (Fin 7)),
      rename e H = pairFamily C Y X W ∧
      vertexDegree (pairFamily C Y X W) (Fin.last 8) ≤
        vertexDegree (pairFamily C Y X W) (Fin.last 7).castSucc ∧
      ∀ i : Fin 7, vertexDegree (pairFamily C Y X W) (Fin.last 7).castSucc ≤
        vertexDegree (pairFamily C Y X W) i.castSucc.castSucc := by
  obtain ⟨x,hx⟩ := Finite.exists_min (vertexDegree H)
  obtain ⟨y,hy⟩ := Finite.exists_min (fun i : Fin 8 => vertexDegree H (x.succAbove i))
  let B := deleteVertexFamily x H
  let T := incident x H
  let p := liftLabels y (Equiv.refl _)
  let e := liftLabels x p
  have split (A : Family (Fin 8)) :
      rename p A = restore (deleteVertexFamily y A) (incident y A) := by
    have h := restore_family y (Equiv.refl _) A
    change rename p A = restore (rename (Equiv.refl _) _) (rename (Equiv.refl _) _) at h
    simpa only [rename_refl] using h
  have shape := restore_family x p H
  change rename e H = restore (rename p B) (rename p T) at shape
  rw [split,split] at shape
  refine ⟨e,deleteVertexFamily y B,incident y B,deleteVertexFamily y T,incident y T,shape,?_⟩
  change rename e H = pairFamily _ _ _ _ at shape
  rw [←shape]
  have first : vertexDegree (rename e H) (Fin.last 8) = vertexDegree H x := by
    simpa only [e,liftLabels_point] using degree_at_image e H x
  have second : vertexDegree (rename e H) (Fin.last 7).castSucc = vertexDegree H (x.succAbove y) := by
    simpa only [e,p,liftLabels_other,liftLabels_point] using degree_at_image e H (x.succAbove y)
  rw [first,second]
  refine ⟨hx _,fun i => ?_⟩
  have rest := degree_at_image e H (x.succAbove (y.succAbove i))
  simpa only [e,p,liftLabels_other,Equiv.refl_apply] using (hy (y.succAbove i)).trans_eq rest.symm

end ThreeProblems.FCDeletePair
