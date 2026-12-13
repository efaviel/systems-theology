import FCDeletePair.Least
import FCDeletePair.Restore
import FCDeletePair.Rows

/-! Reduction of a deficient sixteen-block family to two simultaneous eight-point rows. -/

namespace ThreeProblems.FCDeletePair

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment

/-- All callbacks receive the same seven labels in both deletion rows.
The last mark has least degree in the original family and the preceding mark
has least degree among all the other original vertices. -/
theorem no16_of_double (rows : ℕ → List (List Nat)) (upper : Covers 8 12 [])
    (covers : ∀ k, 9 ≤ k → k ≤ 11 → Covers 8 k (rows k))
    (eliminate : ∀ (k l : Nat) (C Y X W : Family (Fin 7)),
      9 ≤ l → l ≤ k → k ≤ 11 →
      (∀ c ∈ C, c.card=4) → (∀ c ∈ Y, c.card=3) →
      (∀ c ∈ X, c.card=3) → (∀ c ∈ W, c.card=2) →
      C.card+Y.card=k → C.card+X.card=l → C.card+Y.card+X.card+W.card=16 →
      (∀ i : Fin 7, 16-l ≤ vertexDegree (pairFamily C Y X W) i.castSucc.castSucc) →
      Covered (restore C Y) (rows k) → Covered (restore C X) (rows l) →
      ¬HasDeficientExtension (pairFamily C Y X W)) : Covers 9 16 [] := by
  intro H uniform size bad
  obtain ⟨e,C,Y,X,W,shape,first,rest⟩ := least_pair_form H
  let F := pairFamily C Y X W
  change rename e H = F at shape
  change vertexDegree F _ ≤ vertexDegree F _ at first
  change ∀ i : Fin 7, vertexDegree F _ ≤ vertexDegree F i.castSucc.castSucc at rest
  have uniformF : FourUniform F := by
    rw [←shape]
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hb
    simpa [Equiv.finsetCongr_apply] using uniform c hc
  have sizeF : F.card=16 := by rw [←shape]; simpa [rename] using size
  have badF : HasDeficientExtension F := shape ▸ deficient_rename e bad
  let k := (restore C Y).card
  let l := (restore C X).card
  have lastDel : deleteVertexFamily (Fin.last 8) F = restore C Y := delete_last_restore _ _
  have prevDel : deleteVertexFamily (Fin.last 7).castSucc F = restore C X := delete_seven_pair _ _ _ _
  have both := paired_deletions rows upper covers F uniformF sizeF badF first rest
  dsimp only at both
  rw [lastDel,prevDel] at both
  obtain ⟨l9,l_le_k,k11,old,coveredK,coveredL⟩ := both
  obtain ⟨uc,uy,ux,uw⟩ := uniform_pieces C Y X W uniformF
  have hsum := sizeF
  simp only [F,pairFamily,restore_card] at hsum
  exact (eliminate k l C Y X W l9 l_le_k k11 uc uy ux uw
    (restore_card C Y).symm (restore_card C X).symm (by omega) old coveredK coveredL badF).elim

#print axioms no16_of_double

end ThreeProblems.FCDeletePair
