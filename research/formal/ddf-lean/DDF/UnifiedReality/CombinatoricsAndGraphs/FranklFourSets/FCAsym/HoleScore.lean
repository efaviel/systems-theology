import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.CubeBoundary
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.SingletonOrdering

/-!
# The quarter criterion for uniform weights

A missing set above a member of a union-closed test can have at most one
immediate predecessor in the test. Thus the number of outgoing singleton
edges is bounded by the number of holes in the upper closure. The cube
boundary profile compares these edges with the complete edge cut.
-/

namespace FCAsym
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem gap_charge {G B U : Family α} (st : StableTest G B)
    (up : ∀ w, w ∈ U ↔ ∃ u ∈ B, u ⊆ w) :
    (∑ x, (singletonLow B x).card) ≤ (U \ B).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun (z : Σ _ : α, Finset α) => insert z.1 z.2)
  · rintro ⟨x,v⟩ h
    obtain ⟨hv,hx,hm⟩ := mem_filter.mp (mem_sigma.mp h).2
    exact mem_sdiff.mpr ⟨(up _).2 ⟨v,hv,subset_insert _ _⟩,hm⟩
  · rintro ⟨x,u⟩ hu ⟨y,v⟩ hv e
    obtain ⟨hub,hxu,hmiss⟩ := mem_filter.mp (mem_sigma.mp hu).2
    obtain ⟨hvb,hyv,_⟩ := mem_filter.mp (mem_sigma.mp hv).2
    change insert x u = insert y v at e
    have he : x = y := by
      by_contra hxy
      have hvx : x ∈ v := (mem_insert.mp (e ▸ mem_insert_self x u)).resolve_left hxy
      have huv : u ∪ v = insert x u := by
        apply Subset.antisymm
        · exact union_subset (subset_insert _ _) (e ▸ subset_insert y v)
        · exact insert_subset (mem_union_right _ hvx) subset_union_left
      exact hmiss (huv ▸ st.1 u hub v hvb)
    subst y
    have euv := congrArg (fun s : Finset α => s.erase x) e
    have : u = v := by simpa [hxu,hyv] using euv
    subst v
    rfl

private theorem score_cut (B : Family α) :
    (∑ x, frequencyRow B x) = (cubeCut univ (fun s => decide (s ∈ B)) : ℤ) -
      2 * ((∑ x, (singletonLow B x).card : ℕ) : ℤ) := by
  let low' (x : α) := (univ : Family α).filter fun s => x ∉ s ∧ s ∈ B ∧ insert x s ∉ B
  have loweq (x : α) : low' x = singletonLow B x := by
    ext s
    simp [low',singletonLow]
    tauto
  have split (x : α) :
      (∑ s : Finset α, if x ∉ s ∧ decide (s ∈ B) ≠ decide (insert x s ∈ B) then 1 else 0) =
        (singletonHigh B x).card + (singletonLow B x).card := by
    rw [← loweq]
    unfold singletonHigh low'
    rw [card_filter,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hx : x ∈ s <;> by_cases hs : s ∈ B <;> by_cases hi : insert x s ∈ B <;>
      simp [hx,hs,hi]
  have cut : cubeCut univ (fun s => decide (s ∈ B)) =
      (∑ x, (singletonHigh B x).card) + ∑ x, (singletonLow B x).card := by
    unfold cubeCut
    simp_rw [powerset_univ,split,sum_add_distrib]
  rw [cut]
  simp_rw [singleton_row,sum_sub_distrib]
  push_cast
  omega

/-- If at most a quarter of the upper closure of a stable test consists of
holes, the uniform frequency score of that test is nonnegative. -/
theorem uniform_test_score {n : ℕ} {G B : Family (Fin n)} (st : StableTest G B)
    {U : Family (Fin n)} (up : ∀ w, w ∈ U ↔ ∃ u ∈ B, u ⊆ w)
    (quarter : 4 * (U \ B).card ≤ U.card) : 0 ≤ ∑ x, frequencyRow B x := by
  classical
  let total := 2^n
  have hB : B ⊆ U := fun w hw => (up w).2 ⟨w,hw,Subset.rfl⟩
  have hU : U.card ≤ total := by simpa [total] using U.card_le_univ
  have hdiff := card_sdiff_of_subset hB
  have gap := gap_charge st up
  have vol : cubeVolume univ (fun s => decide (s ∈ B)) = B.card := by
    simp [cubeVolume]
  have prof := cube_cut_profile (univ : Finset (Fin n)) (fun s => decide (s ∈ B))
  rw [vol,card_univ,Fintype.card_fin] at prof
  change min (4*B.card) (min total (4*(total-B.card))) ≤
    2*cubeCut univ (fun s => decide (s ∈ B)) at prof
  have cutLower : 2 * (∑ x, (singletonLow B x).card) ≤ cubeCut univ (fun s => decide (s ∈ B)) := by
    have := card_le_card hB
    omega
  have cast : (2:ℤ) * ((∑ x, (singletonLow B x).card : ℕ) : ℤ) ≤
      (cubeCut univ (fun s => decide (s ∈ B)) : ℤ) := by exact_mod_cast cutLower
  rw [score_cut]
  omega

end FCAsym
