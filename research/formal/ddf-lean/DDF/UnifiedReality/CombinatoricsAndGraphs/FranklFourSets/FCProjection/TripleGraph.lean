import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.SatelliteOrder

/-! Intersections between distinct triples give the edge multiplicities
of a loopless multigraph on the family. -/
namespace FCProjection.TripleGraph
open Finset

variable {α : Type} [DecidableEq α] {F : Finset (Finset α)}

def val (s t : ↥F) : ℕ := if s = t then 0 else (s.val ∩ t.val).card

@[simp] theorem val_self (s : ↥F) : val s s = 0 := by simp [val]

theorem val_comm (s t : ↥F) : val s t = val t s := by
  by_cases h : s=t <;> simp [val,h,Ne.symm,inter_comm]

theorem val_of_ne {s t : ↥F} (h : s ≠ t) : val s t = (s.val ∩ t.val).card := by
  simp [val,h]

theorem val_le_two (triples : ∀ s ∈ F, s.card=3) (s t : ↥F) : val s t ≤ 2 := by
  by_cases h : s=t
  · simp [h]
  rw [val_of_ne h]
  have ns := triples _ s.property
  have nt := triples _ t.property
  by_contra! bad
  have es : s.val ∩ t.val = s.val := eq_of_subset_of_card_le inter_subset_left (by omega)
  have et : s.val ∩ t.val = t.val := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h (Subtype.ext (es.symm.trans et))

theorem row_add_card (s : ↥F) :
    (∑ t : ↥F, val s t)+s.val.card = ∑ x ∈ s.val, FCAsym.deg F x := by
  calc
    _ = (∑ t : ↥F, val s t) + ∑ t : ↥F, if s=t then s.val.card else 0 := by simp
    _ = ∑ t : ↥F, (s.val ∩ t.val).card := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      by_cases h : s=t <;> simp [val,h]
    _ = ∑ t : ↥F, ∑ x ∈ s.val, if x∈t.val then 1 else 0 := by
      apply sum_congr rfl
      intro t _
      simp
    _ = ∑ x ∈ s.val, ∑ t : ↥F, if x∈t.val then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [sum_coe_sort F (fun t => if x∈t then 1 else 0)]
      simp [FCAsym.deg]

theorem degree_le_three (triples : ∀ s ∈ F, s.card=3)
    (degree : ∀ x, FCAsym.deg F x ≤ 2) (s : ↥F) :
    (∑ t : ↥F, val s t) ≤ 3 := by
  have h := row_add_card s
  have cap := sum_le_sum (s:=s.val) (fun x _ => degree x)
  rw [triples _ s.property] at h
  have cap₃ : (∑ x ∈ s.val, FCAsym.deg F x) ≤ 6 := by simpa [triples _ s.property] using cap
  omega

theorem total_add_card {S : Finset α} (triples : ∀ s ∈ F, s.card=3)
    (sub : ∀ s ∈ F, s ⊆ S) :
    (∑ s : ↥F, ∑ t : ↥F, val s t) + 3*F.card = ∑ x ∈ S, FCAsym.deg F x ^2 := by
  calc
    _ = (∑ s : ↥F, ∑ t : ↥F, val s t) + ∑ s : ↥F, s.val.card := by
      have sized : (∑ s : ↥F, s.val.card) = ∑ _s : ↥F, 3 :=
        sum_congr rfl fun s _ => triples _ s.property
      rw [sized]
      simp [Nat.mul_comm]
    _ = ∑ s : ↥F, ∑ x ∈ s.val, FCAsym.deg F x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun s _ => row_add_card s)
    _ = ∑ s ∈ F, ∑ x ∈ s, FCAsym.deg F x := sum_coe_sort F (fun s => ∑ x ∈ s, FCAsym.deg F x)
    _ = ∑ s ∈ F, ∑ x ∈ S, if x ∈ s then FCAsym.deg F x else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [← sum_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨sub _ hs h,h⟩,And.right⟩
    _ = ∑ x ∈ S, ∑ s ∈ F, if x ∈ s then FCAsym.deg F x else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp [FCAsym.deg,sq]

/-- Every point of multiplicity d contributes d(d-1) to the total
off-diagonal overlap. The half bound requires no multiplicity hypothesis. -/
theorem half_of_sum_le {S : Finset α} (triples : ∀ s ∈ F, s.card=3)
    (sub : ∀ s ∈ F, s ⊆ S) (avg : (∑ s : ↥F, ∑ t : ↥F, val s t) ≤ 2*F.card) :
    2*F.card ≤ S.card := by
  have one (d : ℕ) : 3*d ≤ d^2+2 := by
    obtain _ | _ | d := d <;> (first | decide | nlinarith)
  have all := sum_le_sum (s:=S) (fun x _ => one (FCAsym.deg F x))
  rw [← mul_sum,FCAsym.degree_sum triples sub,sum_add_distrib] at all
  simp only [sum_const,nsmul_eq_mul] at all
  change 3*(F.card*3) ≤ (∑ x ∈ S, FCAsym.deg F x ^2)+S.card*2 at all
  have total := total_add_card triples sub
  omega

end FCProjection.TripleGraph
