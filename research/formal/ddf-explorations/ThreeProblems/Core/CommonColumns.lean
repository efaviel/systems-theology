import Core.SparseColumns

/-! Common-neighbor counts of all named row subsets determine every
exact incoming-neighborhood multiplicity. -/

namespace ThreeProblems.Core.SparseColumns

open Finset
open scoped Classical BigOperators
noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] [DecidableEq I]
def common (f : V → Finset I) (T : Finset I) := count (fun y => T⊆f y)

private theorem upper_sum (f : V → Finset I) (T : Finset I) :
    common f T = ∑ U ∈ univ.filter (T⊆·), fiber f U := by
  unfold common fiber count
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : T⊆f v <;> simp [h,eq_comm]

/-- Invert the upper-subset counts by descending cardinality. -/
theorem fibers_of_common (f : V → Finset I) (g : W → Finset I)
    (same : ∀ T, common f T=common g T) (T : Finset I) : fiber f T=fiber g T := by
  classical
  suffices ∀ d : ℕ, ∀ T : Finset I, Fintype.card I-T.card=d → fiber f T=fiber g T by
    exact this _ T rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T eq
    let S := univ.filter (fun U : Finset I => T⊆U)
    have mT : T∈S := mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
    have allSum := same T
    rw [upper_sum,upper_sum] at allSum
    change ∑ U ∈ S, fiber f U = ∑ U ∈ S, fiber g U at allSum
    rw [← sum_erase_add _ _ mT, ← sum_erase_add _ (fiber g) mT] at allSum
    apply add_left_cancel (a := ∑ U ∈ S.erase T, fiber f U)
    convert! allSum using 2
    apply Finset.sum_congr rfl
    intro U hU
    obtain ⟨ne,inside⟩ := mem_erase.mp hU
    have inc := (mem_filter.mp inside).2
    have strict := card_lt_card (ssubset_of_subset_of_ne inc ne.symm)
    have bound := Finset.card_le_univ U
    exact ih _ (by omega) U rfl

#print axioms fibers_of_common

end
end ThreeProblems.Core.SparseColumns
