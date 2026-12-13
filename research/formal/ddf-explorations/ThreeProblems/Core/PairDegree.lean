import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! # Four common neighbours for any three selected centres

This is the finite counting step behind the sharp leading coefficient
of the maximum pair degree in a non-FC four-family.
-/

namespace ThreeProblems.PairDegree

open Finset

variable {α β : Type*} [DecidableEq β]

theorem crossed_edges (A : Finset α) (S : Finset β) (N : α → Finset β)
    (eight : S.card ≤ 8) (sub : ∀ x ∈ A, N x ⊆ S)
    (common : ∀ t ∈ S.powersetCard 3, (A.filter fun x => t ⊆ N x).card ≤ 4) :
    (∑ x ∈ A, (N x).card) ≤ 2*A.card+4*S.card.choose 3 := by
  classical
  let R := fun (x : α) (t : Finset β) => t ⊆ N x
  have eq (x) (hx : x ∈ A) :
      (S.powersetCard 3).bipartiteAbove R x = (N x).powersetCard 3 := by
    ext t
    simp only [mem_bipartiteAbove,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (sub x hx),h.2⟩,h.1⟩⟩
  have inc : (∑ x ∈ A, (N x).card.choose 3) ≤ 4*S.card.choose 3 := calc
    _ = ∑ x ∈ A, ((S.powersetCard 3).bipartiteAbove R x).card :=
      sum_congr rfl fun x hx => by rw [eq x hx,card_powersetCard]
    _ = ∑ t ∈ S.powersetCard 3, (A.bipartiteBelow R t).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _ ∈ S.powersetCard 3, 4 := sum_le_sum common
    _ = _ := by simp [Nat.mul_comm]
  have localBound (x) (hx : x ∈ A) : (N x).card ≤ 2+(N x).card.choose 3 := by
    have le := (card_le_card (sub x hx)).trans eight
    generalize (N x).card = k at le ⊢
    interval_cases k <;> decide
  calc
    _ ≤ ∑ x ∈ A, (2+(N x).card.choose 3) := sum_le_sum localBound
    _ ≤ _ := by rw [sum_add_distrib]; simpa [Nat.mul_comm] using Nat.add_le_add_left inc (2*A.card)

theorem eight_centers_error {s t : ℕ} (hs : s ≤ 8) (ht : t ≤ min (s.choose 2) 24) :
    32 + 4*s.choose 3 + t ≤ 2*s+264 := by
  interval_cases s <;> norm_num [Nat.choose] at * <;> omega

#print axioms crossed_edges
#print axioms eight_centers_error

end ThreeProblems.PairDegree
