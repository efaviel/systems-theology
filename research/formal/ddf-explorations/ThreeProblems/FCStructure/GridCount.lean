import FCStructure.ShadowCover
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting the repeated triples allowed by the three-by-three sunflower grid

For one source point, every triple of its available rows can occur at most
twice. Double counting bounds the sum of the row degrees above two. The
private-point credit gives the sharper inequality on each layer.
-/

namespace ThreeProblems.FCStructure.Grid

theorem excess_choose (k : ℕ) : k - 2 ≤ k.choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 2
    · omega
    · have pos := Nat.choose_pos (show 2 ≤ k by omega)
      rw [show k.succ.choose 3 = k.choose 2 + k.choose 3 from Nat.choose_succ_succ k 2]
      omega

variable {T Z X : Type*} [DecidableEq T]

/-- At a fixed source point, charge every degree above two to a triple
of incident source triples seen by no more than two satellites. -/
theorem grid_excess (A : Finset T) (B : Finset Z) (row : Z → Finset T)
    (inside : ∀ z ∈ B, row z ⊆ A)
    (grid : ∀ u ∈ A.powersetCard 3, (B.filter fun z => u ⊆ row z).card ≤ 2) :
    (∑ z ∈ B, ((row z).card - 2)) ≤ 2*A.card.choose 3 := by
  have eq (z) (hz : z ∈ B) :
      (A.powersetCard 3).bipartiteAbove (fun z u => u ⊆ row z) z =
        (row z).powersetCard 3 := by
    ext u
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (inside z hz),h.2⟩,h.1⟩⟩
  calc
    _ ≤ ∑ z ∈ B, (row z).card.choose 3 :=
      Finset.sum_le_sum fun z _ => excess_choose _
    _ = ∑ z ∈ B, ((A.powersetCard 3).bipartiteAbove (fun z u => u ⊆ row z) z).card := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [eq z hz, Finset.card_powersetCard]
    _ = ∑ u ∈ A.powersetCard 3,
        (B.bipartiteBelow (fun z u => u ⊆ row z) u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _u ∈ A.powersetCard 3, 2 := Finset.sum_le_sum grid
    _ = _ := by simp [Nat.mul_comm]

/-- Each private source point saves one incidence in its satellite fiber. -/
theorem fiber_credit (A : Finset X) (degree : X → ℕ) :
    (∑ x ∈ A, degree x) + (A.filter fun x => degree x = 1).card ≤
      2*A.card + ∑ x ∈ A, (degree x - 2) := by
  rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s := A) fun x _ =>
    (show degree x + (if degree x = 1 then 1 else 0) ≤ 2+(degree x-2) by
      split <;> omega)
  simpa [Finset.sum_add_distrib, Nat.mul_comm] using h

/-- Sum private-point credits and grid budgets for a single ordered layer.
Here b records selected triples with no private point in their fiber. -/
theorem layer_credit (A : Finset X) (B : Finset Z) (d : Z → X → ℕ)
    (blocks bad : Z → ℕ) (available : X → ℕ)
    (inc : ∀ z ∈ B, ∑ x ∈ A, d z x = 3*blocks z)
    (privatePoints : ∀ z ∈ B, blocks z ≤ (A.filter fun x => d z x = 1).card + bad z)
    (grid : ∀ x ∈ A, (∑ z ∈ B, (d z x - 2)) ≤ 2*(available x).choose 3) :
    4*(∑ z ∈ B, blocks z) ≤ 2*A.card*B.card + (∑ z ∈ B, bad z) +
      2*(∑ x ∈ A, (available x).choose 3) := by
  have one (z) (hz : z ∈ B) : 4*blocks z ≤ 2*A.card + bad z + ∑ x ∈ A, (d z x - 2) := by
    have credit := fiber_credit A (d z)
    rw [inc z hz] at credit
    have := privatePoints z hz
    omega
  have h := Finset.sum_le_sum one
  have g := Finset.sum_le_sum grid
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum] at h g
  rw [Finset.sum_comm (s := B) (t := A)] at h
  nlinarith

#print axioms grid_excess
#print axioms layer_credit

end ThreeProblems.FCStructure.Grid
