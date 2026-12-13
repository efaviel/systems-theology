import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic

/-! Finite binomial moments detect whether one component has zero
uniformly adjacent external points. -/
namespace DeckInverse.Moments

open Finset MvPolynomial

private theorem power_sum (g k : ℕ) (v : Fin g → ℕ) :
    (∑ i, v i ^ k) = ∑ j ∈ range (k+1),
      (k.stirlingSecond j * j.factorial) * ∑ i, (v i).choose j := by
  simp_rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (v _) k,
    Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem newton (g j : ℕ) (v : Fin g → ℤ) :
    (j : ℤ) * eval v (esymm (Fin g) ℤ j) =
      (-1:ℤ)^(j+1) * ∑ p ∈ (antidiagonal j).filter (fun p => p.1 < j),
        (-1:ℤ)^p.1 * eval v (esymm (Fin g) ℤ p.1) * ∑ i, v i^p.2 := by
  simpa only [psum, map_mul, map_sum, map_pow, map_one, map_neg, map_natCast,
    eval_X] using congrArg (eval v) (mul_esymm_eq_sum (Fin g) ℤ j)

private theorem top (g : ℕ) (v : Fin g → ℤ) :
    eval v (esymm (Fin g) ℤ g) = ∏ i, v i := by
  have h : (univ : Finset (Fin g)).powersetCard g = {univ} := by
    simpa only [card_univ, Fintype.card_fin] using (univ : Finset (Fin g)).powersetCard_self
  simp [esymm, h]

/-- For a list of g natural numbers the binomial moments through g decide
whether a zero occurs. The two lists may have repeated values. -/
theorem zero_detected (g : ℕ) (x y : Fin g → ℕ)
    (moments : ∀ j ≤ g, (∑ i, (x i).choose j) = ∑ i, (y i).choose j) :
    (∃ i, x i = 0) ↔ (∃ i, y i = 0) := by
  classical
  let X : Fin g → ℤ := fun i => x i
  let Y : Fin g → ℤ := fun i => y i
  have powers (k : ℕ) (hk : k ≤ g) : (∑ i, X i^k) = ∑ i, Y i^k := by
    have hp : (∑ i, x i^k) = ∑ i, y i^k := by
      rw [power_sum g k x, power_sum g k y]
      apply sum_congr rfl
      intro j hj
      rw [moments j (by have := mem_range.mp hj; omega)]
    dsimp [X, Y]
    exact_mod_cast hp
  have symmEq (k : ℕ) (hk : k ≤ g) :
      eval X (esymm (Fin g) ℤ k) = eval Y (esymm (Fin g) ℤ k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k.eq_zero_or_pos with rfl | kp
      · simp
      have nonzero : (k:ℤ) ≠ 0 := by exact_mod_cast kp.ne'
      apply mul_left_cancel₀ nonzero
      rw [newton g k X, newton g k Y]
      congr 1
      apply sum_congr rfl
      intro p hp
      obtain ⟨hd, hl⟩ := mem_filter.mp hp
      have hd' := mem_antidiagonal.mp hd
      rw [ih p.1 hl (by omega), powers p.2 (by omega)]
  have products := symmEq g le_rfl
  rw [top,top] at products
  have zero : (∏ i, X i) = 0 ↔ (∏ i, Y i) = 0 := by rw [products]
  simpa [X,Y,Finset.prod_eq_zero_iff] using zero

end DeckInverse.Moments

#print axioms DeckInverse.Moments.zero_detected

