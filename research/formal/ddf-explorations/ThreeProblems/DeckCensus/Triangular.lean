import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Triangular interpolation on ordered degree classes

For an upper triangular table on `c` colors, paired polynomial moments
of total degree at most `c - 2` recover all entries above the diagonal.
The support-counting argument applying this to the directed deck is in
`AstraB-verdicts.txt`.
-/

namespace DeckCensus.Triangular

open Finset Polynomial
open scoped BigOperators Polynomial

variable {c : ℕ}

noncomputable def before (t : Fin c → ℚ) (i : Fin c) : ℚ[X] :=
  ∏ h ∈ Iio i, (X - C (t h))

noncomputable def after (t : Fin c → ℚ) (j : Fin c) : ℚ[X] :=
  ∏ h ∈ Ioi j, (X - C (t h))

private theorem degree_bound (t : Fin c → ℚ) {i j : Fin c} (h : i < j) :
    (before t i).natDegree + (after t j).natDegree ≤ c - 2 := by
  have ha : (before t i).natDegree ≤ i.val := by
    exact (Polynomial.natDegree_prod_le (Iio i) (fun h => X - C (t h))).trans
      (by simp [Fin.card_Iio])
  have hb : (after t j).natDegree ≤ c - 1 - j.val := by
    exact (Polynomial.natDegree_prod_le (Ioi j) (fun h => X - C (t h))).trans
      (by simp [Fin.card_Ioi])
  have hij : i.val < j.val := h
  omega

private theorem before_vanishes (t : Fin c → ℚ) {p i : Fin c} (hp : p < i) :
    (before t i).eval (t p) = 0 := by
  simp only [before, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (mem_Iio.mpr hp) (sub_self _)

private theorem after_vanishes (t : Fin c → ℚ) {j q : Fin c} (hq : j < q) :
    (after t j).eval (t q) = 0 := by
  simp only [after, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (mem_Ioi.mpr hq) (sub_self _)

private theorem before_diagonal (t : Fin c → ℚ) (ht : Function.Injective t) (i : Fin c) :
    (before t i).eval (t i) ≠ 0 := by
  simp only [before, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun h hh =>
    sub_ne_zero.mpr (ht.ne (ne_of_gt (mem_Iio.mp hh)))

private theorem after_diagonal (t : Fin c → ℚ) (ht : Function.Injective t) (j : Fin c) :
    (after t j).eval (t j) ≠ 0 := by
  simp only [after, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun h hh =>
    sub_ne_zero.mpr (ht.ne (ne_of_lt (mem_Ioi.mp hh)))

def moment (t : Fin c → ℚ) (A B : ℚ[X]) (E : Fin c → Fin c → ℚ) : ℚ :=
  ∑ p, ∑ q, A.eval (t p) * B.eval (t q) * E p q

theorem recover (t : Fin c → ℚ) (ht : Function.Injective t)
    (E F : Fin c → Fin c → ℚ)
    (hz : ∀ i j, j ≤ i → E i j = F i j)
    (hm : ∀ A B : ℚ[X], A.natDegree + B.natDegree ≤ c - 2 →
      moment t A B E = moment t A B F) : E = F := by
  let D := fun i j => E i j - F i j
  have hD {i j : Fin c} (h : i < j) : moment t (before t i) (after t j) D = 0 := by
    have he := hm (before t i) (after t j) (degree_bound t h)
    simpa only [moment, D, mul_sub, sum_sub_distrib, sub_eq_zero] using he
  suffices hall : ∀ g (i j : Fin c), j.val - i.val = g → D i j = 0 by
    funext i j
    exact sub_eq_zero.mp (hall _ i j rfl)
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro i j hg
    by_cases hij : i < j
    · let a := fun p => (before t i).eval (t p)
      let b := fun q => (after t j).eval (t q)
      have other {p q : Fin c} (hneq : p ≠ i ∨ q ≠ j) :
          a p * b q * D p q = 0 := by
        by_cases hp : p < i
        · simp [a, before_vanishes t hp]
        by_cases hq : j < q
        · simp [b, after_vanishes t hq]
        by_cases hpq : p < q
        · have hpi : i.val ≤ p.val := le_of_not_gt hp
          have hqj : q.val ≤ j.val := le_of_not_gt hq
          have hpq' : p.val < q.val := hpq
          have small : q.val - p.val < g := by
            rcases hneq with h | h
            · have hne : p.val ≠ i.val := fun v => h (Fin.ext v)
              omega
            · have hne : q.val ≠ j.val := fun v => h (Fin.ext v)
              omega
          rw [ih _ small p q rfl, mul_zero]
        · simp [D, hz p q (le_of_not_gt hpq)]
      have hx := hD hij
      change (∑ p, ∑ q, a p * b q * D p q) = 0 at hx
      rw [Finset.sum_eq_single i (fun p _ hp =>
        Finset.sum_eq_zero fun q _ => other (p := p) (q := q) (Or.inl hp)) (by simp),
        Finset.sum_eq_single j (fun q _ hq => other (p := i) (q := q) (Or.inr hq)) (by simp)] at hx
      exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (before_diagonal t ht i) (after_diagonal t ht j))
    · simp [D, hz i j (le_of_not_gt hij)]

end DeckCensus.Triangular
