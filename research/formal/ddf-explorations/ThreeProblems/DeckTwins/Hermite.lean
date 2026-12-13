import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Testing several positions for one color using their frequency limits

Newton's consecutive divided differences give an exact test on feasible color
tuples. The off-target test uses the available copies of each root. On a
constant tuple the result is the product of the remaining nonzero factors.
The total-degree argument for the multivariate coefficient is given in
SeparatingDegree.md.
-/

namespace DeckTwins.Hermite

open Polynomial Finset
open scoped Polynomial

noncomputable def roots (xs : List ℚ) : ℚ[X] := (xs.map (fun z => X-C z)).prod

noncomputable def peel : List ℚ → ℚ[X] → ℚ[X]
  | [], p => p
  | z :: zs, p => peel zs (p /ₘ (X-C z))

noncomputable def coefficient (xs : List ℚ) (last : ℚ) (p : ℚ[X]) : ℚ :=
  (peel xs p).eval last

noncomputable def cutoff (W : Finset ℚ) (v : ℚ) (n : ℕ) (f : ℚ → ℕ) : ℚ[X] :=
  (X-C v)^n * ∏ w ∈ W.erase v, (X-C w)^min (n+1) (f w)

private theorem peel_roots (xs : List ℚ) (p : ℚ[X]) : peel xs (roots xs * p) = p := by
  induction xs generalizing p with
  | nil => simp [peel, roots]
  | cons x xs ih =>
    change peel xs ((((X-C x)*roots xs)*p) /ₘ (X-C x)) = p
    rw [mul_assoc, mul_divByMonic_cancel_left _ (monic_X_sub_C x), ih]

private theorem roots_product (W : Finset ℚ) (xs : List ℚ) (hw : xs.toFinset ⊆ W) :
    roots xs = ∏ w ∈ W, (X-C w)^xs.count w := by
  rw [roots, prod_list_map_count]
  apply prod_subset hw
  intro w _ h
  have hz : w ∉ xs := by simpa using h
  simp [List.count_eq_zero.mpr hz]

private theorem cutoff_product (W : Finset ℚ) (v : ℚ) (n : ℕ) (f : ℚ → ℕ) (hv : v ∈ W) :
    cutoff W v n f = ∏ w ∈ W, (X-C w)^(if w=v then n else min (n+1) (f w)) := by
  rw [← mul_prod_erase W _ hv]
  unfold cutoff
  simp only
  congr 1
  apply prod_congr rfl
  intro w hw
  rw [ite_eq_right (ne_of_mem_erase hw)]

/-- A tuple of length n+1 containing at most n copies of the target is rejected. -/
theorem off_target (W : Finset ℚ) (v last : ℚ) (xs : List ℚ) (f : ℚ → ℕ)
    (hv : v ∈ W) (hw : (xs++[last]).toFinset ⊆ W)
    (stock : ∀ w ∈ W, (xs++[last]).count w ≤ f w)
    (miss : (xs++[last]).count v ≤ xs.length) :
    coefficient xs last (cutoff W v xs.length f) = 0 := by
  have hdiv : roots (xs++[last]) ∣ cutoff W v xs.length f := by
    rw [roots_product W _ hw, cutoff_product _ _ _ _ hv]
    apply prod_dvd_prod_of_dvd
    intro w h
    apply pow_dvd_pow
    by_cases eq : w=v
    · subst w
      simpa using miss
    · rw [ite_eq_right eq]
      apply le_min _ (stock w h)
      simpa using (List.count_le_length (a:=w) (l:=xs++[last]))
  obtain ⟨p,hp⟩ := hdiv
  have hr : roots (xs++[last]) = roots xs * (X-C last) := by simp [roots]
  rw [hp, hr, mul_assoc, coefficient, peel_roots]
  simp

/-- On the constant target tuple, the exact nonzero normalizing factor is known. -/
theorem on_target (W : Finset ℚ) (v : ℚ) (n : ℕ) (f : ℚ → ℕ) :
    coefficient (List.replicate n v) v (cutoff W v n f) =
      ∏ w ∈ W.erase v, (v-w)^min (n+1) (f w) := by
  have hr : roots (List.replicate n v) = (X-C v)^n := by simp [roots, List.prod_replicate]
  rw [cutoff, ← hr, coefficient, peel_roots]
  simp only [eval_prod, eval_pow, eval_sub, eval_X, eval_C]

theorem normalizer_ne_zero (W : Finset ℚ) (v : ℚ) (n : ℕ) (f : ℚ → ℕ) :
    (∏ w ∈ W.erase v, (v-w)^min (n+1) (f w)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hw => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_erase hw).symm)

#print axioms off_target
#print axioms on_target

end DeckTwins.Hermite

