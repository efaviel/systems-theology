import DDF.UnifiedReality.QuantumAndRelativity.CalibratedParity
import DDF.Reality.GroundingObservations

/-!
# Which state direction can every proper panel miss?

The missing direction of a calibrated Bloch measurement is governed by
the very same parity law as the binary grounding experiments. This file
uses the existing GroundingObservations predicates and the qubit state ball.
-/

set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.HiddenDirection

open Finset
open DDF.Reality.GroundingObservations
open CalibratedParity (inside)
noncomputable section

variable {I : Type} [DecidableEq I]

/-- A coefficient vector is invisible after any one reader is omitted
exactly when it is a multiple of the full parity character. -/
theorem kernel (h : Finset I → ℝ) :
    Matches h (fun _ => 0) ↔ ∀ U, h U = (-1:ℝ)^U.card * h ∅ := by
  simpa only [sub_zero] using matches_iff h (fun _ => 0)

def sign (i : I) (U : Finset I) : ℝ := if i ∈ U then -1 else 1

private theorem sign_unit (i : I) (U : Finset I) : (sign i U)^2 = 1 := by
  unfold sign
  split <;> norm_num

variable [Fintype I]

private theorem sign_sum (i : I) : ∑ U : Finset I, sign i U = 0 := by
  let f (U : Finset I) := if i ∈ U then U.erase i else insert i U
  have inv : Function.Involutive f := by
    intro U
    by_cases h : i ∈ U <;> simp [f,h]
  have rev : (∑ U : Finset I, sign i U) = ∑ U : Finset I, -sign i U := by
    apply Fintype.sum_bijective f inv.bijective
    intro U
    by_cases h : i ∈ U <;> simp [f,sign,h]
  rw [sum_neg_distrib] at rev
  linarith

/-- Alpha, beta and gamma are the three axis responses. -/
def prob (i j : I) (α β γ x y z : ℝ) (U : Finset I) :=
  (1 + sign i U * α * x + sign j U * β * z +
    (-1:ℝ)^U.card * γ * y) / 2^Fintype.card I

/-- Looking along the Y axis recovers the grounding law literally. -/
theorem same_law (i j : I) (α β γ y : ℝ) :
    prob i j α β γ 0 y 0 = parity (γ*y) := by
  ext U
  simp only [prob,parity]
  ring

theorem physical (i j : I) (α β γ x y z : ℝ)
    (hc : α^2 + β^2 + γ^2 ≤ 1) (hs : inside x y z) :
    Law (prob i j α β γ x y z) := by
  constructor
  · intro U
    apply div_nonneg _ (by positivity)
    have h : ((-1:ℝ)^U.card)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h₁ := sq_nonneg (sign i U * α + x)
    have h₂ := sq_nonneg (sign j U * β + z)
    have h₃ := sq_nonneg ((-1:ℝ)^U.card * γ + y)
    rw [add_sq, mul_pow, sign_unit] at h₁ h₂
    rw [add_sq, mul_pow, h] at h₃
    unfold inside at hs
    linarith only [hc,hs,h₁,h₂,h₃]
  · have : Nonempty I := ⟨i⟩
    have h : ∑ U : Finset I, (-1:ℝ)^U.card = 0 := by
      have h' := Finset.sum_powerset_neg_one_pow_card_of_nonempty (univ_nonempty (α := I))
      rw [powerset_univ] at h'
      exact_mod_cast h'
    unfold prob
    rw [← sum_div]
    simp only [sum_add_distrib, ← sum_mul, sign_sum, h]
    simp [nsmul_eq_mul]

/-- All retained joint distributions agree after any one reader is lost,
even if the Y response of the device also changes. -/
theorem all_proper (i j : I) (α β γ δ x y z t : ℝ) :
    Matches (prob i j α β γ x y z) (prob i j α β δ x t z) := by
  rw [matches_iff]
  intro U
  simp only [prob, card_empty, pow_zero]
  ring

/-- The parity mean determines the missing coordinate without a full
histogram. The signs of two individual readers carry the other two. -/
theorem parity_mean (i j : I) (ne : i ≠ j) (α β γ x y z : ℝ) :
    (∑ U : Finset I, (-1:ℝ)^U.card * prob i j α β γ x y z U) = γ*y := by
  have orth (a b : I) (hne : a ≠ b) :
      ∑ U : Finset I, (-1:ℝ)^U.card * sign a U = 0 := by
    let f (U : Finset I) := if b ∈ U then U.erase b else insert b U
    have inv : Function.Involutive f := by
      intro U
      by_cases h : b ∈ U <;> simp [f,h]
    let F := fun U : Finset I => (-1:ℝ)^U.card * sign a U
    have neg (U : Finset I) : F (f U) = -F U := by
      have eq : sign a (f U) = sign a U := by
        by_cases h : b ∈ U <;> simp [sign,f,h,hne]
      unfold F
      rw [eq]
      by_cases h : b ∈ U
      · have hu : U.card = (U.erase b).card + 1 := by
          rw [← card_insert_of_notMem (notMem_erase b U), insert_erase h]
        rw [show f U = U.erase b by simp [f,h], hu, pow_succ]
        ring
      · simp [f,h,card_insert_of_notMem,pow_succ]
    have rev := Fintype.sum_bijective f inv.bijective F (fun U => -F U)
      (fun U => by rw [neg,neg_neg])
    rw [sum_neg_distrib] at rev
    change (∑ U, F U) = 0
    linarith
  have h : ∑ U : Finset I, (-1:ℝ)^U.card = 0 := by
    have : Nonempty I := ⟨i⟩
    have h' := Finset.sum_powerset_neg_one_pow_card_of_nonempty (univ_nonempty (α := I))
    rw [powerset_univ] at h'
    exact_mod_cast h'
  have eq (U : Finset I) :
      (-1:ℝ)^U.card * prob i j α β γ x y z U =
        ((-1:ℝ)^U.card + (-1:ℝ)^U.card * sign i U * (α*x) +
        (-1:ℝ)^U.card * sign j U * (β*z) + γ*y) / 2^Fintype.card I := by
    have sq : ((-1:ℝ)^U.card)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    unfold prob
    rw [← mul_div_assoc]
    apply congrArg (· / (2:ℝ)^Fintype.card I)
    linear_combination γ*y * sq
  simp_rw [eq]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    orth i j ne, orth j i ne.symm, h]
  simp [nsmul_eq_mul]

/-- Four words suffice for exact inversion when all responses are nonzero. -/
theorem injective (i j : I) (ne : i ≠ j) {α β γ : ℝ}
    (ha : α ≠ 0) (hb : β ≠ 0) (hc : γ ≠ 0)
    (x y z u v w : ℝ) (he : prob i j α β γ x y z = prob i j α β γ u v w) :
    x = u ∧ y = v ∧ z = w := by
  have eq (U : Finset I) := (div_left_inj₀ (show (2:ℝ)^Fintype.card I ≠ 0 by positivity)).mp
    (show (_:ℝ) / 2^Fintype.card I = _ / 2^Fintype.card I from congrFun he U)
  have a := eq ∅
  have b := eq {i}
  have c := eq {j}
  have d := eq {i,j}
  simp [sign,ne,ne.symm] at a b c d
  exact ⟨mul_left_cancel₀ ha (by linarith),mul_left_cancel₀ hc (by linarith),
    mul_left_cancel₀ hb (by linarith)⟩

/-- An explicit physical family. No deleted-coordinate distribution
separates the two poles, yet the full distribution identifies every state. -/
theorem hidden_poles (i j : I) (ne : i ≠ j) :
    let f := prob i j (2/3) (2/3) (1/3)
    (∀ x y z, inside x y z → Law (f x y z)) ∧
    Matches (f 0 1 0) (f 0 (-1) 0) ∧ f 0 1 0 ≠ f 0 (-1) 0 ∧
    ∀ x y z u v w, f x y z = f u v w → x = u ∧ y = v ∧ z = w := by
  have h := injective i j ne (by norm_num : (2:ℝ)/3 ≠ 0)
    (by norm_num : (2:ℝ)/3 ≠ 0) (by norm_num : (1:ℝ)/3 ≠ 0)
  refine ⟨fun x y z => physical i j _ _ _ x y z (by norm_num), all_proper i j _ _ _ _ _ _ _ _,
    fun he => ?_, h⟩
  have e := (h _ _ _ _ _ _ he).2.1
  norm_num at e

end
end DDF.UnifiedReality.QuantumAndRelativity.HiddenDirection
