import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four ordered policies with two changes in derivative sign

The positive parameter is x, equivalently the exponential of the tilt.
The strict minor test and the log-score test concern the probability
kernel. The payoff is fixed throughout. This example addresses the
discrete statement of Khalaf et al. (NeurIPS 2025, Appendix B.2, Thm. 4).
-/

namespace FourPolicyTurns

noncomputable section

def weight (i : Fin 4) : ℝ := ![64, 56, 14, 1] i
def reward (i : Fin 4) : ℝ := ![0, 1, 0, 1] i
def total (x : ℝ) := 64 + 56*x + 14*x^2 + x^3
def law (x : ℝ) (i : Fin 4) := weight i * x^i.val / total x
def mean (x : ℝ) := ∑ i : Fin 4, law x i * reward i

theorem weight_pos (i : Fin 4) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

theorem bounded (i : Fin 4) : 0 ≤ reward i ∧ reward i ≤ 1 := by
  fin_cases i <;> norm_num [reward]

theorem total_pos {x : ℝ} (hx : 0 < x) : 0 < total x := by
  unfold total
  positivity

theorem probability {x : ℝ} (hx : 0 < x) :
    (∀ i, 0 < law x i) ∧ (∑ i, law x i) = 1 := by
  refine ⟨fun i => div_pos (mul_pos (weight_pos i) (pow_pos hx _)) (total_pos hx), ?_⟩
  simp only [law, ← Finset.sum_div]
  apply (div_eq_one_iff_eq (total_pos hx).ne').mpr
  norm_num [Fin.sum_univ_four, weight, total]

/-- Every ordered two-by-two minor is strictly positive. -/
theorem strict_tp2 {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    {i j : Fin 4} (hij : i < j) :
    law x i * law y j - law x j * law y i > 0 := by
  have hy := hx.trans hxy
  have lt : i.val < j.val := hij
  have p : x^(j.val-i.val) < y^(j.val-i.val) :=
    pow_lt_pow_left₀ hxy hx.le (Nat.sub_ne_zero_of_lt lt)
  have aux (z : ℝ) : z^j.val = z^i.val * z^(j.val-i.val) := by
    rw [← pow_add, Nat.add_sub_of_le lt.le]
  apply sub_pos.mpr
  simp only [law, div_mul_div_comm]
  apply (div_lt_div_iff_of_pos_right (mul_pos (total_pos hx) (total_pos hy))).mpr
  rw [aux x, aux y]
  have pos := mul_pos (mul_pos (weight_pos i) (weight_pos j))
    (mul_pos (pow_pos hx i.val) (pow_pos hy i.val))
  convert mul_lt_mul_of_pos_left p pos using 1 <;> ring

def slope (x : ℝ) := 56 + 28*x + 3*x^2

theorem total_derivative (x : ℝ) : HasDerivAt total (slope x) x := by
  have h := (((hasDerivAt_const x (64:ℝ)).add ((hasDerivAt_id' x).const_mul 56)).add
    ((hasDerivAt_pow 2 x).const_mul 14)).add (hasDerivAt_pow 3 x)
  convert h using 1
  · rfl
  · norm_num [slope]
    ring

def score (x : ℝ) (i : Fin 4) := (i.val : ℝ)/x - slope x / total x

theorem log_derivative {x : ℝ} (hx : 0 < x) (i : Fin 4) :
    HasDerivAt (fun t => Real.log (law t i)) (score x i) x := by
  have h := (((hasDerivAt_pow i.val x).const_mul (weight i)).div (total_derivative x)
    (total_pos hx).ne').log ((probability hx).1 i).ne'
  have hZ := (total_pos hx).ne'
  have hW := (weight_pos i).ne'
  convert h using 1
  · rfl
  · simp only [score, Pi.div_apply]
    cases hidx : i.val with
    | zero =>
      norm_num
      field_simp
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp

theorem increasing_score {x : ℝ} (hx : 0 < x) {i j : Fin 4} (hij : i < j) :
    deriv (fun t => Real.log (law t i)) x < deriv (fun t => Real.log (law t j)) x := by
  rw [(log_derivative hx i).deriv, (log_derivative hx j).deriv]
  have v : i.val < j.val := hij
  exact sub_lt_sub_right ((div_lt_div_iff_of_pos_right hx).mpr (Nat.cast_lt.mpr v)) _

theorem mean_formula : mean = fun x => (56*x+x^3)/total x := by
  funext x
  norm_num [mean, Fin.sum_univ_four, law, weight, reward]
  ring

theorem mean_derivative {x : ℝ} (hx : 0 < x) :
    deriv mean x = ((56 + 3*x^2)*total x - (56*x+x^3)*slope x)/(total x)^2 := by
  have h := (((hasDerivAt_id' x).const_mul 56).add (hasDerivAt_pow 3 x)).div
    (total_derivative x) (total_pos hx).ne'
  rw [mean_formula]
  convert h.deriv using 1
  norm_num [Pi.add_apply]

/-- The same bounded reward under this kernel has derivative signs +, -, +. -/
theorem three_signs :
    0 < deriv mean 2 ∧ deriv mean 4 < 0 ∧ 0 < deriv mean 8 := by
  rw [mean_derivative (by norm_num : (0:ℝ)<2), mean_derivative (by norm_num : (0:ℝ)<4),
    mean_derivative (by norm_num : (0:ℝ)<8)]
  norm_num [total, slope]

/-- A positive probability family with the two distributional hypotheses
and a bounded nonnegative reward, all for the very same counterexample. -/
theorem counterexample :
    (∀ x : ℝ, 0 < x → (∀ i, 0 < law x i) ∧ (∑ i, law x i) = 1) ∧
    (∀ x y : ℝ, 0 < x → x < y → ∀ i j : Fin 4, i < j →
      law x i * law y j - law x j * law y i > 0) ∧
    (∀ x : ℝ, 0 < x → ∀ i : Fin 4, HasDerivAt (fun t => Real.log (law t i)) (score x i) x) ∧
    (∀ x : ℝ, 0 < x → StrictMono (fun i => deriv (fun t => Real.log (law t i)) x)) ∧
    (∀ i : Fin 4, 0 ≤ reward i ∧ reward i ≤ 1) ∧
    (0 < deriv mean 2 ∧ deriv mean 4 < 0 ∧ 0 < deriv mean 8) :=
  ⟨fun _ hx => probability hx, fun _ _ hx hxy _ _ hij => strict_tp2 hx hxy hij,
   fun _ hx i => log_derivative hx i, fun _ hx _ _ hij => increasing_score hx hij,
   bounded, three_signs⟩

end
end FourPolicyTurns
