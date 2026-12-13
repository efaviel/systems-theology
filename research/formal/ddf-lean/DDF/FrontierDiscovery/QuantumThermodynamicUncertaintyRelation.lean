import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-!
# Optimal entropy cost of a finite-time current

A path and its time reverse are outcomes of the same experiment. The path mass
is positive on the finite reversal-invariant support. No transition rates or
independence assumptions enter. Entropy is measured in nats.

For squared mean divided by second moment equal to `r²`, the minimum entropy
production is `r * (log (1 + r) - log (1 - r))`. The proof keeps all the
positive terms of the logarithmic series. Its first term gives the linear
second-moment inequality. A single biased step attains the full envelope.
-/

namespace DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation

noncomputable section
open Finset Filter
open scoped Topology

/-- The dissipation of a binary step of signed bias `x`, for `|x| < 1`. -/
def binaryCost (x : ℝ) : ℝ := x * (Real.log (1 + x) - Real.log (1 - x))

private def term (s : ℝ) (n : ℕ) : ℝ := 2 / (2 * (n : ℝ) + 1) * s ^ (n + 1)

private theorem term_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ term s n := by
  unfold term
  positivity

private theorem cost_series {x : ℝ} (hx : |x| < 1) :
    HasSum (term (x ^ 2)) (binaryCost x) := by
  apply ((Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left x).congr_fun
  intro n
  unfold term
  rw [pow_succ (n := 2 * n), pow_succ (n := n), ← pow_mul]
  ring

private theorem sq_lt_one {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1 + x by linarith)]

theorem twice_sq_le_binaryCost {x : ℝ} (hx : |x| < 1) : 2 * x ^ 2 ≤ binaryCost x := by
  simpa [term] using le_hasSum (cost_series hx) 0 (fun n _ ↦ term_nonneg (sq_nonneg x) n)

theorem twice_sq_lt_binaryCost {x : ℝ} (hx : |x| < 1) (hn : x ≠ 0) :
    2 * x ^ 2 < binaryCost x := by
  have hp : 0 < term (x ^ 2) 1 := by
    unfold term
    positivity
  simpa [term] using lt_hasSum (cost_series hx) 0
    (fun n _ ↦ term_nonneg (sq_nonneg x) n) 1 (by decide) hp

private theorem abs_bias_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(a - b) / (a + b)| < 1 := by
  have hab := add_pos ha hb
  rw [abs_lt, lt_div_iff₀ hab, div_lt_iff₀ hab]
  constructor <;> linarith

private theorem log_odds_of_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (1 + (a - b) / (a + b)) - Real.log (1 - (a - b) / (a + b)) =
      Real.log (a / b) := by
  have hab := (add_pos ha hb).ne'
  have hp : 1 + (a - b) / (a + b) = (2 * a) / (a + b) := by field_simp; ring
  have hm : 1 - (a - b) / (a + b) = (2 * b) / (a + b) := by field_simp; ring
  rw [hp, hm, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The logarithmic-mean inequality, including the diagonal. -/
theorem logarithmic_mean_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) ^ 2 / (a + b) ≤ (1 / 2 : ℝ) * (a - b) * Real.log (a / b) := by
  have h := twice_sq_le_binaryCost (abs_bias_lt_one ha hb)
  rw [binaryCost, log_odds_of_pair ha hb] at h
  have hab := add_pos ha hb
  field_simp [hab.ne'] at h ⊢
  nlinarith

/-- Only equal masses attain the logarithmic-mean inequality. -/
theorem logarithmic_mean_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) ^ 2 / (a + b) = (1 / 2 : ℝ) * (a - b) * Real.log (a / b) ↔ a = b := by
  constructor
  · intro he
    by_contra hne
    have h := twice_sq_lt_binaryCost (abs_bias_lt_one ha hb)
      (div_ne_zero (sub_ne_zero.mpr hne) (add_pos ha hb).ne')
    rw [binaryCost, log_odds_of_pair ha hb] at h
    have hab := add_pos ha hb
    field_simp [hab.ne'] at h he
    nlinarith
  · rintro rfl
    simp

/-- A fluctuation-symmetric experiment on its finite path support. -/
structure PathLaw (Ω : Type*) [Fintype Ω] where
  reverse : Ω ≃ Ω
  involutive : Function.Involutive reverse
  mass : Ω → ℝ
  positive : ∀ ω, 0 < mass ω
  normalized : ∑ ω, mass ω = 1

variable {Ω : Type*} [Fintype Ω]

/-- Finite relative entropy in nats, used on common positive support. -/
def relativeEntropy (p q : Ω → ℝ) : ℝ := ∑ ω, p ω * Real.log (p ω / q ω)

namespace PathLaw

variable (P : PathLaw Ω)

/-- Reverse law expressed in the coordinates of the forward trajectories. -/
def reversedMass (ω : Ω) : ℝ := P.mass (P.reverse ω)

def sigma (ω : Ω) : ℝ := Real.log (P.mass ω / P.reversedMass ω)

def mean (J : Ω → ℝ) : ℝ := ∑ ω, P.mass ω * J ω

def entropy : ℝ := P.mean P.sigma

def second (J : Ω → ℝ) : ℝ := P.mean (fun ω ↦ J ω ^ 2)

def variance (J : Ω → ℝ) : ℝ := P.mean (fun ω ↦ (J ω - P.mean J) ^ 2)

def OddCurrent (J : Ω → ℝ) : Prop := ∀ ω, J (P.reverse ω) = -J ω

theorem reversed_normalized : ∑ ω, P.reversedMass ω = 1 :=
  (P.reverse.sum_comp P.mass).trans P.normalized

theorem entropy_eq_KL : P.entropy = relativeEntropy P.mass P.reversedMass := by
  unfold entropy mean sigma relativeEntropy
  rfl

theorem sigma_reverse (ω : Ω) : P.sigma (P.reverse ω) = -P.sigma ω := by
  simp only [sigma, reversedMass, P.involutive ω,
    Real.log_div (P.positive _).ne' (P.positive _).ne']
  ring

/-- Integral fluctuation relation for the same entropy used in the bound. -/
theorem mean_exp_neg_sigma : P.mean (fun ω ↦ Real.exp (-P.sigma ω)) = 1 := by
  unfold mean
  calc
    _ = ∑ ω, P.reversedMass ω := by
      apply sum_congr rfl
      intro ω _
      change P.mass ω * Real.exp (-P.sigma ω) = P.reversedMass ω
      unfold sigma reversedMass
      rw [Real.exp_neg, Real.exp_log (div_pos (P.positive _) (P.positive _))]
      field_simp [(P.positive ω).ne']
    _ = 1 := P.reversed_normalized

theorem variance_eq (J : Ω → ℝ) : P.variance J = P.second J - P.mean J ^ 2 := by
  have h (ω : Ω) : P.mass ω * (J ω - P.mean J) ^ 2 =
      P.mass ω * J ω ^ 2 - 2 * P.mean J * (P.mass ω * J ω) + P.mean J ^ 2 * P.mass ω := by
    ring
  change (∑ ω, P.mass ω * (J ω - P.mean J) ^ 2) = _
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, P.normalized, mul_one]
  change P.second J - 2 * P.mean J * P.mean J + P.mean J ^ 2 = _
  ring

/-- The symmetric mixture of forward and reversed trajectory weights. -/
def weight (ω : Ω) : ℝ := (P.mass ω + P.reversedMass ω) / 2

/-- Signed probability imbalance on a reversal orbit. -/
def bias (ω : Ω) : ℝ := (P.mass ω - P.reversedMass ω) / (P.mass ω + P.reversedMass ω)

theorem weight_pos (ω : Ω) : 0 < P.weight ω :=
  div_pos (add_pos (P.positive _) (P.positive _)) (by norm_num)

theorem weight_sum : ∑ ω, P.weight ω = 1 := by
  simp only [weight, ← sum_div, sum_add_distrib, P.normalized, P.reversed_normalized]
  norm_num

theorem abs_bias_lt (ω : Ω) : |P.bias ω| < 1 := abs_bias_lt_one (P.positive _) (P.positive _)

theorem weight_mul_bias (ω : Ω) :
    P.weight ω * P.bias ω = (P.mass ω - P.reversedMass ω) / 2 := by
  unfold weight bias reversedMass
  field_simp [(add_pos (P.positive ω) (P.positive (P.reverse ω))).ne']

private theorem pair_average (f : Ω → ℝ) :
    ∑ ω, (f ω + f (P.reverse ω)) / 2 = ∑ ω, f ω := by
  rw [← sum_div, sum_add_distrib, P.reverse.sum_comp f]
  ring

theorem mean_as_bias {J : Ω → ℝ} (hJ : P.OddCurrent J) :
    P.mean J = ∑ ω, P.weight ω * P.bias ω * J ω := by
  rw [mean, ← P.pair_average (fun ω ↦ P.mass ω * J ω)]
  apply sum_congr rfl
  intro ω _
  rw [hJ, P.weight_mul_bias, reversedMass]
  ring

theorem second_as_even {J : Ω → ℝ} (hJ : P.OddCurrent J) :
    P.second J = ∑ ω, P.weight ω * J ω ^ 2 := by
  rw [second, mean, ← P.pair_average (fun ω ↦ P.mass ω * J ω ^ 2)]
  apply sum_congr rfl
  intro ω _
  rw [hJ, weight, reversedMass]
  ring

theorem entropy_as_cost : P.entropy = ∑ ω, P.weight ω * binaryCost (P.bias ω) := by
  rw [entropy, mean, ← P.pair_average (fun ω ↦ P.mass ω * P.sigma ω)]
  apply sum_congr rfl
  intro ω _
  rw [P.sigma_reverse, binaryCost, ← mul_assoc, P.weight_mul_bias]
  unfold bias sigma reversedMass
  rw [log_odds_of_pair (P.positive ω) (P.positive (P.reverse ω))]
  ring

/-- Triangular discrimination divided by two. -/
def imbalance : ℝ := ∑ ω, P.weight ω * P.bias ω ^ 2

theorem imbalance_lt_one : P.imbalance < 1 := by
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra! h
    have hsum := P.normalized
    rw [h] at hsum
    simp at hsum
  rw [← P.weight_sum]
  apply sum_lt_sum_of_nonempty hne
  intro ω _
  exact (mul_lt_mul_of_pos_left (sq_lt_one (P.abs_bias_lt ω)) (P.weight_pos ω)).trans_eq
    (mul_one _)

/-- Cauchy-Schwarz uses only reversal oddness, before any entropy estimate. -/
theorem current_cauchy {J : Ω → ℝ} (hJ : P.OddCurrent J) :
    P.mean J ^ 2 ≤ P.imbalance * P.second J := by
  rw [P.mean_as_bias hJ, P.second_as_even hJ, imbalance]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro ω _
    exact mul_nonneg (P.weight_pos ω).le (sq_nonneg _)
  · intro ω _
    exact mul_nonneg (P.weight_pos ω).le (sq_nonneg _)
  · intro ω _
    exact le_of_eq (by ring)

private def moment (n : ℕ) : ℝ := ∑ ω, P.weight ω * (P.bias ω ^ 2) ^ (n + 1)

private def meanTerm (n : ℕ) : ℝ := ∑ ω, P.weight ω * term (P.bias ω ^ 2) n

private theorem meanTerm_eq (n : ℕ) : P.meanTerm n = 2 / (2 * (n : ℝ) + 1) * P.moment n := by
  unfold meanTerm moment term
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  ring

private theorem entropy_series : HasSum P.meanTerm P.entropy := by
  rw [P.entropy_as_cost]
  exact hasSum_sum fun ω _ ↦ (cost_series (P.abs_bias_lt ω)).mul_left (P.weight ω)

/-- Every even moment of the local imbalance supplies a positive term in the cost. -/
private theorem term_le_meanTerm {r : ℝ} (h : r ^ 2 ≤ P.imbalance) (n : ℕ) :
    term (r ^ 2) n ≤ P.meanTerm n := by
  have hj := (convexOn_pow (𝕜 := ℝ) (n + 1)).map_sum_le
    (p := fun ω ↦ P.bias ω ^ 2) (fun ω _ ↦ (P.weight_pos ω).le) P.weight_sum
    (fun ω _ ↦ sq_nonneg (P.bias ω))
  simp only [smul_eq_mul] at hj
  have hm := (pow_le_pow_left₀ (sq_nonneg r) h (n + 1)).trans hj
  rw [P.meanTerm_eq]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

private theorem cost_of_sq_le_imbalance {r : ℝ} (hr : |r| < 1) (h : r ^ 2 ≤ P.imbalance) :
    binaryCost r ≤ P.entropy :=
  hasSum_le (P.term_le_meanTerm h) (cost_series hr) P.entropy_series

private theorem cost_eq_iff {r : ℝ} (hr : |r| < 1) (h : r ^ 2 ≤ P.imbalance) :
    binaryCost r = P.entropy ↔ ∀ ω, P.bias ω ^ 2 = r ^ 2 := by
  constructor
  · intro he
    have moments (n : ℕ) : (r ^ 2) ^ (n + 1) = P.moment n := by
      have ht := (P.term_le_meanTerm h n).eq_of_not_lt fun hlt ↦
        (hasSum_lt (P.term_le_meanTerm h) hlt (cost_series hr) P.entropy_series).ne he
      rw [P.meanTerm_eq, term] at ht
      exact mul_left_cancel₀ (by positivity : (2 / (2 * (n : ℝ) + 1)) ≠ 0) ht
    have hfirst : r ^ 2 = P.imbalance := by simpa [moment, imbalance] using moments 0
    have hsecond : P.imbalance ^ 2 = ∑ ω, P.weight ω * (P.bias ω ^ 2) ^ 2 := by
      simpa only [hfirst, moment] using moments 1
    have hj := (strictConvexOn_pow (n := 2) le_rfl).map_sum_eq_iff'
      (p := fun ω ↦ P.bias ω ^ 2) (fun ω _ ↦ (P.weight_pos ω).le) P.weight_sum
      (fun ω _ ↦ sq_nonneg (P.bias ω))
    simp only [smul_eq_mul] at hj
    intro ω
    exact ((hj.mp hsecond) ω (mem_univ _) (P.weight_pos ω).ne').trans hfirst.symm
  · intro he
    apply (cost_series hr).unique
    apply P.entropy_series.congr_fun
    intro n
    unfold meanTerm
    simp only [he, ← sum_mul, P.weight_sum, one_mul]

theorem second_nonneg (J : Ω → ℝ) : 0 ≤ P.second J :=
  sum_nonneg fun ω _ ↦ mul_nonneg (P.positive ω).le (sq_nonneg _)

theorem second_pos_of_mean_ne_zero {J : Ω → ℝ} (hJ : P.OddCurrent J) (hm : P.mean J ≠ 0) :
    0 < P.second J := by
  by_contra! hz
  have hc := P.current_cauchy hJ
  rw [le_antisymm hz (P.second_nonneg J), mul_zero] at hc
  exact (sq_pos_of_ne_zero hm).not_ge hc

/-- Positive second moment forces relative squared signal strictly below one. -/
theorem signal_lt_one {J : Ω → ℝ} (hJ : P.OddCurrent J) (h₂ : 0 < P.second J) :
    P.mean J ^ 2 / P.second J < 1 := by
  apply (div_lt_iff₀ h₂).mpr
  exact (P.current_cauchy hJ).trans_lt (mul_lt_mul_of_pos_right P.imbalance_lt_one h₂)

/-- Sharp finite-time entropy floor in terms of the observable alone. -/
theorem sharp_finite_time_TUR {J : Ω → ℝ} (hJ : P.OddCurrent J) (h₂ : 0 < P.second J) :
    binaryCost (Real.sqrt (P.mean J ^ 2 / P.second J)) ≤ P.entropy := by
  have hs := div_nonneg (sq_nonneg (P.mean J)) h₂.le
  apply P.cost_of_sq_le_imbalance
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    simpa using P.signal_lt_one hJ h₂
  · rw [Real.sq_sqrt hs]
    exact (div_le_iff₀ h₂).mpr (P.current_cauchy hJ)

/-- Equality forces the squared local bias on every trajectory to equal the
observed squared signal. This includes both current alignment and equality
in the entropy estimate. -/
theorem sharp_finite_time_TUR_eq_iff {J : Ω → ℝ} (hJ : P.OddCurrent J) (h₂ : 0 < P.second J) :
    binaryCost (Real.sqrt (P.mean J ^ 2 / P.second J)) = P.entropy ↔
      ∀ ω, P.bias ω ^ 2 = P.mean J ^ 2 / P.second J := by
  let s := P.mean J ^ 2 / P.second J
  have hs : 0 ≤ s := div_nonneg (sq_nonneg _) h₂.le
  have hr : |Real.sqrt s| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    simpa using P.signal_lt_one hJ h₂
  have hc : (Real.sqrt s) ^ 2 ≤ P.imbalance := by
    rw [Real.sq_sqrt hs]
    exact (div_le_iff₀ h₂).mpr (P.current_cauchy hJ)
  simpa only [Real.sq_sqrt hs] using P.cost_eq_iff hr hc

/-- Linear finite-time consequence, valid even for a zero observable. -/
theorem symmetric_current_TUR {J : Ω → ℝ} (hJ : P.OddCurrent J) :
    2 * P.mean J ^ 2 ≤ P.entropy * P.second J := by
  have h : 2 * P.imbalance ≤ P.entropy := by
    rw [imbalance, mul_sum, P.entropy_as_cost]
    apply sum_le_sum
    intro ω _
    simpa only [mul_left_comm] using
      mul_le_mul_of_nonneg_left (twice_sq_le_binaryCost (P.abs_bias_lt ω)) (P.weight_pos ω).le
  calc
    _ ≤ 2 * (P.imbalance * P.second J) := by linarith [P.current_cauchy hJ]
    _ = 2 * P.imbalance * P.second J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (P.second_nonneg J)

/-- Lower bound at a prescribed signal threshold, including observables
whose squared signal exceeds the threshold. -/
theorem entropy_floor_at_signal {J : Ω → ℝ} (hJ : P.OddCurrent J) (h₂ : 0 < P.second J)
    {r : ℝ} (hr : |r| < 1) (hs : r ^ 2 * P.second J ≤ P.mean J ^ 2) :
    binaryCost r ≤ P.entropy :=
  P.cost_of_sq_le_imbalance hr
    ((mul_le_mul_iff_left₀ h₂).mp (hs.trans (P.current_cauchy hJ)))

/-- Entropy required for relative standard deviation at most `ε`. -/
theorem relative_error_floor {J : Ω → ℝ} (hJ : P.OddCurrent J) {ε : ℝ} (hε : 0 < ε)
    (hm : P.mean J ≠ 0) (hv : P.variance J ≤ ε ^ 2 * P.mean J ^ 2) :
    binaryCost (1 / Real.sqrt (1 + ε ^ 2)) ≤ P.entropy := by
  have hpos : 0 < 1 + ε ^ 2 := by positivity
  have hroot : 1 < Real.sqrt (1 + ε ^ 2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [sq_pos_of_pos hε]
  apply P.entropy_floor_at_signal hJ (P.second_pos_of_mean_ne_zero hJ hm)
  · rw [abs_of_pos (by positivity), div_lt_iff₀ (Real.sqrt_pos.2 hpos), one_mul]
    exact hroot
  · rw [div_pow, one_pow, Real.sq_sqrt hpos.le, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    rw [P.variance_eq] at hv
    linarith

end PathLaw

private theorem log_ratio_le_cost {r : ℝ} (hr : |r| < 1) :
    Real.log (1 + r ^ 2) - Real.log (1 - r ^ 2) ≤ binaryCost r := by
  let s := r ^ 2
  have hs : 0 ≤ s := sq_nonneg r
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |s| < 1 by rw [abs_of_nonneg hs]; exact sq_lt_one hr)
  have hlog : Real.log (1 + s) ≤ s := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + s by positivity)]
  calc
    _ ≤ -Real.log (1 - s) + s := by linarith
    _ ≤ binaryCost r := by
      apply hasSum_le _ (h.add (hasSum_ite_eq (0 : ℕ) s)) (cost_series hr)
      intro n
      by_cases hn : n = 0
      · subst n
        simp [term, s, two_mul]
      · simp only [ite_eq_right hn, add_zero]
        change s ^ (n + 1) / ((n : ℝ) + 1) ≤ 2 / (2 * (n : ℝ) + 1) * s ^ (n + 1)
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs _)
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- Explicit variance bound obtained by summing a logarithmic minorant. -/
theorem exponential_variance_TUR (P : PathLaw Ω) {J : Ω → ℝ} (hJ : P.OddCurrent J)
    (hm : P.mean J ≠ 0) :
    2 / (Real.exp P.entropy - 1) ≤ P.variance J / P.mean J ^ 2 := by
  have hm₂ := sq_pos_of_ne_zero hm
  have h₂ := P.second_pos_of_mean_ne_zero hJ hm
  let s := P.mean J ^ 2 / P.second J
  have hs : 0 < s := div_pos hm₂ h₂
  have hu : s < 1 := P.signal_lt_one hJ h₂
  have hr : |Real.sqrt s| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    simpa using hu
  have hlog := (log_ratio_le_cost hr).trans (P.sharp_finite_time_TUR hJ h₂)
  rw [Real.sq_sqrt hs.le] at hlog
  have hex := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (sub_pos.mpr hu)] at hex
  have hmul := (div_le_iff₀ (sub_pos.mpr hu)).mp hex
  have he := Real.exp_pos P.entropy
  have he1 : 0 < Real.exp P.entropy - 1 := by nlinarith [mul_pos he hs]
  rw [P.variance_eq, div_le_div_iff₀ he1 hm₂]
  have hs' : s * P.second J = P.mean J ^ 2 := div_mul_cancel₀ _ h₂.ne'
  nlinarith [mul_le_mul_of_nonneg_right hmul h₂.le,
    congrArg (Real.exp P.entropy * ·) hs']

/-- Two protocols with potentially different path spaces and driving. The
bijection identifies a forward path with its physical backward counterpart. -/
structure ProtocolPair (Ω Γ : Type*) [Fintype Ω] [Fintype Γ] where
  reverse : Ω ≃ Γ
  forward : Ω → ℝ
  backward : Γ → ℝ
  forward_pos : ∀ ω, 0 < forward ω
  backward_pos : ∀ γ, 0 < backward γ
  forward_sum : ∑ ω, forward ω = 1
  backward_sum : ∑ γ, backward γ = 1

namespace ProtocolPair

variable {Γ : Type*} [Fintype Γ] (D : ProtocolPair Ω Γ)

private def flip : Ω ⊕ Γ → Ω ⊕ Γ := Sum.elim (Sum.inr ∘ D.reverse) (Sum.inl ∘ D.reverse.symm)

private theorem flip_twice : Function.Involutive D.flip := by
  rintro (ω | γ) <;> simp [flip]

/-- Toss a fair coin to choose the protocol, retaining its label in the path. -/
def mixture : PathLaw (Ω ⊕ Γ) where
  reverse := D.flip_twice.toPerm
  involutive := D.flip_twice
  mass := Sum.elim (fun ω ↦ D.forward ω / 2) (fun γ ↦ D.backward γ / 2)
  positive := by
    rintro (ω | γ)
    · exact div_pos (D.forward_pos ω) (by norm_num)
    · exact div_pos (D.backward_pos γ) (by norm_num)
  normalized := by
    rw [Fintype.sum_sumElim, ← sum_div, ← sum_div, D.forward_sum, D.backward_sum]
    norm_num

/-- The forward and backward pathwise entropies on matched trajectories. -/
theorem mixture_sigma (ω : Ω) :
    D.mixture.sigma (.inl ω) = Real.log (D.forward ω / D.backward (D.reverse ω)) ∧
    D.mixture.sigma (.inr (D.reverse ω)) = -Real.log (D.forward ω / D.backward (D.reverse ω)) := by
  have hf : D.mixture.sigma (.inl ω) = Real.log (D.forward ω / D.backward (D.reverse ω)) := by
    change Real.log ((D.forward ω / 2) / (D.backward (D.reverse ω) / 2)) = _
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact ⟨hf, (D.mixture.sigma_reverse (.inl ω)).trans (congrArg Neg.neg hf)⟩

/-- Average over the two protocols with their actual sampling probabilities. -/
def average (f : Ω → ℝ) (g : Γ → ℝ) : ℝ :=
  ((∑ ω, D.forward ω * f ω) + ∑ γ, D.backward γ * g γ) / 2

theorem mixture_mean (f : Ω ⊕ Γ → ℝ) :
    D.mixture.mean f = D.average (fun ω ↦ f (.inl ω)) (fun γ ↦ f (.inr γ)) := by
  rw [PathLaw.mean, Fintype.sum_sum_type]
  change (∑ ω, D.forward ω / 2 * _) + (∑ γ, D.backward γ / 2 * _) = _
  simp only [average, div_mul_eq_mul_div, ← sum_div, add_div]

theorem mixture_entropy :
    D.mixture.entropy = (relativeEntropy D.forward (D.backward ∘ D.reverse) +
      relativeEntropy D.backward (D.forward ∘ D.reverse.symm)) / 2 := by
  rw [PathLaw.entropy, D.mixture_mean]
  unfold average relativeEntropy
  congr 2
  · exact sum_congr rfl fun ω _ ↦ congrArg (D.forward ω * ·) (D.mixture_sigma ω).1
  · apply sum_congr rfl
    intro γ _
    change D.backward γ * Real.log ((D.backward γ / 2) / (D.forward (D.reverse.symm γ) / 2)) = _
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl

/-- Distinct protocols constrain the symmetrized mean current at the cost of
the mean of their two directed relative entropies. -/
theorem two_protocol_TUR (J : Ω → ℝ) (K : Γ → ℝ) (h : ∀ ω, K (D.reverse ω) = -J ω)
    (h₂ : 0 < D.average (fun ω ↦ J ω ^ 2) (fun γ ↦ K γ ^ 2)) :
    binaryCost (Real.sqrt (D.average J K ^ 2 /
      D.average (fun ω ↦ J ω ^ 2) (fun γ ↦ K γ ^ 2))) ≤
      (relativeEntropy D.forward (D.backward ∘ D.reverse) +
       relativeEntropy D.backward (D.forward ∘ D.reverse.symm)) / 2 := by
  let current := Sum.elim J K
  have hodd : D.mixture.OddCurrent current := by
    rintro (ω | γ)
    · exact h ω
    · change J (D.reverse.symm γ) = -K γ
      simpa using congrArg Neg.neg (h (D.reverse.symm γ)) |>.symm
  have hm : D.mixture.mean current = D.average J K := D.mixture_mean current
  have hsecond : D.mixture.second current =
      D.average (fun ω ↦ J ω ^ 2) (fun γ ↦ K γ ^ 2) := D.mixture_mean (fun z ↦ current z ^ 2)
  have ht := D.mixture.sharp_finite_time_TUR hodd (hsecond.trans_gt h₂)
  rwa [hm, hsecond, D.mixture_entropy] at ht

end ProtocolPair

/-- Reversing the two possible displacements of one random-walk step. -/
def walk (x : ℝ) (hx : |x| < 1) : PathLaw Bool where
  reverse := Equiv.boolNot
  involutive := by intro b; cases b <;> rfl
  mass b := if b then (1 + x) / 2 else (1 - x) / 2
  positive b := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  normalized := by simp; ring

def step (b : Bool) : ℝ := if b then 1 else -1

theorem step_odd {x : ℝ} (hx : |x| < 1) : (walk x hx).OddCurrent step := by
  intro b
  cases b <;> norm_num [step, walk, Equiv.boolNot]

theorem walk_mean {x : ℝ} (hx : |x| < 1) : (walk x hx).mean step = x := by
  simp [PathLaw.mean, walk, step]
  ring

theorem walk_second {x : ℝ} (hx : |x| < 1) : (walk x hx).second step = 1 := by
  simp [PathLaw.second, PathLaw.mean, walk, step]
  ring

theorem walk_variance {x : ℝ} (hx : |x| < 1) : (walk x hx).variance step = 1 - x ^ 2 := by
  rw [PathLaw.variance_eq, walk_mean, walk_second]

theorem walk_entropy {x : ℝ} (hx : |x| < 1) : (walk x hx).entropy = binaryCost x := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  rw [PathLaw.entropy, PathLaw.mean, Fintype.sum_bool]
  dsimp [PathLaw.sigma, PathLaw.reversedMass, walk, Equiv.boolNot, binaryCost]
  simp only [Real.log_div (div_pos hp (by norm_num : (0 : ℝ) < 2)).ne'
      (div_pos hm (by norm_num : (0 : ℝ) < 2)).ne',
    Real.log_div (div_pos hm (by norm_num : (0 : ℝ) < 2)).ne'
      (div_pos hp (by norm_num : (0 : ℝ) < 2)).ne',
    Real.log_div hp.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hm.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The binary step attains the sharp observable bound for either orientation. -/
theorem walk_attains_sharp_TUR {x : ℝ} (hx : |x| < 1) :
    binaryCost (Real.sqrt ((walk x hx).mean step ^ 2 / (walk x hx).second step)) =
      (walk x hx).entropy := by
  rw [walk_mean, walk_second, div_one, Real.sqrt_sq_eq_abs, walk_entropy]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp only [binaryCost, ← sub_eq_add_neg, sub_neg_eq_add]
    ring

/-- The cost is a minimum over all finite experiments at prescribed squared
signal. The forward implication tests a proposed floor on a single step. -/
theorem universal_floor_iff {r c : ℝ} (hr : |r| < 1) :
    (∀ (A : Type) [Fintype A] (P : PathLaw A) (J : A → ℝ), P.OddCurrent J →
      0 < P.second J → r ^ 2 * P.second J ≤ P.mean J ^ 2 → c ≤ P.entropy) ↔
      c ≤ binaryCost r := by
  constructor
  · intro h
    have hb := h Bool (walk r hr) step (step_odd hr) (by rw [walk_second]; norm_num)
      (by rw [walk_second, walk_mean, mul_one])
    rwa [walk_entropy] at hb
  · intro h A _ P J hJ h₂ hs
    exact h.trans (P.entropy_floor_at_signal hJ h₂ hr hs)

private theorem binaryCost_lt_geometric {x : ℝ} (hx : |x| < 1) (hn : x ≠ 0) :
    binaryCost x < 2 * x ^ 2 / (1 - x ^ 2) := by
  let s := x ^ 2
  have hs : 0 < s := sq_pos_of_ne_zero hn
  have hg := (hasSum_geometric_of_lt_one hs.le (sq_lt_one hx)).mul_left (2 * s)
  change binaryCost x < 2 * s / (1 - s)
  rw [div_eq_mul_inv]
  apply hasSum_lt (i := 1) _ _ (cost_series hx) hg
  · intro n
    change 2 / (2 * (n : ℝ) + 1) * s ^ (n + 1) ≤ 2 * s * s ^ n
    rw [pow_succ']
    calc
      _ ≤ 2 * (s * s ^ n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply (div_le_iff₀ (by positivity)).mpr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = _ := by ring
  · change 2 / (2 * (1 : ℝ) + 1) * s ^ (1 + 1 : ℕ) < 2 * s * s ^ (1 : ℕ)
    norm_num
    nlinarith [sq_pos_of_pos hs]

/-- Every nonzero binary bias violates the proposed reciprocal-entropy
variance bound at finite time. -/
theorem walk_violates_reciprocal_TUR {x : ℝ} (hx : |x| < 1) (hn : x ≠ 0) :
    (walk x hx).variance step / (walk x hx).mean step ^ 2 < 2 / (walk x hx).entropy := by
  rw [walk_variance, walk_mean, walk_entropy]
  have hs := sq_pos_of_ne_zero hn
  have hc : 0 < binaryCost x := lt_of_lt_of_le (by positivity) (twice_sq_le_binaryCost hx)
  rw [div_lt_div_iff₀ hs hc]
  linarith [(lt_div_iff₀ (sub_pos.mpr (sq_lt_one hx))).mp (binaryCost_lt_geometric hx hn)]

/-- Product of entropy and relative variance for a single step. -/
def walkProduct (x : ℝ) : ℝ := (1 - x ^ 2) * binaryCost x / x ^ 2

theorem walk_product_eq {x : ℝ} (hx : |x| < 1) :
    (walk x hx).entropy * ((walk x hx).variance step / (walk x hx).mean step ^ 2) =
      walkProduct x := by
  rw [walk_entropy, walk_variance, walk_mean, walkProduct]
  ring

/-- A two-sided quantitative error estimate for the weak-bias limit. -/
theorem walk_product_bounds {x : ℝ} (hx : |x| < 1) (hn : x ≠ 0) :
    2 * (1 - x ^ 2) ≤ walkProduct x ∧ walkProduct x < 2 := by
  have hs := sq_pos_of_ne_zero hn
  have hu := sub_pos.mpr (sq_lt_one hx)
  unfold walkProduct
  rw [le_div_iff₀ hs, div_lt_iff₀ hs]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (twice_sq_le_binaryCost hx) hu.le]
  · linarith [(lt_div_iff₀ hu).mp (binaryCost_lt_geometric hx hn)]

/-- Exact asymptotic saturation along either sign of nonzero bias. -/
theorem walk_product_tendsto_two : Tendsto walkProduct (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
  have hsmall : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| < 1 ∧ x ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with x hx hn
    exact ⟨abs_lt.mpr hx, hn⟩
  have hcont : Continuous (fun x : ℝ ↦ 2 * (1 - x ^ 2)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ 2 * (1 - x ^ 2)) (𝓝[≠] 0) (𝓝 2) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim (tendsto_const_nhds (x := (2 : ℝ)))
  · exact hsmall.mono fun _ h ↦ (walk_product_bounds h.1 h.2).1
  · exact hsmall.mono fun _ h ↦ (walk_product_bounds h.1 h.2).2.le

/-- The linear second-moment inequality also has its optimal coefficient
in the weak-bias limit. The numerator is twice the squared mean step. -/
theorem walk_linear_efficiency_tendsto_one :
    Tendsto (fun x : ℝ ↦ 2 * x ^ 2 / binaryCost x) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous (fun x : ℝ ↦ 2 * (1 - x ^ 2)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ ↦ 2 * (1 - x ^ 2)) (𝓝[≠] 0) (𝓝 2) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hratio := hlim.div walk_product_tendsto_two (by norm_num)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hratio
  apply hratio.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with x hx
  have hpos := sub_pos.mpr (sq_lt_one (abs_lt.mpr hx))
  dsimp [walkProduct]
  rw [div_div_eq_mul_div]
  field_simp [hpos.ne']

end
end DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation

/- Check every theorem declared in this file, including private supporting results. -/
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let localDecls := (← Lean.getEnv).constants.map₂
  unless localDecls.contains ``DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.walk_product_tendsto_two do
    throwError "Missing declarations in the local dependency audit"
  for (name, info) in localDecls.toList do
    if info matches .thmInfo _ then
      let deps ← Lean.collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
