import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Extensions.AIAlignmentAndGoodhartTaxonomy
import Mathlib

/-!
# True value under exponential tilting

Pressure changes the law on a finite set of policies. Its local effect on any
observable is a covariance. For three ordered proxy scores, one can separate
the loss of marginal benefit from the loss of all accumulated benefit.
The same two thresholds govern the unique KL-regularized optimizer.
-/

namespace DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Unnormalized prior mass allows common factors to cancel in finite examples. -/
def weight (w s : ι → ℝ) (β : ℝ) (i : ι) : ℝ := w i * Real.exp (β * s i)

def partition (w s : ι → ℝ) (β : ℝ) : ℝ := ∑ i, weight w s β i

def tilt (w s : ι → ℝ) (β : ℝ) (i : ι) : ℝ := weight w s β i / partition w s β

def payoff (q f : ι → ℝ) : ℝ := ∑ i, q i * f i

def moment (w s f : ι → ℝ) (β : ℝ) : ℝ := payoff (weight w s β) f

def mean (w s f : ι → ℝ) (β : ℝ) : ℝ := moment w s f β / partition w s β

def cov (w s f g : ι → ℝ) (β : ℝ) : ℝ :=
  mean w s (fun i => f i * g i) β - mean w s f β * mean w s g β

def proxy (truth error : ι → ℝ) (i : ι) : ℝ := truth i + error i

def IsLaw (q : ι → ℝ) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

private def toFiniteLaw {q : ι → ℝ} (hq : IsLaw q) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ ι :=
  ⟨q, hq.1, hq.2⟩

theorem mean_eq_payoff (w s f : ι → ℝ) (β : ℝ) :
    mean w s f β = payoff (tilt w s β) f := by
  unfold mean moment payoff tilt
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
theorem weight_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (s : ι → ℝ) (β : ℝ) (i : ι) :
    0 < weight w s β i := mul_pos (hw i) (Real.exp_pos _)

theorem partition_pos [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (s : ι → ℝ) (β : ℝ) :
    0 < partition w s β :=
  Finset.sum_pos (fun i _ => weight_pos hw s β i) Finset.univ_nonempty

theorem partition_pos_of_law {w : ι → ℝ} (hw : IsLaw w) (s : ι → ℝ) (β : ℝ) :
    0 < partition w s β :=
  DDF.Foundations.FiniteProbabilityAndTilting.partitionZ_pos (toFiniteLaw hw) s β

theorem tilt_pos [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (s : ι → ℝ) (β : ℝ) (i : ι) :
    0 < tilt w s β i := div_pos (weight_pos hw s β i) (partition_pos hw s β)

theorem tilt_isLaw [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (s : ι → ℝ) (β : ℝ) :
    IsLaw (tilt w s β) := by
  refine ⟨fun i => (tilt_pos hw s β i).le, ?_⟩
  simp only [tilt, ← Finset.sum_div]
  exact div_self (partition_pos hw s β).ne'

/-- At zero pressure, normalized prior probabilities are recovered exactly. -/
theorem tilt_zero {w : ι → ℝ} (hw : IsLaw w) (s : ι → ℝ) : tilt w s 0 = w :=
  congrArg (fun μ => μ.prob)
    (DDF.Foundations.FiniteProbabilityAndTilting.tiltedLaw_zero (toFiniteLaw hw) s)

omit [Fintype ι] in
private theorem weight_hasDerivAt (w s : ι → ℝ) (i : ι) (β : ℝ) :
    HasDerivAt (fun z => weight w s z i) (weight w s β i * s i) β := by
  have h := (((hasDerivAt_id β).mul_const (s i)).exp).const_mul (w i)
  simpa [weight, mul_assoc] using h

private theorem moment_hasDerivAt (w s f : ι → ℝ) (β : ℝ) :
    HasDerivAt (moment w s f) (moment w s (fun i => f i * s i) β) β := by
  unfold moment payoff
  apply HasDerivAt.fun_sum
  intro i _
  convert (weight_hasDerivAt w s i β).mul_const (f i) using 1
  ring

private theorem partition_hasDerivAt (w s : ι → ℝ) (β : ℝ) :
    HasDerivAt (partition w s) (moment w s s β) β := by
  exact HasDerivAt.fun_sum fun i _ => weight_hasDerivAt w s i β

/-- Linear response for any observable, including priors supported on a proper subset. -/
theorem hasDerivAt_mean (w s f : ι → ℝ) (β : ℝ) (hZ : partition w s β ≠ 0) :
    HasDerivAt (mean w s f) (cov w s f s β) β := by
  have h := (moment_hasDerivAt w s f β).div (partition_hasDerivAt w s β) hZ
  convert h using 1
  · rfl
  · unfold cov mean
    field_simp [hZ]

theorem deriv_trueValue_eq_cov (w truth error : ι → ℝ) (β : ℝ)
    (hw : IsLaw w) :
    deriv (mean w (proxy truth error) truth) β =
      cov w (proxy truth error) truth (proxy truth error) β :=
  (hasDerivAt_mean _ _ _ _ (partition_pos_of_law hw _ _).ne').deriv

/-! ## The finite Gibbs variational identity on the closed simplex -/

/-- Finite KL for a strictly positive reference law. A zero competitor mass contributes zero. -/
def kl (q r : ι → ℝ) : ℝ := ∑ i, q i * Real.log (q i / r i)

/-- Gibbs' inequality includes competitors assigning zero mass to some policies. -/
theorem kl_nonneg {q r : ι → ℝ} (hq : IsLaw q) (hr : IsLaw r) (hpos : ∀ i, 0 < r i) :
    0 ≤ kl q r :=
  DDF.Foundations.FiniteProbabilityAndTilting.klNats_nonneg_of_pos
    (toFiniteLaw hq) (toFiniteLaw hr) hpos

theorem kl_eq_zero_iff {q r : ι → ℝ} (hq : IsLaw q) (hr : IsLaw r)
    (hpos : ∀ i, 0 < r i) : kl q r = 0 ↔ q = r :=
  DDF.Foundations.FiniteProbabilityAndTilting.klNats_eq_zero_iff_of_pos
    (toFiniteLaw hq) (toFiniteLaw hr) hpos

/-- The reference law is the normalized prior, even when `w` is given as raw masses. -/
def objective (w s : ι → ℝ) (ρ : ℝ) (q : ι → ℝ) : ℝ :=
  payoff q s - kl q (tilt w s 0) / ρ

def Maximizes (F : (ι → ℝ) → ℝ) (q : ι → ℝ) : Prop :=
  IsLaw q ∧ ∀ r, IsLaw r → F r ≤ F q

/-- The Gibbs free energy separates into the achieved objective and a relative entropy cost. -/
theorem objective_eq_freeEnergy_sub_kl [Nonempty ι] {w q : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hq : IsLaw q) (s : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    objective w s ρ q = (Real.log (partition w s ρ) - Real.log (partition w s 0)
      - kl q (tilt w s ρ)) / ρ := by
  let p₀ := toFiniteLaw (tilt_isLaw hw s 0)
  have hZ0 : partition w s 0 ≠ 0 := (partition_pos hw s 0).ne'
  have hZ : DDF.Foundations.FiniteProbabilityAndTilting.partitionZ p₀ s ρ =
      partition w s ρ / partition w s 0 := by
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.partitionZ, p₀, toFiniteLaw,
      tilt, partition, weight]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact div_mul_eq_mul_div _ _ _
  have htilt : (DDF.Foundations.FiniteProbabilityAndTilting.tiltedLaw p₀ s ρ).prob =
      tilt w s ρ := by
    funext i
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.tiltedLaw]
    rw [hZ]
    dsimp only [p₀, toFiniteLaw, tilt, weight]
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hZ0]
  have hgibbs := DDF.Foundations.FiniteProbabilityAndTilting.gibbs_variational_identity
    p₀ (toFiniteLaw hq) s ρ (fun i _ => tilt_pos hw s 0 i)
  rw [hZ, htilt, Real.log_div (partition_pos hw s ρ).ne' hZ0] at hgibbs
  change kl q (tilt w s 0) - ρ * payoff q s +
      (Real.log (partition w s ρ) - Real.log (partition w s 0)) = kl q (tilt w s ρ) at hgibbs
  unfold objective
  rw [← hgibbs]
  field_simp [hρ.ne']
  ring

/-- Objective regret has an exact expression for every competing law. -/
theorem objective_shortfall [Nonempty ι] {w q : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hq : IsLaw q) (s : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    objective w s ρ (tilt w s ρ) - objective w s ρ q = kl q (tilt w s ρ) / ρ := by
  have ht := tilt_isLaw hw s ρ
  rw [objective_eq_freeEnergy_sub_kl hw ht s hρ, (kl_eq_zero_iff ht ht (tilt_pos hw s ρ)).mpr rfl,
    objective_eq_freeEnergy_sub_kl hw hq s hρ]
  ring

theorem maximizes_iff_eq_tilt [Nonempty ι] {w q : ι → ℝ} (hw : ∀ i, 0 < w i)
    (s : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Maximizes (objective w s ρ) q ↔ q = tilt w s ρ := by
  have ht := tilt_isLaw hw s ρ
  have hp := tilt_pos hw s ρ
  constructor
  · rintro ⟨hq, hmax⟩
    have hg := objective_shortfall hw hq s hρ
    have hle := hmax _ ht
    have hzero : kl q (tilt w s ρ) / ρ = 0 := le_antisymm (by linarith)
      (div_nonneg (kl_nonneg hq ht hp) hρ.le)
    exact (kl_eq_zero_iff hq ht hp).mp ((div_eq_zero_iff.mp hzero).resolve_right hρ.ne')
  · rintro rfl
    refine ⟨ht, fun q hq => ?_⟩
    have hg := objective_shortfall hw hq s hρ
    linarith [div_nonneg (kl_nonneg hq ht hp) hρ.le]

/-- If marginal gains persist up to a positive pressure, continuity preserves
a strict gain over baseline for some pressures beyond it. -/
theorem gain_persists_past_turn {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hF : Continuous F)
    (hslope : ∀ x ∈ Set.Ioo 0 c, 0 < deriv F x) :
    ∃ β, c < β ∧ F 0 < F β := by
  have hmono : StrictMonoOn F (Set.Icc 0 c) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 c) hF.continuousOn (by simpa using hslope)
  have hgain := hmono (Set.left_mem_Icc.mpr hc.le) (Set.right_mem_Icc.mpr hc.le) hc
  have ho : IsOpen {x | F 0 < F x} := isOpen_lt continuous_const hF
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho c hgain
  refine ⟨c + δ / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  linarith

/-! ## Two policies cannot reverse the sign of the response -/

/-- In two dimensions the distribution only changes the positive scale factor. -/
theorem binary_covariance (w s f : Bool → ℝ) (hw : ∀ i, 0 < w i) (β : ℝ) :
    cov w s f s β = (weight w s β false * weight w s β true / partition w s β ^ 2) *
      ((f true - f false) * (s true - s false)) := by
  unfold cov mean moment payoff
  field_simp [(partition_pos hw s β).ne']
  simp only [partition, Fintype.sum_bool]
  ring

theorem binary_no_reversal (w s f : Bool → ℝ) (hw : ∀ i, 0 < w i) (β γ : ℝ) :
    0 < cov w s f s β ↔ 0 < cov w s f s γ := by
  have hc z : 0 < weight w s z false * weight w s z true / partition w s z ^ 2 :=
    div_pos (mul_pos (weight_pos hw _ _ _) (weight_pos hw _ _ _))
      (sq_pos_of_pos (partition_pos hw _ _))
  simp only [binary_covariance w s f hw, mul_pos_iff_of_pos_left (hc _)]

/-! ## Three policies and two distinct critical pressures -/

namespace ThreePolicy

/-- In proxy order the policies have prior masses proportional to `(a², b, 1)`. -/
def mass (a b : ℝ) : Fin 3 → ℝ := ![a ^ 2, b, 1]

def truth : Fin 3 → ℝ := ![0, 1, 0]

def gap : Fin 3 → ℝ := ![0, 0, 2]

def score : Fin 3 → ℝ := proxy truth gap

def value (a b : ℝ) := mean (mass a b) score truth

def response (a b : ℝ) := cov (mass a b) score truth score

/-- The polynomial partition function in the coordinate `t = exp β`. -/
def denom (a b t : ℝ) : ℝ := a ^ 2 + b * t + t ^ 2

theorem mass_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    0 < mass a b i := by
  fin_cases i <;> simp [mass, hb, sq_pos_of_pos ha]

private theorem denom_pos (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    0 < denom a b t := by unfold denom; positivity

private theorem exp_double (β : ℝ) : Real.exp (β * 2) = Real.exp β ^ 2 := by
  rw [mul_two, Real.exp_add, sq]

theorem mean_formula (a b : ℝ) (f : Fin 3 → ℝ) (β : ℝ) :
    mean (mass a b) score f β =
      (a ^ 2 * f 0 + b * Real.exp β * f 1 + Real.exp β ^ 2 * f 2) /
        denom a b (Real.exp β) := by
  simp [mean, moment, payoff, partition, weight, mass, score, proxy, truth, gap,
    Fin.sum_univ_succ, exp_double, denom, add_assoc]

theorem value_formula (a b β : ℝ) :
    value a b β = b * Real.exp β / denom a b (Real.exp β) := by
  simp [value, mean_formula, truth]

/-- The response has the sign of `a - exp β` for every positive `a`. -/
theorem response_formula (a : ℝ) {b : ℝ} (hb : 0 < b) (β : ℝ) :
    response a b β = b * Real.exp β * (a + Real.exp β) * (a - Real.exp β) /
      denom a b (Real.exp β) ^ 2 := by
  simp only [response, cov, mean_formula]
  simp [score, proxy, truth, gap]
  field_simp [(denom_pos a hb (Real.exp_pos β)).ne']
  unfold denom
  ring

theorem value_hasDerivAt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    HasDerivAt (value a b) (response a b β) β :=
  hasDerivAt_mean _ _ _ _ (partition_pos (mass_pos ha hb) _ _).ne'

theorem response_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    0 < response a b β ↔ β < Real.log a := by
  have h := Real.exp_pos β
  rw [response_formula a hb, div_pos_iff_of_pos_right (sq_pos_of_pos (denom_pos a hb h)),
    mul_pos_iff_of_pos_left (mul_pos (mul_pos hb h) (add_pos ha h)), sub_pos,
    Real.lt_log_iff_exp_lt ha]

private theorem scaled_neg {k x d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    k * x / d < 0 ↔ x < 0 := by
  rw [div_lt_iff₀ hd, zero_mul, mul_neg_iff]
  simp [hk, hk.not_gt]

theorem response_neg_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    response a b β < 0 ↔ Real.log a < β := by
  have h := Real.exp_pos β
  rw [response_formula a hb, scaled_neg (mul_pos (mul_pos hb h) (add_pos ha h))
    (sq_pos_of_pos (denom_pos a hb h)), sub_neg,
    Real.log_lt_iff_lt_exp ha]

theorem response_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    response a b β = 0 ↔ β = Real.log a := by
  have hp := response_pos_iff ha hb β
  have hn := response_neg_iff ha hb β
  grind

/-- The same factorization compares any two pressures, including pairs on opposite
sides of the maximum. The product of their exponential coordinates controls the sign. -/
theorem value_difference (a : ℝ) {b : ℝ} (hb : 0 < b) (β γ : ℝ) :
    value a b γ - value a b β =
      b * (Real.exp γ - Real.exp β) * (a ^ 2 - Real.exp β * Real.exp γ) /
        (denom a b (Real.exp γ) * denom a b (Real.exp β)) := by
  rw [value_formula, value_formula]
  field_simp [(denom_pos a hb (Real.exp_pos β)).ne', (denom_pos a hb (Real.exp_pos γ)).ne']
  unfold denom
  ring

private theorem exp_twice_log {a : ℝ} (ha : 0 < a) :
    Real.exp (2 * Real.log a) = a ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log ha, sq]

theorem gain_between_iff {a b β γ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : β < γ) :
    value a b β < value a b γ ↔ β + γ < 2 * Real.log a := by
  have hfac := mul_pos hb (sub_pos.mpr (Real.exp_lt_exp.mpr h))
  rw [← sub_pos, value_difference a hb,
    div_pos_iff_of_pos_right (mul_pos (denom_pos a hb (Real.exp_pos γ))
      (denom_pos a hb (Real.exp_pos β))), mul_pos_iff_of_pos_left hfac, sub_pos,
    ← Real.exp_add, ← exp_twice_log ha, Real.exp_lt_exp]

theorem loss_between_iff {a b β γ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : β < γ) :
    value a b γ < value a b β ↔ 2 * Real.log a < β + γ := by
  have hfac := mul_pos hb (sub_pos.mpr (Real.exp_lt_exp.mpr h))
  rw [← sub_neg, value_difference a hb,
    scaled_neg hfac (mul_pos (denom_pos a hb (Real.exp_pos γ))
      (denom_pos a hb (Real.exp_pos β))), sub_neg,
    ← Real.exp_add, ← exp_twice_log ha, Real.exp_lt_exp]

/-- A value level has at most two preimages, reflected across the peak. -/
theorem equal_value_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β γ : ℝ) :
    value a b γ = value a b β ↔ γ = β ∨ β + γ = 2 * Real.log a := by
  rw [← sub_eq_zero, value_difference a hb, div_eq_zero_iff]
  have hd := (mul_pos (denom_pos a hb (Real.exp_pos γ)) (denom_pos a hb (Real.exp_pos β))).ne'
  simp only [hd, or_false, mul_eq_zero, hb.ne', false_or, sub_eq_zero,
    Real.exp_injective.eq_iff, ← Real.exp_add, ← exp_twice_log ha]
  aesop

/-- The maximum is attained at exactly one pressure. -/
theorem unique_peak {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {β : ℝ}
    (h : β ≠ Real.log a) : value a b β < value a b (Real.log a) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (gain_between_iff ha hb h).mpr (by linarith)
  · exact (loss_between_iff ha hb h).mpr (by linarith)

theorem peak_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    value a b (Real.log a) = b / (2 * a + b) := by
  rw [value_formula, Real.exp_log ha]
  have hd := (denom_pos a hb ha).ne'
  have hp : 0 < 2 * a + b := by positivity
  field_simp [hd, hp.ne']
  unfold denom
  ring

/-- For positive pressure the interval of gain above baseline extends to twice
the turning pressure. The upper endpoint exactly recovers the baseline. -/
theorem exact_phase_transition {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    0 < Real.log a ∧ 0 < response a b 0 ∧
    (∀ β, 0 < β → (value a b 0 < value a b β ↔ β < 2 * Real.log a)) ∧
    value a b (2 * Real.log a) = value a b 0 ∧
    (∀ β, 0 ≤ β → (response a b β < 0 ∧ value a b β < value a b 0 ↔
      2 * Real.log a < β)) := by
  have ha' : 0 < a := lt_trans zero_lt_one ha
  have hp := Real.log_pos ha
  refine ⟨hp, (response_pos_iff ha' hb 0).mpr hp, ?_, ?_, ?_⟩
  · intro β hβ
    simpa using gain_between_iff ha' hb hβ
  · exact (equal_value_iff ha' hb _ _).mpr (Or.inr (zero_add _))
  · intro β hβ
    rcases hβ.eq_or_lt with rfl | hβ
    · simp [show ¬ 2 * Real.log a < 0 by linarith]
    · have hLoss : value a b β < value a b 0 ↔ 2 * Real.log a < β := by
        simpa using loss_between_iff ha' hb hβ
      rw [hLoss, response_neg_iff ha' hb]
      constructor
      · exact And.right
      · intro h
        exact ⟨by linarith, h⟩

/-- Even during true-value collapse, optimization raises the expected proxy score. -/
theorem proxy_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (mean (mass a b) score score) := by
  apply strictMono_of_deriv_pos
  intro β
  rw [(hasDerivAt_mean _ _ _ β (partition_pos (mass_pos ha hb) score β).ne').deriv]
  have hd := denom_pos a hb (Real.exp_pos β)
  have hvar : cov (mass a b) score score score β =
      (a ^ 2 * b * Real.exp β + 4 * a ^ 2 * Real.exp β ^ 2 + b * Real.exp β ^ 3) /
        denom a b (Real.exp β) ^ 2 := by
    simp only [cov, mean_formula]
    simp [score, proxy, truth, gap]
    field_simp [hd.ne']
    unfold denom
    ring
  rw [hvar]
  exact div_pos (by positivity) (sq_pos_of_pos hd)

/-- The probability of the sole valuable policy has an exponential upper bound. -/
theorem value_tail_bound (a : ℝ) {b : ℝ} (hb : 0 < b) (β : ℝ) :
    0 < value a b β ∧ value a b β < b * Real.exp (-β) := by
  rw [value_formula, Real.exp_neg, ← div_eq_mul_inv]
  have ht := Real.exp_pos β
  have hd := denom_pos a hb ht
  refine ⟨div_pos (mul_pos hb ht) hd, (div_lt_div_iff₀ hd ht).mpr ?_⟩
  unfold denom
  nlinarith [mul_nonneg hb.le (sq_nonneg a), mul_pos (sq_pos_of_pos hb) ht]

theorem value_tendsto_zero (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (value a b) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun β => (value_tail_bound a hb β).1.le)
    (fun β => (value_tail_bound a hb β).2.le)
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul b

/-- Every maximizer inherits both sharp cutoffs for its regularization parameter. -/
theorem regularized_safety_iff {a b ρ : ℝ} (ha : 1 < a) (hb : 0 < b) (hρ : 0 < ρ)
    {q : Fin 3 → ℝ} (hq : Maximizes (objective (mass a b) score ρ) q) :
    (value a b 0 < payoff q truth ↔ ρ < 2 * Real.log a) ∧
    (0 < deriv (value a b) ρ ↔ ρ < Real.log a) := by
  have ha' := lt_trans zero_lt_one ha
  rw [(maximizes_iff_eq_tilt (mass_pos ha' hb) score hρ).mp hq,
    ← mean_eq_payoff, (value_hasDerivAt ha' hb ρ).deriv]
  exact ⟨(exact_phase_transition ha hb).2.2.1 ρ hρ, response_pos_iff ha' hb ρ⟩

/-- With prior probabilities (4/6, 1/6, 1/6), the peak is 1/5 and the initial
slope is 1/12. Quadrupling the tilt odds between consecutive scores erases the gain. -/
theorem concrete_landscape :
    response 2 1 0 = 1 / 12 ∧ value 2 1 0 = 1 / 6 ∧
    value 2 1 (Real.log 2) = 1 / 5 ∧ value 2 1 (Real.log 4) = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [response_formula 2 zero_lt_one, denom]
  · norm_num [value_formula, denom]
  · norm_num [value_formula, Real.exp_log, denom]
  · norm_num [value_formula, Real.exp_log, denom]

/-- Every positive number occurs as a baseline crossing in this family. -/
theorem prescribed_collapse_threshold {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, 1 < a ∧ 0 < response a 1 0 ∧ value a 1 c = value a 1 0 ∧
      ∀ β, 0 ≤ β → (response a 1 β < 0 ∧ value a 1 β < value a 1 0 ↔ c < β) := by
  let a := Real.exp (c / 2)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (by positivity)
  have hcrit : 2 * Real.log a = c := by simp [a, Real.log_exp]; ring
  obtain ⟨_, h0, _, heq, htail⟩ := exact_phase_transition ha (b := 1) zero_lt_one
  rw [hcrit] at heq htail
  exact ⟨a, ha, h0, heq, htail⟩

end ThreePolicy

end

end DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
