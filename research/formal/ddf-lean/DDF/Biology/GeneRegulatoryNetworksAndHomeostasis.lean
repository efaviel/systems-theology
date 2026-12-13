import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib

/-!
# Regulatory feedback and checkpoint redundancy

A scalar state is updated at integer times by a gain times its deficit from a
fixed target. The state and the gain are real, and time starts at zero. The
sign convention makes a positive gain corrective when the state is displaced.

A second model assigns one failure set to each checkpoint. For a given
outcome the feedback gain is fixed throughout the trajectory. It takes its
runaway value exactly when every selected checkpoint fails. When the selected
failures are measurable, their finite intersection is an observable escape
event. Under independence, `runaway_probability_of_measurable` gives its
probability as the product of the marginal failure probabilities.
-/

namespace DDF.Biology.GeneRegulatoryNetworksAndHomeostasis

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ## Exact solution of the feedback recurrence -/

/-- One update corrects the state by a fraction of the current deficit. -/
def feedback (gain target x : ℝ) : ℝ :=
  x + gain * (target - x)

/-- The trajectory is specified by the update rule, including its initial value. -/
def trajectory (gain target initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => feedback gain target (trajectory gain target initial n)

/-- Any two initial states have their signed separation multiplied by the same gain factor. -/
theorem feedback_difference (gain target x y : ℝ) :
    feedback gain target x - feedback gain target y = (1 - gain) * (x - y) := by
  unfold feedback
  ring

/-- At a nonzero gain the target is the unique fixed point. -/
theorem feedback_fixed_iff {gain : ℝ} (hg : gain ≠ 0) (target x : ℝ) :
    feedback gain target x = x ↔ x = target := by
  unfold feedback
  constructor
  · intro h
    have hz : gain * (target - x) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)).symm
  · rintro rfl
    simp

/-- Every solution to the same recurrence agrees with the canonical trajectory. -/
theorem trajectory_unique {gain target : ℝ} {x : ℕ → ℝ}
    (h : ∀ n, x (n + 1) = feedback gain target (x n)) :
    x = trajectory gain target (x 0) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [h, trajectory, ih]

/-- The signed error records which side of the target the state occupies. -/
theorem signed_error (gain target initial : ℝ) (n : ℕ) :
    trajectory gain target initial n - target = (1 - gain) ^ n * (initial - target) := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    calc
      trajectory gain target initial (n + 1) - target =
          (1 - gain) * (trajectory gain target initial n - target) := by
            simpa [trajectory, feedback] using
              feedback_difference gain target (trajectory gain target initial n) target
      _ = _ := by rw [ih, pow_succ']; ring

/-- Absolute error separates the amplification factor from the size of the displacement. -/
theorem absolute_error (gain target initial : ℝ) (n : ℕ) :
    |trajectory gain target initial n - target| = |1 - gain| ^ n * |initial - target| := by
  rw [signed_error, abs_mul, abs_pow]

/-- Changing the initial condition has the same geometric effect at every target. -/
theorem trajectory_separation (gain target x y : ℝ) (n : ℕ) :
    |trajectory gain target x n - trajectory gain target y n| = |1 - gain| ^ n * |x - y| := by
  have h : trajectory gain target x n - trajectory gain target y n =
      (1 - gain) ^ n * (x - y) := by
    linear_combination signed_error gain target x n - signed_error gain target y n
  rw [h, abs_mul, abs_pow]

/-! ## Attraction, stability, and sharp gain bounds -/

private theorem multiplier_lt_one_iff (gain : ℝ) :
    |1 - gain| < 1 ↔ 0 < gain ∧ gain < 2 := by
  rw [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Every initial condition in the open gain range converges geometrically to the target. -/
theorem negative_feedback_stability {gain : ℝ} (hg : 0 < gain ∧ gain < 2)
    (target initial : ℝ) :
    Tendsto (fun n => |trajectory gain target initial n - target|) atTop (𝓝 0) ∧
      Tendsto (trajectory gain target initial) atTop (𝓝 target) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg (1 - gain))
    ((multiplier_lt_one_iff gain).2 hg)
  have herr : Tendsto (fun n => |trajectory gain target initial n - target|) atTop (𝓝 0) := by
    simpa only [absolute_error, zero_mul] using hpow.mul_const |initial - target|
  exact ⟨herr, tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using herr)⟩

/-- A displacement converges back to the target exactly in the open stability interval. -/
theorem attraction_iff {gain target initial : ℝ} (hx : initial ≠ target) :
    Tendsto (trajectory gain target initial) atTop (𝓝 target) ↔ 0 < gain ∧ gain < 2 := by
  refine ⟨fun h => ?_, fun hg => (negative_feedback_stability hg target initial).2⟩
  have hratio := (h.sub_const target).div_const (initial - target)
  have hpow : Tendsto (fun n : ℕ => (1 - gain) ^ n) atTop (𝓝 0) := by
    simpa only [signed_error, sub_self, zero_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]
      using hratio
  exact (multiplier_lt_one_iff gain).1 (tendsto_pow_atTop_nhds_zero_iff.1 hpow)

/-- On the closed gain interval every open error band is forward invariant.
Thus the very same tolerance works for the initial displacement at every time. -/
theorem error_band_invariant {gain target initial ε : ℝ} (hg : 0 ≤ gain ∧ gain ≤ 2)
    (h₀ : |initial - target| < ε) (n : ℕ) :
    |trajectory gain target initial n - target| < ε := by
  have hle : |1 - gain| ≤ 1 := abs_le.mpr ⟨by linarith [hg.2], by linarith [hg.1]⟩
  rw [absolute_error]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hle)).trans_lt h₀

/-- Above unit gain, two successive nonzero errors have opposite signs. -/
theorem alternating_errors {gain target initial : ℝ} (hg : 1 < gain) (hx : initial ≠ target)
    (n : ℕ) :
    (trajectory gain target initial n - target) *
      (trajectory gain target initial (n + 1) - target) < 0 := by
  have hq : 1 - gain < 0 := by linarith
  let e := (1 - gain) ^ n * (initial - target)
  have he : e ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne) (sub_ne_zero.mpr hx)
  rw [signed_error, signed_error, pow_succ']
  calc
    _ = (1 - gain) * e ^ 2 := by dsimp [e]; ring
    _ < 0 := mul_neg_of_neg_of_pos hq (sq_pos_of_ne_zero he)

/-- Gain two reflects the state about the target. A displaced trajectory has period two. -/
theorem gain_two_cycle {target initial : ℝ} (hx : initial ≠ target) (n : ℕ) :
    trajectory 2 target initial (2 * n) = initial ∧
      trajectory 2 target initial (2 * n + 1) = 2 * target - initial ∧
      initial ≠ 2 * target - initial := by
  have he := signed_error 2 target initial (2 * n)
  have ho := signed_error 2 target initial (2 * n + 1)
  norm_num [pow_add, pow_mul] at he ho
  exact ⟨by linarith, by linarith, fun h => hx (by linarith)⟩

/-! ## Escape under positive feedback -/

/-- A negative corrective gain amplifies every nonzero error by a factor above one.
Its magnitude increases strictly and tends to infinity. -/
theorem positive_feedback_runaway {gain target initial : ℝ} (hg : gain < 0)
    (hx : initial ≠ target) :
    StrictMono (fun n => |trajectory gain target initial n - target|) ∧
      Tendsto (fun n => |trajectory gain target initial n - target|) atTop atTop := by
  have hq : 1 < 1 - gain := by linarith
  have he : 0 < |initial - target| := abs_pos.mpr (sub_ne_zero.mpr hx)
  simp only [absolute_error, abs_of_pos (zero_lt_one.trans hq)]
  exact ⟨fun _ _ h => mul_lt_mul_of_pos_right (pow_right_strictMono₀ hq h) he,
    (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const he⟩

/-- The sign of the initial displacement determines the direction of escape. -/
theorem positive_feedback_direction {gain : ℝ} (hg : gain < 0) (target initial : ℝ) :
    (target < initial → Tendsto (trajectory gain target initial) atTop atTop) ∧
      (initial < target → Tendsto (trajectory gain target initial) atTop atBot) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1 - gain by linarith)
  have hform : trajectory gain target initial =
      fun n => target + (1 - gain) ^ n * (initial - target) := by
    funext n
    linarith [signed_error gain target initial n]
  rw [hform]
  exact ⟨fun h => tendsto_atTop_add_const_left _ _ (hpow.atTop_mul_const (sub_pos.mpr h)),
    fun h => tendsto_atBot_add_const_left _ _ (hpow.atTop_mul_const_of_neg (sub_neg.mpr h))⟩

/-- An arbitrarily small positive perturbation eventually exceeds any given error bound. -/
theorem escape_from_near_target {gain δ : ℝ} (hg : gain < 0) (hδ : 0 < δ)
    (target bound : ℝ) :
    ∃ x, 0 < |x - target| ∧ |x - target| < δ ∧
      ∀ᶠ n in atTop, bound < |trajectory gain target x n - target| := by
  let x := target + δ / 2
  have hdiff : x - target = δ / 2 := by dsimp [x]; ring
  have hpos : 0 < δ / 2 := half_pos hδ
  have hx : x ≠ target := sub_ne_zero.mp (hdiff ▸ hpos.ne')
  refine ⟨x, ?_, ?_, (positive_feedback_runaway hg hx).2.eventually_gt_atTop bound⟩
  · rwa [hdiff, abs_of_pos hpos]
  · rw [hdiff, abs_of_pos hpos]
    linarith

/-- At target zero, reversing a half-gain changes the exact state from a decaying
power to a growing power. In both cases starting at the target gives zero forever. -/
theorem half_gain_witness (n : ℕ) :
    trajectory (1 / 2) 0 1 n = (1 / 2 : ℝ) ^ n ∧
      trajectory (-(1 / 2)) 0 1 n = (3 / 2 : ℝ) ^ n ∧
      ∀ gain, trajectory gain 0 0 n = 0 := by
  refine ⟨?_, ?_, fun gain => ?_⟩
  · convert signed_error (1 / 2) 0 1 n using 1 <;> norm_num
  · convert signed_error (-(1 / 2)) 0 1 n using 1 <;> norm_num
  · simpa using signed_error gain 0 0 n

/-! ## Independent checkpoint failures -/

variable {ι Ω : Type*}

/-- The set of outcomes on which every checkpoint in a finite panel fails. -/
def jointFailure (failure : ι → Set Ω) (panel : Finset ι) : Set Ω :=
  ⋂ i ∈ panel, failure i

section CheckpointProbability

variable [MeasurableSpace Ω]

/-- Joint failure is observable if each selected checkpoint has a measurable failure set. -/
theorem measurableSet_jointFailure {failure : ι → Set Ω} (panel : Finset ι)
    (hm : ∀ i ∈ panel, MeasurableSet (failure i)) :
    MeasurableSet (jointFailure failure panel) :=
  panel.measurableSet_biInter hm

/-- Outer-measure product identity for arbitrary independent sets. For observable
checkpoint failures, use `joint_failure_probability_of_measurable`. -/
theorem joint_failure_probability {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ι → Set Ω} (hind : iIndepSet failure μ) (panel : Finset ι) :
    μ.real (jointFailure failure panel) = ∏ i ∈ panel, μ.real (failure i) := by
  simpa only [jointFailure, measureReal_def, ENNReal.toReal_prod] using
    congrArg ENNReal.toReal (hind.meas_biInter panel)

/-- Independent measurable failures give an observable joint failure event whose
probability is the product of the selected marginal probabilities. -/
theorem joint_failure_probability_of_measurable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ι → Set Ω} (hind : iIndepSet failure μ) (panel : Finset ι)
    (hm : ∀ i ∈ panel, MeasurableSet (failure i)) :
    MeasurableSet (jointFailure failure panel) ∧
      μ.real (jointFailure failure panel) = ∏ i ∈ panel, μ.real (failure i) :=
  ⟨measurableSet_jointFailure panel hm, joint_failure_probability hind panel⟩

/-- For equal marginal failure probability, the exponent is the number of distinct
checkpoints. The reciprocal risk and the probability of retaining a checkpoint follow. -/
theorem homogeneous_redundancy {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ι → Set Ω} (hm : ∀ i, MeasurableSet (failure i)) (hind : iIndepSet failure μ)
    (panel : Finset ι) {p : ℝ} (hp : ∀ i ∈ panel, μ.real (failure i) = p) :
    μ.real (jointFailure failure panel) = p ^ panel.card ∧
      μ.real (jointFailure failure panel)ᶜ = 1 - p ^ panel.card ∧
      (0 < p → (μ.real (jointFailure failure panel))⁻¹ = (p⁻¹) ^ panel.card) := by
  obtain ⟨hmeas, hprod⟩ := joint_failure_probability_of_measurable hind panel (fun i _ => hm i)
  rw [Finset.prod_congr rfl hp, Finset.prod_const] at hprod
  exact ⟨hprod, by rw [probReal_compl_eq_one_sub hmeas, hprod], fun _ => by rw [hprod, inv_pow]⟩

/-- A common bound on the marginal outer measures bounds the joint outer measure. -/
theorem heterogeneous_risk_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ι → Set Ω} (hind : iIndepSet failure μ) (panel : Finset ι)
    {p : ℝ} (hp : ∀ i ∈ panel, μ.real (failure i) ≤ p) :
    μ.real (jointFailure failure panel) ≤ p ^ panel.card := by
  rw [joint_failure_probability hind panel, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) hp

/-- A common marginal probability bound gives a power bound on observable joint failure. -/
theorem heterogeneous_risk_bound_of_measurable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ι → Set Ω} (hind : iIndepSet failure μ) (panel : Finset ι)
    (hm : ∀ i ∈ panel, MeasurableSet (failure i))
    {p : ℝ} (hp : ∀ i ∈ panel, μ.real (failure i) ≤ p) :
    MeasurableSet (jointFailure failure panel) ∧
      μ.real (jointFailure failure panel) ≤ p ^ panel.card :=
  ⟨measurableSet_jointFailure panel hm, heterogeneous_risk_bound hind panel hp⟩

/-- Prefix intersections have outer measure tending to zero under a uniform bound below one. -/
theorem prefix_risk_tends_to_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ℕ → Set Ω} (hind : iIndepSet failure μ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hbound : ∀ i, μ.real (failure i) ≤ p) :
    Tendsto (fun m => μ.real (jointFailure failure (Finset.range m))) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (DDF.Foundations.DynamicalSystemsAndControl.tendsto_reliability_zero hp₀ hp₁)
  intro m
  simpa using heterogeneous_risk_bound hind (Finset.range m) (fun i _ => hbound i)

/-- Each finite prefix is observable, and its joint failure probability tends to zero
when the marginal probabilities are uniformly bounded below one. -/
theorem prefix_risk_tends_to_zero_of_measurable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ℕ → Set Ω} (hm : ∀ i, MeasurableSet (failure i)) (hind : iIndepSet failure μ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hbound : ∀ i, μ.real (failure i) ≤ p) :
    (∀ m, MeasurableSet (jointFailure failure (Finset.range m))) ∧
      Tendsto (fun m => μ.real (jointFailure failure (Finset.range m))) atTop (𝓝 0) :=
  ⟨fun m => measurableSet_jointFailure (Finset.range m) (fun i _ => hm i),
    prefix_risk_tends_to_zero hind hp₀ hp₁ hbound⟩

/-- At a common failure rate strictly between zero and one, every added checkpoint
strictly reduces joint risk. Reciprocal risk grows without bound. -/
theorem resistance_growth {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ℕ → Set Ω} (hm : ∀ i, MeasurableSet (failure i)) (hind : iIndepSet failure μ)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hrate : ∀ i, μ.real (failure i) = p) :
    StrictAnti (fun m => μ.real (jointFailure failure (Finset.range m))) ∧
      Tendsto (fun m => (μ.real (jointFailure failure (Finset.range m)))⁻¹) atTop atTop := by
  have hrisk (m : ℕ) : μ.real (jointFailure failure (Finset.range m)) = p ^ m := by
    simpa using (homogeneous_redundancy hm hind (Finset.range m) (fun i _ => hrate i)).1
  simp only [hrisk, ← inv_pow]
  exact ⟨pow_right_strictAnti₀ hp₀ hp₁, tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hp₀).2 hp₁)⟩

end CheckpointProbability

/-! ## Coupling the checkpoint event to the trajectory -/

/-- A checkpoint panel selects a fixed gain for the trajectory on each outcome. -/
def checkpointGain (failure : ι → Set Ω) (panel : Finset ι)
    (healthy runaway : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ jointFailure failure panel then runaway else healthy

/-- For every displaced initial state, the escape set equals the joint failure set. -/
theorem runaway_event_eq {failure : ι → Set Ω} (panel : Finset ι)
    {healthy runaway target initial : ℝ} (hh : 0 < healthy ∧ healthy < 2)
    (hr : runaway < 0) (hx : initial ≠ target) :
    {ω | Tendsto (fun n => |trajectory (checkpointGain failure panel healthy runaway ω)
      target initial n - target|) atTop atTop} = jointFailure failure panel := by
  classical
  ext ω
  by_cases h : ω ∈ jointFailure failure panel
  · simpa [checkpointGain, h] using (positive_feedback_runaway hr hx).2
  · have hzero := (negative_feedback_stability hh target initial).1
    have hn : ¬ Tendsto (fun n => |trajectory healthy target initial n - target|) atTop atTop :=
      fun hinf => (not_tendsto_nhds_of_tendsto_atTop hinf 0) hzero
    simp [checkpointGain, h, hn]

/-- Outer-measure identity for the escape set. For its probability as an observable
event, use `runaway_probability_of_measurable`. -/
theorem runaway_probability [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {failure : ι → Set Ω} (hind : iIndepSet failure μ) (panel : Finset ι)
    {healthy runaway target initial : ℝ} (hh : 0 < healthy ∧ healthy < 2)
    (hr : runaway < 0) (hx : initial ≠ target) :
    μ.real {ω | Tendsto (fun n => |trajectory (checkpointGain failure panel healthy runaway ω)
      target initial n - target|) atTop atTop} = ∏ i ∈ panel, μ.real (failure i) := by
  rw [runaway_event_eq panel hh hr hx, joint_failure_probability hind]

/-- Measurability of the selected failures makes dynamical escape observable.
Independence gives its probability for every displaced initial state. -/
theorem runaway_probability_of_measurable [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {failure : ι → Set Ω} (hind : iIndepSet failure μ) (panel : Finset ι)
    (hm : ∀ i ∈ panel, MeasurableSet (failure i))
    {healthy runaway target initial : ℝ} (hh : 0 < healthy ∧ healthy < 2)
    (hr : runaway < 0) (hx : initial ≠ target) :
    let escape := {ω | Tendsto (fun n => |trajectory (checkpointGain failure panel healthy runaway ω)
      target initial n - target|) atTop atTop}
    MeasurableSet escape ∧ μ.real escape = ∏ i ∈ panel, μ.real (failure i) := by
  dsimp only
  rw [runaway_event_eq panel hh hr hx]
  exact joint_failure_probability_of_measurable hind panel hm

/-! ## Product-space witness and a shared-failure countermodel -/

/-- Measurable coordinate failures on a finite product of Bernoulli spaces realize every
common marginal probability and every checkpoint count, including zero. -/
theorem measurable_bernoulli_checkpoint_witness (m : ℕ) (p : unitInterval) :
    ∃ (μ : Measure (Fin m → Bool)) (failure : Fin m → Set (Fin m → Bool)),
      IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (failure i)) ∧ iIndepSet failure μ ∧
        (∀ i, μ.real (failure i) = p) ∧
        μ.real (jointFailure failure Finset.univ) = (p : ℝ) ^ m := by
  let ν : Fin m → Measure Bool := fun _ => bernoulliMeasure true false p
  let μ := Measure.pi ν
  let failure (i : Fin m) : Set (Fin m → Bool) := Function.eval i ⁻¹' {true}
  have hm (i : Fin m) : MeasurableSet (failure i) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have hmarg (i : Fin m) : μ (failure i) = ν i {true} :=
    (measurePreserving_eval ν i).measure_preimage (measurableSet_singleton true).nullMeasurableSet
  have hind : iIndepSet failure μ := by
    apply (iIndepSet_iff_meas_biInter hm).2
    intro s
    simpa only [Set.pi_def, Finset.mem_coe, failure, hmarg] using
      Measure.pi_pi_finset ν (fun _ => {true}) s
  have hrisk (i : Fin m) : μ.real (failure i) = p := by
    change (μ (failure i)).toReal = _
    rw [hmarg]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)
  refine ⟨μ, failure, inferInstance, hm, hind, hrisk, ?_⟩
  simpa using (homogeneous_redundancy hm hind Finset.univ (fun i _ => hrisk i)).1

/-- The marginal and joint probabilities from the measurable Bernoulli construction. -/
theorem bernoulli_checkpoint_witness (m : ℕ) (p : unitInterval) :
    ∃ (μ : Measure (Fin m → Bool)) (failure : Fin m → Set (Fin m → Bool)),
      IsProbabilityMeasure μ ∧ iIndepSet failure μ ∧ (∀ i, μ.real (failure i) = p) ∧
        μ.real (jointFailure failure Finset.univ) = (p : ℝ) ^ m := by
  obtain ⟨μ, failure, hμ, _, hind, hrisk, hjoint⟩ := measurable_bernoulli_checkpoint_witness m p
  exact ⟨μ, failure, hμ, hind, hrisk, hjoint⟩

/-- Two checkpoints driven by the same fair bit each fail with probability one half.
Their joint failure still has probability one half, contradicting the independent value. -/
theorem common_failure_countermodel :
    ∃ (μ : Measure Bool) (failure : Fin 2 → Set Bool), IsProbabilityMeasure μ ∧
      (∀ i, μ.real (failure i) = 1 / 2) ∧ μ.real (jointFailure failure Finset.univ) = 1 / 2 ∧
        ¬ iIndepSet failure μ := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ := bernoulliMeasure true false p
  let failure : Fin 2 → Set Bool := fun _ => {true}
  have hhalf : μ.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)
  have hjoint : μ.real (jointFailure failure Finset.univ) = 1 / 2 := by
    simpa [jointFailure, failure, Set.iInter_const] using hhalf
  refine ⟨μ, failure, inferInstance, fun _ => hhalf, hjoint, fun hind => ?_⟩
  have h := (homogeneous_redundancy (fun _ => measurableSet_singleton true) hind
    Finset.univ (fun _ _ => hhalf)).1
  rw [hjoint] at h
  norm_num at h

end

end DDF.Biology.GeneRegulatoryNetworksAndHomeostasis
