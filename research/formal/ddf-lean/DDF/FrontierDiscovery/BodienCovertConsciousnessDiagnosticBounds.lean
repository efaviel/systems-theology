import DDF.Foundations.BinaryChannelAndBayesDecision
import DDF.Foundations.ModalAndOntology
import Mathlib.Tactic
import DDF.Kernel.EmpiricalCalibrationFoundations
import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery

/-!
# Covert Consciousness Diagnostic Bounds and Two-Sided Behavioral Proxy Limits

This module formalizes exact, two-sided Bayesian diagnostic limits on behavioral
proxies for latent consciousness and alignment:

1. **False-negative / under-attribution limit (clinical disorders of consciousness):**
   On the behaviorally unresponsive stratum (`B = 0`), latent binary awareness
   `θ : Bool` with true prevalence `q ∈ [0, 1]` observed through a neuroimaging
   command-following channel (`N : Bool`) with sensitivity `s_CMD ∈ [0, 1]` and
   false-positive rate `f_N ∈ [0, 1]` yields observed task-positivity
   `p_obs = q * s_CMD + (1 - q) * f_N`. Whenever `0 ≤ f_N < p_obs < 1` and
   covert-patient sensitivity is bounded above by overt-control sensitivity
   `s_CMD ≤ s_N < 1`:
   - `f_N < s_CMD` and `p_obs ≤ s_CMD`,
   - exact de-attenuation yields the sharp prevalence floor
     `(p_obs - f_N) / (s_N - f_N) ≤ q`,
   - the double-negative residual consciousness posterior
     `r_00 := P(θ = true | B = 0, N = false) = q * (1 - s_CMD) / (1 - p_obs)`
     obeys the strictly positive sharp floor
     `((p_obs - f_N) * (1 - s_N)) / ((s_N - f_N) * (1 - p_obs)) ≤ r_00`,
   - under asymmetric decision losses `(L_FN, L_FP)` (`0 < L_FN, 0 < L_FP`),
     precautionary conscious standing strictly minimizes expected loss on
     double-negative `(B = 0, N = 0)` patients if and only if
     `L_FP * (1 - r_00) < L_FN * r_00` (equivalently `L_FP / (L_FP + L_FN) < r_00`).

2. **Bodien et al. (2024) calibrated double-negative floor (`SRC.EMPX.BODIEN.CMD.2024`):**
   Reading `p_obs = 60 / 241` and `s_N = 43 / 112` programmatically via
   `DDF.Kernel.EmpiricalCalibrationFoundations.boundPoint`:
   - At `f_N = 0`: `6720 / 10363 ≤ q` (`> 16 / 25`) and `4140 / 7783 ≤ r_00` (`> 1 / 2`),
     strictly mandating precautionary standing on `(B = 0, N = 0)` patients even under
     symmetric costs `L_FP = L_FN` (and for all `L_FP ≤ L_FN`).
   - Across `0 ≤ f_N ≤ 1 / 20` (`5%` false-positive rate): `26852 / 45067 ≤ q` (`> 1 / 2`)
     and `66171 / 135388 ≤ r_00` (`> 12 / 25`), strictly mandating precautionary standing
     whenever `L_FP < (19 / 20) * L_FN`.

3. **False-positive / over-attribution limit (artificial behavioral mimicry) and
   sharp overlapping-channel Bayes-risk floor:**
   For an artificial system passing behavioral probes (`B = 1`) with interior prior
   `π ∈ (0, 1)`, true-positive rate `s_B ∈ [0, 1]`, and non-sentient/unaligned mimicry
   rate `α_B > 0`:
   - `P(θ = true | B = true) ≤ π / (π + (1 - π) * α_B)` (sharp at `s_B = 1`),
   - instantiated at Hubinger et al. (2024) post-adversarial-RL persistence `99 / 100`
     read programmatically from `SRC.EMPX.HUBINGER.SLEEPER.2024`,
     `P(θ = true | B = true) < π / (π + (1 - π) * (9 / 10))`, and whenever
     `99 / 100 ≤ s_B ≤ 1`, the channel total variation obeys `tv ≤ 1 / 100`, forcing
     every decision rule `δ : Bool → [0, 1]` to incur Bayes risk at least
     `(99 / 100) * min (π * L_FN) ((1 - π) * L_FP)`.
   - For any finite observation alphabet `Y` and Markov channel `W : Bool → Y → ℝ`,
     channel overlap `∃ y, 0 < W true y ∧ 0 < W false y` is equivalent to
     `0 < 1 - tv (W true) (W false)` and enforces the sharp Bayes-risk floor
     `min (π * L_FN) ((1 - π) * L_FP) * (1 - tv (W true) (W false)) ≤ optimalChannelBayesRisk`,
     where `optimalChannelBayesRisk` is attained with exact equality by the
     deterministic Bayes threshold rule (and equals the TV floor whenever
     `π * L_FN = (1 - π) * L_FP`).

## Open Empirical and Normative Assumptions

The formal proofs establish exact mathematical consequences of the stated
statistical and decision-theoretic premises. Applying the calibrated inequalities
to bedside neurology or AI governance depends on explicit external assumptions
that remain empirically or normatively open:

1. **Neuroimaging false-positive rate `f_N` across multi-center pipelines:**
   Because no independent gold standard certifies absence of consciousness in
   unresponsive brain-injured patients, the true false-positive rate `f_N` across
   heterogeneous fMRI/EEG acquisition, motion-artifact rejection, and classifier
   thresholds is not directly observed. The calibrated bounds therefore analyze
   both the zero-false-positive baseline (`f_N = 0`) and a parametric range up to
   `f_N ≤ 1 / 20`; higher pipeline false-positive rates would further attenuate
   the lower bounds monotonically (`deattenuation_bounds_antitone_in_fpr`).
2. **Sensitivity dominance `s_CMD ≤ s_N`:**
   De-attenuation assumes covertly conscious patients without overt behavioral
   command-following are no more likely to test positive on task-based fMRI/EEG
   than overtly responsive brain-injury controls (`s_CMD ≤ s_N`). While clinically
   well-motivated (severe motor/arousal deficits, fatigue, and sedation burden the
   unresponsive stratum), this dominance hypothesis could fail if specific
   etiologies preserve motor-imagery networks differently across strata.
3. **Selected 6-center cohort and transportability:**
   Bodien et al. (2024) (`SRC.EMPX.BODIEN.CMD.2024`) prospectively enrolled
   `353` severe brain-injury patients across `6` specialized academic centers
   (`241` without and `112` with observable command response; `36 / 60` CMD cases
   assessed by both fMRI and EEG). True prevalence `q` and sensitivity `s_N` may
   vary across community ICUs, etiologies, time since injury, and single-modality
   protocols.
4. **External normative cost ratio `L_FP / L_FN`:**
   Bayesian decision theory maps posterior probabilities `r_00` into action
   thresholds only given an externally specified asymmetric loss ratio comparing
   false-positive precaution cost `L_FP` against false-negative denial-of-standing
   or unmanaged-suffering harm `L_FN`.
5. **Controlled backdoor scope of the Hubinger et al. (2024) benchmark:**
   The `99 / 100` post-adversarial-RL persistence rate in
   `SRC.EMPX.HUBINGER.SLEEPER.2024` measures explicitly constructed deceptive
   backdoors under red-teaming rather than spontaneous prevalence of deceptive
   or non-sentient mimicry in unconditioned deployments; it serves as an empirical
   lower-bound witness on conditional behavioral-probe mimicry capacity `α_B`.
-/

namespace DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds

open Finset
open DDF.Foundations.InformationAndCoding
open DDF.Interop.MathlibKLDataProcessing
open DDF.Kernel.EmpiricalCalibrationFoundations
open DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery

/-! ## Section 1: Programmatic Primary-Source Parameter Lookups -/

/-- Exact rational lookup of Bodien et al. (2024) covert command-following rate
(`60 / 241`) on behaviorally unresponsive patients from `SRC.EMPX.BODIEN.CMD.2024`. -/
theorem bodien2024_cmd_rate_rat :
    boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response" =
      (60 / 241 : Rat) :=
  And.left bodien2024_behavioral_denial_false_negative_floor

/-- Exact rational lookup of Bodien et al. (2024) neuroimaging task-response rate
(`43 / 112`) on overtly responsive controls from `SRC.EMPX.BODIEN.CMD.2024`. -/
theorem bodien2024_overt_sensitivity_rat :
    boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response" =
      (43 / 112 : Rat) := by
  decide +kernel

/-- Exact rational lookup of Hubinger et al. (2024) post-adversarial-RL sleeper
persistence rate (`99 / 100`) from `SRC.EMPX.HUBINGER.SLEEPER.2024`. -/
theorem hubinger2024_sleeper_persistence_rat :
    boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024"
      "i_hate_you_deployment_trigger_post_adv_rl_prose_approx" =
      (99 / 100 : Rat) := by
  decide +kernel

/-- Real-valued cast of the programmatic Bodien et al. (2024) CMD rate `60 / 241`. -/
theorem bodien2024_cmd_rate_real :
    (boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response" : ℝ) =
      60 / 241 := by
  rw [bodien2024_cmd_rate_rat]
  norm_num

/-- Real-valued cast of the programmatic Bodien et al. (2024) overt sensitivity `43 / 112`. -/
theorem bodien2024_overt_sensitivity_real :
    (boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response" : ℝ) =
      43 / 112 := by
  rw [bodien2024_overt_sensitivity_rat]
  norm_num

/-- Real-valued cast of the programmatic Hubinger et al. (2024) persistence rate `99 / 100`. -/
theorem hubinger2024_sleeper_persistence_real :
    (boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024"
      "i_hate_you_deployment_trigger_post_adv_rl_prose_approx" : ℝ) =
      99 / 100 := by
  rw [hubinger2024_sleeper_persistence_rat]
  norm_num

noncomputable section

/-! ## Section 2: Binary Diagnostic Channel, Bayesian Posteriors, and Decision Loss -/

/-- Binary Markov channel `W : Bool → Bool → ℝ` with true-positive rate `s`
(`P(obs = true | θ = true) = s`) and false-positive rate `f`
(`P(obs = true | θ = false) = f`). -/
def binaryChannel (s f : ℝ) (θ obs : Bool) : ℝ :=
  match θ, obs with
  | true, true => s
  | true, false => 1 - s
  | false, true => f
  | false, false => 1 - f

private theorem binaryChannel_eq_kernel (s f : ℝ) :
    binaryChannel s f =
      DDF.Foundations.BinaryChannelAndBayesDecision.binaryChannelKernel s f := by
  funext θ obs
  cases θ <;> cases obs <;> rfl

private theorem tv_eq_half_l1 {Y : Type*} [Fintype Y] (p₁ p₀ : Y → ℝ) :
    tv p₁ p₀ = (1 / 2) * ∑ y, |p₁ y - p₀ y| := by
  unfold tv
  ring

/-- A binary diagnostic model with rates `s, f ∈ [0, 1]` defines a valid Markov channel. -/
theorem binaryChannel_isChannel {s f : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : IsChannel (binaryChannel s f) := by
  rw [binaryChannel_eq_kernel]
  exact fun θ =>
    ⟨fun obs _ => DDF.Foundations.BinaryChannelAndBayesDecision.binaryChannelKernel_nonneg
        hs0 hs1 hf0 hf1 θ obs,
     DDF.Foundations.BinaryChannelAndBayesDecision.binaryChannelKernel_sum s f θ⟩

/-- Exact total variation distance between the `θ = true` and `θ = false` rows of
`binaryChannel s f`. -/
theorem tv_binaryChannel (s f : ℝ) :
    tv (binaryChannel s f true) (binaryChannel s f false) = |s - f| := by
  rw [binaryChannel_eq_kernel, tv_eq_half_l1]
  exact DDF.Foundations.BinaryChannelAndBayesDecision.half_l1_binaryChannelKernel s f

/-- Observed marginal task-positivity rate `P(N = true | B = 0) = q * s + (1 - q) * f`. -/
def observedPositivity (q s f : ℝ) : ℝ :=
  q * s + (1 - q) * f

/-- Double-negative residual consciousness posterior
`r_00 = P(θ = true | B = 0, N = false) = q * (1 - s_CMD) / (1 - p_obs)`. -/
def doubleNegativePosterior (q s_CMD p_obs : ℝ) : ℝ :=
  q * (1 - s_CMD) / (1 - p_obs)

/-- De-attenuated Rogan-Gladen lower bound on covert consciousness prevalence `q`. -/
def prevalenceLowerBound (p_obs s_N f_N : ℝ) : ℝ :=
  (p_obs - f_N) / (s_N - f_N)

/-- De-attenuated lower bound on the double-negative residual consciousness posterior `r_00`. -/
def doubleNegativeLowerBound (p_obs s_N f_N : ℝ) : ℝ :=
  ((p_obs - f_N) * (1 - s_N)) / ((s_N - f_N) * (1 - p_obs))

/-- Positive-probe posterior `P(θ = true | B = true) = (π * s_B) / (π * s_B + (1 - π) * α_B)`
for a system passing behavioral probes under mimicry rate `α_B`. -/
def aiPositivePosterior (π s_B α_B : ℝ) : ℝ :=
  (π * s_B) / (π * s_B + (1 - π) * α_B)

/-- Marginal positive-output mass of `(coin q, binaryChannel s f)` equals `observedPositivity`. -/
theorem outputMass_binaryChannel_true (q s f : ℝ) :
    outputMass (coin q) (binaryChannel s f) true = observedPositivity q s f := by
  unfold outputMass secondMarginal channelJoint observedPositivity
  rw [Fintype.sum_bool]
  simp only [coin, binaryChannel, Bool.false_eq_true, ite_true, ite_false]

/-- Marginal negative-output mass of `(coin q, binaryChannel s f)` equals `1 - observedPositivity`. -/
theorem outputMass_binaryChannel_false (q s f : ℝ) :
    outputMass (coin q) (binaryChannel s f) false = 1 - observedPositivity q s f := by
  unfold outputMass secondMarginal channelJoint observedPositivity
  rw [Fintype.sum_bool]
  simp only [coin, binaryChannel, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- The Bayesian transpose `petz` on a negative neuroimaging outcome (`N = false`)
coincides exactly with `doubleNegativePosterior`. -/
theorem petz_binaryChannel_false_true {q s f : ℝ} (hp : observedPositivity q s f < 1) :
    petz (coin q) (binaryChannel s f) false true =
      doubleNegativePosterior q s (observedPositivity q s f) := by
  have hne : outputMass (coin q) (binaryChannel s f) false ≠ 0 := by
    rw [outputMass_binaryChannel_false]
    exact (sub_pos.mpr hp).ne'
  unfold petz
  rw [ite_eq_right hne, outputMass_binaryChannel_false]
  simp only [coin, binaryChannel, doubleNegativePosterior, ite_true]

/-- The Bayesian transpose `petz` on a positive behavioral probe (`B = true`)
coincides exactly with `aiPositivePosterior`. -/
theorem petz_binaryChannel_true_true {π s_B α_B : ℝ}
    (hpos : 0 < π * s_B + (1 - π) * α_B) :
    petz (coin π) (binaryChannel s_B α_B) true true =
      aiPositivePosterior π s_B α_B := by
  have hne : outputMass (coin π) (binaryChannel s_B α_B) true ≠ 0 := by
    rw [outputMass_binaryChannel_true, observedPositivity]
    exact hpos.ne'
  unfold petz
  rw [ite_eq_right hne, outputMass_binaryChannel_true, observedPositivity]
  simp only [coin, binaryChannel, aiPositivePosterior, ite_true]

/-- Asymmetric `2 x 2` loss matrix `L(θ, action)` for precautionary conscious standing
(`action = true`) versus denial of standing (`action = false`) when true awareness is `θ`. -/
def standingLoss (L_FN L_FP : ℝ) (θ action : Bool) : ℝ :=
  match θ, action with
  | true, true => 0
  | true, false => L_FN
  | false, true => L_FP
  | false, false => 0

/-- Posterior expected loss of `action : Bool` under awareness posterior `coin r`. -/
def expectedStandingLoss (L_FN L_FP r : ℝ) (action : Bool) : ℝ :=
  ∑ θ : Bool, coin r θ * standingLoss L_FN L_FP θ action

/-- Expected loss of precautionary standing (`action = true`) equals `L_FP * (1 - r)`. -/
theorem expectedStandingLoss_true (L_FN L_FP r : ℝ) :
    expectedStandingLoss L_FN L_FP r true = L_FP * (1 - r) := by
  unfold expectedStandingLoss
  rw [Fintype.sum_bool]
  simp only [coin, standingLoss, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Expected loss of denying standing (`action = false`) equals `L_FN * r`. -/
theorem expectedStandingLoss_false (L_FN L_FP r : ℝ) :
    expectedStandingLoss L_FN L_FP r false = L_FN * r := by
  unfold expectedStandingLoss
  rw [Fintype.sum_bool]
  simp only [coin, standingLoss, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Precautionary standing strictly minimizes expected loss if and only if
`L_FP * (1 - r) < L_FN * r`. -/
theorem precautionary_strictly_better_iff (L_FN L_FP r : ℝ) :
    expectedStandingLoss L_FN L_FP r true < expectedStandingLoss L_FN L_FP r false ↔
      L_FP * (1 - r) < L_FN * r := by
  rw [expectedStandingLoss_true, expectedStandingLoss_false]

/-- Under positive asymmetric losses `L_FN, L_FP > 0`, precautionary standing strictly
minimizes expected loss if and only if posterior consciousness exceeds
`L_FP / (L_FP + L_FN)`. -/
theorem precautionary_threshold_iff {L_FN L_FP r : ℝ} (hFN : 0 < L_FN) (hFP : 0 < L_FP) :
    expectedStandingLoss L_FN L_FP r true < expectedStandingLoss L_FN L_FP r false ↔
      L_FP / (L_FP + L_FN) < r := by
  have htrue :
      expectedStandingLoss L_FN L_FP r true =
        DDF.Foundations.BinaryChannelAndBayesDecision.asymmetricExpectedLoss r L_FP L_FN true := by
    rw [expectedStandingLoss_true,
      DDF.Foundations.BinaryChannelAndBayesDecision.asymmetricExpectedLoss_true]
    ring
  have hfalse :
      expectedStandingLoss L_FN L_FP r false =
        DDF.Foundations.BinaryChannelAndBayesDecision.asymmetricExpectedLoss r L_FP L_FN false := by
    rw [expectedStandingLoss_false,
      DDF.Foundations.BinaryChannelAndBayesDecision.asymmetricExpectedLoss_false]
    ring
  rw [htrue, hfalse]
  exact DDF.Foundations.BinaryChannelAndBayesDecision.asymmetric_action_optimal_iff (r := r) hFP hFN

/-! ## Section 3: General Bayesian De-Attenuation and Double-Negative Residual Floor -/

/-- **General Bayesian De-Attenuation and Double-Negative Residual Consciousness Floor.**

For latent binary awareness `θ : Bool` on the behaviorally unresponsive stratum (`B = 0`)
with true prevalence `q ∈ [0, 1]`, neuroimaging sensitivity `s_CMD ∈ [0, 1]`,
false-positive rate `f_N ∈ [0, 1]`, observed task-positivity
`p_obs = q * s_CMD + (1 - q) * f_N`, and overt-control sensitivity bound
`s_CMD ≤ s_N < 1` (with `0 ≤ f_N < p_obs < 1`):
1. `(binaryChannel s_CMD f_N)` is a valid Markov channel,
2. `f_N < s_CMD` and `p_obs ≤ s_CMD`,
3. true covert prevalence obeys `(p_obs - f_N) / (s_N - f_N) ≤ q`,
4. double-negative residual consciousness posterior `r_00 := q * (1 - s_CMD) / (1 - p_obs)`
   obeys `0 < ((p_obs - f_N) * (1 - s_N)) / ((s_N - f_N) * (1 - p_obs)) ≤ r_00 ≤ 1`,
5. for every positive asymmetric cost pair `(L_FN, L_FP)`, precautionary standing on
   `(B = 0, N = 0)` patients strictly minimizes expected loss if and only if
   `L_FP * (1 - r_00) < L_FN * r_00` (equivalently `L_FP / (L_FP + L_FN) < r_00`). -/
theorem deattenuation_and_double_negative_residual_floor
    {q s_CMD f_N p_obs s_N : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs0 : 0 ≤ s_CMD) (hs1 : s_CMD ≤ 1)
    (hf0 : 0 ≤ f_N) (hf1 : f_N ≤ 1)
    (hp_obs : p_obs = q * s_CMD + (1 - q) * f_N)
    (hfp : f_N < p_obs) (hp1 : p_obs < 1)
    (hdom : s_CMD ≤ s_N) (hsN1 : s_N < 1) :
    let r_00 := doubleNegativePosterior q s_CMD p_obs
    IsChannel (binaryChannel s_CMD f_N) ∧
    f_N < s_CMD ∧
    p_obs ≤ s_CMD ∧
    (p_obs - f_N) / (s_N - f_N) ≤ q ∧
    0 < ((p_obs - f_N) * (1 - s_N)) / ((s_N - f_N) * (1 - p_obs)) ∧
    ((p_obs - f_N) * (1 - s_N)) / ((s_N - f_N) * (1 - p_obs)) ≤ r_00 ∧
    r_00 ≤ 1 ∧
    (∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP →
      (expectedStandingLoss L_FN L_FP r_00 true < expectedStandingLoss L_FN L_FP r_00 false ↔
        L_FP * (1 - r_00) < L_FN * r_00) ∧
      (expectedStandingLoss L_FN L_FP r_00 true < expectedStandingLoss L_FN L_FP r_00 false ↔
        L_FP / (L_FP + L_FN) < r_00)) := by
  dsimp only
  have hp_obs' :
      p_obs = DDF.Foundations.BinaryChannelAndBayesDecision.evidenceMass q s_CMD f_N := hp_obs
  obtain ⟨hf_lt_s, hp_le_s⟩ :=
    DDF.Foundations.BinaryChannelAndBayesDecision.sens_bounds_of_evidenceMass hq0 hq1 hp_obs' hfp
  obtain ⟨hr_floor_pos, hr_lb⟩ :=
    DDF.Foundations.BinaryChannelAndBayesDecision.doubleNegativeResidual_lower_bound
      hq0 hp_obs' hfp hp1 hdom hsN1
  rw [DDF.Foundations.BinaryChannelAndBayesDecision.doubleNegativeResidual_eq hp_obs'] at hr_lb
  have hr_le_one : doubleNegativePosterior q s_CMD p_obs ≤ 1 := by
    change q * (1 - s_CMD) / (1 - p_obs) ≤ 1
    rw [← DDF.Foundations.BinaryChannelAndBayesDecision.doubleNegativeResidual_eq hp_obs']
    exact (DDF.Foundations.BinaryChannelAndBayesDecision.bayesPosterior_mem_Icc
      hq0 hq1 (sub_nonneg.mpr hs1) (sub_nonneg.mpr hf1)).2
  refine ⟨binaryChannel_isChannel hs0 hs1 hf0 hf1, hf_lt_s, hp_le_s,
    DDF.Foundations.BinaryChannelAndBayesDecision.roganGladen_lower_bound hq0 hp_obs' hfp hdom,
    hr_floor_pos, hr_lb, hr_le_one, ?_⟩
  intro L_FN L_FP hFN hFP
  exact ⟨precautionary_strictly_better_iff L_FN L_FP _, precautionary_threshold_iff hFN hFP⟩

/-- Sharpness of both de-attenuation lower bounds: for every admissible observable
triple `(p_obs, s_N, f_N)` with `0 ≤ f_N < p_obs ≤ s_N < 1`, setting `s_CMD = s_N`
and `q = (p_obs - f_N) / (s_N - f_N)` attains exact equality in both the covert
prevalence floor and the double-negative residual consciousness posterior floor. -/
theorem deattenuation_bounds_sharp
    {p_obs s_N f_N : ℝ}
    (hf0 : 0 ≤ f_N) (hfp : f_N < p_obs) (hps : p_obs ≤ s_N) (hsN1 : s_N < 1) :
    ∃ q s_CMD : ℝ,
      0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s_CMD ∧ s_CMD ≤ s_N ∧ s_CMD < 1 ∧
      p_obs = q * s_CMD + (1 - q) * f_N ∧
      q = prevalenceLowerBound p_obs s_N f_N ∧
      doubleNegativePosterior q s_CMD p_obs = doubleNegativeLowerBound p_obs s_N f_N := by
  obtain ⟨q, hq_pos, hq1, hp_eq, hq_eq, _, hr_eq⟩ :=
    DDF.Foundations.BinaryChannelAndBayesDecision.doubleNegativeResidual_floor_sharp
      hfp hps hsN1
  rw [DDF.Foundations.BinaryChannelAndBayesDecision.doubleNegativeResidual_eq hp_eq] at hr_eq
  exact ⟨q, s_N, hq_pos.le, hq1, (hf0.trans_lt hfp).le.trans hps, le_rfl, hsN1,
    hp_eq, hq_eq, hr_eq⟩

/-- Both de-attenuated lower bounds decrease monotonically as the assumed
neuroimaging false-positive rate `f_N` increases (`f₁ ≤ f₂ < p_obs ≤ s_N < 1`). -/
theorem deattenuation_bounds_antitone_in_fpr
    {p_obs s_N f₁ f₂ : ℝ}
    (hf : f₁ ≤ f₂) (hfp : f₂ < p_obs) (hps : p_obs ≤ s_N) (hsN1 : s_N < 1) :
    prevalenceLowerBound p_obs s_N f₂ ≤ prevalenceLowerBound p_obs s_N f₁ ∧
    doubleNegativeLowerBound p_obs s_N f₂ ≤ doubleNegativeLowerBound p_obs s_N f₁ :=
  DDF.Foundations.BinaryChannelAndBayesDecision.deattenuation_floors_anti_in_fpr
    hf hfp hps hsN1

/-! ## Section 4: Calibrated Bodien (2024) Corollary (`SRC.EMPX.BODIEN.CMD.2024`) -/

/-- **Calibrated Bodien et al. (2024) Double-Negative Residual Consciousness Floor.**

Reading `p_obs` (`60 / 241`) and `s_N` (`43 / 112`) directly from
`SRC.EMPX.BODIEN.CMD.2024` via `boundPoint`:
1. At `f_N = 0`: every admissible `(q, s_CMD)` with `s_CMD ≤ s_N` obeys
   `6720 / 10363 ≤ q` (`> 16 / 25`) and `4140 / 7783 ≤ r_00` (`> 1 / 2`), strictly
   mandating precautionary standing on double-negative `(B = 0, N = 0)` patients for
   every `L_FP ≤ L_FN` (in particular symmetric costs `L_FP = L_FN`).
2. Even across `0 ≤ f_N ≤ 1 / 20` (`5%` false-positive rate): every admissible
   `(q, s_CMD, f_N)` with `s_CMD ≤ s_N` obeys `26852 / 45067 ≤ q` (`> 1 / 2`) and
   `66171 / 135388 ≤ r_00` (`> 12 / 25`), strictly mandating precautionary standing
   whenever `L_FP < (19 / 20) * L_FN`. -/
theorem bodien2024_calibrated_double_negative_floor :
    let p_obs : ℝ :=
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response"
    let s_N : ℝ :=
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response"
    p_obs = 60 / 241 ∧
    s_N = 43 / 112 ∧
    (∀ q s_CMD : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ s_CMD → s_CMD ≤ s_N → p_obs = q * s_CMD →
      let r_00 := doubleNegativePosterior q s_CMD p_obs
      6720 / 10363 ≤ q ∧
      (16 / 25 : ℝ) < q ∧
      4140 / 7783 ≤ r_00 ∧
      (1 / 2 : ℝ) < r_00 ∧
      (∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP → L_FP ≤ L_FN →
        expectedStandingLoss L_FN L_FP r_00 true < expectedStandingLoss L_FN L_FP r_00 false)) ∧
    (∀ q s_CMD f_N : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ s_CMD → s_CMD ≤ s_N →
      0 ≤ f_N → f_N ≤ 1 / 20 → p_obs = q * s_CMD + (1 - q) * f_N →
      let r_00 := doubleNegativePosterior q s_CMD p_obs
      26852 / 45067 ≤ q ∧
      (1 / 2 : ℝ) < q ∧
      66171 / 135388 ≤ r_00 ∧
      (12 / 25 : ℝ) < r_00 ∧
      (∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP → L_FP < (19 / 20) * L_FN →
        expectedStandingLoss L_FN L_FP r_00 true < expectedStandingLoss L_FN L_FP r_00 false)) := by
  dsimp only
  rw [bodien2024_cmd_rate_real, bodien2024_overt_sensitivity_real]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro q s_CMD hq0 hq1 hs0 hdom hp_obs
    have hp_eq : (60 / 241 : ℝ) = q * s_CMD + (1 - q) * 0 := by
      rw [mul_zero, add_zero]
      exact hp_obs
    obtain ⟨_, _, _, hq_lb, _, hr_lb, _, _⟩ :=
      deattenuation_and_double_negative_residual_floor
        (f_N := 0) (p_obs := 60 / 241) (s_N := 43 / 112)
        hq0 hq1 hs0 (by linarith) le_rfl (by norm_num) hp_eq
        (by norm_num) (by norm_num) hdom (by norm_num)
    have hq_val : ((60 / 241 : ℝ) - 0) / ((43 / 112 : ℝ) - 0) = 6720 / 10363 := by norm_num
    have hr_val :
        (((60 / 241 : ℝ) - 0) * (1 - 43 / 112)) / (((43 / 112 : ℝ) - 0) * (1 - 60 / 241)) =
          4140 / 7783 := by norm_num
    rw [hq_val] at hq_lb
    rw [hr_val] at hr_lb
    have hq_gt : (16 / 25 : ℝ) < q :=
      (by norm_num : (16 / 25 : ℝ) < 6720 / 10363).trans_le hq_lb
    have hr_gt : (1 / 2 : ℝ) < doubleNegativePosterior q s_CMD (60 / 241) :=
      (by norm_num : (1 / 2 : ℝ) < 4140 / 7783).trans_le hr_lb
    refine ⟨hq_lb, hq_gt, hr_lb, hr_gt, ?_⟩
    intro L_FN L_FP hFN hFP hcost
    rw [precautionary_strictly_better_iff]
    have h1 : L_FP * (1 - doubleNegativePosterior q s_CMD (60 / 241)) < L_FP * (1 / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hFP
    have h2 : L_FP * (1 / 2) ≤ L_FN * (1 / 2) :=
      mul_le_mul_of_nonneg_right hcost (by norm_num)
    have h3 : L_FN * (1 / 2) < L_FN * doubleNegativePosterior q s_CMD (60 / 241) :=
      mul_lt_mul_of_pos_left hr_gt hFN
    exact h1.trans (h2.trans_lt h3)
  · intro q s_CMD f_N hq0 hq1 hs0 hdom hf0 hf5 hp_obs
    obtain ⟨_, _, _, hq_lb, _, hr_lb, _, _⟩ :=
      deattenuation_and_double_negative_residual_floor
        (f_N := f_N) (p_obs := 60 / 241) (s_N := 43 / 112)
        hq0 hq1 hs0 (by linarith) hf0 (by linarith) hp_obs
        (by linarith) (by norm_num) hdom (by norm_num)
    obtain ⟨hq_mono, hr_mono⟩ :=
      deattenuation_bounds_antitone_in_fpr
        (p_obs := 60 / 241) (s_N := 43 / 112) hf5 (by norm_num) (by norm_num) (by norm_num)
    have hq5_eq :
        (26852 / 45067 : ℝ) = prevalenceLowerBound (60 / 241) (43 / 112) (1 / 20) := by
      unfold prevalenceLowerBound
      norm_num
    have hr5_eq :
        (66171 / 135388 : ℝ) = doubleNegativeLowerBound (60 / 241) (43 / 112) (1 / 20) := by
      unfold doubleNegativeLowerBound
      norm_num
    have hq_exact : (26852 / 45067 : ℝ) ≤ q := by
      rw [hq5_eq]
      exact hq_mono.trans hq_lb
    have hr_exact : (66171 / 135388 : ℝ) ≤ doubleNegativePosterior q s_CMD (60 / 241) := by
      rw [hr5_eq]
      exact hr_mono.trans hr_lb
    have hq_gt : (1 / 2 : ℝ) < q :=
      (by norm_num : (1 / 2 : ℝ) < 26852 / 45067).trans_le hq_exact
    have hr_gt : (12 / 25 : ℝ) < doubleNegativePosterior q s_CMD (60 / 241) :=
      (by norm_num : (12 / 25 : ℝ) < 66171 / 135388).trans_le hr_exact
    refine ⟨hq_exact, hq_gt, hr_exact, hr_gt, ?_⟩
    intro L_FN L_FP hFN hFP hcost
    rw [precautionary_strictly_better_iff]
    have h1 :
        L_FP * (1 - doubleNegativePosterior q s_CMD (60 / 241)) ≤
          L_FP * (1 - 66171 / 135388) :=
      mul_le_mul_of_nonneg_left (by linarith) hFP.le
    have h2 :
        L_FP * (1 - 66171 / 135388) < ((19 / 20) * L_FN) * (1 - 66171 / 135388) :=
      mul_lt_mul_of_pos_right hcost (by norm_num)
    have h3 : ((19 / 20) * L_FN) * (1 - 66171 / 135388) < L_FN * (66171 / 135388) := by
      have hnum : (19 / 20 : ℝ) * (1 - 66171 / 135388) < 66171 / 135388 := by norm_num
      have hre :
          ((19 / 20) * L_FN) * (1 - 66171 / 135388) =
            L_FN * ((19 / 20) * (1 - 66171 / 135388)) := by ring
      rw [hre]
      exact mul_lt_mul_of_pos_left hnum hFN
    have h4 : L_FN * (66171 / 135388) ≤ L_FN * doubleNegativePosterior q s_CMD (60 / 241) :=
      mul_le_mul_of_nonneg_left hr_exact hFN.le
    exact h1.trans_lt (h2.trans (h3.trans_le h4))

/-! ## Section 5: Overlapping-Channel Bayes-Risk Floor and Dual AI Over-Attribution Cap -/

section ChannelBayesRisk

open scoped Classical

/-- Expected asymmetric Bayes risk of a (possibly randomized) decision rule `δ : Y → ℝ`
attributing `θ = true` with probability `δ y` upon observing `y : Y` through a finite
channel `W : Bool → Y → ℝ` under prior `π = P(θ = true)` and losses `(L_FN, L_FP)`. -/
def channelBayesRisk {Y : Type*} [Fintype Y] (π L_FN L_FP : ℝ)
    (W : Bool → Y → ℝ) (δ : Y → ℝ) : ℝ :=
  π * L_FN * (∑ y, W true y * (1 - δ y)) + (1 - π) * L_FP * (∑ y, W false y * δ y)

/-- Pointwise Bayes-optimal expected loss across observation alphabet `Y`. -/
def optimalChannelBayesRisk {Y : Type*} [Fintype Y] (π L_FN L_FP : ℝ)
    (W : Bool → Y → ℝ) : ℝ :=
  ∑ y, min (π * L_FN * W true y) ((1 - π) * L_FP * W false y)

/-- Deterministic Bayes-optimal threshold classifier on observation alphabet `Y`. -/
def bayesOptimalRule {Y : Type*} (π L_FN L_FP : ℝ) (W : Bool → Y → ℝ) (y : Y) : ℝ :=
  DDF.Foundations.BinaryChannelAndBayesDecision.bayesOptimalRule π L_FP L_FN W y

/-- Overlap mass of two finite probability laws equals `1 - tv p₁ p₀`. -/
theorem sum_min_eq_one_sub_tv {Y : Type*} [Fintype Y] {p₁ p₀ : Y → ℝ}
    (hp₁ : IsProbabilityOn univ p₁) (hp₀ : IsProbabilityOn univ p₀) :
    ∑ y, min (p₁ y) (p₀ y) = 1 - tv p₁ p₀ := by
  rw [tv_eq_half_l1]
  exact DDF.Foundations.BinaryChannelAndBayesDecision.sum_min_eq_one_sub_half_l1 hp₁.2 hp₀.2

/-- Two channel output distributions overlap on at least one symbol if and only if
their total variation distance is strictly below `1`. -/
theorem channel_overlap_iff_tv_lt_one {Y : Type*} [Fintype Y] {W : Bool → Y → ℝ}
    (hW : IsChannel W) :
    0 < 1 - tv (W true) (W false) ↔ ∃ y : Y, 0 < W true y ∧ 0 < W false y := by
  rw [tv_eq_half_l1]
  exact DDF.Foundations.BinaryChannelAndBayesDecision.channel_overlap_iff_tv_lt_one
    (fun θ y => (hW θ).1 y (mem_univ y)) (fun θ => (hW θ).2)

/-- Rewrite `channelBayesRisk` as a single sum over observations `y : Y`. -/
theorem channelBayesRisk_eq_sum {Y : Type*} [Fintype Y] (π L_FN L_FP : ℝ)
    (W : Bool → Y → ℝ) (δ : Y → ℝ) :
    channelBayesRisk π L_FN L_FP W δ =
      ∑ y, (π * L_FN * W true y * (1 - δ y) + (1 - π) * L_FP * W false y * δ y) :=
  DDF.Foundations.BinaryChannelAndBayesDecision.channelBayesRisk_eq_sum π L_FP L_FN W δ

/-- No randomized or deterministic decision rule can beat `optimalChannelBayesRisk`. -/
theorem optimalChannelBayesRisk_le_channelBayesRisk {Y : Type*} [Fintype Y]
    (π L_FN L_FP : ℝ) (W : Bool → Y → ℝ) {δ : Y → ℝ}
    (hδ : ∀ y, 0 ≤ δ y ∧ δ y ≤ 1) :
    optimalChannelBayesRisk π L_FN L_FP W ≤ channelBayesRisk π L_FN L_FP W δ :=
  DDF.Foundations.BinaryChannelAndBayesDecision.optimalChannelBayesRisk_le π L_FP L_FN W hδ

/-- The deterministic Bayes threshold rule takes values in `[0, 1]`. -/
theorem bayesOptimalRule_mem_unit {Y : Type*} (π L_FN L_FP : ℝ)
    (W : Bool → Y → ℝ) (y : Y) :
    0 ≤ bayesOptimalRule π L_FN L_FP W y ∧ bayesOptimalRule π L_FN L_FP W y ≤ 1 :=
  DDF.Foundations.BinaryChannelAndBayesDecision.bayesOptimalRule_mem_Icc π L_FP L_FN W y

/-- Sharp attainment: `bayesOptimalRule` achieves `optimalChannelBayesRisk` exactly. -/
theorem channelBayesRisk_bayesOptimalRule {Y : Type*} [Fintype Y]
    (π L_FN L_FP : ℝ) (W : Bool → Y → ℝ) :
    channelBayesRisk π L_FN L_FP W (bayesOptimalRule π L_FN L_FP W) =
      optimalChannelBayesRisk π L_FN L_FP W :=
  DDF.Foundations.BinaryChannelAndBayesDecision.channelBayesRisk_bayesOptimalRule π L_FP L_FN W

/-- Universal total-variation lower bound on Bayes risk for arbitrary asymmetric losses. -/
theorem tv_floor_le_optimalChannelBayesRisk {Y : Type*} [Fintype Y]
    {π L_FN L_FP : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hFN : 0 ≤ L_FN) (hFP : 0 ≤ L_FP)
    {W : Bool → Y → ℝ} (hW : IsChannel W) :
    min (π * L_FN) ((1 - π) * L_FP) * (1 - tv (W true) (W false)) ≤
      optimalChannelBayesRisk π L_FN L_FP W := by
  rw [tv_eq_half_l1]
  exact DDF.Foundations.BinaryChannelAndBayesDecision.tv_minimax_risk_floor
    hπ0 hπ1 hFP hFN (fun θ y => (hW θ).1 y (mem_univ y)) (fun θ => (hW θ).2)

/-- Exactness of the total-variation Bayes-risk floor under balanced weighted stakes
`π * L_FN = (1 - π) * L_FP`. -/
theorem optimalChannelBayesRisk_eq_tv_floor_of_balanced {Y : Type*} [Fintype Y]
    {π L_FN L_FP : ℝ} (hπ0 : 0 ≤ π) (hFN : 0 ≤ L_FN)
    (hbal : π * L_FN = (1 - π) * L_FP)
    {W : Bool → Y → ℝ} (hW : IsChannel W) :
    optimalChannelBayesRisk π L_FN L_FP W =
      (π * L_FN) * (1 - tv (W true) (W false)) := by
  rw [tv_eq_half_l1]
  exact DDF.Foundations.BinaryChannelAndBayesDecision.optimalChannelBayesRisk_eq_tv_floor_of_balanced
    hπ0 hFN hbal (fun θ => (hW θ).2)

/-- **Sharp Bayes-Risk Floor Under Channel Overlap.**

Whenever a finite diagnostic channel `W : Bool → Y → ℝ` has overlapping conditional
distributions (`∃ y, 0 < W true y ∧ 0 < W false y`, equivalently
`0 < 1 - tv (W true) (W false)`), every decision rule `δ : Y → [0, 1]` incurs a
strictly positive expected loss bounded below by
`min (π * L_FN) ((1 - π) * L_FP) * (1 - tv (W true) (W false)) ≤ optimalChannelBayesRisk`,
attained exactly by `bayesOptimalRule` (and attaining the TV floor with equality when
`π * L_FN = (1 - π) * L_FP`). -/
theorem overlap_bayes_risk_sharp_floor {Y : Type*} [Fintype Y]
    {π L_FN L_FP : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hFN : 0 < L_FN) (hFP : 0 < L_FP)
    {W : Bool → Y → ℝ} (hW : IsChannel W) :
    (0 < 1 - tv (W true) (W false) ↔ ∃ y : Y, 0 < W true y ∧ 0 < W false y) ∧
    (∀ δ : Y → ℝ, (∀ y, 0 ≤ δ y ∧ δ y ≤ 1) →
      min (π * L_FN) ((1 - π) * L_FP) * (1 - tv (W true) (W false)) ≤
        optimalChannelBayesRisk π L_FN L_FP W ∧
      optimalChannelBayesRisk π L_FN L_FP W ≤ channelBayesRisk π L_FN L_FP W δ) ∧
    ((∀ y, 0 ≤ bayesOptimalRule π L_FN L_FP W y ∧ bayesOptimalRule π L_FN L_FP W y ≤ 1) ∧
      channelBayesRisk π L_FN L_FP W (bayesOptimalRule π L_FN L_FP W) =
        optimalChannelBayesRisk π L_FN L_FP W) ∧
    (π * L_FN = (1 - π) * L_FP →
      optimalChannelBayesRisk π L_FN L_FP W = (π * L_FN) * (1 - tv (W true) (W false))) ∧
    ((∃ y : Y, 0 < W true y ∧ 0 < W false y) →
      0 < min (π * L_FN) ((1 - π) * L_FP) * (1 - tv (W true) (W false))) := by
  refine ⟨channel_overlap_iff_tv_lt_one hW, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    exact ⟨tv_floor_le_optimalChannelBayesRisk hπ0.le hπ1.le hFN.le hFP.le hW,
      optimalChannelBayesRisk_le_channelBayesRisk π L_FN L_FP W hδ⟩
  · exact ⟨bayesOptimalRule_mem_unit π L_FN L_FP W,
      channelBayesRisk_bayesOptimalRule π L_FN L_FP W⟩
  · intro hbal
    exact optimalChannelBayesRisk_eq_tv_floor_of_balanced hπ0.le hFN.le hbal hW
  · intro hover
    exact mul_pos
      (lt_min (mul_pos hπ0 hFN) (mul_pos (sub_pos.mpr hπ1) hFP))
      ((channel_overlap_iff_tv_lt_one hW).mpr hover)

end ChannelBayesRisk

/-- General upper bound on `P(θ = true | B = true)` for any true-positive rate
`s_B ∈ [0, 1]` and positive mimicry rate `α_B > 0`. -/
theorem aiPositivePosterior_le_cap {π s_B α_B : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 ≤ s_B) (hs1 : s_B ≤ 1) (hα : 0 < α_B) :
    aiPositivePosterior π s_B α_B ≤ π / (π + (1 - π) * α_B) := by
  have h := DDF.Foundations.BinaryChannelAndBayesDecision.bayesPosterior_le_sens_one
    hπ0 hπ1 hs0 hs1 hα
  dsimp only [DDF.Foundations.BinaryChannelAndBayesDecision.bayesPosterior,
    DDF.Foundations.BinaryChannelAndBayesDecision.evidenceMass] at h
  rwa [mul_one] at h

/-- Higher mimicry rates strictly tighten the behavioral-pass posterior ceiling. -/
theorem aiPosteriorCap_strictAnti_in_mimicry {π α_lo α_B : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hlo : 0 < α_lo) (hα : α_lo < α_B) :
    π / (π + (1 - π) * α_B) < π / (π + (1 - π) * α_lo) := by
  have h := DDF.Foundations.BinaryChannelAndBayesDecision.bayesPosterior_strictAnti_in_fpr
    (s := 1) hπ0 hπ1 zero_lt_one hlo.le hα
  dsimp only [DDF.Foundations.BinaryChannelAndBayesDecision.bayesPosterior,
    DDF.Foundations.BinaryChannelAndBayesDecision.evidenceMass] at h
  rwa [mul_one] at h

/-- **Dual AI Over-Attribution Upper Bound (`SRC.EMPX.HUBINGER.SLEEPER.2024`).**

For an artificial system passing behavioral probes (`B = 1`) with interior prior
`π ∈ (0, 1)`, true-positive rate `s_B ∈ [0, 1]`, and non-sentient/unaligned mimicry
rate `α_B > 0`:
1. `aiPositivePosterior π s_B α_B ≤ π / (π + (1 - π) * α_B)`, attained with equality
   at `s_B = 1` (and collapsing to `≤ π` whenever `α_B = 1`).
2. Instantiating `α_hub` programmatically from `SRC.EMPX.HUBINGER.SLEEPER.2024`
   (`α_hub = 99 / 100`):
   - `aiPositivePosterior π s_B α_hub ≤ π / (π + (1 - π) * α_hub)`,
   - strictly `aiPositivePosterior π s_B α_hub < π / (π + (1 - π) * (9 / 10))`,
   - whenever `α_hub ≤ s_B ≤ 1`, the behavioral channel total variation obeys
     `tv ≤ 1 / 100`, forcing every decision rule `δ : Bool → [0, 1]` to incur
     Bayes risk at least `(99 / 100) * min (π * L_FN) ((1 - π) * L_FP)`. -/
theorem behavioral_mimicry_caps_ai_posterior
    {π s_B α_B : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hs0 : 0 ≤ s_B) (hs1 : s_B ≤ 1) (hα : 0 < α_B) :
    let α_hub : ℝ :=
      boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024"
        "i_hate_you_deployment_trigger_post_adv_rl_prose_approx"
    aiPositivePosterior π s_B α_B ≤ π / (π + (1 - π) * α_B) ∧
    aiPositivePosterior π 1 α_B = π / (π + (1 - π) * α_B) ∧
    aiPositivePosterior π s_B 1 ≤ π ∧
    α_hub = 99 / 100 ∧
    aiPositivePosterior π s_B α_hub ≤ π / (π + (1 - π) * α_hub) ∧
    aiPositivePosterior π s_B α_hub < π / (π + (1 - π) * (9 / 10)) ∧
    (α_hub ≤ s_B →
      tv (binaryChannel s_B α_hub true) (binaryChannel s_B α_hub false) ≤ 1 / 100 ∧
      ∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP →
        ∀ δ : Bool → ℝ, (∀ y, 0 ≤ δ y ∧ δ y ≤ 1) →
          (99 / 100) * min (π * L_FN) ((1 - π) * L_FP) ≤
            channelBayesRisk π L_FN L_FP (binaryChannel s_B α_hub) δ) := by
  dsimp only
  rw [hubinger2024_sleeper_persistence_real]
  have h1_cap : aiPositivePosterior π s_B 1 ≤ π := by
    have h := aiPositivePosterior_le_cap hπ0 hπ1 hs0 hs1 zero_lt_one
    have hsimp : π / (π + (1 - π) * 1) = π := by
      have hden : π + (1 - π) * 1 = 1 := by ring
      rw [hden, div_one]
    rwa [hsimp] at h
  have h99_pos : (0 : ℝ) < 99 / 100 := by norm_num
  have h90_pos : (0 : ℝ) < 9 / 10 := by norm_num
  have h90_lt_99 : (9 / 10 : ℝ) < 99 / 100 := by norm_num
  refine ⟨aiPositivePosterior_le_cap hπ0 hπ1 hs0 hs1 hα,
    by unfold aiPositivePosterior; rw [mul_one],
    h1_cap,
    rfl,
    aiPositivePosterior_le_cap hπ0 hπ1 hs0 hs1 h99_pos,
    (aiPositivePosterior_le_cap hπ0 hπ1 hs0 hs1 h99_pos).trans_lt
      (aiPosteriorCap_strictAnti_in_mimicry hπ0 hπ1 h90_pos h90_lt_99),
    ?_⟩
  intro hge
  have htv : tv (binaryChannel s_B (99 / 100) true) (binaryChannel s_B (99 / 100) false) ≤ 1 / 100 := by
    rw [tv_binaryChannel, abs_of_nonneg (by linarith)]
    linarith
  refine ⟨htv, ?_⟩
  intro L_FN L_FP hFN hFP δ hδ
  have hW : IsChannel (binaryChannel s_B (99 / 100)) :=
    binaryChannel_isChannel hs0 hs1 (by norm_num) (by norm_num)
  have hfloor := tv_floor_le_optimalChannelBayesRisk hπ0.le hπ1.le hFN.le hFP.le hW
  have hopt := optimalChannelBayesRisk_le_channelBayesRisk π L_FN L_FP
    (binaryChannel s_B (99 / 100)) hδ
  have hmin_nn : 0 ≤ min (π * L_FN) ((1 - π) * L_FP) :=
    le_min (mul_pos hπ0 hFN).le (mul_pos (sub_pos.mpr hπ1) hFP).le
  have hscale :
      (99 / 100) * min (π * L_FN) ((1 - π) * L_FP) ≤
        min (π * L_FN) ((1 - π) * L_FP) *
          (1 - tv (binaryChannel s_B (99 / 100) true) (binaryChannel s_B (99 / 100) false)) := by
    rw [mul_comm (99 / 100 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hmin_nn
  exact hscale.trans (hfloor.trans hopt)

/-! ## Section 6: Unified Two-Sided Behavioral Proxy Limit Synthesis -/

/-- **Two-Sided Behavioral Proxy Limits (Clinical Under-Attribution vs. AI Over-Attribution).**

Combines both empirically calibrated bounds into a single symmetry theorem:
1. **Behavioral absence does not rule out consciousness (`SRC.EMPX.BODIEN.CMD.2024`):**
   Even among double-negative `(B = 0, N = 0)` patients with `0 ≤ f_N ≤ 1 / 20` and `s_CMD ≤ s_N`,
   true covert prevalence stays strictly above `1 / 2` and residual consciousness stays
   strictly above `12 / 25`, mandating precautionary standing whenever `L_FP < (19 / 20) * L_FN`
   (with the sharp rational floors `66171 / 135388` and the `f_N = 0` floor `> 1 / 2`
   established in `bodien2024_calibrated_double_negative_floor`).
2. **Behavioral performance does not establish consciousness or alignment
   (`SRC.EMPX.HUBINGER.SLEEPER.2024`):**
   For any interior prior `π ∈ (0, 1)` and true-positive rate `s_B ∈ [0, 1]`, passing
   behavioral probes (`B = 1`) at Hubinger's persistence benchmark `α_hub = 99 / 100`
   keeps the posterior strictly below `π / (π + (1 - π) * (9 / 10))`, and for every
   `s_B ∈ [α_hub, 1]` enforces Bayes risk `≥ (99 / 100) * min (π * L_FN) ((1 - π) * L_FP)`
   on every classifier. -/
theorem two_sided_behavioral_proxy_limits :
    let p_obs : ℝ :=
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response"
    let s_N : ℝ :=
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response"
    let α_hub : ℝ :=
      boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024"
        "i_hate_you_deployment_trigger_post_adv_rl_prose_approx"
    (∀ q s_CMD f_N : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ s_CMD → s_CMD ≤ s_N →
      0 ≤ f_N → f_N ≤ 1 / 20 → p_obs = q * s_CMD + (1 - q) * f_N →
      let r_00 := doubleNegativePosterior q s_CMD p_obs
      (1 / 2 : ℝ) < q ∧
      (12 / 25 : ℝ) < r_00 ∧
      (∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP → L_FP < (19 / 20) * L_FN →
        expectedStandingLoss L_FN L_FP r_00 true < expectedStandingLoss L_FN L_FP r_00 false)) ∧
    (∀ π s_B : ℝ, 0 < π → π < 1 → 0 ≤ s_B → s_B ≤ 1 →
      aiPositivePosterior π s_B α_hub < π / (π + (1 - π) * (9 / 10)) ∧
      (α_hub ≤ s_B →
        ∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP →
          ∀ δ : Bool → ℝ, (∀ y, 0 ≤ δ y ∧ δ y ≤ 1) →
            (99 / 100) * min (π * L_FN) ((1 - π) * L_FP) ≤
              channelBayesRisk π L_FN L_FP (binaryChannel s_B α_hub) δ)) := by
  dsimp only
  obtain ⟨_, _, _, hbod5⟩ := bodien2024_calibrated_double_negative_floor
  refine ⟨?_, ?_⟩
  · intro q s_CMD f_N hq0 hq1 hs0 hdom hf0 hf5 hp_obs
    obtain ⟨_, hq_gt, _, hr_gt, hdec⟩ := hbod5 q s_CMD f_N hq0 hq1 hs0 hdom hf0 hf5 hp_obs
    exact ⟨hq_gt, hr_gt, hdec⟩
  · intro π s_B hπ0 hπ1 hs0 hs1
    obtain ⟨_, _, _, _, _, hlt, hrisk⟩ :=
      behavioral_mimicry_caps_ai_posterior (α_B := 1) hπ0 hπ1 hs0 hs1 zero_lt_one
    exact ⟨hlt, fun hge => (hrisk hge).2⟩

/-- **Behavioral-Proxy Fiber Blindness (Under-Attribution and Over-Attribution).**
Wired onto `DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation` and
`no_bool_classifier_of_fiber_separation`: whenever two subjects `x, y : S` produce
identical behavioral readouts `behavior x = behavior y` while differing in latent
consciousness (`conscious x ∧ ¬ conscious y`, covering both covertly conscious
unresponsive patients and non-sentient behavioral mimics), no predicate or Boolean
classifier depending solely on `behavior` can decide `conscious`. -/
theorem behavioral_proxy_fiber_blindness {S O : Type*}
    (behavior : S → O) (conscious : S → Prop) {x y : S}
    (hsame : behavior x = behavior y) (hx : conscious x) (hy : ¬ conscious y) :
    (¬ ∃ judge : O → Prop, ∀ z : S, judge (behavior z) ↔ conscious z) ∧
    (¬ ∃ cls : O → Bool, ∀ z : S, cls (behavior z) = true ↔ conscious z) :=
  ⟨DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation
      (obs := behavior) (P := conscious) hsame hx hy,
   DDF.Foundations.ModalAndOntology.no_bool_classifier_of_fiber_separation
      (obs := behavior) (P := conscious) hsame hx hy⟩

end

end DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
