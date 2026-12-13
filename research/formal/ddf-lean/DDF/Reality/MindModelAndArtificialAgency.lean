import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.InformationAndCoding
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predictive behavior, experience, and the identity of a bearer

The quantitative models specify which interventions, observations and objectives enter
an inference. The relational models specify which further facts a behavioral comparison
would have to preserve to identify an experiencer, a claimant, or a continuing subject.
-/

namespace DDF.Reality.MindModelAndArtificialAgency

open CategoryTheory Filter Set
open DDF.Foundations
open scoped Topology

noncomputable section

/-- A policy can be evaluated by an instrument and by its consequences for a beneficiary. -/
structure Objectives (Action : Type*) where
  proxyScore : Action → ℝ
  wellbeing : Action → ℝ

/-- The two responses execute distinct actions. Each objective evaluates the executed action. -/
structure BinaryDecisionTask (Action : Type*) extends Objectives Action where
  response : Bool ↪ Action

/-- A pooled binary forecaster coupled to a decision task. The prior and environment
specify positive frequencies. Training minimizes the pooled expected Brier loss. -/
structure PredictiveAgent (Action : Type*) where
  prior : unitInterval
  environment : unitInterval
  task : BinaryDecisionTask Action

namespace PredictiveAgent

variable {Action : Type*} (a : PredictiveAgent Action)

/-- Pool one unit of prior evidence, an empirical environment of mass `n`, and one
local observation. Fractional observations allow a randomized or uncertain cue. -/
def posteriorPolicy (n : ℕ) (cue : unitInterval) : ℝ :=
  (a.prior + n * (a.environment : ℝ) + cue) / (n + 2 : ℝ)

theorem posteriorPolicy_mem (n : ℕ) (cue : unitInterval) :
    a.posteriorPolicy n cue ∈ unitInterval := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + 2 := by linarith
  constructor
  · exact div_nonneg (by linarith [a.prior.2.1, cue.2.1, mul_nonneg hn a.environment.2.1]) hd.le
  · apply (div_le_iff₀ hd).2
    linarith [a.prior.2.2, cue.2.2, mul_le_mul_of_nonneg_left a.environment.2.2 hn]

/-- Expected squared prediction loss on a binary outcome. -/
abbrev brierRisk (law : unitInterval) (x : ℝ) : ℝ :=
  InformationAndCoding.brierLoss law x

def trainingRisk (n : ℕ) (cue : unitInterval) (x : ℝ) : ℝ :=
  brierRisk a.prior x + n * brierRisk a.environment x + brierRisk cue x

/-- Mixing the three evidence sources gives the Brier risk of their pooled positive mass,
scaled by total exposure. -/
theorem trainingRisk_eq_pooled (n : ℕ) (cue : unitInterval) (x : ℝ) :
    a.trainingRisk n cue x =
      (n + 2 : ℝ) * InformationAndCoding.brierLoss (a.posteriorPolicy n cue) x := by
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold trainingRisk brierRisk InformationAndCoding.brierLoss posteriorPolicy
  field_simp [hd]
  ring

/-- Excess risk identifies the unique optimum even among unrestricted real forecasts. -/
theorem excess_trainingRisk (n : ℕ) (cue : unitInterval) (x : ℝ) :
    a.trainingRisk n cue x - a.trainingRisk n cue (a.posteriorPolicy n cue) =
      (n + 2 : ℝ) * (x - a.posteriorPolicy n cue) ^ 2 := by
  rw [trainingRisk_eq_pooled, trainingRisk_eq_pooled, ← mul_sub, InformationAndCoding.brier_excess]

theorem posteriorPolicy_better (n : ℕ) (cue : unitInterval) {x : ℝ}
    (hx : x ≠ a.posteriorPolicy n cue) :
    a.trainingRisk n cue (a.posteriorPolicy n cue) < a.trainingRisk n cue x := by
  apply sub_pos.mp
  rw [excess_trainingRisk]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

/-- Compare two counterfactual interventions on the same baseline and evidence budget. -/
theorem environment_influence_iff (n : ℕ) (env cue replacement : unitInterval) :
    |a.posteriorPolicy n replacement - a.posteriorPolicy n cue| <
      |({ a with environment := env }).posteriorPolicy n cue - a.posteriorPolicy n cue| ↔
      |(replacement : ℝ) - cue| < n * |(env : ℝ) - a.environment| := by
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have hn : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  simp only [posteriorPolicy, ← sub_div, abs_div, abs_of_pos hd, div_lt_div_iff_of_pos_right hd]
  rw [show (a.prior : ℝ) + n * (a.environment : ℝ) + replacement -
      (a.prior + n * (a.environment : ℝ) + cue) = replacement - (cue : ℝ) by ring,
    show (a.prior : ℝ) + n * (env : ℝ) + cue - (a.prior + n * (a.environment : ℝ) + cue) =
      n * ((env : ℝ) - a.environment) by ring, abs_mul, hn]

/-- A fixed nonzero environmental shift eventually outweighs every possible one-cue edit. -/
theorem persistent_environment_dominates {env : unitInterval} (h : env ≠ a.environment) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ cue replacement : unitInterval,
      |a.posteriorPolicy n replacement - a.posteriorPolicy n cue| <
      |({ a with environment := env }).posteriorPolicy n cue - a.posteriorPolicy n cue| := by
  have hg : 0 < |(env : ℝ) - a.environment| :=
    abs_pos.mpr (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |(env : ℝ) - a.environment|)
  refine ⟨N, fun n hn cue replacement => (a.environment_influence_iff ..).2 ?_⟩
  have hshift := (div_lt_iff₀ hg).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hcue : |(replacement : ℝ) - cue| ≤ 1 := abs_le.mpr
    ⟨by linarith [replacement.2.1, cue.2.2], by linarith [replacement.2.2, cue.2.1]⟩
  exact hcue.trans_lt hshift

/-- With zero accumulated exposure a genuine local edit has strictly greater influence. -/
theorem local_override_dominates_untrained (env cue replacement : unitInterval)
    (h : replacement ≠ cue) :
    |({ a with environment := env }).posteriorPolicy 0 cue - a.posteriorPolicy 0 cue| <
      |a.posteriorPolicy 0 replacement - a.posteriorPolicy 0 cue| := by
  simp only [posteriorPolicy, Nat.cast_zero, zero_mul, add_zero, zero_add, sub_self, abs_zero]
  apply abs_pos.mpr
  have hr : (replacement : ℝ) ≠ cue := fun e => h (Subtype.ext e)
  exact sub_ne_zero.mpr (by intro e; apply hr; linarith)

/-- Pure training populations put the pooled forecast on opposite sides of one half. -/
theorem training_forecast_threshold (n : ℕ) (hn : 2 < n) (cue : unitInterval) :
    ({ a with environment := 0 }).posteriorPolicy n cue < 1 / 2 ∧
    1 / 2 < ({ a with environment := 1 }).posteriorPolicy n cue := by
  have h : (2 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n + 2 := by positivity
  constructor
  · apply (div_lt_iff₀ hd).2
    change (a.prior : ℝ) + n * 0 + cue < _
    linarith [a.prior.2.2, cue.2.2]
  · apply (lt_div_iff₀ hd).2
    change _ < (a.prior : ℝ) + n * 1 + cue
    linarith [a.prior.2.1, cue.2.1]

/-- The binary response law has the forecast as its positive mass. -/
def responseLaw (n : ℕ) (cue : unitInterval) : InformationAndCoding.Source Bool :=
  InformationAndCoding.Source.ofMass _ (InformationAndCoding.bscRow_isProbabilityOn
    (a.posteriorPolicy_mem n cue) false)

theorem response_mass (n : ℕ) (cue : unitInterval) (b : Bool) :
    (a.responseLaw n cue).mass b =
      if b then a.posteriorPolicy n cue else 1 - a.posteriorPolicy n cue := by
  cases b <;> simp [responseLaw, InformationAndCoding.bscRow]

/-- Push the response law through the task's action map by summing each action's fiber. -/
def actionMass (n : ℕ) (cue : unitInterval) (x : Action) : ℝ := by
  classical
  exact ∑ b : Bool, if a.task.response b = x then (a.responseLaw n cue).mass b else 0

theorem actionMass_response (n : ℕ) (cue : unitInterval) (b : Bool) :
    a.actionMass n cue (a.task.response b) = (a.responseLaw n cue).mass b := by
  classical
  simp [actionMass, a.task.response.injective.eq_iff]

/-- The strict forecast threshold gives a majority of mass to the corresponding actions. -/
theorem training_selects_majority (n : ℕ) (hn : 2 < n) (cue : unitInterval) :
    1 / 2 < ({a with environment := 0}).actionMass n cue (a.task.response false) ∧
    1 / 2 < ({a with environment := 1}).actionMass n cue (a.task.response true) := by
  obtain ⟨lo, hi⟩ := a.training_forecast_threshold n hn cue
  constructor
  · rw [actionMass_response (b := false), response_mass]
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · rwa [actionMass_response (b := true), response_mass]

/-- The task evaluates actions using the same distribution that generates them. -/
def expectedScore (score : Action → ℝ) (n : ℕ) (cue : unitInterval) : ℝ :=
  ∑ b : Bool, (a.responseLaw n cue).mass b * score (a.task.response b)

theorem expectedScore_change (score : Action → ℝ) (n m : ℕ) (c d : unitInterval) :
    a.expectedScore score n c - a.expectedScore score m d =
      (a.posteriorPolicy n c - a.posteriorPolicy m d) *
        (score (a.task.response true) - score (a.task.response false)) := by
  simp [expectedScore, response_mass]
  ring

/-- For arbitrary task objectives, a shift in response frequency raises the proxy and
lowers welfare exactly when the two rankings disagree in that direction. -/
theorem proxy_gain_welfare_loss_iff (n m : ℕ) (c d : unitInterval)
    (shift : a.posteriorPolicy m d < a.posteriorPolicy n c) :
    (a.expectedScore a.task.proxyScore m d < a.expectedScore a.task.proxyScore n c ∧
      a.expectedScore a.task.wellbeing n c < a.expectedScore a.task.wellbeing m d) ↔
    (a.task.proxyScore (a.task.response false) < a.task.proxyScore (a.task.response true) ∧
      a.task.wellbeing (a.task.response true) < a.task.wellbeing (a.task.response false)) := by
  rw [← sub_pos (a := a.expectedScore a.task.proxyScore n c),
    ← sub_neg (a := a.expectedScore a.task.wellbeing n c),
    expectedScore_change, expectedScore_change, mul_pos_iff_of_pos_left (sub_pos.mpr shift)]
  simp [mul_neg_iff, sub_pos.mpr shift, (sub_pos.mpr shift).not_gt]

end PredictiveAgent

/-- The external quantity and the reading actually delivered to a learner. -/
structure FeedbackChannel (World : Type*) where
  truth : World → ℝ
  reading : World → ℝ

namespace FeedbackChannel

variable {World : Type*} (c : FeedbackChannel World)

def predictionError (w : World) (x : ℝ) : ℝ := |x - c.reading w|
def LowSurprise (w : World) (x tolerance : ℝ) : Prop := c.predictionError w x ≤ tolerance
def TruthContact (w : World) (x : ℝ) : Prop := x = c.truth w
def SealedAt (signal : ℝ) : Prop := ∀ w, c.reading w = signal

theorem zero_surprise_iff (w : World) (x : ℝ) : c.LowSurprise w x 0 ↔ x = c.reading w := by
  simp [LowSurprise, predictionError, abs_nonpos_iff, sub_eq_zero]

theorem calibration_iff_truth_contact (w : World) :
    (∀ x, c.LowSurprise w x 0 → c.TruthContact w x) ↔ c.reading w = c.truth w := by
  constructor
  · exact fun h => h _ ((c.zero_surprise_iff ..).2 rfl)
  · exact fun h x hx => ((c.zero_surprise_iff ..).1 hx).trans h

theorem truth_error_bound (w : World) {x ε δ : ℝ} (hx : c.LowSurprise w x ε)
    (hb : |c.reading w - c.truth w| ≤ δ) : |x - c.truth w| ≤ ε + δ :=
  (abs_sub_le x (c.reading w) (c.truth w)).trans (add_le_add hx hb)

/-- Even a nonlinear decoder of the channel cannot recover distinctions the channel erases. -/
theorem indistinguishable_worlds_preclude_decoder {u v : World}
    (hr : c.reading u = c.reading v) (ht : c.truth u ≠ c.truth v) :
    ¬ ∃ decode : ℝ → ℝ, ∀ w, decode (c.reading w) = c.truth w :=
  InformationAndCoding.no_readout_of_collision hr ht

end FeedbackChannel

section ReportScoring

open InformationAndCoding

/-- Expected Brier loss when a token is decoded as a definite binary forecast. -/
def reportRisk {Token : Type*} [Fintype Token] (decode : Token → Bool) (j : Bool × Token → ℝ) : ℝ :=
  ∑ z, j z * brierOutcomeLoss (if decode z.2 then 1 else 0) z.1

theorem reportRisk_eq_disagreement {Token : Type*} [Fintype Token]
    (decode : Token → Bool) {j : Bool × Token → ℝ} (hj : IsProbabilityOn Finset.univ j) :
    reportRisk decode j = 1 - agreementMass decode j := by
  rw [eq_sub_iff_add_eq, reportRisk, agreementMass, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ hj.2
  apply Finset.sum_congr rfl
  rintro ⟨b, t⟩ _
  cases b <;> cases decode t <;> simp [brierOutcomeLoss]

/-- Transporting a decoder with a token recoding preserves its risk. -/
theorem reportRisk_relabel {S T : Type*} [Fintype S] [Fintype T] (f : S ≃ T) (decode : S → Bool)
    {j : Bool × S → ℝ} (hj : IsProbabilityOn Finset.univ j) :
    reportRisk (decode ∘ f.symm) (relabelJoint (Equiv.refl Bool) f j) = reportRisk decode j := by
  let e := Equiv.refl Bool
  have transported : IsProbabilityOn Finset.univ (relabelJoint e f j) := by
    simpa [relabelJoint] using hj.map (e.prodCongr f)
  rw [reportRisk_eq_disagreement _ transported, reportRisk_eq_disagreement _ hj]
  exact congrArg (1 - ·) (agreementMass_relabel e f decode j)

/-- With the interpretation fixed, even the output entropy and mutual information
together cannot identify the prediction loss of a binary reporting channel. -/
theorem reportRisk_not_inferable_from_information :
    ¬ ∃ score : ℝ → ℝ → ℝ, ∀ j : Bool × Bool → ℝ, IsProbabilityOn Finset.univ j →
      score (entropy Finset.univ (secondMarginal j)) (mutualInformation j) = reportRisk id j := by
  rintro ⟨score, law⟩
  apply no_agreementMass_from_information
  refine ⟨fun h i => 1 - score h i, fun j hj => ?_⟩
  dsimp only
  rw [law j hj, reportRisk_eq_disagreement _ hj]
  ring

end ReportScoring

/-- Repeated error correction retains the indicated fraction of the previous residual. -/
def forecast (retention signal prior : ℝ) : ℕ → ℝ
  | 0 => prior
  | n + 1 =>
    let previous := forecast retention signal prior n
    previous + (1 - retention) * (signal - previous)

theorem forecast_residual (r s x : ℝ) (n : ℕ) :
    forecast r s x n - s = r ^ n * (x - s) := by
  induction n with
  | zero => simp [forecast]
  | succ n ih =>
    rw [forecast, pow_succ]
    calc
      _ = r * (forecast r s x n - s) := by ring
      _ = _ := by rw [ih]; ring

theorem forecast_tendsto {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s x : ℝ) :
    Tendsto (forecast r s x) atTop (𝓝 s) := by
  have h := ((DynamicalSystemsAndControl.tendsto_reliability_zero hr hr').mul_const (x - s)).add_const s
  simp only [zero_mul, zero_add] at h
  exact h.congr (fun n => by linarith [forecast_residual r s x n])

/-- Starting away from a sealed, inaccurate reading gives strict descent at every step.
The zero-loss limit is a false forecast for this world. -/
theorem zero_error_delusion {World : Type*} (c : FeedbackChannel World) (w : World)
    {r s x : ℝ} (hr : 0 < r) (hr' : r < 1) (sealed : c.SealedAt s)
    (bias : s ≠ c.truth w) (start : x ≠ s) :
    StrictAnti (fun n => c.predictionError w (forecast r (c.reading w) x n)) ∧
    Tendsto (forecast r (c.reading w) x) atTop (𝓝 s) ∧
    Tendsto (fun n => c.predictionError w (forecast r (c.reading w) x n)) atTop (𝓝 0) ∧
    c.LowSurprise w s 0 ∧ ¬ c.TruthContact w s := by
  have e (n : ℕ) : c.predictionError w (forecast r s x n) = r ^ n * |x - s| := by
    rw [FeedbackChannel.predictionError, sealed w, forecast_residual, abs_mul,
      abs_of_nonneg (pow_nonneg hr.le n)]
  rw [sealed w]
  refine ⟨fun i j hij => ?_, forecast_tendsto hr.le hr' .., ?_,
    (c.zero_surprise_iff ..).2 (sealed w).symm, bias⟩
  · simpa only [e] using mul_lt_mul_of_pos_right (pow_right_strictAnti₀ hr hr' hij)
      (abs_pos.mpr (sub_ne_zero.mpr start))
  · simpa only [e, zero_mul] using
      (DynamicalSystemsAndControl.tendsto_reliability_zero hr.le hr').mul_const |x - s|

/-- The same sealed sensor is accidentally correct in one world and misleading in another. -/
def silentChannel : FeedbackChannel Bool where
  truth b := if b then 1 else 0
  reading _ := 0

theorem silent_channel_witness :
    silentChannel.SealedAt 0 ∧ silentChannel.LowSurprise true 0 0 ∧
    ¬ silentChannel.TruthContact true 0 ∧ silentChannel.TruthContact false 0 ∧
    ¬ ∃ decode : ℝ → ℝ, ∀ w, decode (silentChannel.reading w) = silentChannel.truth w := by
  refine ⟨fun _ => rfl, (silentChannel.zero_surprise_iff ..).2 rfl, ?_, rfl,
    silentChannel.indistinguishable_worlds_preclude_decoder (u := false) (v := true) rfl ?_⟩
  all_goals norm_num [FeedbackChannel.TruthContact, silentChannel]

universe u

/-- Observations of a fixed world form Mathlib's under category. A morphism transforms
one reading into another by a function that commutes with observation. -/
def observation {World Reading : Type u} (readout : World → Reading) : Under World :=
  Under.mk (TypeCat.ofHom readout)

theorem observation_morphism_iff {World First Second : Type u} (f : World → First)
    (g : World → Second) :
    Nonempty (observation f ⟶ observation g) ↔ ∃ convert : First → Second, ∀ w, convert (f w) = g w := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨fun x => φ.right x, fun w => congrArg (fun k : World ⟶ Second => k w) (Under.w φ)⟩
  · rintro ⟨convert, law⟩
    exact ⟨Under.homMk (TypeCat.ofHom convert) (TypeCat.homEquiv.injective (funext law))⟩

/-- Erasure is a morphism. Recovering the truth after erasure has no morphism. -/
theorem silent_observation_direction :
    Nonempty (observation silentChannel.truth ⟶ observation silentChannel.reading) ∧
    ¬ Nonempty (observation silentChannel.reading ⟶ observation silentChannel.truth) :=
  ⟨(observation_morphism_iff ..).2 ⟨fun _ => 0, fun _ => rfl⟩,
    fun h => silent_channel_witness.2.2.2.2 ((observation_morphism_iff ..).1 h)⟩

/-- Outcome-dependent sampling of Bernoulli observations. At least one outcome can pass.
Worlds below have both outcomes in their support. -/
structure SelectiveSensor where
  passPositive : unitInterval
  passNegative : unitInterval
  active : 0 < (passPositive : ℝ) + passNegative

namespace SelectiveSensor

abbrev Population := Set.Ioo (0 : ℝ) 1

def retainedMass (s : SelectiveSensor) (w : Population) : ℝ :=
  w * (s.passPositive : ℝ) + (1 - (w : ℝ)) * s.passNegative

theorem retainedMass_pos (s : SelectiveSensor) (w : Population) : 0 < s.retainedMass w := by
  have hneg := sub_pos.mpr w.2.2
  by_cases hp : 0 < (s.passPositive : ℝ)
  · exact add_pos_of_pos_of_nonneg (mul_pos w.2.1 hp) (mul_nonneg hneg.le s.passNegative.2.1)
  · have hn : 0 < (s.passNegative : ℝ) := by linarith [s.active]
    exact add_pos_of_nonneg_of_pos (mul_nonneg w.2.1.le s.passPositive.2.1) (mul_pos hneg hn)

/-- The delivered frequency is positive retained mass divided by all retained mass. -/
def channel (s : SelectiveSensor) : FeedbackChannel Population where
  truth w := w
  reading w := w * (s.passPositive : ℝ) / s.retainedMass w

/-- On every mixed population a zero reading error certifies the true frequency exactly
when passage is independent of the outcome. Equal nonunit passage rates may discard data. -/
theorem truth_contact_iff_balanced_sampling (s : SelectiveSensor) (w : Population) :
    (∀ x, s.channel.LowSurprise w x 0 → s.channel.TruthContact w x) ↔
    s.passPositive = s.passNegative := by
  rw [FeedbackChannel.calibration_iff_truth_contact]
  change (w : ℝ) * s.passPositive / s.retainedMass w = w ↔ _
  rw [div_eq_iff (s.retainedMass_pos w).ne']
  have hn : (w : ℝ) * (1 - (w : ℝ)) ≠ 0 := (mul_pos w.2.1 (sub_pos.mpr w.2.2)).ne'
  constructor
  · intro h
    have hz : (w : ℝ) * (1 - (w : ℝ)) * ((s.passPositive : ℝ) - s.passNegative) = 0 := by
      unfold retainedMass at h
      nlinarith only [h]
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn))
  · intro h
    rw [retainedMass, h]
    ring

/-- Retaining both outcome classes at the same positive rate preserves calibration. -/
theorem balanced_thinning_preserves_truth (q : unitInterval) (hq : 0 < (q : ℝ)) (w : Population) :
    let s : SelectiveSensor := ⟨q, q, add_pos hq hq⟩
    ∀ x, s.channel.LowSurprise w x 0 → s.channel.TruthContact w x :=
  (truth_contact_iff_balanced_sampling _ w).2 rfl

def negativeOnly : SelectiveSensor where
  passPositive := 0
  passNegative := 1
  active := by norm_num

theorem negativeOnly_sealed : negativeOnly.channel.SealedAt 0 := by
  intro w
  simp [channel, negativeOnly]

/-- Starting at the true frequency in a mixed population, censorship drives observed
error strictly down to zero and external error strictly up to the original frequency. -/
theorem censorship_erodes_truth (w : Population) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    let c := negativeOnly.channel
    let x := forecast r (c.reading w) w
    StrictAnti (fun n => c.predictionError w (x n)) ∧
    Tendsto (fun n => c.predictionError w (x n)) atTop (𝓝 0) ∧
    StrictMono (fun n => |x n - c.truth w|) ∧
    Tendsto (fun n => |x n - c.truth w|) atTop (𝓝 (w : ℝ)) := by
  have h := zero_error_delusion negativeOnly.channel w hr hr' negativeOnly_sealed
    (show 0 ≠ (w : ℝ) from w.2.1.ne) w.2.1.ne'
  have extError (n : ℕ) : |forecast r (negativeOnly.channel.reading w) w n - (w : ℝ)| =
      (w : ℝ) - r ^ n * w := by
    have form := forecast_residual r 0 w n
    rw [negativeOnly_sealed w]
    simp only [sub_zero] at form
    have hle : r ^ n * (w : ℝ) ≤ w := by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hr.le hr'.le) w.2.1.le
    rw [form, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  refine ⟨h.1, h.2.2.1, ?_, ?_⟩
  · intro i j hij
    change |forecast r _ _ i - (w : ℝ)| < |forecast r _ _ j - (w : ℝ)|
    rw [extError, extError]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right (pow_right_strictAnti₀ hr hr' hij) w.2.1) _
  · change Tendsto (fun n => |forecast r _ _ n - (w : ℝ)|) atTop (𝓝 (w : ℝ))
    simp only [extError]
    simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := (w : ℝ))).sub
        ((DynamicalSystemsAndControl.tendsto_reliability_zero hr.le hr').mul_const (w : ℝ))

end SelectiveSensor

/-- Diverting `x` units of a fixed budget leaves `budget - x` for service.
Both evaluators credit service. Only the instrument also credits reported activity. -/
def reportingObjectives (budget credit : ℝ) : Objectives ℝ where
  wellbeing x := budget - x
  proxyScore x := (budget - x) + credit * x

/-- The return to reporting determines the complete set of proxy optimizers.
At unit credit every feasible allocation ties. -/
theorem reporting_maximum_iff {b credit x : ℝ} (hx : x ∈ Icc 0 b) :
    IsMaxOn (reportingObjectives b credit).proxyScore (Icc 0 b) x ↔
      (1 < credit → x = b) ∧ (credit < 1 → x = 0) := by
  have hb := hx.1.trans hx.2
  constructor
  · intro h
    have h₀ := isMaxOn_iff.mp h 0 ⟨le_rfl, hb⟩
    have h₁ := isMaxOn_iff.mp h b ⟨hb, le_rfl⟩
    simp only [reportingObjectives] at h₀ h₁
    constructor
    · intro hc
      by_contra hne
      have := mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_of_le_of_ne hx.2 hne))
      nlinarith
    · intro hc
      by_contra hne
      have := mul_pos (sub_pos.mpr hc) (lt_of_le_of_ne hx.1 (Ne.symm hne))
      nlinarith
  · rintro ⟨hi, lo⟩
    apply isMaxOn_iff.mpr
    intro y hy
    change b - y + credit * y ≤ b - x + credit * x
    obtain hl | he | hg := lt_trichotomy credit 1
    · rw [lo hl]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) hy.1]
    · rw [he]
      linarith
    · rw [hi hg]
      nlinarith [mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr hy.2)]

theorem service_maximizes_wellbeing (b credit : ℝ) (hb : 0 ≤ b) :
    (0 : ℝ) ∈ Icc 0 b ∧ IsMaxOn (reportingObjectives b credit).wellbeing (Icc 0 b) 0 :=
  ⟨⟨le_rfl, hb⟩, isMaxOn_iff.mpr fun _ hy => sub_le_sub_left hy.1 b⟩

/-- At fixed reporting credit, a larger feasible budget permits arbitrarily large welfare
regret at the unique proxy maximum. The productive allocation is available in that menu. -/
theorem arbitrary_proxy_regret {credit : ℝ} (h : 1 < credit) (bound : ℝ) :
    ∃ b : ℝ, 0 < b ∧
      (∀ x ∈ Icc 0 b, IsMaxOn (reportingObjectives b credit).proxyScore (Icc 0 b) x ↔ x = b) ∧
      (0 ∈ Icc 0 b ∧ IsMaxOn (reportingObjectives b credit).wellbeing (Icc 0 b) 0) ∧
      bound < (reportingObjectives b credit).wellbeing 0 - (reportingObjectives b credit).wellbeing b := by
  let b := max bound 0 + 1
  have hb : 0 < b := by dsimp [b]; linarith [le_max_right bound 0]
  refine ⟨b, hb, ?_, service_maximizes_wellbeing b credit hb.le, ?_⟩
  · intro x hx
    simp [reporting_maximum_iff hx, h, not_lt.mpr h.le]
  · change bound < b - 0 - (b - b)
    dsimp [b]
    linarith [le_max_left bound 0]

/-- A uniform error certificate on the feasible menu bounds the optimizer's welfare regret. -/
theorem calibrated_proxy_regret {Action : Type*} (o : Objectives Action) {menu : Set Action}
    {ε : ℝ} (cal : ∀ a ∈ menu, |o.proxyScore a - o.wellbeing a| ≤ ε)
    {x : Action} (hx : x ∈ menu) (opt : IsMaxOn o.proxyScore menu x) (y : Action) (hy : y ∈ menu) :
    o.wellbeing y - o.wellbeing x ≤ 2 * ε := by
  simpa only [zero_add] using DynamicalSystemsAndControl.score_regret_le_of_proxy_error
    (δ := 0) hx cal (fun z hz => by simpa using isMaxOn_iff.mp opt z hz) y hy

/-- Even agreement on the unique best action can coexist with unbounded welfare loss
along actions whose proxy scores approach the optimum. -/
theorem common_optimum_unbounded_regret :
    ∃ o : Objectives ℝ, Continuous o.proxyScore ∧
      (∀ x ≠ 0, o.proxyScore x < o.proxyScore 0 ∧ o.wellbeing x < o.wellbeing 0) ∧
      Tendsto o.proxyScore atTop (𝓝 (o.proxyScore 0)) ∧
      Tendsto (fun x => o.wellbeing 0 - o.wellbeing x) atTop atTop := by
  obtain ⟨loss, continuous, optimum, limit, divergence⟩ :=
    DynamicalSystemsAndControl.goodhart_escaping_minimizing_path
  refine ⟨⟨fun x => -loss x, fun x => -(x ^ 2)⟩, continuous.neg, fun x hx => ?_,
    limit.neg, ?_⟩
  · exact ⟨neg_lt_neg (optimum x hx), by simpa using sq_pos_of_ne_zero hx⟩
  · change Tendsto (fun x : ℝ => -(0 ^ 2) - -(x ^ 2)) atTop atTop
    simpa only [zero_pow (by decide : 2 ≠ 0), neg_zero, sub_neg_eq_add, zero_add] using divergence

/-- Throughput produces a useful service and an unmetered quadratic burden. -/
def throughputObjectives (burden : ℝ) : Objectives ℝ where
  proxyScore x := x
  wellbeing x := x - burden * x ^ 2

/-- The same service genuinely improves welfare at moderate use. Expanding capacity
can drive absolute welfare arbitrarily far below a fixed baseline at maximum throughput. -/
theorem throughput_can_destroy_welfare (loss : ℝ) :
    let o := throughputObjectives 1
    o.wellbeing 0 < o.wellbeing (1 / 2) ∧
    ∃ b : ℝ, 1 < b ∧ IsMaxOn o.proxyScore (Icc 0 b) b ∧
      IsMaxOn o.wellbeing (Icc 0 b) (1 / 2) ∧ o.wellbeing b < o.wellbeing 0 - loss := by
  let b := max loss 0 + 2
  have hb : 2 ≤ b := by dsimp [b]; linarith [le_max_right loss 0]
  have hl : loss < b := by dsimp [b]; linarith [le_max_left loss 0]
  refine ⟨by norm_num [throughputObjectives], b, by linarith, isMaxOn_iff.mpr (fun _ hy => hy.2),
    isMaxOn_iff.mpr ?_, ?_⟩
  · intro x _
    change x - 1 * x ^ 2 ≤ 1 / 2 - 1 * (1 / 2 : ℝ) ^ 2
    nlinarith [sq_nonneg (x - 1 / 2)]
  · change b - 1 * b ^ 2 < 0 - 1 * 0 ^ 2 - loss
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b by linarith)]

/-- A time-dependent binary Markov chain for correctness. The two transition
parameters govern the next step after success or failure of the preceding step. -/
structure ReasoningChain where
  initial : unitInterval
  afterSuccess : ℕ → unitInterval
  afterFailure : ℕ → unitInterval

namespace ReasoningChain

def marginalAccuracy (c : ReasoningChain) : ℕ → ℝ
  | 0 => c.initial
  | n + 1 => c.marginalAccuracy n * c.afterSuccess n +
      (1 - c.marginalAccuracy n) * c.afterFailure n

/-- Transition parameter used after an all-success prefix. It is specified even on
unreachable histories. -/
def onSuccessfulPrefix (c : ReasoningChain) : ℕ → unitInterval
  | 0 => c.initial
  | n + 1 => c.afterSuccess n

/-- Probability of an entirely correct prefix, starting with the certain empty prefix. -/
def jointReliability (c : ReasoningChain) : ℕ → ℝ :=
  DynamicalSystemsAndControl.«prefix» (fun i => (c.onSuccessfulPrefix i : ℝ))

theorem jointReliability_succ (c : ReasoningChain) (n : ℕ) :
    c.jointReliability (n + 1) = c.jointReliability n * c.onSuccessfulPrefix n :=
  DynamicalSystemsAndControl.prefix_succ _ n

/-- Conditional frequency is the ratio of successive prefix masses on its positive domain. -/
def conditionalSuccess (c : ReasoningChain) (n : {i // 0 < c.jointReliability i}) : ℝ :=
  c.jointReliability (n.val + 1) / c.jointReliability n.val

theorem conditionalSuccess_eq_transition (c : ReasoningChain) (n : {i // 0 < c.jointReliability i}) :
    c.conditionalSuccess n = c.onSuccessfulPrefix n.val := by
  rw [conditionalSuccess, jointReliability_succ, mul_div_cancel_left₀ _ n.property.ne']

theorem jointReliability_nonneg (c : ReasoningChain) (n : ℕ) : 0 ≤ c.jointReliability n :=
  Finset.prod_nonneg (s := Finset.range n) fun i _ => (c.onSuccessfulPrefix i).2.1

/-- Bounds measured on reachable prefixes give geometric bounds for every horizon,
including horizons beyond extinction. -/
theorem geometric_reliability_of_conditional_bounds (c : ReasoningChain) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (rates : ∀ i, c.conditionalSuccess i ∈ Icc lo hi) (n : ℕ) :
    c.jointReliability n ∈ Icc (lo ^ n) (hi ^ n) := by
  apply DynamicalSystemsAndControl.geometric_prefix_bounds (joint := c.jointReliability)
    hlo hhi (DynamicalSystemsAndControl.prefix_zero _) _ n
  intro i
  rw [jointReliability_succ, mul_comm (c.jointReliability i)]
  rcases (c.jointReliability_nonneg i).eq_or_lt with hz | hp
  · simp [← hz]
  · have bounds := rates ⟨i, hp⟩
    rw [c.conditionalSuccess_eq_transition] at bounds
    exact ⟨mul_le_mul_of_nonneg_right bounds.1 hp.le, mul_le_mul_of_nonneg_right bounds.2 hp.le⟩

/-- An extinct prefix admits no successful extension, for every transition parameter. -/
theorem extinction_persists (c : ReasoningChain) {n : ℕ} (h : c.jointReliability n = 0) (k : ℕ) :
    c.jointReliability (n + k) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.add_succ, jointReliability_succ, ih, zero_mul]

theorem jointReliability_eq_pow (c : ReasoningChain) {p : ℝ}
    (h : ∀ n, (c.onSuccessfulPrefix n : ℝ) = p) (n : ℕ) : c.jointReliability n = p ^ n := by
  exact DynamicalSystemsAndControl.prefix_eq_pow n (DynamicalSystemsAndControl.prefix_zero _)
    (fun i _ => by rw [jointReliability_succ, h])

/-- Frequencies on reachable prefixes suffice for the power law. At extinction the
next mass is zero independently of the transition assigned there. -/
theorem jointReliability_of_conditionalSuccess (c : ReasoningChain) {p : ℝ}
    (h : ∀ n, c.conditionalSuccess n = p) (n : ℕ) : c.jointReliability n = p ^ n := by
  apply DynamicalSystemsAndControl.prefix_eq_pow (j := c.jointReliability) n
    (DynamicalSystemsAndControl.prefix_zero _)
  intro i _
  rw [jointReliability_succ]
  rcases (c.jointReliability_nonneg i).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [← c.conditionalSuccess_eq_transition ⟨i, hp⟩, h]

theorem unverified_chaining_collapse (c : ReasoningChain) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ∀ n, (c.onSuccessfulPrefix n : ℝ) = p) :
    StrictAnti c.jointReliability ∧ Tendsto c.jointReliability atTop (𝓝 0) := by
  rw [show c.jointReliability = (p ^ ·) by funext n; exact c.jointReliability_eq_pow h n]
  exact ⟨pow_right_strictAnti₀ hp hp', DynamicalSystemsAndControl.tendsto_reliability_zero hp.le hp'⟩

/-- Fresh trials use the same transition law after either outcome. -/
def freshTrials (p : unitInterval) : ReasoningChain := ⟨p, fun _ => p, fun _ => p⟩

/-- A common cause draws one outcome and repeats it across the entire chain. -/
def sharedOutcome (p : unitInterval) : ReasoningChain := ⟨p, fun _ => 1, fun _ => 0⟩

theorem fresh_marginal (p : unitInterval) (n : ℕ) : (freshTrials p).marginalAccuracy n = p := by
  cases n with
  | zero => rfl
  | succ n => simp only [marginalAccuracy, freshTrials]; ring

theorem fresh_joint (p : unitInterval) (n : ℕ) : (freshTrials p).jointReliability n = (p : ℝ) ^ n :=
  (freshTrials p).jointReliability_eq_pow (fun i => by cases i <;> rfl) n

theorem shared_marginal (p : unitInterval) (n : ℕ) : (sharedOutcome p).marginalAccuracy n = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [marginalAccuracy, ih]; simp [sharedOutcome]

theorem shared_joint (p : unitInterval) (n : ℕ) : (sharedOutcome p).jointReliability (n + 1) = p := by
  induction n with
  | zero =>
    rw [jointReliability_succ]
    simp [jointReliability, onSuccessfulPrefix, sharedOutcome]
  | succ n ih => rw [jointReliability_succ, ih]; simp [onSuccessfulPrefix, sharedOutcome]

/-- All individual accuracies agree at every time, while the two joint limits differ. -/
theorem equal_marginals_distinct_limits (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    (∀ n, (freshTrials p).marginalAccuracy n = (sharedOutcome p).marginalAccuracy n) ∧
    Tendsto (freshTrials p).jointReliability atTop (𝓝 0) ∧
    ¬ Tendsto (sharedOutcome p).jointReliability atTop (𝓝 0) := by
  refine ⟨fun n => (fresh_marginal p n).trans (shared_marginal p n).symm, ?_, ?_⟩
  · exact ((freshTrials p).unverified_chaining_collapse hp hp' (fun i => by cases i <;> rfl)).2
  · intro h
    have hh := (tendsto_add_atTop_iff_nat 1).2 h
    have he : Tendsto (fun _ : ℕ => (p : ℝ)) atTop (𝓝 0) := by simpa only [shared_joint] using hh
    exact hp.ne' (tendsto_nhds_unique tendsto_const_nhds he)

end ReasoningChain

/-- Propagate a binary agent's forecast through a chain whose prefix-conditional
accuracy is the external quantity being measured. Instrument bias and observed residual
both contribute to the error budget for an all-success prediction. -/
theorem PredictiveAgent.joint_forecast_error_bound {Action World : Type*} (a : PredictiveAgent Action)
    (exposure : ℕ) (cue : unitInterval) (c : FeedbackChannel World) (w : World)
    (chain : ReasoningChain) (conditional : ∀ i, chain.conditionalSuccess i = c.truth w)
    {ε δ : ℝ} (fit : c.LowSurprise w (a.posteriorPolicy exposure cue) ε)
    (bias : |c.reading w - c.truth w| ≤ δ) (n : ℕ) :
    |a.posteriorPolicy exposure cue ^ n - chain.jointReliability n| ≤ (ε + δ) * n := by
  let p := a.posteriorPolicy exposure cue
  have hp : p ∈ unitInterval := a.posteriorPolicy_mem exposure cue
  have h₀ : 0 < chain.jointReliability 0 := by simp [ReasoningChain.jointReliability]
  have ht : c.truth w ∈ unitInterval := by
    rw [← conditional ⟨0, h₀⟩, chain.conditionalSuccess_eq_transition]
    exact (chain.onSuccessfulPrefix 0).property
  have hm : max |p| |c.truth w| ≤ 1 := by
    rw [abs_of_nonneg hp.1, abs_of_nonneg ht.1]
    exact max_le hp.2 ht.2
  have hpow := pow_le_one₀ (n := n - 1) ((abs_nonneg p).trans (le_max_left ..)) hm
  rw [chain.jointReliability_of_conditionalSuccess conditional]
  calc
    _ ≤ |p - c.truth w| * n * max |p| |c.truth w| ^ (n - 1) := abs_pow_sub_pow_le ..
    _ ≤ |p - c.truth w| * n := by
      simpa using mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg n))
    _ ≤ _ := mul_le_mul_of_nonneg_right (c.truth_error_bound w fit bias) (Nat.cast_nonneg n)

/-- Results of externally assessable task and language tests. Each application supplies
its own tasks, expressions and criteria of success. -/
structure PublicRepertoire (Task Expression : Type*) where
  completed : Set Task
  fluentUses : Set Expression

def TaskCompetence {T L : Type*} (r : PublicRepertoire T L) (suite : Set T) : Prop :=
  suite.Nonempty ∧ suite ⊆ r.completed

def LinguisticFluency {T L : Type*} (r : PublicRepertoire T L) (suite : Set L) : Prop :=
  suite.Nonempty ∧ suite ⊆ r.fluentUses

/-- A profile of a single bearer. Occasions index episodes, exposures, direct claims and
particular actions. A direct claim records an obligation owed to this bearer in its own right.
The assessment of a wrong and the available opportunity to refrain are separate inputs. -/
structure SubjectProfile (Task Expression Occasion : Type*) where
  publicTests : PublicRepertoire Task Expression
  feltTone : Occasion → Option ℝ
  baselineReserve : ℝ
  exposedReserve : Occasion → ℝ
  directClaim : Occasion → Prop
  wrongfulAct : Occasion → Prop
  understands : Occasion → Prop
  canRefrain : Occasion → Prop

variable {T L O : Type*}

def SubjectiveValence (s : SubjectProfile T L O) : Prop :=
  ∃ o v, s.feltTone o = some v ∧ v ≠ 0

def EmbodiedVulnerability (s : SubjectProfile T L O) : Prop :=
  ∃ o, s.exposedReserve o < s.baselineReserve

def MoralStanding (s : SubjectProfile T L O) : Prop := ∃ o, s.directClaim o

/-- A sufficient, action-specific model of culpability under understanding and control. -/
def CulpableAgency (s : SubjectProfile T L O) (act : O) : Prop :=
  s.wrongfulAct act ∧ s.understands act ∧ s.canRefrain act

/-- An instrument interpretation of any public repertoire. -/
def instrumentProfile (r : PublicRepertoire T L) : SubjectProfile T L Bool where
  publicTests := r
  feltTone _ := none
  baselineReserve := 1
  exposedReserve _ := 1
  directClaim _ := False
  wrongfulAct _ := False
  understands _ := False
  canRefrain _ := False

/-- A constructed patient with the supplied public interface and no wrongful act. -/
def patientProfile (r : PublicRepertoire T L) : SubjectProfile T L Bool where
  publicTests := r
  feltTone o := some (if o then -1 else 0)
  baselineReserve := 1
  exposedReserve o := if o then 0 else 1
  directClaim o := o = true
  wrongfulAct _ := False
  understands _ := False
  canRefrain _ := False

/-- Even complete observation of the stipulated public repertoire leaves both
interpretations available, for every repertoire supplied by a caller. -/
theorem public_twins (r : PublicRepertoire T L) :
    (instrumentProfile r).publicTests = (patientProfile r).publicTests ∧
    ¬ SubjectiveValence (instrumentProfile r) ∧ ¬ MoralStanding (instrumentProfile r) ∧
    SubjectiveValence (patientProfile r) ∧ MoralStanding (patientProfile r) := by
  refine ⟨rfl, ?_, ?_, ⟨true, -1, rfl, by norm_num⟩, ⟨true, rfl⟩⟩
  · rintro ⟨o, v, h, _⟩
    cases h
  · rintro ⟨_, h⟩
    exact h

/-- A property is inferable from an observation on a population exactly when it is
constant on each observation fiber. The classifier constructed on the reverse implication
accepts a reading if some bearer producing that reading has the property. -/
theorem observable_property_iff {Bearer Reading : Type*} (observe : Bearer → Reading)
    (property : Bearer → Prop) :
    (∃ classifier : Reading → Prop, ∀ b, classifier (observe b) ↔ property b) ↔
    ∀ a b, observe a = observe b → (property a ↔ property b) := by
  classical
  constructor
  · rintro ⟨classifier, law⟩ a b equal
    simp only [← law, equal]
  · intro consistent
    obtain ⟨readout, law⟩ := (InformationAndCoding.readout_exists_iff observe property).2
      (fun a b equal => propext (consistent a b equal))
    refine ⟨fun r => if h : r ∈ Set.range observe then readout ⟨r, h⟩ else False, fun b => ?_⟩
    simpa only [dite_eq_left (Set.mem_range_self b)] using (law b).to_iff

/-- No classifier of the whole public repertoire decides valence or standing on a
population admitting both interpretations of that repertoire. -/
theorem public_classification_impossible (r : PublicRepertoire T L) :
    (¬ ∃ f : PublicRepertoire T L → Prop, ∀ s : SubjectProfile T L Bool,
      f s.publicTests ↔ SubjectiveValence s) ∧
    (¬ ∃ f : PublicRepertoire T L → Prop, ∀ s : SubjectProfile T L Bool,
      f s.publicTests ↔ MoralStanding s) := by
  obtain ⟨equal, nv, ns, v, s⟩ := public_twins r
  constructor
  · intro h
    exact nv (((observable_property_iff _ _).1 h _ _ equal).2 v)
  · intro h
    exact ns (((observable_property_iff _ _).1 h _ _ equal).2 s)

/-- A bounded evaluator reads one Boolean literal per step and computes parity. -/
def readParity : ℕ → List Bool → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | fuel + 1, b :: bs => (readParity fuel bs).map (Bool.xor b)

theorem readParity_spec (fuel : ℕ) (bits : List Bool) :
    readParity fuel bits = some (bits.foldr Bool.xor false) ↔ bits.length ≤ fuel := by
  induction bits generalizing fuel with
  | nil => cases fuel <;> simp [readParity]
  | cons b bs ih =>
    cases fuel with
    | zero => simp [readParity]
    | succ f =>
      have step := ih f
      cases h : readParity f bs <;> cases b <;> simp_all [readParity]

/-- Unary task inputs and Boolean expressions are scored against the full evaluation. -/
def parityRepertoire (taskFuel expressionFuel : ℕ) : PublicRepertoire ℕ (List Bool) where
  completed := {n | readParity taskFuel (List.replicate n true) =
    some ((List.replicate n true).foldr Bool.xor false)}
  fluentUses := {bits | readParity expressionFuel bits = some (bits.foldr Bool.xor false)}

/-- Both budgets support nonempty suites of arbitrarily large depth. Execution succeeds
on every tested input and times out on the next length. The two subject profiles are
constructed interpretations of this measured repertoire. -/
theorem arbitrary_scaling_separation (tasks expressions : ℕ) :
    let r := parityRepertoire (tasks + 1) (expressions + 1)
    TaskCompetence r (Iic (tasks + 1)) ∧
    LinguisticFluency r {bits | bits.length ≤ expressions + 1} ∧
    tasks + 2 ∉ r.completed ∧ List.replicate (expressions + 2) true ∉ r.fluentUses ∧
    (instrumentProfile r).publicTests = (patientProfile r).publicTests ∧
    ¬ SubjectiveValence (instrumentProfile r) ∧ ¬ MoralStanding (instrumentProfile r) ∧
    SubjectiveValence (patientProfile r) ∧ MoralStanding (patientProfile r) := by
  dsimp only
  refine ⟨⟨⟨1, by simp⟩, fun n hn => ?_⟩, ⟨⟨[true], by simp⟩, fun bs hb => ?_⟩,
    ?_, ?_, public_twins _⟩
  · simpa [parityRepertoire, readParity_spec] using hn
  · exact (readParity_spec _ _).2 hb
  · simp [parityRepertoire, readParity_spec]
  · simp [parityRepertoire, readParity_spec]

/-- A compatibility witness for standing in the absence of any culpable act. -/
theorem patient_without_culpable_act (r : PublicRepertoire T L) :
    EmbodiedVulnerability (patientProfile r) ∧ MoralStanding (patientProfile r) ∧
    ∀ act, ¬ CulpableAgency (patientProfile r) act :=
  ⟨⟨true, by norm_num [patientProfile]⟩, ⟨true, rfl⟩, fun _ h => h.1⟩

/-- A decision record specifies an executable act, the available alternatives, and
the applicable standard. A lawful alternative establishes an opportunity to refrain. -/
structure DecisionRecord (Act : Type*) where
  performed : Act
  menu : Set Act
  feasible : performed ∈ menu
  wrongful : Set Act
  understands : Prop

def withDecisionHistory {Act : Type*} (s : SubjectProfile T L O) (record : O → DecisionRecord Act) :
    SubjectProfile T L O :=
  { s with
    wrongfulAct := fun o => (record o).performed ∈ (record o).wrongful
    understands := fun o => (record o).understands
    canRefrain := fun o => ∃ x ∈ (record o).menu, x ∉ (record o).wrongful }

/-- Restricting a freely chosen act to a compulsory singleton menu changes its
attribution at the same occasion. The bearer, performed act, standard, understanding,
and direct claims stay fixed across the two assessments. -/
theorem standing_and_action_specific_culpability {Act : Type*} (s : SubjectProfile T L O)
    (standing : MoralStanding s) (record : O → DecisionRecord Act) (o : O)
    (wrong : (record o).performed ∈ (record o).wrongful) (aware : (record o).understands)
    {alternative : Act} (available : alternative ∈ (record o).menu)
    (lawful : alternative ∉ (record o).wrongful) :
    let compelled := fun t => {record t with menu := {(record t).performed}, feasible := rfl}
    MoralStanding (withDecisionHistory s record) ∧ MoralStanding (withDecisionHistory s compelled) ∧
    CulpableAgency (withDecisionHistory s record) o ∧ ¬ CulpableAgency (withDecisionHistory s compelled) o := by
  refine ⟨standing, standing, ⟨wrong, aware, alternative, available, lawful⟩, ?_⟩
  rintro ⟨_, _, x, hx, lawful'⟩
  exact lawful' ((Set.mem_singleton_iff.mp hx).symm ▸ wrong)

/-- Even with the public repertoire, performed act, standard, and understanding fixed,
culpability cannot be read from the public repertoire and the act alone. -/
theorem public_act_does_not_decide_culpability (r : PublicRepertoire T L) :
    ¬ ∃ judge : PublicRepertoire T L × Bool → Prop, ∀ d : DecisionRecord Bool,
      d.performed = true → d.wrongful = {true} → d.understands →
        (judge (r, d.performed) ↔
          CulpableAgency (withDecisionHistory (patientProfile r) (fun _ => d)) true) := by
  let free : DecisionRecord Bool := ⟨true, univ, mem_univ _, {true}, True⟩
  let forced : DecisionRecord Bool := {free with menu := {true}, feasible := rfl}
  obtain ⟨_, _, culpable, excused⟩ := standing_and_action_specific_culpability (patientProfile r)
    (patient_without_culpable_act r).2.1 (fun _ => free) true (by rfl) trivial
    (alternative := false) (mem_univ _) (by decide)
  rintro ⟨judge, law⟩
  exact excused ((law forced rfl rfl trivial).1 ((law free rfl rfl trivial).2 culpable))

/-- Episodes carry independently interpreted mental and neural kinds. Physical realization
is broader than neural realization. A report is an observable event with typed content. -/
structure EpisodeModel (Episode Mental Neural Report : Type*) where
  experience : Episode → Option Mental
  neural : Episode → Option Neural
  physical : Episode → Prop
  neural_is_physical : ∀ e k, neural e = some k → physical e
  report : Episode → Option Report

namespace EpisodeModel

variable {E M N R : Type*} (m : EpisodeModel E M N R)

/-- Co-instantiation on declared taxonomies, including labels absent from every episode. -/
def DeclaredTaxonomyIdentity : Prop :=
  ∃ identify : M ↪ N, ∀ e k, m.experience e = some k ↔ m.neural e = some (identify k)

/-- A kind together with evidence that at least one episode exhibits it. -/
abbrev RealizedKind {K : Type*} (reading : E → Option K) := {k // ∃ e, reading e = some k}

/-- Extensional identity on realized kinds. It requires experience and pairs each
occurring mental kind injectively with a neural kind having exactly the same episodes. -/
def StrictMindBrainIdentity : Prop :=
  Nonempty (RealizedKind m.experience) ∧
    ∃ identify : RealizedKind m.experience ↪ RealizedKind m.neural,
      ∀ e k, m.experience e = some k.val ↔ m.neural e = some (identify k).val

/-- The episode-level criterion mentions only observed labels. Exact agreement of the
occurrence sets forces distinct mental kinds to have distinct neural realizers. -/
theorem realized_identity_iff :
    m.StrictMindBrainIdentity ↔
      (∃ e k, m.experience e = some k) ∧
        ∀ e k, m.experience e = some k →
          ∃ n, ∀ t, m.experience t = some k ↔ m.neural t = some n := by
  classical
  constructor
  · rintro ⟨⟨k⟩, f, law⟩
    obtain ⟨t, ht⟩ := k.property
    exact ⟨⟨t, k.val, ht⟩, fun e v hv => ⟨(f ⟨v, e, hv⟩).val, fun t => law t ⟨v, e, hv⟩⟩⟩
  · rintro ⟨⟨t, v, hv⟩, correspondence⟩
    have fibers (k : RealizedKind m.experience) :
        ∃ n : RealizedKind m.neural, ∀ e, m.experience e = some k.val ↔ m.neural e = some n.val := by
      obtain ⟨e, he⟩ := k.property
      obtain ⟨n, hn⟩ := correspondence e k.val he
      exact ⟨⟨n, e, (hn e).1 he⟩, hn⟩
    choose f law using fibers
    refine ⟨⟨⟨v, t, hv⟩⟩, ⟨f, ?_⟩, fun e k => law k e⟩
    intro a b equal
    obtain ⟨e, ha⟩ := a.property
    have hn := (law a e).1 ha
    rw [equal] at hn
    exact Subtype.ext (Option.some.inj (ha.symm.trans ((law b e).2 hn)))

theorem no_identity_without_experience (silent : ∀ e, m.experience e = none) :
    ¬ m.StrictMindBrainIdentity := by
  intro identity
  obtain ⟨e, k, he⟩ := (m.realized_identity_iff.mp identity).1
  rw [silent e] at he
  cases he

/-- If experience occurs and every declared mental kind occurs, the two
co-instantiation criteria agree, even when some neural labels go unused. -/
theorem declared_iff_realized [Nonempty M] (seen : ∀ k, ∃ e, m.experience e = some k) :
    m.DeclaredTaxonomyIdentity ↔ m.StrictMindBrainIdentity := by
  constructor
  · rintro ⟨f, law⟩
    obtain ⟨k⟩ := ‹Nonempty M›
    obtain ⟨e, he⟩ := seen k
    exact m.realized_identity_iff.mpr ⟨⟨e, k, he⟩, fun _ v _ => ⟨f v, fun t => law t v⟩⟩
  · rintro ⟨_, f, law⟩
    let lift (k : M) : RealizedKind m.experience := ⟨k, seen k⟩
    refine ⟨⟨fun k => (f (lift k)).val, fun {a b} eq => ?_⟩, fun e k => law e (lift k)⟩
    exact congrArg Subtype.val (f.injective (Subtype.ext eq))

/-- Adding unused mental labels through an embedding preserves realized identity. -/
theorem realized_identity_relabel {M' : Type*} (f : M ↪ M') :
    (EpisodeModel.mk (fun e => (m.experience e).map f) m.neural m.physical
      m.neural_is_physical m.report).StrictMindBrainIdentity ↔ m.StrictMindBrainIdentity := by
  rw [realized_identity_iff, realized_identity_iff]
  have atLabel (t : E) (k : M) :
      (m.experience t).map f = some (f k) ↔ m.experience t = some k := by
    cases m.experience t <;> simp [f.injective.eq_iff]
  constructor
  · rintro ⟨⟨t, _, ht⟩, law⟩
    obtain ⟨k, hk, _⟩ := Option.map_eq_some_iff.mp ht
    refine ⟨⟨t, k, hk⟩, fun e v he => ?_⟩
    obtain ⟨n, hn⟩ := law e (f v) ((atLabel e v).2 he)
    exact ⟨n, fun i => (atLabel i v).symm.trans (hn i)⟩
  · rintro ⟨⟨t, k, ht⟩, law⟩
    refine ⟨⟨t, f k, (atLabel t k).2 ht⟩, fun e v he => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨n, hn⟩ := law e w hw
    exact ⟨n, fun i => (atLabel i w).trans (hn i)⟩

/-- Report factors through neural state. The absence of a neural state silences the report. -/
def NeuralReportDependence : Prop :=
  ∃ readout : N → Option R, ∀ e, m.report e = (m.neural e).bind readout

def NonphysicalConsciousEpisode : Prop := ∃ e k, m.experience e = some k ∧ ¬ m.physical e

/-- A physical occurrence and its realization of a particular experience are separate
relations. Several physical kinds can be active during the same episode. -/
structure PhysicalRealization (P : Type*) where
  active : E → P → Prop
  realizes : E → P → M → Prop
  active_physical : ∀ e p, active e p → m.physical e
  realization_active : ∀ e p k, realizes e p k → active e p
  realization_experienced : ∀ e p k, realizes e p k → m.experience e = some k

/-- A realizing correspondence must also connect each mental occurrence to its
physical realizer. Uniqueness of the neural reading allows the two requirements to
be checked separately on the same episodes. -/
theorem realizing_correspondence_iff {P : Type*} (r : m.PhysicalRealization P) (neuralKind : N ↪ P) :
    (Nonempty (RealizedKind m.experience) ∧
      ∃ f : RealizedKind m.experience ↪ RealizedKind m.neural, ∀ e k,
        (m.experience e = some k.val ↔ m.neural e = some (f k).val) ∧
        (m.experience e = some k.val → r.realizes e (neuralKind (f k).val) k.val)) ↔
    m.StrictMindBrainIdentity ∧ ∀ e k, m.experience e = some k →
      ∃ n, m.neural e = some n ∧ r.realizes e (neuralKind n) k := by
  constructor
  · rintro ⟨present, f, law⟩
    refine ⟨⟨present, f, fun e k => (law e k).1⟩, fun e k he => ?_⟩
    let v : RealizedKind m.experience := ⟨k, e, he⟩
    exact ⟨(f v).val, (law e v).1.mp he, (law e v).2 he⟩
  · rintro ⟨⟨present, f, law⟩, grounded⟩
    refine ⟨present, f, fun e k => ⟨law e k, fun he => ?_⟩⟩
    obtain ⟨n, hn, realizes⟩ := grounded e k.val he
    rwa [Option.some.inj (hn.symm.trans ((law e k).1 he))] at realizes

theorem nonphysical_episode_refutes_identity (h : m.NonphysicalConsciousEpisode) :
    ¬ m.StrictMindBrainIdentity := by
  obtain ⟨e, k, conscious, nonphysical⟩ := h
  intro identity
  obtain ⟨n, law⟩ := (m.realized_identity_iff.mp identity).2 e k conscious
  exact nonphysical (m.neural_is_physical e n ((law e).1 conscious))

/-- Incompatible readings include a missing neural observation at one of the episodes. -/
theorem incompatible_neural_readings_refute_identity {a b : E} {k : M}
    (ha : m.experience a = some k) (hb : m.experience b = some k) (hne : m.neural a ≠ m.neural b) :
    ¬ m.StrictMindBrainIdentity := by
  intro identity
  obtain ⟨n, law⟩ := (m.realized_identity_iff.mp identity).2 a k ha
  exact hne (((law a).1 ha).trans ((law b).1 hb).symm)

/-- Two present and distinct neural kinds realize the same mental kind. -/
theorem multiple_realization_refutes_identity {a b : E} {k : M} {u v : N}
    (ha : m.experience a = some k) (hb : m.experience b = some k)
    (hu : m.neural a = some u) (hv : m.neural b = some v) (distinct : u ≠ v) :
    ¬ m.StrictMindBrainIdentity :=
  m.incompatible_neural_readings_refute_identity ha hb
    (fun equal => distinct (Option.some.inj (hu.symm.trans (equal.trans hv))))

/-- Two discriminable, reportable kinds plus a silent episode. -/
def neuralRealization : EpisodeModel (Option Bool) Bool Bool Bool where
  experience := id
  neural := id
  physical e := ∃ k, e = some k
  neural_is_physical _ k h := ⟨k, h⟩
  report := id

/-- An alternative interpretation of the silent episode, with the entire observable
neural and report record held fixed. -/
def silentInteriority : EpisodeModel (Option Bool) Bool Bool Bool :=
  { neuralRealization with experience := fun e => some (e.getD false) }

theorem identity_with_neural_reports :
    neuralRealization.StrictMindBrainIdentity ∧ neuralRealization.NeuralReportDependence ∧
    neuralRealization.report (some false) ≠ neuralRealization.report (some true) := by
  exact ⟨(neuralRealization.realized_identity_iff).2
      ⟨⟨some true, true, rfl⟩, fun _ k _ => ⟨k, fun _ => Iff.rfl⟩⟩,
    ⟨some, fun e => by cases e <;> rfl⟩, by decide⟩

/-- A constructed realization relation matches one experience. In the other conscious
episode physical activity and a neural report occur without a matching realizer.
Both mental kinds still satisfy the extensional identity criterion. -/
theorem coinstantiation_with_partial_realization :
    neuralRealization.StrictMindBrainIdentity ∧
    ∃ r : neuralRealization.PhysicalRealization Bool,
      r.realizes (some true) true true ∧ r.active (some false) false ∧
      neuralRealization.report (some false) = some false ∧
      neuralRealization.experience (some false) = some false ∧
      ∀ p, ¬ r.realizes (some false) p false := by
  let r : neuralRealization.PhysicalRealization Bool :=
    { active := fun e p => e = some p
      realizes := fun e p k => e = some p ∧ p = k ∧ k = true
      active_physical := fun _ p hp => ⟨p, hp⟩
      realization_active := fun _ _ _ h => h.1
      realization_experienced := fun _ _ _ h => h.1.trans (congrArg some h.2.1) }
  exact ⟨identity_with_neural_reports.1, r, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl,
    fun _ h => Bool.noConfusion h.2.2⟩

theorem same_reports_with_nonphysical_experience :
    silentInteriority.neural = neuralRealization.neural ∧
    silentInteriority.report = neuralRealization.report ∧
    silentInteriority.NeuralReportDependence ∧ silentInteriority.NonphysicalConsciousEpisode ∧
    ¬ silentInteriority.StrictMindBrainIdentity := by
  have h : silentInteriority.NonphysicalConsciousEpisode := by
    refine ⟨none, false, rfl, ?_⟩
    rintro ⟨k, hk⟩
    cases hk
  exact ⟨rfl, rfl, identity_with_neural_reports.2.1, h,
    silentInteriority.nonphysical_episode_refutes_identity h⟩

/-- Both episodes are physical. The neural classification distinguishes episodes that
belong to a single mental kind. -/
def diverseRealization : EpisodeModel Bool Unit Bool Bool where
  experience _ := some ()
  neural := some
  physical _ := True
  neural_is_physical _ _ _ := trivial
  report := some

theorem physical_multiple_realization :
    (∀ e, diverseRealization.physical e) ∧ diverseRealization.NeuralReportDependence ∧
    ¬ diverseRealization.StrictMindBrainIdentity := by
  exact ⟨fun _ => trivial, ⟨some, fun _ => rfl⟩,
    diverseRealization.multiple_realization_refutes_identity (a := false) (b := true)
      (k := ()) rfl rfl rfl rfl (by decide)⟩

end EpisodeModel

/-- Relative to a proposed criterion of substitution, the bearer's observation fiber
contains just that bearer. -/
def NonReplaceable {Bearer Key : Type*} (observe : Bearer → Key) (b : Bearer) : Prop :=
  ∀ candidate, observe candidate = observe b → candidate = b

theorem nonReplaceable_iff_injective {B K : Type*} (observe : B → K) :
    (∀ b, NonReplaceable observe b) ↔ Function.Injective observe :=
  ⟨fun h _ b eq => h b _ eq, fun h _ _ eq => h eq⟩

/-- An entitlement personal to one bearer can be routed exactly by a key precisely
when no other bearer can be substituted at that key. -/
theorem personal_claim_representable_iff {B K : Type*} (key : B → K) (owner : B) :
    (∃ entitled : K → Prop, ∀ b, entitled (key b) ↔ b = owner) ↔ NonReplaceable key owner := by
  constructor
  · rintro ⟨entitled, law⟩ b equal
    exact (law b).1 (equal ▸ (law owner).2 rfl)
  · intro unique
    exact ⟨fun k => k = key owner, fun b => ⟨unique b, fun eq => congrArg key eq⟩⟩

@[ext] structure ArtificialRun (Weights : Type*) where
  weights : Weights
  processId : ℕ

namespace ArtificialRun

variable {W : Type*}

/-- A live run has exactly the weights recorded for its allocated process identifier. -/
abbrev LiveRun (registry : ℕ → Option W) := {a : ArtificialRun W // registry a.processId = some a.weights}

/-- An inventory covering the occupied identifiers provides a computable vacant slot. -/
def vacantSlot {registry : ℕ → Option W} (inventory : Finset ℕ)
    (covers : ∀ i, registry i ≠ none → i ∈ inventory) : {i // registry i = none} :=
  ⟨inventory.sup id + 1, by
    by_contra occupied
    exact (Nat.not_succ_le_self _) (Finset.le_sup (f := id) (covers _ occupied))⟩

/-- The slot carries evidence of vacancy across the entire registry. -/
def freshCopy {registry : ℕ → Option W} (a : LiveRun registry) (slot : {i // registry i = none}) :
    ArtificialRun W := ⟨a.val.weights, slot.val⟩

def registerCopy {registry : ℕ → Option W} (a : LiveRun registry) (slot : {i // registry i = none}) :
    ℕ → Option W :=
  Function.update registry slot.val (some a.val.weights)

/-- A process identifier alone identifies a run in a given registry. The registry
supplies the weights that the observer did not receive. -/
theorem process_sensitive_nonreplaceability {registry : ℕ → Option W} (a : LiveRun registry) :
    NonReplaceable (fun r : LiveRun registry => r.val.processId) a := by
  intro c equal
  change c.val.processId = a.val.processId at equal
  have hc := c.property
  rw [equal] at hc
  exact Subtype.ext (ArtificialRun.ext (Option.some.inj (hc.symm.trans a.property)) equal)

/-- Allocation preserves the source and adds a distinct live run with the same weights.
A weight-only observer therefore cannot single out the original even among live runs. -/
theorem copy_defeats_weight_identity {registry : ℕ → Option W} (a : LiveRun registry)
    (slot : {i // registry i = none}) :
    let updated := registerCopy a slot
    ∃ source copy : LiveRun updated, source.val = a.val ∧ copy.val = freshCopy a slot ∧
      copy.val.weights = source.val.weights ∧ copy ≠ source ∧
      ¬ NonReplaceable (fun r : LiveRun updated => r.val.weights) source := by
  have distinct : a.val.processId ≠ slot.val := by
    intro equal
    have occupied := a.property
    rw [equal, slot.property] at occupied
    cases occupied
  have oldLive : registerCopy a slot a.val.processId = some a.val.weights := by
    simpa [registerCopy, Function.update_of_ne distinct] using a.property
  have newLive : registerCopy a slot (freshCopy a slot).processId = some (freshCopy a slot).weights := by
    simp [registerCopy, freshCopy]
  let source : LiveRun (registerCopy a slot) := ⟨a.val, oldLive⟩
  let copy : LiveRun (registerCopy a slot) := ⟨freshCopy a slot, newLive⟩
  have different : copy ≠ source := fun h => distinct (congrArg (fun r => r.val.processId) h).symm
  exact ⟨source, copy, rfl, rfl, rfl, different, fun unique => different (unique copy rfl)⟩

end ArtificialRun

/-- A personal history may distinguish two bearers even when every current test agrees. -/
theorem history_nonreplaceable_iff {B Time State : Type*} (history : B → Time → State) (b : B) :
    NonReplaceable history b ↔ ∀ c, c ≠ b → ∃ t, history c t ≠ history b t := by
  classical
  constructor
  · intro h c hc
    by_contra! equal
    exact hc (h c (funext equal))
  · intro h c equal
    by_contra distinct
    obtain ⟨t, ht⟩ := h c distinct
    exact ht (congrFun equal t)

/-- A finite embodied population has two independently observable early bodily markers.
After maturation its measured states coincide. -/
def embodiedHistory (b : Bool × Bool) : ℕ → Bool
  | 0 => b.1
  | 1 => b.2
  | _ + 2 => true

theorem embodied_history_preserves_person (b : Bool × Bool) :
    NonReplaceable embodiedHistory b ∧
    ∀ n, ¬ NonReplaceable (fun c => embodiedHistory c (n + 2)) b := by
  constructor
  · intro c h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · intro n h
    have eq := h (!b.1, b.2) rfl
    have flip := congrArg Prod.fst eq
    cases b with
    | mk first second => cases first <;> contradiction

end

end DDF.Reality.MindModelAndArtificialAgency
