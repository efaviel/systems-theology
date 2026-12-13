import DDF.Biology.ImmunologySelfVsNonSelfRecognition
import DDF.Biology.NeuralCodingAndPlasticity
import DDF.Biology.DevelopmentalMorphogenesisAndCanalization
import DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
import DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
import DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
import DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
import DDF.FrontierDiscovery.MindAttributionCrueltyFluidCompensationAndSomaticBasin
import DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
import DDF.MindAndLanguage.PredictiveMindAndAttention
import DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity
import DDF.MindAndLanguage.EmbodiedHabitAndWillFormation
import DDF.LawAndEthics.ContractConsentCoercionAndDuress
import DDF.Foundations.DiscreteAffineDynamics
import DDF.Foundations.BinaryChannelAndBayesDecision
import DDF.Reality.TypedBridgeConstitution
import Lean.Util.CollectAxioms

/-! Report-dependent protection, embodied access to decisions, and support on a lineage. -/

namespace DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding

open MeasureTheory Filter
open scoped NNReal Topology
open DDF.Biology.ImmunologySelfVsNonSelfRecognition
open DDF.Foundations.AgencyChoiceAndIncentives.Review (Filing)
open DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
  (Charter Notice OfficeMove BestReply bestReply_iff)
open DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
open DDF.Reality.HumanBecomingAndDevelopment (ActionHistory PersonalStanding)
open DDF.Reality.TypedBridgeConstitution

noncomputable section

theorem single_gate_matches_two_tier_iff {Ω : Type*} [MeasurableSpace Ω] (m : ClassLaws Ω)
    {adj A tri : Set Ω} (lower : adj ⊆ A) (upper : A ⊆ tri)
    (hadj : MeasurableSet adj) (hA : MeasurableSet A) (htri : MeasurableSet tri) :
    (FNR m A hA ≤ FNR m tri htri ∧ FPR m A hA ≤ FPR m adj hadj) ↔
      m.pathogen.real (tri \ A) = 0 ∧ m.healthy.real (A \ adj) = 0 := by
  have misses := (triage_adjudication_balance m upper hA htri).2
  have alarms := (triage_adjudication_balance m lower hadj hA).1
  have := measureReal_nonneg (μ := m.pathogen) (s := tri \ A)
  have := measureReal_nonneg (μ := m.healthy) (s := A \ adj)
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Only earlier filings can corroborate the next notice. -/
def priorFilings (reply : ℕ → Filing) : ℕ → ℕ
  | 0 => 0
  | t + 1 => priorFilings reply t + (match reply t with | .file => 1 | .withhold => 0)

def noticeAt (lead : ℕ → ℕ) (duty : Bool) (reply : ℕ → Filing) (t : ℕ) : Notice :=
  ⟨lead t, ∅, priorFilings reply t, duty⟩

theorem charter_gate_eq_activation {Ω : Type*} (p : Charter) (notice : Ω → Notice) :
    {ω | p.protectsNow (notice ω) = true} =
      activation (fun ω => ((notice ω).corroborators : ℝ)) (p.extraRequired : ℝ) := by
  ext ω
  change decide (p.extraRequired ≤ (notice ω).corroborators) = true ↔
    (p.extraRequired : ℝ) ≤ ((notice ω).corroborators : ℝ)
  simp

theorem protects_first_notice_iff (p : Charter) (n : Notice) (first : n.corroborators = 0) :
    p.protectsNow n = true ↔ p.extraRequired = 0 := by
  simp [Charter.protectsNow, first]


theorem corroboration_gated_protection_deadlocks (p : Charter) (wait : 1 ≤ p.extraRequired)
    (lead : ℕ → ℕ) (duty : Bool) {credit effort loss : ℝ}
    (cost : 0 < effort) (gain : effort < credit) (outweighed : credit - effort < loss)
    (reply : ℕ → Filing)
    (best : ∀ t, BestReply (p.payoff (noticeAt lead duty reply t)
      (.seal (noticeAt lead duty reply t)) credit effort loss) (reply t)) :
    ∀ t, reply t = .withhold ∧ priorFilings reply t = 0 := by
  have withholds (t : ℕ) (zero : priorFilings reply t = 0) : reply t = .withhold := by
    let n := noticeAt lead duty reply t
    have tooFew : ¬ p.extraRequired ≤ n.corroborators := by
      change ¬ p.extraRequired ≤ priorFilings reply t
      omega
    have reprisal : p.reprisal n (.seal n) = true := by
      simp [Charter.reprisal, OfficeMove.seal, Charter.protectsNow, tooFew]
    cases filing : reply t with
    | withhold => rfl
    | file =>
      have optimal := best t
      rw [filing] at optimal
      have payoff := (bestReply_iff _ .file).mp optimal
      change 0 ≤ (if n.lead ∈ p.actionable n (.seal n) then credit else 0) - effort -
        (if p.reprisal n (.seal n) then loss else 0) at payoff
      simp only [reprisal, ite_true] at payoff
      split at payoff <;> linarith
  intro t
  induction t with
  | zero => exact ⟨withholds 0 rfl, rfl⟩
  | succ t ih =>
    have zero : priorFilings reply (t + 1) = 0 := by simp [priorFilings, ih.1, ih.2]
    exact ⟨withholds _ zero, zero⟩

theorem protection_miss_floor_from_locked_reporters {Ω : Type*} [MeasurableSpace Ω]
    (m : ClassLaws Ω) {primary canSpeak : Set Ω} (arises : primary ⊆ canSpeak)
    (hp : MeasurableSet primary) :
    m.pathogen.real canSpeakᶜ ≤ FNR m primary hp := by
  rw [← (silence_probabilities m hp).1]
  exact measureReal_mono (Set.compl_subset_compl.mpr arises)

section Evidence

open DDF.Foundations.BinaryChannelAndBayesDecision

/-- Use the actual class-conditional point masses as rows of the finite observation channel. -/
def classChannel {Ω : Type*} [MeasurableSpace Ω] (m : ClassLaws Ω) : Bool → Ω → ℝ
  | true, y => m.pathogen.real {y}
  | false, y => m.healthy.real {y}

theorem expectedLoss_eq_channelBayesRisk {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (m : ClassLaws Ω) (π : unitInterval)
    (alarmCost missCost : ℝ≥0) (A : Set Ω) [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    expectedLoss m π alarmCost missCost A hA =
      channelBayesRisk π.val alarmCost missCost (classChannel m) (fun y => if y ∈ A then 1 else 0) := by
  classical
  have mass (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) :
      (∑ y : Ω, if y ∈ S then μ.real {y} else 0) = μ.real S := by
    rw [← Finset.sum_filter, sum_measureReal_singleton]
    congr 1
    ext
    simp
  have misses : (∑ y : Ω, classChannel m true y * (1 - (if y ∈ A then 1 else 0))) =
      m.pathogen.real Aᶜ := by
    rw [← mass m.pathogen Aᶜ]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ A <;> simp [classChannel, hy]
  have alarms : (∑ y : Ω, classChannel m false y * (if y ∈ A then 1 else 0)) =
      m.healthy.real A := by
    rw [← mass m.healthy A]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ A <;> simp [classChannel, hy]
  rw [channelBayesRisk, misses, alarms, (silence_probabilities m hA).1]
  exact add_comm ..

theorem finite_single_gate_loss_floor {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (m : ClassLaws Ω) (π : unitInterval)
    (alarmCost missCost : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A) :
    min (π.val * missCost) ((1 - π.val) * alarmCost) *
      (1 - (1 / 2) * ∑ y : Ω, |m.pathogen.real {y} - m.healthy.real {y}|) ≤
      expectedLoss m π alarmCost missCost A hA := by
  classical
  rw [expectedLoss_eq_channelBayesRisk]
  apply tv_minimax_risk_floor_le_channelBayesRisk (W := classChannel m)
    (δ := fun y => if y ∈ A then 1 else 0) π.property.1 π.property.2 alarmCost.2 missCost.2
  · intro θ y
    cases θ <;> exact measureReal_nonneg
  · intro θ
    cases θ <;> simp [classChannel, sum_measureReal_singleton]
  · intro y
    split <;> norm_num


/-- Conditional independence with the same class rates gives product likelihoods.
The least sufficient count is the first strict crossing of the act's odds threshold. -/
theorem independent_signal_count_iff {π s f τ : ℝ} (hπ : 0 ≤ π) (hπ' : π < 1)
    (hs : 0 ≤ s) (hf : 0 < f) (hτ : τ < 1) (n : ℕ) :
    τ < bayesPosterior π (s ^ n) (f ^ n) ↔ probToOdds τ < probToOdds π * (s / f) ^ n := by
  rw [div_pow]
  exact bayesPosterior_threshold_odds_iff hπ' (pow_pos hf n) hτ
    (evidenceMass_pos_of_pos_fpr hπ hπ' (pow_nonneg hs n) (pow_pos hf n))

theorem low_prevalence_signal_counts (n : ℕ) :
    ((1 / 10 : ℝ) < bayesPosterior (1 / 10) (1 ^ n) ((1 / 2) ^ n) ↔ 1 ≤ n) ∧
    ((9 / 10 : ℝ) < bayesPosterior (1 / 10) (1 ^ n) ((1 / 2) ^ n) ↔ 7 ≤ n) := by
  have cut (τ : ℝ) (hτ : τ < 1) := independent_signal_count_iff
    (π := (1 / 10 : ℝ)) (s := 1) (f := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hτ n
  rw [cut _ (by norm_num), cut _ (by norm_num)]
  norm_num [probToOdds]
  constructor
  · constructor
    · intro h
      by_contra! hn
      have : n = 0 := by omega
      subst n
      norm_num at h
    · intro hn
      have lower : (2 : ℝ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at lower
      linarith
  · constructor
    · intro h
      by_contra! hn
      have upper : (2 : ℝ) ^ n ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at upper
      linarith
    · intro hn
      have lower : (2 : ℝ) ^ 7 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at lower
      linarith

end Evidence

open DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
  (Crisis Intervention Answer acceptedDates fixed_signature_counts_at_most_once) in
open DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
  (hysteresisPolicy hysteresisPolicy_eq_zero_of_no_new_evidence) in
theorem replay_supports_at_most_one_ruling {P E G A : Type*} {c : Crisis P E G A}
    (i : Intervention c) (s : DDF.CorruptionAndFormation.RedemptionHealingAndConsummation.State c)
    (a : Answer P E) (replays : ∀ t b, (i.actions t).submission = some b → b = a)
    (ΔE : ℕ → ℚ) (r : ℚ) (n : ℕ)
    (logged : ∀ k < n, 0 < ΔE k → k ∈ acceptedDates i s n) :
    ((Finset.range n).filter (fun k => hysteresisPolicy ΔE r k ≠ 0)).card ≤ 1 := by
  apply (Finset.card_le_card ?_).trans (fixed_signature_counts_at_most_once i s a replays n)
  intro k hk
  obtain ⟨before, ruled⟩ := Finset.mem_filter.mp hk
  apply logged k (Finset.mem_range.mp before)
  by_contra! stale
  exact ruled (hysteresisPolicy_eq_zero_of_no_new_evidence stale)



section Barriers

open DDF.Biology.DevelopmentalMorphogenesisAndCanalization (Landscape returnBarrier)
open DDF.Biology.NeuralCodingAndPlasticity (Network Bipolar flip trained_escape_cost)
open DDF.FrontierDiscovery.MindAttributionCrueltyFluidCompensationAndSomaticBasin

theorem returnBarrier_eq_care_barrier (L : Landscape) (t : ℕ) (a : ℝ≥0) :
    returnBarrier L t a = (⟨a, ⟨0, by norm_num⟩⟩ : Care).barrier (L.returnDepth t) := by
  simp [returnBarrier, Care.barrier]

theorem bout_sensitization_eq_hebbian_deepening {n : ℕ} {C : Type*} (N : Network n)
    {p : DDF.Biology.NeuralCodingAndPlasticity.State n} (hp : Bipolar p)
    (η : ℝ) (m : ℕ) (j : Fin n) (k : Dynamics) (s : State C)
    (calib : k.gain = 2 * η * ((n : ℝ) - 1))
    (start : s.craving = N.energy (flip p j) - N.energy p) :
    (afterBouts k s m).craving =
      (N.train p η m).energy (flip p j) - (N.train p η m).energy p := by
  rw [trained_escape_cost N hp]
  simp only [afterBouts, start, calib]
  ring

def scheduledTraj (lam γ : ℚ) (μ u_c : ℕ → ℚ) (st₀ : CogSomaticState) : ℕ → CogSomaticState
  | 0 => st₀
  | t + 1 => somaticRegStep lam γ (μ t) (u_c t) (scheduledTraj lam γ μ u_c st₀ t)

theorem escape_requires_prior_somatic_clearance {lam γ U_c c_lock : ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc0 : st₀.cog ≤ c_lock)
    (μ u_c : ℕ → ℚ) (hu : ∀ t, u_c t ≤ U_c) {T : ℕ}
    (escaped : c_lock < (scheduledTraj lam γ μ u_c st₀ T).cog) :
    ∃ t < T, γ * (scheduledTraj lam γ μ u_c st₀ t).som < U_c - c_lock := by
  by_contra! locked
  have bound (t : ℕ) (ht : t ≤ T) : (scheduledTraj lam γ μ u_c st₀ t).cog ≤ c_lock := by
    induction t with
    | zero => exact hc0
    | succ t ih =>
      apply cogStep_le_of_le hlam0 hlam1 (ih (by omega))
      linarith [hu t, locked t (by omega)]
  exact escaped.not_ge (bound T le_rfl)

end Barriers

section Consent

open DDF.MindAndLanguage.PredictiveMindAndAttention
open DDF.LawAndEthics.ContractConsentCoercionAndDuress

def revisionShare {B : ℝ} (a : Allocation Channel B) : ℝ :=
  a.grant .executiveReflection / (1 + a.grant .executiveReflection)

theorem revisionShare_le_of_threat_lock {B ε : ℝ} (a : Allocation Channel B)
    (lock : B - ε ≤ a.grant .threat) : revisionShare a ≤ ε / (1 + ε) := by
  have budget := a.channel_bound (i := .executiveReflection) (by decide) lock
  have nonneg := a.nonneg .executiveReflection
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + a.grant .executiveReflection)
    (by linarith : 0 < 1 + ε)).2
  linarith

theorem threat_lock_voids_every_response {Fact Exit Resource : Type*} {B ε ρ : ℝ}
    (a : Allocation Channel B) (lock : B - ε ≤ a.grant .threat) (below : ε / (1 + ε) < ρ)
    (d : Decision Fact Exit Resource)
    (needs : d.person.canDecide d.purpose → ρ ≤ revisionShare a) :
    ∀ r : Response, ¬ ValidConsent (d.record r) := by
  apply incapacity_excludes_all_responses d
  exact Or.inr fun capacity => below.not_ge ((needs capacity).trans
    (revisionShare_le_of_threat_lock a lock))

theorem locked_agent_neither_authorizes_nor_is_blamed
    {C P E Fact Exit Resource : Type*} {B ε ρ : ℝ}
    (a : Allocation Channel B) (lock : B - ε ≤ a.grant .threat) (below : ε / (1 + ε) < ρ)
    (k : Dynamics) (s : State C) (funded : s.reserve ≤ a.grant .executiveReflection)
    (pull : ε ≤ s.craving) (h : ActionHistory P E) (plan : E → ExitPlan) (p : P) (e : E)
    (d : Decision Fact Exit Resource)
    (needs : d.person.canDecide d.purpose → ρ ≤ revisionShare a) (xs : List Visit) :
    (∀ r, ¬ ValidConsent (d.record r)) ∧
    ¬ (refusalHistory h plan k s).CulpableFor p e ∧ (outcome k s xs).standing = s.standing := by
  refine ⟨threat_lock_voids_every_response a lock below d needs, ?_, outcome_standing ..⟩
  have empty := (alternatives_empty_iff k s).2
    ((funded.trans (a.channel_bound (by decide) lock)).trans pull)
  intro blamed
  have feasible := ((culpable_refusal_iff ..).1 blamed).2
  simp [empty] at feasible

end Consent

open DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
open DDF.Foundations.DiscreteAffineDynamics (affineIter)

theorem risk_eq_affineIter (p : Environment) (x : ℝ) :
    p.risk x = affineIter p.retention p.baseline x :=
  ((p.risk_eq_iff x _).2 ⟨rfl, fun _ => rfl⟩).symm

def Environment.soothed (p : Environment) (β R : ℝ) (hβ : 0 ≤ β) (hR : 0 ≤ R) : Environment :=
  { p with baseline := p.baseline + β * R
           baseline_nonneg := add_nonneg p.baseline_nonneg (mul_nonneg hβ hR) }

def feltDistress (γ R load : ℝ) : ℝ := load - γ * R

theorem soothed_lineage_eventually_worse (p : Environment) {β γ R : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (strong : γ * (1 - p.retention) < β) (x : ℝ) :
    ∃ G : ℕ, ∀ g ≥ G,
      feltDistress γ 0 (p.risk x g) <
        feltDistress γ R ((Environment.soothed p β R hβ hR.le).risk x g) := by
  let q := Environment.soothed p β R hβ hR.le
  have gap : p.equilibrium < q.equilibrium - γ * R := by
    change p.baseline / (1 - p.retention) <
      (p.baseline + β * R) / (1 - p.retention) - γ * R
    rw [← lt_div_iff₀ (sub_pos.mpr p.retention_lt_one)] at strong
    have gain := mul_lt_mul_of_pos_right strong hR
    rw [add_div, lt_sub_iff_add_lt, add_lt_add_iff_left]
    simpa [div_mul_eq_mul_div] using gain
  have eventually := (p.risk_tendsto_equilibrium x).eventually_lt
    ((q.risk_tendsto_equilibrium x).sub_const (γ * R)) gap
  simpa [feltDistress, q, eventually_atTop] using eventually

/-- The crossover condition is necessary even for one generation to feel worse. -/
theorem soothed_lineage_eventually_worse_iff (p : Environment) {β γ R : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (x : ℝ) :
    (∃ G : ℕ, ∀ g ≥ G, feltDistress γ 0 (p.risk x g) <
      feltDistress γ R ((Environment.soothed p β R hβ hR.le).risk x g)) ↔
      γ * (1 - p.retention) < β := by
  refine ⟨?_, fun strong => soothed_lineage_eventually_worse p hβ hR strong x⟩
  rintro ⟨G, worse⟩
  let q := Environment.soothed p β R hβ hR.le
  let premium := β * R / (1 - p.retention)
  have denom := sub_pos.mpr p.retention_lt_one
  have fixed : premium * (1 - p.retention) = β * R := div_mul_cancel₀ _ denom.ne'
  have ceiling (g : ℕ) : q.risk x g - p.risk x g ≤ premium := by
    induction g with
    | zero =>
      change x - x ≤ β * R / (1 - p.retention)
      rw [sub_self]
      exact div_nonneg (mul_nonneg hβ hR.le) denom.le
    | succ g ih =>
      change p.retention * q.risk x g + (p.baseline + β * R) -
        (p.retention * p.risk x g + p.baseline) ≤ premium
      linarith [mul_le_mul_of_nonneg_left ih p.retention_pos.le]
  have crossed := worse G le_rfl
  change p.risk x G - γ * 0 < q.risk x G - γ * R at crossed
  have : γ * R < premium := by linarith [ceiling G]
  have scaled := (lt_div_iff₀ denom).1 this
  exact (mul_lt_mul_iff_left₀ hR).1 (by linarith only [scaled])


theorem silence_nullifies_resources (p : Environment) (x : ℝ≥0) (g : ℕ) (s : Support)
    (silent : s.reported = 0) : p.intervenedLoad x g s.bufferLoad = p.stressLoad x := by
  simp [Support.bufferLoad, silent]

theorem reset_requires_full_disclosure (p : Environment) {parent R : ℝ} (s : Support)
    (burden : 0 < parent) (gated : (s.reported : ℝ) ≤ R * (p.retention * parent))
    (reset : p.buffered parent s.buffer = p.baseline) : 1 ≤ R := by
  have cover := ((p.support_restores_iff parent s).1 reset).1.trans gated
  exact (le_mul_iff_one_le_left (mul_pos p.retention_pos burden)).1 cover

theorem caregiver_alone_resets_iff (p : Environment) {B load : ℝ} (s : Support) (burden : 0 < load)
    (truthful : (s.reported : ℝ) = p.retention * load) (pledged : p.retention * load ≤ s.pledged)
    (own : (s.available : ℝ) = max 0 (B - load)) :
    p.buffered load s.buffer = p.baseline ↔ load ≤ B / (1 + p.retention) := by
  rw [p.support_restores_iff, truthful, own, le_max_iff, le_div_iff₀ (by linarith [p.retention_pos])]
  have incoming := mul_pos p.retention_pos burden
  simp only [le_refl, true_and, and_iff_right pledged, not_le.mpr incoming, false_or]
  constructor <;> intro h <;> linarith

/-- Disclosure limits the reduction even when both material limits are slack. -/
theorem disclosure_residual_floor (p : Environment) (s : Support) {parent R : ℝ}
    (gated : (s.reported : ℝ) ≤ R * (p.retention * parent)) :
    (1 - R) * (p.retention * parent) ≤ p.buffered parent s.buffer - p.baseline := by
  have cap := (min_le_left (s.reported : ℝ) (min (s.pledged : ℝ) s.available)).trans gated
  change s.buffer ≤ _ at cap
  unfold Environment.buffered
  linarith [le_max_right 0 (p.retention * parent - s.buffer)]

/-- A household already at its equilibrium can finance a reset exactly at this budget. -/
theorem caregiver_equilibrium_resets_iff (p : Environment) {B : ℝ} (s : Support)
    (burden : 0 < p.equilibrium) (truthful : (s.reported : ℝ) = p.retention * p.equilibrium)
    (pledged : p.retention * p.equilibrium ≤ s.pledged)
    (own : (s.available : ℝ) = max 0 (B - p.equilibrium)) :
    p.buffered p.equilibrium s.buffer = p.baseline ↔
      p.baseline * (1 + p.retention) ≤ B * (1 - p.retention) := by
  rw [caregiver_alone_resets_iff p s burden truthful pledged own, Environment.equilibrium,
    div_le_div_iff₀ (sub_pos.mpr p.retention_lt_one) (by linarith [p.retention_pos])]

section Reflection

open DDF.MindAndLanguage.PredictiveMindAndAttention

/-- Put all residual attention on the decision channel to attain the upper bound. -/
def reflectionPlan (B ε : ℝ) (hε : 0 ≤ ε) (hB : ε ≤ B) : Allocation Channel B where
  grant
    | .threat => B - ε
    | .executiveReflection => ε
    | .exploration | .relationalNuance => 0
  nonneg i := by cases i <;> simp_all
  feasible := by
    have channels : (Finset.univ : Finset Channel) =
        {.threat, .exploration, .relationalNuance, .executiveReflection} := by decide
    simp [channels]

theorem achievable_revision_share_iff {B ε ρ : ℝ} (hε : 0 ≤ ε) (hB : ε ≤ B) :
    (∃ a : Allocation Channel B, B - ε ≤ a.grant .threat ∧ ρ ≤ revisionShare a) ↔
      ρ ≤ ε / (1 + ε) := by
  constructor
  · rintro ⟨a, lock, share⟩
    exact share.trans (revisionShare_le_of_threat_lock a lock)
  · exact fun share => ⟨reflectionPlan B ε hε hB, le_rfl, share⟩

theorem below_revision_threshold_iff {ε ρ : ℝ} (residual : 0 ≤ ε) (fraction : ρ < 1) :
    ε / (1 + ε) < ρ ↔ ε < ρ / (1 - ρ) := by
  rw [div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end Reflection

open DDF.MindAndLanguage.PredictiveMindAndAttention in
open DDF.LawAndEthics.ContractConsentCoercionAndDuress in
theorem equilibrium_bandwidth_blocks_consent_and_reset {Fact Exit Resource : Type*}
    (p : Environment) (s : Support) {B ρ : ℝ} (a : Allocation Channel B)
    (lock : p.equilibrium ≤ a.grant .threat) (fraction : ρ < 1)
    (decisionGap : B - ρ / (1 - ρ) < p.equilibrium)
    (d : Decision Fact Exit Resource) (needs : d.person.canDecide d.purpose → ρ ≤ revisionShare a)
    (burden : 0 < p.equilibrium) (careGap : B / (1 + p.retention) < p.equilibrium)
    (truthful : (s.reported : ℝ) = p.retention * p.equilibrium)
    (pledged : p.retention * p.equilibrium ≤ s.pledged)
    (own : (s.available : ℝ) = max 0 (B - p.equilibrium)) :
    (∀ r, ¬ ValidConsent (d.record r)) ∧ p.buffered p.equilibrium s.buffer ≠ p.baseline := by
  have budget : B - (B - p.equilibrium) ≤ a.grant .threat := by linarith
  have residual := (a.nonneg .executiveReflection).trans
    (a.channel_bound (i := .executiveReflection) (by decide) budget)
  exact ⟨threat_lock_voids_every_response a budget
    ((below_revision_threshold_iff residual fraction).2 (by linarith)) d needs,
    fun reset => careGap.not_ge ((caregiver_alone_resets_iff p s burden truthful pledged own).1 reset)⟩


open DDF.Reality.TimeCausationAndPersistence in
open DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity in
theorem observable_gate_constant_on_each_life {S O C : Type*} [PersistenceModel S ℕ]
    (obs : S → O) (f : O → PersonalStanding C)
    (grounded : ∀ s t, SameBearer s t → f (obs s) = f (obs t))
    (h : EmbodiedCourse S) (u v : ℕ) : f (obs (h.stage u)) = f (obs (h.stage v)) :=
  (h.grounded_eq_initial (f ∘ obs) grounded u).trans
    (h.grounded_eq_initial (f ∘ obs) grounded v).symm

open DDF.MindAndLanguage.EmbodiedHabitAndWillFormation (Encounter demand crossingBarrier) in
theorem habit_demand_eq_care_barrier_add_fatigue (c : Encounter) (b : ℝ)
    (a : DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.Choice) :
    demand c b a =
      (⟨c.relief, ⟨0, by norm_num⟩⟩ : Care).barrier (crossingBarrier b a) + c.fatigue := by
  simp [demand, Care.barrier]

theorem exit_window_after_bouts {C : Type*} (k : Dynamics) (s : State C) (plan : ExitPlan) :
    ∃ N : ℕ, {n | plan ∈ alternatives k (afterBouts k s n)} = Set.Iio N := by
  classical
  let cost (n : ℕ) := (afterBouts k s n).craving + plan.1 * k.gain + plan.2
  have mono : Monotone cost := by
    intro i j hij
    dsimp [cost, afterBouts]
    gcongr
    exact k.gain_pos.le
  obtain ⟨T, hT⟩ := eventually_trapped k s
  have empty := (alternatives_empty_iff k (afterBouts k s T)).2 (hT T le_rfl).le
  have fails : plan ∉ alternatives k (afterBouts k s T) := by simp [empty]
  have closed : ∃ t, s.reserve ≤ cost t := ⟨T, le_of_not_gt (fun h => fails ((plan_iff ..).2 h))⟩
  refine ⟨Nat.find closed, ?_⟩
  ext n
  change plan ∈ alternatives k (afterBouts k s n) ↔ n < Nat.find closed
  rw [plan_iff]
  change cost n < s.reserve ↔ n < Nat.find closed
  constructor
  · intro h
    by_contra! late
    exact h.not_ge ((Nat.find_spec closed).trans (mono late))
  · exact fun early => lt_of_not_ge (Nat.find_min closed early)

open DDF.CorruptionAndFormation.HumanDevelopmentalStages (Sensitivity dose switchCare dose_after_switch) in
theorem late_care_catches_up_iff (w : Sensitivity) (past reference : ℕ → ℝ≥0)
    {start : ℕ} (late : w.cutoff ≤ start) (q : ℝ≥0) (n : ℕ) :
    dose w (switchCare reference start 1) (start + n) ≤
        dose w (switchCare past start q) (start + n) ↔
      dose w reference start - dose w past start ≤ n * w.late * ((q : ℝ) - 1) := by
  rw [dose_after_switch w reference late, dose_after_switch w past late]
  push_cast
  constructor <;> intro h <;> linarith

open DDF.Biology.NeuralCodingAndPlasticity (Network flip) in
theorem uninspected_error_prevents_recall {n : ℕ} (N : Network n) (site : ℕ → Fin n)
    (s p : Fin n → ℝ) (j : Fin n) (skipped : ∀ t, j ≠ site t) (wrong : s j ≠ p j) :
    ∀ t, N.trajectory site s t ≠ p := by
  have frozen (t : ℕ) : N.trajectory site s t j = s j := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Network.trajectory, Network.update]
      split
      · simpa only [DDF.Biology.NeuralCodingAndPlasticity.flip, Function.update_of_ne (skipped t)] using ih
      · exact ih
  exact fun t recovered => wrong ((frozen t).symm.trans (congrFun recovered j))

/-- Respite is always enabled. Report-only intake misses the silent mass, a waiting charter
cannot bootstrap filings, and confirmation improves specificity exactly on its discarded band. -/
theorem immunology_trauma_consent_safeguarding_master {Ω C : Type*} [MeasurableSpace Ω]
    (m : ClassLaws Ω) {primary canSpeak confirm : Set Ω} (arises : primary ⊆ canSpeak)
    (hp : MeasurableSet primary) (hc : MeasurableSet confirm) (s : State C) (care : Care)
    (p : Charter) (wait : 1 ≤ p.extraRequired) (lead : ℕ → ℕ) (duty : Bool)
    {credit effort loss : ℝ} (cost : 0 < effort) (gain : effort < credit)
    (outweighed : credit - effort < loss) (reply : ℕ → Filing)
    (best : ∀ t, BestReply (p.payoff (noticeAt lead duty reply t)
      (.seal (noticeAt lead duty reply t)) credit effort loss) (reply t)) :
    Enabled s care .respite ∧ m.pathogen.real canSpeakᶜ ≤ FNR m primary hp ∧
      (∀ t, reply t = .withhold ∧ priorFilings reply t = 0) ∧
      (FPR m (primary ∩ confirm) (hp.inter hc) < FPR m primary hp ↔
        0 < m.healthy.real (primary \ confirm)) :=
  ⟨True.intro, protection_miss_floor_from_locked_reporters m arises hp,
    corroboration_gated_protection_deadlocks p wait lead duty cost gain outweighed reply best,
    corroboration_gain_iff m hp hc⟩

def immunologySafeguardingTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.SAFEBIO.INTAKE"
      sourceNode := .r1_disposition
      targetNode := .r8_moralObligation
      sourceLawName := (``triage_adjudication_balance).toString
      targetConsequenceName := (``immunology_trauma_consent_safeguarding_master).toString
      kind := .shapes
      eliminates := ["Closing the silent-case miss gap solely by changing a report gate"]
      pricesOrShapes := "Allow respite before a report, protect at intake, and test confirmation separately."
      leavesOpen := "How much healthy-class mass an independent check can reject."
      regime := "Primary reports require speech; only earlier filings supply corroboration under seal." }
  , { bridgeId := "XFER.SAFEBIO.REPRISAL"
      sourceNode := .r2_causalRole
      targetNode := .r8_moralObligation
      sourceLawName := (``bestReply_iff).toString
      targetConsequenceName := (``corroboration_gated_protection_deadlocks).toString
      kind := .forbids
      eliminates := ["Expecting a first filing when protection waits for a previous filing"]
      pricesOrShapes := "Reprisal exceeds the largest positive net credit for filing."
      leavesOpen := "External corroborators and alternative reporting channels."
      regime := "Empty filing history, positive effort, positive net credit, sealed office." }
  , { bridgeId := "XFER.SAFEBIO.REHEARSAL"
      sourceNode := .r1_disposition
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``DDF.Biology.NeuralCodingAndPlasticity.trained_escape_cost).toString
      targetConsequenceName := (``bout_sensitization_eq_hebbian_deepening).toString
      kind := .prices
      eliminates := ["A count-independent escape cost under calibrated positive sensitization"]
      pricesOrShapes := "Each bout adds the energy cost of one more presentation."
      leavesOpen := "Which patterns and gains fit an observed trajectory."
      regime := "Bipolar pattern, matched initial energy gap, per-bout gain equal to the Hebbian increment." }
  , { bridgeId := "XFER.SAFEBIO.CONSENT"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r8_moralObligation
      sourceLawName := (``revisionShare_le_of_threat_lock).toString
      targetConsequenceName := (``locked_agent_neither_authorizes_nor_is_blamed).toString
      kind := .forbids
      eliminates := ["Treating assent as authorization below the required revision share"]
      pricesOrShapes := "The same residual executive grant bounds the reserve available for refusal."
      leavesOpen := "Decision-specific capacity thresholds."
      regime := "Capacity requires the specified share, reserve is grant-funded, craving covers residual attention." }
  , { bridgeId := "XFER.SAFEBIO.LINEAGE"
      sourceNode := .r5_developmentalEndpoint
      targetNode := .r7_consciousWelfare
      sourceLawName := (``Environment.risk_tendsto_equilibrium).toString
      targetConsequenceName := (``soothed_lineage_eventually_worse).toString
      kind := .prices
      eliminates := ["Perpetual distress relief under sufficiently strong transmission reinforcement"]
      pricesOrShapes := "Steady transmitted load rises by the added baseline divided by one minus retention."
      leavesOpen := "The empirical ratio of immediate relief to transmitted reinforcement."
      regime := "Common founding load, positive constant dose, linear reinforcement and contractive retention." }
  , { bridgeId := "XFER.SAFEBIO.CAREGIVER"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r8_moralObligation
      sourceLawName := (``Environment.support_restores_iff).toString
      targetConsequenceName := (``caregiver_alone_resets_iff).toString
      kind := .leavesOpen
      eliminates := ["A full reset supplied solely by a caregiver above the bandwidth threshold"]
      pricesOrShapes := "The caregiver budget must cover the current load and its transmitted share."
      leavesOpen := "Outside provision, added bandwidth and independent disclosure."
      regime := "Positive load, truthful report, adequate pledge, availability equal to clipped residual bandwidth." } ]

theorem immunologySafeguardingTransfers_verified :
    (immunologySafeguardingTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    immunologySafeguardingTransfers.length = 6 ∧
    ∀ k : TransferKind, (immunologySafeguardingTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding

