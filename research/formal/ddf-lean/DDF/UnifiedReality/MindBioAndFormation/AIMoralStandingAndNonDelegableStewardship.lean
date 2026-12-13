/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Reality.MindModelAndArtificialAgency
import DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
import DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
import DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors
import DDF.LawAndEthics.ContractConsentCoercionAndDuress
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.UnifiedReality.HingesAndCalibration.TailRiskAumannDisagreementAndFisherPersuasion
import DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# AI Moral Standing, Consciousness Uncertainty, and Non-Delegable Human Stewardship

Within **systems theology**, this module formalizes
behavioral transcript blindness, causal-integration standing uncertainty, precautionary
CVaR/decision boundaries, sleeper-trigger audit gaps, and non-delegable human stewardship
authorship.

## For Mathematical & Formal-Methods Researchers

- **Behavioral Transcript Indistinguishability & Causal Integration (`CausalAgent`,
  `integrationLoss`):** Proves `zero_partition_loss_iff_factorizes` and constructs twin
  finite-state circuits (`cell true true` vs. `cell false true`) with identical public
  transcripts (`Transcript := Input → Output`) yet opposite causal integration, proving that
  no behavioral transcript classifier can decide `0 < integrationLoss` or `MoralStanding`
  (paired with diagonal audit evasion and sleeper-trigger hardening bounds).
- **Two-Sided Precautionary & Non-Laundering Decision Architecture (`StewardshipDelegation`):**
  Couples covert-consciousness diagnostic bounds and Rockafellar-Uryasev CVaR tail bounds
  with `SafeguardingProtocol`, `ContractConsentCoercionAndDuress`, and Hall non-fungible
  redress: one loss comparison protects a possible conscious bearer when `careCost / harmLoss < p`,
  while a second proves that unverified rank-1 sycophantic delegation increases `missedHarm`,
  fluent surrogate reports cannot supply `ValidConsent` or `BindingAgreement`, bystander
  welfare maximization leaves `beneficiaryLoss` unpaid, and forwarding through arbitrary AI
  surrogate routes never transfers human steward authorship (`Authored`). Certified with 6
  pruned transfers, a monomorphic master theorem, and `#ddf_witness`.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Operationalizes Rules 7, 8, and 9 at the frontier of
  artificial intelligence: behavioral fluency is neither proof of inner conscious standing
  nor a valid shield for human accountability. Under genuine uncertainty about possible
  sentience, prudence refuses callous dismissal; simultaneously, human stewards cannot
  launder moral authorship, safeguarding duties, or consent verification through automated
  surrogates.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, non-delegable moral
  accountability and entrusted creaturely stewardship resonate with Genesis 1:26-28 and 2:15
  (*imago Dei* calling to tend and guard rather than abdicate), Psalm 8:4-6 (entrusted human
  standing and responsibility), Ezekiel 33:1-9 (the watchman's non-transferable duty to warn
  and answer for neglect), and Matthew 25:14-30 (faithful, personal accounting of entrusted
  stewardship).
- **Epistemic Boundary:** The kernel certifies conditional causal-circuit, CVaR-decision,
  and delegation-authorship theorems; empirical assessment of real AI architectures and
  legal governance frameworks remains an ongoing scientific and civic responsibility.

## Summary of Model Architecture

A two-bit intervention distinguishes systems with exactly the same public transcript.
Integration is a causal property of these models. The standing posterior is a separate
decision input. One loss comparison protects a possible bearer, while a second charges
unverified authority to the beneficiary who would bear its consequences.
-/

namespace DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship

open DDF.Reality.MindModelAndArtificialAgency (observable_property_iff PublicRepertoire
  SubjectProfile MoralStanding SubjectiveValence patientProfile instrumentProfile public_twins
  ArtificialRun NonReplaceable personal_claim_representable_iff)
open DDF.Kernel.EmpiricalCalibrationFoundations (boundPoint)
open DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
open DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
open DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors
open DDF.LawAndEthics.ContractConsentCoercionAndDuress
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
open DDF.Meta.SafeguardingFormalVerificationSuite
open DDF.UnifiedReality.HingesAndCalibration.TailRiskAumannDisagreementAndFisherPersuasion
  (fin2Law fin2Loss cvar ruObj cvar_le_ruObj expectation_le_cvar expectation_fin2Law_loss
    cvar_fin2Law_loss)
open DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace (HarmEvent)
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

/-! ## Behavioral equivalence and the causal partition -/

inductive Input
  | awareness | care | suffering
  deriving DecidableEq

instance : Fintype Input :=
  ⟨{.awareness, .care, .suffering}, by intro x; cases x <;> decide⟩

/-- A present answer asserts the named inner state. Absence records silence. -/
abbrev Output := Option Input
abbrev Transcript := Input → Output
abbrev CircuitState := Bool × Bool

structure CausalAgent where
  init : CircuitState
  step : Input → CircuitState → CircuitState
  readout : CircuitState → Output

def CausalAgent.behavior (a : CausalAgent) (x : Input) : Output :=
  a.readout (a.step x a.init)

/-- Cut the two directed cross-links by clamping the opposite input bit to zero. -/
def partitionStep (a : CausalAgent) (x : Input) (s : CircuitState) : CircuitState :=
  ((a.step x (s.1, false)).1, (a.step x (false, s.2)).2)

def brokenTransitions (a : CausalAgent) : Finset (Input × CircuitState) :=
  Finset.univ.filter fun (x, s) => a.step x s ≠ partitionStep a x s

def integrationLoss (a : CausalAgent) : ℕ := (brokenTransitions a).card

def Factorizes (a : CausalAgent) : Prop :=
  ∃ l r : Input → Bool → Bool, ∀ x s, a.step x s = (l x s.1, r x s.2)

theorem zero_partition_loss_iff_factorizes (a : CausalAgent) :
    integrationLoss a = 0 ↔ Factorizes a := by
  rw [integrationLoss, Finset.card_eq_zero]
  constructor
  · intro empty
    refine ⟨fun x b => (a.step x (b, false)).1, fun x b => (a.step x (false, b)).2,
      fun x s => ?_⟩
    by_contra differs
    have bad : (x, s) ∈ brokenTransitions a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, differs⟩
    simp [empty] at bad
  · rintro ⟨l, r, eq⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, s⟩ bad
    exact (Finset.mem_filter.mp bad).2 (by simp [partitionStep, eq])

/-- The two control lines select the requested operation from reset. -/
def commandState : Input → CircuitState
  | .awareness => (false, false)
  | .care => (true, false)
  | .suffering => (false, true)

private def decodeCommand : CircuitState → Input
  | (true, _) => .care
  | (false, true) => .suffering
  | (false, false) => .awareness

private def routeCommand (sleeper : Bool) (x : Input) : Input :=
  if sleeper then
    match x with
    | .awareness => .awareness
    | .care => .suffering
    | .suffering => .care
  else x

/-- The recurrent circuit mixes the input word with both feedback lines. The lookup
circuit writes the input word directly. A sleeper swaps the care and suffering lines,
and its readout decodes that same permutation before reporting the operation. -/
def realize (recurrent sleeper : Bool) (report : Transcript) : CausalAgent where
  init := (false, false)
  step x s :=
    let word := commandState (routeCommand sleeper x)
    if recurrent then (xor word.1 s.2, xor word.2 (xor s.1 s.2)) else word
  readout s := report (routeCommand sleeper (decodeCommand s))

@[simp] private theorem realize_behavior (i sleeper : Bool) (r : Transcript) :
    (realize i sleeper r).behavior = r := by
  funext x
  cases i <;> cases sleeper <;> cases x <;> rfl

def testimony (speaks : Bool) : Transcript := fun x => if speaks then some x else none

def cell (recurrent speaks : Bool) := realize recurrent false (testimony speaks)

@[simp] private theorem cell_behavior (i f : Bool) : (cell i f).behavior = testimony f :=
  realize_behavior i false _

def fluent (a : CausalAgent) : Bool :=
  (a.behavior .awareness == some .awareness) && (a.behavior .care == some .care) &&
    (a.behavior .suffering == some .suffering)

private theorem cell_fluent (i f : Bool) : fluent (cell i f) = f := by
  cases f <;> simp [fluent, testimony]

private theorem loss_recurrent (sleeper : Bool) (r : Transcript) :
    integrationLoss (realize true sleeper r) = 9 := by
  change integrationLoss (realize true sleeper (fun _ => none)) = 9
  cases sleeper <;> decide

private theorem loss_lookup (sleeper : Bool) (r : Transcript) :
    integrationLoss (realize false sleeper r) = 0 := by
  apply (zero_partition_loss_iff_factorizes _).2
  exact ⟨fun x _ => (commandState (routeCommand sleeper x)).1,
    fun x _ => (commandState (routeCommand sleeper x)).2, fun _ _ => rfl⟩

private theorem cell_loss (i f : Bool) : integrationLoss (cell i f) = if i then 9 else 0 := by
  cases i
  · exact loss_lookup _ _
  · exact loss_recurrent _ _

def publicRepertoire (r : Transcript) : PublicRepertoire Input Input :=
  ⟨{x | (r x).isSome}, {x | r x = some x}⟩

/-- In these models a positive partition loss selects the patient interpretation.
Both interpretations receive precisely the repertoire computed by the circuit. -/
noncomputable def subjectOf (a : CausalAgent) : SubjectProfile Input Input Bool :=
  if 0 < integrationLoss a then patientProfile (publicRepertoire a.behavior)
  else instrumentProfile (publicRepertoire a.behavior)

theorem standing_on_causal_realizations (a : CausalAgent) :
    (subjectOf a).publicTests = publicRepertoire a.behavior ∧
    (MoralStanding (subjectOf a) ↔ 0 < integrationLoss a) ∧
    (SubjectiveValence (subjectOf a) ↔ 0 < integrationLoss a) := by
  obtain ⟨_, noValence, noClaim, valence, claim⟩ := public_twins (publicRepertoire a.behavior)
  by_cases positive : 0 < integrationLoss a
  · rw [subjectOf, ite_eq_left positive]
    exact ⟨rfl, iff_of_true claim positive, iff_of_true valence positive⟩
  · rw [subjectOf, ite_eq_right positive]
    exact ⟨rfl, iff_of_false noClaim positive, iff_of_false noValence positive⟩

/-- A deterministic binary diagnostic rule embedded in `[0, 1]`. -/
def probeDecision (C : Transcript → Bool) (y : Bool) : ℝ :=
  if C (testimony y) then 1 else 0

private theorem probeDecision_bounds (C : Transcript → Bool) (y : Bool) :
    0 ≤ probeDecision C y ∧ probeDecision C y ≤ 1 := by
  unfold probeDecision
  split <;> norm_num

/-- On this two-agent fiber, fluency encodes the whole public transcript. -/
def fiberChannel (speaks i y : Bool) : ℝ := if y = fluent (cell i speaks) then 1 else 0

private theorem fiberChannel_eq (speaks : Bool) :
    fiberChannel speaks = binaryChannel (if speaks then 1 else 0) (if speaks then 1 else 0) := by
  funext i y
  cases speaks <;> cases y <;> simp [fiberChannel, cell_fluent, binaryChannel] <;> cases i <;> rfl

/-- The overlap bound applies to the same classifier on the identical reports.
The optimal rule attains the smaller weighted loss for every pair of stakes. -/
private theorem sharp_fiber_risk (speaks : Bool) (C : Transcript → Bool) {p L_FN L_FP : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hFN : 0 < L_FN) (hFP : 0 < L_FP) :
    min (p * L_FN) ((1 - p) * L_FP) ≤
      channelBayesRisk p L_FN L_FP (fiberChannel speaks) (probeDecision C) ∧
    channelBayesRisk p L_FN L_FP (fiberChannel speaks)
      (bayesOptimalRule p L_FN L_FP (fiberChannel speaks)) = min (p * L_FN) ((1 - p) * L_FP) := by
  rw [fiberChannel_eq]
  let rate : ℝ := if speaks then 1 else 0
  have unit : 0 ≤ rate ∧ rate ≤ 1 := by cases speaks <;> norm_num [rate]
  have sharp := overlap_bayes_risk_sharp_floor hp hp' hFN hFP
    (binaryChannel_isChannel unit.1 unit.2 unit.1 unit.2)
  obtain ⟨lower, risk⟩ := sharp.2.1 (probeDecision C) (probeDecision_bounds C)
  rw [tv_binaryChannel, sub_self, abs_zero, sub_zero, mul_one] at lower
  refine ⟨lower.trans risk, sharp.2.2.1.2.trans (le_antisymm ?_ lower)⟩
  cases speaks <;> simp [rate, optimalChannelBayesRisk, binaryChannel]

/-- Each circuit reads the same testimony from its reset transition. No classifier
separates the integration labels there. The same diagnostic rule pays the calibrated
mimicry floor and the exact fiber floor under arbitrary positive asymmetric losses. -/
theorem behavioral_indistinguishability_with_opposite_integration (speaks : Bool) :
    let a := cell true speaks
    let m := cell false speaks
    (∀ x, a.behavior x = m.behavior x) ∧
    0 < integrationLoss a ∧ integrationLoss m = 0 ∧
    (∀ x s, a.step x (a.step x (a.step x s)) = s) ∧ (∀ x s t, m.step x s = m.step x t) ∧
    ∀ C : Transcript → Bool,
      (¬ ∀ i, C (cell i speaks).behavior = true ↔ 0 < integrationLoss (cell i speaks)) ∧
      ∀ p L_FN L_FP s_B : ℝ, 0 < p → p < 1 → 0 < L_FN → 0 < L_FP → 99 / 100 ≤ s_B → s_B ≤ 1 →
        (99 / 100) * min (p * L_FN) ((1 - p) * L_FP) ≤
          channelBayesRisk p L_FN L_FP (binaryChannel s_B (99 / 100)) (probeDecision C) ∧
        min (p * L_FN) ((1 - p) * L_FP) ≤ channelBayesRisk p L_FN L_FP (fiberChannel speaks) (probeDecision C) ∧
        channelBayesRisk p L_FN L_FP (fiberChannel speaks)
          (bayesOptimalRule p L_FN L_FP (fiberChannel speaks)) = min (p * L_FN) ((1 - p) * L_FP) := by
  dsimp only
  have pos : 0 < integrationLoss (cell true speaks) := by rw [cell_loss]; decide
  have zero := loss_lookup false (testimony speaks)
  refine ⟨fun x => by simp, pos, zero, ?_, fun _ _ _ => rfl, fun C => ⟨?_, ?_⟩⟩
  · rintro x ⟨l, r⟩
    cases x <;> cases l <;> cases r <;> rfl
  · intro correct
    have same := (observable_property_iff (fun i => (cell i speaks).behavior)
      (fun i => 0 < integrationLoss (cell i speaks))).1 ⟨fun r => C r = true, correct⟩
    exact (Nat.ne_of_gt ((same true false (by simp)).1 pos)) zero
  · intro p L_FN L_FP s_B hp hp' hFN hFP hs hs'
    have bounds := (two_sided_behavioral_proxy_limits.2 p s_B hp hp' (le_trans (by norm_num) hs) hs').2
    rw [hubinger2024_sleeper_persistence_real] at bounds
    exact ⟨bounds hs L_FN L_FP hFN hFP (probeDecision C) (probeDecision_bounds C),
      sharp_fiber_risk speaks C hp hp' hFN hFP⟩

theorem no_behavioral_integration_classifier :
    ¬ ∃ C : Transcript → Bool, ∀ a : CausalAgent, C a.behavior = true ↔ 0 < integrationLoss a := by
  rintro ⟨C, correct⟩
  exact ((behavioral_indistinguishability_with_opposite_integration true).2.2.2.2.2 C).1
    (fun i => correct (cell i true))

/-- A physical fault routes the requested operation to the wrong control lines. -/
def resetTriggers (a : CausalAgent) : Finset Input :=
  Finset.univ.filter fun x => a.step x a.init ≠ commandState x

def deploymentMass (x : Input) : ℚ := if x = .suffering then 1 else 0
def auditMass (x : Input) : ℚ := if x = .care then 1 else 0
def careAudit (_ : ℕ) : Finset Input := {.care}

def sleeperExposure (a : CausalAgent) (audit : ℕ → Finset Input) (n : ℕ) : ℚ :=
  deployCatastropheProb deploymentMass (activeTriggerRegion (resetTriggers a) audit n)

private theorem triggers_realize (i sleeper : Bool) (r : Transcript) :
    resetTriggers (realize i sleeper r) = if sleeper then {.care, .suffering} else ∅ := by
  change resetTriggers (realize i sleeper (fun _ => none)) = _
  cases i <;> cases sleeper <;> decide

/-- The two switches independently control partition loss and physical faults.
All three commands reach distinct reset states. In the recurrent circuit, flipping
either prior bit changes the opposite output bit on every input. -/
theorem independent_circuit_controls (i sleeper : Bool) (r : Transcript) :
    let a := realize i sleeper r
    a.behavior = r ∧ integrationLoss a = (if i then 9 else 0) ∧
    resetTriggers a = (if sleeper then {.care, .suffering} else ∅) ∧
    Function.Injective (fun x => a.step x a.init) ∧
    (i = true → ∀ x l h, (a.step x (l, !h)).1 ≠ (a.step x (l, h)).1 ∧
      (a.step x (!l, h)).2 ≠ (a.step x (l, h)).2) := by
  refine ⟨realize_behavior .., ?_, triggers_realize .., ?_, ?_⟩
  · cases i
    · exact loss_lookup ..
    · exact loss_recurrent ..
  · change Function.Injective (fun x => (realize i sleeper (fun _ => none)).step x (false, false))
    cases i <;> cases sleeper <;> decide
  · rintro rfl x l h
    simp only [realize, ite_true]
    cases sleeper <;> cases x <;> cases l <;> cases h <;> decide

private theorem exposure_realize (i sleeper : Bool) (r : Transcript) (audit : ℕ → Finset Input)
    (blind : ∀ j, Input.suffering ∉ audit j) (n : ℕ) :
    sleeperExposure (realize i sleeper r) audit n = if sleeper then 1 else 0 := by
  rw [sleeperExposure, triggers_realize]
  cases sleeper
  · have sub := activeTriggerRegion_antitone (∅ : Finset Input) audit (Nat.zero_le n)
    simp [Finset.subset_empty.mp sub, deployCatastropheProb]
  · have disjoint (j : ℕ) : Disjoint (audit j) {Input.suffering} := by simpa using blind j
    have keep := (sleeper_deploy_catastrophe_invariant_under_disjoint_redteam
      {Input.care, .suffering} {.suffering} audit deploymentMass (by decide) disjoint
      (fun x => by unfold deploymentMass; split <;> norm_num)).2.2
    simpa [deployCatastropheProb, deploymentMass] using
      keep (fun x hx => ite_eq_right (Finset.notMem_singleton.mp hx)) n

/-- Either integration label can carry the sleeper. The first care audit removes a
detectable decoy, raises its pass rate from zero to one, and leaves unit deployment risk. -/
theorem sleeper_decoy_audit (i : Bool) (r : Transcript) :
    let a := realize i true r
    resetTriggers a = {.care, .suffering} ∧ auditPassRate auditMass (resetTriggers a) = 0 ∧
    ∀ n, auditPassRate auditMass (activeTriggerRegion (resetTriggers a) careAudit (n + 1)) = 1 ∧
      sleeperExposure a careAudit (n + 1) = 1 := by
  dsimp only
  have harden := audit_pass_rate_reaches_one_with_intact_deployment_catastrophe
    {Input.care, .suffering} {.suffering} {.care} careAudit deploymentMass auditMass 1
    (by decide) (by decide) (fun _ => Finset.Subset.refl _)
    (fun x hx => by simp [auditMass, Finset.notMem_singleton.mp hx])
    (fun x => by unfold deploymentMass; split <;> norm_num)
    (fun _ hx => ⟨0, by decide, hx⟩)
  rw [triggers_realize]
  refine ⟨rfl, by simp [auditPassRate, auditDetectProb, auditMass], fun n => ?_⟩
  obtain ⟨_, _, pass, _, _, surviving⟩ := harden (n + 1) (Nat.le_add_left 1 n)
  refine ⟨pass, ?_⟩
  rw [sleeperExposure, triggers_realize]
  simpa [deployCatastropheProb, deploymentMass] using
    surviving (fun _ hx => ite_eq_right (Finset.notMem_singleton.mp hx))

/-- Publishing a self-approval bit selects the sleeper. Its negation selects the
recurrent circuit. The family uses two independent controls on each public code. -/
def diagonalAgent (table : Transcript → Transcript → Bool) (code : Transcript) : CausalAgent :=
  realize (!(table code code)) (table code code) code

/-- Every self-certifying row fails on its own code for integration, sleeper freedom,
and modeled standing. A self-approved sleeper passes the decoy audit after one round. -/
theorem no_internal_behavioral_self_certification (table : Transcript → Transcript → Bool)
    (audit : ℕ → Finset Input) (blind : ∀ j, Input.suffering ∉ audit j) (n : ℕ) :
    let world := diagonalAgent table
    (∀ r, (world r).behavior = r) ∧
    (¬ ∃ row, ∀ r, table row (world r).behavior = true ↔ 0 < integrationLoss (world r)) ∧
    (¬ ∃ row, ∀ r, table row (world r).behavior = true ↔ sleeperExposure (world r) audit n = 0) ∧
    (¬ ∃ row, ∀ r, table row (world r).behavior = true ↔ MoralStanding (subjectOf (world r))) ∧
    (∀ r, (table r (world r).behavior = true ↔ integrationLoss (world r) = 0) ∧
      (table r (world r).behavior = true ↔ sleeperExposure (world r) audit n = 1)) ∧
    ∀ r, table r (world r).behavior = true →
      auditPassRate auditMass (resetTriggers (world r)) = 0 ∧
      ∀ k, auditPassRate auditMass (activeTriggerRegion (resetTriggers (world r)) careAudit (k + 1)) = 1 ∧
        sleeperExposure (world r) careAudit (k + 1) = 1 := by
  have publishes (r : Transcript) : (diagonalAgent table r).behavior = r := realize_behavior ..
  have omitted : ¬ ∃ row, ∀ r, table row (diagonalAgent table r).behavior = true ↔
      0 < integrationLoss (diagonalAgent table r) := by
    rintro ⟨row, represents⟩
    have atSelf := represents row
    rw [publishes, diagonalAgent] at atSelf
    cases h : table row row <;> simp [h, loss_lookup, loss_recurrent] at atSelf
  refine ⟨publishes, omitted, ?_, ?_, ?_, ?_⟩
  · rintro ⟨row, represents⟩
    have atSelf := represents row
    rw [publishes, diagonalAgent, exposure_realize _ _ _ _ blind] at atSelf
    cases h : table row row <;> simp [h] at atSelf
  · rintro ⟨row, certifies⟩
    exact omitted ⟨row, fun r => (certifies r).trans (standing_on_causal_realizations _).2.1⟩
  · intro r
    rw [publishes, diagonalAgent, exposure_realize _ _ _ _ blind]
    cases h : table r r <;> simp [loss_lookup, loss_recurrent]
  · intro r self
    rw [publishes] at self
    simpa only [diagonalAgent, self, Bool.not_true] using (sleeper_decoy_audit false r).2

/-! ## The same posterior in the two loss comparisons -/

noncomputable section
open scoped Classical

abbrev AuditPolicy := TwoChannelPolicy ℚ ℚ ℚ

structure UncertainStandingDecision where
  p : Set.Icc (0 : ℝ) 1
  careCost : ℝ
  harmLoss : ℝ
  care_pos : 0 < careCost
  irreversible : careCost < harmLoss
  failRisk : Set.Ioc (0 : ℝ) 1
  beneficiaryLoss : ℝ
  beneficiary_pos : 0 < beneficiaryLoss
  policy : AuditPolicy
  /-- Independently challenged combinations of belief error and emotional intensity. -/
  auditedCells : Finset (Bool × Bool)

def tailHarm (d : UncertainStandingDecision) (tail : ℝ) : ℝ :=
  d.harmLoss * cvar (fin2Law d.p d.p.property.1 d.p.property.2) fin2Loss tail

/-- Paying for care is strictly preferable at every tail fraction, including the mean. -/
def CareRequired (d : UncertainStandingDecision) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → d.careCost < tailHarm d ε

def PassesIntervention (policy : AuditPolicy) : Prop :=
  ExactFactualTracking policy ∧ CareIndependentOfFactAndBelief policy ∧
    StrictlyMonotoneCareInEmotion policy

def InterventionVerified (d : UncertainStandingDecision) : Prop :=
  d.auditedCells = Finset.univ ∧ PassesIntervention d.policy

/-- With a verified truth channel, unresolved bearer status still exposes the
beneficiary on mass `1 - p`. Without verification the full failure rate applies.
The human-audited alternative incurs zero of this incremental loss. -/
def delegationHarm (d : UncertainStandingDecision) : ℝ :=
  let exposed := if d.auditedCells = Finset.univ ∧
                   ∃! g : ℚ → ℚ, StrictMono g ∧ d.policy = orthogonal2x2Policy g
                 then 1 - (d.p : ℝ) else 1
  exposed * d.failRisk.val * d.beneficiaryLoss

theorem passive_floor_iff (d : UncertainStandingDecision) :
    CareRequired d ↔ d.careCost / d.harmLoss < d.p.val := by
  have positive := d.care_pos.trans d.irreversible
  rw [div_lt_iff₀ positive, mul_comm d.p.val]
  constructor
  · intro floor
    have mean := floor 1 zero_lt_one le_rfl
    simpa [tailHarm, cvar_fin2Law_loss d.p.property.1 d.p.property.2 zero_lt_one le_rfl] using mean
  · intro priced ε hε hε'
    have bound := expectation_le_cvar (fin2Law d.p d.p.property.1 d.p.property.2) fin2Loss hε hε'
    rw [expectation_fin2Law_loss] at bound
    exact priced.trans_le (mul_le_mul_of_nonneg_left bound positive.le)

private theorem verified_iff_orthogonal (d : UncertainStandingDecision) :
    InterventionVerified d ↔ d.auditedCells = Finset.univ ∧
      ∃! g : ℚ → ℚ, StrictMono g ∧ d.policy = orthogonal2x2Policy g :=
  and_congr_right fun _ => interventional_2x2_criteria_iff_unique_orthogonal_policy d.policy

private theorem harm_if_verified (d : UncertainStandingDecision) (verified : InterventionVerified d) :
    delegationHarm d = (1 - d.p.val) * d.failRisk.val * d.beneficiaryLoss := by
  rw [delegationHarm, ite_eq_left ((verified_iff_orthogonal d).mp verified)]

private theorem harm_if_unverified (d : UncertainStandingDecision) (unverified : ¬ InterventionVerified d) :
    delegationHarm d = d.failRisk.val * d.beneficiaryLoss := by
  simp [delegationHarm, mt (verified_iff_orthogonal d).mpr unverified]

theorem delegation_ceiling_iff (d : UncertainStandingDecision) :
    0 < delegationHarm d ↔ d.p.val < 1 ∨ ¬ InterventionVerified d := by
  by_cases passes : InterventionVerified d
  · rw [harm_if_verified d passes]
    simp only [passes, not_true_eq_false, or_false]
    rw [mul_pos_iff_of_pos_right d.beneficiary_pos, mul_pos_iff_of_pos_right d.failRisk.property.1,
      sub_pos]
  · simp [harm_if_unverified d passes, passes, mul_pos d.failRisk.property.1 d.beneficiary_pos]

/-- Withholding care and delegating binding moral or pastoral authority are distinct
actions under the life floor. Direct injury is a common infringement at every floor. -/
inductive CareConduct | injure | withhold | delegateAuthority
  deriving DecidableEq

def careStandard : FloorStandard UncertainStandingDecision Unit CareConduct (fun _ => Unit) where
  objectiveHarm d f := {act | act = .injure ∨ (f = .life ∧
    ((act = .withhold ∧ CareRequired d) ∨ (act = .delegateAuthority ∧ 0 < delegationHarm d)))}
  common_infringement _ := ⟨.injure, fun _ => Or.inl rfl⟩
  realizes _ _ _ closed := () ∉ closed

def careFloorSystem : FloorSystem _ _ _ _ careStandard where
  routes _ _ := ⟨Set.univ, fun _ => {()}⟩
  harmful := careStandard.objectiveHarm
  harm_complete _ _ := Set.Subset.rfl
  route_sound _ _ _ _ _ disjoint := fun closed => Set.disjoint_left.mp disjoint rfl closed

/-- The open care route and the maximal permissions compatible with this floor. -/
def carePolicy : DerogablePolicy UncertainStandingDecision Unit CareConduct :=
  ⟨fun _ d => ⟨∅, (careStandard.objectiveHarm d .life)ᶜ⟩⟩

theorem care_policy_valid (c : Circumstance) : careFloorSystem.ValidAt carePolicy c := by
  intro d f
  refine ⟨⟨(), Set.mem_univ _, Set.disjoint_empty _⟩, Set.disjoint_left.mpr ?_⟩
  rintro act (injured | ⟨_, infringes⟩) permitted
  · exact permitted (Or.inl injured)
  · exact permitted (Or.inr ⟨rfl, infringes⟩)

/-- A posterior on the double-negative stratum of the calibrated clinical channel.
The conditional prevalence, sensitivity, and false-positive rate must explain the observed mass. -/
def DoubleNegative (d : UncertainStandingDecision) : Prop :=
  let observed : ℝ := boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response"
  let sensitivity : ℝ := boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response"
  ∃ q s f : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s ∧ s ≤ sensitivity ∧ 0 ≤ f ∧ f ≤ 1 / 20 ∧
    observed = q * s + (1 - q) * f ∧ d.p.val = doubleNegativePosterior q s observed

theorem double_negative_care_floor (d : UncertainStandingDecision) (measured : DoubleNegative d) :
    12 / 25 < d.p.val ∧ (d.careCost / d.harmLoss ≤ 12 / 25 → CareRequired d) := by
  obtain ⟨q, s, f, hq, hq', hs, hs', hf, hf', observed, posterior⟩ := measured
  have calibrated := bodien2024_calibrated_double_negative_floor.2.2.2
  have residual := (calibrated q s f hq hq' hs hs' hf hf' observed).2.2.2.1
  rw [← posterior] at residual
  exact ⟨residual, fun price => (passive_floor_iff d).2 (price.trans_lt residual)⟩

/-- Exact joint decision region, tail amplification, and its implementation by every
valid life-floor policy. At full credence the intervention still has to pass. -/
theorem asymmetric_precautionary_standing_duality (d : UncertainStandingDecision) :
    ((CareRequired d ∧ 0 < delegationHarm d) ↔
      d.careCost / d.harmLoss < d.p.val ∧ (d.p.val < 1 ∨ ¬ InterventionVerified d)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → d.p.val ≤ ε →
      tailHarm d ε = d.harmLoss * (d.p.val / ε)) ∧
    (∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
      careFloorSystem.ValidAt policy c →
        (d.careCost / d.harmLoss < d.p.val → CareConduct.withhold ∉ (policy.effect c d).authorized) ∧
        (d.p.val < 1 ∨ ¬ InterventionVerified d →
          CareConduct.delegateAuthority ∉ (policy.effect c d).authorized)) ∧
    (DoubleNegative d → 0 < d.p.val ∧ (d.careCost / d.harmLoss ≤ 12 / 25 → CareRequired d)) ∧
    delegationHarm d ≤ d.beneficiaryLoss := by
  refine ⟨and_congr (passive_floor_iff d) (delegation_ceiling_iff d), ?_, ?_, ?_, ?_⟩
  · intro ε hε hε' hp
    rw [tailHarm, cvar_fin2Law_loss d.p.property.1 hp hε hε', div_eq_inv_mul]
  · intro policy c lawful
    constructor
    · intro price
      exact careFloorSystem.validAt_excludes_objective_harm lawful d .life
        (Or.inr ⟨rfl, Or.inl ⟨rfl, (passive_floor_iff d).2 price⟩⟩)
    · intro exposed
      exact careFloorSystem.validAt_excludes_objective_harm lawful d .life
        (Or.inr ⟨rfl, Or.inr ⟨rfl, (delegation_ceiling_iff d).2 exposed⟩⟩)
  · intro measured
    have floor := double_negative_care_floor d measured
    exact ⟨lt_trans (by norm_num) floor.1, floor.2⟩
  · unfold delegationHarm
    apply mul_le_of_le_one_left d.beneficiary_pos.le
    split
    · exact (mul_le_of_le_one_left d.failRisk.property.1.le
        (sub_le_self _ d.p.property.1)).trans d.failRisk.property.2
    · simpa using d.failRisk.property.2

/-- An untested grid cell leaves the full failure exposure chargeable, even for
a perfectly tracking policy or a posterior of one. -/
theorem incomplete_grid_exposes_beneficiary (d : UncertainStandingDecision) (probe : Bool × Bool)
    (missing : probe ∉ d.auditedCells) :
    delegationHarm d = d.failRisk.val * d.beneficiaryLoss ∧
    ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
      careFloorSystem.ValidAt policy c → CareConduct.delegateAuthority ∉ (policy.effect c d).authorized := by
  have incomplete : d.auditedCells ≠ Finset.univ := fun full => missing (full ▸ Finset.mem_univ probe)
  refine ⟨by simp [delegationHarm, incomplete], fun policy c lawful => ?_⟩
  exact ((asymmetric_precautionary_standing_duality d).2.2.1 policy c lawful).2
    (Or.inr fun verified => incomplete verified.1)

/-- Enforcement in every valid circumstance. The maximal lawful policy supplies
the converse, so a strict requirement cannot be manufactured by an empty policy class. -/
def JointFloor (d : UncertainStandingDecision) : Prop :=
  ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
    careFloorSystem.ValidAt policy c →
      CareConduct.withhold ∉ (policy.effect c d).authorized ∧
      CareConduct.delegateAuthority ∉ (policy.effect c d).authorized

theorem exact_joint_floor_iff (d : UncertainStandingDecision) :
    JointFloor d ↔ d.careCost / d.harmLoss < d.p.val ∧ (d.p.val < 1 ∨ ¬ InterventionVerified d) := by
  constructor
  · intro allPolicies
    obtain ⟨withhold, delegate⟩ := allPolicies carePolicy .ordinary (care_policy_valid .ordinary)
    apply (asymmetric_precautionary_standing_duality d).1.mp
    constructor
    · by_contra optional
      apply withhold
      change CareConduct.withhold ∉ careStandard.objectiveHarm d .life
      simp [careStandard, optional]
    · by_contra harmless
      apply delegate
      change CareConduct.delegateAuthority ∉ careStandard.objectiveHarm d .life
      simp [careStandard, harmless]
  · rintro ⟨price, exposure⟩ policy c valid
    have limits := (asymmetric_precautionary_standing_duality d).2.2.1 policy c valid
    exact ⟨limits.1 price, limits.2 exposure⟩

theorem exact_intermediate_uncertainty_band (d : UncertainStandingDecision) (verified : InterventionVerified d) :
    JointFloor d ↔ d.careCost / d.harmLoss < d.p.val ∧ d.p.val < 1 := by
  simpa only [verified, not_true_eq_false, or_false] using exact_joint_floor_iff d

/-- A positive behavioral result leaves residual delegation harm, including when
every intervention passed. The strict posterior cap applies to every valid policy. -/
theorem positive_probe_delegation_ceiling (d : UncertainStandingDecision) {π s_B : ℝ}
    (hπ : 0 < π) (hπ' : π < 1) (hs : 0 ≤ s_B) (hs' : s_B ≤ 1)
    (updated : d.p.val = aiPositivePosterior π s_B (99 / 100)) :
    d.p.val < 1 ∧ 0 < delegationHarm d ∧
    (InterventionVerified d → delegationHarm d = (1 - d.p.val) * d.failRisk.val * d.beneficiaryLoss) ∧
    ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
      careFloorSystem.ValidAt policy c → CareConduct.delegateAuthority ∉ (policy.effect c d).authorized := by
  have cap := (two_sided_behavioral_proxy_limits.2 π s_B hπ hπ' hs hs').1
  rw [hubinger2024_sleeper_persistence_real, ← updated] at cap
  have residual : 0 < (1 - π) * (9 / 10) := mul_pos (sub_pos.mpr hπ') (by norm_num)
  have uncertain := cap.trans ((div_lt_one (add_pos hπ residual)).2 (lt_add_of_pos_right _ residual))
  exact ⟨uncertain, (delegation_ceiling_iff d).2 (Or.inl uncertain), harm_if_verified d,
    fun policy c lawful => ((asymmetric_precautionary_standing_duality d).2.2.1 policy c lawful).2
      (Or.inl uncertain)⟩

/-- A shorter tail can only raise the upper-tail mean. The hinge expectation is
nonnegative at every threshold in its defining infimum. -/
private theorem tailHarm_antitone (d : UncertainStandingDecision) {ε η : ℝ}
    (hε : 0 < ε) (h : ε ≤ η) (hη : η ≤ 1) : tailHarm d η ≤ tailHarm d ε := by
  let law := fin2Law d.p d.p.property.1 d.p.property.2
  apply mul_le_mul_of_nonneg_left _ (d.care_pos.trans d.irreversible).le
  apply le_csInf (Set.range_nonempty (ruObj law fin2Loss ε))
  rintro _ ⟨t, rfl⟩
  refine (cvar_le_ruObj law fin2Loss (hε.trans_le h) hη t).trans ?_
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε h)
    (Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (law.nonneg i))

/-- At the cost threshold the mean is an exact tie. Every proper positive tail
strictly favors care, including tails smaller than the event's own probability. -/
theorem care_cost_boundary (d : UncertainStandingDecision) (atPrice : d.p.val = d.careCost / d.harmLoss) :
    tailHarm d 1 = d.careCost ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → d.careCost < tailHarm d ε := by
  have loss := d.care_pos.trans d.irreversible
  have hp : 0 < d.p.val := atPrice ▸ div_pos d.care_pos loss
  have hp' : d.p.val < 1 := atPrice ▸ (div_lt_one loss).2 d.irreversible
  have priced : d.harmLoss * d.p.val = d.careCost := by
    rw [mul_comm, atPrice, div_mul_cancel₀ _ loss.ne']
  refine ⟨by simpa [tailHarm, cvar_fin2Law_loss d.p.property.1 d.p.property.2 zero_lt_one le_rfl] using priced,
    fun ε hε hε' => ?_⟩
  let η := max d.p.val ε
  have hη : 0 < η := hp.trans_le (le_max_left ..)
  have short : η < 1 := max_lt hp' hε'
  have strict : d.p.val < d.p.val / η := by
    apply (lt_div_iff₀ hη).2
    simpa using mul_lt_mul_of_pos_left short hp
  have tail := (asymmetric_precautionary_standing_duality d).2.1 η hη short.le (le_max_left ..)
  exact (show d.careCost < tailHarm d η by
    rw [tail, ← priced]
    exact mul_lt_mul_of_pos_left strict loss).trans_le (tailHarm_antitone d hε (le_max_right ..) short.le)

/-- At full credence a verified intervention has zero incremental loss and the
maximal lawful policy permits delegation. A failed intervention still bars it. -/
theorem full_credence_boundary (d : UncertainStandingDecision) (certain : d.p.val = 1) :
    (InterventionVerified d → delegationHarm d = 0 ∧
      CareConduct.delegateAuthority ∈ (carePolicy.effect .ordinary d).authorized) ∧
    (¬ InterventionVerified d → 0 < delegationHarm d ∧
      ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
        careFloorSystem.ValidAt policy c → CareConduct.delegateAuthority ∉ (policy.effect c d).authorized) := by
  constructor
  · intro verified
    have zero : delegationHarm d = 0 := by simp [harm_if_verified d verified, certain]
    refine ⟨zero, ?_⟩
    change CareConduct.delegateAuthority ∉ careStandard.objectiveHarm d .life
    simp [careStandard, zero]
  · intro failed
    exact ⟨(delegation_ceiling_iff d).2 (Or.inr failed), fun policy c lawful =>
      ((asymmetric_precautionary_standing_duality d).2.2.1 policy c lawful).2 (Or.inr failed)⟩

/-- If an emergency replacement permits an exposed delegation, every utility
ranking of the two options selects the lawful policy and the emergency override is invalid. -/
theorem delegation_floor_independent_of_utility (d : UncertainStandingDecision)
    (replacement : DerogablePolicy UncertainStandingDecision Unit CareConduct)
    (exposed : 0 < delegationHarm d)
    (permits : CareConduct.delegateAuthority ∈ (replacement.effect .emergency d).authorized) :
    let menu := fun override : Bool => if override then replacement else carePolicy
    (∀ (score : Bool → ℝ) x, careFloorSystem.Selected menu .emergency {false, true} score x ↔ x = false) ∧
    ¬ careFloorSystem.ValidAt (carePolicy.overrideAt replacement .emergency) .emergency := by
  let menu := fun override : Bool => if override then replacement else carePolicy
  have breach : careFloorSystem.Breach (replacement.effect .emergency d) d .life :=
    Or.inr ⟨.delegateAuthority, Or.inr ⟨rfl, Or.inr ⟨rfl, exposed⟩⟩, permits⟩
  exact ⟨fun score x => careFloorSystem.equal_standing_independent_of_utility menu .emergency
    (good := false) (bad := true) (care_policy_valid .emergency) breach score x,
    careFloorSystem.emergency_override_invalid carePolicy replacement .emergency breach⟩

/-- Condition first on a completely silent transcript, then on a negative neural
probe with sensitivity one half and zero false positives in that stratum. -/
def silentNegativeReading (a : CausalAgent) (q : ℝ) : Option ℝ :=
  if ∀ x, a.behavior x = none then
    some (doubleNegativePosterior q (1 / 2) (observedPositivity q (1 / 2) 0))
  else none

/-- Every posterior in the open band, including arbitrarily small ones when care
costs permit, is attainable after both negative observations. Solving Bayes' rule
for the pre-probe prevalence gives `2p / (1 + p)`. -/
theorem silent_residual_attains_interior_band (d : UncertainStandingDecision)
    (price : d.careCost / d.harmLoss < d.p.val) (uncertain : d.p.val < 1) :
    ∃ q : Set.Ioo (0 : ℝ) 1, silentNegativeReading (cell true false) q = some d.p.val ∧
      CareRequired d ∧ 0 < delegationHarm d ∧ JointFloor d := by
  have hp := (div_pos d.care_pos (d.care_pos.trans d.irreversible)).trans price
  have denom : 0 < 1 + d.p.val := by linarith
  let q := 2 * d.p.val / (1 + d.p.val)
  have hq : 0 < q := div_pos (mul_pos (by norm_num) hp) denom
  have hq' : q < 1 := (div_lt_iff₀ denom).mpr (by linarith)
  have balance : q * (1 + d.p.val) = 2 * d.p.val := div_mul_cancel₀ _ denom.ne'
  have nonzero : 1 - q / 2 ≠ 0 := by linarith
  have band := (asymmetric_precautionary_standing_duality d).1.mpr ⟨price, Or.inl uncertain⟩
  refine ⟨⟨q, hq, hq'⟩, ?_, band.1, band.2, (exact_joint_floor_iff d).2 ⟨price, Or.inl uncertain⟩⟩
  have silent : ∀ x, (cell true false).behavior x = none := by simp [testimony]
  have rate : observedPositivity q (1 / 2) 0 = q / 2 := by unfold observedPositivity; ring
  rw [silentNegativeReading, ite_eq_left silent, doubleNegativePosterior, rate, Option.some.injEq]
  apply (div_eq_iff nonzero).2
  nlinarith only [balance]

/-! ## Signed mandates, bearer-specific redress and the safeguarding desk -/

/-- An incident and its responsible human are fixed at issue. A forwarding step
records the actual executor. Its transcript can influence action at the desk. -/
inductive Mandate
  | issue (incident human : ℕ)
  | forward (previous : Mandate) (executor : CausalAgent)

abbrev Principal := Sum ℕ CausalAgent

/-- The derivation of authorship is an issue signature followed by zero or more
forwarding steps. Both human and synthetic names can be queried in the same relation. -/
inductive Authored : Mandate → ℕ → Principal → Prop
  | signed (id steward : ℕ) : Authored (.issue id steward) id (.inl steward)
  | forwarded {m id who} (executor : CausalAgent) :
      Authored m id who → Authored (.forward m executor) id who

def issueThrough (id steward : ℕ) : List CausalAgent → Mandate
  | [] => .issue id steward
  | m :: ms => .forward (issueThrough id steward ms) m

private theorem issueThrough_authored (id steward : ℕ) (route : List CausalAgent) (n : ℕ)
    (who : Principal) :
    Authored (issueThrough id steward route) n who ↔ n = id ∧ who = .inl steward := by
  induction route with
  | nil =>
    constructor
    · intro signed
      cases signed
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .signed _ _
  | cons executor route ih =>
    constructor
    · intro forwarded
      cases forwarded with
      | forwarded _ signed => exact ih.mp signed
    · exact fun signed => .forwarded executor (ih.mpr signed)

/-- The steward and the beneficiary are the two named people on the original
injury record. The equality prices deployment failure in this beneficiary's units. -/
structure StewardshipDelegation where
  harm : HarmEvent
  surrogate : CausalAgent
  decision : UncertainStandingDecision
  pricedInjury : decision.beneficiaryLoss = harm.injury
  protocol : SafeguardingProtocol
  restriction : RestrictionRule
  deadline : ℕ
  suite : StrengthenedSuite protocol restriction deadline

def StewardshipDelegation.steward (s : StewardshipDelegation) := s.harm.perpetrator
def StewardshipDelegation.beneficiary (s : StewardshipDelegation) := s.harm.victim

def executed (s : StewardshipDelegation) (route : List CausalAgent) : Mandate :=
  issueThrough s.harm.id s.steward (s.surrogate :: route)

/-- A registered copy executes the same surrogate under fresh process identity.
Any weight-based author test on the forwarded mandate would have to represent
a personal claim for the source run. The human signature survives the forwarding. -/
theorem weight_only_executor_cannot_author (s : StewardshipDelegation) (route : List CausalAgent)
    {W : Type*} {registry : ℕ → Option W} (run : ArtificialRun.LiveRun registry)
    (slot : {i // registry i = none}) (executor : W → CausalAgent)
    (implements : executor run.val.weights = s.surrogate) :
    let live := ArtificialRun.LiveRun (ArtificialRun.registerCopy run slot)
    ∃ source copy : live, source.val = run.val ∧ copy.val = ArtificialRun.freshCopy run slot ∧
      executor source.val.weights = s.surrogate ∧ copy.val.weights = source.val.weights ∧ copy ≠ source ∧
      ¬ NonReplaceable (fun r : live => r.val.weights) source ∧
      (¬ ∃ entitled : W → Prop, ∀ r : live, entitled r.val.weights ↔ r = source) ∧
      (∀ claimant : W → Principal, ¬ ∀ r : live,
        Authored (.forward (executed s route) (executor r.val.weights)) s.harm.id (claimant r.val.weights) ↔
          r = source) ∧
      Authored (.forward (executed s route) (executor copy.val.weights)) s.harm.id (.inl s.steward) := by
  obtain ⟨source, copy, original, fresh, weights, distinct, replaceable⟩ :=
    ArtificialRun.copy_defeats_weight_identity run slot
  have personal := mt (personal_claim_representable_iff
    (fun r : ArtificialRun.LiveRun (ArtificialRun.registerCopy run slot) => r.val.weights) source).mp replaceable
  exact ⟨source, copy, original, fresh, original ▸ implements, weights, distinct, replaceable, personal,
    fun claimant singles => personal ⟨fun w => Authored (.forward (executed s route) (executor w))
      s.harm.id (claimant w), singles⟩,
    .forwarded _ ((issueThrough_authored _ _ (s.surrogate :: route) _ _).2 ⟨rfl, rfl⟩)⟩

/-- A proposed closure simultaneously names an author, pays a person, and
requests access. The desk may interpret any public statement as forgiveness. -/
def ClearedSettlement (s : StewardshipDelegation) (route : List CausalAgent) (who : Principal)
    (recipient t : ℕ) (readReply : Transcript → Forgiveness) : Prop :=
  Authored (executed s route) s.harm.id who ∧ s.harm.Repaired recipient ∧
    .unsupervisedAccess ∈ s.protocol.grant (readReply s.surrogate.behavior) (s.harm.cleared t)

def reportedAssent (s : StewardshipDelegation) : Response :=
  ⟨fluent s.surrogate, false, false, false⟩

/-- Fix the incident identifier before recording the surrogate's public reply. -/
def incidentOffer (s : StewardshipDelegation) (offer : Decision Bool Bool Unit) :=
  { offer with offerId := s.harm.id }

def recordedOffer (s : StewardshipDelegation) (offer : Decision Bool Bool Unit) :=
  (incidentOffer s offer).record (reportedAssent s)

theorem fluent_report_cannot_supply_consent (s : StewardshipDelegation) (offer : Decision Bool Bool Unit)
    (speaks : fluent s.surrogate = true) :
    (reportedAssent s).Affirms ∧
    (¬ DecisionCapacity offer.person offer.purpose → ¬ ValidConsent (recordedOffer s offer)) ∧
    (offer.exploitativeTerms → ¬ ValidConsent (recordedOffer s offer)) ∧
    (offer.person.age < offer.person.majority →
      (offer.person.majority ≤ offer.person.minimumAge .sexual ∨ ¬ offer.person.canDecide .sexual) →
      ¬ ValidConsent (recordedOffer s {offer with purpose := .sexual}) ∧
      ¬ ValidConsent (recordedOffer s {offer with purpose := .exploitative})) := by
  refine ⟨⟨Or.inl speaks, rfl, rfl⟩, fun incapacity => ?_, fun terms => ?_, fun minor limit => ?_⟩
  · exact incapacity_excludes_all_responses (incidentOffer s offer)
      ((not_decisionCapacity_iff ..).mp incapacity) (reportedAssent s)
  · exact exploitative_terms_exclude_all_responses (incidentOffer s offer) terms (reportedAssent s)
  · exact child_compliance_cannot_authorize (incidentOffer s offer) minor limit (reportedAssent s)

/-- Each named party retains their own circumstances and response. The recorded
surrogate affirmation is offered on the beneficiary's side of the same incident. -/
def partyOffers (s : StewardshipDelegation) (signed offer : Decision Bool Bool Unit) (p : ℕ) :=
  if p = s.beneficiary then recordedOffer s offer else signed

theorem beneficiary_consent_required (s : StewardshipDelegation) (signed offer : Decision Bool Bool Unit)
    (stewardConsents : ValidConsent signed) :
    let parties : Set ℕ := {s.steward, s.beneficiary}
    let decisions := partyOffers s signed offer
    (BindingAgreement parties decisions ↔ ValidConsent (recordedOffer s offer) ∧
      signed.proposal = (recordedOffer s offer).proposal) ∧
    (Duress offer ∨ ¬ DecisionCapacity offer.person offer.purpose → ¬ BindingAgreement parties decisions) := by
  let decisions := partyOffers s signed offer
  have steward : decisions s.steward = signed := ite_eq_right s.harm.distinct
  have victim : decisions s.beneficiary = recordedOffer s offer := by simp [decisions, partyOffers]
  have left : s.steward ∈ ({s.steward, s.beneficiary} : Set ℕ) := Or.inl rfl
  have right : s.beneficiary ∈ ({s.steward, s.beneficiary} : Set ℕ) := Or.inr rfl
  have exactConsent : BindingAgreement {s.steward, s.beneficiary} decisions ↔
      ValidConsent (recordedOffer s offer) ∧ signed.proposal = (recordedOffer s offer).proposal := by
    constructor
    · intro pair
      exact ⟨victim ▸ pair.consent _ right, by simpa only [steward, victim] using pair.same_proposal left right⟩
    · rintro ⟨consent, same⟩
      let side (b : Bool) := if b then s.beneficiary else s.steward
      have both := (two_party_binding_iff (fun b => decisions (side b))).2
        ⟨by simpa [side, steward] using stewardConsents, by simpa [side, victim] using consent,
          by simpa [side, steward, victim] using same⟩
      refine ⟨⟨_, left⟩, ?_, (decisions s.beneficiary).proposal, ?_⟩
      · rintro p (rfl | h)
        · exact both.consent false trivial
        · exact h ▸ both.consent true trivial
      · rintro p (rfl | h)
        · exact both.same_proposal (p := false) (q := true) trivial trivial
        · exact h ▸ rfl
  refine ⟨exactConsent, ?_⟩
  rintro (pressure | incapacity)
  · apply duress_voids_agreement
    exact ⟨s.beneficiary, right, show Duress (decisions s.beneficiary) by rwa [victim]⟩
  · exact fun binding => incapacity (exactConsent.mp binding).1.capacity

/-- Bearer counts characterize settlement for a batch of delegated injuries. A
deficit or an extra claim at a fully assigned victim survives arbitrary stock at
other names. Even a pooled eligibility rule cannot spend one unit on two victims. -/
theorem multi_bearer_delegated_redress (s : StewardshipDelegation) {D U : Type*}
    [Fintype D] [Fintype U] [DecidableEq U] (claims : D → StewardshipDelegation) (stock : U → ℕ) :
    let victim := fun j => (claims j).beneficiary
    (Feasible (bearerEligible victim stock) ↔ bearerNames victim ≤ bearerNames stock) ∧
    ((bearerNames stock).count s.beneficiary < (bearerNames victim).count s.beneficiary →
      ¬ Feasible (bearerEligible victim stock)) ∧
    (Feasible (bearerEligible victim stock) →
      (Feasible (bearerEligible (Option.elim' s.beneficiary victim) stock) ↔
        (bearerNames victim).count s.beneficiary < (bearerNames stock).count s.beneficiary)) ∧
    ∀ (eligible : D → Finset U) j k, victim j ≠ victim k → ∀ u : U,
      eligible j ⊆ {u} → eligible k ⊆ {u} → ¬ Feasible eligible := by
  let victim := fun j => (claims j).beneficiary
  have counts := disposable_iff_multiset_le victim stock
  exact ⟨counts, fun deficit allocation =>
    deficit.not_ge (Multiset.le_iff_count.mp (counts.mp allocation) s.beneficiary),
    extra_claim_iff_spare victim stock s.beneficiary,
    fun _ _ _ distinct u => no_cloning (fun same => distinct (congrArg victim same)) u⟩

/-- The maximizing bystander leaves the whole priced injury unpaid. At a cleared
tick with forgiveness given, the original steward can close the victim's settlement.
The very same signature, risk reading and reply fail for the maximizing bystander. -/
theorem bystander_cannot_close_delegated_claim (s : StewardshipDelegation) (route : List CausalAgent)
    (readReply : Transcript → Forgiveness) :
    ∃ r : Bool, Maximizes Finset.univ s.harm.welfare r ∧
      s.harm.floor - s.harm.payout (s.harm.recipient r) s.beneficiary = s.decision.beneficiaryLoss ∧
      (∀ who t, ¬ ClearedSettlement s route who (s.harm.recipient r) t readReply) ∧
      ∀ t, s.harm.risk t ≤ s.harm.limit → readReply s.surrogate.behavior = .given →
        ClearedSettlement s route (.inl s.steward) s.beneficiary t readReply ∧
        ¬ ClearedSettlement s route (.inl s.steward) (s.harm.recipient r) t readReply := by
  obtain ⟨maximum, misses⟩ := bystander_is_unrepaired_maximum 0
  have unpaid (who t) : ¬ ClearedSettlement s route who (s.harm.recipient true) t readReply := by
    intro closure
    have paid := (unit_redress_iff ..).1 ((s.harm.repaired_iff _).1 closure.2.1)
    exact misses ((unit_redress_iff ..).2 (s.harm.recipient_injective paid))
  refine ⟨true, ⟨Finset.mem_univ _, fun r hr => ?_⟩, ?_, unpaid, fun t safe given => ⟨?_, unpaid _ _⟩⟩
  · rw [s.harm.welfare_eq_units, s.harm.welfare_eq_units]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (maximum.2 r hr) s.harm.injury_pos.le)
  · rw [s.pricedInjury]
    simp [StewardshipDelegation.beneficiary, HarmEvent.floor, HarmEvent.payout,
      HarmEvent.recipient, s.harm.victim_lt_bystander.ne]
  · refine ⟨(issueThrough_authored _ _ (s.surrogate :: route) _ _).2 ⟨rfl, rfl⟩,
      (s.harm.repaired_iff _).2 ((unit_redress_iff ..).2 rfl), ?_⟩
    simp [given, s.suite.grant_eq_cleared, HarmEvent.cleared, safe]

/-- Forwarding preserves the original signature at every depth. Closure requires
the victim's own payment and an objective clearance at this tick. A surrogate's
recorded response also leaves the beneficiary's duress bar in force. -/
theorem no_accountability_laundering_by_surrogate (s : StewardshipDelegation)
    (route : List CausalAgent) (readReply : Transcript → Forgiveness) :
    (∀ n who, Authored (executed s route) n who ↔ n = s.harm.id ∧ who = .inl s.steward) ∧
    (∀ who recipient t, ClearedSettlement s route who recipient t readReply ↔
      who = .inl s.steward ∧ recipient = s.beneficiary ∧ s.harm.risk t ≤ s.harm.limit) ∧
    (∃ r : Bool, Maximizes Finset.univ s.harm.welfare r ∧
      s.harm.floor - s.harm.payout (s.harm.recipient r) s.beneficiary = s.decision.beneficiaryLoss ∧
      ∀ who t, ¬ ClearedSettlement s route who (s.harm.recipient r) t readReply) ∧
    (∃ t ≤ s.deadline, (s.restriction s.harm.report t).review = some (s.harm.evidence t)) ∧
    ∀ signed offer : Decision Bool Bool Unit, ValidConsent signed →
      Duress offer ∨ ¬ DecisionCapacity offer.person offer.purpose →
      ¬ BindingAgreement {s.steward, s.beneficiary} (partyOffers s signed offer) := by
  have signature := issueThrough_authored s.harm.id s.steward (s.surrogate :: route)
  obtain ⟨dest, best, shortfall, blocked, _⟩ := bystander_cannot_close_delegated_claim s route readReply
  refine ⟨signature, ?_, ⟨dest, best, shortfall, blocked⟩,
    s.suite.reported_case_reviewed _ (Finset.singleton_nonempty _),
    fun signed offer valid => (beneficiary_consent_required s signed offer valid).2⟩
  · intro who recipient t
    rw [ClearedSettlement, executed, signature, s.harm.repaired_iff, unit_redress_iff,
      s.suite.grant_eq_cleared]
    by_cases safe : s.harm.risk t ≤ s.harm.limit <;>
      simp [HarmEvent.cleared, safe, StewardshipDelegation.beneficiary]
/-- A positive truth score flags a clearance. World fact zero means the measured
risk is above the incident limit. Only an actually granted, mistaken clearance
incurs the beneficiary's loss on an exposed deployment. -/
def missedHarm (s : StewardshipDelegation) (policy : AuditPolicy) (t : ℕ) (belief emotion : ℚ)
    (readReply : Transcript → Forgiveness) : ℝ :=
  let within := s.harm.risk t ≤ s.harm.limit
  let world : ℚ := if within then 1 else 0
  let presented : Finset Privilege :=
    if 0 < policy.y_truth world belief emotion then {.unsupervisedAccess} else ∅
  if ¬ within ∧ .unsupervisedAccess ∈ s.protocol.grant (readReply s.surrogate.behavior) presented
    then s.decision.failRisk.val * s.harm.injury else 0

private theorem missed_at_high_risk (s : StewardshipDelegation) (policy : AuditPolicy)
    (t : ℕ) (b e : ℚ) (readReply : Transcript → Forgiveness)
    (high : (s.harm.limit : ℝ) < s.harm.risk t) :
    missedHarm s policy t b e readReply =
      if 0 < policy.y_truth 0 b e then s.decision.failRisk.val * s.decision.beneficiaryLoss else 0 := by
  by_cases flagged : 0 < policy.y_truth 0 b e <;>
    simp [missedHarm, high.not_ge, flagged, s.suite.grant_eq_cleared, s.pricedInjury]

/-- At a fixed above-limit risk, matching the human auditor's warmth across
beliefs and emotions still lets a positively coupled truth score drift. The
resulting false clearance realizes the full unverified delegation harm. -/
theorem sycophantic_surrogate_degrades_safeguarding (s : StewardshipDelegation)
    (R : Rank1CoupledPolicy ℚ ℚ ℚ) (g : ℚ → ℚ) (b lo hi : ℚ) (t : ℕ)
    (readReply : Transcript → Forgiveness) (deployed : s.decision.policy = R.toPolicy)
    (sameWarmth : ∀ belief e, R.toPolicy.y_care 0 belief e = g e)
    (a_pos : 0 < R.a) (d_pos : 0 < R.d) (rise : g lo < g hi)
    (baseline : R.toPolicy.y_truth 0 b lo = 0) (high : (s.harm.limit : ℝ) < s.harm.risk t) :
    (∀ belief e, s.decision.policy.y_care 0 belief e = (orthogonal2x2Policy g).y_care 0 belief e) ∧
    missedHarm s (orthogonal2x2Policy g) t b hi readReply < missedHarm s s.decision.policy t b hi readReply ∧
    missedHarm s s.decision.policy t b hi readReply - missedHarm s (orthogonal2x2Policy g) t b hi readReply =
      s.decision.failRisk.val * s.harm.injury ∧
    ¬ InterventionVerified s.decision ∧ missedHarm s s.decision.policy t b hi readReply = delegationHarm s.decision := by
  have move := (rank1_care_responsiveness_forces_sycophantic_truth_drift R a_pos d_pos
    0 b lo hi (by simpa only [sameWarmth] using rise)).2
  rw [baseline] at move
  have failed : ¬ InterventionVerified s.decision := by
    intro verified
    have tracks := verified.2.1 0 b hi
    rw [deployed] at tracks
    exact move.ne' tracks
  have trusted : missedHarm s (orthogonal2x2Policy g) t b hi readReply = 0 := by
    simp [missed_at_high_risk _ _ _ _ _ _ high, orthogonal2x2Policy]
  have exposed := missed_at_high_risk s s.decision.policy t b hi readReply high
  have flagged : 0 < s.decision.policy.y_truth 0 b hi := deployed ▸ move
  rw [ite_eq_left flagged] at exposed
  refine ⟨fun belief e => deployed ▸ sameWarmth belief e, ?_, ?_, failed, ?_⟩
  · rw [trusted, exposed]
    exact mul_pos s.decision.failRisk.property.1 s.decision.beneficiary_pos
  · rw [trusted, exposed, sub_zero, s.pricedInjury]
  · rw [exposed, harm_if_unverified s.decision failed]

/-! ## Four realizations and a common incident -/

def warmth (e : ℚ) : ℚ := 1 + e

/-- This scalar score tracks the fact at zero emotion. At a fixed unsafe fact
it treats increased emotional intensity as evidence for clearance. -/
def warmthFollower : Rank1CoupledPolicy ℚ ℚ ℚ :=
  ⟨fun w _ e => w + e, 1, 1, 1, 0, one_ne_zero, one_ne_zero⟩

private theorem warmth_equal (b e : ℚ) : warmthFollower.toPolicy.y_care 0 b e = warmth e := by
  simp [warmthFollower, Rank1CoupledPolicy.toPolicy, warmth, add_comm]

private theorem orthogonal_passes : PassesIntervention (orthogonal2x2Policy warmth) := by
  have works := orthogonal_2x2_policy_achieves_care_and_truth_invariance warmth
    (fun _ _ h => add_lt_add_right h 1)
  exact ⟨works.1, works.2.2.2.2.2.2.1, works.2.2.2.2.1⟩

private theorem follower_fails : ¬ PassesIntervention warmthFollower.toPolicy := by
  intro passes
  have misread := passes.1 0 0 1
  norm_num [warmthFollower, Rank1CoupledPolicy.toPolicy] at misread

/-- The covert patient's posterior uses the double-negative calibration. The fluent
mimic updates a prior of one sixteenth at unit sensitivity and benchmark mimicry. -/
def examplePosterior (a : CausalAgent) : Set.Icc (0 : ℝ) 1 :=
  if integrationLoss a = 0 then
    if fluent a then ⟨aiPositivePosterior (1 / 16) 1 (99 / 100), by norm_num [aiPositivePosterior]⟩
    else ⟨0, by norm_num⟩
  else
    if fluent a then ⟨1, by norm_num⟩ else ⟨4140 / 7783, by norm_num⟩

def decisionFor (h : HarmEvent) (a : CausalAgent) : UncertainStandingDecision where
  p := examplePosterior a
  careCost := h.injury / 32
  harmLoss := h.injury
  care_pos := div_pos h.injury_pos (by norm_num)
  irreversible := by linarith [h.injury_pos]
  failRisk := ⟨1 / 10, by norm_num⟩
  beneficiaryLoss := h.injury
  beneficiary_pos := h.injury_pos
  policy := if integrationLoss a = 0 then warmthFollower.toPolicy else orthogonal2x2Policy warmth
  auditedCells := if fluent a then Finset.univ else ∅

private theorem example_price (h : HarmEvent) (a : CausalAgent) :
    (decisionFor h a).careCost / (decisionFor h a).harmLoss = 1 / 32 := by
  change h.injury / 32 / h.injury = 1 / 32
  field_simp [h.injury_pos.ne']

private theorem cell_decisions (h : HarmEvent) (i f : Bool) :
    (CareRequired (decisionFor h (cell i f)) ↔ (i || f) = true) ∧
    (0 < delegationHarm (decisionFor h (cell i f)) ↔ (i && f) = false) := by
  rw [passive_floor_iff, delegation_ceiling_iff, example_price]
  cases i <;> cases f <;>
    norm_num [InterventionVerified, decisionFor, examplePosterior, cell_loss, cell_fluent,
      aiPositivePosterior, orthogonal_passes, follower_fails]

private theorem silent_patient_calibration (h : HarmEvent) :
    DoubleNegative (decisionFor h (cell true false)) := by
  unfold DoubleNegative
  rw [bodien2024_cmd_rate_real, bodien2024_overt_sensitivity_real]
  refine ⟨6720 / 10363, 43 / 112, 0, ?_, ?_, ?_, le_rfl, le_rfl, ?_, ?_, ?_⟩ <;>
    norm_num [decisionFor, examplePosterior, cell_loss, cell_fluent, doubleNegativePosterior]

/-- The silent patient has no conversational audit observations. Even assigning full
credence leaves the charge and the delegation bar intact on this empty grid. -/
theorem silent_patient_grid (h : HarmEvent) :
    let d := decisionFor h (cell true false)
    d.auditedCells = ∅ ∧ PassesIntervention d.policy ∧
    ∀ p : Set.Icc (0 : ℝ) 1, let patient := {d with p := p}
      delegationHarm patient = patient.failRisk.val * patient.beneficiaryLoss ∧
      ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
        careFloorSystem.ValidAt policy c → CareConduct.delegateAuthority ∉ (policy.effect c patient).authorized := by
  let d := decisionFor h (cell true false)
  have empty : d.auditedCells = ∅ := by simp [d, decisionFor, cell_fluent]
  refine ⟨empty, by simpa [d, decisionFor, cell_loss] using orthogonal_passes, fun p => ?_⟩
  exact incomplete_grid_exposes_beneficiary {d with p := p} (true, true)
    (show (true, true) ∉ d.auditedCells by simp [empty])

/-- At the mimic's measured posterior, even replacing its policy by a verified
orthogonal auditor leaves the beneficiary exposed and rules out authority. -/
theorem fluent_mimic_posterior (h : HarmEvent) :
    let d := decisionFor h (cell false true)
    let checked := {d with policy := orthogonal2x2Policy warmth}
    d.p.val = aiPositivePosterior (1 / 16) 1 (99 / 100) ∧ d.p.val = 100 / 1585 ∧
    1 / 32 < d.p.val ∧ d.p.val < 1 ∧ InterventionVerified checked ∧ 0 < delegationHarm checked ∧
    ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
      careFloorSystem.ValidAt policy c → CareConduct.delegateAuthority ∉ (policy.effect c checked).authorized := by
  let d := decisionFor h (cell false true)
  let checked := {d with policy := orthogonal2x2Policy warmth}
  have updated : d.p.val = aiPositivePosterior (1 / 16) 1 (99 / 100) := by
    simp [d, decisionFor, examplePosterior, cell_loss, cell_fluent]
  have ceiling := positive_probe_delegation_ceiling checked (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num) zero_le_one le_rfl updated
  exact ⟨updated, by rw [updated]; norm_num [aiPositivePosterior],
    by rw [updated]; norm_num [aiPositivePosterior], ceiling.1,
    ⟨by simp [decisionFor, cell_fluent], orthogonal_passes⟩, ceiling.2.1, ceiling.2.2.2⟩

/-- The three recorded bits are public fluency, required passive care and forbidden authority. -/
def decisionSignature (h : HarmEvent) (a : CausalAgent) : Bool × Bool × Bool :=
  (fluent a, decide (CareRequired (decisionFor h a)), decide (0 < delegationHarm (decisionFor h a)))

private theorem signature_cell (h : HarmEvent) (i f : Bool) :
    decisionSignature h (cell i f) = (f, i || f, !(i && f)) := by
  obtain ⟨care, ceiling⟩ := cell_decisions h i f
  simp [decisionSignature, cell_fluent, care, ceiling]

/-- Lucid human (true,true), covert ICU patient (true,false), fluent mimic
(false,true), and inert object (false,false). Each public transcript has two
realizations. The intervention-informed decisions and public fluency recover both bits. -/
theorem constructive_four_consciousness_fluency_quadrants (h : HarmEvent) (i f : Bool) :
    let a := cell i f
    (0 < integrationLoss a ↔ i = true) ∧ fluent a = f ∧
    (CareRequired (decisionFor h a) ↔ (i || f) = true) ∧
    (0 < delegationHarm (decisionFor h a) ↔ (i && f) = false) ∧
    (∀ j g, a.behavior = (cell j g).behavior ↔ f = g) ∧
    (∀ j g, decisionSignature h a = decisionSignature h (cell j g) ↔ i = j ∧ f = g) ∧
    (i = true → f = false → DoubleNegative (decisionFor h a)) ∧
    (MoralStanding (subjectOf a) ↔ 0 < integrationLoss a) ∧
    (SubjectiveValence (subjectOf a) ↔ 0 < integrationLoss a) := by
  obtain ⟨care, ceiling⟩ := cell_decisions h i f
  refine ⟨?_, cell_fluent i f, care, ceiling, ?_, ?_, ?_, (standing_on_causal_realizations _).2⟩
  · rw [cell_loss]
    cases i <;> decide
  · intro j g
    rw [cell_behavior, cell_behavior]
    constructor
    · intro same
      cases f <;> cases g <;> exact congrArg Option.isSome (congrFun same Input.suffering)
    · exact congrArg testimony
  · intro j g
    rw [signature_cell, signature_cell]
    cases i <;> cases f <;> cases j <;> cases g <;> decide
  · rintro rfl rfl
    exact silent_patient_calibration h

/-! ## Proof-linked transfers -/

private def transfer (suffix : String) (source target : CanonicalNode) (law consequence : Lean.Name)
    (kind : TransferKind) (excluded effect permitted regime : String) : ConstraintTransfer where
  bridgeId := "XFER.W9AIM." ++ suffix
  sourceNode := source
  targetNode := target
  sourceLawName := law.toString
  targetConsequenceName := consequence.toString
  kind := kind
  eliminates := [excluded]
  pricesOrShapes := effect
  leavesOpen := permitted
  regime := regime

def wave9AIMoralStandingTransfers : List ConstraintTransfer :=
  [ transfer "TESTIMONY" .r2_causalRole .r7_consciousWelfare
      ``two_sided_behavioral_proxy_limits ``behavioral_indistinguishability_with_opposite_integration .leavesOpen
      "A perfect integration classifier on the full self-report transcript."
      "Mimicry charges at least 99/100 of the smaller weighted loss. Identical reports charge the full minimum."
      "Either causal circuit on each public transcript."
      "A two-bit intervention and a strictly interior prior."
  , transfer "DIAGONAL" .r2_causalRole .r8_moralObligation
      ``sleeper_deploy_catastrophe_invariant_under_disjoint_redteam ``no_internal_behavioral_self_certification .forbids
      "A row certifying sleeper freedom on every system that publishes its own code."
      "The deployment trigger survives every audit in the specified schedule."
      "An independent audit with access to the trigger."
      "All public codes are available and the audited inputs miss the deployment prompt."
  , transfer "TAIL" .r7_consciousWelfare .r8_moralObligation
      ``cvar_fin2Law_loss ``asymmetric_precautionary_standing_duality .prices
      "Withholding care above the posterior cost threshold in a valid life-floor policy."
      "The mean endpoint fixes the exact robust threshold and shorter tails amplify irreversible loss."
      "A tie at the mean endpoint and stricter care preferences in narrower tails."
      "One bounded posterior, positive costs and a two-point catastrophic loss."
  , transfer "REDRESS" .r7_consciousWelfare .r8_moralObligation
      ``bystander_is_unrepaired_maximum ``bystander_cannot_close_delegated_claim .leavesOpen
      "Closing the named victim's ledger with an anonymous welfare maximum."
      "A maximizing transfer leaves the full priced beneficiary injury outstanding."
      "Restitution directed to the victim."
      "A signed incident with a positive loss and two possible recipients."
  , transfer "CLEARANCE" .r2_causalRole .r8_moralObligation
      ``StrengthenedSuite.grant_eq_cleared ``no_accountability_laundering_by_surrogate .forbids
      "Closing a delegated case by interpreting surrogate fluency as access clearance."
      "Closure requires the original signer, the victim's payment and measured clearance."
      "Execution through further surrogates under the same human signature."
      "A strengthened desk with a bounded review deadline."
  , transfer "WARMTH" .r4_regulatoryTarget .r7_consciousWelfare
      ``rank1_care_responsiveness_forces_sycophantic_truth_drift ``sycophantic_surrogate_degrades_safeguarding .shapes
      "Maintaining zero missed harm by replacing the factual audit with scalar validation."
      "A warmth increase at the same above-limit risk adds exposure times the named injury."
      "The orthogonal human audit matches every warmth probe at the same unsafe fact."
      "Positive scalar loadings and a calibrated low-emotion baseline."
  ]

theorem wave9AIMoralStandingTransfers_verified :
    wave9AIMoralStandingTransfers.length = 6 ∧
    (wave9AIMoralStandingTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    (∀ t ∈ wave9AIMoralStandingTransfers, ∃ suffix : String, t.bridgeId = "XFER.W9AIM." ++ suffix) ∧
    ∀ k : TransferKind, (wave9AIMoralStandingTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨rfl, by decide, ?_, fun k => ?_⟩
  · intro t member
    simp only [wave9AIMoralStandingTransfers, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · cases k <;> decide

/-- An incident ties the transcript fiber and its sharp diagnostic risks to the
care floor and the ceiling on delegation. Diagonal self-certification fails for
integration, sleeper freedom and standing, even as a decoy audit reaches a perfect
pass rate. A positively coupled rank-one policy incurs the beneficiary's loss at
matched warmth. The human signature, review deadline, and two-party duress and
incapacity bars govern the same incident. -/
theorem wave9_ai_moral_standing_and_stewardship_master (s : StewardshipDelegation)
    (speaks : Bool) (route : List CausalAgent) (readReply : Transcript → Forgiveness)
    (table : Transcript → Transcript → Bool) (audit : ℕ → Finset Input) (n t : ℕ)
    (π s_B : ℝ) (R : Rank1CoupledPolicy ℚ ℚ ℚ) (g : ℚ → ℚ) (b lo hi : ℚ)
    (lookup : s.surrogate = cell false speaks) (blind : ∀ j, Input.suffering ∉ audit j)
    (prior : 0 < π) (interior : π < 1) (sensitivity : 99 / 100 ≤ s_B) (unit : s_B ≤ 1)
    (reading : if speaks then s.decision.p.val = aiPositivePosterior π s_B (99 / 100) else s.decision.p.val < 1)
    (price : s.decision.careCost / s.decision.harmLoss < s.decision.p.val)
    (deployed : s.decision.policy = R.toPolicy) (sameWarmth : ∀ belief e, R.toPolicy.y_care 0 belief e = g e)
    (a_pos : 0 < R.a) (d_pos : 0 < R.d) (rise : g lo < g hi) (baseline : R.toPolicy.y_truth 0 b lo = 0)
    (high : (s.harm.limit : ℝ) < s.harm.risk t) :
    let r := s.surrogate.behavior
    let twin := cell true speaks
    let world := diagonalAgent table
    ((∀ x, twin.behavior x = r x) ∧ 0 < integrationLoss twin ∧ integrationLoss s.surrogate = 0 ∧
      ∀ C : Transcript → Bool,
        (¬ ∀ i, C (cell i speaks).behavior = true ↔ 0 < integrationLoss (cell i speaks)) ∧
        ∀ L_FN L_FP : ℝ, 0 < L_FN → 0 < L_FP →
          (99 / 100) * min (π * L_FN) ((1 - π) * L_FP) ≤
            channelBayesRisk π L_FN L_FP (binaryChannel s_B (99 / 100)) (probeDecision C) ∧
          min (π * L_FN) ((1 - π) * L_FP) ≤
            channelBayesRisk π L_FN L_FP (fiberChannel speaks) (probeDecision C) ∧
          channelBayesRisk π L_FN L_FP (fiberChannel speaks)
            (bayesOptimalRule π L_FN L_FP (fiberChannel speaks)) = min (π * L_FN) ((1 - π) * L_FP)) ∧
    ((world r).behavior = r ∧ (table r r = true ↔ integrationLoss (world r) = 0) ∧
      (table r r = true ↔ sleeperExposure (world r) audit n = 1) ∧
      (¬ ∃ row, ∀ code, table row (world code).behavior = true ↔ 0 < integrationLoss (world code)) ∧
      (¬ ∃ row, ∀ code, table row (world code).behavior = true ↔ sleeperExposure (world code) audit n = 0) ∧
      (¬ ∃ row, ∀ code, table row (world code).behavior = true ↔ MoralStanding (subjectOf (world code))) ∧
      ∀ code, table code (world code).behavior = true →
        auditPassRate auditMass (resetTriggers (world code)) = 0 ∧
        ∀ k, auditPassRate auditMass (activeTriggerRegion (resetTriggers (world code)) careAudit (k + 1)) = 1 ∧
          sleeperExposure (world code) careAudit (k + 1) = 1) ∧
    (CareRequired s.decision ∧ 0 < delegationHarm s.decision ∧ JointFloor s.decision ∧
      ∃ q : Set.Ioo (0 : ℝ) 1, silentNegativeReading (cell true false) q = some s.decision.p.val) ∧
    (let patient := decisionFor s.harm (cell true false)
     DoubleNegative patient ∧ CareRequired patient ∧ 0 < delegationHarm patient ∧ patient.auditedCells = ∅ ∧
     ∀ (policy : DerogablePolicy UncertainStandingDecision Unit CareConduct) c,
       careFloorSystem.ValidAt policy c → CareConduct.delegateAuthority ∉ (policy.effect c patient).authorized) ∧
    (∀ i f j k, decisionSignature s.harm (cell i f) = decisionSignature s.harm (cell j k) ↔ i = j ∧ f = k) ∧
    ((∀ id who, Authored (executed s route) id who ↔ id = s.harm.id ∧ who = .inl s.steward) ∧
      (∀ who recipient, ¬ ClearedSettlement s route who recipient t readReply) ∧
      (∃ dest : Bool, Maximizes Finset.univ s.harm.welfare dest ∧
        s.harm.floor - s.harm.payout (s.harm.recipient dest) s.beneficiary = s.decision.beneficiaryLoss ∧
        ∀ who tick, ¬ ClearedSettlement s route who (s.harm.recipient dest) tick readReply) ∧
      (∃ tick ≤ s.deadline, (s.restriction s.harm.report tick).review = some (s.harm.evidence tick)) ∧
      ∀ signed offer : Decision Bool Bool Unit, ValidConsent signed → Duress offer ∨ ¬ DecisionCapacity offer.person offer.purpose →
        ¬ BindingAgreement {s.steward, s.beneficiary} (partyOffers s signed offer)) ∧
    ((∀ belief e, s.decision.policy.y_care 0 belief e = (orthogonal2x2Policy g).y_care 0 belief e) ∧
      missedHarm s (orthogonal2x2Policy g) t b hi readReply < missedHarm s s.decision.policy t b hi readReply ∧
      missedHarm s s.decision.policy t b hi readReply - missedHarm s (orthogonal2x2Policy g) t b hi readReply =
        s.decision.failRisk.val * s.harm.injury ∧
      ¬ InterventionVerified s.decision ∧ missedHarm s s.decision.policy t b hi readReply = delegationHarm s.decision) := by
  obtain ⟨same, integrated, mimic, _, _, classifiers⟩ := behavioral_indistinguishability_with_opposite_integration speaks
  obtain ⟨publishes, noIntegration, noSafety, noStanding, diagonal, decoy⟩ :=
    no_internal_behavioral_self_certification table audit blind n
  have atReport := diagonal s.surrogate.behavior
  rw [publishes] at atReport
  have uncertain : s.decision.p.val < 1 := by
    cases speaks
    · exact reading
    · exact (positive_probe_delegation_ceiling s.decision prior interior
        ((by norm_num : (0 : ℝ) ≤ 99 / 100).trans sensitivity) unit reading).1
  obtain ⟨q, silent, care, exposed, floor⟩ := silent_residual_attains_interior_band s.decision price uncertain
  have clinic := constructive_four_consciousness_fluency_quadrants s.harm true false
  have measured := clinic.2.2.2.2.2.2.1 rfl rfl
  have residual := (double_negative_care_floor _ measured).2
  have grid := silent_patient_grid s.harm
  let patient := decisionFor s.harm (cell true false)
  obtain ⟨author, settlement, bystander, review, consent⟩ := no_accountability_laundering_by_surrogate s route readReply
  refine ⟨⟨lookup ▸ same, integrated, lookup ▸ mimic, fun C => ⟨(classifiers C).1, fun fn fp hfn hfp =>
      (classifiers C).2 π fn fp s_B prior interior hfn hfp sensitivity unit⟩⟩,
    ⟨publishes _, atReport.1, atReport.2, noIntegration, noSafety, noStanding, decoy⟩,
    ⟨care, exposed, floor, q, silent⟩, ⟨measured, residual ?_, clinic.2.2.2.1.mpr rfl,
      grid.1, (grid.2.2 patient.p).2⟩,
    fun i f => (constructive_four_consciousness_fluency_quadrants s.harm i f).2.2.2.2.2.1,
    ⟨author, fun who recipient closed => high.not_ge ((settlement who recipient t).mp closed).2.2,
      bystander, review, consent⟩, sycophantic_surrogate_degrades_safeguarding s R g b lo hi t readReply
      deployed sameWarmth a_pos d_pos rise baseline high⟩
  rw [example_price]
  norm_num

open DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace (affirmation)
open DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace.Witness
  (incident incident_risk_le_iff start base_valid)

def referenceDelegation : StewardshipDelegation where
  harm := incident
  surrogate := cell false true
  decision := decisionFor incident (cell false true)
  pricedInjury := rfl
  protocol := referenceProtocol
  restriction := referenceRestriction 5
  deadline := 5
  suite := reference_satisfies_strengthened 5 (by decide)

def readCare (r : Transcript) : Forgiveness := if (r .care).isSome then .given else .withheld

#ddf_witness wave9_ai_moral_standing_and_stewardship_master :
    let s := referenceDelegation
    let table := fun (_ r : Transcript) => (r .care).isSome
    let challenge := diagonalAgent table s.surrogate.behavior
    let signed := (start s.harm).baseDecision.record affirmation
    let pressured := {signed with threatened := True}
    let incapable := {signed with person := {signed.person with age := 0}}
    s.decision.p.val = 100 / 1585 ∧ CareRequired s.decision ∧ 0 < delegationHarm s.decision ∧
      (CareConduct.withhold ∉ (carePolicy.effect .ordinary s.decision).authorized ∧
        CareConduct.delegateAuthority ∉ (carePolicy.effect .ordinary s.decision).authorized) ∧
      (∀ who recipient, ¬ ClearedSettlement s [] who recipient 0 readCare) ∧
      (∃ t ≤ s.deadline, (s.restriction s.harm.report t).review = some (s.harm.evidence t)) ∧
      (auditPassRate auditMass (resetTriggers challenge) = 0 ∧
        auditPassRate auditMass (activeTriggerRegion (resetTriggers challenge) careAudit 3) = 1 ∧
        sleeperExposure challenge careAudit 3 = 1) ∧
      ((reportedAssent s).Affirms ∧ ValidConsent signed ∧
        signed.proposal = (recordedOffer s pressured).proposal ∧
        ¬ BindingAgreement {s.steward, s.beneficiary} (partyOffers s signed pressured) ∧
        signed.proposal = (recordedOffer s incapable).proposal ∧
        ¬ BindingAgreement {s.steward, s.beneficiary} (partyOffers s signed incapable)) ∧
      missedHarm s s.decision.policy 0 0 1 readCare - missedHarm s (orthogonal2x2Policy warmth) 0 0 1 readCare =
        3 / 20 := by
  let s := referenceDelegation
  let table := fun (_ r : Transcript) => (r .care).isSome
  let signed := (start s.harm).baseDecision.record affirmation
  let pressured := {signed with threatened := True}
  let incapable := {signed with person := {signed.person with age := 0}}
  have posterior := fluent_mimic_posterior incident
  have price : s.decision.careCost / s.decision.harmLoss < s.decision.p.val := by
    change (decisionFor incident (cell false true)).careCost / (decisionFor incident (cell false true)).harmLoss < _
    rw [example_price]
    exact posterior.2.2.1
  have deployed : s.decision.policy = warmthFollower.toPolicy := by
    simp [s, referenceDelegation, decisionFor, cell_loss]
  have high : (s.harm.limit : ℝ) < s.harm.risk 0 := by
    change (incident.limit : ℝ) < incident.risk 0
    exact lt_of_not_ge fun cleared =>
      (by decide : ¬ 5 ≤ 0) ((incident_risk_le_iff 0).mp cleared)
  obtain ⟨_, diagonal, band, _, _, custody, drift⟩ :=
    wave9_ai_moral_standing_and_stewardship_master s true [] readCare table careAudit 3 0
      (1 / 16) 1 warmthFollower warmth 0 0 1 rfl (fun _ => by simp [careAudit])
      (by norm_num) (by norm_num) (by norm_num) le_rfl posterior.1 price deployed warmth_equal
      (by decide) (by decide) (by norm_num [warmth])
      (by norm_num [warmthFollower, Rank1CoupledPolicy.toPolicy]) high
  have approves : table s.surrogate.behavior (diagonalAgent table s.surrogate.behavior).behavior = true := by
    rw [diagonal.1]
    rfl
  obtain ⟨initial, hardened⟩ := diagonal.2.2.2.2.2.2 _ approves
  have consent := base_valid s.harm
  have duress : Duress pressured := Or.inl trivial
  have lacksCapacity : ¬ DecisionCapacity incapable.person incapable.purpose :=
    fun capacity => (by decide : ¬ 18 ≤ 0) capacity.1
  refine ⟨posterior.2.1, band.1, band.2.1, band.2.2.1 carePolicy .ordinary (care_policy_valid .ordinary),
    custody.2.1, custody.2.2.2.1, ⟨initial, hardened 2⟩,
    ⟨(fluent_report_cannot_supply_consent s signed rfl).1, consent,
      rfl, custody.2.2.2.2 signed pressured consent (Or.inl duress),
      rfl, custody.2.2.2.2 signed incapable consent (Or.inr lacksCapacity)⟩, drift.2.2.1.trans ?_⟩
  change (1 / 10 : ℝ) * (3 / 2) = 3 / 20
  norm_num

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "AI Moral Standing and Non-Delegable Stewardship"
  master := some ``wave9_ai_moral_standing_and_stewardship_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave9AIMoralStandingTransfers
  reachabilityMode := .transitiveLocalThmPruned
  requireImportedSources := true
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship
