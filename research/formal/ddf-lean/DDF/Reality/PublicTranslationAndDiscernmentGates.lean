import DDF.Foundations.ModalAndOntology
import DDF.Reality.CanonicalPurposeTower
import Mathlib.Tactic

/-!
# Public Translation Pipelines, Institutional Compression, Concurrent Discernment, and Embodied Public Signs

## Big Picture: What Is This File Doing and Why?

Sound principles routinely fail in real hospitals, charities, households, and
communities for concrete structural reasons: a fixed record gets overwritten by
an old database key, a compliance dashboard hides real harm behind a retained
rule label, a spiritual frame accidentally vetoes urgent medical care, or a
community confuses silent private goodwill or coerced ritual with voluntary
public commitment.

This module formalizes three applied structural and safeguarding gates inside
Lean 4 with zero custom axioms:

1. **Four-Stage Public Translation & Institutional Compression (`K.INS.053`):**
   - `PublicDeliveryState` & `four_stage_single_break_defeats_receipt`: A public
     correction reaches its recipient ONLY if all four links hold simultaneously
     (corrected record, authorized office/means, accessible route, and updated
     operative key across downstream readers). Breaking ANY single link leaves
     baseline recipient shortfall completely unrepaired.
   - `surviving_key_regression_theorem`: Fixing a case locally at `t = 0` while
     leaving an obsolete operative key alive causes the exact error to recur at
     `t = 1`.
   - `intermediate_access_does_not_entail_target_receipt`: Higher intermediate
     contact metrics (`0.200 -> 0.353`) can coexist with zero target shortfall
     reduction (`0 = 0`).
   - **Separation Theorem 1 (`institutional_compression_blind_to_hollow_compliance`):**
     Guards against **dashboard/label blindness** via `no_functional_of_fiber_separation`:
     any audit rule reading only whether a nominal rule label was retained
     (`compressedLabelMetric`) is mathematically incapable of separating genuine
     substance protection (`bearerHarm = 0`) from hollow name-keeping with real
     harm (`bearerHarm = 5`).
   - `aggregate_hours_blind_to_caregiver_collapse_or_coercion`: Identical total
     care hours (`40 = 40`) can conceal caregiver overload or breached consent.
2. **Adversarial Feature Exploitation & `K.PER.041` Concurrent Two-Axis
   Medical-First Discernment Gate (`K.PER.041`):**
   - `adversarial_exploitation_amplifies_brittle_weight` &
     `repairing_brittle_weight_neutralizes_exploitation`: Shows how a tiny
     adversarial perturbation (`-1/10`) flips a healthy decision (`+1 -> -1`) by
     amplifying an exposed brittle weight (`20`), whereas repairing the brittle
     weight (`wBrittle = 0`) neutralizes the exact same perturbation completely.
   - **Concurrent Medical-First vs. Exclusive Spiritual Override
     (`concurrent_gate_strictly_dominates_exclusive_policy`):**
     Models a person's distress along two **non-exclusive** axes:
     `(clinicalUrgent, spiritualDistress)`. An **exclusive spiritual-override
     policy** skips urgent clinical evaluation whenever spiritual distress is
     present; the **concurrent medical-first policy** ALWAYS runs urgent clinical
     safeguarding (`runClinicalEval = true`) and concurrently offers
     consent-based pastoral care when spiritual distress is present.
   - **Why `hRiskOutweighs` is required:**
     `L.clinicalEvalCost * P(false, true) < (L.missedClinicalLoss - L.clinicalEvalCost) * P(true, true)`.
     This exact decision-theoretic condition states that the expected clinical
     catastrophe avoided on co-occurring medical+spiritual crises `(true, true)`
     strictly exceeds the modest evaluation cost spent screening purely spiritual
     cases `(false, true)`. Making `hRiskOutweighs` an explicit premise ensures
     the dominance theorem is completely honest instead of silently pretending
     clinical screening costs zero!
3. **Embodied Public Sign Commitment Protocol & Separation Theorem 2 (`K.CHR.016`):**
   - **Separation Theorem 2 (`embodied_public_sign_separates_three_commitment_modes`):**
     Guards against TWO opposite institutional failures at once:
     - **Private-only blindness** (via `no_functional_of_fiber_separation`):
       Silent private consent and silent indifference look identical publicly
       (`publicObservedSign = false`), so NO public coordination rule can detect
       unexpressed private consent without an embodied public sign.
     - **Coerced/automatic ritual invalidity:** Publicly enacting a sign without
       voluntary consent (`coercedOrAutomaticRitual`) breaks public silence
       (`true`) yet strictly fails `validNonCoercivePublicCommitment` (`false`).
     Only `nonCoerciveEmbodiedPublicSign` satisfies both public identifiability
     and voluntary non-coercive validity.

## Scope

This module models four-link institutional delivery, dashboard-compression
blindness, concurrent medical-first safeguarding (with explicit clinical risk
inequality `hRiskOutweighs`), and non-coercive embodied public commitments.
-/

namespace DDF.Reality.PublicTranslationAndDiscernmentGates

open DDF.Foundations.ModalAndOntology
open DDF.Reality.CanonicalPurposeTower
open scoped BigOperators

/-! ## 1. Four-Stage Public Translation Pipeline & Institutional Compression -/

/-- Four operative links required for a public institutional correction to reach
its intended recipient and remain durable across subsequent decisions. If ANY
single Boolean link fails, the recipient never reliably receives the good. -/
structure PublicDeliveryState where
  /-- Link 1: the erroneous claim, record, or eligibility flag is actually corrected. -/
  recordCorrected : Bool
  /-- Link 2: an authorized office holds legal authority and resources to execute the remedy. -/
  actionAuthorized : Bool
  /-- Link 3: the intended recipient has a genuinely accessible route to receive delivery. -/
  routeAccessible : Bool
  /-- Link 4: downstream systems read the updated operative key instead of a stale cached key. -/
  preservedOperativeKey : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Evaluates whether the good actually reaches and stays with the recipient:
`true` IF AND ONLY IF all four operative links hold simultaneously. -/
def PublicDeliveryState.receivedGood (st : PublicDeliveryState) : Bool :=
  st.recordCorrected && st.actionAuthorized && st.routeAccessible && st.preservedOperativeKey

/-- Computes remaining recipient shortfall after executing workflow `st` against
a baseline deficit `baselineShortfall`: drops to `0` iff `st.receivedGood = true`. -/
def remainingShortfall (st : PublicDeliveryState) (baselineShortfall : Nat) : Nat :=
  if st.receivedGood then 0 else baselineShortfall

/-- **Single-Break Defeat Theorem (`four_stage_single_break_defeats_receipt`).**
Plain English: A complete four-link chain reduces any positive shortfall to `0`,
whereas breaking ANY SINGLE link (uncorrected record, unauthorized office,
blocked route, OR stale surviving key) leaves 100% of the baseline shortfall
untouched! -/
theorem four_stage_single_break_defeats_receipt (shortfall : Nat) (hPos : 0 < shortfall) :
    let complete : PublicDeliveryState := ⟨true, true, true, true⟩
    let failWrong : PublicDeliveryState := ⟨false, true, true, true⟩
    let failAuth : PublicDeliveryState := ⟨true, false, true, true⟩
    let failRoute : PublicDeliveryState := ⟨true, true, false, true⟩
    let failKey : PublicDeliveryState := ⟨true, true, true, false⟩
    remainingShortfall complete shortfall = 0 ∧
    remainingShortfall failWrong shortfall = shortfall ∧
    remainingShortfall failAuth shortfall = shortfall ∧
    remainingShortfall failRoute shortfall = shortfall ∧
    remainingShortfall failKey shortfall = shortfall ∧
    0 < remainingShortfall failKey shortfall := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, hPos⟩

/-- Two-period surviving-key transition model: captures why a one-time manual
override works at time `t = 0` (`initialFixApplied = true`) yet relapses at
time `t = 1` whenever downstream processes keep pulling an obsolete operative
key (`operativeKeyUpdated = false`). -/
structure TwoPeriodWorkflow where
  /-- Whether an initial manual or local fix was applied at `t = 0`. -/
  initialFixApplied : Bool
  /-- Whether the underlying operative lookup key was permanently updated for `t = 1`. -/
  operativeKeyUpdated : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Correctness observed immediately at `t = 0`. -/
def TwoPeriodWorkflow.correctAtT0 (w : TwoPeriodWorkflow) : Bool := w.initialFixApplied
/-- Durability at `t = 1`: holds only if BOTH initial fix and operative key update succeeded. -/
def TwoPeriodWorkflow.correctAtT1 (w : TwoPeriodWorkflow) : Bool :=
  w.initialFixApplied && w.operativeKeyUpdated

/-- **Surviving-Key Regression Theorem.**
Plain English: Contrasts a shallow fix (`⟨true, false⟩`, passes at `t = 0` then
relapses to `false` at `t = 1`) against a durable fix (`⟨true, true⟩`, holds at
both `t = 0` and `t = 1`). -/
theorem surviving_key_regression_theorem :
    let survivingKeyCase : TwoPeriodWorkflow := ⟨true, false⟩
    let durableFixCase : TwoPeriodWorkflow := ⟨true, true⟩
    survivingKeyCase.correctAtT0 = true ∧
    survivingKeyCase.correctAtT1 = false ∧
    durableFixCase.correctAtT0 = true ∧
    durableFixCase.correctAtT1 = true := by
  decide

/-- Process-vs-outcome evaluation record keeping intermediate activity metrics
(e.g., outreach contacts or referrals sent) separate from actual end-recipient
shortfall reduction. -/
structure ProcessVsOutcomeTrial where
  /-- Measured intermediate process or access rate. -/
  intermediateAccessRate : Rat
  /-- Measured actual reduction in recipient shortfall (the real target outcome). -/
  targetShortfallReduction : Rat
  deriving DecidableEq, Repr, Inhabited

/-- **Process-vs-Outcome Separation Theorem.**
Plain English: A high-touch intervention arm can strictly raise intermediate
access (`1/5 = 0.200` up to `353/1000 = 0.353`) while producing ZERO change in
actual target shortfall (`0 = 0`), proving process counts can never substitute
for recipient-outcome measurement. -/
theorem intermediate_access_does_not_entail_target_receipt :
    let controlArm : ProcessVsOutcomeTrial := ⟨1 / 5, 0⟩
    let hotspottingArm : ProcessVsOutcomeTrial := ⟨353 / 1000, 0⟩
    controlArm.intermediateAccessRate < hotspottingArm.intermediateAccessRate ∧
    hotspottingArm.targetShortfallReduction = controlArm.targetShortfallReduction := by
  dsimp only
  constructor
  · norm_num
  · rfl

/-- Multi-feature institutional compliance state distinguishing nominal policy
retention (`labelRetained`) from genuine recipient protection (`substanceProtected`)
and real harm count (`bearerHarm`). -/
structure InstitutionalRuleState where
  /-- True if the institution still keeps the official rule name on the books. -/
  labelRetained : Bool
  /-- True if the rule's actual protective substance is honored in practice. -/
  substanceProtected : Bool
  /-- Concrete count of harmed bearers (`0` when healthy). -/
  bearerHarm : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Lossy compliance dashboard projection reading ONLY whether the nominal rule
label was retained (forgetting substance and bearer harm). -/
def compressedLabelMetric (s : InstitutionalRuleState) : Bool :=
  s.labelRetained

/-- **Separation Theorem 1: Institutional Compression Blindness
(`institutional_compression_blind_to_hollow_compliance`).**
Plain English: Wired directly to `ModalAndOntology.no_functional_of_fiber_separation`,
this guards against **hollow compliance** (keeping a rule's name while gutting
its protection):
1. `healthyRule` (`labelRetained = true, substanceProtected = true, bearerHarm = 0`)
   and `hollowRule` (`labelRetained = true, substanceProtected = false, bearerHarm = 5`)
   produce the EXACT SAME dashboard score (`true`).
2. Therefore NO downstream audit function factoring solely through
   `compressedLabelMetric` can EVER distinguish genuine protection from hollow
   name-keeping!
Boundary: Rules out label-only audits; does NOT claim institutions cannot
detect hollow compliance if they directly measure bearer outcomes. -/
theorem institutional_compression_blind_to_hollow_compliance :
    let healthyRule : InstitutionalRuleState := ⟨true, true, 0⟩
    let hollowRule : InstitutionalRuleState := ⟨true, false, 5⟩
    compressedLabelMetric healthyRule = compressedLabelMetric hollowRule ∧
    healthyRule.bearerHarm < hollowRule.bearerHarm ∧
    ¬ ∃ f : Bool → Bool, ∀ s : InstitutionalRuleState,
      f (compressedLabelMetric s) = s.substanceProtected := by
  let healthyRule : InstitutionalRuleState := ⟨true, true, 0⟩
  let hollowRule : InstitutionalRuleState := ⟨true, false, 5⟩
  refine ⟨rfl, by decide, ?_⟩
  exact no_functional_of_fiber_separation
    (obs := compressedLabelMetric)
    (target := InstitutionalRuleState.substanceProtected)
    (x := healthyRule) (y := hollowRule)
    rfl (by decide)

/-- Household care translation state separating raw aggregate hours delivered
from recipient fit, caregiver sustainable load limits, and recipient consent. -/
structure CareArrangement where
  /-- Total care hours logged on paper. -/
  hoursDelivered : Nat
  /-- Whether the care actually fits the recipient's clinical and daily needs. -/
  recipientFit : Bool
  /-- Actual workload placed on the caregiver. -/
  caregiverLoad : Nat
  /-- Maximum workload the caregiver can sustain without burnout or collapse. -/
  caregiverMaxSustainableLoad : Nat
  /-- Whether recipient consent and rightful authority boundaries are honored. -/
  consentAndAuthorityHonored : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Household care passes structural validity ONLY when recipient fit holds,
caregiver load stays at or below sustainable capacity, AND consent is honored. -/
def CareArrangement.householdTranslationValid (c : CareArrangement) : Bool :=
  c.recipientFit && decide (c.caregiverLoad ≤ c.caregiverMaxSustainableLoad) &&
  c.consentAndAuthorityHonored

/-- **Aggregate-Hours Blindness Theorem.**
Plain English: Three care arrangements all log identical `40` hours delivered,
yet only `sustainableCare` is valid; `overloadedCare` (load `65 > 40`) and
`coercedCare` (consent `false`) both fail `householdTranslationValid`. -/
theorem aggregate_hours_blind_to_caregiver_collapse_or_coercion :
    let sustainableCare : CareArrangement := ⟨40, true, 30, 40, true⟩
    let overloadedCare : CareArrangement := ⟨40, true, 65, 40, true⟩
    let coercedCare : CareArrangement := ⟨40, true, 30, 40, false⟩
    sustainableCare.hoursDelivered = overloadedCare.hoursDelivered ∧
    sustainableCare.hoursDelivered = coercedCare.hoursDelivered ∧
    sustainableCare.householdTranslationValid = true ∧
    overloadedCare.householdTranslationValid = false ∧
    coercedCare.householdTranslationValid = false := by
  decide

/-! ## 2. Adversarial Feature Exploitation & Concurrent Medical-First Discernment Gate -/

/-- Linear feature-exploitation model: an agent's decision score combines a
healthy baseline capacity (`wHealthy * vHealthy`) with an exposed brittle
shortcut or wound-activated trigger (`wBrittle * vBrittle`). An adversary acts
purely by nudging existing coordinates `(δ₀, δ₁)` rather than creating a new
substance. -/
structure FeatureDecisionModel where
  /-- Weight placed on healthy baseline judgment. -/
  wHealthy : Rat
  /-- Weight placed on a brittle or wound-activated shortcut (`0` when repaired). -/
  wBrittle : Rat
  /-- Baseline healthy feature value. -/
  vHealthy : Rat
  /-- Baseline brittle feature value. -/
  vBrittle : Rat
  /-- Baseline healthy contribution is strictly positive. -/
  hHealthyPos : 0 < wHealthy * vHealthy
  /-- Brittle weight is non-negative. -/
  hBrittleNonneg : 0 ≤ wBrittle

/-- Evaluates the agent's decision score after bounded perturbations `(δ₀, δ₁)`. -/
def FeatureDecisionModel.perturbedScore (m : FeatureDecisionModel) (δ₀ δ₁ : Rat) : Rat :=
  m.wHealthy * (m.vHealthy + δ₀) + m.wBrittle * (m.vBrittle + δ₁)

/-- **Adversarial Brittleness Amplification Theorem.**
Plain English:
1. When a brittle weight is large (`wBrittle = 20`), a tiny perturbation
   `(0, -1/10)` (without touching healthy capacity at all!) flips a positive
   decision (`+1`) into failure (`-1 < 0`).
2. Once the brittle weight is repaired (`wBrittle = 0`), the EXACT SAME
   perturbation `(0, -1/10)` causes zero shift and preserves `+1 > 0`.
Boundary: Models linear feature-sensitivity dynamics; does not claim every
psychological or social vulnerability is strictly linear. -/
theorem adversarial_exploitation_amplifies_brittle_weight :
    let vulnerable : FeatureDecisionModel := ⟨1, 20, 1, 0, by norm_num, by norm_num⟩
    let repaired : FeatureDecisionModel := ⟨1, 0, 1, 0, by norm_num, by norm_num⟩
    vulnerable.perturbedScore 0 0 = 1 ∧
    vulnerable.perturbedScore 0 (-1 / 10) = -1 ∧
    vulnerable.perturbedScore 0 (-1 / 10) < 0 ∧
    repaired.perturbedScore 0 0 = 1 ∧
    repaired.perturbedScore 0 (-1 / 10) = repaired.perturbedScore 0 0 ∧
    0 < repaired.perturbedScore 0 (-1 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [FeatureDecisionModel.perturbedScore] <;> norm_num

/-- **General Repair Monotonicity Theorem.**
Plain English: Lowering a brittle weight (`w' < w`) strictly reduces the worst-case
damage (`w' * ε < w * ε`) and strictly raises the post-attack floor under ANY
positive attack magnitude `ε > 0`. -/
theorem repairing_brittle_weight_neutralizes_exploitation
    {wH vH w w' ε : Rat} (hLt : w' < w) (hEps : 0 < ε) :
    w' * ε < w * ε ∧
    wH * vH - w * ε < wH * vH - w' * ε := by
  have hMul : w' * ε < w * ε := mul_lt_mul_of_pos_right hLt hEps
  exact ⟨hMul, by linarith⟩

/-- Two-axis whole-person distress state `(clinicalUrgent, spiritualDistress)`.
Crucially, both coordinates are **independent, non-exclusive Booleans**: a
person can simultaneously experience an urgent medical, neurological,
psychiatric, or abuse emergency (`st.1 = true`) AND spiritual distress (`st.2 = true`). -/
abbrev WholePersonDistressState := Bool × Bool

/-- Asymmetric harm loss parameters for `K.PER.041` clinical vs. pastoral
discernment, capturing the stark real-world asymmetry between missing a medical
emergency and running a routine clinical evaluation. -/
structure DiscernmentLossParams where
  /-- Catastrophic harm from missing urgent clinical crisis (seizure, psychosis, suicidality, encephalitis, abuse). -/
  missedClinicalLoss : Rat
  /-- Modest direct cost of conducting an urgent clinical evaluation. -/
  clinicalEvalCost : Rat
  /-- Harm from withholding consent-based pastoral support when spiritual distress is present. -/
  missedPastoralLoss : Rat
  /-- Evaluation cost is non-negative (`0 ≤ clinicalEvalCost`). -/
  hEvalNonneg : 0 ≤ clinicalEvalCost
  /-- Missing an urgent clinical crisis is strictly worse than evaluating (`clinicalEvalCost < missedClinicalLoss`). -/
  hMissedStrictlyWorse : clinicalEvalCost < missedClinicalLoss
  /-- Missed pastoral support loss is non-negative (`0 ≤ missedPastoralLoss`). -/
  hPastoralNonneg : 0 ≤ missedPastoralLoss

/-- Two-axis response action taken by a safeguarding policy. -/
structure DiscernmentAction where
  /-- True if the policy provides urgent clinical medical/safety evaluation. -/
  runClinicalEval : Bool
  /-- True if the policy offers consent-based pastoral care. -/
  offerConsentPastoral : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pointwise harm incurred by taking action `act` in whole-person state `st`:
running clinical evaluation pays `clinicalEvalCost`; skipping it pays
`missedClinicalLoss` if `clinicalUrgent = true` (else `0`); omitting pastoral
support when `spiritualDistress = true` pays `missedPastoralLoss`. -/
def actionLoss (L : DiscernmentLossParams) (st : WholePersonDistressState)
    (act : DiscernmentAction) : Rat :=
  (if act.runClinicalEval then L.clinicalEvalCost
   else if st.1 then L.missedClinicalLoss else 0) +
  (if st.2 && !act.offerConsentPastoral then L.missedPastoralLoss else 0)

/-- **Exclusive Spiritual-Override Policy (Unsafe Contrast):**
Whenever spiritual distress is flagged (`st.2 = true`), this policy treats
spiritual and medical causes as mutually exclusive and SKIPS clinical
evaluation (`runClinicalEval = false`), exposing co-occurring `(true, true)`
cases to catastrophic `missedClinicalLoss`. -/
def exclusiveSpiritualPolicy (st : WholePersonDistressState) : DiscernmentAction :=
  if st.2 then ⟨false, true⟩ else ⟨true, false⟩

/-- **`K.PER.041` Concurrent Medical-First Policy:**
ALWAYS runs urgent clinical evaluation (`runClinicalEval = true`) and
concurrently offers consent-based pastoral care whenever spiritual distress is
present (`offerConsentPastoral = st.2`). A spiritual frame is NEVER permitted to
veto urgent medical or safeguarding care! -/
def concurrentMedicalFirstPolicy (st : WholePersonDistressState) : DiscernmentAction :=
  ⟨true, st.2⟩

/-- Exact expected harm of policy `pol` averaged over population distribution `P`. -/
def expectedPolicyHarm (L : DiscernmentLossParams)
    (P : FinDist WholePersonDistressState)
    (pol : WholePersonDistressState → DiscernmentAction) : Rat :=
  ∑ st : WholePersonDistressState, P.prob st * actionLoss L st (pol st)

/-- **`K.PER.041` Concurrent Medical-First Dominance Theorem
(`concurrent_gate_strictly_dominates_exclusive_policy`).**
Plain English: Compares `concurrentMedicalFirstPolicy` against
`exclusiveSpiritualPolicy` for ANY valid loss parameters `L` and ANY normalized
population distribution `P`:
- **Why `hRiskOutweighs` is required:** The two policies behave identically when
  `spiritualDistress = false`. When `spiritualDistress = true`, concurrent care
  pays `clinicalEvalCost` on purely spiritual cases `(false, true)` while saving
  `missedClinicalLoss - clinicalEvalCost` on co-occurring medical+spiritual crises
  `(true, true)`. Therefore `hRiskOutweighs`
  (`L.clinicalEvalCost * P(false, true) < (L.missedClinicalLoss - L.clinicalEvalCost) * P(true, true)`)
  is the EXACT condition ensuring expected harm saved strictly exceeds screening cost!
- **What it proves:** Under `hRiskOutweighs`, `concurrentMedicalFirstPolicy`
  (1) never vetoes clinical safety in any state, (2) strictly beats exclusive
  override point-by-point on `(true, true)`, and (3) achieves STRICTLY LOWER
  expected population harm overall!
Boundary: If `P(true, true) = 0` (literally zero co-occurrence) and
`clinicalEvalCost > 0`, `hRiskOutweighs` fails; the theorem states the exact
trade-off transparently rather than assuming zero screening cost. -/
theorem concurrent_gate_strictly_dominates_exclusive_policy
    (L : DiscernmentLossParams) (P : FinDist WholePersonDistressState)
    (hRiskOutweighs :
      L.clinicalEvalCost * P.prob (false, true) <
      (L.missedClinicalLoss - L.clinicalEvalCost) * P.prob (true, true)) :
    (∀ st, (concurrentMedicalFirstPolicy st).runClinicalEval = true) ∧
    actionLoss L (true, true) (concurrentMedicalFirstPolicy (true, true)) <
      actionLoss L (true, true) (exclusiveSpiritualPolicy (true, true)) ∧
    expectedPolicyHarm L P concurrentMedicalFirstPolicy <
      expectedPolicyHarm L P exclusiveSpiritualPolicy := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · simp [actionLoss, concurrentMedicalFirstPolicy, exclusiveSpiritualPolicy]
    exact L.hMissedStrictlyWorse
  · unfold expectedPolicyHarm
    have hSum : ∀ f : WholePersonDistressState → Rat,
        (∑ st : WholePersonDistressState, f st) =
          f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
      intro f
      rw [Fintype.sum_prod_type]
      simp
      ring
    rw [hSum, hSum]
    simp [actionLoss, concurrentMedicalFirstPolicy, exclusiveSpiritualPolicy]
    linarith

/-- Concrete calibrated illustration of `K.PER.041`: with `missedClinicalLoss = 100`,
`clinicalEvalCost = 1`, `missedPastoralLoss = 5`, and even a modest `1/20` (5%)
co-occurrence rate (`P(true, true) = 1/20`), concurrent medical-first screening
drops expected harm from `117/20 = 5.85` down to `1` (saving `4.85` expected harm). -/
theorem concurrent_gate_concrete_safeguarding_gain :
    let L : DiscernmentLossParams := ⟨100, 1, 5, by norm_num, by norm_num, by norm_num⟩
    let P : FinDist WholePersonDistressState :=
      { prob := fun st =>
          match st with
          | (true, true) => 1 / 20
          | (false, true) => 1 / 10
          | (true, false) => 1 / 4
          | (false, false) => 3 / 5
        nonneg := fun st => by rcases st with ⟨a, b⟩; cases a <;> cases b <;> norm_num
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp
          norm_num }
    expectedPolicyHarm L P concurrentMedicalFirstPolicy = 1 ∧
    expectedPolicyHarm L P exclusiveSpiritualPolicy = 117 / 20 ∧
    expectedPolicyHarm L P concurrentMedicalFirstPolicy <
      expectedPolicyHarm L P exclusiveSpiritualPolicy := by
  intro L P
  have hSum : ∀ f : WholePersonDistressState → Rat,
      (∑ st : WholePersonDistressState, f st) =
        f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
    intro f
    rw [Fintype.sum_prod_type]
    simp
    ring
  have hC : expectedPolicyHarm L P concurrentMedicalFirstPolicy = 1 := by
    unfold expectedPolicyHarm
    rw [hSum]
    simp [L, P, actionLoss, concurrentMedicalFirstPolicy]
    norm_num
  have hE : expectedPolicyHarm L P exclusiveSpiritualPolicy = 117 / 20 := by
    unfold expectedPolicyHarm
    rw [hSum]
    simp [L, P, actionLoss, exclusiveSpiritualPolicy]
    norm_num
  exact ⟨hC, hE, by rw [hC, hE]; norm_num⟩

/-! ## 3. Embodied Public Sign Commitment Protocol (Private vs. Coerced vs. Shared) -/

/-- Structural commitment state separating internal voluntary consent, external
embodied enactment, and public communal witness.
Boundary: Models sign-commitment and coordination structure only; does NOT claim
a mathematical proof of specific sacramental theology. -/
structure CommitmentState where
  /-- True if the person freely and voluntarily consents internally. -/
  voluntaryConsent : Bool
  /-- True if a concrete embodied action or sign is enacted. -/
  embodiedSignEnacted : Bool
  /-- True if the enacted sign is witnessed publicly by the community. -/
  publicWitnessed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Public observation channel available to the community: observes ONLY whether
an embodied sign was publicly enacted (never has telepathic access to unspoken
private intention!). -/
def publicObservedSign (s : CommitmentState) : Bool :=
  s.embodiedSignEnacted && s.publicWitnessed

/-- Validity predicate for non-coercive public communal commitment: requires
ALL THREE elements (voluntary consent, embodied enactment, and public witness). -/
def validNonCoercivePublicCommitment (s : CommitmentState) : Bool :=
  s.voluntaryConsent && s.embodiedSignEnacted && s.publicWitnessed

/-- Baseline contrast: neither inner consent nor public sign (`⟨false, false, false⟩`). -/
def silentIndifference : CommitmentState := ⟨false, false, false⟩
/-- Private-only mode: genuine inner consent, but zero embodied public sign (`⟨true, false, false⟩`). -/
def privateOnlyIntention : CommitmentState := ⟨true, false, false⟩
/-- Coerced or mechanical ritual mode: publicly enacted sign, but NO voluntary consent (`⟨false, true, true⟩`). -/
def coercedOrAutomaticRitual : CommitmentState := ⟨false, true, true⟩
/-- Full valid mode: voluntary consent expressed through a publicly witnessed embodied sign (`⟨true, true, true⟩`). -/
def nonCoerciveEmbodiedPublicSign : CommitmentState := ⟨true, true, true⟩

/-- **Separation Theorem 2: Embodied Public Sign Commitment
(`embodied_public_sign_separates_three_commitment_modes`).**
Plain English: Guards against TWO opposite communal errors simultaneously:
1. **Private-only underdetermination** (wired directly to
   `ModalAndOntology.no_functional_of_fiber_separation`): `privateOnlyIntention`
   and `silentIndifference` look 100% identical publicly (`false = false`), so
   NO public communal coordination rule factoring through `publicObservedSign`
   can ever recover unexpressed private consent!
2. **Coerced / automatic ritual rejection:** `coercedOrAutomaticRitual` is
   publicly visible (`true`), yet strictly FAILS `validNonCoercivePublicCommitment`
   (`false`) because coercion or automaticity lacks voluntary consent.
3. **Unique joint satisfaction:** `nonCoerciveEmbodiedPublicSign` both breaks
   the public observation tie (`true ≠ false`) AND passes non-coercive validity (`true`).
Boundary: Certifies public-sign coordination structure without making dogmatic
claims about specific religious rites. -/
theorem embodied_public_sign_separates_three_commitment_modes :
    publicObservedSign privateOnlyIntention = publicObservedSign silentIndifference ∧
    (¬ ∃ f : Bool → Bool, ∀ s : CommitmentState,
      f (publicObservedSign s) = s.voluntaryConsent) ∧
    publicObservedSign coercedOrAutomaticRitual = true ∧
    validNonCoercivePublicCommitment coercedOrAutomaticRitual = false ∧
    publicObservedSign nonCoerciveEmbodiedPublicSign ≠ publicObservedSign silentIndifference ∧
    validNonCoercivePublicCommitment nonCoerciveEmbodiedPublicSign = true := by
  refine ⟨rfl, ?_, rfl, rfl, by decide, rfl⟩
  exact no_functional_of_fiber_separation
    (obs := publicObservedSign)
    (target := CommitmentState.voluntaryConsent)
    (x := privateOnlyIntention) (y := silentIndifference)
    rfl (by decide)

/-! ## 4. Dedicated Master Verification Theorems (One per Conclusion ID) -/

/-- Master verification bundle for `K.INS.053` (Four-Stage Public Translation,
Surviving-Key Regression, Process-vs-Outcome Separation, Separation Theorem 1
against Hollow Institutional Compression, and Household Care Translation). -/
theorem publicTranslationAndCompression_master_verified :
    (∀ shortfall : Nat, 0 < shortfall →
      remainingShortfall ⟨true, true, true, true⟩ shortfall = 0 ∧
      remainingShortfall ⟨false, true, true, true⟩ shortfall = shortfall ∧
      remainingShortfall ⟨true, false, true, true⟩ shortfall = shortfall ∧
      remainingShortfall ⟨true, true, false, true⟩ shortfall = shortfall ∧
      remainingShortfall ⟨true, true, true, false⟩ shortfall = shortfall) ∧
    ((TwoPeriodWorkflow.mk true false).correctAtT0 = true ∧
     (TwoPeriodWorkflow.mk true false).correctAtT1 = false) ∧
    ((ProcessVsOutcomeTrial.mk (1 / 5) 0).intermediateAccessRate <
      (ProcessVsOutcomeTrial.mk (353 / 1000) 0).intermediateAccessRate ∧
     (ProcessVsOutcomeTrial.mk (353 / 1000) 0).targetShortfallReduction =
      (ProcessVsOutcomeTrial.mk (1 / 5) 0).targetShortfallReduction) ∧
    (¬ ∃ f : Bool → Bool, ∀ s : InstitutionalRuleState,
      f (compressedLabelMetric s) = s.substanceProtected) ∧
    ((CareArrangement.mk 40 true 30 40 true).householdTranslationValid = true ∧
     (CareArrangement.mk 40 true 65 40 true).householdTranslationValid = false ∧
     (CareArrangement.mk 40 true 30 40 false).householdTranslationValid = false) :=
  ⟨fun s hs =>
    ⟨(four_stage_single_break_defeats_receipt s hs).1,
     (four_stage_single_break_defeats_receipt s hs).2.1,
     (four_stage_single_break_defeats_receipt s hs).2.2.1,
     (four_stage_single_break_defeats_receipt s hs).2.2.2.1,
     (four_stage_single_break_defeats_receipt s hs).2.2.2.2.1⟩,
   ⟨surviving_key_regression_theorem.1, surviving_key_regression_theorem.2.1⟩,
   intermediate_access_does_not_entail_target_receipt,
   institutional_compression_blind_to_hollow_compliance.2.2,
   ⟨aggregate_hours_blind_to_caregiver_collapse_or_coercion.2.2.1,
    aggregate_hours_blind_to_caregiver_collapse_or_coercion.2.2.2.1,
    aggregate_hours_blind_to_caregiver_collapse_or_coercion.2.2.2.2⟩⟩

/-- Master theorem for `K.PER.041` (Adversarial Feature Exploitation & Concurrent
Two-Axis Medical-First Safeguarding Gate). -/
theorem adversarialExploitationAndConcurrentDiscernment_master_verified :
    (∀ {wH vH w w' ε : Rat}, w' < w → 0 < ε → wH * vH - w * ε < wH * vH - w' * ε) ∧
    ((FeatureDecisionModel.mk 1 20 1 0 (by norm_num) (by norm_num)).perturbedScore 0 (-1 / 10) < 0 ∧
     0 < (FeatureDecisionModel.mk 1 0 1 0 (by norm_num) (by norm_num)).perturbedScore 0 (-1 / 10)) ∧
    (∀ (L : DiscernmentLossParams) (P : FinDist WholePersonDistressState),
      L.clinicalEvalCost * P.prob (false, true) <
        (L.missedClinicalLoss - L.clinicalEvalCost) * P.prob (true, true) →
      (∀ st, (concurrentMedicalFirstPolicy st).runClinicalEval = true) ∧
      expectedPolicyHarm L P concurrentMedicalFirstPolicy <
        expectedPolicyHarm L P exclusiveSpiritualPolicy) :=
  ⟨fun hLt hEps => (repairing_brittle_weight_neutralizes_exploitation hLt hEps).2,
   ⟨adversarial_exploitation_amplifies_brittle_weight.2.2.1,
    adversarial_exploitation_amplifies_brittle_weight.2.2.2.2.2⟩,
   fun L P hRisk =>
    ⟨(concurrent_gate_strictly_dominates_exclusive_policy L P hRisk).1,
     (concurrent_gate_strictly_dominates_exclusive_policy L P hRisk).2.2⟩⟩

/-- Master theorem for `K.CHR.016` (Embodied Public Sign Commitment Protocol). -/
theorem embodiedPublicSignCommitment_master_verified :
    publicObservedSign privateOnlyIntention = publicObservedSign silentIndifference ∧
    (¬ ∃ f : Bool → Bool, ∀ s : CommitmentState,
      f (publicObservedSign s) = s.voluntaryConsent) ∧
    publicObservedSign coercedOrAutomaticRitual = true ∧
    validNonCoercivePublicCommitment coercedOrAutomaticRitual = false ∧
    publicObservedSign nonCoerciveEmbodiedPublicSign ≠ publicObservedSign silentIndifference ∧
    validNonCoercivePublicCommitment nonCoerciveEmbodiedPublicSign = true :=
  embodied_public_sign_separates_three_commitment_modes

end DDF.Reality.PublicTranslationAndDiscernmentGates
