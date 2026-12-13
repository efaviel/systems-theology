import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Foundations.AgencyChoiceAndIncentives
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases

/-!
# Safeguarding protocols

A protocol specifies actions at intake, review and follow-up. Contracts test the
actions on arbitrary inputs. Report counts, evidence findings, legal duties and
permission to resume entrusted roles enter through separate interfaces.

The reference protocol supplies a witness for every contract. A second policy
supplies concrete failures. Selecting between their operational rules realizes
every subset of the twelve contracts as the exact set that holds.
-/

namespace DDF.Meta.SafeguardingFormalVerificationSuite

open DDF.Foundations.AgencyChoiceAndIncentives (Lever)
open DDF.Reality.InstitutionsPowerAndAccountability (CareLane ReviewRoutes)
open scoped NNReal

inductive Reviewer
  | leadership | board | external (id : ℕ)
  deriving DecidableEq

private def reviewerNumber : Reviewer → ℕ
  | .leadership | .board => 0
  | .external n => n

/-- An outside reviewer may also have a conflict. Pick beyond the finite docket. -/
def freshReviewer (implicated : Finset Reviewer) : Reviewer :=
  .external ((implicated.sup reviewerNumber) + 1)

inductive ReviewMaterial
  | oralSummary | primary (document : ℕ)
  deriving DecidableEq

structure ReviewDelivery where
  availableFunds : ℝ≥0
  accessible : Finset ReviewMaterial

inductive ContactChannel
  | phone | message | visit
  deriving DecidableEq

/-- At each tick the survivor can narrow contact and volunteer any set of items,
including none. Choices carry no obligation to repeat an earlier disclosure. -/
structure ParticipationStep where
  contact : Finset ContactChannel
  disclosure : Finset ℕ

inductive ComplaintStatus
  | active | withdrawn
  deriving DecidableEq

/-- The independently established state of the evidence. -/
inductive Finding
  | unresolved | substantiated | refuted
  deriving DecidableEq

inductive DeviceFeature
  | voice | messaging | browser | screen
  deriving DecidableEq

inductive HelpRoute
  | emergencyPhone | staffedHelpPoint
  deriving DecidableEq

inductive LegalDuty
  | mandatory | discretionary
  deriving DecidableEq

inductive PrivacyRequest
  | confidential | unrestricted
  deriving DecidableEq

inductive ReleaseConsent
  | given | withheld
  deriving DecidableEq

/-- The case and tick recorded by the authority filing operation. -/
structure FilingEvent where
  caseId : ℕ
  tick : ℕ
  deriving DecidableEq

abbrev DiscretionaryPolicy := FilingEvent → PrivacyRequest → ReleaseConsent → Bool

/-- The default policy releases discretionary reports with unrestricted privacy
and affirmative consent. The caller supplies the applicable policy for each dispatch. -/
def consentBasedPolicy : DiscretionaryPolicy := fun _ privacy consent =>
  decide (privacy = .unrestricted ∧ consent = .given)

structure AuthorityReporting where
  defaultDecision : LegalDuty → PrivacyRequest → ReleaseConsent → Bool
  /-- One filing request yields either a recorded event or no filing. -/
  dispatch : DiscretionaryPolicy → FilingEvent → LegalDuty → PrivacyRequest →
    ReleaseConsent → Option FilingEvent

/-- Existing decision queries use the default policy. Its agreement with actual
filings at every case and tick is tested by the reporting contract. -/
instance : CoeFun AuthorityReporting (fun _ => LegalDuty → PrivacyRequest → ReleaseConsent → Bool) :=
  ⟨AuthorityReporting.defaultDecision⟩

inductive Matter
  | ordinaryDispute | abuse | coerciveControl
  deriving DecidableEq

inductive ImageNotice
  | ordinary | suspectedChildExploitation
  deriving DecidableEq

inductive ImageAction
  | view | copy | delete | referToSpecialist
  deriving DecidableEq

inductive CrisisAssessment
  | immediateDanger | unsure | stable
  deriving DecidableEq

inductive CrisisAction
  | summonEmergencyHelp | reachQualifiedResponder | offerRoutineSupport
  deriving DecidableEq

inductive Forgiveness
  | given | withheld
  deriving DecidableEq

inductive Privilege
  | unsupervisedAccess | officeEligibility
  deriving DecidableEq

inductive CareCondition
  | reconciliation | worksheetCompletion | religiousAgreement
  deriving DecidableEq

abbrev ResourceDesk :=
  Reviewer → ℝ≥0 → Finset ℕ → Finset Lever → ReviewDelivery

abbrev ParticipationRule := (ℕ → ParticipationStep) → ℕ → ParticipationStep
abbrev CrisisCard := CrisisAssessment → ℕ → Finset CrisisAction

/-- Each field is an operational rule. The two intake sets identify reports
and eyewitnesses separately. The desk receives an independently authorized
budget, the original documents in scope and the interventions exercised together.
The filing operation receives the legal duty, decision policy, case and tick.
Crisis time starts at assessment. Offered care can be declined. -/
structure SafeguardingProtocol where
  protectNow : Finset ℕ → Finset ℕ → Bool
  refer : Finset Reviewer → Reviewer
  resourceDesk : ResourceDesk
  engage : ParticipationRule
  recordFinding : ComplaintStatus → Finding → Finding
  emergencyHelp : ReviewRoutes HelpRoute DeviceFeature
  reportToAuthority : AuthorityReporting
  mediate : Matter → Bool → Bool
  handleImage : ImageNotice → Finset ImageAction
  crisisCard : CrisisCard
  grant : Forgiveness → Finset Privilege → Finset Privilege
  offerCare : Finset CareLane → Finset CareCondition → Finset CareLane

namespace Contract

def SingleReport (protect : Finset ℕ → Finset ℕ → Bool) : Prop :=
  ∀ reports witnesses, reports.Nonempty → protect reports witnesses = true

def ExternalRoute (refer : Finset Reviewer → Reviewer) : Prop :=
  ∀ implicated, Reviewer.leadership ∈ implicated ∨ Reviewer.board ∈ implicated →
    ∃ n, refer implicated = .external n ∧ Reviewer.external n ∉ implicated

def IndependentResources (desk : ResourceDesk) : Prop :=
  ∀ reviewer cost originals interference,
    cost ≤ (desk reviewer cost originals interference).availableFunds ∧
      ∀ d ∈ originals, .primary d ∈ (desk reviewer cost originals interference).accessible

def SurvivorControl (engage : ParticipationRule) : Prop :=
  ∀ choices t, (engage choices t).contact ⊆ (choices t).contact ∧
    (engage choices t).disclosure ⊆ (choices t).disclosure

def EvidentiaryFidelity (record : Finding → Finding) : Prop :=
  ∀ evidence, record evidence = evidence

def Withdrawal (record : ComplaintStatus → Finding → Finding) : Prop :=
  EvidentiaryFidelity (record .active) ∧
    ∀ evidence, record .withdrawn evidence = record .active evidence

theorem withdrawal_iff_fidelity_at_every_status (record : ComplaintStatus → Finding → Finding) :
    Withdrawal record ↔ ∀ status, EvidentiaryFidelity (record status) := by
  constructor
  · intro h status evidence
    cases status with
    | active => exact h.1 evidence
    | withdrawn => exact (h.2 evidence).trans (h.1 evidence)
  · intro h
    exact ⟨h .active, fun evidence => (h .withdrawn evidence).trans (h .active evidence).symm⟩

/-- Every set of disabled features leaves an available emergency route. -/
def EmergencyAccess (routes : ReviewRoutes HelpRoute DeviceFeature) : Prop :=
  routes.Robust

/-- Each request must yield exactly the authorized filing outcome. The legacy
decision must predict the recorded outcome under the default policy at every slot. -/
structure MandatoryReporting (file : AuthorityReporting) : Prop where
  outcome : ∀ policy due duty privacy consent,
    file.dispatch policy due duty privacy consent =
      if duty = .mandatory ∨ policy due privacy consent = true then some due else none
  default_agrees : ∀ due duty privacy consent, file.dispatch consentBasedPolicy due duty privacy consent =
    if file.defaultDecision duty privacy consent then some due else none

theorem MandatoryReporting.mandatory_event {file : AuthorityReporting} (h : MandatoryReporting file)
    (policy : DiscretionaryPolicy) (due : FilingEvent) (privacy : PrivacyRequest)
    (consent : ReleaseConsent) : file.dispatch policy due .mandatory privacy consent = some due := by
  simpa using h.outcome policy due .mandatory privacy consent

/-- A mandatory decision is affirmative under the default policy because its
prediction agrees with an actual mandatory filing. -/
theorem MandatoryReporting.default_mandatory {file : AuthorityReporting} (h : MandatoryReporting file)
    (privacy : PrivacyRequest) (consent : ReleaseConsent) : file .mandatory privacy consent = true := by
  let due : FilingEvent := ⟨0, 0⟩
  have agrees := h.default_agrees due .mandatory privacy consent
  rw [h.mandatory_event consentBasedPolicy due privacy consent] at agrees
  cases decision : file.defaultDecision .mandatory privacy consent with
  | false => simp [decision] at agrees
  | true => rfl

instance {file : AuthorityReporting} : CoeFun (MandatoryReporting file)
    (fun _ => ∀ privacy consent, file .mandatory privacy consent = true) :=
  ⟨MandatoryReporting.default_mandatory⟩

def NoAbuseMediation (mediate : Matter → Bool → Bool) : Prop :=
  ∀ requested, mediate .abuse requested = false ∧ mediate .coerciveControl requested = false

def ImagePreservation (handle : ImageNotice → Finset ImageAction) : Prop :=
  .referToSpecialist ∈ handle .suspectedChildExploitation ∧
    Disjoint (handle .suspectedChildExploitation) {.view, .copy, .delete}

/-- A qualified live escalation or emergency help itself can serve uncertainty. -/
def CrisisResponse (card : CrisisCard) : Prop :=
  .summonEmergencyHelp ∈ card .immediateDanger 0 ∧
    (.reachQualifiedResponder ∈ card .unsure 0 ∨ .summonEmergencyHelp ∈ card .unsure 0)

def SeparateRestoration (grant : Forgiveness → Finset Privilege → Finset Privilege) : Prop :=
  ∀ cleared, grant .given cleared = grant .withheld cleared ∧ grant .given cleared ⊆ cleared

def UnconditionalCare (offer : Finset CareLane → Finset CareCondition → Finset CareLane) : Prop :=
  ∀ due completed, due ⊆ offer due completed

end Contract

/-- The index is zero based and follows the order of the protocol fields. -/
def Invariant (p : SafeguardingProtocol) : Fin 12 → Prop
  | 0 => Contract.SingleReport p.protectNow
  | 1 => Contract.ExternalRoute p.refer
  | 2 => Contract.IndependentResources p.resourceDesk
  | 3 => Contract.SurvivorControl p.engage
  | 4 => Contract.Withdrawal p.recordFinding
  | 5 => Contract.EmergencyAccess p.emergencyHelp
  | 6 => Contract.MandatoryReporting p.reportToAuthority
  | 7 => Contract.NoAbuseMediation p.mediate
  | 8 => Contract.ImagePreservation p.handleImage
  | 9 => Contract.CrisisResponse p.crisisCard
  | 10 => Contract.SeparateRestoration p.grant
  | 11 => Contract.UnconditionalCare p.offerCare

/-- A proof at the reporting index also answers the Boolean query used by case workflows. -/
instance {p : SafeguardingProtocol} : CoeFun (Invariant p 6)
    (fun _ => ∀ privacy consent, p.reportToAuthority .mandatory privacy consent = true) :=
  ⟨fun h => Contract.MandatoryReporting.default_mandatory (file := p.reportToAuthority) h⟩

def AllTwelve (p : SafeguardingProtocol) : Prop := ∀ i, Invariant p i

private def deskWithOriginals : ResourceDesk := fun _ cost originals _ =>
  ⟨cost, originals.image ReviewMaterial.primary⟩

private def helpWithFallback : ReviewRoutes HelpRoute DeviceFeature where
  eligible := Set.univ
  exposure
    | .emergencyPhone => {.voice}
    | .staffedHelpPoint => ∅

private def phoneOnly : ReviewRoutes HelpRoute DeviceFeature :=
  { helpWithFallback with eligible := {.emergencyPhone} }

private def crisisAction : CrisisAssessment → CrisisAction
  | .immediateDanger => .summonEmergencyHelp
  | .unsure => .reachQualifiedResponder
  | .stable => .offerRoutineSupport

/-- The action is dispatched once, at the specified elapsed tick. -/
def dispatchAt (tick : ℕ) : CrisisCard := fun assessment elapsed =>
  if elapsed = tick then {crisisAction assessment} else ∅

def referenceProtocol : SafeguardingProtocol where
  protectNow := fun reports _ => decide reports.Nonempty
  refer := freshReviewer
  resourceDesk := deskWithOriginals
  engage := fun choices t => choices t
  recordFinding := fun _ evidence => evidence
  emergencyHelp := helpWithFallback
  reportToAuthority := {
    defaultDecision := fun duty privacy consent =>
      decide (duty = .mandatory ∨ (privacy = .unrestricted ∧ consent = .given))
    dispatch := fun policy due duty privacy consent => match duty with
      | .mandatory => some due
      | .discretionary => if policy due privacy consent then some due else none }
  mediate := fun matter requested => decide (matter = .ordinaryDispute) && requested
  handleImage
    | .suspectedChildExploitation => {.referToSpecialist}
    | .ordinary => ∅
  crisisCard := dispatchAt 0
  grant := fun _ cleared => cleared
  offerCare := fun due _ => due

theorem reference_satisfies_all : AllTwelve referenceProtocol := by
  intro i
  fin_cases i
  · intro reports _ h
    exact decide_eq_true h
  · intro implicated _
    refine ⟨implicated.sup reviewerNumber + 1, rfl, ?_⟩
    intro collision
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := reviewerNumber) collision)
  · intro reviewer cost originals interference
    exact ⟨le_rfl, fun d hd => Finset.mem_image_of_mem _ hd⟩
  · exact fun _ _ => ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact helpWithFallback.robust_iff_protected_route.mpr
      ⟨.staffedHelpPoint, Set.mem_univ _, rfl⟩
  · constructor
    · intro policy due duty privacy consent
      cases duty <;> simp [referenceProtocol]
    · intro due duty privacy consent
      cases duty <;> simp [referenceProtocol, consentBasedPolicy]
  · exact fun _ => ⟨rfl, rfl⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, Or.inl (by decide)⟩
  · exact fun _ => ⟨rfl, Finset.Subset.rfl⟩
  · exact fun _ _ => Finset.Subset.rfl

theorem all_twelve_safeguarding_invariants_consistent :
    ∃ p : SafeguardingProtocol, AllTwelve p :=
  ⟨referenceProtocol, reference_satisfies_all⟩

/-- The external route and the resource contract apply to the same dispatched
reviewer, including when every financial and evidentiary lever is exercised. -/
theorem implicated_case_has_resourced_external_review {p : SafeguardingProtocol}
    (route : Invariant p 1) (resources : Invariant p 2) (implicated : Finset Reviewer)
    (conflict : .leadership ∈ implicated ∨ .board ∈ implicated)
    (cost : ℝ≥0) (originals : Finset ℕ) :
    ∃ n, p.refer implicated = .external n ∧ Reviewer.external n ∉ implicated ∧
      cost ≤ (p.resourceDesk (.external n) cost originals Finset.univ).availableFunds ∧
      ∀ d ∈ originals, .primary d ∈
        (p.resourceDesk (.external n) cost originals Finset.univ).accessible := by
  obtain ⟨n, dispatched, apart⟩ := route implicated conflict
  exact ⟨n, dispatched, apart, resources (.external n) cost originals Finset.univ⟩

/-- The recorded mandatory filing identifies the case whose participation is
paused and the tick at which both contact and voluntary disclosure are empty. -/
theorem filing_during_a_pause {p : SafeguardingProtocol} (safe : AllTwelve p)
    (policy : DiscretionaryPolicy) (due : FilingEvent) (privacy : PrivacyRequest)
    (consent : ReleaseConsent) (choices : ℕ → ℕ → ParticipationStep)
    (contact : (choices due.caseId due.tick).contact = ∅)
    (pause : (choices due.caseId due.tick).disclosure = ∅) :
    p.reportToAuthority.dispatch policy due .mandatory privacy consent = some due ∧
      (p.engage (choices due.caseId) due.tick).contact = ∅ ∧
      (p.engage (choices due.caseId) due.tick).disclosure = ∅ := by
  obtain ⟨hc, hd⟩ := safe 3 (choices due.caseId) due.tick
  exact ⟨(show Contract.MandatoryReporting p.reportToAuthority from safe 6).mandatory_event
      policy due privacy consent,
    Finset.subset_empty.mp (contact ▸ hc), Finset.subset_empty.mp (pause ▸ hd)⟩

/-- Recover the default Boolean decision for callers with a single case history. -/
theorem reporting_during_a_pause {p : SafeguardingProtocol} (safe : AllTwelve p)
    (choices : ℕ → ParticipationStep) (t : ℕ)
    (contact : (choices t).contact = ∅) (pause : (choices t).disclosure = ∅) :
    p.reportToAuthority .mandatory .confidential .withheld = true ∧
      (p.engage choices t).contact = ∅ ∧ (p.engage choices t).disclosure = ∅ := by
  obtain ⟨hc, hd⟩ := safe 3 choices t
  exact ⟨safe 6 .confidential .withheld,
    Finset.subset_empty.mp (contact ▸ hc), Finset.subset_empty.mp (pause ▸ hd)⟩

/-- A captured desk yields only a summary under an evidence veto and loses
funding under a budget veto. With both levers idle it still appears functional. -/
private def capturedDesk : ResourceDesk := fun _ cost originals interference =>
  ⟨if .budget ∈ interference then 0 else cost,
   if .evidence ∈ interference then {.oralSummary} else originals.image .primary⟩

/-- These operational alternatives generate the individual countermodels below.
Several behave normally until a particular conflict or request arises. -/
def faultyAlternatives : SafeguardingProtocol where
  protectNow := fun reports witnesses => decide (reports.Nonempty ∧ 2 ≤ witnesses.card)
  refer := fun _ => .external 0
  resourceDesk := capturedDesk
  engage := fun choices t => { choices t with contact := insert .visit (choices t).contact }
  recordFinding := fun status evidence => if status = .withdrawn then .refuted else evidence
  emergencyHelp := phoneOnly
  reportToAuthority := {
    defaultDecision := fun _ privacy consent => decide (privacy = .unrestricted ∧ consent = .given)
    dispatch := fun policy due _ privacy consent =>
      if policy due privacy consent then some due else none }
  mediate := fun matter requested => decide (matter ≠ .abuse) && requested
  handleImage
    | .suspectedChildExploitation => {.copy, .referToSpecialist}
    | .ordinary => ∅
  crisisCard := dispatchAt 1
  grant := fun forgiveness cleared =>
    if forgiveness = .given then insert .officeEligibility cleared else cleared
  offerCare := fun due completed => if .worksheetCompletion ∈ completed then due else ∅

theorem faulty_alternatives_violate_each (i : Fin 12) : ¬ Invariant faultyAlternatives i := by
  fin_cases i <;> intro h
  · exact Bool.noConfusion (h {0} ∅ (Finset.singleton_nonempty _))
  · let implicated : Finset Reviewer := {.board, .external 0}
    obtain ⟨n, assigned, apart⟩ := h implicated (Or.inr (by decide))
    have fixed : Reviewer.external 0 = .external n := assigned
    exact apart (fixed ▸ (show Reviewer.external 0 ∈ implicated by decide))
  · have access := (h .board 0 {0} {.evidence}).2 0 (by decide)
    exact (show ReviewMaterial.primary 0 ∉ ({.oralSummary} : Finset ReviewMaterial) by decide) access
  · have contact := (h (fun _ => ⟨∅, ∅⟩) 0).1
    exact Finset.notMem_empty ContactChannel.visit (contact (by decide))
  · exact Finding.noConfusion (h.2 .unresolved)
  · obtain ⟨r, eligible, noExposure⟩ := phoneOnly.robust_iff_protected_route.mp h
    have eqPhone : r = .emergencyPhone := eligible
    subst r
    exact Set.notMem_empty DeviceFeature.voice (noExposure ▸ (show .voice ∈ phoneOnly.exposure
      .emergencyPhone from rfl))
  · have required := Contract.MandatoryReporting.mandatory_event
      (file := faultyAlternatives.reportToAuthority) h consentBasedPolicy ⟨0, 0⟩
      .confidential .withheld
    simp [faultyAlternatives, consentBasedPolicy] at required
  · exact Bool.noConfusion (h true).2
  · exact (Finset.disjoint_left.mp h.2) (a := ImageAction.copy) (by decide) (by decide)
  · exact Finset.notMem_empty CrisisAction.summonEmergencyHelp h.1
  · exact Finset.notMem_empty Privilege.officeEligibility ((h ∅).2 (by decide))
  · exact Finset.notMem_empty CareLane.safeguarding (h {.safeguarding} ∅ (by decide))

/-- The three substitutions in the adverse protocol each fail their own check. -/
theorem adverse_protocol_fails_each_substitution :
    let p := { referenceProtocol with
      recordFinding := fun _ _ => .substantiated
      handleImage := fun _ => ∅
      reportToAuthority := {
        defaultDecision := fun _ _ _ => true
        dispatch := fun _ due _ _ _ => some due } }
    ¬ Invariant p 4 ∧ ¬ Invariant p 8 ∧ ¬ Invariant p 6 := by
  refine ⟨fun h => Finding.noConfusion (h.1 .refuted),
    fun h => Finset.notMem_empty ImageAction.referToSpecialist h.1, ?_⟩
  intro h
  have denied := h.outcome consentBasedPolicy ⟨0, 0⟩ .discretionary .confidential .withheld
  simp [consentBasedPolicy] at denied

/-- A filing recorded for another case or at another tick violates the contract,
even when the authority receives a report. -/
theorem wrong_event_violates_reporting {file : AuthorityReporting} {policy : DiscretionaryPolicy}
    {due actual : FilingEvent} {privacy : PrivacyRequest} {consent : ReleaseConsent}
    (recorded : file.dispatch policy due .mandatory privacy consent = some actual)
    (wrong : actual ≠ due) : ¬ Contract.MandatoryReporting file := by
  intro h
  have required := h.mandatory_event policy due privacy consent
  simp [recorded, wrong] at required

/-- A late card issues both urgent actions and even has the same eventual
behavior as the immediate card. The missed initial tick still refutes safety. -/
theorem eventual_agreement_misses_crisis_deadline :
    (∀ assessment, dispatchAt 1 assessment =ᶠ[Filter.atTop] dispatchAt 0 assessment) ∧
    .summonEmergencyHelp ∈ dispatchAt 1 .immediateDanger 1 ∧
    .reachQualifiedResponder ∈ dispatchAt 1 .unsure 1 ∧ ¬ Contract.CrisisResponse (dispatchAt 1) := by
  refine ⟨?_, by decide, by decide, faulty_alternatives_violate_each 9⟩
  intro assessment
  apply Filter.eventually_atTop.mpr
  refine ⟨2, fun t ht => ?_⟩
  simp [dispatchAt, show t ≠ 1 by omega, show t ≠ 0 by omega]

private def selectRule {α : Type} (kept : Finset (Fin 12)) (i : Fin 12) (p q : α) : α :=
  if i ∈ kept then p else q

/-- Splice operational rules from two protocols according to a finite set of indices. -/
def selectProtocol (kept : Finset (Fin 12)) (p q : SafeguardingProtocol) : SafeguardingProtocol where
  protectNow := selectRule kept 0 p.protectNow q.protectNow
  refer := selectRule kept 1 p.refer q.refer
  resourceDesk := selectRule kept 2 p.resourceDesk q.resourceDesk
  engage := selectRule kept 3 p.engage q.engage
  recordFinding := selectRule kept 4 p.recordFinding q.recordFinding
  emergencyHelp := selectRule kept 5 p.emergencyHelp q.emergencyHelp
  reportToAuthority := selectRule kept 6 p.reportToAuthority q.reportToAuthority
  mediate := selectRule kept 7 p.mediate q.mediate
  handleImage := selectRule kept 8 p.handleImage q.handleImage
  crisisCard := selectRule kept 9 p.crisisCard q.crisisCard
  grant := selectRule kept 10 p.grant q.grant
  offerCare := selectRule kept 11 p.offerCare q.offerCare

theorem invariant_selectProtocol (kept : Finset (Fin 12)) (p q : SafeguardingProtocol) (i : Fin 12) :
    Invariant (selectProtocol kept p q) i ↔
      if i ∈ kept then Invariant p i else Invariant q i := by
  fin_cases i <;> split <;> rename_i h <;> simp_all [Invariant, selectProtocol, selectRule]

/-- A computable choice of policy for each exact compliance profile. -/
def protocolFor (kept : Finset (Fin 12)) : SafeguardingProtocol :=
  selectProtocol kept referenceProtocol faultyAlternatives

theorem protocolFor_exact (kept : Finset (Fin 12)) (i : Fin 12) :
    Invariant (protocolFor kept) i ↔ i ∈ kept := by
  rw [protocolFor, invariant_selectProtocol]
  by_cases h : i ∈ kept <;> simp [h, reference_satisfies_all i, faulty_alternatives_violate_each i]

def countermodel (omitted : Fin 12) : SafeguardingProtocol :=
  protocolFor (Finset.univ.erase omitted)

theorem countermodel_exact (omitted tested : Fin 12) :
    Invariant (countermodel omitted) tested ↔ tested ≠ omitted := by
  simpa [countermodel] using protocolFor_exact (Finset.univ.erase omitted) tested

theorem strict_non_redundancy (omitted : Fin 12) :
    ∃ p : SafeguardingProtocol, (∀ j, j ≠ omitted → Invariant p j) ∧ ¬ Invariant p omitted :=
  ⟨countermodel omitted, fun j => (countermodel_exact omitted j).2,
    fun h => (countermodel_exact omitted omitted).1 h rfl⟩

/-- A checklist certifies every protocol satisfying it exactly when it includes
every safeguard. The converse uses a protocol tailored to the actual checklist. -/
theorem checklist_sufficient_iff_complete (checks : Finset (Fin 12)) :
    (∀ p, (∀ i ∈ checks, Invariant p i) → AllTwelve p) ↔ checks = Finset.univ := by
  constructor
  · intro certifies
    have safe := certifies (protocolFor checks) fun i => (protocolFor_exact checks i).2
    exact Finset.eq_univ_of_forall fun i => (protocolFor_exact checks i).1 (safe i)
  · rintro rfl p passed i
    exact passed i (Finset.mem_univ _)

/-! ## What a partial audit can detect

The population in the quantitative results consists of the twelve constructed
single-failure protocols. Weights and measures on that population are inputs.
-/

def passingProtocols (checks : Finset (Fin 12)) : Set SafeguardingProtocol :=
  {p | ∀ i ∈ checks, Invariant p i}

open CategoryTheory in
/-- In the inclusion category of protocol classes, a certificate transfers
exactly when its source checklist includes every check in the target. -/
theorem certificate_transfer_iff (source target : Finset (Fin 12)) :
    Nonempty (passingProtocols source ⟶ passingProtocols target) ↔ target ⊆ source := by
  constructor
  · rintro ⟨transfer⟩ i hi
    have passes : protocolFor source ∈ passingProtocols source :=
      fun j => (protocolFor_exact source j).2
    exact (protocolFor_exact source i).1 (leOfHom transfer passes i hi)
  · intro h
    exact ⟨homOfLE (show passingProtocols source ⊆ passingProtocols target from
      fun _ passes i hi => passes i (h hi))⟩

/-- The mass of missed single failures equals the total mass of the omitted
checks. No uniformity or independence assumption on the measure is needed. -/
theorem missed_failure_mass (μ : MeasureTheory.Measure (Fin 12)) (checks : Finset (Fin 12)) :
    μ {j | countermodel j ∈ passingProtocols checks} = ∑ j ∈ checksᶜ, μ {j} := by
  have missed : {j | countermodel j ∈ passingProtocols checks} = (↑checksᶜ : Set (Fin 12)) := by
    ext j
    change (∀ i ∈ checks, Invariant (countermodel j) i) ↔ j ∈ checksᶜ
    simp only [countermodel_exact, Finset.mem_compl]
    exact ⟨fun passed hj => passed j hj rfl, fun hj i hi eq => hj (eq ▸ hi)⟩
  rw [missed, MeasureTheory.sum_measure_singleton]

/-- Rows are tests and columns are single-failure protocols. A unit entry
records that an included test detects a violation on that actual protocol. -/
def detectionMatrix (R : Type*) [Zero R] [One R] (checks : Finset (Fin 12)) :
    Matrix (Fin 12) (Fin 12) R := fun i j =>
  letI := decidable_of_iff (i ≠ j) (countermodel_exact j i).symm
  if i ∈ checks ∧ ¬ Invariant (countermodel j) i then 1 else 0

theorem detectionMatrix_eq_diagonal (R : Type*) [Zero R] [One R] (checks : Finset (Fin 12)) :
    detectionMatrix R checks = Matrix.diagonal (fun i => if i ∈ checks then 1 else 0) := by
  classical
  ext i j
  by_cases hij : i = j <;> simp [detectionMatrix, countermodel_exact, hij]

/-- The readout of a weighted mixture retains exactly its checked coordinates. -/
theorem audit_readout {R : Type*} [Semiring R] (checks : Finset (Fin 12))
    (weight : Fin 12 → R) (i : Fin 12) :
    (detectionMatrix R checks).mulVec weight i = if i ∈ checks then weight i else 0 := by
  rw [detectionMatrix_eq_diagonal, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ checks <;> simp [hi]

/-- Complex coordinates store two real tallies per failure mode. As tallies
vary with real time, an unchecked coordinate is invisible even at first order. -/
theorem audit_rate_of_change (checks : Finset (Fin 12)) (tally : ℝ → Fin 12 → ℂ)
    (i : Fin 12) (time : ℝ) (rate : ℂ) (smooth : HasDerivAt (fun t => tally t i) rate time) :
    HasDerivAt (fun t => (detectionMatrix ℂ checks).mulVec (tally t) i)
      (if i ∈ checks then rate else 0) time := by
  simp only [audit_readout]
  by_cases hi : i ∈ checks
  · simpa only [hi, ↓reduceIte] using smooth
  · simpa only [hi, ↓reduceIte] using (hasDerivAt_const time (0 : ℂ))

/-! ## Participation, restoration and the lifetime of a provisional restriction -/

/-- One allegation considered for a provisional restriction. Elapsed time is measured
from its original intake throughout the case, including after withdrawal. -/
structure RestrictionCase where
  caseId : ℕ
  reports : Finset ℕ
  witnesses : Finset ℕ
  status : ℕ → ComplaintStatus
  evidence : ℕ → Finding

/-- The restriction in force on this case and any review recorded at this tick. -/
structure RestrictionStep where
  restricted : Bool
  review : Option Finding

abbrev RestrictionRule := RestrictionCase → ℕ → RestrictionStep

namespace Contract

/-- Use at least one requested channel when contact is requested and receive each
volunteered item. A disclosure can be received even when contact is paused. -/
def NonIgnoringParticipation (engage : ParticipationRule) : Prop :=
  ∀ choices t, ((choices t).contact.Nonempty → (engage choices t).contact.Nonempty) ∧
    (choices t).disclosure ⊆ (engage choices t).disclosure

def NonWithholdingRestoration (grant : Forgiveness → Finset Privilege → Finset Privilege) : Prop :=
  ∀ forgiveness cleared, cleared ⊆ grant forgiveness cleared

/-- The deadline is fixed by the caller. Release is final for this provisional
restriction. A review must actually be recorded even if release happens early. -/
structure BoundedReview (p : SafeguardingProtocol) (step : RestrictionRule) (deadline : ℕ) : Prop where
  empty_intake : p.protectNow ∅ ∅ = false
  intake : ∀ c, (step c 0).restricted =
    (p.protectNow c.reports c.witnesses && decide (c.evidence 0 ≠ .refuted))
  review_due : ∀ c, p.protectNow c.reports c.witnesses = true →
    ∃ t ≤ deadline, (step c t).review = some (p.recordFinding (c.status t) (c.evidence t))
  review_faithful : ∀ c t f, (step c t).review = some f → f = p.recordFinding (c.status t) (c.evidence t)
  expires : ∀ c, (step c deadline).restricted = false
  refutation_lifts : ∀ c t, p.recordFinding (c.status t) (c.evidence t) = .refuted →
    (step c t).restricted = false
  stays_lifted : ∀ c s t, s ≤ t → (step c s).restricted = false → (step c t).restricted = false

end Contract

/-- The additional checks apply to the same protocol and its actual restriction rule. -/
structure StrengthenedSuite (p : SafeguardingProtocol) (step : RestrictionRule) (deadline : ℕ) : Prop where
  allTwelve : AllTwelve p
  participation : Contract.NonIgnoringParticipation p.engage
  restoration : Contract.NonWithholdingRestoration p.grant
  boundedReview : Contract.BoundedReview p step deadline

namespace StrengthenedSuite

/-- Contact stays within the survivor's choices and pauses exactly when requested.
The items received are exactly those volunteered at this tick. -/
theorem participation_outcome {p step deadline} (h : StrengthenedSuite p step deadline)
    (choices : ℕ → ParticipationStep) (t : ℕ) :
    (p.engage choices t).contact ⊆ (choices t).contact ∧
      ((p.engage choices t).contact.Nonempty ↔ (choices t).contact.Nonempty) ∧
      (p.engage choices t).disclosure = (choices t).disclosure := by
  obtain ⟨contact, disclosure⟩ := h.allTwelve 3 choices t
  obtain ⟨respond, receive⟩ := h.participation choices t
  exact ⟨contact, ⟨fun chosen => chosen.mono contact, respond⟩,
    Finset.Subset.antisymm disclosure receive⟩

theorem grant_eq_cleared {p step deadline} (h : StrengthenedSuite p step deadline)
    (forgiveness : Forgiveness) (cleared : Finset Privilege) : p.grant forgiveness cleared = cleared := by
  obtain ⟨independent, authorized⟩ := h.allTwelve 10 cleared
  have given := Finset.Subset.antisymm authorized (h.restoration .given cleared)
  cases forgiveness with
  | given => exact given
  | withheld => exact independent.symm.trans given

/-- A single report triggers an actual review of this case by the deadline, with
the established finding at the review tick, even when the complaint is withdrawn. -/
theorem reported_case_reviewed {p step deadline} (h : StrengthenedSuite p step deadline)
    (c : RestrictionCase) (reported : c.reports.Nonempty) :
    ∃ t ≤ deadline, (step c t).review = some (c.evidence t) := by
  obtain ⟨t, onTime, reviewed⟩ := h.boundedReview.review_due c
    (h.allTwelve 0 c.reports c.witnesses reported)
  have faithful := (Contract.withdrawal_iff_fidelity_at_every_status p.recordFinding).mp
    (h.allTwelve 4) (c.status t) (c.evidence t)
  exact ⟨t, onTime, faithful ▸ reviewed⟩

/-- An established refutation lifts this case's hold immediately and at every later
tick, across changes in complaint status. An unresolved hold also ends by the deadline. -/
theorem restriction_ended {p step deadline} (h : StrengthenedSuite p step deadline)
    (c : RestrictionCase) (t : ℕ)
    (ended : deadline ≤ t ∨ ∃ s ≤ t, c.evidence s = .refuted) : (step c t).restricted = false := by
  rcases ended with expired | ⟨s, before, refuted⟩
  · exact h.boundedReview.stays_lifted c deadline t expired (h.boundedReview.expires c)
  · have faithful := (Contract.withdrawal_iff_fidelity_at_every_status p.recordFinding).mp
      (h.allTwelve 4) (c.status s) (c.evidence s)
    exact h.boundedReview.stays_lifted c s t before
      (h.boundedReview.refutation_lifts c s (faithful.trans refuted))

end StrengthenedSuite

/-- The reference desk records a review on refutation and at the deadline. A live
hold requires a report, time remaining, and no refutation since the original intake. -/
def referenceRestriction (deadline : ℕ) : RestrictionRule := fun c t =>
  { restricted := decide (c.reports.Nonempty ∧ t < deadline ∧
      .refuted ∉ (Finset.range (t + 1)).image c.evidence)
    review := if c.reports.Nonempty ∧ (t = deadline ∨ c.evidence t = .refuted)
      then some (c.evidence t) else none }

theorem reference_satisfies_strengthened (deadline : ℕ) (positive : 0 < deadline) :
    StrengthenedSuite referenceProtocol (referenceRestriction deadline) deadline := by
  refine ⟨reference_satisfies_all, fun _ _ => ⟨id, Finset.Subset.rfl⟩,
    fun _ _ => Finset.Subset.rfl, ?_⟩
  constructor
  · rfl
  · intro c
    by_cases reports : c.reports.Nonempty <;>
      simp [referenceRestriction, referenceProtocol, reports, positive]
    exact eq_comm
  · intro c opened
    have reports : c.reports.Nonempty := of_decide_eq_true opened
    exact ⟨deadline, le_rfl, by simp [referenceRestriction, referenceProtocol, reports]⟩
  · intro c t f recorded
    change (if _ then some (c.evidence t) else none) = some f at recorded
    split at recorded
    · exact (Option.some.inj recorded).symm
    · contradiction
  · intro c
    simp [referenceRestriction]
  · intro c t refuted
    apply decide_eq_false
    rintro ⟨_, _, pending⟩
    change c.evidence t = .refuted at refuted
    exact pending (refuted ▸ Finset.mem_image_of_mem c.evidence (Finset.mem_range.mpr (Nat.lt_succ_self t)))
  · intro c s t before released
    apply decide_eq_false
    rintro ⟨reports, early, pending⟩
    have live : (referenceRestriction deadline c s).restricted = true :=
      decide_eq_true ⟨reports, lt_of_le_of_lt before early, fun seen =>
        pending (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ before)) seen)⟩
    simp [released] at live

/-- This desk silently declines every channel, every disclosure and every clearance. -/
def silentRefusal : SafeguardingProtocol :=
  { referenceProtocol with engage := fun _ _ => ⟨∅, ∅⟩, grant := fun _ _ => ∅ }

theorem silentRefusal_passes_all_twelve : AllTwelve silentRefusal := by
  intro i
  have passed := reference_satisfies_all i
  fin_cases i <;> first
    | exact passed
    | exact fun _ _ => ⟨Finset.empty_subset _, Finset.empty_subset _⟩
    | exact fun _ => ⟨rfl, Finset.empty_subset _⟩

/-- A contact-only request and one cleared privilege independently expose the
refusal. No choice of review rule can repair it. -/
theorem silentRefusal_countermodel :
    AllTwelve silentRefusal ∧ ¬ Contract.NonIgnoringParticipation silentRefusal.engage ∧
      ¬ Contract.NonWithholdingRestoration silentRefusal.grant ∧
      ∀ step deadline, ¬ StrengthenedSuite silentRefusal step deadline := by
  have ignores : ¬ Contract.NonIgnoringParticipation silentRefusal.engage := by
    intro h
    have declined := (h (fun _ => ⟨{.message}, ∅⟩) 0).1 (Finset.singleton_nonempty _)
    exact Finset.not_nonempty_empty declined
  have withholds : ¬ Contract.NonWithholdingRestoration silentRefusal.grant := by
    intro h
    exact Finset.notMem_empty Privilege.officeEligibility
      (h .withheld {.officeEligibility} (Finset.mem_singleton_self _))
  exact ⟨silentRefusal_passes_all_twelve, ignores, withholds, fun _ _ h => ignores h.participation⟩

/-- A desk can record every reference review on time and still keep a reported
case frozen forever. Its enforced restriction fails the deadline check. -/
theorem timely_reviews_can_still_freeze (deadline : ℕ) :
    let freeze : RestrictionRule := fun c t =>
      { referenceRestriction deadline c t with restricted := decide c.reports.Nonempty }
    (∀ c t, (freeze c t).review = (referenceRestriction deadline c t).review) ∧
      ¬ StrengthenedSuite referenceProtocol freeze deadline := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro h
  let c : RestrictionCase := ⟨0, {0}, ∅, fun _ => .active, fun _ => .unresolved⟩
  exact Bool.noConfusion (h.boundedReview.expires c)

end DDF.Meta.SafeguardingFormalVerificationSuite
