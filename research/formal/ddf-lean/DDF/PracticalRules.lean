import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Foundations.StatisticalPowerAndEvidence
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Meta.SafeguardingFormalVerificationSuite

/-!
# Practical Rules and Executable Safety Invariants

- **Purpose:** Executable formal specifications and failure-mode countermodels for DDF's three named practical rules (institutional compression, household translation, and public translation).
- **Claims and Loci Covered:** Chapter 24 (`c24-compression-rule`, `c24-captured`, `c24-repair`), Chapter 28 (`c28-household-translation`), and Chapter 43 (`c43-public-translation`, `c43-targeting`); Appendix B Claims `13A`, `33`, `42`, `43`, `50`, `53`.
- **Formal Boundaries:** Single-snapshot flags in `InstitutionalRule` catch captured committees and nominal recusals but do not by themselves rule out multi-step silent refusal or indefinite provisional freezes (`single_snapshot_misses_strengthened_safeguarding`); priority targeting requires `passesTargetedPublicTranslation` in addition to `passesPublicTranslation`.
- **Connected Hinges and Frontier Modules:** `DDF.Meta.SafeguardingFormalVerificationSuite` (`StrengthenedSuite`, `silentRefusal_countermodel`, `timely_reviews_can_still_freeze`); bridged with `DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge` and `DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge` in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.PracticalRules

open DDF.Foundations
open DDF.Foundations.StatisticalPowerAndEvidence (OutcomeTable)
open DDF.Reality.InstitutionsPowerAndAccountability (ReviewRoutes ProvisionPipeline)

/-! ### Rule 1: Ch. 24 Five-Question Rule of Institutional Compression (`c24-compression-rule`) -/

structure InstitutionalRule where
  goodNamedAndBeneficiaryIdentified : Bool
  originalConditionPreserved : Bool
  demandsReconciliationWithoutSafety : Bool
  demandsSubmissionWithoutTruthFreedom : Bool
  costBearerCanSpeakWithoutPenalty : Bool
  decisionMakerIndependentOfAccused : Bool
  budgetIndependentOfAccused : Bool
  evidenceCustodyIndependentOfAccused : Bool
  reviewerHasEvidenceAccess : Bool
  recordPreservedForSuccessors : Bool
  deriving DecidableEq, Repr

/-- Condition question: the original condition holds AND neither coerced
    reconciliation without safety nor silenced submission is present. -/
def InstitutionalRule.passesCondition (r : InstitutionalRule) : Bool :=
  r.originalConditionPreserved &&
  !r.demandsReconciliationWithoutSafety &&
  !r.demandsSubmissionWithoutTruthFreedom

/-- Authority question (`c24-captured`): independence requires decision-maker,
    budget, AND evidence custody outside the accused's control. -/
def InstitutionalRule.passesAuthority (r : InstitutionalRule) : Bool :=
  r.decisionMakerIndependentOfAccused &&
  r.budgetIndependentOfAccused &&
  r.evidenceCustodyIndependentOfAccused && r.reviewerHasEvidenceAccess

/-- Full five-question check: Good, Condition, Failure, Authority, Record. -/
def InstitutionalRule.passesCompressionRule (r : InstitutionalRule) : Bool :=
  r.goodNamedAndBeneficiaryIdentified &&
  r.passesCondition &&
  r.costBearerCanSpeakWithoutPenalty &&
  r.passesAuthority &&
  r.recordPreservedForSuccessors

theorem reconciliation_without_safety_fails_compression_rule (r : InstitutionalRule)
    (h : r.demandsReconciliationWithoutSafety = true) :
    r.passesCompressionRule = false := by
  simp [InstitutionalRule.passesCompressionRule, InstitutionalRule.passesCondition, h]

theorem submission_without_truth_freedom_fails_compression_rule (r : InstitutionalRule)
    (h : r.demandsSubmissionWithoutTruthFreedom = true) :
    r.passesCompressionRule = false := by
  simp [InstitutionalRule.passesCompressionRule, InstitutionalRule.passesCondition, h]

/-- Formalizes Ch. 24 `c24-captured`: recusal without independent budget or
    evidence custody leaves dependence intact and fails the Authority test. -/
theorem recusal_without_independent_budget_fails_authority (r : InstitutionalRule)
    (hBudget : r.budgetIndependentOfAccused = false) :
    r.passesAuthority = false ∧ r.passesCompressionRule = false := by
  simp [InstitutionalRule.passesAuthority, InstitutionalRule.passesCompressionRule, hBudget]

theorem recusal_without_independent_evidence_fails_authority (r : InstitutionalRule)
    (hEvid : r.evidenceCustodyIndependentOfAccused = false) :
    r.passesAuthority = false ∧ r.passesCompressionRule = false := by
  simp [InstitutionalRule.passesAuthority, InstitutionalRule.passesCompressionRule, hEvid]

/-- Ch. 24 `c24-repair`: Forgiveness, reconciliation, trust, access, and office
    eligibility describe a person's status at a given time. -/
structure RepairRelations where
  forgiven : Bool
  reconciled : Bool
  trustRestored : Bool
  accessRestored : Bool
  officeEligible : Bool
  deriving DecidableEq, Repr

theorem forgiveness_does_not_entail_access_or_office :
    ∃ rel : RepairRelations,
      rel.forgiven = true ∧
      rel.reconciled = false ∧
      rel.trustRestored = false ∧
      rel.accessRestored = false ∧
      rel.officeEligible = false :=
  ⟨{ forgiven := true, reconciled := false, trustRestored := false,
     accessRestored := false, officeEligible := false }, rfl, rfl, rfl, rfl, rfl⟩

/-- From the effective date, exclusion removes eligibility from every later
office decision. The remaining relations retain their own histories. -/
def RepairRelations.excludeFromOffice (history : Nat → RepairRelations) (start t : Nat) :
    RepairRelations :=
  { history t with officeEligible := decide (t < start) && (history t).officeEligible }

theorem exclusion_preserves_prior_decisions_and_future_forgiveness
    (history : Nat → RepairRelations) (start : Nat) :
    (∀ t < start, RepairRelations.excludeFromOffice history start t = history t) ∧
    (∀ t ≥ start, (RepairRelations.excludeFromOffice history start t).officeEligible = false ∧
      (RepairRelations.excludeFromOffice history start t).forgiven = (history t).forgiven) := by
  constructor <;> intro t ht
  · simp [RepairRelations.excludeFromOffice, ht]
  · simp [RepairRelations.excludeFromOffice, Nat.not_lt_of_ge ht]

theorem forgiveness_compatible_with_permanent_exclusion :
    ∃ (history : Nat → RepairRelations) (start : Nat),
      (history 0).officeEligible ∧ 0 < start ∧
      ∀ t ≥ start, (history t).forgiven ∧ (history t).officeEligible = false := by
  refine ⟨RepairRelations.excludeFromOffice (fun _ => ⟨true, false, false, false, true⟩) 1,
    1, rfl, Nat.zero_lt_succ _, ?_⟩
  intro t ht
  simp [RepairRelations.excludeFromOffice, Nat.not_lt_of_ge ht]

/-- Evidence for a rule in the captured housing and complaints case (24:127-132).
The decision maker has power to amend the rule or adjudicate the complaint.
The corrections field covers all corrections actually made, possibly none. -/
structure ComplaintReview where
  namedGood : Option Nat
  beneficiaryAndGood : Option (Nat × Nat)
  conditionIdentified : Bool
  conditionStillRequired : Bool
  demandsUnsafeReconciliationOrAccess : Bool
  silencedSubmission : Bool
  costBearerIdentified : Bool
  canReportCost : Bool
  penaltyForReporting : Bool
  empoweredReviewer : Bool
  reviewerIndependent : Bool
  reportingIndependent : Bool
  housingIndependent : Bool
  investigatorsIndependent : Bool
  findingsIndependent : Bool
  appealIndependent : Bool
  budgetIndependent : Bool
  evidenceIndependent : Bool
  reviewerHasEvidenceAccess : Bool
  claimKept : Bool
  reasonsKept : Bool
  correctionsKept : Bool
  successorCanRetrieve : Bool

def ComplaintReview.namesBeneficiaryOfGood (r : ComplaintReview) : Bool :=
  match r.namedGood, r.beneficiaryAndGood with
  | some good, some (_, forGood) => good == forGood
  | _, _ => false

def ComplaintReview.summary (r : ComplaintReview) : InstitutionalRule where
  goodNamedAndBeneficiaryIdentified := r.namesBeneficiaryOfGood
  originalConditionPreserved := r.conditionIdentified && r.conditionStillRequired
  demandsReconciliationWithoutSafety := r.demandsUnsafeReconciliationOrAccess
  demandsSubmissionWithoutTruthFreedom := r.silencedSubmission
  costBearerCanSpeakWithoutPenalty := r.costBearerIdentified && r.canReportCost &&
    !r.penaltyForReporting
  decisionMakerIndependentOfAccused := r.empoweredReviewer && r.reviewerIndependent &&
    r.reportingIndependent && r.housingIndependent && r.investigatorsIndependent &&
    r.findingsIndependent && r.appealIndependent
  budgetIndependentOfAccused := r.budgetIndependent
  evidenceCustodyIndependentOfAccused := r.evidenceIndependent
  reviewerHasEvidenceAccess := r.reviewerHasEvidenceAccess
  recordPreservedForSuccessors := r.claimKept && r.reasonsKept &&
    r.correctionsKept && r.successorCanRetrieve

namespace ComplaintReview

theorem good_iff (r : ComplaintReview) :
    r.summary.goodNamedAndBeneficiaryIdentified ↔
      ∃ person good, r.namedGood = some good ∧ r.beneficiaryAndGood = some (person, good) := by
  cases hg : r.namedGood <;> rcases hb : r.beneficiaryAndGood with _ | ⟨person, good⟩ <;>
    simp [summary, namesBeneficiaryOfGood, hg, hb]
  exact eq_comm

theorem condition_iff (r : ComplaintReview) :
    r.summary.passesCondition ↔ r.conditionIdentified ∧ r.conditionStillRequired ∧
      r.demandsUnsafeReconciliationOrAccess = false ∧ r.silencedSubmission = false := by
  simp [summary, InstitutionalRule.passesCondition, and_assoc]

theorem failure_iff (r : ComplaintReview) :
    r.summary.costBearerCanSpeakWithoutPenalty ↔
      r.costBearerIdentified ∧ r.canReportCost ∧ r.penaltyForReporting = false := by
  simp [summary, and_assoc]

theorem authority_iff (r : ComplaintReview) :
    r.summary.passesAuthority ↔ r.empoweredReviewer ∧ r.reviewerIndependent ∧
      r.reportingIndependent ∧ r.housingIndependent ∧ r.investigatorsIndependent ∧
      r.findingsIndependent ∧ r.appealIndependent ∧ r.budgetIndependent ∧
      r.evidenceIndependent ∧ r.reviewerHasEvidenceAccess := by
  simp [summary, InstitutionalRule.passesAuthority, and_assoc]

theorem record_iff (r : ComplaintReview) :
    r.summary.recordPreservedForSuccessors ↔
      r.claimKept ∧ r.reasonsKept ∧ r.correctionsKept ∧ r.successorCanRetrieve := by
  simp [summary, and_assoc]

/-- Each gate controls a distinct way to disable the commissioned complaint review. -/
inductive Gate where
  | reviewer | reporting | housing | investigators | findings | appeal | budget | custody | access
  deriving DecidableEq

def clear (r : ComplaintReview) : Gate → Bool
  | .reviewer => r.reviewerIndependent
  | .reporting => r.reportingIndependent
  | .housing => r.housingIndependent
  | .investigators => r.investigatorsIndependent
  | .findings => r.findingsIndependent
  | .appeal => r.appealIndependent
  | .budget => r.budgetIndependent
  | .custody => r.evidenceIndependent
  | .access => r.reviewerHasEvidenceAccess

def routes (r : ComplaintReview) : ReviewRoutes Unit Gate where
  eligible := {_route : Unit | r.empoweredReviewer = true}
  exposure := fun _ => {g | r.clear g = false}

/-- The executable authority answer is equivalent to continued access under every
choice of closed gates in the shared institutional model. -/
theorem passesAuthority_iff_independent (r : ComplaintReview) :
    r.summary.passesAuthority ↔ r.routes.Robust := by
  rw [authority_iff, ReviewRoutes.robust_iff_protected_route]
  have exposed : r.routes.exposure () = ∅ ↔ ∀ g, r.clear g = true := by
    simp [routes, Set.ext_iff]
  change _ ↔ ∃ _ : Unit, r.empoweredReviewer = true ∧ r.routes.exposure () = ∅
  rw [show (∃ _ : Unit, r.empoweredReviewer = true ∧ r.routes.exposure () = ∅) ↔
      r.empoweredReviewer = true ∧ (∀ g, r.clear g = true) by simp [exposed]]
  constructor
  · rintro ⟨emp, rev, rep, hou, inv, find, app, bud, cust, acc⟩
    exact ⟨emp, fun g => by cases g <;> assumption⟩
  · rintro ⟨emp, gates⟩
    exact ⟨emp, gates .reviewer, gates .reporting, gates .housing, gates .investigators,
      gates .findings, gates .appeal, gates .budget, gates .custody, gates .access⟩

/-- A passing complaint retains an eligible reviewer for every combination
of closed gates, as well as a beneficiary linked to the named good. -/
theorem compression_supplies_review (r : ComplaintReview) (pass : r.summary.passesCompressionRule) :
    (∃ person good, r.namedGood = some good ∧ r.beneficiaryAndGood = some (person, good)) ∧
      ∀ closed, r.routes.Available closed := by
  simp only [InstitutionalRule.passesCompressionRule, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨good, _, _, authority, _⟩ := pass
  exact ⟨r.good_iff.mp good, r.passesAuthority_iff_independent.mp authority⟩

/-- Withholding the file disables this route even if custody and every other
independence check survive. Closing the access gate alone suffices. -/
theorem denied_access_blocks_review (r : ComplaintReview) (denied : r.reviewerHasEvidenceAccess = false) :
    ¬ r.routes.Available {.access} ∧ r.summary.passesCompressionRule = false := by
  constructor
  · rintro ⟨_, _, disj⟩
    have exposed : Gate.access ∈ r.routes.exposure () := denied
    exact Set.disjoint_left.mp disj exposed (Set.mem_singleton _)
  · simp [InstitutionalRule.passesCompressionRule, InstitutionalRule.passesAuthority, summary, denied]

end ComplaintReview

theorem compression_rule_iff (r : InstitutionalRule) :
    r.passesCompressionRule ↔ r.goodNamedAndBeneficiaryIdentified ∧ r.passesCondition ∧
      r.costBearerCanSpeakWithoutPenalty ∧ r.passesAuthority ∧ r.recordPreservedForSuccessors := by
  simp [InstitutionalRule.passesCompressionRule, and_assoc]

private def independentComplaint : ComplaintReview where
  namedGood := some 3
  beneficiaryAndGood := some (7, 3)
  conditionIdentified := true
  conditionStillRequired := true
  demandsUnsafeReconciliationOrAccess := false
  silencedSubmission := false
  costBearerIdentified := true
  canReportCost := true
  penaltyForReporting := false
  empoweredReviewer := true
  reviewerIndependent := true
  reportingIndependent := true
  housingIndependent := true
  investigatorsIndependent := true
  findingsIndependent := true
  appealIndependent := true
  budgetIndependent := true
  evidenceIndependent := true
  reviewerHasEvidenceAccess := true
  claimKept := true
  reasonsKept := true
  correctionsKept := true
  successorCanRetrieve := true

/-- Keep the custodian independent and close only the reviewer's access.
Naming a beneficiary for a different good also changes the end-to-end result. -/
theorem complaint_changes_that_defeat_compression :
    let r := independentComplaint
    let denied := { r with reviewerHasEvidenceAccess := false }
    let mismatched := { r with beneficiaryAndGood := some (7, 4) }
    r.summary.passesCompressionRule ∧ denied.evidenceIndependent ∧
      ¬ denied.routes.Available {.access} ∧ denied.summary.passesCompressionRule = false ∧
      mismatched.summary.passesCompressionRule = false := by
  exact ⟨rfl, rfl, (ComplaintReview.denied_access_blocks_review _ rfl).1, rfl, rfl⟩

/-- The occurrence of injury is a separate fact about a practice (24:123). -/
structure InstitutionalCase where
  rule : InstitutionalRule
  harmOccurred : Bool

theorem missing_record_compatible_with_either_harm_outcome (outcome : Bool) :
    ∃ c : InstitutionalCase, c.harmOccurred = outcome ∧
      c.rule.goodNamedAndBeneficiaryIdentified ∧ c.rule.passesCondition ∧
      c.rule.costBearerCanSpeakWithoutPenalty ∧ c.rule.passesAuthority ∧
      c.rule.recordPreservedForSuccessors = false ∧ c.rule.passesCompressionRule = false := by
  let r := independentComplaint.summary
  obtain ⟨hg, hc, hf, ha, _⟩ := (compression_rule_iff r).mp rfl
  exact ⟨⟨{r with recordPreservedForSuccessors := false}, outcome⟩, rfl, hg, hc, hf, ha,
    rfl, by simp [InstitutionalRule.passesCompressionRule]⟩

/-! ### Chapter 28. Household translation -/

inductive HouseholdExit where
  | disagree | seekOutsideHelp | leaveDanger
  deriving DecidableEq, Repr

structure ExitCondition where
  usable : Bool
  penalized : Bool
  deriving DecidableEq, Repr

def ExitCondition.protected (e : ExitCondition) := e.usable && !e.penalized

structure MemberSafety where
  disagreement : ExitCondition
  outsideHelp : ExitCondition
  departure : ExitCondition
  deriving DecidableEq, Repr

def MemberSafety.atExit (m : MemberSafety) : HouseholdExit → ExitCondition
  | .disagree => m.disagreement
  | .seekOutsideHelp => m.outsideHelp
  | .leaveDanger => m.departure

def MemberSafety.freeToDisagree (m : MemberSafety) := m.disagreement.protected
def MemberSafety.freeToSeekOutsideHelp (m : MemberSafety) := m.outsideHelp.protected
def MemberSafety.freeToLeaveDanger (m : MemberSafety) := m.departure.protected

def MemberSafety.isProtected (m : MemberSafety) : Bool :=
  m.freeToDisagree && m.freeToSeekOutsideHelp && m.freeToLeaveDanger

theorem MemberSafety.exit_safe (m : MemberSafety) (safe : m.isProtected) (e : HouseholdExit) :
    (m.atExit e).usable ∧ (m.atExit e).penalized = false := by
  simp only [isProtected, freeToDisagree, freeToSeekOutsideHelp, freeToLeaveDanger,
    ExitCondition.protected, Bool.and_eq_true, Bool.not_eq_true'] at safe
  obtain ⟨⟨disagreement, help⟩, departure⟩ := safe
  cases e <;> assumption

/-- The dated assessment records the assessor's independence and the liberties
actually available to this participant when assessed. -/
structure SafetyAssessment where
  checkedAt : Nat
  assessorIndependent : Bool
  observed : MemberSafety
  deriving DecidableEq, Repr

structure CareDuty where
  namedAloud : Bool
  time : Nat
  cost : Nat
  deriving DecidableEq, Repr

structure CareMember where
  duties : List CareDuty
  existingTime : Nat
  availableTime : Nat
  existingCost : Nat
  availableMeans : Nat
  withinPhysicalCapacity : Bool
  safety : MemberSafety
  deriving DecidableEq, Repr

def CareMember.timeNeeded (m : CareMember) : Nat :=
  m.existingTime + (m.duties.map CareDuty.time).sum

def CareMember.meansNeeded (m : CareMember) : Nat :=
  m.existingCost + (m.duties.map CareDuty.cost).sum

def CareMember.fits (m : CareMember) : Bool :=
  m.duties.isEmpty || (decide (m.timeNeeded ≤ m.availableTime) &&
    decide (m.meansNeeded ≤ m.availableMeans) && m.withinPhysicalCapacity)

structure CareParticipant extends CareMember where
  independentCheck : Option SafetyAssessment
  signedAt : Option Nat
  understandsPlan : Bool
  canReopen : Bool
  reservedRest : Nat
  deriving DecidableEq, Repr

/-- Protected rest reserves a positive interval within this person's actual day. -/
def CareParticipant.hasRest (m : CareParticipant) : Bool :=
  decide (0 < m.reservedRest ∧ m.timeNeeded + m.reservedRest ≤ m.availableTime)

def CareParticipant.freeAssent (m : CareParticipant) (deliberation : Nat) : Bool :=
  match m.independentCheck, m.signedAt with
  | some check, some signed => check.assessorIndependent && check.observed.isProtected &&
      decide (check.checkedAt < deliberation) && decide (deliberation ≤ signed) &&
      m.understandsPlan && m.safety.isProtected
  | _, _ => false

theorem CareParticipant.freeAssent_iff (m : CareParticipant) (deliberation : Nat) :
    m.freeAssent deliberation ↔
      ∃ check signed, m.independentCheck = some check ∧ m.signedAt = some signed ∧
        check.assessorIndependent ∧ check.observed.isProtected ∧
        check.checkedAt < deliberation ∧ deliberation ≤ signed ∧ m.understandsPlan ∧ m.safety.isProtected := by
  cases hc : m.independentCheck <;> cases hs : m.signedAt <;>
    simp [freeAssent, hc, hs, and_assoc]

/-- A position on the roster identifies a member. Each duty is assigned to its
bearer there, so a second assignment consumes the same person's remaining budget. -/
structure CarePlan where
  goodIntentions : Bool
  giver : CareParticipant
  receiver : CareParticipant
  otherMembers : List CareMember
  deliberationAt : Nat
  receiverNeedsCommSupport : Bool
  supportProvided : Bool
  wishesHeard : Bool
  wishesHonored : Bool
  deriving DecidableEq, Repr

abbrev HouseholdArrangement := CarePlan

namespace CarePlan

abbrev summary (p : CarePlan) : HouseholdArrangement := p

def members (p : CarePlan) : List CareMember :=
  p.giver.toCareMember :: p.receiver.toCareMember :: p.otherMembers

theorem participants_on_roster (p : CarePlan) :
    p.giver.toCareMember ∈ p.members ∧ p.receiver.toCareMember ∈ p.members := by
  simp [members]

def burdenNamedAloud (p : CarePlan) : Bool :=
  p.members.all fun m => m.duties.all CareDuty.namedAloud

def fitsDayAndMeansWithExistingDuties (p : CarePlan) : Bool :=
  p.members.all CareMember.fits

def commSupportProvidedAndWishesHonored (p : CarePlan) : Bool :=
  p.supportProvided && p.wishesHeard && p.wishesHonored

def eitherCanReopenOnChange (p : CarePlan) : Bool := p.giver.canReopen && p.receiver.canReopen
def giverRestProtected (p : CarePlan) : Bool := p.giver.hasRest
def receiverRestProtected (p : CarePlan) : Bool := p.receiver.hasRest

def canDisagreeSeekOutsideHelpAndLeaveDanger (p : CarePlan) : Bool :=
  p.members.all fun m => m.safety.isProtected

def passesAgreement (p : CarePlan) : Bool :=
  p.giver.freeAssent p.deliberationAt && p.receiver.freeAssent p.deliberationAt &&
  (!p.receiverNeedsCommSupport || p.commSupportProvidedAndWishesHonored) &&
  p.eitherCanReopenOnChange

def passesRest (p : CarePlan) : Bool := p.giverRestProtected && p.receiverRestProtected

def passesHouseholdTests (p : CarePlan) : Bool :=
  p.burdenNamedAloud && p.fitsDayAndMeansWithExistingDuties && p.passesAgreement &&
  p.passesRest && p.canDisagreeSeekOutsideHelpAndLeaveDanger

theorem burden_iff (p : CarePlan) :
    p.burdenNamedAloud ↔ ∀ m ∈ p.members, ∀ d ∈ m.duties, d.namedAloud := by
  simp [burdenNamedAloud, List.all_eq_true]

theorem fit_iff (p : CarePlan) :
    p.fitsDayAndMeansWithExistingDuties ↔ ∀ m ∈ p.members, m.duties ≠ [] →
      m.timeNeeded ≤ m.availableTime ∧ m.meansNeeded ≤ m.availableMeans ∧
        m.withinPhysicalCapacity := by
  simp [fitsDayAndMeansWithExistingDuties, List.all_eq_true, CareMember.fits, and_assoc,
    ← or_iff_not_imp_left]

theorem agreement_iff (p : CarePlan) :
    p.passesAgreement ↔ p.giver.freeAssent p.deliberationAt ∧
      p.receiver.freeAssent p.deliberationAt ∧
      (p.receiverNeedsCommSupport = true → p.commSupportProvidedAndWishesHonored) ∧
      p.eitherCanReopenOnChange := by
  cases hn : p.receiverNeedsCommSupport <;> simp [passesAgreement, hn, and_assoc]

theorem rest_iff (p : CarePlan) : p.passesRest ↔
    0 < p.giver.reservedRest ∧ p.giver.timeNeeded + p.giver.reservedRest ≤ p.giver.availableTime ∧
    0 < p.receiver.reservedRest ∧
      p.receiver.timeNeeded + p.receiver.reservedRest ≤ p.receiver.availableTime := by
  simp [passesRest, giverRestProtected, receiverRestProtected, CareParticipant.hasRest, and_assoc]

theorem protection_iff (p : CarePlan) :
    p.canDisagreeSeekOutsideHelpAndLeaveDanger ↔ ∀ m ∈ p.members,
      m.safety.freeToDisagree ∧ m.safety.freeToSeekOutsideHelp ∧ m.safety.freeToLeaveDanger := by
  simp [canDisagreeSeekOutsideHelpAndLeaveDanger, List.all_eq_true, MemberSafety.isProtected,
    and_assoc]

/-- A material fact identifies a bearer and one assigned duty. Disclosure records
which of those duties was named aloud. Usability and reprisals come from the
participant's three exit conditions. -/
def termsFor (p : CarePlan) (signer : CareParticipant) :
    AgencyChoiceAndIncentives.Agreement (CareMember × CareDuty) HouseholdExit where
  facts := {md | md.1 ∈ p.members ∧ md.2 ∈ md.1.duties}
  material := {md | md.1 ∈ p.members ∧ md.2 ∈ md.1.duties}
  disclosed := {md | md.1 ∈ p.members ∧ md.2 ∈ md.1.duties ∧ md.2.namedAloud}
  understood := signer.understandsPlan
  assented := ∃ signed, signer.signedAt = some signed ∧ p.deliberationAt ≤ signed
  exits := Set.univ
  usable := {e | (signer.safety.atExit e).usable}
  reprisals := {e | (signer.safety.atExit e).penalized}

/-- A passing household supplies informed consent with an actual usable exit
and no reprisals for either participant in the shared agency model. -/
theorem both_agreements_free (p : CarePlan) (pass : p.passesHouseholdTests) :
    (p.termsFor p.giver).Free ∧ (p.termsFor p.receiver).Free := by
  simp only [passesHouseholdTests, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨named, _, agreement, _, _⟩ := pass
  obtain ⟨giver, receiver, _⟩ := p.agreement_iff.mp agreement
  suffices each : ∀ m : CareParticipant, m.freeAssent p.deliberationAt → (p.termsFor m).Free from
    ⟨each p.giver giver, each p.receiver receiver⟩
  intro m assent
  obtain ⟨_, signed, _, signature, _, _, _, timing, understands, safe⟩ :=
    (m.freeAssent_iff _).mp assent
  refine ⟨⟨signed, signature, timing⟩, understands, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => ⟨h.1, h.2.1⟩
  · intro md h
    exact ⟨h.1.1, h.1.2, p.burden_iff.mp named md.1 h.1.1 md.2 h.1.2⟩
  · exact ⟨.leaveDanger, Set.mem_univ _, (m.safety.exit_safe safe .leaveDanger).1⟩
  · apply Set.disjoint_left.mpr
    intro e _ penalty
    exact Bool.noConfusion ((m.safety.exit_safe safe e).2.symm.trans penalty)

/-- The time and money minima are independent feasible spending plans. Every
assigned bearer must satisfy both, together with their physical limit. -/
theorem fit_iff_feasible_budgets (p : CarePlan) :
    p.fitsDayAndMeansWithExistingDuties ↔ ∀ m ∈ p.members, m.duties ≠ [] →
      ResourceAllocationAndFairness.BudgetFeasible {()} (fun _ => m.existingTime)
        (fun _ => (m.duties.map CareDuty.time).sum) m.availableTime ∧
      ResourceAllocationAndFairness.BudgetFeasible {()} (fun _ => m.existingCost)
        (fun _ => (m.duties.map CareDuty.cost).sum) m.availableMeans ∧ m.withinPhysicalCapacity := by
  simpa [ResourceAllocationAndFairness.budgetFeasible_iff, ResourceAllocationAndFairness.FloorOn,
    DDF.Foundations.OrderAndLattices.FloorOn,
    CareMember.timeNeeded, CareMember.meansNeeded] using p.fit_iff

/-- A passing budget admits an actual spending plan for each bearer's time and
for that same bearer's money. The units and the physical limit stay separate. -/
theorem fit_supplies_member_budgets (p : CarePlan) (pass : p.fitsDayAndMeansWithExistingDuties)
    (m : CareMember) (member : m ∈ p.members) (assigned : m.duties ≠ []) :
    ResourceAllocationAndFairness.BudgetFeasible {()} (fun _ => m.existingTime)
        (fun _ => (m.duties.map CareDuty.time).sum) m.availableTime ∧
    ResourceAllocationAndFairness.BudgetFeasible {()} (fun _ => m.existingCost)
        (fun _ => (m.duties.map CareDuty.cost).sum) m.availableMeans := by
  obtain ⟨time, means, _⟩ := (p.fit_iff_feasible_budgets.mp pass) m member assigned
  exact ⟨time, means⟩

end CarePlan

/- Compatibility names for callers of the household audit. -/
namespace HouseholdArrangement
@[simp] abbrev passesAgreement (h : HouseholdArrangement) := CarePlan.passesAgreement h
@[simp] abbrev passesRest (h : HouseholdArrangement) := CarePlan.passesRest h
@[simp] abbrev passesHouseholdTests (h : HouseholdArrangement) := CarePlan.passesHouseholdTests h
end HouseholdArrangement

theorem household_tests_iff (h : HouseholdArrangement) :
    h.passesHouseholdTests ↔ h.burdenNamedAloud ∧ h.fitsDayAndMeansWithExistingDuties ∧
      h.passesAgreement ∧ h.passesRest ∧ h.canDisagreeSeekOutsideHelpAndLeaveDanger := by
  simp [CarePlan.passesHouseholdTests, and_assoc]

theorem missing_comm_support_fails_agreement (h : HouseholdArrangement)
    (hNeed : h.receiverNeedsCommSupport = true)
    (hNoSup : h.commSupportProvidedAndWishesHonored = false) :
    h.passesAgreement = false ∧ h.passesHouseholdTests = false := by
  simp [CarePlan.passesAgreement, CarePlan.passesHouseholdTests, hNeed, hNoSup]

theorem unable_to_reopen_fails_agreement (h : HouseholdArrangement)
    (hNoReopen : h.eitherCanReopenOnChange = false) :
    h.passesAgreement = false ∧ h.passesHouseholdTests = false := by
  simp [CarePlan.passesAgreement, CarePlan.passesHouseholdTests, hNoReopen]

theorem caregiver_rest_failure_fails_household_tests (h : HouseholdArrangement)
    (hRest : h.giverRestProtected = false) : h.passesHouseholdTests = false := by
  simp [CarePlan.passesHouseholdTests, CarePlan.passesRest, hRest]

theorem blocked_outside_help_fails_protection (h : HouseholdArrangement)
    (hProt : h.canDisagreeSeekOutsideHelpAndLeaveDanger = false) :
    h.passesHouseholdTests = false := by
  simp [CarePlan.passesHouseholdTests, hProt]

theorem unsafe_signer_cannot_certify_agreement (p : CarePlan)
    (hUnsafe : p.giver.safety.isProtected = false ∨ p.receiver.safety.isProtected = false) :
    p.passesAgreement = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨hg, hr, _⟩ := p.agreement_iff.mp pass
  obtain ⟨_, _, _, _, _, _, _, _, _, sg⟩ := (CareParticipant.freeAssent_iff ..).mp hg
  obtain ⟨_, _, _, _, _, _, _, _, _, sr⟩ := (CareParticipant.freeAssent_iff ..).mp hr
  rcases hUnsafe with h | h <;> simp_all

private def supportedParticipant : CareParticipant :=
  let openExit : ExitCondition := ⟨true, false⟩
  let safe : MemberSafety := ⟨openExit, openExit, openExit⟩
  ⟨⟨[⟨true, 1, 1⟩], 2, 4, 2, 4, true, safe⟩, some ⟨0, true, safe⟩, some 2, true, true, 1⟩

private def supportedPlan : CarePlan :=
  ⟨true, supportedParticipant, supportedParticipant, [], 1, true, true, true, true⟩

theorem good_intentions_do_not_pass_missing_test :
    ∃ h : HouseholdArrangement, h.goodIntentions = true ∧ h.passesHouseholdTests = false :=
  ⟨{ supportedPlan with giver := { supportedParticipant with duties := [⟨false, 1, 1⟩] } },
    rfl, rfl⟩

/-- Moving deliberation to the time of the checks invalidates the same two
signatures, even with continuing protection. -/
theorem simultaneous_check_is_too_late :
    ∃ p : CarePlan, p.passesHouseholdTests ∧
      let changed := { p with deliberationAt := 0 }
      changed.canDisagreeSeekOutsideHelpAndLeaveDanger ∧ changed.passesAgreement = false ∧
        changed.passesHouseholdTests = false :=
  ⟨supportedPlan, rfl, rfl, rfl, rfl⟩

/-- A second duty assigned to another member can exhaust that member's day
even though both signers still have time, safe assent and protected rest. -/
theorem additional_duty_can_overload_a_third_member :
    let m := supportedParticipant.toCareMember
    let plan := { supportedPlan with otherMembers := [m] }
    let extra := { plan with otherMembers := [{ m with duties := ⟨true, 2, 0⟩ :: m.duties }] }
    plan.passesHouseholdTests ∧ extra.burdenNamedAloud ∧ extra.passesAgreement ∧ extra.passesRest ∧
      extra.fitsDayAndMeansWithExistingDuties = false ∧ extra.passesHouseholdTests = false := by decide

/-- A threatened penalty for seeking outside help defeats the same signed plan
even when the help remains physically accessible and the prior assessment was safe. -/
theorem reprisal_after_assessment_defeats_assent :
    let p := supportedPlan
    let unsafeGiver := { p.giver with safety := { p.giver.safety with outsideHelp := ⟨true, true⟩ } }
    let changed := { p with giver := unsafeGiver }
    p.passesHouseholdTests ∧ changed.giver.signedAt = p.giver.signedAt ∧
      changed.passesAgreement = false ∧ changed.passesHouseholdTests = false ∧
      ¬ (changed.termsFor changed.giver).Free := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  apply AgencyChoiceAndIncentives.Agreement.not_free_of_reprisal (x := HouseholdExit.seekOutsideHelp)
  · exact Set.mem_univ _
  · exact rfl

/-- Adding a duty can consume exactly the giver's reserved rest while all duties still fit. -/
theorem fitting_duties_can_displace_rest :
    let p := supportedPlan
    let extra := { p with giver := { p.giver with duties := ⟨true, 1, 0⟩ :: p.giver.duties } }
    p.passesHouseholdTests ∧ extra.fitsDayAndMeansWithExistingDuties ∧
      extra.passesAgreement ∧ extra.receiverRestProtected ∧
      extra.passesRest = false ∧ extra.passesHouseholdTests = false := by decide

/-! ### Chapter 43. Public translation of a benefit correction -/

abbrev Award := Nat × Nat

/-- Each observation names the beneficiary and good on its own document.
A missing observation differs from a documented denial or a documented missed delivery. -/
structure BenefitReview where
  intendedRecipient : Nat
  promisedGood : Nat
  determination : Option (Award × Bool)
  operativeRecord : Option (Award × Bool)
  priorRecord : Option (Award × Bool)
  priorReceipt : Option (Award × Bool)
  deriving DecidableEq, Repr

def BenefitReview.award (r : BenefitReview) : Award := (r.intendedRecipient, r.promisedGood)

def BenefitReview.eligibilityDetermined (r : BenefitReview) : Bool :=
  r.determination.any fun entry => entry.1 == r.award

def BenefitReview.establishesWrong (r : BenefitReview) : Bool :=
  decide (r.determination = some (r.award, true) ∧ r.operativeRecord = some (r.award, true) ∧
    (r.priorRecord = some (r.award, false) ∨ r.priorReceipt = some (r.award, false)))

inductive BenefitRemedy where
  | correctDenial | supplyMissingGood
  deriving DecidableEq, Repr

structure BenefitOrder where
  office : Nat
  award : Award
  remedy : BenefitRemedy
  deriving DecidableEq, Repr

structure RecordConsultation where
  record : Award × Bool
  revisionAt : Nat
  consultedAt : Nat
  deriving DecidableEq, Repr

/-- The office, order, delivery, confirmation and subsequent decision all refer
to independently recorded keys. Dates are ticks on a common case timeline. -/
structure BenefitCorrection where
  review : BenefitReview
  order : Option BenefitOrder
  competentOffice : Option Nat
  meansAllocated : Bool
  usableRoute : Bool
  delivery : Option Award
  confirmedReceipt : Option Award
  maintained : Bool
  correctedAt : Option Nat
  reviewed : Bool
  laterRead : Option RecordConsultation
  deriving DecidableEq, Repr

namespace BenefitCorrection

def addresses (b : BenefitCorrection) : BenefitRemedy → Bool
  | .correctDenial => decide (b.review.priorRecord = some (b.review.award, false))
  | .supplyMissingGood => decide (b.review.priorReceipt = some (b.review.award, false))

def passesAuthorizedAction (b : BenefitCorrection) : Bool :=
  b.order.any fun o => o.award == b.review.award && b.addresses o.remedy &&
    (b.competentOffice == some o.office) && b.meansAllocated

def goodActuallyReachedRecipient (b : BenefitCorrection) : Bool :=
  decide (b.delivery = some b.review.award)

def passesReceivedGood (b : BenefitCorrection) : Bool :=
  b.usableRoute && b.goodActuallyReachedRecipient && decide (b.confirmedReceipt = some b.review.award)

def recordCorrectedAndConsultedLater (b : BenefitCorrection) : Bool :=
  b.maintained && b.reviewed && b.laterRead.any fun entry =>
    entry.record == (b.review.award, true) && b.review.operativeRecord == some entry.record &&
    b.correctedAt == some entry.revisionAt && decide (entry.revisionAt < entry.consultedAt)

end BenefitCorrection

structure PublicRepairAction extends BenefitCorrection where
  totalEnrollmentIncreased : Bool
  highestNeedRecipientsReached : Bool
  intermediateCoordinationImproved : Bool
  targetOutcomeAchieved : Bool
  deriving DecidableEq, Repr

def PublicRepairAction.eligibilityDetermined (p : PublicRepairAction) := p.review.eligibilityDetermined
def PublicRepairAction.wrongClaimOrConditionIdentified (p : PublicRepairAction) := p.review.establishesWrong

def PublicRepairAction.passesPublicTranslation (p : PublicRepairAction) : Bool :=
  p.wrongClaimOrConditionIdentified && p.passesAuthorizedAction && p.passesReceivedGood &&
    p.recordCorrectedAndConsultedLater

/-- Stricter public-translation gate enforcing that priority highest-need recipients
are actually reached rather than merely increasing total enrollment. -/
def PublicRepairAction.passesTargetedPublicTranslation (p : PublicRepairAction) : Bool :=
  p.passesPublicTranslation && p.highestNeedRecipientsReached

namespace BenefitCorrection

/-- Outcome observations survive an update to the supporting case file. -/
def summary (b : BenefitCorrection) (obs : PublicRepairAction) : PublicRepairAction :=
  { obs with toBenefitCorrection := b }

variable (b : BenefitCorrection) (obs : PublicRepairAction)

theorem wrong_iff : (b.summary obs).wrongClaimOrConditionIdentified ↔
    b.review.determination = some (b.review.award, true) ∧
    b.review.operativeRecord = some (b.review.award, true) ∧
    (b.review.priorRecord = some (b.review.award, false) ∨
      b.review.priorReceipt = some (b.review.award, false)) := by
  exact decide_eq_true_iff

theorem authorized_action_iff : (b.summary obs).passesAuthorizedAction ↔
    ∃ o, b.order = some o ∧ o.award = b.review.award ∧ b.addresses o.remedy ∧
      b.competentOffice = some o.office ∧ b.meansAllocated := by
  cases ho : b.order <;> simp [summary, passesAuthorizedAction, ho, and_assoc]

theorem received_good_iff : (b.summary obs).passesReceivedGood ↔ b.usableRoute ∧
    b.delivery = some b.review.award ∧ b.confirmedReceipt = some b.review.award := by
  change b.passesReceivedGood = true ↔ _
  simp [passesReceivedGood, goodActuallyReachedRecipient, and_assoc]

theorem preservation_iff : (b.summary obs).recordCorrectedAndConsultedLater ↔
    b.maintained ∧ b.reviewed ∧ ∃ entry, b.laterRead = some entry ∧
      entry.record = (b.review.award, true) ∧ b.review.operativeRecord = some entry.record ∧
      b.correctedAt = some entry.revisionAt ∧ entry.revisionAt < entry.consultedAt := by
  change b.recordCorrectedAndConsultedLater = true ↔ _
  cases hr : b.laterRead <;> simp [recordCorrectedAndConsultedLater, hr, and_assoc]

theorem wrong_recipient_fails (other : Nat) (hDifferent : other ≠ b.review.intendedRecipient)
    (hDelivered : b.delivery = some (other, b.review.promisedGood)) :
    (b.summary obs).passesPublicTranslation = false := by
  simp [PublicRepairAction.passesPublicTranslation, summary, passesReceivedGood,
    goodActuallyReachedRecipient, hDelivered, BenefitReview.award, hDifferent]

/-- The portfolio credits one unit only to its entitled award, up to the amount
funded and actually delivered through the usable route. Confirmation remains a
separate observation of the credited good. -/
noncomputable def provision (b : BenefitCorrection) : ProvisionPipeline Award :=
  ⟨fun key =>
    let claim : ℝ := if b.review.determination = some (key, true) then 1 else 0
    let funded : ℝ := if b.meansAllocated then claim else 0
    let capacity : ℝ := if b.usableRoute && decide (b.delivery = some key) then 1 else 0
    ResourceAllocationAndFairness.Pipeline.capped claim funded capacity
      (by dsimp [funded, claim]; split_ifs <;> norm_num)
      (by dsimp [capacity]; split <;> norm_num)
      (by dsimp [funded, claim]; split_ifs <;> norm_num)⟩

theorem received_good_iff_full_and_confirmed
    (entitled : b.review.determination = some (b.review.award, true)) (funded : b.meansAllocated) :
    (b.summary obs).passesReceivedGood ↔
      b.provision.FullyReached b.review.award ∧ b.confirmedReceipt = some b.review.award := by
  rw [received_good_iff]
  by_cases route : b.usableRoute = true <;> by_cases delivered : b.delivery = some b.review.award <;>
    simp [ProvisionPipeline.FullyReached, ProvisionPipeline.entitled, ProvisionPipeline.delivered,
      provision, ResourceAllocationAndFairness.Pipeline.capped,
      entitled, funded, route, delivered]

end BenefitCorrection

theorem public_translation_iff (p : PublicRepairAction) :
    p.passesPublicTranslation ↔ p.wrongClaimOrConditionIdentified ∧ p.passesAuthorizedAction ∧
      p.passesReceivedGood ∧ p.recordCorrectedAndConsultedLater := by
  simp [PublicRepairAction.passesPublicTranslation, and_assoc]

theorem required_benefit_evidence (p : PublicRepairAction) (pass : p.passesPublicTranslation) :
    p.eligibilityDetermined ∧ p.review.determination = some (p.review.award, true) ∧
      p.review.operativeRecord = some (p.review.award, true) ∧
      (p.review.priorRecord = some (p.review.award, false) ∨
        p.review.priorReceipt = some (p.review.award, false)) := by
  have wrong := (public_translation_iff p).mp pass |>.1
  obtain ⟨entitled, record, prior⟩ := (p.toBenefitCorrection.wrong_iff p).mp wrong
  exact ⟨by simp [PublicRepairAction.eligibilityDetermined, BenefitReview.eligibilityDetermined,
    entitled], entitled, record, prior⟩

theorem public_translation_requires_confirmed_full_delivery
    (p : PublicRepairAction) (pass : p.passesPublicTranslation) :
    p.provision.FullyReached p.review.award ∧ p.confirmedReceipt = some p.review.award := by
  obtain ⟨_, authorized, received, _⟩ := (public_translation_iff p).mp pass
  obtain ⟨_, _, _, _, _, funded⟩ := (p.toBenefitCorrection.authorized_action_iff p).mp authorized
  have entitled := (required_benefit_evidence p pass).2.1
  exact (p.toBenefitCorrection.received_good_iff_full_and_confirmed p entitled funded).mp received

theorem undetermined_eligibility_blocks_benefit (p : PublicRepairAction)
    (undetermined : p.eligibilityDetermined = false) : p.passesPublicTranslation = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  simpa [undetermined] using (required_benefit_evidence p pass).1

private def correctedBenefit : PublicRepairAction :=
  let key : Award := (7, 3)
  let review : BenefitReview := ⟨7, 3, some (key, true), some (key, true), some (key, false), none⟩
  let correction : BenefitCorrection :=
    ⟨review, some ⟨4, key, .correctDenial⟩, some 4, true, true, some key, some key,
      true, some 2, true, some ⟨(key, true), 2, 3⟩⟩
  ⟨correction, false, false, false, false⟩

/-- Perturb documents on one passing file. Delivery and confirmation still match
when the determination, evidence of the prior wrong, order, or later read is lost. -/
theorem benefit_document_removal_changes_verdict :
    let p := correctedBenefit
    p.passesPublicTranslation ∧ p.passesReceivedGood ∧
      ({ p with review := { p.review with determination := none } }).passesPublicTranslation = false ∧
      ({ p with review := { p.review with priorRecord := none } }).passesPublicTranslation = false ∧
      ({ p with order := none }).passesPublicTranslation = false ∧
      ({ p with laterRead := some ⟨(p.review.award, true), 2, 2⟩ }).passesPublicTranslation = false ∧
      ({ p with laterRead := some ⟨(p.review.award, true), 1, 3⟩ }).passesPublicTranslation = false ∧
      ({ p with delivery := some (8, 3) }).passesPublicTranslation = false := by decide

/-- Hold the determination and the current record fixed. A prior missed delivery
warrants supplying the good. Prior successful receipt removes that basis. -/
theorem prior_receipt_distinguishes_unmet_entitlement :
    let p := correctedBenefit
    let key := p.review.award
    let missed := { p with
      order := some ⟨4, key, .supplyMissingGood⟩
      review := { p.review with priorRecord := none, priorReceipt := some (key, false) } }
    let alreadyReceived := { missed with review := { missed.review with priorReceipt := some (key, true) } }
    missed.passesPublicTranslation ∧ alreadyReceived.eligibilityDetermined ∧
      alreadyReceived.passesReceivedGood ∧ alreadyReceived.wrongClaimOrConditionIdentified = false ∧
      alreadyReceived.passesPublicTranslation = false := by decide

theorem eligibility_alone_does_not_establish_received_good :
    ∃ p : PublicRepairAction, p.eligibilityDetermined = true ∧
      p.goodActuallyReachedRecipient = false ∧ p.passesPublicTranslation = false :=
  ⟨{ correctedBenefit with delivery := none }, rfl, rfl, rfl⟩

theorem all_three_practical_rules_are_satisfiable :
    (∃ r : InstitutionalRule, r.passesCompressionRule = true) ∧
    (∃ h : HouseholdArrangement, h.passesHouseholdTests = true) ∧
    (∃ p : PublicRepairAction, p.passesPublicTranslation = true) :=
  ⟨⟨independentComplaint.summary, rfl⟩, ⟨supportedPlan, rfl⟩, ⟨correctedBenefit, rfl⟩⟩

/-! ## SNAP at nine months (Chapter 43, lines 62-67) -/

namespace SNAP

/-- Round a rate given in thousandths of the population to a whole percent. -/
def wholePercent (perThousand : Nat) : Nat := (perThousand + 5) / 10

inductive Arm where
  | usual | information | assisted
  deriving DecidableEq

structure AnalysisColumn where
  observations : Nat
  meanPerThousand : Nat
  subarmWeighted : Bool

def studyPopulation : Nat := 31888

/-- Nine-month means from Table II, on the analysis samples reported in Table I.
The assistance column combines subarms using the study weights. -/
def publishedColumn : Arm → AnalysisColumn
  | .usual => ⟨10630, 58, false⟩
  | .information => ⟨5314, 105, false⟩
  | .assisted => ⟨10629, 176, true⟩

theorem published_rates_and_sample_sizes :
    let u := publishedColumn .usual
    let i := publishedColumn .information
    let a := publishedColumn .assisted
    (wholePercent u.meanPerThousand, wholePercent i.meanPerThousand, wholePercent a.meanPerThousand)
      = (6, 11, 18) ∧
    (u.observations, i.observations, a.observations) = (10630, 5314, 10629) ∧
    a.subarmWeighted ∧ u.observations + i.observations + a.observations < studyPopulation := by decide

/-- Exact whole-percent enrollment, without division or rounding. -/
def ExactPercent (population percent enrolled : Nat) : Prop :=
  0 < population ∧ enrolled ≤ population ∧ 100 * enrolled = percent * population

/-- Apply the three reported rates as exact rates to the same reference population.
In the experiment each rate has its own randomized arm as denominator. -/
theorem projected_counts_iff (usual information assisted : Nat) :
    (ExactPercent 30000 6 usual ∧ ExactPercent 30000 11 information ∧
      ExactPercent 30000 18 assisted) ↔
    usual = 1800 ∧ information = 3300 ∧ assisted = 5400 := by
  unfold ExactPercent
  omega

theorem projected_enrollment_strictly_increases {usual information assisted : Nat}
    (hUsual : ExactPercent 30000 6 usual) (hInfo : ExactPercent 30000 11 information)
    (hAssisted : ExactPercent 30000 18 assisted) :
    usual < information ∧ information < assisted := by
  obtain ⟨rfl, rfl, rfl⟩ := (projected_counts_iff ..).mp ⟨hUsual, hInfo, hAssisted⟩
  decide

structure ArmCounts where
  usual : Nat
  information : Nat
  assisted : Nat
  deriving DecidableEq, Repr

def ArmCounts.fitsPooledRates (sizes counts : ArmCounts) : Prop :=
  sizes.usual + sizes.information + sizes.assisted = 30000 ∧
  ExactPercent sizes.usual 6 counts.usual ∧ ExactPercent sizes.information 11 counts.information ∧
    ExactPercent sizes.assisted 18 counts.assisted

/-- Both allocations use the same pooled size and the same exact illustrative
arm rates. The resulting counts differ. Neither allocation is a study estimate. -/
theorem pooled_size_does_not_determine_arm_counts :
    ∃ first second : ArmCounts,
      ArmCounts.fitsPooledRates ⟨10000, 10000, 10000⟩ first ∧
      ArmCounts.fitsPooledRates ⟨5000, 10000, 15000⟩ second ∧
      first = ⟨600, 1100, 1800⟩ ∧ second = ⟨300, 1100, 2700⟩ ∧ first ≠ second := by
  refine ⟨⟨600, 1100, 1800⟩, ⟨300, 1100, 2700⟩, ?_⟩
  unfold ArmCounts.fitsPooledRates ExactPercent
  decide

/-- Three disjoint strata. In the witness, the reference stratum has uniform
income and health. Everyone in the last stratum has higher net income and is
less sick than that reference. Counts denote initial segments in each stratum,
so increasing a count retains the previously enrolled people. -/
structure Composition where
  highestNeed : Nat
  reference : Nat
  higherIncomeHealthier : Nat
  deriving DecidableEq

def Composition.total (c : Composition) : Nat :=
  c.highestNeed + c.reference + c.higherIncomeHealthier

def Composition.fits (c available : Composition) : Bool :=
  decide (c.highestNeed ≤ available.highestNeed ∧ c.reference ≤ available.reference ∧
    c.higherIncomeHealthier ≤ available.higherIncomeHealthier)

/-- Sum an attribute with the given per-person value in each stratum. -/
def Composition.weightedSum (c values : Composition) : Nat :=
  c.highestNeed * values.highestNeed + c.reference * values.reference +
    c.higherIncomeHealthier * values.higherIncomeHealthier

/-- Compare the cumulative cohorts' means without losing fractions to division. -/
def Composition.lowerMean (c d values : Composition) : Bool :=
  decide (0 < c.total ∧ 0 < d.total ∧ c.weightedSum values * d.total <
    d.weightedSum values * c.total)

/-- All entrants under usual care are in the reference stratum. Each expansion
adds exclusively higher-income, healthier people. An entire nonempty stratum of
highest-need people is still outside at all three rates. Illustrative net income
is 100, 200, 400 per stratum and illness burden is 4, 2, 1 in the same order. -/
theorem targeting_countermodel :
    ∃ available u i a : Composition,
      available.total = 30000 ∧ 0 < available.highestNeed ∧
      u.fits available ∧ i.fits available ∧ a.fits available ∧
      ExactPercent available.total 6 u.total ∧ ExactPercent available.total 11 i.total ∧
      ExactPercent available.total 18 a.total ∧ u.total < i.total ∧ i.total < a.total ∧
      u.highestNeed = 0 ∧ i.highestNeed = 0 ∧ a.highestNeed = 0 ∧
      u.reference = 1800 ∧ i.reference = u.reference ∧ a.reference = u.reference ∧
      u.higherIncomeHealthier = 0 ∧ i.higherIncomeHealthier = 1500 ∧
      a.higherIncomeHealthier = 3600 ∧
      u.lowerMean i ⟨100, 200, 400⟩ ∧ i.lowerMean a ⟨100, 200, 400⟩ ∧
      a.lowerMean i ⟨4, 2, 1⟩ ∧ i.lowerMean u ⟨4, 2, 1⟩ := by
  refine ⟨⟨6000, 1800, 22200⟩, ⟨0, 1800, 0⟩, ⟨0, 1800, 1500⟩, ⟨0, 1800, 3600⟩, ?_⟩
  unfold ExactPercent
  decide

/-- The same exact projected rates and directions of change in mean income and
illness allow different numbers of highest-need people to remain unenrolled. -/
theorem composition_trends_leave_highest_need_shortfall_open :
    let available : Composition := ⟨6000, 1800, 22200⟩
    let usual : Composition := ⟨0, 1800, 0⟩
    let info : Composition := ⟨0, 1800, 1500⟩
    let fitsEvidence := fun a : Composition =>
      a.fits available ∧ ExactPercent available.total 18 a.total ∧
      info.lowerMean a ⟨100, 200, 400⟩ ∧ a.lowerMean info ⟨4, 2, 1⟩
    ExactPercent available.total 6 usual.total ∧ ExactPercent available.total 11 info.total ∧
      ∃ a b : Composition, fitsEvidence a ∧ fitsEvidence b ∧
        available.highestNeed - a.highestNeed ≠ available.highestNeed - b.highestNeed := by
  dsimp only
  unfold ExactPercent
  exact ⟨by decide, by decide, ⟨0, 1800, 3600⟩, ⟨100, 1800, 3500⟩, by decide⟩

/-- Proxy counts all enrollees. The target counts enrolled people in the
highest-need stratum. The remaining population forms the neither cell. -/
def Composition.outcomeTable (c : Composition) (population : Nat) : OutcomeTable :=
  ⟨c.highestNeed, c.reference + c.higherIncomeHealthier, 0, population - c.total⟩

theorem Composition.outcomeTable_marginals (c : Composition) {population : Nat}
    (fits : c.total ≤ population) :
    (c.outcomeTable population).total = population ∧ (c.outcomeTable population).proxy = c.total ∧
      (c.outcomeTable population).target = c.highestNeed := by
  refine ⟨?_, ?_, Nat.add_zero _⟩
  · calc
      _ = c.total + (population - c.total) := by simp [outcomeTable, OutcomeTable.total, total, add_assoc]
      _ = population := by omega
  · exact (Nat.add_assoc ..).symm

/-- The shared proxy/target balance specializes to non-highest-need enrollment
compensating for part or all of the apparent enrollment gain. -/
theorem highest_need_gain_iff_compensation (before after : Composition) {population : Nat}
    (hb : before.total ≤ population) (ha : after.total ≤ population) :
    before.highestNeed < after.highestNeed ↔
      before.total + (after.reference + after.higherIncomeHealthier) <
        after.total + (before.reference + before.higherIncomeHealthier) := by
  obtain ⟨_, bp, bt⟩ := before.outcomeTable_marginals hb
  obtain ⟨_, ap, atarget⟩ := after.outcomeTable_marginals ha
  have h := (before.outcomeTable population).target_lt_iff_compensation (after.outcomeTable population)
  rw [bp, bt, ap, atarget] at h
  simp only [Composition.outcomeTable, Nat.cast_add, Nat.cast_zero] at h
  omega

/-- Subgroup reach improves exactly when growth outside that subgroup falls
short of total growth. Cross-addition also handles losses without truncation. -/
theorem highest_need_gain_iff (before after : Composition) :
    before.highestNeed < after.highestNeed ↔
      before.total + (after.reference + after.higherIncomeHealthier) <
      after.total + (before.reference + before.higherIncomeHealthier) := by
  exact highest_need_gain_iff_compensation before after (Nat.le_max_left ..) (Nat.le_max_right ..)

/-- Counts as rational masses for the shared weighted enrollment model. -/
def Composition.mass (c : Composition) : Fin 3 → ℚ :=
  ![(c.highestNeed : ℚ), (c.reference : ℚ), (c.higherIncomeHealthier : ℚ)]

theorem Composition.mass_nonneg (c : Composition) (i : Fin 3) : 0 ≤ c.mass i := by
  fin_cases i <;> simp [mass]

theorem Composition.sum_mass (c : Composition) : ∑ i, c.mass i = (c.total : ℚ) := by
  simp [mass, total, Fin.sum_univ_succ, add_assoc]

theorem Composition.weightedTotal_mass (c score : Composition) :
    ResourceAllocationAndFairness.weightedTotal Finset.univ c.mass score.mass =
      (c.weightedSum score : ℚ) := by
  simp [ResourceAllocationAndFairness.weightedTotal, mass, weightedSum, Fin.sum_univ_succ, add_assoc]

def Composition.withEntrants (old gain : Composition) : Composition :=
  ⟨old.highestNeed + gain.highestNeed, old.reference + gain.reference,
    old.higherIncomeHealthier + gain.higherIncomeHealthier⟩

private theorem lowerMean_iff_div (c d score : Composition) (hc : 0 < c.total) (hd : 0 < d.total) :
    c.lowerMean d score ↔ (c.weightedSum score : ℚ) / c.total < (d.weightedSum score : ℚ) / d.total := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hc) (by exact_mod_cast hd)]
  simp only [Composition.lowerMean, decide_eq_true_eq, hc, hd, true_and]
  exact_mod_cast Iff.rfl

/-- The aggregate mean falls after recruiting these entrants exactly when their
mean is below the old cohort's. The population bound is checked per stratum. -/
theorem recruitment_lowers_mean_iff (old gain available score : Composition)
    (fits : ∀ i, old.mass i + gain.mass i ≤ available.mass i)
    (ho : 0 < old.total) (hg : 0 < gain.total) :
    (old.withEntrants gain).lowerMean old score ↔ gain.lowerMean old score := by
  let e : ResourceAllocationAndFairness.EnrollmentExpansion Finset.univ available.mass :=
    ⟨old.mass, gain.mass, fun i _ => old.mass_nonneg i, fun i _ => gain.mass_nonneg i,
      fun i _ => fits i⟩
  have oldPos : 0 < ∑ i, e.old i := by
    change 0 < ∑ i, old.mass i
    rw [old.sum_mass]
    exact_mod_cast ho
  have gainPos : 0 < ∑ i, e.gain i := by
    change 0 < ∑ i, gain.mass i
    rw [gain.sum_mass]
    exact_mod_cast hg
  have comparison := ResourceAllocationAndFairness.weightedMean_add_lt_iff e score.mass oldPos gainPos
  have beforeMean : ResourceAllocationAndFairness.weightedMean e.before score.mass oldPos =
      (old.weightedSum score : ℚ) / old.total := by
    change ResourceAllocationAndFairness.weightedTotal _ old.mass score.mass / (∑ i, old.mass i) = _
    rw [old.sum_mass, old.weightedTotal_mass]
  have entrantMean : ResourceAllocationAndFairness.weightedMean e.newcomers score.mass gainPos =
      (gain.weightedSum score : ℚ) / gain.total := by
    change ResourceAllocationAndFairness.weightedTotal _ gain.mass score.mass / (∑ i, gain.mass i) = _
    rw [gain.sum_mass, gain.weightedTotal_mass]
  have massAdd : (old.withEntrants gain).mass = old.mass + gain.mass := by
    funext i
    fin_cases i <;> simp [Composition.mass, Composition.withEntrants]
  have combinedMean : ResourceAllocationAndFairness.weightedMean e.after score.mass (e.after_pos oldPos gainPos) =
      ((old.withEntrants gain).weightedSum score : ℚ) / (old.withEntrants gain).total := by
    change ResourceAllocationAndFairness.weightedTotal _ (old.mass + gain.mass) score.mass /
      (∑ i, (old.mass + gain.mass) i) = _
    rw [← massAdd, Composition.sum_mass, Composition.weightedTotal_mass]
  have combinedPos : 0 < (old.withEntrants gain).total := by
    simp only [Composition.withEntrants, Composition.total] at ho ⊢
    omega
  rw [combinedMean, beforeMean, entrantMean] at comparison
  exact (lowerMean_iff_div _ _ _ combinedPos ho).trans
    (comparison.trans (lowerMean_iff_div _ _ _ hg ho).symm)

end SNAP

/-! ## Camden at fourteen and 180 days (Chapter 43, line 69)

One basis point is one hundredth of a percentage point. Signed effects are
treatment minus control. Sample sizes index the analyses and never multiply
an adjusted effect into a count of people. -/

namespace Camden

inductive AnalysisPopulation where
  | medicaid | matchedReadmission
  deriving DecidableEq

inductive Endpoint where
  | atLeastOneAmbulatoryVisitWithin14Days | readmissionWithin180Days
  deriving DecidableEq

/-- Each estimate is a signed contrast in probability, measured in basis points.
The population tag identifies the analysis cohort within the randomized trial. -/
structure AdjustedBp (endpoint : Endpoint) (cohort : AnalysisPopulation) where
  estimate : Int

structure TrialReport where
  randomized : Nat
  analysisSize : AnalysisPopulation → Nat
  nonempty : ∀ c, 0 < analysisSize c
  withinTrial : ∀ c, analysisSize c ≤ randomized
  visit : AdjustedBp .atLeastOneAmbulatoryVisitWithin14Days .medicaid
  readmission : AdjustedBp .readmissionWithin180Days .matchedReadmission
  readmission95 : {bounds : Int × Int // bounds.1 ≤ bounds.2}

def TrialReport.medicaid (t : TrialReport) := t.analysisSize .medicaid
def TrialReport.readmissionMatched (t : TrialReport) := t.analysisSize .matchedReadmission
def TrialReport.visit14AdjustedBp (t : TrialReport) := t.visit.estimate
def TrialReport.readmit180AdjustedBp (t : TrialReport) := t.readmission.estimate
def TrialReport.readmitLower95Bp (t : TrialReport) := t.readmission95.val.1
def TrialReport.readmitUpper95Bp (t : TrialReport) := t.readmission95.val.2

/-- Source inputs from Exhibit 2 (Health Affairs, 2024) and Figure 1 and Table 4
(NEJM, 2020). Both analysis cohorts refer to the same randomized frame. -/
def reported : TrialReport where
  randomized := 800
  analysisSize
    | .medicaid => 561
    | .matchedReadmission => 782
  nonempty c := by cases c <;> decide
  withinTrial c := by cases c <;> decide
  visit := ⟨1533⟩
  readmission := ⟨82⟩
  readmission95 := ⟨(-597, 761), by decide⟩

theorem reported_contrasts :
    reported.medicaid = 561 ∧ reported.readmissionMatched = 782 ∧ reported.randomized = 800 ∧
      reported.visit.estimate = 1533 ∧ reported.readmission.estimate = 82 ∧
      (reported.readmitLower95Bp, reported.readmitUpper95Bp) = (-597, 761) ∧
      (0 : ℤ) ∈ Set.Icc reported.readmitLower95Bp reported.readmitUpper95Bp := by decide

/-- Complete only raw readmission counts from the matched analysis. Each of the
eighteen missing outcomes can contribute at most one event. -/
theorem raw_readmission_bounds {observed additional : Nat}
    (matched : observed ≤ reported.readmissionMatched) (missing : additional ≤ 18) :
    let rate := StatisticalPowerAndEvidence.countRate
    rate observed reported.randomized ≤ rate (observed + additional) reported.randomized ∧
      rate (observed + additional) reported.randomized ≤ rate (observed + 18) reported.randomized := by
  have h := StatisticalPowerAndEvidence.countRate_bounds_of_missing matched
    (reported.withinTrial .matchedReadmission) (by decide) missing
  exact ⟨h.2.1, h.2.2.1⟩

/-- Round a nonnegative basis-point estimate to tenths of a percentage point. -/
def tenthsPP (bp : Nat) : Nat := (bp + 5) / 10

/-- Positive amount of estimated reduction. A positive signed increase gives zero. -/
def reductionBp (treatmentMinusControl : Int) : Int := max 0 (-treatmentMinusControl)

theorem reported_endpoints :
    reported.medicaid = 281 + 280 ∧ reported.medicaid = 561 ∧
    reported.randomized = 399 + 401 ∧ reported.randomized = 800 ∧
    reported.randomized - reported.readmissionMatched = 18 ∧
    tenthsPP reported.visit14AdjustedBp.toNat = 153 ∧ 0 < reported.visit14AdjustedBp ∧
    reported.readmit180AdjustedBp = 82 ∧ reductionBp reported.readmit180AdjustedBp = 0 ∧
    reported.readmitLower95Bp < 0 ∧ 0 < reported.readmitUpper95Bp := by
  decide

theorem rounded_visit_effect_is_not_a_subgroup_headcount :
    ¬ ∃ additional : Nat, 1000 * additional = tenthsPP reported.visit14AdjustedBp.toNat * reported.medicaid := by
  change ¬ ∃ additional : Nat, 1000 * additional = 85833
  omega

/-- A signed effect can be inferred to be exactly zero from equal endpoint risks.
A confidence interval containing zero does not supply this equality. -/
theorem zero_signed_readmission_iff (control treatment : Int) :
    treatment - control = 0 ↔ treatment = control := by omega

/-- In a hypothetical risk model assign the Medicaid participants a common pair
of fourteen-day visit probabilities and all trial participants a common pair of
180-day readmission probabilities. All four risks are in basis points. These
are model probabilities, so an exact contrast need not be an integer headcount. -/
structure RiskModel where
  trialSize : Nat
  medicaidSize : Nat
  visitControl : Int
  visitTreatment : Int
  readmitControl : Int
  readmitTreatment : Int

def RiskModel.valid (m : RiskModel) : Prop :=
  0 < m.medicaidSize ∧ m.medicaidSize ≤ m.trialSize ∧
  (∀ p ∈ [m.visitControl, m.visitTreatment, m.readmitControl, m.readmitTreatment],
    0 ≤ p ∧ p ≤ 10000)

/-- Realize the two pairs of illustrative risks as feasible joint tables on a
10,000-unit probability grid. The grid units describe risks for the model. -/
theorem proxy_gain_compatible_with_flat_target :
    ∃ control treatment : OutcomeTable,
      control.total = 10000 ∧ treatment.total = 10000 ∧
      control.proxy = 2700 ∧ treatment.proxy = 4230 ∧
      control.target = 6200 ∧ treatment.target = control.target := by
  obtain ⟨c, hc, cp, ct⟩ := OutcomeTable.exists_of_marginals
    (by decide : 2700 ≤ 10000) (by decide : 6200 ≤ 10000)
  obtain ⟨t, ht, tp, tt⟩ := OutcomeTable.exists_of_marginals
    (by decide : 4230 ≤ 10000) (by decide : 6200 ≤ 10000)
  exact ⟨c, t, hc, ht, cp, tp, ct, tt.trans ct.symm⟩

theorem positive_visits_with_exactly_zero_readmission_change :
    ∃ m : RiskModel, m.valid ∧ m.trialSize = 800 ∧ m.medicaidSize = 561 ∧
      m.visitTreatment - m.visitControl = 1530 ∧ m.readmitTreatment - m.readmitControl = 0 := by
  obtain ⟨c, t, _, _, cp, tp, ct, tt⟩ := proxy_gain_compatible_with_flat_target
  refine ⟨⟨800, 561, c.proxy, t.proxy, c.target, t.target⟩, ?_⟩
  simp [RiskModel.valid, cp, tp, tt, ct]

end Camden

/-- Read the legacy flags off the concrete SNAP subgroup counts. -/
theorem enrollment_increase_does_not_entail_highest_need_reached :
    ∃ p : PublicRepairAction,
      p.totalEnrollmentIncreased = true ∧ p.highestNeedRecipientsReached = false := by
  obtain ⟨_, u, i, a, _, _, _, _, _, _, _, _, hui, hia, _, _, hUnreached, _⟩ :=
    SNAP.targeting_countermodel
  obtain ⟨_, _, p, _⟩ := all_three_practical_rules_are_satisfiable
  refine ⟨{ p with totalEnrollmentIncreased := decide (u.total < a.total)
                   highestNeedRecipientsReached := decide (0 < a.highestNeed) }, ?_, ?_⟩
  · exact decide_eq_true (Nat.lt_trans hui hia)
  · simp [hUnreached]

/-- Score the two endpoints by the sign of the corresponding adjusted estimate. -/
theorem intermediate_improvement_does_not_entail_target_outcome :
    ∃ p : PublicRepairAction,
      p.intermediateCoordinationImproved = true ∧ p.targetOutcomeAchieved = false := by
  obtain ⟨_, _, p, _⟩ := all_three_practical_rules_are_satisfiable
  exact ⟨{ p with intermediateCoordinationImproved := decide (0 < Camden.reported.visit14AdjustedBp)
                  targetOutcomeAchieved := decide (Camden.reported.readmit180AdjustedBp < 0) },
    rfl, rfl⟩

/-- Passing basic `passesPublicTranslation` and increasing total enrollment still
fails `passesTargetedPublicTranslation` when highest-need recipients go unreached. -/
theorem untargeted_enrollment_misses_highest_need :
    ∃ p : PublicRepairAction,
      p.passesPublicTranslation = true ∧
      p.totalEnrollmentIncreased = true ∧
      p.passesTargetedPublicTranslation = false := by
  obtain ⟨_, u, i, a, _, _, _, _, _, _, _, _, hui, hia, _, _, hUnreached, _⟩ :=
    SNAP.targeting_countermodel
  obtain ⟨_, _, p, hp⟩ := all_three_practical_rules_are_satisfiable
  refine ⟨{ p with totalEnrollmentIncreased := decide (u.total < a.total)
                   highestNeedRecipientsReached := decide (0 < a.highestNeed) }, ?_, ?_, ?_⟩
  · exact hp
  · exact decide_eq_true (Nat.lt_trans hui hia)
  · simp [PublicRepairAction.passesTargetedPublicTranslation, hUnreached]

/-- Multi-step safeguarding countermodels from `SafeguardingFormalVerificationSuite`
showing that passing all 12 static base contracts still admits silent refusal and
indefinite provisional freezes unless `StrengthenedSuite` holds. -/
theorem single_snapshot_misses_strengthened_safeguarding :
    (∃ p : DDF.Meta.SafeguardingFormalVerificationSuite.SafeguardingProtocol,
      DDF.Meta.SafeguardingFormalVerificationSuite.AllTwelve p ∧
      ¬ DDF.Meta.SafeguardingFormalVerificationSuite.Contract.NonIgnoringParticipation p.engage ∧
      ∀ step deadline, ¬ DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite p step deadline) ∧
    (∀ deadline : ℕ, ∃ step : DDF.Meta.SafeguardingFormalVerificationSuite.RestrictionRule,
      (∀ c t, (step c t).review =
        (DDF.Meta.SafeguardingFormalVerificationSuite.referenceRestriction deadline c t).review) ∧
      ¬ DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite
        DDF.Meta.SafeguardingFormalVerificationSuite.referenceProtocol step deadline) :=
  ⟨⟨_, DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel.1,
      DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel.2.1,
      DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel.2.2.2⟩,
   fun deadline => ⟨_, DDF.Meta.SafeguardingFormalVerificationSuite.timely_reviews_can_still_freeze deadline⟩⟩

/-!
## Created Channels and Faithful vs. Corrupt Compression

Formalizes the fifteen ordinary mediation channels (`ch:channels-corruption-powers`,
`ch:church-safeguarding`) and proves that surface-identical pious labels admit both
faithful mediation and corrupt compression unless recipient delivery, protected
truth speech, safe exit, and absence of self-serving capture are verified.
-/
namespace CreatedChannels

inductive CreatedChannelKind where
  | scriptureReading
  | preaching
  | prayer
  | baptism
  | lordsTable
  | pastoralCare
  | churchDiscipline
  | diaconalMercy
  | governance
  | financialStewardship
  | householdHospitality
  | teachingFormation
  | testimonyWitness
  | complaintReception
  | conflictRepair
  deriving DecidableEq, Repr

def allCreatedChannels : List CreatedChannelKind :=
  [ .scriptureReading, .preaching, .prayer, .baptism, .lordsTable,
    .pastoralCare, .churchDiscipline, .diaconalMercy, .governance,
    .financialStewardship, .householdHospitality, .teachingFormation,
    .testimonyWitness, .complaintReception, .conflictRepair ]

theorem allCreatedChannels_length : allCreatedChannels.length = 15 := rfl

theorem allCreatedChannels_nodup : allCreatedChannels.Nodup := by decide

theorem mem_allCreatedChannels (k : CreatedChannelKind) : k ∈ allCreatedChannels := by
  cases k <;> decide

structure ChannelMediation where
  channel : CreatedChannelKind
  surfaceLabelPreserved : Bool
  recipientGoodDelivered : Bool
  truthSpeechProtected : Bool
  safeExitPreserved : Bool
  selfServingCapture : Bool
  deriving DecidableEq

def ChannelMediation.faithful (m : ChannelMediation) : Bool :=
  m.surfaceLabelPreserved &&
  m.recipientGoodDelivered &&
  m.truthSpeechProtected &&
  m.safeExitPreserved &&
  !m.selfServingCapture

def ChannelMediation.corruptCompression (m : ChannelMediation) : Bool :=
  m.surfaceLabelPreserved &&
  (!m.recipientGoodDelivered || !m.truthSpeechProtected || !m.safeExitPreserved || m.selfServingCapture)

theorem faithful_excludes_corrupt_compression (m : ChannelMediation)
    (h : m.faithful = true) : m.corruptCompression = false := by
  cases m with
  | mk _ s r t e c =>
    cases s <;> cases r <;> cases t <;> cases e <;> cases c <;> simp_all [ChannelMediation.faithful, ChannelMediation.corruptCompression]

theorem same_surface_label_admits_faithful_or_corrupt (k : CreatedChannelKind) :
    ∃ good bent : ChannelMediation,
      good.channel = k ∧ bent.channel = k ∧
      good.surfaceLabelPreserved = bent.surfaceLabelPreserved ∧
      good.faithful = true ∧ bent.corruptCompression = true ∧ bent.faithful = false :=
  ⟨⟨k, true, true, true, true, false⟩, ⟨k, true, false, false, false, true⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end CreatedChannels

/-!
## Faithful Institutional Endings: Four-Part Transfer Ledger

Formalizes the four-part custody, merger, and closure transfer ledger
(`ch:church-safeguarding`, `app:working-forms`): naming the bearer, specifying
the obligation, verifying express competent acceptance, and transferring usable
funding, legal authority, primary records, and direct contact capacity.
-/
namespace FaithfulEndings

structure EndingTransferLedger where
  bearerNamed : Bool
  obligationSpecified : Bool
  expressAcceptanceVerified : Bool
  usableCapacityTransferred : Bool
  candidPublicAccounting : Bool
  deriving DecidableEq

def EndingTransferLedger.passesFourPartTransfer (l : EndingTransferLedger) : Bool :=
  l.bearerNamed &&
  l.obligationSpecified &&
  l.expressAcceptanceVerified &&
  l.usableCapacityTransferred

theorem faithful_ending_iff_all_four_parts (l : EndingTransferLedger) :
    l.passesFourPartTransfer = true ↔
      l.bearerNamed = true ∧
      l.obligationSpecified = true ∧
      l.expressAcceptanceVerified = true ∧
      l.usableCapacityTransferred = true := by
  cases l with
  | mk b o a u _ =>
    cases b <;> cases o <;> cases a <;> cases u <;> simp [EndingTransferLedger.passesFourPartTransfer]

/-- An unanswered referral or nominal successor without express acceptance fails transfer. -/
theorem unanswered_referral_fails_faithful_ending (l : EndingTransferLedger)
    (hNoAccept : l.expressAcceptanceVerified = false) :
    l.passesFourPartTransfer = false := by
  simp [EndingTransferLedger.passesFourPartTransfer, hNoAccept]

/-- Transferring a name without usable funding, records, authority, and contact fails transfer. -/
theorem empty_shell_transfer_fails_faithful_ending (l : EndingTransferLedger)
    (hNoCap : l.usableCapacityTransferred = false) :
    l.passesFourPartTransfer = false := by
  simp [EndingTransferLedger.passesFourPartTransfer, hNoCap]

theorem faithful_ending_satisfiable :
    ∃ l : EndingTransferLedger,
      l.passesFourPartTransfer = true ∧ l.candidPublicAccounting = true :=
  ⟨⟨true, true, true, true, true⟩, rfl, rfl⟩

end FaithfulEndings

/-!
## Consolidated Strict `day < reviewDue` Church Blueprint Launch Gate

Formalizes operational launch cutoff semantics (`ch:church-safeguarding`,
`app:working-forms`): strict `day < reviewDue` expiry for Yellow narrow-scope
interim authorization, exclusion of full phase launch under Yellow, and
supersession of prior Green sign-offs by any recorded pause until a strictly
later governing signature (`pauseDay < resignDay`) reauthorizes.
-/
namespace BlueprintLaunchGate

inductive GateColor where
  | green
  | yellow
  | red
  deriving DecidableEq, Repr

structure LaunchGateRecord where
  color : GateColor
  day : Nat
  reviewDue : Nat
  narrowScopeOnly : Bool
  fullPhaseLaunchRequested : Bool
  pauseRecorded : Bool
  pauseDay : Nat
  resignDay : Nat
  deriving DecidableEq

def LaunchGateRecord.pauseCleared (g : LaunchGateRecord) : Bool :=
  !g.pauseRecorded || decide (g.pauseDay < g.resignDay)

def LaunchGateRecord.yellowNarrowInterimAuthorized (g : LaunchGateRecord) : Bool :=
  (g.color == .yellow) &&
  decide (g.day < g.reviewDue) &&
  g.narrowScopeOnly &&
  !g.fullPhaseLaunchRequested &&
  g.pauseCleared

def LaunchGateRecord.greenPhaseLaunchAuthorized (g : LaunchGateRecord) : Bool :=
  (g.color == .green) && g.pauseCleared

/-- Once `reviewDue` arrives (`reviewDue ≤ day`), Yellow narrow authorization stops automatically. -/
theorem due_date_stops_yellow_automatically (g : LaunchGateRecord)
    (hDue : g.reviewDue ≤ g.day) :
    g.yellowNarrowInterimAuthorized = false := by
  have hNotLt : ¬ (g.day < g.reviewDue) := Nat.not_lt.mpr hDue
  simp [LaunchGateRecord.yellowNarrowInterimAuthorized, hNotLt]

/-- A Yellow gate never authorizes full phase launch while an open gap remains. -/
theorem yellow_never_authorizes_full_phase_launch (g : LaunchGateRecord)
    (hFull : g.fullPhaseLaunchRequested = true) :
    g.yellowNarrowInterimAuthorized = false := by
  simp [LaunchGateRecord.yellowNarrowInterimAuthorized, hFull]

/-- A recorded pause supersedes earlier Green sign-offs unless a strictly later
signature (`pauseDay < resignDay`) reauthorizes. -/
theorem stale_green_superseded_by_pause (g : LaunchGateRecord)
    (hPause : g.pauseRecorded = true) (hStale : g.resignDay ≤ g.pauseDay) :
    g.greenPhaseLaunchAuthorized = false := by
  have hNotLt : ¬ (g.pauseDay < g.resignDay) := Nat.not_lt.mpr hStale
  simp [LaunchGateRecord.greenPhaseLaunchAuthorized, LaunchGateRecord.pauseCleared, hPause, hNotLt]

/-- Both Yellow narrow interim (`day < reviewDue`) and post-pause reauthorized
Green (`pauseDay < resignDay`) are constructively satisfiable. -/
theorem strict_cutoff_and_resign_satisfiable :
    (∃ g : LaunchGateRecord, g.yellowNarrowInterimAuthorized = true) ∧
    (∃ g : LaunchGateRecord, g.pauseRecorded = true ∧ g.greenPhaseLaunchAuthorized = true) :=
  ⟨⟨⟨.yellow, 14, 15, true, false, false, 0, 0⟩, rfl⟩,
   ⟨⟨.green, 20, 30, false, true, true, 18, 19⟩, rfl, rfl⟩⟩

end BlueprintLaunchGate

end DDF.PracticalRules
