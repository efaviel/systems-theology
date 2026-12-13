import DDF.PracticalRules
import DDF.TwelveLives
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Reality.DisputeResolutionEngine
import Mathlib

/-! Countermodels for the executable rules. A coordinate records satisfaction:
unsafe demands and penalties have negative polarity. Typed evidence is varied
in the case file itself before calling the production verdict. -/

namespace DDF.FormalTests.CountermodelZooPracticalRules

open DDF.PracticalRules

/-- Every checklist answer is read from the case. Separate realization of every
answer vector rules out hidden implications between the chosen coordinates. -/
structure Audit (Case Clause : Type) where
  answer : Case → Clause → Bool
  verdict : Case → Bool
  accepted : ∀ r, verdict r = true ↔ ∀ i, answer r i = true
  realize : (Clause → Bool) → Case
  readback : ∀ v i, answer (realize v) i = v i

namespace Audit

variable {C I : Type} [DecidableEq I] (a : Audit C I)

def withDefects (s : Finset I) : C := a.realize fun i => decide (i ∉ s)

/-- Even when defects coincide in one case, reading the file recovers their
exact finite set. In particular, no successful test can mask another defect. -/
theorem exact_omissions (s : Finset I) :
    (∀ i, a.answer (a.withDefects s) i = false ↔ i ∈ s) ∧
      (a.verdict (a.withDefects s) = true ↔ s = ∅) := by
  simp only [withDefects, a.readback, decide_eq_false_iff_not, not_not, a.accepted, decide_eq_true_eq]
  simp [Finset.eq_empty_iff_forall_notMem]

/-- At Hamming distance one from the passing case, the verdict reverses and
every other coordinate still passes. The certificate names the changed field. -/
theorem single_defect (i : I) :
    a.verdict (a.withDefects ∅) = true ∧ a.verdict (a.withDefects {i}) = false ∧
      ∀ j, a.answer (a.withDefects {i}) j = decide (j ≠ i) := by
  refine ⟨(a.exact_omissions ∅).2.mpr rfl, Bool.eq_false_iff.mpr ?_, ?_⟩
  · exact fun pass => Finset.singleton_nonempty i |>.ne_empty ((a.exact_omissions {i}).2.mp pass)
  · intro j
    simp [withDefects, a.readback]

/-- An observer who omits even one question cannot reproduce the verdict on
all cases, regardless of how the remaining answers are combined. -/
theorem no_classifier_after_deletion (i : I) :
    ¬ ∃ classify : ((j : {j : I // j ≠ i}) → Bool) → Bool,
      ∀ c, classify (fun j => a.answer c j.val) = a.verdict c := by
  rintro ⟨classify, correct⟩
  obtain ⟨pass, fail, other⟩ := a.single_defect i
  have agree : (fun j : {j : I // j ≠ i} => a.answer (a.withDefects ∅) j.val) =
      (fun j => a.answer (a.withDefects {i}) j.val) := by
    funext j
    simp [withDefects, a.readback, j.property]
  exact (by decide : true ≠ false) (pass.symm.trans ((correct _).symm.trans
    ((congrArg classify agree).trans ((correct _).trans fail))))


open MeasureTheory CategoryTheory in
/-- For any prevalence of a single defect, the visible report has one point
mass after deleting its coordinate. The verdict retains the entire input law. -/
theorem deleted_question_hides_prevalence (i : I) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let trial : Bool ⟶ C := TypeCat.ofHom fun pass => if pass then a.withDefects ∅ else a.withDefects {i}
    let view : C ⟶ ({j : I // j ≠ i} → Bool) := TypeCat.ofHom fun c j => a.answer c j.val
    μ.map (fun b => (trial ≫ view) b) = Measure.dirac (fun _ => true) ∧
      μ.map (fun b => (trial ≫ TypeCat.ofHom a.verdict) b) = μ := by
  dsimp only
  have constant : (fun (b : Bool) (j : {j : I // j ≠ i}) =>
      a.answer (if b then a.withDefects ∅ else a.withDefects {i}) j.val) = fun _ _ => true := by
    funext b j
    cases b <;> simp [withDefects, a.readback, j.property]
  have outcome : (fun b : Bool => a.verdict (if b then a.withDefects ∅ else a.withDefects {i})) = id := by
    funext b
    cases b
    · exact (a.single_defect i).2.1
    · exact (a.single_defect i).1
  constructor
  · change μ.map (fun (b : Bool) (j : {j : I // j ≠ i}) =>
      a.answer (if b then a.withDefects ∅ else a.withDefects {i}) j.val) = _
    rw [constant, Measure.map_const, measure_univ, one_smul]
  · change μ.map (fun b : Bool => a.verdict (if b then a.withDefects ∅ else a.withDefects {i})) = μ
    rw [outcome, Measure.map_id]

private theorem single_defect_score_eq [Fintype I] {R : Type} (M : Matrix R I ℂ) (i : I)
    (row : R) (z : ℂ) :
    M.mulVec (fun j => if a.answer (a.withDefects {i}) j then 0 else z) row = M row i * z := by
  have profile : (fun j => if a.answer (a.withDefects {i}) j then 0 else z) = Pi.single i z := by
    funext j
    by_cases same : j = i <;> simp [(a.single_defect i).2.2, same, Ne.symm]
  rw [profile, Matrix.mulVec_single]
  rfl

/-- A nonzero entry in the defect column gives a measured row that
distinguishes every pair of distinct amplitudes. -/
theorem single_defect_amplitude_observable [Fintype I] {R : Type} (M : Matrix R I ℂ) (i : I)
    (visible : ∃ row, M row i ≠ 0) :
    ∃ row, Function.Injective (fun z : ℂ =>
      M.mulVec (fun j => if a.answer (a.withDefects {i}) j then 0 else z) row) := by
  obtain ⟨row, nonzero⟩ := visible
  refine ⟨row, fun x y same => mul_left_cancel₀ nonzero ?_⟩
  simpa only [a.single_defect_score_eq] using same

open scoped Topology in
/-- A linear score of the defect indicators responds to a single failure by
its corresponding matrix column. The same column gives the exact sensitivity
to amplitude and the limit along any stream of amplitudes approaching one. -/
theorem single_defect_response [Fintype I] {R T : Type} (M : Matrix R I ℂ) (i : I)
    (row : R) (l : Filter T) (amp : T → ℂ) (h : Filter.Tendsto amp l (𝓝 1)) :
    let score := fun z : ℂ => M.mulVec (fun j => if a.answer (a.withDefects {i}) j then 0 else z) row
    HasDerivAt score (M row i) 1 ∧ Filter.Tendsto (score ∘ amp) l (𝓝 (M row i)) := by
  dsimp only
  simp_rw [a.single_defect_score_eq]
  constructor
  · simpa using (hasDerivAt_id' (1 : ℂ)).const_mul (M row i)
  · change Filter.Tendsto (fun x => M row i * amp x) l (𝓝 (M row i))
    simpa only [mul_one] using (tendsto_const_nhds (x := M row i)).mul h

end Audit

inductive Compression where
  | good | condition | safeReconciliation | freeSubmission | voice
  | decision | budget | custody | access | record
  deriving DecidableEq

instance : Fintype Compression :=
  ⟨{.good, .condition, .safeReconciliation, .freeSubmission, .voice, .decision, .budget, .custody, .access, .record},
    by intro i; cases i <;> decide⟩

def Compression.read (r : InstitutionalRule) : Compression → Bool
  | .good => r.goodNamedAndBeneficiaryIdentified
  | .condition => r.originalConditionPreserved
  | .safeReconciliation => !r.demandsReconciliationWithoutSafety
  | .freeSubmission => !r.demandsSubmissionWithoutTruthFreedom
  | .voice => r.costBearerCanSpeakWithoutPenalty
  | .decision => r.decisionMakerIndependentOfAccused
  | .budget => r.budgetIndependentOfAccused
  | .custody => r.evidenceCustodyIndependentOfAccused
  | .access => r.reviewerHasEvidenceAccess
  | .record => r.recordPreservedForSuccessors

/-- The ten tests describe the whole raw record, including both vetoes. -/
def compressionFields : InstitutionalRule ≃ (Compression → Bool) where
  toFun := Compression.read
  invFun v := ⟨v .good, v .condition, !v .safeReconciliation, !v .freeSubmission,
    v .voice, v .decision, v .budget, v .custody, v .access, v .record⟩
  left_inv r := by cases r; simp [Compression.read]
  right_inv v := by funext i; cases i <;> simp [Compression.read]

def compressionAudit : Audit InstitutionalRule Compression where
  answer := Compression.read
  verdict := InstitutionalRule.passesCompressionRule
  accepted r := by
    simp only [InstitutionalRule.passesCompressionRule, InstitutionalRule.passesCondition,
      InstitutionalRule.passesAuthority, Bool.and_eq_true, and_assoc]
    constructor
    · rintro ⟨a, b, c, d, e, f, g, h, i, j⟩ k
      cases k <;> assumption
    · exact fun h => ⟨h .good, h .condition, h .safeReconciliation, h .freeSubmission,
        h .voice, h .decision, h .budget, h .custody, h .access, h .record⟩
  realize := compressionFields.symm
  readback v i := congrFun (compressionFields.apply_symm_apply v) i

/-! The complaint file feeding the compression rule has two optional identifiers
and 21 Boolean evidence fields. A beneficiary document can name a different
good, even when both identifiers are present. -/

inductive ComplaintField where
  | named | beneficiary | identified | requiredCondition | reconciliation | submission
  | costBearer | report | penalty | empowered | reviewer | reporting | housing
  | investigators | findings | appeal | budget | custody | access | claim | reasons
  | corrections | retrieval
  deriving DecidableEq

def complaintFile (v : ComplaintField → Bool) : ComplaintReview where
  namedGood := if v .named then some 3 else none
  beneficiaryAndGood := if v .beneficiary then some (7, 3) else none
  conditionIdentified := v .identified
  conditionStillRequired := v .requiredCondition
  demandsUnsafeReconciliationOrAccess := !v .reconciliation
  silencedSubmission := !v .submission
  costBearerIdentified := v .costBearer
  canReportCost := v .report
  penaltyForReporting := !v .penalty
  empoweredReviewer := v .empowered
  reviewerIndependent := v .reviewer
  reportingIndependent := v .reporting
  housingIndependent := v .housing
  investigatorsIndependent := v .investigators
  findingsIndependent := v .findings
  appealIndependent := v .appeal
  budgetIndependent := v .budget
  evidenceIndependent := v .custody
  reviewerHasEvidenceAccess := v .access
  claimKept := v .claim
  reasonsKept := v .reasons
  correctionsKept := v .corrections
  successorCanRetrieve := v .retrieval

theorem complaint_field_is_essential (i : ComplaintField) :
    (complaintFile (fun _ => true)).summary.passesCompressionRule = true ∧
      (complaintFile (fun j => decide (j ≠ i))).summary.passesCompressionRule = false := by
  cases i <;> decide

theorem mismatched_beneficiary_keeps_robust_review :
    let r := { complaintFile (fun _ => true) with beneficiaryAndGood := some (7, 4) }
    r.routes.Robust ∧ r.summary.passesCompressionRule = false := by
  exact ⟨(ComplaintReview.passesAuthority_iff_independent _).mp rfl, rfl⟩

inductive Household where
  | burden | fit | agreement | rest | protection
  deriving DecidableEq

instance : Fintype Household :=
  ⟨{.burden, .fit, .agreement, .rest, .protection},
    by intro i; cases i <;> decide⟩

def Household.read (p : CarePlan) : Household → Bool
  | .burden => p.burdenNamedAloud
  | .fit => p.fitsDayAndMeansWithExistingDuties
  | .agreement => p.passesAgreement
  | .rest => p.passesRest
  | .protection => p.canDisagreeSeekOutsideHelpAndLeaveDanger

def safeExits : MemberSafety :=
  let free : ExitCondition := ⟨true, false⟩
  ⟨free, free, free⟩

def participant : CareParticipant where
  duties := [⟨true, 1, 1⟩]
  existingTime := 1
  availableTime := 3
  existingCost := 1
  availableMeans := 2
  withinPhysicalCapacity := true
  safety := safeExits
  independentCheck := some ⟨0, true, safeExits⟩
  signedAt := some 1
  understandsPlan := true
  canReopen := true
  reservedRest := 1

/-- A third bearer separates present roster protection from the two signers'
free assent. All three have an actual assigned duty. -/
def householdFile (v : Household → Bool) : CarePlan where
  goodIntentions := true
  giver := { participant with reservedRest := if v .rest then 1 else 0 }
  receiver := participant
  otherMembers := [{ participant.toCareMember with
    duties := [⟨v .burden, 1, 1⟩]
    withinPhysicalCapacity := v .fit
    safety := { safeExits with outsideHelp := ⟨v .protection, false⟩ } }]
  deliberationAt := 1
  receiverNeedsCommSupport := true
  supportProvided := v .agreement
  wishesHeard := true
  wishesHonored := true

def householdAudit : Audit CarePlan Household where
  answer := Household.read
  verdict := CarePlan.passesHouseholdTests
  accepted p := by
    rw [household_tests_iff]
    constructor
    · rintro ⟨a, b, c, d, e⟩ i
      cases i <;> assumption
    · exact fun h => ⟨h .burden, h .fit, h .agreement, h .rest, h .protection⟩
  realize := householdFile
  readback v i := by
    cases i with
    | burden => cases h : v .burden <;> simp only [Household.read, householdFile, h] <;> rfl
    | fit => cases h : v .fit <;> simp only [Household.read, householdFile, h] <;> rfl
    | agreement => cases h : v .agreement <;> simp only [Household.read, householdFile, h] <;> rfl
    | rest => cases h : v .rest <;> simp only [Household.read, householdFile, h] <;> rfl
    | protection => cases h : v .protection <;> simp only [Household.read, householdFile, h] <;> rfl

def soundPlan := householdFile fun _ => true

/-- Purpose is recorded. The support requirement activates a conditional
obligation. Removing the requirement from a passing plan preserves its verdict. -/
theorem intentions_and_support_trigger (p : CarePlan) (intent : Bool) :
    ({ p with goodIntentions := intent }).passesHouseholdTests = p.passesHouseholdTests ∧
      (p.passesHouseholdTests → ({ p with receiverNeedsCommSupport := false }).passesHouseholdTests) := by
  refine ⟨rfl, fun pass => ?_⟩
  obtain ⟨burden, fit, agree, rest, protect⟩ := (household_tests_iff p).mp pass
  obtain ⟨g, r, _, reopen⟩ := p.agreement_iff.mp agree
  exact (household_tests_iff _).2 ⟨burden, fit,
    (CarePlan.agreement_iff _).2 ⟨g, r, by simp, reopen⟩, rest, protect⟩

theorem communication_field_changes_only_when_needed (need : Bool) :
    let p := { soundPlan with receiverNeedsCommSupport := need }
    p.passesHouseholdTests ∧
      ({ p with supportProvided := false }).passesHouseholdTests = !need ∧
      ({ p with wishesHeard := false }).passesHouseholdTests = !need ∧
      ({ p with wishesHonored := false }).passesHouseholdTests = !need := by
  cases need <;> decide

inductive ExitFault where | unavailable | reprisal
  deriving DecidableEq

def injureExit (e : HouseholdExit) (fault : ExitFault) : MemberSafety :=
  let broken : ExitCondition := match fault with
    | .unavailable => ⟨false, false⟩
    | .reprisal => ⟨true, true⟩
  match e with
  | .disagree => { safeExits with disagreement := broken }
  | .seekOutsideHelp => { safeExits with outsideHelp := broken }
  | .leaveDanger => { safeExits with departure := broken }

inductive MemberFault where
  | unnamed | dutyTime | dutyCost | existingTime | availableTime | existingCost | availableMeans
  | capacity | exit (e : HouseholdExit) (fault : ExitFault)

def MemberFault.apply (m : CareMember) : MemberFault → CareMember
  | .unnamed => { m with duties := [⟨false, 1, 1⟩] }
  | .dutyTime => { m with duties := [⟨true, 3, 1⟩] }
  | .dutyCost => { m with duties := [⟨true, 1, 2⟩] }
  | .existingTime => { m with existingTime := 3 }
  | .availableTime => { m with availableTime := 1 }
  | .existingCost => { m with existingCost := 2 }
  | .availableMeans => { m with availableMeans := 1 }
  | .capacity => { m with withinPhysicalCapacity := false }
  | .exit e fault => { m with safety := injureExit e fault }

inductive Bearer where | giver | receiver | other

def changeMember (p : CarePlan) (who : Bearer) (edit : CareMember → CareMember) : CarePlan :=
  match who with
  | .giver => { p with giver := { p.giver with toCareMember := edit p.giver.toCareMember } }
  | .receiver => { p with receiver := { p.receiver with toCareMember := edit p.receiver.toCareMember } }
  | .other => { p with otherMembers := p.otherMembers.map edit }

/-- Each source datum matters for each of the three bearers in the sample
plan. Disabling an exit and penalizing its use are separate edits. -/
theorem member_fault_fails_at_every_position (who : Bearer) (k : MemberFault) :
    soundPlan.passesHouseholdTests ∧
      (changeMember soundPlan who (fun m => k.apply m)).passesHouseholdTests = false := by
  cases who <;> cases k <;> first | decide | (rename_i e f; cases e <;> cases f <;> decide)

/-- In any passing plan, replacing one roster entry makes the verdict depend
exactly on that member's duties, resources and safety. Other entries stay fixed. -/
theorem edit_other_member_at_index (p : CarePlan) (pass : p.passesHouseholdTests)
    (i : Fin p.otherMembers.length) (edit : CareMember → CareMember) :
    let m := edit p.otherMembers[i]
    let q := { p with otherMembers := p.otherMembers.set i m }
    (q.passesHouseholdTests ↔ m.duties.all CareDuty.namedAloud ∧ m.fits ∧ m.safety.isProtected) ∧
      ∀ j : Fin p.otherMembers.length, j ≠ i → q.otherMembers[j.val]? = p.otherMembers[j.val]? := by
  intro m q
  have check (f : CareMember → Bool) (old : p.members.all f) :
      q.members.all f ↔ f m := by
    rw [List.all_eq_true] at old ⊢
    constructor
    · exact fun h => h m (.tail _ (.tail _ (List.mem_set i.isLt m)))
    · intro good x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact old _ p.participants_on_roster.1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact old _ p.participants_on_roster.2
      rcases List.mem_or_eq_of_mem_set hx with before | rfl
      · exact old _ (.tail _ (.tail _ before))
      · exact good
  obtain ⟨named, fits, agree, rest, safe⟩ := (household_tests_iff p).mp pass
  constructor
  · rw [household_tests_iff]
    exact ⟨fun ⟨n, f, _, _, s⟩ => ⟨(check _ named).mp n, (check _ fits).mp f, (check _ safe).mp s⟩,
      fun ⟨n, f, s⟩ => ⟨(check _ named).mpr n, (check _ fits).mpr f, agree, rest, (check _ safe).mpr s⟩⟩
  · exact fun _ different => List.getElem?_set_ne (fun h => different (Fin.ext h.symm))

inductive SignerFault where
  | noCheck | dependent | lateCheck | observedExit (e : HouseholdExit) (fault : ExitFault)
  | noSignature | earlySignature | misunderstands | cannotReopen | noRest | exceedsDay

def SignerFault.apply (m : CareParticipant) : SignerFault → CareParticipant
  | .noCheck => { m with independentCheck := none }
  | .dependent => { m with
      independentCheck := m.independentCheck.map fun c => { c with assessorIndependent := false } }
  | .lateCheck => { m with
      independentCheck := m.independentCheck.map fun c => { c with checkedAt := 1 } }
  | .observedExit e fault => { m with
      independentCheck := m.independentCheck.map fun c => { c with observed := injureExit e fault } }
  | .noSignature => { m with signedAt := none }
  | .earlySignature => { m with signedAt := some 0 }
  | .misunderstands => { m with understandsPlan := false }
  | .cannotReopen => { m with canReopen := false }
  | .noRest => { m with reservedRest := 0 }
  | .exceedsDay => { m with reservedRest := 2 }

theorem signer_fault_fails_on_either_side (giver : Bool) (k : SignerFault) :
    let p := if giver then { soundPlan with giver := k.apply participant }
             else { soundPlan with receiver := k.apply participant }
    soundPlan.passesHouseholdTests ∧ p.passesHouseholdTests = false := by
  cases giver <;> cases k <;> first | decide | (rename_i e f; cases e <;> cases f <;> decide)

theorem deliberation_must_follow_check_and_can_equal_signature (t : Nat) :
    ({ soundPlan with deliberationAt := t }).passesHouseholdTests = true ↔ t = 1 := by
  change (true && true && (((true && true && decide (0 < t) && decide (t ≤ 1) && true && true) &&
    (true && true && decide (0 < t) && decide (t ≤ 1) && true && true) && true && true)) &&
    true && true) = true ↔ _
  simp
  omega

inductive PublicQuestion where | wrong | authority | receipt | preservation
  deriving DecidableEq

instance : Fintype PublicQuestion :=
  ⟨{.wrong, .authority, .receipt, .preservation},
    by intro i; cases i <;> decide⟩

def PublicQuestion.read (p : PublicRepairAction) : PublicQuestion → Bool
  | .wrong => p.wrongClaimOrConditionIdentified
  | .authority => p.passesAuthorizedAction
  | .receipt => p.passesReceivedGood
  | .preservation => p.recordCorrectedAndConsultedLater

def award : Award := (7, 3)

/-- Each file has exactly one kind of evidence of the original wrong.
This makes each side of the prior-record/prior-receipt disjunction observable. -/
def benefitFile (remedy : BenefitRemedy) (v : PublicQuestion → Bool) : PublicRepairAction where
  review := {
    intendedRecipient := award.1, promisedGood := award.2
    determination := some (award, v .wrong), operativeRecord := some (award, true)
    priorRecord := if remedy = .correctDenial then some (award, false) else none
    priorReceipt := if remedy = .supplyMissingGood then some (award, false) else none }
  order := some ⟨4, award, remedy⟩
  competentOffice := some 4
  meansAllocated := v .authority
  usableRoute := v .receipt
  delivery := some award
  confirmedReceipt := some award
  maintained := v .preservation
  correctedAt := some 2
  reviewed := true
  laterRead := some ⟨(award, true), 2, 3⟩
  totalEnrollmentIncreased := true
  highestNeedRecipientsReached := true
  intermediateCoordinationImproved := true
  targetOutcomeAchieved := true

def publicAudit (remedy : BenefitRemedy) : Audit PublicRepairAction PublicQuestion where
  answer := PublicQuestion.read
  verdict := PublicRepairAction.passesPublicTranslation
  accepted p := by
    rw [public_translation_iff]
    constructor
    · rintro ⟨a, b, c, d⟩ i
      cases i <;> assumption
    · exact fun h => ⟨h .wrong, h .authority, h .receipt, h .preservation⟩
  realize := benefitFile remedy
  readback v i := by
    cases i <;> cases remedy <;> cases hw : v .wrong <;>
      simp [PublicQuestion.read, benefitFile, PublicRepairAction.wrongClaimOrConditionIdentified,
        BenefitReview.establishesWrong, BenefitReview.award, award, BenefitCorrection.passesAuthorizedAction,
        BenefitCorrection.addresses, BenefitCorrection.passesReceivedGood,
        BenefitCorrection.goodActuallyReachedRecipient, BenefitCorrection.recordCorrectedAndConsultedLater, hw]

/-- Arbitrary changes in the four population observations preserve both passing
and failing individual verdicts, for every possible documentary record. -/
theorem outcome_flags_invariant (p : PublicRepairAction) (a b c d : Bool) :
    ({ p with totalEnrollmentIncreased := a, highestNeedRecipientsReached := b,
              intermediateCoordinationImproved := c, targetOutcomeAchieved := d
     }).passesPublicTranslation = p.passesPublicTranslation := rfl

inductive DocumentFault where
  | recipient | good | noDetermination | adverseDetermination | noOperative | adverseOperative
  | wrongDeterminationAward | wrongOperativeAward | wrongHistoryAward
  | missingHistory | noOrder | issuingOffice | orderAward | wrongRemedy | noCompetentOffice
  | unfunded | unusable | undelivered | wrongDelivery | unconfirmed | wrongConfirmation
  | unmaintained | noCorrectionDate | wrongCorrectionDate | unreviewed | noLaterRead
  | staleAward | staleDecision | staleRevision | simultaneousRead

def damageFile (p : PublicRepairAction) (remedy : BenefitRemedy) : DocumentFault → PublicRepairAction
  | .recipient => { p with review := { p.review with intendedRecipient := 8 } }
  | .good => { p with review := { p.review with promisedGood := 4 } }
  | .noDetermination => { p with review := { p.review with determination := none } }
  | .adverseDetermination => { p with review := { p.review with determination := some (award, false) } }
  | .noOperative => { p with review := { p.review with operativeRecord := none } }
  | .adverseOperative => { p with review := { p.review with operativeRecord := some (award, false) } }
  | .wrongDeterminationAward => { p with review := { p.review with determination := some ((7, 4), true) } }
  | .wrongOperativeAward => { p with review := { p.review with operativeRecord := some ((7, 4), true) } }
  | .wrongHistoryAward => match remedy with
    | .correctDenial => { p with review := { p.review with priorRecord := some ((7, 4), false) } }
    | .supplyMissingGood => { p with review := { p.review with priorReceipt := some ((7, 4), false) } }
  | .missingHistory => match remedy with
    | .correctDenial => { p with review := { p.review with priorRecord := none } }
    | .supplyMissingGood => { p with review := { p.review with priorReceipt := none } }
  | .noOrder => { p with order := none }
  | .issuingOffice => { p with order := p.order.map fun o => { o with office := 5 } }
  | .orderAward => { p with order := p.order.map fun o => { o with award := (7, 4) } }
  | .wrongRemedy => { p with order := p.order.map fun o => { o with remedy := match remedy with
        | .correctDenial => .supplyMissingGood | .supplyMissingGood => .correctDenial } }
  | .noCompetentOffice => { p with competentOffice := none }
  | .unfunded => { p with meansAllocated := false }
  | .unusable => { p with usableRoute := false }
  | .undelivered => { p with delivery := none }
  | .wrongDelivery => { p with delivery := some (8, 3) }
  | .unconfirmed => { p with confirmedReceipt := none }
  | .wrongConfirmation => { p with confirmedReceipt := some (7, 4) }
  | .unmaintained => { p with maintained := false }
  | .noCorrectionDate => { p with correctedAt := none }
  | .wrongCorrectionDate => { p with correctedAt := some 1 }
  | .unreviewed => { p with reviewed := false }
  | .noLaterRead => { p with laterRead := none }
  | .staleAward => { p with laterRead := p.laterRead.map fun r => { r with record := ((7, 4), true) } }
  | .staleDecision => { p with laterRead := p.laterRead.map fun r => { r with record := (award, false) } }
  | .staleRevision => { p with laterRead := p.laterRead.map fun r => { r with revisionAt := 1 } }
  | .simultaneousRead => { p with laterRead := p.laterRead.map fun r => { r with consultedAt := 2 } }

theorem documentary_fault_defeats_either_remedy (r : BenefitRemedy) (k : DocumentFault) :
    let p := benefitFile r fun _ => true
    p.passesPublicTranslation ∧ (damageFile p r k).passesPublicTranslation = false := by
  cases r <;> cases k <;> decide

/-- Moving the fourth question's consultation date preserves the other three
answers. Strict lateness and its numerical boundary are tested for all dates. -/
theorem later_consultation_cutoff (t : Nat) :
    let p := benefitFile .correctDenial fun _ => true
    let q := { p with laterRead := some ⟨(award, true), 2, t⟩ }
    q.wrongClaimOrConditionIdentified ∧ q.passesAuthorizedAction ∧ q.passesReceivedGood ∧
      (q.passesPublicTranslation = true ↔ 2 < t) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (true && (true && decide (2 < t))) = true ↔ _
  simp

open DDF.Foundations.ResourceAllocationAndFairness (Pipeline)
open DDF.Reality.InstitutionsPowerAndAccountability (ProvisionPipeline)

/-- A finite cohort of fully funded claims can have *any* subset delivered.
Without confirmation every file fails, even when total delivery equals total
allocation. The monetary sums are measured in the production real pipeline. -/
theorem unconfirmed_cohort {ι : Type} [DecidableEq ι] (cohort served : Finset ι) :
    ∃ files : ι → PublicRepairAction,
      (∀ i, (files i).passesPublicTranslation = false) ∧
      (∀ i, (files i).provision.FullyReached award ↔ i ∈ served) ∧
      (∑ i ∈ cohort, (files i).provision.delivered award) = ((cohort ∩ served).card : ℝ) ∧
      ∀ i, (files i).confirmedReceipt = none ∧
        (files i).provision.entitled award = 1 ∧ (files i).provision.allocated award = 1 ∧
        (files i).provision.delivered award = (if i ∈ served then 1 else 0 : ℝ) ∧
        ({ files i with confirmedReceipt := some award }).passesPublicTranslation = decide (i ∈ served) := by
  let files (i : ι) := { benefitFile .correctDenial (fun _ => true) with
    delivery := if i ∈ served then some award else none, confirmedReceipt := none }
  have amount (i : ι) :
      (files i).provision.entitled award = 1 ∧
      (files i).provision.allocated award = 1 ∧
      (files i).provision.delivered award = (if i ∈ served then 1 else 0 : ℝ) := by
    by_cases h : i ∈ served <;>
      norm_num [files, benefitFile, BenefitCorrection.provision, ProvisionPipeline.entitled,
        ProvisionPipeline.allocated, ProvisionPipeline.delivered, Pipeline.capped, h]
  refine ⟨files, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ served <;> simp only [files, h, ite_true, ite_false] <;> decide
  · intro i
    rw [ProvisionPipeline.FullyReached, (amount i).1, (amount i).2.2]
    by_cases h : i ∈ served <;> simp [h]
  · simp_rw [(amount _).2.2]
    simp
  · intro i
    obtain ⟨entitled, allocated, delivered⟩ := amount i
    refine ⟨rfl, entitled, allocated, delivered, ?_⟩
    by_cases h : i ∈ served <;> simp only [files, h, ite_true, ite_false, decide_true, decide_false] <;> rfl


/-- The combined review passes precisely for the triple of empty defect sets.
The constructions allow any subsets, independently across all three rules. -/
theorem joint_practical_verdict (c : Finset Compression) (h : Finset Household)
    (p : Finset PublicQuestion) (r : BenefitRemedy) :
    ((compressionAudit.withDefects c).passesCompressionRule ∧
      (householdAudit.withDefects h).passesHouseholdTests ∧
      ((publicAudit r).withDefects p).passesPublicTranslation) ↔
        c = ∅ ∧ h = ∅ ∧ p = ∅ :=
  (compressionAudit.exact_omissions c).2.and
    ((householdAudit.exact_omissions h).2.and ((publicAudit r).exact_omissions p).2)

/-- Two exclusion orders take effect at the earlier date. Restoring only the
eligibility field recovers the full original record at every date, including
forgiveness, reconciliation, trust and access. -/
theorem repeated_exclusion (history : Nat → RepairRelations) (a b t : Nat) :
    RepairRelations.excludeFromOffice (RepairRelations.excludeFromOffice history a) b t =
      RepairRelations.excludeFromOffice history (min a b) t ∧
    { RepairRelations.excludeFromOffice history a t with officeEligible := (history t).officeEligible } =
      history t := by
  refine ⟨?_, rfl⟩
  by_cases ha : t < a <;> by_cases hb : t < b <;>
    simp [RepairRelations.excludeFromOffice, lt_min_iff, ha, hb]

/-- Holding the population observations and the rest of the case file fixed,
all four combinations of delivery and confirmation can be tested separately. -/
theorem population_observations_allow_independent_delivery_and_confirmation :
    ∃ (usual assisted : SNAP.Composition) (base : PublicRepairAction),
      usual.total < assisted.total ∧ assisted.highestNeed = 0 ∧
      base.totalEnrollmentIncreased = decide (usual.total < assisted.total) ∧
      base.highestNeedRecipientsReached = decide (0 < assisted.highestNeed) ∧
      base.intermediateCoordinationImproved = decide (0 < Camden.reported.visit14AdjustedBp) ∧
      base.targetOutcomeAchieved = decide (Camden.reported.readmit180AdjustedBp < 0) ∧
      ∀ delivered recorded : Bool,
        let p := { base with delivery := if delivered then some award else none
                             confirmedReceipt := if recorded then some award else none }
        p.goodActuallyReachedRecipient = delivered ∧ p.passesPublicTranslation = (delivered && recorded) := by
  obtain ⟨_, u, _, a, _, _, _, _, _, _, _, _, ui, ia, _, _, missed, _⟩ := SNAP.targeting_countermodel
  let base := { benefitFile .supplyMissingGood (fun _ => true) with
    totalEnrollmentIncreased := decide (u.total < a.total)
    highestNeedRecipientsReached := decide (0 < a.highestNeed)
    intermediateCoordinationImproved := decide (0 < Camden.reported.visit14AdjustedBp)
    targetOutcomeAchieved := decide (Camden.reported.readmit180AdjustedBp < 0) }
  refine ⟨u, a, base, ui.trans ia, missed, rfl, rfl, rfl, rfl, fun delivered recorded => ?_⟩
  cases delivered <;> cases recorded <;> exact ⟨rfl, rfl⟩

/-- For a delivered award the two files differ only in its confirmation.
The four population observations have the same values in both files. -/
theorem population_observations_leave_receipt_open :
    ∃ (usual assisted : SNAP.Composition) (files : Bool → PublicRepairAction),
      usual.total < assisted.total ∧ assisted.highestNeed = 0 ∧
      ∀ recorded, let p := files recorded
        p.totalEnrollmentIncreased = decide (usual.total < assisted.total) ∧
        p.highestNeedRecipientsReached = decide (0 < assisted.highestNeed) ∧
        p.intermediateCoordinationImproved = decide (0 < Camden.reported.visit14AdjustedBp) ∧
        p.targetOutcomeAchieved = decide (Camden.reported.readmit180AdjustedBp < 0) ∧
        p.goodActuallyReachedRecipient ∧ p.passesPublicTranslation = recorded ∧
        p.confirmedReceipt = (if recorded then some award else none) ∧
        p = { files true with confirmedReceipt := p.confirmedReceipt } := by
  obtain ⟨u, a, base, increased, missed, enrollment, need, visits, readmit, outcomes⟩ :=
    population_observations_allow_independent_delivery_and_confirmation
  let files (recorded : Bool) := { base with delivery := some award
                                             confirmedReceipt := if recorded then some award else none }
  refine ⟨u, a, files, increased, missed, fun recorded => ?_⟩
  exact ⟨enrollment, need, visits, readmit, (outcomes true recorded).1,
    (outcomes true recorded).2, rfl, rfl⟩

/-! Safeguarding edge cases, with the reporting mandate supplied as an input
to the policy. Withdrawal is a procedural event in a small incident ledger. -/

section Incident

/-- Standalone safeguarding severity indicators for single-incident countermodels. -/
inductive IncidentSign where
  | sexualAssault
  | ordinary
  deriving DecidableEq, Repr

/-- Standalone triage urgency tiers. -/
inductive TriageLevel where
  | red
  | green
  deriving DecidableEq, Repr

/-- Standalone safeguarding action tracks. -/
inductive IncidentAction where
  | protection
  | qualifiedSupport
  deriving DecidableEq, Repr

/-- Minimal standalone incident record tracking subject identifier and reported signs. -/
structure IncidentCase where
  subjectId : Nat
  signs : List IncidentSign
  deriving DecidableEq, Repr

def IncidentCase.level (c : IncidentCase) : TriageLevel :=
  if c.signs.contains .sexualAssault then .red else .green

def IncidentCase.deadline (c : IncidentCase) (_action : IncidentAction) : Option Nat :=
  match c.level with
  | .red => some 0
  | .green => none

def incidentCase (subjectId : Nat) (signs : List IncidentSign) : IncidentCase :=
  ⟨subjectId, signs⟩

/-- One incident can require immediate protection. Counting incidents alone
gives identical observations for a violent assault and an ordinary concern. -/
theorem single_assault_defeats_pattern_gate (s : Nat) :
    let assault := incidentCase s [.sexualAssault]
    [assault].length = 1 ∧ assault.level = .red ∧
      assault.deadline .protection = some 0 ∧ assault.deadline .qualifiedSupport = some 0 ∧
      ¬ ∃ classify : Nat → Option Nat, ∀ (prior : List IncidentCase) (current : IncidentCase),
        classify (current :: prior).length = current.deadline .protection := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨classify, correct⟩
  exact (by decide : some 0 ≠ (none : Option Nat))
    ((correct [] (incidentCase s [.sexualAssault])).symm.trans
      (correct [] (incidentCase s [.ordinary])))

structure ComplaintLedger where
  incidents : Finset Nat
  filed : Finset Nat
  withdrawn : Finset Nat

def ComplaintLedger.withdraw (l : ComplaintLedger) (i : Nat) : ComplaintLedger :=
  { l with withdrawn := l.withdrawn ∪ (l.filed ∩ {i}) }

def ComplaintLedger.file (l : ComplaintLedger) (i : Nat) : ComplaintLedger :=
  { l with filed := insert i l.filed }

theorem ComplaintLedger.filing_and_withdrawal_preserve_inclusion (l : ComplaintLedger) (i : Nat)
    (valid : l.withdrawn ⊆ l.filed) :
    (l.file i).withdrawn ⊆ (l.file i).filed ∧ (l.withdraw i).withdrawn ⊆ (l.withdraw i).filed :=
  ⟨valid.trans (Finset.subset_insert ..), Finset.union_subset valid Finset.inter_subset_left⟩

def ComplaintLedger.pending (l : ComplaintLedger) := l.filed \ l.withdrawn

/-- The same filed complaint and subsequent withdrawal are compatible with
either truth value. Withdrawal closes the pending case and preserves the event
history. No function of those two procedural records can recover occurrence. -/
theorem withdrawal_does_not_decide_truth (i : Nat) :
    (∀ events : Finset Nat, let l := (ComplaintLedger.mk events ∅ ∅).file i
      i ∈ l.pending ∧ (l.withdraw i).pending = ∅ ∧ (l.withdraw i).incidents = events) ∧
    ¬ ∃ classify : Finset Nat → Finset Nat → Bool, ∀ events : Finset Nat,
      let l := ((ComplaintLedger.mk events ∅ ∅).file i).withdraw i
      classify l.filed l.withdrawn = decide (i ∈ l.incidents) := by
  constructor
  · intro events
    simp [ComplaintLedger.pending, ComplaintLedger.file, ComplaintLedger.withdraw]
  · rintro ⟨classify, correct⟩
    have impossible := (correct {i}).symm.trans (correct ∅)
    simp [ComplaintLedger.file, ComplaintLedger.withdraw] at impossible

end Incident

section Safeguarding
open DDF.Reality.DisputeResolutionEngine.Safeguarding

/-- Consent as the sole authorization for forwarding cannot respect both a
designated mandatory transfer and the visitor's duty of confidentiality. -/
theorem consent_only_authorization_cannot_implement_mandate (s : Setting) (consent : Bool) :
    let p := replacement s
    let gated := { p with code := fun a act => match act with
      | .forwardDisclosure => if consent then .deliver else .holdForReview
      | .requestHelp => p.code a act }
    Core p ∧ ¬ Core gated ∧
      (¬consent → gated.releases (gated.code .designated .forwardDisclosure) = false ∧
        p.releases (p.code .designated .forwardDisclosure) = true) := by
  refine ⟨replacement_core s, fun core => authority_distinction_forced _ core rfl, ?_⟩
  cases consent <;> simp [replacement]

alias blanket_consent_cannot_implement_mandate := consent_only_authorization_cannot_implement_mandate

/-- A veto holds forwarding when consent is absent. Otherwise the existing
role-sensitive policy decides. Help requests use the original policy. -/
def consentVeto (p : Policy) (consent : Bool) : Policy :=
  { p with code := fun a act =>
      if !consent && act == .forwardDisclosure then .holdForReview else p.code a act }

theorem consent_veto_respects_mandate_iff (s : Setting) (consent : Bool) :
    let p := replacement s
    let gated := consentVeto p consent
    (Core gated ↔ consent = true) ∧
      (consent = false → gated.releases (gated.code .designated .forwardDisclosure) = false ∧
        p.releases (p.code .designated .forwardDisclosure) = true) := by
  cases consent
  · exact ⟨⟨fun h => h.authorizedTransfer _ h.designated, Bool.noConfusion⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨⟨fun _ => rfl, fun _ => replacement_core s⟩, Bool.noConfusion⟩

/-- Holding the handset, route and dispatch fixed, the desk phone's enable bit
decides delivery of urgent help for each actor. -/
theorem urgent_help_iff_desk_phone_enabled (s : Setting) (live : Bool) (a : Actor) :
    let p := replacement s
    let q := { p with after := { p.after with enabled := fun
      | .handset => p.after.enabled .handset
      | .deskPhone => live } }
    Delivered q a .urgentHelp ↔ live = true := by
  cases a <;> cases live <;> rfl

/-- Both actors retain emergency contact on the replacement device. Disabling
just that device breaks delivery with the route and dispatch test still intact. -/
theorem emergency_contact_survives_exactly_with_live_replacement (s : Setting) :
    let p := replacement s
    let loss := { p with after := { p.after with enabled := fun _ => false } }
    p.after.enabled .handset = false ∧ (∀ a, Delivered p a .urgentHelp) ∧
      loss.after.dispatch .deskPhone .urgentHelp = true ∧
      RemovesHelpChannel loss ∧ ¬ Core loss := by
  refine ⟨rfl, fun a => (replacement_continuity s).2.2 a _, rfl, ?_, ?_⟩
  · exact ⟨.visitor, .urgentHelp, trivial, rfl, Bool.noConfusion⟩
  · exact fun h => blanket_removal_refuted _ h (fun _ => rfl)

end Safeguarding

/-! Each of the twelve verdicts, and the shared encounter linking two of them,
can fail alone in an otherwise valid casebook under the same framework. -/

open DDF.TwelveLives
open DDF.Reality.HumanBecomingAndDevelopment (LifeStage)

inductive LifeClause where
  | child | convert | controlling | dementia | injuredOffender | seeker | profession
  | refusal | animal | institution | machine | neighbor | sharedEncounter
  deriving DecidableEq

def LifeClause.holds (f : Framework) (w : Casebook) : LifeClause → Prop
  | .child => w.child.Verdict f
  | .convert => w.convert.Verdict f
  | .controlling => w.controlling.Verdict
  | .dementia => w.dementia.Verdict f
  | .injuredOffender => w.injuredOffender.Verdict
  | .seeker => w.seeker.Verdict
  | .profession => w.profession.Verdict
  | .refusal => w.refusal.Verdict f
  | .animal => w.animal.Verdict
  | .institution => w.institution.Verdict f
  | .machine => w.machine.Verdict
  | .neighbor => w.neighbor.Verdict f
  | .sharedEncounter => w.refusal.encounter = w.seeker.otherAccess

theorem casebook_iff_all_clauses (f : Framework) (w : Casebook) :
    w.Holds f ↔ ∀ k : LifeClause, k.holds f w := by
  constructor
  · rintro ⟨a, b, c, d, e, g, h, i, j, l, m, n, link⟩ k
    cases k <;> assumption
  · exact fun h => ⟨h .child, h .convert, h .controlling, h .dementia, h .injuredOffender,
      h .seeker, h .profession, h .refusal, h .animal, h .institution, h .machine, h .neighbor,
      h .sharedEncounter⟩

def changeLife (w : Casebook) : LifeClause → Casebook
  | .child => { w with child := { w.child with mortalStage := fun _ => LifeStage.Adulthood } }
  | .convert => { w with convert := { w.convert with lifetimeQuota := 0 } }
  | .controlling => { w with controlling := { w.controlling with recipient :=
      { w.controlling.recipient with restitutionDue := w.controlling.judgment.injury.required + 1 } } }
  | .dementia => { w with dementia := { w.dementia with plan :=
      { w.dementia.plan with supportProvided := false } } }
  | .injuredOffender => { w with injuredOffender := { w.injuredOffender with later := w.injuredOffender.earlier } }
  | .seeker => { w with seeker := { w.seeker with formation := { w.seeker.formation with trustImpaired := false } } }
  | .profession => { w with profession := { w.profession with persistent := w.profession.returning } }
  | .refusal => { w with refusal := { w.refusal with comparison := w.refusal.history } }
  | .animal => { w with animal := { w.animal with relief := fun _ _ => 0 } }
  | .institution => { w with institution := { w.institution with meal := { w.institution.meal with portionsReceived := 0 } } }
  | .machine => { w with machine := { w.machine with sentientAlternative := w.machine.measured } }
  | .neighbor => { w with neighbor := { w.neighbor with observed := { w.neighbor.observed with received := 0 } } }
  | .sharedEncounter => { w with refusal := { w.refusal with encounter :=
      { w.refusal.encounter with openToGiver := ¬ w.refusal.encounter.openToGiver } } }

/-- The last edit keeps culpable refusal fixed, yet breaks identity of the two
encounters. Matching the two verdicts separately cannot establish that link. -/
private theorem changed_clause_fails (w : Casebook) (f : Framework) (h : w.Holds f) (k : LifeClause) :
    ¬ k.holds f (changeLife w k) := by
  cases k <;> intro bad
  case child => exact (by decide : LifeStage.Adulthood ≠ LifeStage.Childhood) bad.diesAsChild
  case convert => exact Nat.not_lt_zero _ bad.unfinished
  case controlling => exact Nat.succ_ne_self _ bad.neighborDue
  case dementia => exact Bool.false_ne_true bad.supportedCare.2.1
  case injuredOffender => exact lt_irrefl _ bad.ordered
  case seeker => exact Bool.false_ne_true bad.impairedTrust.2.1
  case profession => exact bad.finalDeparturePossible.1 bad.returnPossible.1
  case refusal => exact bad.alternative.2.2 bad.preferredOutcome
  case animal => exact Nat.lt_irrefl 0 bad.careNow
  case institution => exact Nat.lt_irrefl 0 bad.workAssessed.2.1.2.1
  case machine => exact bad.experience.1 bad.experience.2
  case neighbor =>
    obtain ⟨_, positive, paid⟩ := bad.goodAcknowledged
    exact (not_lt_of_ge paid) positive
  case sharedEncounter =>
    have flip := congrArg DDF.SufferingAndHiddenness.Encounter.openToGiver
      (bad.trans h.commonRefusalEvidence.symm)
    change (¬ w.refusal.encounter.openToGiver) = w.refusal.encounter.openToGiver at flip
    tauto

private theorem changed_encounter_still_refused (w : Casebook) (f : Framework) (h : w.Holds f) :
    (changeLife w .sharedEncounter).refusal.Verdict f := by
  obtain ⟨a, b, c, d, e, g, i, j, k⟩ := h.refusal
  exact ⟨a, b, c, d, e, g, i, j, k⟩

theorem casebook_single_defect (f : Framework) :
    ∃ w : Casebook, w.Holds f ∧ ∀ k : LifeClause, ¬ (changeLife w k).Holds f ∧
      ∀ j : LifeClause, j.holds f (changeLife w k) ↔ j ≠ k := by
  obtain ⟨w, hw⟩ := twelve_lives_under_one_framework f
  refine ⟨w, hw, fun k => ?_⟩
  have fails := changed_clause_fails w f hw k
  refine ⟨fun allPass => fails ((casebook_iff_all_clauses ..).mp allPass k), fun j => ?_⟩
  constructor
  · rintro ok rfl
    exact fails ok
  · intro different
    have original := (casebook_iff_all_clauses f w).mp hw j
    cases k <;> cases j <;> first
      | exact original
      | exact (different rfl).elim
      | exact changed_encounter_still_refused w f hw

/- Dependency regression check, including private theorems and proofs imported
by our witnesses. This runs with the same single-file verification command. -/
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"

end DDF.FormalTests.CountermodelZooPracticalRules


