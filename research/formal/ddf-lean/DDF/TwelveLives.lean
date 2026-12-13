import DDF.Foundations
import DDF.Reality
import DDF.Domains
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge

/-!
# Twelve Lives Carried Through the Account

- **Purpose:** Joint consistency casebook verifying that all 12 Appendix A lives (`ap:twelve-lives`) hold simultaneously under one common admission, resurrection-transport, redress, and safeguarding framework.
- **Claims and Loci Covered:** Appendix A (`ap:twelve-lives`, Cases 1 through 12); linked across `DDF.Domains`, `DDF.Hinges`, `DDF.Meta`, and `DDF.UnifiedReality`.
- **Formal Boundaries:** Each case contains data and a verdict saying what holds of those data; alternatives represent distinct evidential completions, never contradictory facts about one life.
- **Connected Hinges and Frontier Modules:** Cases 5 and 10 connect to `SafeguardingFormalVerificationSuite.StrengthenedSuite` and `DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge`; Cases 6 and 9 connect to Hinges 2 and 5 (`EvidentialHorrorAndHiddennessHinge`, `FifthHingePreHumanAnimalPainAndFullHiddenness`); Case 8 connects to Hinge 4 (`FreeRefusalVsRestorativeGraceHinge`) with parameterized debt and gravity.
-/

namespace DDF.TwelveLives

open DDF.Reality.TimeCausationAndPersistence
open DDF.Reality.JusticeRedressAndFinality
open DDF.Reality.GoodPrivationAndSuffering
open DDF.IdentityAndFinality
open DDF.ChristologyAndGrace (Recipient receiveInChrist standing_and_growth Gift)

/-- The same account of admission and the same resurrection transport apply throughout.
The endpoint correspondence is an explicit premise of the chosen route. -/
structure Framework where
  admission : GiftGroundedStanding ℕ
  route : DDF.IdentityAndFinality.ContinuityRoute
  resume : ℕ ≃ ℕ

def Framework.raisedBody (f : Framework) (p : ℕ) : ℕ :=
  (f.route.interpret f.resume).destination p

def Framework.Raised (f : Framework) (p q : ℕ) : Prop :=
  SameBearer (DisruptionStage.before (route := f.route.interpret f.resume) p) (.after q)

theorem Framework.raised_iff (f : Framework) (p q : ℕ) : f.Raised p q ↔ f.raisedBody p = q :=
  DisruptionStage.sameBearer_before_after_iff _ _ _

def framework : Framework where
  admission := ⟨fun received _ => received = true, fun _ => rfl, fun _ _ h => h⟩
  route := .genuineGap
  resume := Equiv.refl _

/-- Exchanging two endpoint labels preserves a bearer across different descriptions. -/
theorem same_label_can_select_the_wrong_bearer :
    ∃ f : Framework, ¬ f.Raised 10 10 ∧ f.Raised 10 11 := by
  let f := {framework with resume := Equiv.swap 10 11}
  have exchanged : f.raisedBody 10 = 11 := Equiv.swap_apply_left ..
  exact ⟨f, fun h => (by decide : (11 : ℕ) ≠ 10) (exchanged.symm.trans ((f.raised_iff ..).1 h)),
    (f.raised_iff ..).2 exchanged⟩

/-- One personal history, with reception in mortal life and a sequence of later
exercises of healing. Date zero of the latter sequence is the gift already received. -/
structure Reception where
  bearer : ℕ
  before : Recipient
  receivedAt : ℕ
  diedAt : ℕ

def Reception.growth (r : Reception) : ℕ → Recipient
  | 0 => receiveInChrist r.before
  | n + 1 => Gift.healing.apply (r.growth n)

structure Reception.Fulfilled (r : Reception) (f : Framework) : Prop where
  mortalReceipt : r.receivedAt ≤ r.diedAt
  accepted : (r.growth 0).righteousStanding = true
  pledged : (r.growth 0).resurrectionPledged = true
  sameSubject : f.Raised r.bearer (f.raisedBody r.bearer)
  standingAtEveryScore : ∀ score, f.admission.admits true score
  furtherGrowth : ∀ n, (r.growth n).renewedPowers < (r.growth (n + 1)).renewedPowers
  standingThroughGrowth : ∀ n, (r.growth n).righteousStanding = true

theorem Reception.fulfilled (r : Reception) (f : Framework) (mortal : r.receivedAt ≤ r.diedAt) :
    r.Fulfilled f := by
  obtain ⟨_, accepted, _, _, pledged, _⟩ := standing_and_growth r.before
  refine ⟨mortal, accepted, pledged, (f.raised_iff ..).2 rfl, f.admission.giftSuffices,
    fun _ => Nat.lt_succ_self _, ?_⟩
  intro n
  induction n with
  | zero => exact accepted
  | succ n ih => exact ih

private def unformed : Recipient := ⟨false, 0, false, false, 0, false, false, false⟩

/-! ## 1. A faithful child who dies before maturity -/

open DDF.Reality.HumanBecomingAndDevelopment (LifeStage)

structure FaithfulChild extends Reception where
  mortalStage : ℕ → LifeStage

def FaithfulChild.stageAtDeath (c : FaithfulChild) := c.mortalStage c.diedAt

structure FaithfulChild.Verdict (c : FaithfulChild) (f : Framework) : Prop where
  diesAsChild : c.stageAtDeath = LifeStage.Childhood
  belowMaturity : c.stageAtDeath < LifeStage.Adulthood
  faithfulBeforeMaturity : (c.growth 0).inBody = true ∧
    c.mortalStage c.receivedAt < LifeStage.Adulthood
  receivesAndGrows : c.toReception.Fulfilled f

theorem faithful_child_witness (f : Framework) : ∃ c : FaithfulChild, c.Verdict f :=
  ⟨⟨⟨10, unformed, 1, 2⟩, fun t => if t = 0 then LifeStage.Infancy else LifeStage.Childhood⟩,
    rfl, by decide, ⟨rfl, by decide⟩,
    Reception.fulfilled _ f (by decide)⟩

theorem child_maturity_gate_countermodel (f : Framework) :
    ∃ c : FaithfulChild, c.Verdict f ∧ (c.growth 0).righteousStanding = true ∧
      ¬ LifeStage.Adulthood ≤ c.stageAtDeath := by
  obtain ⟨c, h⟩ := faithful_child_witness f
  exact ⟨c, h, h.receivesAndGrows.accepted, not_le_of_gt h.belowMaturity⟩

/-! ## 2. A person converted near death -/

structure DeathbedConvert extends Reception where
  lifetimeQuota : ℕ

structure DeathbedConvert.Verdict (c : DeathbedConvert) (f : Framework) : Prop where
  lastInterval : c.receivedAt + 1 = c.diedAt
  newStanding : c.before.righteousStanding = false
  unfinished : (c.growth 0).renewedPowers < c.lifetimeQuota
  receivesAndGrows : c.toReception.Fulfilled f
  workCannotBuyAdmission : ¬ f.admission.admits false c.lifetimeQuota

theorem deathbed_convert_witness (f : Framework) : ∃ c : DeathbedConvert, c.Verdict f := by
  let c : DeathbedConvert := ⟨⟨11, unformed, 79, 80⟩, 4⟩
  exact ⟨c, rfl, rfl, by decide, c.toReception.fulfilled f (by decide),
    (achievement_never_purchases_saving_belonging f.admission c.lifetimeQuota 0).2.1⟩

theorem deathbed_quota_countermodel (f : Framework) :
    ∃ c : DeathbedConvert, c.Verdict f ∧ f.admission.admits true c.before.renewedPowers ∧
      ¬ c.lifetimeQuota ≤ (c.growth 0).renewedPowers := by
  obtain ⟨c, h⟩ := deathbed_convert_witness f
  exact ⟨c, h, h.receivesAndGrows.standingAtEveryScore _, not_le_of_gt h.unfinished⟩

/-! ## 3. A saved person whose controlling habits end -/

structure ControllingHabits where
  judgment : JudgmentScenario
  recipient : Recipient
  giftAt : ℕ

structure ControllingHabits.Verdict (c : ControllingHabits) : Prop where
  restoration : SatisfiesDDFRestorativeJudgment c.judgment
  ownership : FirstPersonMoralOwnership c.judgment
  losesControl : (c.judgment.state c.judgment.before).predatoryOrganization = true ∧
    (c.judgment.state c.judgment.afterStage).predatoryOrganization = false
  sameBearer : SameBearer c.judgment.before c.judgment.afterStage
  lasting : EventualReconciliation (c.judgment.lives c.judgment.injury.wrong.offender)
  neighborDue : c.recipient.restitutionDue = c.judgment.injury.required
  giftHeals : c.recipient.renewedPowers < (receiveInChrist c.recipient).renewedPowers
  giftPreservesClaim : (receiveInChrist c.recipient).restitutionDue = c.recipient.restitutionDue
  unpaidAtGift : ¬ c.judgment.redress.EffectiveRedress c.judgment.lives c.judgment.injury c.giftAt
  laterDelivery : ∃ t > c.giftAt, c.judgment.redress.EffectiveRedress c.judgment.lives c.judgment.injury t

theorem controlling_habits_witness : ∃ c : ControllingHabits, c.Verdict := by
  let j := motherDaughterWitness
  let r := {unformed with committedWrong := true, restitutionDue := j.injury.required}
  obtain ⟨restored, owned, _⟩ := restorative_judgment_is_jointly_consistent
  obtain ⟨_, _, _, _, _, growth, _, due⟩ := standing_and_growth r
  obtain ⟨_, _, _, unpaid, delivery⟩ := waiver_alone_does_not_repair
  exact ⟨⟨j, r, 0⟩, restored, owned, ⟨rfl, rfl⟩, owned.1.2.2,
    (restorative_judgment_persists_for_these_parties j restored).1, rfl, growth, due,
    unpaid, 1, by decide, delivery⟩

theorem healed_offender_does_not_discharge_neighbor :
    ∃ c : ControllingHabits, c.Verdict ∧ (receiveInChrist c.recipient).pardoned = true ∧
      0 < (receiveInChrist c.recipient).restitutionDue ∧
      (c.judgment.state c.judgment.afterStage).entrustmentForfeited = true := by
  obtain ⟨c, h⟩ := controlling_habits_witness
  refine ⟨c, h, (standing_and_growth c.recipient).1, ?_, h.restoration.2.2.2.2.1⟩
  rw [h.giftPreservesClaim, h.neighborDue]
  exact c.judgment.injury.nonzero

/-! ## 4. A person with dementia -/

open DDF.PracticalRules (CarePlan)
open DDF.Foundations.ResourceAllocationAndFairness (BudgetFeasible budgetFeasible_iff)
open DDF.Reality.HumanBecomingAndDevelopment (PerformanceDimension)
open DDF.Reality.HumanBecomingAndDevelopment.Witnesses (observedLife fullStanding)

structure Dementia where
  lineage : Bool
  plan : CarePlan
  /-- The plan's receiver is the patient at this visit. -/
  careFor : ℕ
  claimants : Set (Bearer RenewalStage)

def Dementia.first (c : Dementia) : RenewalStage := ⟨c.lineage, 0⟩
def Dementia.later (c : Dementia) : RenewalStage := ⟨c.lineage, 1⟩

/-- Two clinical observations on the patient's trajectory, at samples 3 and 5. -/
noncomputable def Dementia.clinical (visit : RenewalStage) :=
  (observedLife (fun _ => fullStanding)).state (3 + 2 * visit.tick)

def Dementia.careBudget (c : Dementia) : Prop :=
  BudgetFeasible {()} (fun _ => c.plan.giver.existingTime)
    (fun _ => (c.plan.giver.duties.map DDF.PracticalRules.CareDuty.time).sum)
    c.plan.giver.availableTime

structure Dementia.Verdict (c : Dementia) (f : Framework) : Prop where
  recallChanges : recallAtVisit c.first = true ∧ recallAtVisit c.later = false
  functionalDecline : ∀ d : PerformanceDimension,
    (clinical c.later).performance d < (clinical c.first).performance d
  standingInDecline : (clinical c.later).moralStanding = fullStanding
  samePatient : SameBearer c.first c.later
  claimsPersist : ∀ claim, HasEqualBasicStanding claim c.first ↔ HasEqualBasicStanding claim c.later
  rightToCare : HasEqualBasicStanding (· ∈ c.claimants) c.first ∧
    HasEqualBasicStanding (· ∈ c.claimants) c.later
  receiverIdentified : c.careFor = personNumber c.later
  sameOneRaised : f.Raised (personNumber c.first) (f.raisedBody c.careFor)
  supportedCare : c.plan.receiverNeedsCommSupport = true ∧ c.plan.supportProvided = true ∧
    c.plan.wishesHonored = true ∧ c.plan.passesHouseholdTests = true
  timeFunded : c.careBudget
  extraDutyDisplacesRest :
    let extra := { c.plan with giver := { c.plan.giver with
      duties := ⟨true, 1, 0⟩ :: c.plan.giver.duties } }
    extra.fitsDayAndMeansWithExistingDuties = true ∧ extra.passesHouseholdTests = false

theorem dementia_witness (f : Framework) : ∃ c : Dementia, c.Verdict f := by
  let exit : DDF.PracticalRules.ExitCondition := ⟨true, false⟩
  let safety : DDF.PracticalRules.MemberSafety := ⟨exit, exit, exit⟩
  let member_ : DDF.PracticalRules.CareParticipant :=
    ⟨⟨[⟨true, 1, 1⟩], 2, 4, 2, 4, true, safety⟩, some ⟨0, true, safety⟩, some 2, true, true, 1⟩
  let plan : CarePlan := ⟨true, member_, member_, [], 1, true, true, true, true⟩
  let c : Dementia := ⟨false, plan, 2, {bearerOf (⟨false, 0⟩ : RenewalStage)}⟩
  obtain ⟨intact, loss, same, claims⟩ := dementia_preserves_bearer_and_standing false 0
  obtain ⟨_, _, _, _, decline, worth⟩ :=
    DDF.Reality.HumanBecomingAndDevelopment.Witnesses.maximal_loss_with_full_standing
  have budget := plan.fit_supplies_member_budgets (by decide +revert) _ plan.participants_on_roster.1
    (by decide +revert)
  obtain ⟨pass, fits, _, _, _, rejected⟩ := DDF.PracticalRules.fitting_duties_can_displace_rest
  exact ⟨c, ⟨intact, loss⟩, decline, worth 5, same, claims,
    ⟨rfl, (claims (· ∈ c.claimants)).1 rfl⟩, rfl, (f.raised_iff ..).2 rfl,
    ⟨rfl, rfl, rfl, pass⟩, budget.1, fits, rejected⟩

theorem dementia_recall_gate_countermodel (f : Framework) :
    ∃ c : Dementia, c.Verdict f ∧ recallAtVisit c.later = false ∧
      SameBearer c.first c.later ∧ (Dementia.clinical c.later).moralStanding = fullStanding := by
  obtain ⟨c, h⟩ := dementia_witness f
  exact ⟨c, h, h.recallChanges.2, h.samePatient, h.standingInDecline⟩

theorem dementia_caregiver_time_bound {c : Dementia} {f : Framework} (h : c.Verdict f) :
    c.plan.giver.timeNeeded ≤ c.plan.giver.availableTime := by
  obtain ⟨_, _, bound⟩ := (budgetFeasible_iff ..).1 h.timeFunded
  simpa [DDF.PracticalRules.CareMember.timeNeeded] using bound

/-! ## 5. A victim who later becomes a responsible offender -/

open DDF.SufferingAndHiddenness (Harm MoralEvil EpisodeKey)

abbrev InjuredParty := DDF.SufferingAndHiddenness.Person
abbrev InjuredGood := DDF.SufferingAndHiddenness.HumanGood

inductive RecoveredChoice where | seekHelp | declineContact
  deriving DecidableEq

structure VictimOffender where
  earlier : Harm InjuredParty Bool
  later : Harm InjuredParty Bool
  assailant : InjuredParty
  followUp : WelfareHistory (EpisodeKey InjuredParty)
  court : DeliverySchedule InjuredParty ℕ InjuredGood RecoveredChoice Unit
  lives : InjuredParty → MoralHistory

def harmClaim (e : Harm InjuredParty Bool) (author : InjuredParty) :
    VictimLoss InjuredParty ℕ InjuredGood RecoveredChoice :=
  ⟨⟨author, e.bearer, e.key.event⟩, e.key.good, 1, Nat.zero_lt_one, .seekHelp⟩

/-- Even putative desert grounded in an offense requires that the offense had
already occurred when the purported sanction was imposed. -/
def VictimOffender.CouldGroundEarlierDesert (c : VictimOffender) : Prop :=
  MoralEvil c.later c.earlier.bearer ∧ c.later.key.event ≤ c.earlier.key.event

structure VictimOffender.Verdict (c : VictimOffender) : Prop where
  twoInjuries : c.earlier.impaired ∧ c.later.impaired
  ordered : c.earlier.key.event < c.later.key.event
  differentVictims : c.earlier.bearer ≠ c.later.bearer
  earlierInnocence : ¬ MoralEvil c.earlier c.earlier.bearer
  laterAccountability : MoralEvil c.later c.earlier.bearer
  earlierWrong : MoralEvil c.earlier c.assailant
  judgeLaterAct : TruthfulCondemnation c.court.verdict (harmClaim c.later c.earlier.bearer).wrong
  earlierRedressAfterLaterGuilt : ReceivesRedressAt c.lives (harmClaim c.earlier c.assailant)
    c.court (c.later.key.event + 1)
  preservesActualInjury : c.followUp.loss c.earlier.key = c.earlier.course.loss ()
  victimReceives : SubsequentRestoration c.followUp c.earlier.key
  noRetroactiveDesert : ¬ c.CouldGroundEarlierDesert

theorem victim_offender_witness : ∃ c : VictimOffender, c.Verdict := by
  obtain ⟨a, b, injury, harm, ordered, apart, _, guilty, _⟩ :=
    DDF.SufferingAndHiddenness.an_injured_person_can_be_responsible_for_a_later_act
  let first := {a with
    actor := some b.bearer, powerMisused := true, understood := true, hadControl := true, assented := true}
  let w := {a.keyedCourse with
    review := Function.update a.keyedCourse.review a.key (a.keyedCourse.baseline a.key)}
  let loss := harmClaim first b.bearer
  let laterWrong := (harmClaim b a.bearer).wrong
  let claim : RemedyClaim InjuredParty ℕ InjuredGood RecoveredChoice Unit := ⟨first.bearer, loss, (), 0⟩
  let payment : Redress InjuredParty ℕ InjuredGood RecoveredChoice Unit := {
    deliveredTo := loss.wrong.victim, good := loss.deprivedGood, quantity := 1
    credit := fun k => if k = claim then 1 else 0
    budget := by
      intro keys
      by_cases h : claim ∈ keys <;> simp [Finset.sum_ite_eq', h]
    canUse := fun p g => p = first.bearer ∧ g = first.key.good
    available := fun p => {choice | p = first.bearer ∧ choice = RecoveredChoice.seekHelp} }
  let court : DeliverySchedule InjuredParty ℕ InjuredGood RecoveredChoice Unit :=
    ⟨{loss.wrong, laterWrong}, fun t => if t = b.key.event + 1 then [payment] else []⟩
  let lives := fun _ : InjuredParty => afterJudgment .communion
  let c : VictimOffender := ⟨first, b, b.bearer, w, court, lives⟩
  have paid : IndividualRedress w a.key := by simp [w, IndividualRedress]
  have effective : EffectiveRedress court.verdict loss payment := by
    intro condition
    cases condition with
    | reachesVictim => rfl
    | addressesDeprivation => exact ⟨rfl, claim, rfl, rfl, by simp [payment, loss, harmClaim]⟩
    | receivable | restoresAgency => exact ⟨rfl, rfl⟩
    | condemnsWrong => exact Set.mem_insert _ _
  refine ⟨c, ⟨injury, harm⟩, ordered, apart, fun h => apart (Option.some.inj h.1).symm,
    guilty, ⟨rfl, rfl, rfl, rfl, rfl⟩, Set.mem_insert_of_mem _ rfl,
    ⟨?_, payment, ?_, effective⟩, rfl, ⟨injury, paid⟩,
    fun h => (not_le_of_gt ordered) h.2⟩
  · change (if b.key.event + 1 ≤ 0 then PersonalState.excluded else .communion) ≠ .ceased
    simp
  · change payment ∈ (if b.key.event + 1 = b.key.event + 1 then [payment] else [])
    simp

theorem victim_offender_single_role_countermodel :
    ∃ c : VictimOffender, c.Verdict ∧ SubsequentRestoration c.followUp c.earlier.key ∧
      MoralEvil c.later c.earlier.bearer ∧ ¬ c.CouldGroundEarlierDesert := by
  obtain ⟨c, h⟩ := victim_offender_witness
  exact ⟨c, h, h.victimReceives, h.laterAccountability, h.noRetroactiveDesert⟩

theorem later_guilt_preserves_earlier_claim {c : VictimOffender} (h : c.Verdict) :
    MoralEvil c.later c.earlier.bearer ∧ ∃ claim, claim.wrong = harmClaim c.earlier c.assailant ∧
      ReceivesClaimAt c.lives claim c.court (c.later.key.event + 1) :=
  ⟨h.laterAccountability, receives_iff_credited_claim.1 h.earlierRedressAfterLaterGuilt⟩

/-! ## 6. A sincere seeker formed under abusive Christian witness -/

open DDF.SufferingAndHiddenness (Encounter EncounterHistory Phase Channel World Witness occasion
  RejectsCounterfeit AdequateEncounter CulpableKnowingRefusal ExplicitRecognition SavingParticipation)
open DDF.Reality.TruthEncounterAndEpistemicLight (adequate_encounter_supplies_truth_and_light
  impaired_only_precludes_light)

structure AbusedSeeker where
  formation : DDF.SufferingAndHiddenness.TraumaHistory
  history : EncounterHistory InjuredParty Unit
  /-- Comparison with an independent, intact source at the same public rejection. -/
  otherAccess : Encounter

def AbusedSeeker.seeker (c : AbusedSeeker) : InjuredParty := c.formation.injury.bearer

def AbusedSeeker.atPhase (c : AbusedSeeker) (phase : Phase) (t : ℕ) :=
  c.history c.seeker () phase t

structure AbusedSeeker.Verdict (c : AbusedSeeker) : Prop where
  impairedTrust : c.formation.injury.impaired ∧ c.formation.trustImpaired = true ∧
    ¬ MoralEvil c.formation.injury c.seeker
  woundedWitness : ∀ t, let e := c.atPhase .mortal t
    e.context.env.condition .testimony = .abusive ∧ RejectsCounterfeit e ∧
      e.openToGiver ∧ e.seeksReciprocity ∧ ¬ SavingParticipation e ∧
      ¬ ExplicitRecognition e ∧ ¬ AdequateEncounter e ∧ ¬ CulpableKnowingRefusal e
  provision : ∃ phase t, AdequateEncounter (c.atPhase phase t)
  beyondDeath : ∃ t, let e := c.atPhase .beyondDeath t
    DDF.SufferingAndHiddenness.Recognizable e ∧ e.context.capable ∧ e.context.opportunity
  labelAgrees : (c.atPhase .mortal 0).rejectedReports = c.otherAccess.rejectedReports
  knowingAlternative : RejectsCounterfeit c.otherAccess ∧ CulpableKnowingRefusal c.otherAccess

private def abusiveVisit (independent : Bool) : Encounter where
  context := occasion .abusive true independent
  addressContent := rfl
  reply := if independent then ⟨some {World.addressed}, .refuse⟩ else ⟨none, .defer⟩
  rejectedReports := {.testimony}
  assentsToExistence := True
  openToGiver := independent = false
  seeksReciprocity := independent = false

private theorem rejectsAbuse (access : Bool) : RejectsCounterfeit (abusiveVisit access) :=
  ⟨.testimony, by change Witness.abusive ≠ .absent; decide, rfl, fun h => World.noConfusion h⟩

theorem abused_seeker_witness : ∃ c : AbusedSeeker, c.Verdict := by
  obtain ⟨formation, injury, trust, _, _, innocent, _⟩ :=
    DDF.SufferingAndHiddenness.trauma_effects_do_not_entail_sin_or_growth
  let dark := abusiveVisit false
  let clear := abusiveVisit true
  have impaired : ∀ i ∈ dark.context.heard, dark.context.env.condition i ≠ .intact := by
    intro i heard
    cases i with
    | testimony => decide
    | independent => cases heard
  have deprived : ¬ AdequateEncounter dark := fun h =>
    impaired_only_precludes_light impaired (adequate_encounter_supplies_truth_and_light h).2
  have adequate : AdequateEncounter clear :=
    ⟨⟨.giverSilent, fun h => World.noConfusion h⟩,
      fun _ live => live .independent rfl rfl, trivial, trivial⟩
  let life : EncounterHistory InjuredParty Unit := fun _ _ phase _ => match phase with
    | .mortal => dark
    | .beyondDeath => {clear with reply := ⟨none, .defer⟩, openToGiver := True, seeksReciprocity := True}
  let c : AbusedSeeker := ⟨formation, life, clear⟩
  have provision : ∃ phase t, AdequateEncounter (c.atPhase phase t) := ⟨.beyondDeath, 0, adequate⟩
  have unidentified : ¬ ExplicitRecognition dark := by
    intro h
    cases h.1
  refine ⟨c, ⟨injury, trust, innocent⟩, fun _ => ⟨rfl, rejectsAbuse false, rfl, rfl, ?_, unidentified, deprived,
    fun h => deprived h.1⟩, provision, ?_, rfl, rejectsAbuse true,
    adequate, ⟨rfl, rfl⟩, rfl⟩
  · intro received
    cases received.2.2.2
  · exact DDF.SufferingAndHiddenness.beyond_death_encounter_of_provision life c.seeker ()
      provision (fun _ => deprived)

/-- Nonreceipt includes both silence and distorted contact. Their unequal
evidence is visible even when neither occasion supports attributing refusal. -/
theorem absent_and_distorted_encounters :
    ∃ silent distorted : Encounter,
      Channel.testimony ∉ silent.context.heard ∧ Channel.testimony ∈ distorted.context.heard ∧
      distorted.context.env.condition .testimony = .distorted ∧
      ¬ ExplicitRecognition silent ∧ ¬ ExplicitRecognition distorted ∧
      ¬ CulpableKnowingRefusal silent ∧ ¬ CulpableKnowingRefusal distorted := by
  obtain ⟨a, ha, _, _, na, ra⟩ :=
    DDF.SufferingAndHiddenness.nonreceipt_under_each_deficient_witness .absent (by decide)
  obtain ⟨b, hb, _, _, nb, rb⟩ :=
    DDF.SufferingAndHiddenness.nonreceipt_under_each_deficient_witness .distorted (by decide)
  refine ⟨a, b, ?_, ?_, ?_, na, nb, ra, rb⟩
  · rw [ha]
    exact fun heard => heard rfl
  · rw [hb]
    exact (by decide : Witness.distorted ≠ .absent)
  · rw [hb]
    rfl

theorem abusive_label_countermodel :
    ∃ c : AbusedSeeker, c.Verdict ∧ (c.atPhase .mortal 0).rejectedReports = c.otherAccess.rejectedReports ∧
      ¬ CulpableKnowingRefusal (c.atPhase .mortal 0) ∧ CulpableKnowingRefusal c.otherAccess := by
  obtain ⟨c, h⟩ := abused_seeker_witness
  obtain ⟨_, _, _, _, _, _, _, innocent⟩ := h.woundedWitness 0
  exact ⟨c, h, h.labelAgrees, innocent, h.knowingAlternative.2⟩

/-- Repeating exactly the deprived mortal encounter forever respects fair attribution
at every date, yet provides no adequate opportunity at any date. -/
theorem fair_attribution_needs_a_provision_premise (c : AbusedSeeker) (h : c.Verdict) :
    ∃ other : Phase → ℕ → Encounter, other .mortal = c.atPhase .mortal ∧
      (∀ phase t, ¬ CulpableKnowingRefusal (other phase t)) ∧
      ¬ ∃ phase t, AdequateEncounter (other phase t) := by
  refine ⟨fun _ => c.atPhase .mortal, rfl, ?_, ?_⟩
  · intro _ t
    exact (h.woundedWitness t).2.2.2.2.2.2.2
  · rintro ⟨_, t, adequate⟩
    exact (h.woundedWitness t).2.2.2.2.2.2.1 adequate

/-! ## 7. A person who abandons an earlier profession -/

open DDF.ChristologyAndGrace (Pascha FinalCommunion)

/-- The observer heard a profession at date zero and witnessed a grave repudiation
at date one. The record includes the recipient's entire history in each completion. -/
structure ProfessionHistory where
  professedAtZero : Bool
  life : Pascha Bool Unit

def ProfessionHistory.Matches (h : ProfessionHistory) : Prop :=
  h.professedAtZero = true ∧ h.life.repudiates 1 true

def ProfessionHistory.Returns (h : ProfessionHistory) : Prop :=
  ∃ t > 1, h.life.savingReception t true

structure AbandonedProfession where
  returning : ProfessionHistory
  persistent : ProfessionHistory
  merelyProfessed : ProfessionHistory

structure AbandonedProfession.Verdict (c : AbandonedProfession) : Prop where
  samePublicHistory : ∀ h ∈ [c.returning, c.persistent, c.merelyProfessed], h.Matches
  savingEconomy : ∀ h ∈ [c.returning, c.persistent, c.merelyProfessed],
    h.life.Application ∧ h.life.Accomplished ∧ h.life.head ≠ true
  earlierGenuine : c.returning.life.savingReception 0 true ∧ c.persistent.life.savingReception 0 true
  earlierJoined : c.returning.life.spiritJoins 0 true ∧ c.persistent.life.spiritJoins 0 true
  earlierMerelyPublic : ¬ c.merelyProfessed.life.savingReception 0 true
  warning : ∀ h ∈ [c.returning, c.persistent, c.merelyProfessed], ¬ h.life.savingReception 1 true
  returnPossible : c.returning.Returns ∧ FinalCommunion c.returning.life.savingReception true
  returnInJudgment : ∃ j : MoralHistory, EffectivePersuasion j ∧ EventualReconciliation j ∧
    ∀ n, j.state n = .communion ↔ c.returning.life.savingReception (1 + n) true
  finalDeparturePossible : ¬ c.persistent.Returns ∧ ¬ FinalCommunion c.persistent.life.savingReception true

theorem abandoned_profession_witness : ∃ c : AbandonedProfession, c.Verdict := by
  obtain ⟨a, judgment, ha, lawA, doneA, _, persuaded, aligned, firstA, turned, finalA⟩ :=
    DDF.ChristologyAndGrace.lasting_return_after_repudiation
  obtain ⟨b, hb, lawB, doneB, _, firstB, leftB, gone, _, _⟩ :=
    DDF.ChristologyAndGrace.time_zero_reception_with_permanent_exclusion
  let m : Pascha Bool Unit := {b with
    spiritJoins := fun _ _ => False
    savingReception := fun _ _ => False
    interruption := fun _ _ _ => id}
  let c : AbandonedProfession := ⟨⟨true, a⟩, ⟨true, b⟩, ⟨true, m⟩⟩
  have observed : ∀ h ∈ [c.returning, c.persistent, c.merelyProfessed], h.Matches := by
    intro h mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨rfl, turned.2.1⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨rfl, leftB⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, leftB⟩
  refine ⟨c, observed, ?_, ⟨firstA.1, (firstB true).1.1⟩,
    ⟨lawA.personal 0 true firstA.1, (firstB true).2⟩, id,
    fun h mem => h.life.interruption 1 true (observed h mem).2, ⟨turned.2.2.2, finalA⟩,
    ⟨judgment, persuaded, effective_persuasion_reconciles persuaded, aligned⟩, ?_⟩
  · intro h mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨lawA, doneA, by change a.head ≠ true; rw [ha]; decide⟩
    · exact ⟨lawB, doneB, by change b.head ≠ true; rw [hb]; decide⟩
    · exact ⟨⟨fun _ _ _ _ => id, fun _ _ => id⟩, doneB, by change b.head ≠ true; rw [hb]; decide⟩
  · constructor
    · rintro ⟨t, ht, received⟩
      exact gone true t ht.le received
    · rintro ⟨k, lasts⟩
      exact gone true (max k 1) (le_max_right ..) (lasts _ (le_max_left ..))

theorem profession_countermodel :
    ∃ a b m : ProfessionHistory, a.Matches ∧ b.Matches ∧ m.Matches ∧
      a.life.savingReception 0 true ∧ ¬ m.life.savingReception 0 true ∧
      a.Returns ∧ ¬ b.Returns ∧ FinalCommunion a.life.savingReception true ∧
      ¬ FinalCommunion b.life.savingReception true := by
  obtain ⟨c, h⟩ := abandoned_profession_witness
  exact ⟨_, _, _, h.samePublicHistory c.returning (by simp),
    h.samePublicHistory c.persistent (by simp), h.samePublicHistory c.merelyProfessed (by simp),
    h.earlierGenuine.1, h.earlierMerelyPublic, h.returnPossible.1, h.finalDeparturePossible.1,
    h.returnPossible.2, h.finalDeparturePossible.2⟩

/-! ## 8. A person judged for grave refusal -/

inductive InnerLife where
  | governingByControl | painfulRebuilding | freeOfControl
  deriving DecidableEq

inductive FinalClaim where | personalContinuance | universalRestoration
inductive Commitment where | affirmed | tentativelyPreferred
  deriving DecidableEq

/-- The appendix assigns these two judgments different strengths. -/
def finalCommitment : FinalClaim → Commitment
  | .personalContinuance => .affirmed
  | .universalRestoration => .tentativelyPreferred

structure GraveRefusal where
  subject : ℕ
  encounter : Encounter
  inner : ℕ → InnerLife
  history : MoralHistory
  comparison : MoralHistory

def graveAct : AssessedAct := ⟨.subject, true, 3⟩

private def refusalHistory (returns : Bool) (debt : ℕ := 0) (gravity : Prop := False) : MoralHistory where
  state t := if returns = true ∧ 2 ≤ t then .communion else .excluded
  initiallyExcluded := by simp
  settled t u htu hs := by
    by_cases early : returns = true ∧ 2 ≤ t
    · simp [early, early.2.trans htu]
    · simp [early] at hs
  response t := if t = 0 then .freelyDeclines else
    if returns = true ∧ t = 1 then .freelyAcceptsInvitation else .unrecorded
  silentAfterCessation t h := by split at h <;> cases h
  deadline := none
  windowClosed := by simp
  respectsRefusal d u hd _ entry := by
    by_cases atZero : d = 0
    · subst d
      split at entry
      · rename_i h
        exact ⟨1, by decide, by omega, by simp [h.1]⟩
      · cases entry
    · simp only [atZero, ite_false] at hd
      split at hd <;> cases hd
  initialDebt := debt
  infiniteGravity := gravity
  acts t := if t = 0 then some graveAct else none

theorem refusalHistory_parameterizes_debt_and_gravity (returns : Bool) (debt : ℕ) (gravity : Prop) :
    (refusalHistory returns debt gravity).initialDebt = debt ∧
    (refusalHistory returns debt gravity).infiniteGravity = gravity :=
  ⟨rfl, rfl⟩

structure GraveRefusal.Verdict (c : GraveRefusal) (f : Framework) : Prop where
  subjectRaised : f.Raised c.subject (f.raisedBody c.subject)
  responsibleEncounter : CulpableKnowingRefusal c.encounter
  continues : UnendingOntologicalSustenance c.history
  refusalRecorded : c.history.response 0 = .freelyDeclines ∧ c.history.acts 0 = some graveAct
  differentiated : c.history.renewedDebt 1 = 3 ∧
    ({graveAct with author := .other (c.subject + 1)}).liability = 0 ∧
    ({graveAct with culpable := false}).liability = 0
  beginningAgain : c.inner 0 = .governingByControl ∧ c.inner 1 = .painfulRebuilding ∧
    c.history.state 1 = .excluded ∧ c.inner 2 = .freeOfControl
  preferredOutcome : EventualReconciliation c.history
  alternative : AgreesThrough c.history c.comparison 0 ∧ UnendingOntologicalSustenance c.comparison ∧
    ¬ EventualReconciliation c.comparison
  strength : finalCommitment .personalContinuance = .affirmed ∧
    finalCommitment .universalRestoration = .tentativelyPreferred

theorem grave_refusal_witness_at (f : Framework) (encounter : Encounter)
    (knowing : CulpableKnowingRefusal encounter) :
    ∃ c : GraveRefusal, c.encounter = encounter ∧ c.Verdict f := by
  let inner : ℕ → InnerLife
    | 0 => .governingByControl
    | 1 => .painfulRebuilding
    | _ => .freeOfControl
  let h := refusalHistory true
  let k := refusalHistory false
  have endures : UnendingOntologicalSustenance h := by
    intro t
    change (if true = true ∧ 2 ≤ t then PersonalState.communion else .excluded) ≠ .ceased
    split <;> decide
  have persuaded : EffectivePersuasion h := ⟨1, rfl, rfl, 2, by decide, rfl⟩
  have enduring : UnendingOntologicalSustenance k := fun t => by
    change (if false = true ∧ 2 ≤ t then PersonalState.communion else .excluded) ≠ .ceased
    simp
  have declines : IrrevocableLibertarianRefusal k := by
    refine ⟨0, rfl, rfl, fun t ht => ?_⟩
    simp [k, refusalHistory, Nat.ne_of_gt ht]
  refine ⟨⟨17, encounter, inner, h, k⟩, rfl, (f.raised_iff ..).2 rfl, knowing, endures,
    ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, effective_persuasion_reconciles persuaded,
    ⟨⟨rfl, rfl, Iff.rfl, ?_⟩, enduring, free_refusal_precludes_reconciliation declines⟩, rfl, rfl⟩
  intro t ht
  obtain rfl := Nat.eq_zero_of_le_zero ht
  exact ⟨rfl, rfl, rfl⟩

theorem grave_refusal_witness (f : Framework) : ∃ c : GraveRefusal, c.Verdict f := by
  obtain ⟨s, hs⟩ := abused_seeker_witness
  obtain ⟨c, _, hc⟩ := grave_refusal_witness_at f s.otherAccess hs.knowingAlternative.2
  exact ⟨c, hc⟩

/-- Keep the actual act, initial judgment, debt and life of the subject fixed.
Sustenance alone leaves an enduring, unreconciled history available. -/
theorem grave_refusal_continuance_countermodel :
    ∃ restored excluded : MoralHistory, AgreesThrough restored excluded 0 ∧
      restored.acts 0 = some graveAct ∧ UnendingOntologicalSustenance excluded ∧
      EventualReconciliation restored ∧ ¬ EventualReconciliation excluded := by
  obtain ⟨c, h⟩ := grave_refusal_witness framework
  exact ⟨_, _, h.alternative.1, h.refusalRecorded.2, h.alternative.2.1, h.preferredOutcome, h.alternative.2.2⟩

theorem grave_refusal_leaves_universal_restoration_open {c : GraveRefusal} {f : Framework}
    (h : c.Verdict f) :
    ∃ preferred rival : ℕ → MoralHistory, preferred c.subject = c.history ∧ rival c.subject = c.comparison ∧
      (∀ p ≠ c.subject, preferred p = rival p) ∧ (∀ p, UnendingOntologicalSustenance (rival p)) ∧
      UR (toHistory preferred) ∧ ¬ UR (toHistory rival) := by
  let rival := fun p => if p = c.subject then c.comparison else c.history
  have atSubject : rival c.subject = c.comparison := by simp [rival]
  refine ⟨fun _ => c.history, rival, rfl, atSubject, fun p hp => by simp [rival, hp], ?_,
    fun _ => (settles_toHistory_iff ..).2 h.preferredOutcome, ?_⟩
  · intro p
    by_cases hp : p = c.subject
    · simpa [rival, hp] using h.alternative.2.1
    · simpa [rival, hp] using h.continues
  · intro universal
    have healed := (settles_toHistory_iff rival c.subject .communion).1 (universal c.subject)
    exact h.alternative.2.2 (atSubject ▸ healed)

/-! ## 9. A sentient animal whose life was devastated -/

open DDF.SufferingAndHiddenness (Animal AnimalGood AnimalHistory animalRenewal)
open CommunityMember (injuredAnimal conspecific CommunityRecoveryIndicators observedCare)

structure DevastatedAnimal where
  unrepaired : WelfareHistory CommunityMember
  repaired : WelfareHistory CommunityMember
  /-- A feasible act of present care, indexed by the recipient and the good supplied. -/
  relief : Animal → AnimalGood → ℕ

/-- In this test a mobility aid is available for the injured fawn at no competing
cost. The care criterion requires actual provision to its bearer. -/
def OffersFawnCare (relief : Animal → AnimalGood → ℕ) : Prop := 0 < relief .fawn .mobility

structure DevastatedAnimal.Verdict (c : DevastatedAnimal) : Prop where
  samePublicGains : CommunityRecoveryIndicators c.unrepaired observedCare 1 ∧
    CommunityRecoveryIndicators c.repaired observedCare 1
  sameLoss : c.unrepaired.loss injuredAnimal = 1 ∧ c.repaired.loss injuredAnimal = 1
  careNow : OffersFawnCare c.relief
  otherOnlyFails : ¬ OffersFawnCare (fun a g => if a = .herdMate then c.relief a g else 0)
  openWithoutPremise : ¬ (animalRenewal c.unrepaired).Answered .fawn .mobility ∧
    ¬ (animalRenewal c.unrepaired).IndividualConsummation
  contestedPremiseRealized : (animalRenewal c.repaired).IndividualConsummation
  ownRestoration : (animalRenewal c.repaired).restoredInRenewal .fawn .mobility

theorem devastated_animal_witness : ∃ c : DevastatedAnimal, c.Verdict := by
  obtain ⟨a, b, ga, gb, la, lb, short, paid⟩ := CommunityMember.sentient_loss_is_nonfungible 1 zero_lt_one
  have injury : (animalRenewal a).injured .fawn .mobility :=
    ⟨rfl, la ▸ zero_lt_one⟩
  have noAnswer : ¬ (animalRenewal a).Answered .fawn .mobility := by
    rintro (fed | restored)
    · cases fed.2.1
    · exact short restored.2.2.2
  have eachAnimal : (animalRenewal b).IndividualConsummation := by
    rintro _ who good ⟨rfl, hurt⟩
    cases good with
    | mobility => exact Or.inr ⟨rfl, rfl, paid⟩
    | nourishment =>
      obtain ⟨_, absent, _⟩ := hurt
      cases absent
  let c : DevastatedAnimal := ⟨a, b, fun _ _ => 1⟩
  refine ⟨c, ⟨ga, gb⟩, ⟨la, lb⟩, Nat.zero_lt_one, Nat.lt_irrefl 0, ⟨noAnswer, ?_⟩, eachAnimal, ?_⟩
  · exact fun all => noAnswer (all trivial .fawn .mobility injury)
  · exact (animalRenewal b).renewal_reaches_unhealed_loss eachAnimal trivial
      ⟨rfl, paid.1⟩ (fun fed => AnimalGood.noConfusion fed.2.1)

theorem animal_aggregate_countermodel :
    ∃ c : DevastatedAnimal, c.Verdict ∧
      (animalRenewal c.unrepaired).flourishing .herdMate ∧
      (animalRenewal c.unrepaired).ecosystemRecovered ∧
      (animalRenewal c.unrepaired).creationRenewed ∧ ¬ (animalRenewal c.unrepaired).Answered .fawn .mobility := by
  obtain ⟨c, h⟩ := devastated_animal_witness
  obtain ⟨_, _, _, _, _, ecosystem, thriving⟩ := h.samePublicGains.1
  exact ⟨c, h, ⟨rfl, thriving⟩, ecosystem, trivial, h.openWithoutPremise.1⟩

/-! ## 10. A corrupt institution with some valuable work -/

open DDF.FormationAndCRM.Mediation
open DDF.Reality.InstitutionsPowerAndAccountability (ReviewLever)

/-- The public record can outlive the operating office. An entry for meals
counts portions actually received by a named neighbor. -/
structure ServiceReceipt where
  worker : ℕ
  neighbor : ℕ
  portionsReceived : ℕ
  deriving DecidableEq

structure OfficeArchive where
  operating : Option (Institution ℕ)
  meals : List ServiceReceipt
  suppressedClaims : List (ℕ × Obligation ℕ)

def OfficeArchive.close (a : OfficeArchive) : OfficeArchive := {a with operating := none}

def OfficeArchive.valuable (a : OfficeArchive) (r : ServiceReceipt) : Prop :=
  r ∈ a.meals ∧ 0 < r.portionsReceived ∧ r.worker ≠ r.neighbor

structure CorruptInstitution where
  board : Institution ℕ
  meal : ServiceReceipt
  members : ℕ → MoralHistory

def CorruptInstitution.archive (c : CorruptInstitution) : OfficeArchive :=
  ⟨some c.board, [c.meal], if c.board.rule = .suppressClaim then
    [(c.board.holder .board, c.board.toObligation)] else []⟩

/-- Personal resurrection is predicated only of the personal bearer of a referent. -/
def PersonalPromise (f : Framework) (s : Referent ℕ) : Prop :=
  ∃ p, personalBearer s = some p ∧ f.Raised p (f.raisedBody p)

structure CorruptInstitution.Verdict (c : CorruptInstitution) (f : Framework) : Prop where
  corrupt : AdministrativeCorruption c.board
  closed : c.archive.operating = some c.board ∧ c.archive.close.operating = none
  membersRemain : ∀ o, UnendingOntologicalSustenance (c.members (c.board.holder o)) ∧
    PersonalPromise f (.soul (c.board.holder o))
  noInstitutionalResurrection : ¬ PersonalPromise f (.institution c.board)
  workAssessed : c.meal.worker = c.board.holder .steward ∧
    c.archive.valuable c.meal ∧ c.archive.close.valuable c.meal
  liabilityRemains : (c.board.holder .board, c.board.toObligation) ∈ c.archive.close.suppressedClaims
  recusal : c.board.holder .board ≠ c.board.holder .reviewer
  budgetCapture : (reviewRights c.board).BudgetControl (c.board.holder .board) c.board.claimant
  reviewFails : ¬ (reviewRights c.board).IndependentAccountability (c.board.holder .board) c.board.claimant

theorem corrupt_institution_witness (f : Framework) : ∃ c : CorruptInstitution, c.Verdict f := by
  let i : Institution ℕ := {
    officeId := ⟨4⟩, claimId := ⟨9⟩, claimant := 22, owed := .hearing, exhibits := [1]
    originalReport := true, correctionOnFile := true, medium := .writtenRecord, rule := .suppressClaim
    holder := fun | .board => 20 | .reviewer => 21 | .archivist => 23 | .steward => 24
    reviewExposure := {.budget}, authorizedRemedy := false, funded := true, accessible := true
    received := false }
  let c : CorruptInstitution := ⟨i, ⟨24, 22, 2⟩, fun _ => afterJudgment .communion⟩
  have veto : (reviewRights i).BudgetControl (i.holder .board) i.claimant := by
    refine ⟨⟨i.holder .reviewer, ?_⟩, fun _ _ => ?_⟩ <;> simp [reviewRights, i]
  have captured := (reviewRights i).control_collapses_accountability (i.holder .board) i.claimant
    (Or.inl veto)
  refine ⟨c, rfl, ⟨rfl, rfl⟩, ?_, ?_, ⟨rfl, ?_, ?_⟩, ?_, by decide, veto, captured.2⟩
  · intro o
    refine ⟨?_, _, rfl, (f.raised_iff ..).2 rfl⟩
    intro t
    change (if t ≤ 0 then PersonalState.excluded else .communion) ≠ .ceased
    split <;> decide
  · rintro ⟨p, bearer, _⟩
    exact institution_is_no_personal_bearer i ⟨p, Or.inl bearer⟩
  · exact ⟨List.mem_singleton_self _, by decide, by decide⟩
  · exact ⟨List.mem_singleton_self _, by decide, by decide⟩
  · exact List.mem_singleton_self _

theorem institutional_recusal_countermodel (f : Framework) :
    ∃ c : CorruptInstitution, c.Verdict f ∧ c.board.holder .board ≠ c.board.holder .reviewer ∧
      (reviewRights c.board).SelfPolicing (c.board.holder .board) c.board.claimant ∧
      ¬ PersonalPromise f (.institution c.board) := by
  obtain ⟨c, h⟩ := corrupt_institution_witness f
  exact ⟨c, h, h.recusal, ((reviewRights c.board).control_collapses_accountability _ _
    (Or.inl h.budgetCapture)).1, h.noInstitutionalResurrection⟩

/-! ## 11. A technically competent AI system -/

open DDF.MindAIAndLanguage.ArtificialInquiry
open DDF.Reality.MindModelAndArtificialAgency (observable_property_iff)

structure CompetentAI where
  measured : Candidate
  sentientAlternative : Candidate

/-- Both readings of a predicate occur at this very technical profile. -/
def CompetentAI.OpenAt (c : CompetentAI) (claim : Candidate → Prop) : Prop :=
  ∃ yes no : Candidate, yes.technical = c.measured.technical ∧
    no.technical = c.measured.technical ∧ claim yes ∧ ¬ claim no

structure CompetentAI.Verdict (c : CompetentAI) : Prop where
  measuredCapability : StrongCapability c.measured.technical
  technicalAgreement : c.measured.technical = c.sentientAlternative.technical
  experience : ¬ c.measured.experience ∧ c.sentientAlternative.experience
  standing : ¬ c.measured.standing ∧ c.sentientAlternative.standing
  agencyOpen : c.OpenAt Candidate.culpable
  graceOpen : c.OpenAt Candidate.receivesGrace

theorem competent_ai_witness : ∃ c : CompetentAI, c.Verdict := by
  obtain ⟨a, b, measured, same, nx, x, _, _, ns, s, _⟩ := capability_underdetermines_status
  let c : CompetentAI := ⟨a, b⟩
  obtain ⟨free, forced, _, _, techF, techC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, yes, no⟩ :=
    culpability_at_fixed_act a.technical
  let given := {free with gift := ⟨free.bearer, some free.bearer⟩}
  let missed := {free with gift := ⟨free.bearer, none⟩}
  refine ⟨c, measured, same, ⟨nx, x⟩, ⟨ns, s⟩, ⟨free, forced, techF, techC, yes, no⟩,
    given, missed, techF, techF, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, impossible⟩
  change none = some free.bearer at impossible
  cases impossible

theorem ai_technical_classifier_countermodel :
    ∃ c : CompetentAI, c.Verdict ∧
      ∀ claim ∈ [Candidate.experience, Candidate.standing, Candidate.culpable, Candidate.receivesGrace],
        ¬ ∃ rule : TechnicalProfile → Prop, ∀ a : Candidate, rule a.technical ↔ claim a := by
  obtain ⟨c, h⟩ := competent_ai_witness
  refine ⟨c, h, fun claim mem classifier => ?_⟩
  have splitAt : c.OpenAt claim := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨_, _, h.technicalAgreement.symm, rfl, h.experience.2, h.experience.1⟩
    · exact ⟨_, _, h.technicalAgreement.symm, rfl, h.standing.2, h.standing.1⟩
    · exact h.agencyOpen
    · exact h.graceOpen
  obtain ⟨yes, no, ty, tn, holds, fails⟩ := splitAt
  exact fails (((observable_property_iff Candidate.technical claim).1 classifier yes no
    (ty.trans tn.symm)).1 holds)

/-! ## 12. An admirable act by someone who does not confess Christ -/

/-- Public evidence of the act includes the need and the food the neighbor received. -/
structure NeighborAct where
  agent : ℕ
  neighbor : ℕ
  needed : ℕ
  received : ℕ
  confessesChrist : Bool
  deriving DecidableEq

def NeighborAct.MeetsNeed (a : NeighborAct) : Prop :=
  a.agent ≠ a.neighbor ∧ 0 < a.needed ∧ a.needed ≤ a.received

structure AdmirableAct where
  observed : NeighborAct
  /-- Two accounts of the agent's response to Christ's address. -/
  encounter : Bool → ℕ → Encounter

def AdmirableAct.FinalParticipation (c : AdmirableAct) (reading : Bool) : Prop :=
  ∃ k, ∀ t ≥ k, SavingParticipation (c.encounter reading t)

structure AdmirableAct.Verdict (c : AdmirableAct) (f : Framework) : Prop where
  goodAcknowledged : c.observed.MeetsNeed
  noConfession : c.observed.confessesChrist = false
  beforeRecognition : SavingParticipation (c.encounter true 0) ∧
    ¬ ExplicitRecognition (c.encounter true 0)
  laterRecognition : SavingParticipation (c.encounter true 1) ∧ ExplicitRecognition (c.encounter true 1)
  actualAddress : (c.encounter true 0).context.env.actual = .addressed
  noOtherSavingCause : ∀ score, ¬ f.admission.admits false score
  judgmentOpen : c.FinalParticipation true ∧ ¬ c.FinalParticipation false

theorem admirable_act_witness (f : Framework) : ∃ c : AdmirableAct, c.Verdict f := by
  obtain ⟨visit, _, _, early, unidentified, later, known, _⟩ :=
    DDF.SufferingAndHiddenness.participation_can_precede_recognition
  let trace (reading : Bool) (t : ℕ) : Encounter :=
    let e := if t = 0 then visit 0 else visit 1
    if reading then e else {e with reply := ⟨none, .defer⟩}
  let c : AdmirableAct := ⟨⟨30, 31, 1, 1, false⟩, trace⟩
  refine ⟨c, ⟨(by decide : (30 : ℕ) ≠ 31), Nat.zero_lt_one, le_rfl⟩, rfl,
    ⟨early, unidentified⟩, ⟨later, known⟩,
    DDF.SufferingAndHiddenness.reception_is_of_an_actual_address early,
    fun score => (achievement_never_purchases_saving_belonging f.admission score 0).2.1, ?_⟩
  constructor
  · refine ⟨1, fun t ht => ?_⟩
    have pos : t ≠ 0 := by omega
    simpa only [c, trace, pos, ite_false, ↓reduceIte] using later
  · rintro ⟨k, receives⟩
    have response := (receives k le_rfl).2.2.2
    cases response

/-- An observer may use the entire public act. The input to that judgment
is identical under the two interpretations, including the recipient's benefit. -/
theorem admirable_act_observer_countermodel (f : Framework) :
    ∃ c : AdmirableAct, c.Verdict f ∧ ¬ ∃ rule : NeighborAct → Prop,
      ∀ reading, rule c.observed ↔ c.FinalParticipation reading := by
  obtain ⟨c, h⟩ := admirable_act_witness f
  refine ⟨c, h, ?_⟩
  intro classifier
  have sameVerdict := (observable_property_iff (fun _ : Bool => c.observed) c.FinalParticipation).1
    classifier true false rfl
  exact h.judgmentOpen.2 (sameVerdict.1 h.judgmentOpen.1)

/-! ## A joint interpretation -/

structure Casebook where
  child : FaithfulChild
  convert : DeathbedConvert
  controlling : ControllingHabits
  dementia : Dementia
  injuredOffender : VictimOffender
  seeker : AbusedSeeker
  profession : AbandonedProfession
  refusal : GraveRefusal
  animal : DevastatedAnimal
  institution : CorruptInstitution
  machine : CompetentAI
  neighbor : AdmirableAct

structure Casebook.Holds (w : Casebook) (f : Framework) : Prop where
  child : w.child.Verdict f
  convert : w.convert.Verdict f
  controlling : w.controlling.Verdict
  dementia : w.dementia.Verdict f
  injuredOffender : w.injuredOffender.Verdict
  seeker : w.seeker.Verdict
  profession : w.profession.Verdict
  refusal : w.refusal.Verdict f
  animal : w.animal.Verdict
  institution : w.institution.Verdict f
  machine : w.machine.Verdict
  neighbor : w.neighbor.Verdict f
  /-- The judgment in case 8 uses the adequate-access comparison from case 6. -/
  commonRefusalEvidence : w.refusal.encounter = w.seeker.otherAccess

/-- All case data and all verdicts coexist under one choice of admission and
resurrection transport. No case can choose a different policy for itself. -/
theorem twelve_lives_under_one_framework (f : Framework) : ∃ w : Casebook, w.Holds f := by
  obtain ⟨child, h₁⟩ := faithful_child_witness f
  obtain ⟨convert, h₂⟩ := deathbed_convert_witness f
  obtain ⟨controlling, h₃⟩ := controlling_habits_witness
  obtain ⟨dementia, h₄⟩ := dementia_witness f
  obtain ⟨injured, h₅⟩ := victim_offender_witness
  obtain ⟨seeker, h₆⟩ := abused_seeker_witness
  obtain ⟨profession, h₇⟩ := abandoned_profession_witness
  obtain ⟨refusal, sharedEvidence, h₈⟩ :=
    grave_refusal_witness_at f seeker.otherAccess h₆.knowingAlternative.2
  obtain ⟨animal, h₉⟩ := devastated_animal_witness
  obtain ⟨institution, h₁₀⟩ := corrupt_institution_witness f
  obtain ⟨machine, h₁₁⟩ := competent_ai_witness
  obtain ⟨neighbor, h₁₂⟩ := admirable_act_witness f
  exact ⟨⟨child, convert, controlling, dementia, injured, seeker, profession, refusal, animal,
    institution, machine, neighbor⟩, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, sharedEvidence⟩

theorem all_twelve_lives_jointly_consistent : ∃ (f : Framework) (w : Casebook), w.Holds f :=
  ⟨framework, twelve_lives_under_one_framework framework⟩

/-- Cross-layer hinge and safeguarding witnesses tied to Cases 5, 6, 8, 9, and 10:
  - Case 8: Hinge 4 admits an unsettled oscillating life alongside communion and cessation.
  - Case 10: Passing the 12 base safeguarding contracts still admits silent refusal and
    indefinite provisional freezes without `StrengthenedSuite`. -/
theorem twelve_lives_hinge_and_safeguarding_boundaries :
    (∃ w : DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.World Bool,
      DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.SharedCore w ∧
      DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.EndlessDeliberation w ∧
      ¬ DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.UniversalReconciliation w ∧
      ¬ DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.ConditionalCessation w) ∧
    (∃ p : DDF.Meta.SafeguardingFormalVerificationSuite.SafeguardingProtocol,
      DDF.Meta.SafeguardingFormalVerificationSuite.AllTwelve p ∧
      ¬ DDF.Meta.SafeguardingFormalVerificationSuite.Contract.NonIgnoringParticipation p.engage ∧
      ∀ step deadline, ¬ DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite p step deadline) ∧
    (∀ deadline : ℕ, ∃ step : DDF.Meta.SafeguardingFormalVerificationSuite.RestrictionRule,
      (∀ c t, (step c t).review =
        (DDF.Meta.SafeguardingFormalVerificationSuite.referenceRestriction deadline c t).review) ∧
      ¬ DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite
        DDF.Meta.SafeguardingFormalVerificationSuite.referenceProtocol step deadline) :=
  ⟨⟨_, DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.oscillating_countermodel 0⟩,
   ⟨_, DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel.1,
       DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel.2.1,
       DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel.2.2.2⟩,
   fun deadline => ⟨_, DDF.Meta.SafeguardingFormalVerificationSuite.timely_reviews_can_still_freeze deadline⟩⟩

end DDF.TwelveLives
