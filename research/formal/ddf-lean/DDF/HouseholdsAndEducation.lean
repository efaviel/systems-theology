import DDF.Foundations.StatisticalPowerAndEvidence
import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.HumanBecomingAndDevelopment
import DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
import DDF.Meta.SafeguardingFormalVerificationSuite

/-!
# Households, Education, and Beauty

- **Purpose:** Formal models of household care agreements, marital-order authority premises (`AuthorityRule`), divorce-mediator/dorm-proxy identification, apprenticeship mastery, and aesthetic reception.
- **Claims and Loci Covered:** Chapters 28 to 30 (`c28-household-translation`, `c28-constitutive-form`, `c29-education`, `c30-beauty`); Appendix B Claims `35`, `46`, `49`, and `50`.
- **Formal Boundaries:** Each occasion and lesson is indexed to one bearer on one developmental trajectory; observational paths alone leave causal mediators and normative authority bridges open.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress` (`swapped_delivery_separation`), `DDF.Extensions.CaregiverEconomicsAndTimePoverty`, `DDF.Extensions.PedagogyAndAuthenticMastery`, `DDF.Extensions.AestheticsTruthAndManipulation`.
-/

namespace DDF.HouseholdsAndEducation

open DDF.Reality.HumanBecomingAndDevelopment
open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.Foundations.StatisticalPowerAndEvidence (OutcomeTable countRate)

variable {P N C : Type}

structure Visit (P N C : Type) where
  life : DevelopmentalTrajectory P N C
  time : ℕ

def Visit.state (v : Visit P N C) := v.life.state v.time

/-- The examples reuse the developmental observations and name their bearer. -/
private noncomputable def exampleLife (p : P) (verdict : PersonalStanding Unit) :
    DevelopmentalTrajectory P Unit Unit :=
  let life := Witnesses.observedLife (fun _ => verdict)
  ⟨p, life.state, life.stage_monotone, life.nature_continues⟩

namespace Household

inductive Response where
  | noAct | imposed | chosen
  deriving DecidableEq

/-- Unit names the option of declining this particular proposal. An imposed
response records how the exit was absent, unusable, or subject to reprisal. -/
structure Occasion (P N C : Type) extends Visit P N C where
  attractedWithoutChoice : Bool
  desireFor : P → P → Prop
  response : Response
  distressed : Bool
  offer : Agreement String Unit
  hasConsentCapacity : Bool
  imposedExit : response = .imposed →
    () ∉ offer.exits ∨ () ∉ offer.usable ∨ () ∈ offer.reprisals

def UnchosenAttraction (e : Occasion P N C) := e.attractedWithoutChoice = true
def ChosenConduct (e : Occasion P N C) := e.response = .chosen
def Coercion (e : Occasion P N C) := e.response = .imposed
def Distress (e : Occasion P N C) := e.distressed = true
def Occasion.expressedAgreement (e : Occasion P N C) := e.offer.assented
def Occasion.canFreelyRefuse (e : Occasion P N C) :=
  () ∈ e.offer.exits ∧ () ∈ e.offer.usable ∧ () ∉ e.offer.reprisals
def Consent (e : Occasion P N C) := e.hasConsentCapacity = true ∧ e.offer.Free

theorem imposition_blocks_free_refusal {e : Occasion P N C} (forced : Coercion e) :
    ¬ e.canFreelyRefuse := by
  rintro ⟨offered, usable, safe⟩
  rcases e.imposedExit forced with absent | blocked | threat
  · exact absent offered
  · exact blocked usable
  · exact safe threat

theorem consent_allows_free_refusal {e : Occasion P N C} (consent : Consent e) :
    e.canFreelyRefuse := by
  obtain ⟨⟨⟩, offered, usable⟩ := consent.2.exit
  exact ⟨offered, usable, fun threat => e.offer.not_free_of_reprisal offered threat consent.2⟩

/-- The assessment identifies a particular alternative and records whether
the actor understood the claim and deliberately declined that alternative. -/
structure Attribution (e : Occasion P N C) where
  actIsWrong : Bool
  relevantUnderstanding : Bool
  alternative : TaskDemand
  noise : ℕ
  deliberatelyDeclined : Bool

noncomputable def Attribution.act {e : Occasion P N C} (a : Attribution e) : Act P := by
  classical
  exact {
    actor := e.life.bearer
    time := e.time
    alternative := a.alternative
    noise := a.noise
    wrongful := a.actIsWrong
    recognizesClaim := a.relevantUnderstanding
    deliberateRefusal := decide (ChosenConduct e) && a.deliberatelyDeclined
    freeOfCoercion := decide e.canFreelyRefuse }

def MoralResponsibility {e : Occasion P N C} (a : Attribution e) :=
  KnowingRefusalAt a.act e.state

def AttractionAlone (e : Occasion P N C) := UnchosenAttraction e ∧ e.response = .noAct

theorem attraction_alone_excludes_culpable_conduct {e : Occasion P N C} (a : Attribution e)
    (h : AttractionAlone e) : ¬ ChosenConduct e ∧ ¬ MoralResponsibility a := by
  have noChoice : ¬ ChosenConduct e := fun chosen => Response.noConfusion (h.2.symm.trans chosen)
  refine ⟨noChoice, fun blame => ?_⟩
  simpa [Attribution.act, noChoice] using blame.2.2.2.1

theorem coercion_removes_consent {e : Occasion P N C} (a : Attribution e)
    (forced : Coercion e) : ¬ Consent e ∧ ¬ MoralResponsibility a := by
  have blocked := imposition_blocks_free_refusal forced
  refine ⟨fun h => blocked (consent_allows_free_refusal h), fun blame => ?_⟩
  simpa [Attribution.act, blocked] using blame.2.2.2.2.1

private def offerToDecline (reprisals : Set Unit) : Agreement String Unit where
  facts := ∅
  material := ∅
  disclosed := ∅
  understood := True
  assented := True
  exits := Set.univ
  usable := Set.univ
  reprisals := reprisals

private noncomputable def exampleVisit : Visit Unit Unit Unit :=
  ⟨exampleLife () Witnesses.fullStanding, 0⟩

/-- Starting with a valid consent, keep every term of the proposal fixed
and add threatened reprisals. Free agreement survives exactly when the
person's option to decline is outside the newly threatened set. -/
theorem consent_possible_and_sensitive_to_reprisal :
    ∃ e : Occasion Unit Unit Unit, Consent e ∧ e.canFreelyRefuse ∧
      ∀ threats : Set Unit,
        ({ e.offer with reprisals := e.offer.reprisals ∪ threats } : Agreement String Unit).Free ↔
          () ∉ threats := by
  let e : Occasion Unit Unit Unit :=
    ⟨exampleVisit, false, fun _ _ => False, .chosen, false, offerToDecline ∅, true, by intro h; cases h⟩
  have consent : Consent e := ⟨rfl, trivial, trivial, fun _ h => h, fun _ h => h.1,
    ⟨(), trivial, trivial⟩, Set.disjoint_left.mpr (fun _ _ h => h)⟩
  refine ⟨e, consent, consent_allows_free_refusal consent, fun threats => ?_⟩
  rw [Agreement.free_add_reprisals_iff consent.2 threats]
  exact ⟨fun safe ht => Set.disjoint_left.mp safe (show () ∈ e.offer.exits from trivial) ht,
    fun safe => Set.disjoint_left.mpr (by rintro ⟨⟩ _ h; exact safe h)⟩

theorem attraction_and_distress_do_not_decide_blame :
    ∃ e f : Occasion Unit Unit Unit, ∃ a : Attribution e, ∃ b : Attribution f,
      e.toVisit = f.toVisit ∧ AttractionAlone e ∧ UnchosenAttraction f ∧ Distress e ∧ Distress f ∧
      ¬ MoralResponsibility a ∧ MoralResponsibility b := by
  let e : Occasion Unit Unit Unit :=
    ⟨exampleVisit, true, fun _ _ => False, .noAct, true, offerToDecline ∅, true, by intro h; cases h⟩
  let f : Occasion Unit Unit Unit := { e with response := .chosen, imposedExit := by intro h; cases h }
  let a : Attribution e := ⟨true, true, ⟨1, 1, 1⟩, 1, true⟩
  let b : Attribution f := ⟨true, true, ⟨1, 1, 1⟩, 1, true⟩
  have alone : AttractionAlone e := ⟨rfl, rfl⟩
  have free : f.canFreelyRefuse := ⟨trivial, trivial, id⟩
  have chosen : ChosenConduct f := rfl
  refine ⟨e, f, a, b, rfl, alone, rfl, rfl, rfl,
    (attraction_alone_excludes_culpable_conduct a alone).2, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [Attribution.act, chosen, b]
  · simp [Attribution.act, free]
  · exact ⟨by decide, by decide, by decide⟩
  · decide

/-- Both partners can desire the encounter while the person considering
refusal faces a threatened exit. Desire and assent leave that threat open. -/
theorem expressed_agreement_under_coercion :
    ∃ e : Occasion Bool Unit Unit, ∃ partner, partner ≠ e.life.bearer ∧
      e.desireFor e.life.bearer partner ∧ e.desireFor partner e.life.bearer ∧ e.expressedAgreement ∧
      Coercion e ∧ () ∈ e.offer.reprisals ∧ ¬ e.canFreelyRefuse ∧ ¬ Consent e := by
  let e : Occasion Bool Unit Unit :=
    ⟨⟨exampleLife false Witnesses.fullStanding, 0⟩, true, Ne, .imposed, false,
      offerToDecline Set.univ, true, fun _ => Or.inr (Or.inr trivial)⟩
  exact ⟨e, true, by decide, by decide, by decide, trivial, rfl, trivial, imposition_blocks_free_refusal rfl,
    fun h => e.offer.not_free_of_reprisal (x := ()) trivial trivial h.2⟩

inductive Vocation where
  | married | celibate | otherwiseUnmarried
  deriving DecidableEq

inductive Standing where
  | full | diminished
  deriving DecidableEq

structure Community (P N C : Type) where
  vocation : P → Vocation
  bearsImage : P → Prop
  lives : Lives P N C
  worth : ℝ
  basicClaims : Set C

def Community.FullStandingAt (c : Community P N C) (p : P) (t : ℕ) :=
  FullAt c.worth c.basicClaims (((c.lives p).val.state t).moralStanding)

noncomputable def Community.standing (c : Community P N C) (p : P) (t : ℕ) : Standing := by
  classical
  exact if c.FullStandingAt p t then .full else .diminished

/-- Each image bearer has an attested visit. A grounded assessment transports
that visit's worth and claims to independently chosen dates for both people. -/
theorem equal_full_standing (c : Community P N C) {g : P → N → PersonalStanding C}
    (grounded : ∀ p, Grounded (c.lives p).val g) (image : ∀ p, c.bearsImage p)
    (conferral : ∀ p, c.bearsImage p → ∃ t, c.FullStandingAt p t) (p q : P) (t u : ℕ) :
    c.standing p t = .full ∧ c.standing p t = c.standing q u := by
  have full (x : P) (i : ℕ) : c.FullStandingAt x i := by
    obtain ⟨j, hj⟩ := conferral x (image x)
    exact fullAt_all_times (grounded_standing_invariant (grounded x)) (anchor := j) hj i
  simp [Community.standing, full]

private noncomputable def exampleCommunity (v : PersonalStanding Unit) :
    Community Vocation Unit Unit :=
  ⟨id, fun _ => True, fun p => ⟨exampleLife p v, rfl⟩, 1, Set.univ⟩

theorem all_vocations_represented_with_full_standing :
    ∃ c : Community Vocation Unit Unit, ∀ v t, ∃ p q, c.vocation p = v ∧
      c.vocation q = .married ∧ c.standing p t = .full ∧ c.standing p t = c.standing q t := by
  let c := exampleCommunity Witnesses.fullStanding
  refine ⟨c, fun v t => ⟨v, .married, rfl, rfl, ?_⟩⟩
  exact equal_full_standing c (g := fun _ _ => Witnesses.fullStanding) (fun _ _ => rfl)
    (fun _ => trivial) (fun _ _ => ⟨0, rfl, Set.Subset.rfl⟩) v .married t t

/-- Removing positive conferral permits withholding even with every vocation,
image-bearing person, and trajectory assessed by a constant ground. -/
theorem image_and_invariance_without_conferral :
    ∃ c : Community Vocation Unit Unit, (∀ v, c.vocation v = v ∧ c.bearsImage v) ∧
      (∃ g, ∀ v, Grounded (c.lives v).val g) ∧ ∀ v t, c.standing v t = .diminished := by
  let c := exampleCommunity Witnesses.withheldStanding
  refine ⟨c, fun _ => ⟨rfl, trivial⟩, ⟨fun _ _ => Witnesses.withheldStanding, fun _ _ => rfl⟩, ?_⟩
  intro v t
  have lack : ¬ c.FullStandingAt v t := fun h =>
    (Witnesses.invariant_withholding_is_possible.2 t).2 (h.2 (Set.mem_univ ()))
  simp [Community.standing, lack]

/-- Glosses can take arbitrary values. The disputed scope and continuing
    rationale are separate interpretive judgments (`c28-constitutive-form`). -/
structure Reading (Word Gloss : Type) where
  gloss : Word → Gloss
  creatorJoiningReceived : Prop
  bodilyUnionUnderChrist : Prop
  prohibitionsReachFaithfulUnions : Prop
  sexedFormConstitutiveAfterCorrection : Prop

def CumulativeCase {W G} (r : Reading W G) :=
  r.creatorJoiningReceived ∧ r.bodilyUnionUnderChrist ∧
  r.prohibitionsReachFaithfulUnions ∧ r.sexedFormConstitutiveAfterCorrection

/-- Even complete agreement on word meanings leaves the normative bridge
    open. This rules out every decision rule on any one lexical gloss. -/
theorem no_single_gloss_decides_case {W G : Type} (lexicon : W → G)
    (word : W) (rule : G → Prop) :
    ¬ ∀ r : Reading W G, r.gloss = lexicon → (CumulativeCase r ↔ rule (r.gloss word)) := by
  let received : Reading W G := ⟨lexicon, True, True, True, True⟩
  let revised : Reading W G := { received with sexedFormConstitutiveAfterCorrection := False }
  intro decides
  have lexical := (decides received rfl).mp ⟨trivial, trivial, trivial, trivial⟩
  exact ((decides revised rfl).mpr lexical).2.2.2

inductive PartnerConfiguration where
  | oppositeSex | sameSex
  deriving DecidableEq

/-- Joint capacity for unassisted conception within the model's time horizon. -/
inductive ReproductiveCapacity where
  | capable | incapable
  deriving DecidableEq

structure Union where
  faithfulCovenant : Bool
  mutualGift : Bool
  partners : PartnerConfiguration
  capacity : ReproductiveCapacity
  conceptionOccurs : Bool
  capacityRequiresForm : capacity = .capable → partners = .oppositeSex
  conceptionRequiresCapacity : conceptionOccurs = true → capacity = .capable

def KinshipCriterion (u : Union) := u.faithfulCovenant = true ∧ u.mutualGift = true
def FormCriterion (u : Union) := KinshipCriterion u ∧ u.partners = .oppositeSex

private def infertileUnion : Union :=
  ⟨true, true, .oppositeSex, .incapable, false, by decide, by decide⟩

private def sameSexUnion : Union :=
  ⟨true, true, .sameSex, .incapable, false, by decide, by decide⟩

theorem rivals_diverge_even_with_shared_goods :
    ∃ infertile sameSex : Union,
      infertile.partners = .oppositeSex ∧ infertile.capacity = .incapable ∧
      sameSex.partners = .sameSex ∧ sameSex.capacity = infertile.capacity ∧
      infertile.conceptionOccurs = false ∧ sameSex.conceptionOccurs = false ∧
      FormCriterion infertile ∧ KinshipCriterion sameSex ∧ ¬ FormCriterion sameSex := by
  exact ⟨infertileUnion, sameSexUnion, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, fun h => by cases h.2⟩

theorem nonconception_leaves_capacity_open :
    ∃ a b : Union, a.partners = b.partners ∧ a.conceptionOccurs = false ∧
      b.conceptionOccurs = false ∧ a.capacity = .capable ∧ b.capacity = .incapable :=
  ⟨⟨true, true, .oppositeSex, .capable, false, by decide, by decide⟩, infertileUnion,
    rfl, rfl, rfl, rfl, rfl⟩

def AuthorityRule {W G} (r : Reading W G) (permitted : Union → Prop) :=
  CumulativeCase r → ∀ u, permitted u → FormCriterion u

/-- Conditional exclusion under the chapter's received authority rule. -/
theorem boundary_requires_interpretive_authority {W G} (r : Reading W G)
    (permitted : Union → Prop) (authority : AuthorityRule r permitted)
    (joined : CumulativeCase r) (u : Union) (configuration : u.partners = .sameSex) :
    ¬ permitted u := by
  intro allowed
  exact PartnerConfiguration.noConfusion (configuration.symm.trans (authority joined u allowed).2)

/-- Hold the entire cumulative reading fixed and apply the rival kinship
criterion. This supplies the premise-removal test for conditional exclusion. -/
theorem cumulative_reading_without_authority_allows_permission :
    ∃ r : Reading Unit Unit, ∃ u : Union, CumulativeCase r ∧ u.partners = .sameSex ∧
      KinshipCriterion u ∧ ¬ FormCriterion u ∧ ¬ AuthorityRule r KinshipCriterion := by
  let r : Reading Unit Unit := ⟨id, True, True, True, True⟩
  have joined : CumulativeCase r := ⟨trivial, trivial, trivial, trivial⟩
  have care : KinshipCriterion sameSexUnion := ⟨rfl, rfl⟩
  have lacks : ¬ FormCriterion sameSexUnion := fun h => by cases h.2
  exact ⟨r, sameSexUnion, joined, rfl, care, lacks, fun rule => lacks (rule joined _ care)⟩

/-- Permission by analogy needs a positive criterion when the cumulative
case fails. The rival policies still agree on the conditional authority rule. -/
theorem failed_case_leaves_extension_open {W G} (r : Reading W G) (failed : ¬ CumulativeCase r) :
    ∃ allow withhold : Union → Prop, ∃ u : Union, u.partners = .sameSex ∧ KinshipCriterion u ∧
      AuthorityRule r allow ∧ AuthorityRule r withhold ∧ allow u ∧ ¬ withhold u := by
  exact ⟨KinshipCriterion, FormCriterion, sameSexUnion, rfl, ⟨rfl, rfl⟩,
    fun h => (failed h).elim, fun _ _ h => h, ⟨rfl, rfl⟩, fun h => by cases h.2⟩

/-- Equal observations along a time course need not identify the causal
    mediator. The inputs are observed stigma and a possible unmeasured factor.
    The two move together observationally and can differ under intervention. -/
theorem observed_path_does_not_identify_mediator :
    ∃ viaStigma viaOther : Bool → Bool → Bool,
      (∀ exposure, viaStigma exposure exposure = viaOther exposure exposure) ∧
      viaStigma false true ≠ viaOther false true := by
  exact ⟨fun stigma _ => stigma, fun _ other => other, fun _ => rfl, by decide⟩

theorem response_identified_if_other_factor_irrelevant (response : Bool → Bool → Bool)
    (observed : ∀ b, response b b = b)
    (otherFactorIrrelevant : ∀ stigma x y, response stigma x = response stigma y) :
    ∀ stigma other, response stigma other = stigma := by
  intro s o
  exact (otherFactorIrrelevant s o s).trans (observed s)

/-- Section 6 of Johnston, Jones and Pope (NBER w33776). Each row records
which mechanisms the authors assessed for that endpoint. -/
inductive DivorceOutcome where
  | earnings | dormResidence | incarceration | mortality | teenBirth
  deriving DecidableEq

inductive Mediator where
  | income | neighborhood | parentalDistance
  deriving DecidableEq

def assessedMediators : DivorceOutcome → Finset Mediator
  | .earnings | .incarceration => {.income, .neighborhood}
  | .dormResidence => ∅
  | .mortality => {.parentalDistance}
  | .teenBirth => {.income, .neighborhood, .parentalDistance}

theorem only_teen_birth_has_all_three_analyses (o : DivorceOutcome) :
    (∀ m, m ∈ assessedMediators o) ↔ o = .teenBirth := by
  constructor
  · intro all
    cases o with
    | earnings | incarceration | dormResidence => exact absurd (all .parentalDistance) (by decide)
    | mortality => exact absurd (all .income) (by decide)
    | teenBirth => rfl
  · rintro rfl m
    cases m <;> decide

/-- Dormitory residence at ages 17 to 22 on the 2010 Census date is the proxy.
The containment assumption assigns every dorm resident to the attendance count. -/
structure CollegeCohort where
  dorm : ℕ
  otherAttendees : ℕ
  nonAttendees : ℕ

def CollegeCohort.table (c : CollegeCohort) : OutcomeTable :=
  ⟨c.dorm, 0, c.otherAttendees, c.nonAttendees⟩

theorem attendance_falls_iff_offset_lt_dorm_loss (before after : CollegeCohort) :
    after.table.target < before.table.target ↔
      (after.otherAttendees : ℤ) - before.otherAttendees < (before.dorm : ℤ) - after.dorm := by
  have law := OutcomeTable.target_lt_iff_compensation after.table before.table
  change (after.table.target < before.table.target ↔
    (after.dorm : ℤ) - before.dorm < ((before.otherAttendees : ℤ) - after.otherAttendees) +
      (0 - 0)) at law
  omega

theorem attendance_flat_iff_offset_eq_dorm_loss (before after : CollegeCohort) :
    before.table.target = after.table.target ↔
      (before.dorm : ℤ) - after.dorm = (after.otherAttendees : ℤ) - before.otherAttendees := by
  simpa [CollegeCohort.table, OutcomeTable.proxy] using
    OutcomeTable.target_eq_iff_compensation before.table after.table

theorem college_residence_and_attendance (resBefore resAfter otherBefore otherAfter : Nat)
    (fewerResidents : resAfter < resBefore) (noOffset : otherAfter ≤ otherBefore) :
    resAfter + otherAfter < resBefore + otherBefore := by
  apply (attendance_falls_iff_offset_lt_dorm_loss
    ⟨resBefore, otherBefore, 0⟩ ⟨resAfter, otherAfter, 0⟩).mpr
  dsimp
  omega

theorem residence_can_fall_at_constant_attendance :
    ∃ before after : CollegeCohort, before.table.total = after.table.total ∧ 0 < before.table.total ∧
      before.dorm = 2 ∧ after.dorm = 1 ∧ before.otherAttendees = 1 ∧ after.otherAttendees = 2 ∧
      after.table.proxy < before.table.proxy ∧ before.table.target = after.table.target := by
  refine ⟨⟨2, 1, 0⟩, ⟨1, 2, 0⟩, rfl, by decide, rfl, rfl, rfl, rfl, by decide, ?_⟩
  exact (attendance_flat_iff_offset_eq_dorm_loss _ _).mpr (by decide)

theorem attendance_rate_falls_iff_offset_lt_dorm_loss (before after : CollegeCohort)
    (sameSize : after.table.total = before.table.total) (positive : 0 < before.table.total) :
    countRate after.table.target after.table.total < countRate before.table.target before.table.total ↔
      (after.otherAttendees : ℤ) - before.otherAttendees < (before.dorm : ℤ) - after.dorm := by
  rw [← attendance_falls_iff_offset_lt_dorm_loss, countRate, countRate, sameSize,
    div_lt_div_iff_of_pos_right (by exact_mod_cast positive : (0 : ℝ) < before.table.total)]
  exact Nat.cast_lt

/-- Two age intervals, each of one time unit. Each conditional mortality risk
    is in quarters. Survivors of both intervals die at age two. With equal
    standard weights, the sum of the risks is eight times the standardized
    risk. Expected age at death is the sum of the two survival probabilities,
    expressed here in sixteenths of a time unit. -/
def lifeUnits (early late : Fin 5) := (4 - early.val) * (4 + (4 - late.val))

theorem lower_standardized_mortality_can_coexist_with_shorter_life :
    ∃ a b c d : Fin 5, a.val + b.val < c.val + d.val ∧ lifeUnits a b < lifeUnits c d :=
  ⟨2, 0, 0, 3, by decide, by decide⟩

theorem survival_order_under_age_specific_risk_order (a b c d : Fin 5)
    (earlyRisk : a.val ≤ c.val) (lateRisk : b.val ≤ d.val) : lifeUnits c d ≤ lifeUnits a b :=
  Nat.mul_le_mul (Nat.sub_le_sub_left earlyRisk 4)
    (Nat.add_le_add_left (Nat.sub_le_sub_left lateRisk 4) 4)

end Household

namespace Education

/-- The display to judge can have the right total but the wrong group sizes. -/
structure GroupingTask where
  count : ℕ
  size : ℕ
  display : List ℕ
  deriving DecidableEq

structure GroupingResponse where
  built : List ℕ
  acceptsDisplay : Bool
  usedEarlierPrompt : Bool
  deriving DecidableEq

def GroupingTask.Solved (q : GroupingTask) (r : GroupingResponse) : Prop :=
  r.built = List.replicate q.count q.size ∧
    (r.acceptsDisplay = true ↔ q.display = List.replicate q.count q.size)

/-- All dates in the assessment use the clock of the learner's trajectory. -/
structure LessonPlan (P N C : Type) extends Visit P N C where
  taught : GroupingTask
  taskClass : Finset GroupingTask
  followUp : ℕ
  accessAvailable : Bool
  demand : TaskDemand
  noise : ℕ

def LessonPlan.Accessible (p : LessonPlan P N C) :=
  p.accessAvailable = true ∧ CanAnswer p.state.toFormationState p.state.bodilyCapacity p.demand p.noise

structure Lesson (P N C : Type) extends LessonPlan P N C where
  registered : Bool
  writtenAnswer : Nat
  learnerReconstructs : Bool
  record : ℕ → GroupingTask → Option GroupingResponse

def Enrollment (l : Lesson P N C) := l.registered = true
def SupportedAgency (l : Lesson P N C) := l.Accessible ∧ l.learnerReconstructs = true

def DemonstratedAt (l : Lesson P N C) (t : ℕ) (q : GroupingTask) :=
  ∃ r, l.record t q = some r ∧ r.usedEarlierPrompt = false ∧ q.Solved r

/-- Evidence of delayed use covers the stated tasks. At least one must change
the count or group size. A missing response supplies no evidence. -/
def ActualLearningOn (l : Lesson P N C) (tasks : Finset GroupingTask) :=
  l.learnerReconstructs = true ∧ l.time < l.followUp ∧
    (∃ q ∈ tasks, q.count ≠ l.taught.count ∨ q.size ≠ l.taught.size) ∧
    ∀ q ∈ tasks, DemonstratedAt l l.followUp q

def ActualLearning (l : Lesson P N C) := ActualLearningOn l l.taskClass

private def unequalGroups : GroupingTask := ⟨3, 4, [3, 4, 5]⟩
private def fivePairs : GroupingTask := ⟨5, 2, [2, 2, 2, 2, 2]⟩
private def transferTasks : Finset GroupingTask := {unequalGroups, fivePairs}

private def reconstruct (q : GroupingTask) : GroupingResponse :=
  ⟨List.replicate q.count q.size, decide (q.display = List.replicate q.count q.size), false⟩

private def byTotal (q : GroupingTask) : GroupingResponse :=
  { reconstruct q with acceptsDisplay := decide (q.display.sum = q.count * q.size) }

private def recordOn (day : ℕ) (tasks : Finset GroupingTask) (answer : GroupingTask → GroupingResponse)
    (date : ℕ) (q : GroupingTask) : Option GroupingResponse :=
  if date = day ∧ q ∈ tasks then some (answer q) else none

private noncomputable def reconstructing : Lesson Unit Unit Unit where
  life := exampleLife () Witnesses.fullStanding
  time := 1
  taught := ⟨3, 4, [4, 4, 4]⟩
  taskClass := transferTasks
  followUp := 2
  accessAvailable := true
  demand := ⟨1, 1, 1⟩
  noise := 0
  registered := true
  writtenAnswer := 12
  learnerReconstructs := true
  record := recordOn 2 transferTasks reconstruct

private theorem learned_reconstructing : ActualLearning reconstructing := by
  refine ⟨rfl, by decide, ⟨fivePairs, by decide, Or.inl (by decide)⟩, ?_⟩
  intro q hq
  exact ⟨reconstruct q, ite_eq_left ⟨rfl, hq⟩, rfl, rfl, by simp [reconstruct]⟩

/-- Three possible records of the same accessible lesson give the answer
twelve. In the second record the learner constructs the groups and judges
the displayed groups only by their sum. -/
theorem enrollment_and_correct_answer_do_not_entail_learning :
    ∃ copy partialLearner skilled : Lesson Unit Unit Unit,
      copy.toLessonPlan = skilled.toLessonPlan ∧ partialLearner.toLessonPlan = skilled.toLessonPlan ∧
      skilled.Accessible ∧
      Enrollment copy ∧ Enrollment partialLearner ∧ Enrollment skilled ∧
      copy.writtenAnswer = 3 * 4 ∧ partialLearner.writtenAnswer = copy.writtenAnswer ∧
      skilled.writtenAnswer = copy.writtenAnswer ∧
      ¬ SupportedAgency copy ∧ SupportedAgency partialLearner ∧ SupportedAgency skilled ∧
      ¬ ActualLearning copy ∧ ¬ ActualLearning partialLearner ∧ ActualLearning skilled := by
  let copy := { reconstructing with learnerReconstructs := false, record := fun _ _ => none }
  let partialLearner := { reconstructing with record := recordOn 2 transferTasks byTotal }
  have access : reconstructing.Accessible := ⟨rfl, by decide⟩
  refine ⟨copy, partialLearner, reconstructing, rfl, rfl, access, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun h => by cases h.2), ⟨access, rfl⟩, ⟨access, rfl⟩, (fun h => by cases h.1), ?_,
    learned_reconstructing⟩
  intro learned
  obtain ⟨r, observed, _, _, fit⟩ := learned.2.2.2 unequalGroups (by decide)
  have recorded : partialLearner.record partialLearner.followUp unequalGroups =
      some (byTotal unequalGroups) := by decide
  cases Option.some.inj (recorded.symm.trans observed)
  exact (by decide : unequalGroups.display ≠ List.replicate 3 4) (fit.mp rfl)

/-- Even among enrolled learners who reconstruct with support, the plan
and the submitted number together cannot classify delayed learning. -/
theorem lesson_output_does_not_identify_learning :
    ¬ ∃ rule : LessonPlan Unit Unit Unit → ℕ → Prop,
      ∀ l : Lesson Unit Unit Unit, Enrollment l → SupportedAgency l →
        (ActualLearning l ↔ rule l.toLessonPlan l.writtenAnswer) := by
  rintro ⟨rule, classifies⟩
  obtain ⟨_, partialLearner, skilled, _, plan, _, _, enrolledPartial, enrolledSkilled, _,
    partialAnswer, skilledAnswer, _, supportedPartial, supportedSkilled, _, failed, passed⟩ :=
      enrollment_and_correct_answer_do_not_entail_learning
  have verdict := (classifies skilled enrolledSkilled supportedSkilled).mp passed
  rw [← plan, skilledAnswer.trans partialAnswer.symm] at verdict
  exact failed ((classifies partialLearner enrolledPartial supportedPartial).mpr verdict)

/-- Generalizing to an untested task fails even for the successful learner.
Moving the very same correct responses to the teaching date also loses the delay. -/
theorem delayed_evidence_has_a_scope_and_a_date :
    ∃ l : Lesson Unit Unit Unit, ∃ extra : GroupingTask, ActualLearning l ∧ extra ∉ l.taskClass ∧
      ¬ ActualLearningOn l (insert extra l.taskClass) ∧
      ∃ early : Lesson Unit Unit Unit, early.toVisit = l.toVisit ∧ early.taskClass = l.taskClass ∧
        early.followUp = early.time ∧ (∀ q, early.record early.time q = l.record l.followUp q) ∧
        ¬ ActualLearning early := by
  let extra : GroupingTask := ⟨2, 3, [3, 3]⟩
  let early := { reconstructing with followUp := 1, record := recordOn 1 transferTasks reconstruct }
  refine ⟨reconstructing, extra, learned_reconstructing, by decide, ?_,
    early, rfl, rfl, rfl, ?_, fun h => (Nat.lt_irrefl 1) h.2.1⟩
  · intro extended
    obtain ⟨r, observed, _⟩ := extended.2.2.2 extra (Finset.mem_insert_self _ _)
    have missing : reconstructing.record reconstructing.followUp extra = none := by decide
    rw [missing] at observed
    contradiction
  · intro q
    simp [early, reconstructing, recordOn]

theorem grouping_arithmetic :
    3 * 4 = (12 : Nat) ∧ 4 + 4 + 4 = 12 ∧
    [3, 4, 5].sum = (List.replicate 3 4 : List Nat).sum ∧
    [3, 4, 5] ≠ List.replicate 3 (4 : Nat) ∧
    (List.replicate 5 2 : List Nat).sum = 10 ∧ 5 + 2 ≠ (10 : Nat) := by decide

inductive Expression where
  | numeral (n : ℕ)
  | add (left right : Expression)
  | multiply (left right : Expression)
  deriving DecidableEq

def Expression.eval : Expression → ℕ
  | .numeral n => n
  | .add a b => a.eval + b.eval
  | .multiply a b => a.eval * b.eval

structure NotationAttempt where
  countedGroups : List ℕ
  intended : Expression
  written : Expression

def sumOfFiveAndTwo : Expression := .add (.numeral 5) (.numeral 2)
def productOfFiveAndTwo : Expression := .multiply (.numeral 5) (.numeral 2)

theorem notation_diagnosis (a : NotationAttempt) (faithfulRecord : a.written = a.intended)
    (counted : a.countedGroups = List.replicate 5 2) (writtenAsSum : a.written = sumOfFiveAndTwo) :
    a.intended = sumOfFiveAndTwo ∧ a.intended ≠ productOfFiveAndTwo ∧
      a.intended.eval ≠ a.countedGroups.sum := by
  rw [← faithfulRecord, writtenAsSum, counted]
  decide

/-- Both learners count ten and write the same addition. Only the second
learner intended multiplication. The record alone cannot distinguish them. -/
theorem notation_slip_can_hide_understanding :
    ∃ misconception slip : NotationAttempt,
      misconception.countedGroups = List.replicate 5 2 ∧ slip.countedGroups = misconception.countedGroups ∧
      misconception.written = sumOfFiveAndTwo ∧ slip.written = misconception.written ∧
      misconception.intended = misconception.written ∧ slip.intended = productOfFiveAndTwo ∧
      slip.intended ≠ slip.written ∧ slip.intended.eval = slip.countedGroups.sum := by
  exact ⟨⟨List.replicate 5 2, sumOfFiveAndTwo, sumOfFiveAndTwo⟩,
    ⟨List.replicate 5 2, productOfFiveAndTwo, sumOfFiveAndTwo⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

/-- A hypothetical earned award is representable, so the gift premise does work. -/
inductive Ground where
  | grace | educationalMerit
  deriving DecidableEq

/-- Both histories concern the learner on the lesson's trajectory. A missing
growth observation is distinct from an observation recording no growth. -/
structure Formation (P N C : Type) where
  lesson : Lesson P N C
  growth : ℕ → Option Bool
  savingGround : ℕ → Option Ground

def Sanctification (f : Formation P N C) (t : ℕ) := f.growth t = some true
def Salvation (f : Formation P N C) (t : ℕ) := ∃ g, f.savingGround t = some g
def EducationPurchasesSalvation (f : Formation P N C) (t : ℕ) :=
  ActualLearning f.lesson ∧ f.lesson.followUp ≤ t ∧ f.savingGround t = some .educationalMerit

def GiftPrinciple (f : Formation P N C) := ∀ t g, f.savingGround t = some g → g = .grace

theorem education_does_not_purchase_salvation (f : Formation P N C) (asGift : GiftPrinciple f) (t : ℕ) :
    ¬ EducationPurchasesSalvation f t := by
  intro purchase
  exact Ground.noConfusion (asGift t _ purchase.2.2)

theorem same_learning_different_spiritual_outcomes :
    ∃ a b : Formation Unit Unit Unit, ∃ t, a.lesson = b.lesson ∧ t = a.lesson.followUp ∧
      ActualLearning a.lesson ∧ ActualLearning b.lesson ∧ GiftPrinciple a ∧ GiftPrinciple b ∧
      a.growth t = some false ∧ ¬ Sanctification a t ∧ ¬ Salvation a t ∧
      Sanctification b t ∧ Salvation b t := by
  refine ⟨⟨reconstructing, fun _ => some false, fun _ => none⟩,
    ⟨reconstructing, fun _ => some true, fun _ => some .grace⟩, 2, rfl, rfl,
    learned_reconstructing, learned_reconstructing, ?_, ?_, rfl, (fun h => by cases h),
    ?_, rfl, .grace, rfl⟩
  · intro t g h
    cases h
  · intro t g h
    cases h
    rfl
  · rintro ⟨g, h⟩
    cases h

theorem earned_award_is_a_rival_without_gift_premise :
    ∃ f : Formation Unit Unit Unit, EducationPurchasesSalvation f f.lesson.followUp ∧
      ¬ GiftPrinciple f := by
  exact ⟨⟨reconstructing, fun _ => some false, fun _ => some .educationalMerit⟩,
    ⟨learned_reconstructing, le_rfl, rfl⟩, fun h => Ground.noConfusion (h 2 _ rfl)⟩

/-- Grace is present at the earlier visit and persists through the first
positive growth observation. The intervening history records no growth. -/
theorem grace_can_precede_observed_growth :
    ∃ f : Formation Unit Unit Unit, ∃ earlier later : ℕ, earlier = f.lesson.time ∧ earlier < later ∧
      GiftPrinciple f ∧ Salvation f earlier ∧ ¬ Sanctification f earlier ∧
      (∀ t, earlier ≤ t → t ≤ later → f.savingGround t = some .grace) ∧
      (∀ t < later, f.growth t = some false) ∧ Sanctification f later := by
  let f : Formation Unit Unit Unit :=
    ⟨reconstructing, fun t => some (decide (3 ≤ t)), fun _ => some .grace⟩
  refine ⟨f, 1, 3, rfl, by decide, ?_, ⟨.grace, rfl⟩, (fun h => by cases h),
    fun _ _ _ => rfl, ?_, rfl⟩
  · intro t g h
    exact (Option.some.inj h).symm
  · intro t ht
    simp [f, Nat.not_le_of_gt ht]

end Education

namespace Beauty

/-- Appeal is local to the encounter. Truth compares a practical access claim
    with the venue. The labor condition concerns the use of the invitation. -/
structure Invitation where
  compellingForm : Bool
  printedStepFree : Bool
  stepFreeRoute : Bool
  agreedPayHonored : Bool

def HighAestheticPower (i : Invitation) := i.compellingForm = true
def Truthful (i : Invitation) := i.printedStepFree = i.stepFreeRoute
def MorallyGoodUse (i : Invitation) := Truthful i ∧ i.agreedPayHonored = true

inductive Reception where
  | trustsAppearance | inspectsRoute

def expectedAccess (i : Invitation) : Reception → Bool
  | .trustsAppearance => i.compellingForm && i.printedStepFree
  | .inspectsRoute => i.stepFreeRoute

def TruthContact (i : Invitation) (r : Reception) :=
  Truthful i ∧ expectedAccess i r = i.stepFreeRoute

/-- For an already printed promise, accurate uptake can require a change at
    the site. The same graphic then conveys a truth, and the labor debt has
    its own condition. -/
theorem providing_promised_route_restores_truth_contact (i : Invitation)
    (force : HighAestheticPower i) (promise : i.printedStepFree = true)
    (originallyInaccessible : i.stepFreeRoute = false) :
    ¬ TruthContact i .trustsAppearance ∧
    let repaired := { i with stepFreeRoute := true }
    TruthContact repaired .trustsAppearance ∧
      (MorallyGoodUse repaired ↔ i.agreedPayHonored = true) := by
  constructor
  · intro h
    exact Bool.noConfusion (promise.symm.trans (h.1.trans originallyInaccessible))
  · have compelling : i.compellingForm = true := force
    exact ⟨⟨promise, by simp [expectedAccess, compelling, promise]⟩,
      fun h => h.2, fun paid => ⟨promise, paid⟩⟩

/-- For the very same graphic and public promise, changing the site affects
    truth, changing the pay affects justice, and checking changes uptake. -/
theorem compelling_poster_can_disclose_or_mislead :
    ∃ honest concealed unpaid : Invitation,
      HighAestheticPower honest ∧ HighAestheticPower concealed ∧ HighAestheticPower unpaid ∧
      honest.printedStepFree = concealed.printedStepFree ∧
      MorallyGoodUse honest ∧ ¬ Truthful concealed ∧ ¬ MorallyGoodUse concealed ∧
      Truthful unpaid ∧ ¬ MorallyGoodUse unpaid ∧
      expectedAccess concealed .trustsAppearance ≠ concealed.stepFreeRoute ∧
      expectedAccess concealed .inspectsRoute = concealed.stepFreeRoute := by
  refine ⟨⟨true, true, true, true⟩, ⟨true, true, false, true⟩,
    ⟨true, true, true, false⟩, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · change (true : Bool) ≠ false
    decide
  · intro h
    cases h.1
  · intro h
    cases h.2
  · decide

/-- One child imagines a river across the carpet. The rules of play can
    exercise negotiation, while externally fixed moves remove that occasion. -/
structure Game where
  imaginedRiver : Bool
  believesFloorIsWater : Bool
  enjoysPlaying : Bool
  mayReviseRulesTogether : Bool
  proposesChange : Bool

def ExercisesNegotiation (g : Game) := g.mayReviseRulesTogether = true ∧ g.proposesChange = true

theorem play_can_exercise_imagination_without_deception :
    ∃ shared directed : Game,
      shared.imaginedRiver = true ∧ directed.imaginedRiver = true ∧
      shared.believesFloorIsWater = false ∧ directed.believesFloorIsWater = false ∧
      shared.enjoysPlaying = true ∧ directed.enjoysPlaying = true ∧
      ExercisesNegotiation shared ∧ ¬ ExercisesNegotiation directed := by
  exact ⟨⟨true, false, true, true, true⟩, ⟨true, false, true, false, true⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun h => by cases h.1⟩

structure AccountOfPlay where
  encounter : Game
  personalSource : Prop
  intendedForCreature : Prop

def ReceivedAsGift (a : AccountOfPlay) :=
  a.encounter.enjoysPlaying = true ∧ a.personalSource ∧ a.intendedForCreature

/-- The Deweyan comparison (`ch:childhood-education-beauty`) grants the same
    experienced fulfillment to both accounts. The intentional source is additional. -/
theorem delight_leaves_personal_source_open :
    ∃ a b : AccountOfPlay, a.encounter = b.encounter ∧ b.encounter.enjoysPlaying = true ∧
      a.personalSource ∧ ¬ b.personalSource ∧ ReceivedAsGift a ∧ ¬ ReceivedAsGift b := by
  let game : Game := ⟨true, false, true, true, true⟩
  exact ⟨⟨game, True, True⟩, ⟨game, False, False⟩, rfl, rfl, trivial, id,
    ⟨rfl, trivial, trivial⟩, fun h => h.2.1⟩

end Beauty

/-- Household and educational safeguarding parity (`ch:households-fidelity`,
`ch:childhood-education-beauty`): passing the twelve static base safeguarding
contracts still admits silent refusal and indefinite provisional freezes unless
`StrengthenedSuite` holds. -/
theorem household_single_snapshot_misses_strengthened_safeguarding :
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

end DDF.HouseholdsAndEducation
