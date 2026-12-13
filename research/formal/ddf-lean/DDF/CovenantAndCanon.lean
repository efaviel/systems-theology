import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Reality.LayeredCategories
import DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Covenant and Canon

- **Purpose:** Formal models of directive force, jurisdictional boundaries, Passover household-sharing, radiocarbon scatter, prophetic critique, and textual transmission stemmas.
- **Claims and Loci Covered:** Chapters 18 to 20 and 24 (`c18-covenant`, `c19-exile`, `c20-wisdom`, `c24-canon`); Appendix B Claims `12`, `12A`, `12B`, `54` to `60`.
- **Formal Boundaries:** Textual and historical inputs are interpretive judgments supplied externally; the proofs verify what follows deductively from them without tying comments to a frozen edition.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit` (`tip_deletion_repairs_stemma_iff_hits_crossing_triples`, `disjoint_crossing_triples_card_le`).
-/

namespace DDF.CovenantAndCanon

/-! ## Force, jurisdiction, and the later mission (12, 54, 56A) -/

inductive DirectiveForce where
  | describe | permit | restrain | prescribeRite
  | commissionUniqueJudgment | continuingMoralCommand
  deriving DecidableEq, Repr

inductive Claimant where
  | church | nation | party | ruler | privatePerson
  deriving DecidableEq, Repr

inductive Address where
  | israel (occasion : Nat)
  | later (claimant : Claimant) (occasion : Nat)
  deriving DecidableEq, Repr

/-- Identifying a unique ancient commission requires identifying its occasion.
Each other force has an independently interpreted scope. -/
def Jurisdiction : DirectiveForce → Type
  | .commissionUniqueJudgment => Nat
  | _ => Address → Prop

structure Use where
  force : DirectiveForce
  jurisdiction : Jurisdiction force

def Use.applies : Use → Address → Prop
  | ⟨.commissionUniqueJudgment, origin⟩, who => who = .israel origin
  | ⟨.describe, scope⟩, who | ⟨.permit, scope⟩, who | ⟨.restrain, scope⟩, who
  | ⟨.prescribeRite, scope⟩, who | ⟨.continuingMoralCommand, scope⟩, who => scope who

structure Passage where
  inspired : Bool
  uses : List Use

def Passage.hasForce (p : Passage) (f : DirectiveForce) : Prop :=
  ∃ u ∈ p.uses, u.force = f

/-- The same civil restraint would govern national action at every later occasion. -/
def Passage.timelessCivilBlueprint (p : Passage) : Prop :=
  ∃ u ∈ p.uses, u.force = .restrain ∧ ∀ t, u.applies (.later .nation t)

/-- A restriction with a real original jurisdiction refutes both universal
inferences from inspiration. The failure persists for a text that regulates conduct. -/
theorem inspiration_does_not_determine_force :
    ∃ p : Passage, p.inspired = true ∧
      (∃ u ∈ p.uses, u.force = .restrain ∧ u.applies (.israel 0)) ∧
      ¬ p.hasForce .continuingMoralCommand ∧ ¬ p.timelessCivilBlueprint := by
  let u : Use := ⟨.restrain, fun who => who = .israel 0⟩
  refine ⟨⟨true, [u]⟩, rfl, ⟨u, by simp, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨v, hv, hf⟩
    obtain rfl : v = u := List.mem_singleton.mp hv
    cases hf
  · rintro ⟨v, hv, _, hall⟩
    obtain rfl : v = u := List.mem_singleton.mp hv
    exact Address.noConfusion (hall 0)

inductive Task where
  | teach | baptize | executeDevotedJudgment
  deriving DecidableEq, Repr

/-- Exegesis supplies the reading and its original address. Inspiration is
deliberately insufficient evidence of such an address (c19-boundary). -/
def Passage.directs (p : Passage) (f : DirectiveForce) (who : Address) : Prop :=
  ∃ u ∈ p.uses, u.force = f ∧ u.applies who

/-- A single passage can prescribe a bounded rite and teach an enduring good.
Separating the two uses avoids imposing the historical rite at every address. -/
theorem overlapping_uses_need_not_share_scope :
    ∃ p : Passage, p.inspired = true ∧ p.directs .prescribeRite (.israel 0) ∧
      (∀ who, p.directs .continuingMoralCommand who) ∧
      ∀ c t, ¬ p.directs .prescribeRite (.later c t) := by
  let rite : Use := ⟨.prescribeRite, fun who => who = .israel 0⟩
  let duty : Use := ⟨.continuingMoralCommand, fun _ => True⟩
  refine ⟨⟨true, [rite, duty]⟩, rfl, ⟨rite, by simp, rfl, rfl⟩,
    fun _ => ⟨duty, by simp, rfl, trivial⟩, ?_⟩
  intro c t
  simp [Passage.directs, Use.applies, rite, duty]

def boundedCommission (origin : Nat) : Passage :=
  ⟨true, [⟨.commissionUniqueJudgment, origin⟩]⟩

/-- A passage can carry several grants and other uses. Execution at an address
requires a grant for that very occasion among the uses actually identified. -/
theorem judgment_jurisdiction_iff (p : Passage) (who : Address) :
    p.directs .commissionUniqueJudgment who ↔
      ∃ origin : Nat, ⟨.commissionUniqueJudgment, origin⟩ ∈ p.uses ∧ who = .israel origin := by
  constructor
  · rintro ⟨⟨force, scope⟩, member, same, applies⟩
    change force = .commissionUniqueJudgment at same
    subst force
    exact ⟨scope, member, applies⟩
  · rintro ⟨origin, member, address⟩
    exact ⟨⟨.commissionUniqueJudgment, origin⟩, member, rfl, address⟩

theorem no_passage_transfers_ancient_jurisdiction (p : Passage) (c : Claimant) (t : Nat) :
    ¬ p.directs .commissionUniqueJudgment (.later c t) := by
  intro title
  obtain ⟨_, _, impossible⟩ := (judgment_jurisdiction_iff ..).mp title
  cases impossible

theorem bounded_address_exactly {origin : Nat} (who : Address) :
    (boundedCommission origin).directs .commissionUniqueJudgment who ↔ who = .israel origin := by
  rw [judgment_jurisdiction_iff]
  constructor
  · rintro ⟨_, member, rfl⟩
    cases List.mem_singleton.mp member
    rfl
  · exact fun address => ⟨origin, by simp [boundedCommission], address⟩

/-- Sources of public title at issue in c19-nonreuse. An alleged private
message may exist in any number but is not a public commission. This relation
models the mission among the nations, not the whole of civil or ecclesial duty. -/
inductive Commissioned (origin : Nat) (ancientGrant : Prop)
    (publicMission : Claimant → Nat → Task → Prop) : Address → Task → Prop where
  | original : ancientGrant →
      Commissioned origin ancientGrant publicMission (.israel origin) .executeDevotedJudgment
  | sent {c t act} : publicMission c t act →
      Commissioned origin ancientGrant publicMission (.later c t) act

def TeachingAndBaptism (act : Task) : Prop := act = .teach ∨ act = .baptize

/-- For every possible later mission, removing the ancient grant leaves
exactly the same later titles. Each such title needs its own public sending. -/
theorem later_title_iff_public_mission {mission : Claimant → Nat → Task → Prop}
    (origin : Nat) (grant : Prop) (c : Claimant) (t : Nat) (act : Task) :
    Commissioned origin grant mission (.later c t) act ↔ mission c t act := by
  constructor
  · intro title
    cases title with
    | sent sending => exact sending
  · exact .sent

theorem ancient_grant_not_inherited {mission : Claimant → Nat → Task → Prop}
    (origin : Nat) (grant : Prop) (c : Claimant) (t : Nat) (act : Task) :
    Commissioned origin grant mission (.later c t) act ↔
      Commissioned origin False mission (.later c t) act :=
  (later_title_iff_public_mission ..).trans (later_title_iff_public_mission ..).symm

/-- Even conceding the ancient grant makes no difference to a later claimant.
The substantive bridge is the content of the public mission Christ gave. -/
theorem categorical_christian_nonreuse {mission : Claimant → Nat → Task → Prop}
    (missionScope : ∀ c t act, mission c t act → TeachingAndBaptism act)
    (origin : Nat) (ancientGrant : Prop) (c : Claimant) (t : Nat) :
    ¬ Commissioned origin ancientGrant mission (.later c t) .executeDevotedJudgment := by
  intro title
  have sent := (later_title_iff_public_mission ..).mp title
  rcases missionScope _ _ _ sent with impossible | impossible <;> cases impossible

/-- Removing the premise about the later mission permits renewal even in
the absence of the ancient grant. Keeping the ancient grant alone never suffices. -/
theorem unrestricted_mission_allows_fresh_grant (origin : Nat) (c : Claimant) (t : Nat) :
    Commissioned origin False (fun _ _ _ => True) (.later c t) .executeDevotedJudgment ∧
      ¬ Commissioned origin True (fun _ _ _ => False) (.later c t) .executeDevotedJudgment :=
  ⟨.sent trivial, (later_title_iff_public_mission ..).mp⟩

theorem distinct_commissions_can_both_be_effective (origin : Nat) :
    let mission := fun (c : Claimant) (_ : Nat) (a : Task) =>
      c = .church ∧ TeachingAndBaptism a
    let grant := (boundedCommission origin).directs .commissionUniqueJudgment (.israel origin)
    Commissioned origin grant mission (.israel origin) .executeDevotedJudgment ∧
      (∀ t, Commissioned origin grant mission (.later .church t) .teach) ∧
      ∀ c t, ¬ Commissioned origin grant mission (.later c t) .executeDevotedJudgment := by
  exact ⟨.original ((bounded_address_exactly _).mpr rfl), fun _ => .sent ⟨rfl, Or.inl rfl⟩,
    categorical_christian_nonreuse (fun _ _ _ h => h.2) origin _⟩

/-- Two independent questions in c19-commission-warrant. If an available,
less injurious alternative preserves the identified goods, the additional
injury needs a warranted distinguishing reason. Mere restoration and public
benefit leave this comparison open. -/
structure JudgmentComparison where
  publicGood : Bool
  restoredPerson : Bool
  lessInjuriousPreservesGoods : Bool
  warrantedFurtherReason : Bool

def JudgmentComparison.passesMeansTest (j : JudgmentComparison) : Prop :=
  j.lessInjuriousPreservesGoods = true → j.warrantedFurtherReason = true

theorem public_good_and_restoration_leave_means_open :
    ∃ a b : JudgmentComparison,
      a.publicGood = true ∧ a.restoredPerson = true ∧
      b.publicGood = a.publicGood ∧ b.restoredPerson = a.restoredPerson ∧
      a.lessInjuriousPreservesGoods = true ∧ b.lessInjuriousPreservesGoods = true ∧
      a.passesMeansTest ∧ ¬ b.passesMeansTest := by
  exact ⟨⟨true, true, true, true⟩, ⟨true, true, true, false⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun h => Bool.noConfusion (h rfl)⟩

/-! ## Received witness and doctrinal refinement (12, 12A, 12B, 62)

The referent can be a structured confession carrying subject, action,
recipients and scope. Readers can construe a wording more widely than its
intended sense. Public attestation and semantic fidelity are separate inputs.
-/

structure Formulation (R : Type) where
  wording : String
  intended : R
  admits : R → Prop

inductive Medium where
  | writing | proclamation | meal | communalPractice
  deriving DecidableEq

structure Refines {R : Type} (old new : Formulation R) : Prop where
  sameReferent : new.intended = old.intended
  expresses : new.admits new.intended
  narrows : ∀ r, new.admits r → old.admits r

/-- Each link must be traceable through a public medium. The edge records
who transmitted what, independently of the judgment that its content is faithful. -/
inductive Received {R : Type} (trace : Formulation R → Medium → Formulation R → Prop)
    (source : Formulation R) : Formulation R → Prop where
  | sourceText : source.admits source.intended → Received trace source source
  | handOn {earlier later medium} : Received trace source earlier →
      trace earlier medium later → Refines earlier later → Received trace source later

theorem Received.trans {R : Type} {trace} {first middle last : Formulation R}
    (left : Received trace first middle) (right : Received trace middle last) :
    Received trace first last := by
  induction right with
  | sourceText => exact left
  | handOn _ attested faithful ih => exact .handOn ih attested faithful

open CategoryTheory DDF.Reality.LayeredCategories in
/-- The base records the referent. An arrow above it requires public transmission
between wordings which express their own intended referent. -/
def transmissionLayer {R : Type} (trace : Formulation R → Medium → Formulation R → Prop) :
    LayerSignature (Discrete R) where
  Fiber r := { f : Formulation R // f.intended = r.as ∧ f.admits f.intended }
  Preserves f g _ := Received trace f.val g.val
  identity f := .sourceText f.property.2
  compose := fun first second => first.trans second

open DDF.Reality.LayeredCategories in
def Formulation.transmissionObject {R : Type} (f : Formulation R)
    (trace : Formulation R → Medium → Formulation R → Prop)
    (expresses : f.admits f.intended) : StructuredSystem (transmissionLayer trace) :=
  ⟨⟨f.intended⟩, ⟨f, rfl, expresses⟩⟩

theorem received_chain_preserves {R : Type} {trace} {s f : Formulation R}
    (path : Received trace s f) :
    f.intended = s.intended ∧ f.admits s.intended ∧
      ∀ r, f.admits r → s.admits r := by
  induction path with
  | sourceText h => exact ⟨rfl, h, fun _ h => h⟩
  | handOn _ _ step ih =>
    have same := step.sameReferent.trans ih.1
    exact ⟨same, same ▸ step.expresses, fun r hr => ih.2.2 r (step.narrows r hr)⟩

theorem changed_gospel_excludes_faithful_transmission {R : Type} {s f : Formulation R}
    (changed : f.intended ≠ s.intended) (trace) : ¬ Received trace s f :=
  fun path => changed (received_chain_preserves path).1

/-- Claim 12 identifies the use of the founding text, 12A supplies the
public path, and 12B constrains each development. A later wording of this
commission consequently keeps its original jurisdiction, even if read aloud
by a community outside that jurisdiction. -/
theorem refinement_preserves_canonical_jurisdiction {origin : Nat} {trace}
    {source later : Formulation Use}
    (identifiedUse : source.intended ∈ (boundedCommission origin).uses)
    (publicPath : Received trace source later) :
    later.intended.force = .commissionUniqueJudgment ∧
      later.intended.applies (.israel origin) ∧ ∀ c t, ¬ later.intended.applies (.later c t) := by
  rw [(received_chain_preserves publicPath).1, List.mem_singleton.mp identifiedUse]
  exact ⟨rfl, rfl, fun _ _ h => Address.noConfusion h⟩

/-- A community can receive the ancient commission faithfully. Public title
at its own address still depends on the content of the later mission. -/
theorem received_bounded_commission_nonreuse {origin : Nat} {trace}
    {source later : Formulation Use}
    (identifiedUse : source.intended ∈ (boundedCommission origin).uses)
    (path : Received trace source later) {mission : Claimant → Nat → Task → Prop}
    (missionScope : ∀ c t act, mission c t act → TeachingAndBaptism act) :
    later.intended.force = .commissionUniqueJudgment ∧ later.intended.applies (.israel origin) ∧
      Commissioned origin (later.intended.applies (.israel origin)) mission
        (.israel origin) .executeDevotedJudgment ∧
      ∀ c t, ¬ later.intended.applies (.later c t) ∧
        ¬ Commissioned origin (later.intended.applies (.israel origin)) mission
          (.later c t) .executeDevotedJudgment := by
  obtain ⟨force, original, bounded⟩ := refinement_preserves_canonical_jurisdiction identifiedUse path
  exact ⟨force, original, .original original,
    fun c t => ⟨bounded c t, categorical_christian_nonreuse missionScope origin _ c t⟩⟩

inductive SonReading where
  | uncreatedSon | creature
  deriving DecidableEq

def confession : Formulation SonReading := ⟨"from God", .uncreatedSon, fun _ => True⟩
def oralConfession : Formulation SonReading := { confession with wording := "the Son from God" }
def nicene : Formulation SonReading :=
  ⟨"of one essence with the Father", .uncreatedSon, fun r => r = .uncreatedSon⟩

def changedConfession : Formulation SonReading :=
  { nicene with
    intended := .creature
    admits := fun r => r = .creature }

/-- In this illustrative record the oral proclamation has two public
descendants. Both use the new terminology. One changes its meaning. -/
inductive ExampleTrace : Formulation SonReading → Medium → Formulation SonReading → Prop where
  | preach : ExampleTrace confession .proclamation oralConfession
  | record : ExampleTrace oralConfession .writing nicene
  | altered : ExampleTrace oralConfession .writing changedConfession

theorem new_terms_can_strictly_clarify :
    Received ExampleTrace confession nicene ∧ nicene.wording ≠ confession.wording ∧
      confession.admits .creature ∧ ¬ nicene.admits .creature := by
  exact ⟨.handOn (.handOn (.sourceText trivial) .preach ⟨rfl, trivial, fun _ h => h⟩)
    .record ⟨rfl, rfl, fun _ _ => trivial⟩, by decide, trivial, fun h => SonReading.noConfusion h⟩

open CategoryTheory in
/-- The identity on the referent lifts along the clarification. A reverse
lift would make the stricter wording allow the creature reading again. -/
theorem nicene_clarification_lifts_only_forward :
    let earlier := confession.transmissionObject ExampleTrace trivial
    let later := nicene.transmissionObject ExampleTrace rfl
    (∃ f : earlier ⟶ later, (transmissionLayer ExampleTrace).projection.map f = 𝟙 earlier.base) ∧
      ¬ Nonempty (later ⟶ earlier) := by
  dsimp only
  constructor
  · exact ((transmissionLayer ExampleTrace).lift_iff _).2 new_terms_can_strictly_clarify.1
  · rintro ⟨back⟩
    have reverse : Received ExampleTrace nicene confession := back.property
    exact new_terms_can_strictly_clarify.2.2.2 ((received_chain_preserves reverse).2.2 .creature trivial)

structure Reception where
  communities : Nat
  generations : Nat

structure ReceivedReport (R : Type) where
  teaching : Formulation R
  reception : Reception

/-- At any breadth and duration, reception statistics coincide for a faithful
rewording and a changed confession. Even an arbitrary classifier of those
statistics cannot recover which has an apostolic transmission of this kind. -/
theorem reception_cannot_authenticate (history : Reception) :
    ExampleTrace oralConfession .writing changedConfession ∧
      ¬ ∃ verdict : Reception → Prop, ∀ report : ReceivedReport SonReading,
        report.reception = history →
        (verdict report.reception ↔ Received ExampleTrace confession report.teaching) := by
  refine ⟨.altered, ?_⟩
  rintro ⟨verdict, correct⟩
  have accepted := (correct ⟨nicene, history⟩ rfl).mpr new_terms_can_strictly_clarify.1
  have invalid := (correct ⟨changedConfession, history⟩ rfl).mp accepted
  exact changed_gospel_excludes_faithful_transmission (fun h => SonReading.noConfusion h) _ invalid

/-- Adequacy of content and protection of a particular definitive judgment
are different issues in c24-authority. Even exact agreement on every core
teaching permits accounts that disagree on that further protection. -/
structure AuthorityAccount (Teaching : Type) where
  inScripture : Teaching → Prop
  protectedDecision : Teaching → Prop

theorem adequate_content_leaves_protection_open {T : Type} (core : T → Prop)
    (question : T) :
    ∃ a b : AuthorityAccount T,
      (∀ t, a.inScripture t ↔ core t) ∧ (∀ t, b.inScripture t ↔ core t) ∧
      ¬ a.protectedDecision question ∧ b.protectedDecision question := by
  exact ⟨⟨core, fun _ => False⟩, ⟨core, fun t => t = question⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl, id, rfl⟩

/-! ## Offering, power, exile and prophetic hope (55 to 58, 65) -/

/-- In Exodus 12:3-4 the household's appetite is compared with the portions
in its animal. Several households can be assigned the same animal. -/
structure PassoverAllotment (Household Animal : Type) where
  appetite : Household → Nat
  portions : Animal → Nat
  nearest : Household → Household
  animalFor : Household → Animal

def PassoverAllotment.sharesWhenSmall {H A : Type} (m : PassoverAllotment H A) : Prop :=
  ∀ h, m.appetite h < m.portions (m.animalFor h) →
    m.nearest h ≠ h ∧ m.animalFor (m.nearest h) = m.animalFor h

/-- If one animal has one slaughtering household, both households sharing
that animal cannot each have slaughtered their own assigned animal. -/
theorem shared_passover_rules_out_separate_slaughter {H A : Type}
    {m : PassoverAllotment H A} (sharing : m.sharesWhenSmall) {h : H}
    (small : m.appetite h < m.portions (m.animalFor h)) :
    ¬ ∃ slaughterer : A → H, ∀ k, slaughterer (m.animalFor k) = k := by
  obtain ⟨distinct, shared⟩ := sharing h small
  rintro ⟨slaughterer, own⟩
  exact distinct ((own (m.nearest h)).symm.trans ((congrArg slaughterer shared).trans (own h)))

theorem two_households_can_share_one_passover_animal (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : PassoverAllotment Bool Unit, m.sharesWhenSmall ∧
      m.appetite false = a ∧ m.appetite true = b ∧ m.portions () = a + b ∧
      (∀ h, m.appetite h < m.portions (m.animalFor h)) ∧
      ¬ ∃ slaughterer : Unit → Bool, ∀ h, slaughterer (m.animalFor h) = h := by
  let m : PassoverAllotment Bool Unit :=
    ⟨fun h => if h then b else a, fun _ => a + b, Bool.not, fun _ => ()⟩
  have sharing : m.sharesWhenSmall := by
    intro h _
    cases h <;> exact ⟨fun same => Bool.noConfusion same, rfl⟩
  have small : ∀ h, m.appetite h < m.portions (m.animalFor h) := by
    intro h
    cases h <;> simp [m] <;> omega
  exact ⟨m, sharing, rfl, rfl, rfl, small,
    shared_passover_rules_out_separate_slaughter sharing (small false)⟩

inductive Offering where
  | burnt | grain | peace | purification | reparation
  deriving DecidableEq

inductive OfferingAct where
  | burnPortion | shareMeal | restoreProperty
  deriving DecidableEq

/-- Selected obligations in ordinary cases, with the last column restricted
to reparation for wrongful retention (c18-offerings). This is a projection,
not a complete inventory of the rites or their theological effects. -/
def requiredAct (o : Offering) (a : OfferingAct) : Prop :=
  match a with
  | .burnPortion => True
  | .shareMeal => o = .peace
  | .restoreProperty => o = .reparation

theorem generic_altar_action_loses_obligations :
    requiredAct .peace .burnPortion ∧ requiredAct .reparation .burnPortion ∧
      ¬ ∃ rule : OfferingAct → Prop, ∀ o a, rule a ↔ requiredAct o a := by
  refine ⟨trivial, trivial, ?_⟩
  rintro ⟨rule, h⟩
  have hMeal := (h .peace .shareMeal).mpr rfl
  exact Offering.noConfusion ((h .reparation .shareMeal).mp hMeal)

inductive GrainOccasion where
  | ordinaryFlour | jealousy | flourPurification | firstProducePresentation
  deriving DecidableEq

def GrainOccasion.offering : GrainOccasion → Offering
  | .flourPurification => .purification
  | _ => .grain

inductive GrainIngredient where
  | oil | frankincense | honey
  deriving DecidableEq

inductive IngredientRule where
  | required | permitted | forbidden
  deriving DecidableEq

def IngredientRule.allows : IngredientRule → Bool → Prop
  | .required, used => used = true
  | .permitted, _ => True
  | .forbidden, used => used = false

/-- These entries cover Lev 2:1, 2:11-12, 5:11 and Num 5:15. The permission for
honey concerns first produce presented away from the altar. A missing entry
records that this table supplies no ruling on that pair. -/
def ingredientRule : GrainOccasion → GrainIngredient → Option IngredientRule
  | .ordinaryFlour, .oil | .ordinaryFlour, .frankincense => some .required
  | .jealousy, .oil | .jealousy, .frankincense => some .forbidden
  | .flourPurification, .oil | .flourPurification, .frankincense => some .forbidden
  | .firstProducePresentation, .honey => some .permitted
  | _, _ => none

theorem grain_alone_does_not_determine_ingredients (i : GrainIngredient)
    (ingredient : i = .oil ∨ i = .frankincense) :
    ingredientRule .ordinaryFlour i = some .required ∧
      ingredientRule .jealousy i = some .forbidden ∧
      ¬ ∃ compliant : Bool → Prop, ∀ o r used,
        ingredientRule o i = some r → (compliant used ↔ r.allows used) := by
  obtain ⟨ordinary, jealousy⟩ :
      ingredientRule .ordinaryFlour i = some .required ∧
      ingredientRule .jealousy i = some .forbidden := by
    rcases ingredient with rfl | rfl <;> exact ⟨rfl, rfl⟩
  refine ⟨ordinary, jealousy, ?_⟩
  rintro ⟨_, correct⟩
  have used := (correct _ _ true ordinary).2 rfl
  exact Bool.noConfusion ((correct _ _ true jealousy).1 used)

theorem first_produce_permits_honey :
    ∃ rule, ingredientRule .firstProducePresentation .honey = some rule ∧
      rule.allows true ∧ rule.allows false :=
  ⟨.permitted, rfl, trivial, trivial⟩

/-- The poor person's flour purification offering and the jealousy offering
have the same recorded ingredient rulings and belong to distinct rites. -/
theorem ingredient_rulings_do_not_identify_the_offering :
    GrainOccasion.flourPurification.offering = .purification ∧
      GrainOccasion.jealousy.offering = .grain ∧
      (∀ i, ingredientRule .flourPurification i = ingredientRule .jealousy i) ∧
      ¬ ∃ classify : (GrainIngredient → Option IngredientRule) → Offering,
        ∀ o, classify (ingredientRule o) = o.offering := by
  have same : ∀ i, ingredientRule .flourPurification i = ingredientRule .jealousy i := by
    intro i
    cases i <;> rfl
  refine ⟨rfl, rfl, same, ?_⟩
  rintro ⟨classify, correct⟩
  exact Offering.noConfusion ((correct .flourPurification).symm.trans
    ((congrArg classify (funext same)).trans (correct .jealousy)))

/-- Payment is the amount returned to the injured neighbor. Exact rational
units keep the fifth meaningful even for a principal smaller than five. -/
def restitutionDue (principal : ℚ) : ℚ := principal + principal / 5

def restitutionOutstanding (principal returned : ℚ) : ℚ :=
  max 0 (restitutionDue principal - returned)

def RestitutionPaid (principal returned : ℚ) : Prop := restitutionDue principal ≤ returned

theorem reparation_includes_the_original_loss (principal : ℚ) (positive : 0 < principal) :
    restitutionOutstanding principal principal = principal / 5 ∧
      0 < restitutionOutstanding principal principal ∧ ¬ RestitutionPaid principal principal ∧
      ∀ extra, RestitutionPaid principal (principal + extra) ↔ principal / 5 ≤ extra := by
  have fifth : 0 < principal / 5 := div_pos positive (by decide)
  have balance : restitutionOutstanding principal principal = principal / 5 := by
    simp [restitutionOutstanding, restitutionDue, fifth.le]
  exact ⟨balance, balance ▸ fifth, by simpa [RestitutionPaid, restitutionDue] using fifth,
    fun _ => add_le_add_iff_left _⟩

open DDF.Foundations.ResourceAllocationAndFairness (Pipeline) in
/-- A ledger assessed for the full reparation can record a principal-only
receipt. Its funding shortfall and its delivery shortfall sum to the unpaid fifth. -/
theorem principal_only_receipt_leaves_a_pipeline_gap (ledger : Pipeline ℚ) {principal : ℚ}
    (positive : 0 < principal) (assessed : ledger.entitled = restitutionDue principal)
    (receipt : ledger.delivered = principal) :
    ledger.allocationGap + ledger.deliveryGap = principal / 5 ∧
      (0 < ledger.allocationGap ∨ 0 < ledger.deliveryGap) ∧
      ¬ RestitutionPaid principal ledger.delivered := by
  have gap : ledger.totalGap = principal / 5 := by
    simp [Pipeline.totalGap, assessed, receipt, restitutionDue]
  refine ⟨ledger.totalGap_eq.symm.trans gap, ledger.totalGap_pos_iff.mp ?_, ?_⟩
  · rw [gap]
    exact div_pos positive (by decide)
  · rw [receipt]
    exact (reparation_includes_the_original_loss principal positive).2.2.1

/-- Washing and waiting can restore ritual access after ordinary impurity
without a change in personal culpability (c18-purity). -/
structure SanctuaryVisit where
  ordinaryImpurity : Bool
  washAndWaitCompleted : Bool
  personalOffense : Bool

def SanctuaryVisit.purifiedForAccess (v : SanctuaryVisit) : Prop :=
  v.ordinaryImpurity = false ∨ v.washAndWaitCompleted = true

theorem restored_ritual_access_does_not_require_prior_offense :
    ∃ before after : SanctuaryVisit,
      ¬ before.purifiedForAccess ∧ after.purifiedForAccess ∧
      before.personalOffense = false ∧ after.personalOffense = before.personalOffense := by
  refine ⟨⟨true, false, false⟩, ⟨true, true, false⟩, ?_, Or.inr rfl, rfl, rfl⟩
  rintro (h | h) <;> cases h

structure PublicLife where
  returnedToLand : Bool
  holdsPower : Bool
  observesFestival : Bool
  honestJudgment : Bool
  protectsPoor : Bool

def PublicLife.justRule (s : PublicLife) : Prop :=
  s.honestJudgment = true ∧ s.protectsPoor = true

/-- Geographic return, political success, and liturgical observance coincide
in both cases. No verdict using just those three signs detects the injustice
in the second community (c19-worship, c19-debt, c19-return-prophets). -/
theorem visible_success_cannot_certify_just_rule :
    ¬ ∃ judge : Bool → Bool → Bool → Prop, ∀ s : PublicLife,
      judge s.returnedToLand s.holdsPower s.observesFestival ↔ s.justRule := by
  rintro ⟨judge, h⟩
  let fair : PublicLife := ⟨true, true, true, true, true⟩
  let exploitative := { fair with protectsPoor := false }
  have accepted := (h fair).mpr ⟨rfl, rfl⟩
  exact Bool.noConfusion ((h exploitative).mp accepted).2

/-- An accusation needs an actual transaction fitting the charge. Anger and
party allegiance can accompany contrary evidence (c19-worship, c19-false-peace). -/
theorem outrage_and_party_do_not_warrant_an_accusation :
    ¬ ∃ verdict : Bool → Bool → Prop, ∀ (angry partisan tookBribe : Bool),
      verdict angry partisan ↔ tookBribe = true := by
  rintro ⟨verdict, correct⟩
  have upheld := (correct true true true).mpr rfl
  exact Bool.noConfusion ((correct true true false).mp upheld)

/-- For opposite evaluations to conflict they must concern the same deed
under the same description (c19-command, Jezreel). The text supplies the
evaluations. Identifying their objects is an additional exegetical judgment. -/
theorem opposite_verdicts_require_identical_object_for_conflict {Deed : Type}
    (praised blamed : Deed) :
    (∃ verdict : Deed → Prop, verdict praised ∧ ¬ verdict blamed) ↔ praised ≠ blamed := by
  constructor
  · rintro ⟨verdict, hp, hb⟩ rfl
    exact hb hp
  · intro distinct
    exact ⟨fun d => praised = d, rfl, distinct⟩

inductive PeaceReading where
  | sparedJerusalemsDisaster | nonviolentDeath

def PeaceReading.fits : PeaceReading → Nat → Nat → Bool → Prop
  | .sparedJerusalemsDisaster, death, disaster, _ => death < disaster
  | .nonviolentDeath, _, _, killed => killed = false

/-- Josiah's death before Jerusalem's destruction satisfies Huldah's timing
clause. The observations distinguish two readings of gathering in peace. -/
theorem josiah_timing_leaves_the_peace_reading_open {death disaster : Nat}
    (timing : death < disaster) :
    PeaceReading.sparedJerusalemsDisaster.fits death disaster true ∧
      ¬ PeaceReading.nonviolentDeath.fits death disaster true ∧
      ¬ ∃ verdict : Prop, ∀ reading : PeaceReading, reading.fits death disaster true ↔ verdict := by
  have violent : ¬ PeaceReading.nonviolentDeath.fits death disaster true :=
    fun impossible => Bool.noConfusion impossible
  refine ⟨timing, violent, ?_⟩
  rintro ⟨verdict, correct⟩
  exact violent ((correct .nonviolentDeath).2 ((correct .sparedJerusalemsDisaster).1 timing))

/-- Daniel's contrast in c19-humane-rule orders predatory and protective
rule. It leaves room for distinct historical identifications and dates. -/
structure VisionReading where
  beastEmpire : Nat
  humanDominion : Nat
  horizon : Nat
  predatory : Nat → Prop
  servesVulnerable : Nat → Prop

def VisionReading.fitsContrast (v : VisionReading) : Prop :=
  v.beastEmpire ≠ v.humanDominion ∧ v.predatory v.beastEmpire ∧
    v.servesVulnerable v.humanDominion ∧ ¬ v.predatory v.humanDominion

theorem vision_contrast_underdetermines_identification (t : Nat) :
    ∃ a b : VisionReading, a.fitsContrast ∧ b.fitsContrast ∧
      a.beastEmpire ≠ b.beastEmpire ∧ a.horizon ≠ b.horizon := by
  refine ⟨⟨0, 2, t, fun n => n < 2, fun n => n = 2⟩,
    ⟨1, 2, t+1, fun n => n < 2, fun n => n = 2⟩, ?_⟩
  simp [VisionReading.fitsContrast]

/-! ## Wisdom, psalmody, and the limits of inference (59, 60, 66) -/

/-- The worker's diligence raises production. Withholding can remove the
whole yield before the worker receives it (c20-counsel, c20-work). -/
def takeHome (diligent : Bool) (withheld : Nat) : Nat :=
  (if diligent then 2 else 0) - withheld

def ProsperityGuarantee (pay : Nat → Bool → Nat) : Prop := ∀ i, 0 < pay i true

/-- For every requested length there is a run of ordinary cases where
diligence strictly improves the worker's return, followed by one unpaid
diligent worker. Even arbitrarily long runs fail to license the guarantee. -/
theorem wisdom_pattern_is_no_individual_promise (n : Nat) :
    ∃ pay : Nat → Bool → Nat,
      (∀ i, i ≤ n → pay i false < pay i true) ∧
      pay (n+1) true = 0 ∧ ¬ ProsperityGuarantee pay := by
  let pay := fun (i : Nat) (d : Bool) => takeHome d (if i ≤ n then 0 else 2)
  have beyond : ¬ n+1 ≤ n := by omega
  have unpaid : pay (n+1) true = 0 := by simp [pay, takeHome, beyond]
  refine ⟨pay, fun i hi => ?_, unpaid, ?_⟩
  · simp [pay, hi, takeHome]
  · intro all
    have pos := all (n+1)
    omega

inductive PsalmVoice where
  | praise | lament | confession | thanksgiving | imprecation
  deriving DecidableEq

inductive PsalmContent where
  | asksForRelief | voicesJudgment | acknowledgesWrong | remembersRescue
  deriving DecidableEq

inductive Addressee where
  | god | assembly | enemyCity
  deriving DecidableEq

structure Prayer where
  voice : PsalmVoice
  content : PsalmContent
  addressee : Addressee
  reportsRelief : Bool

/-- An addressed lament may end without narrated deliverance (Psalm 88).
A wish for judgment (Psalm 137) can be voiced while public execution lies
outside the singer's remit. The two speech acts answer different questions. -/
theorem psalms_can_voice_distress_without_relief_or_executive_title
    {mission : Claimant → Nat → Task → Prop}
    (missionScope : ∀ c t act, mission c t act → TeachingAndBaptism act) :
    ∃ lament wish : Prayer,
      (lament.voice = .lament ∧ lament.addressee = .god ∧ lament.content = .asksForRelief ∧
        lament.reportsRelief = false) ∧
      (wish.voice = .imprecation ∧ wish.addressee = .enemyCity ∧ wish.content = .voicesJudgment ∧
        ∀ c t, ¬ Commissioned 0 True mission (.later c t) .executeDevotedJudgment) := by
  exact ⟨⟨.lament, .asksForRelief, .god, false⟩, ⟨.imprecation, .voicesJudgment, .enemyCity, false⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, categorical_christian_nonreuse missionScope 0 True⟩⟩

structure Heart where
  judgment : Bool
  willing : Bool
  recallsService : Bool
  feelsJoy : Bool
  allegiance : Bool

/-- Two participants can be alike in accessible memory and mood yet differ
in allegiance (c25-psalms, c25-participation-review, c25-hope). -/
theorem affect_and_recall_cannot_read_allegiance :
    ¬ ∃ readHeart : Bool → Bool → Bool, ∀ h : Heart,
      readHeart h.recallsService h.feelsJoy = h.allegiance := by
  rintro ⟨readHeart, h⟩
  have loyal := h ⟨true, true, false, false, true⟩
  have disloyal := h ⟨true, false, false, false, false⟩
  exact Bool.noConfusion (loyal.symm.trans disloyal)

/-! ## Israel, incorporation and accountable office (13, 13A, 62) -/

inductive People where
  | israel | nations
  deriving DecidableEq

structure Covenant (P : Type) where
  member : People → Prop
  owes : People → P → Prop

/-- A promise retains its named recipient and content. New recipients can
share a gift without taking the former recipient's place (c18-fulfillment). -/
def Covenant.incorporate {P : Type} (before : Covenant P) (shared : P → Prop) : Covenant P :=
  { member := fun g => before.member g ∨ g = .nations
    owes := fun g p => before.owes g p ∨ (g = .nations ∧ shared p) }

theorem incorporation_preserves_every_israel_promise {P : Type}
    (before : Covenant P) (shared : P → Prop) :
    (before.incorporate shared).member .nations ∧
      (∀ p, (before.incorporate shared).owes .israel p ↔ before.owes .israel p) ∧
      ∀ p, shared p → (before.incorporate shared).owes .nations p := by
  refine ⟨Or.inr rfl, fun p => ⟨?_, Or.inl⟩, fun _ hp => Or.inr ⟨rfl, hp⟩⟩
  rintro (original | ⟨impossible, _⟩)
  · exact original
  · cases impossible

/-- Admission alone cannot select extension over replacement. The rival
agrees on every membership judgment and on the new gift to the nations. -/
theorem promise_fidelity_is_an_independent_premise :
    ∃ before faithful displaced : Covenant Unit,
      before.owes .israel () ∧ ¬ before.member .nations ∧ faithful.member .nations ∧
      (∀ g, faithful.member g ↔ displaced.member g) ∧
      faithful.owes .nations () ∧ displaced.owes .nations () ∧
      faithful.owes .israel () ∧ ¬ displaced.owes .israel () := by
  let before : Covenant Unit := ⟨fun g => g = .israel, fun g _ => g = .israel⟩
  let faithful := before.incorporate (fun _ => True)
  let displaced : Covenant Unit := { faithful with owes := fun g _ => g = People.nations }
  exact ⟨before, faithful, displaced, rfl, fun h => People.noConfusion h,
    Or.inr rfl, fun _ => Iff.rfl, Or.inr ⟨rfl, trivial⟩, rfl, Or.inl rfl,
    fun h => People.noConfusion h⟩

/-- The Church and Christ inhabit the same carrier, so nonidentity has to
follow from their relation. Dependence here means receiving constitutive
life from a source, with self-origination excluded (c24-given). -/
theorem institutions_receiving_life_are_distinct {Entity : Type}
    (receivesFrom : Entity → Entity → Prop) (christ church office : Entity)
    (noSelfOrigin : ∀ x, ¬ receivesFrom x x)
    (throughSource : ∀ {x y z}, receivesFrom x y → receivesFrom y z → receivesFrom x z)
    (churchFromChrist : receivesFrom church christ) (officeFromChurch : receivesFrom office church) :
    church ≠ christ ∧ office ≠ christ := by
  have fromChrist := throughSource officeFromChurch churchFromChrist
  exact ⟨fun e => noSelfOrigin christ (e ▸ churchFromChrist),
    fun e => noSelfOrigin christ (e ▸ fromChrist)⟩

/-- Without the source asymmetry, transmission of dependence alone even
admits a single self-dependent entity in all three positions. -/
theorem transitivity_alone_allows_collapsed_institution :
    ∃ (rel : Unit → Unit → Prop) (christ church office : Unit),
      (∀ {x y z}, rel x y → rel y z → rel x z) ∧
      rel church christ ∧ rel office church ∧ office = christ := by
  exact ⟨fun _ _ => True, (), (), (), fun _ _ => trivial, trivial, trivial, rfl⟩

open DDF.Reality.InstitutionsPowerAndAccountability (ProvisionPipeline)
open DDF.Foundations.ResourceAllocationAndFairness (Pipeline)

/-- Entitlement, funding and household receipts are recorded for one
distribution period. A vacant office releases no funds during that period. -/
structure Distribution (Officer Household : Type) where
  assigned : Option Officer
  provision : ProvisionPipeline Household
  vacantAllocation : assigned = none → ∀ h, provision.allocated h = 0

def Distribution.served {O H : Type} (d : Distribution O H) (h : H) : Prop :=
  0 < d.provision.entitled h ∧ d.provision.FullyReached h

/-- Even a partial positive receipt implies a staffed office. The evidence
comes from the household's receipt, conservation of funds and the vacancy rule. -/
theorem actual_delivery_requires_someone_responsible {O H : Type}
    (d : Distribution O H) {h : H} (receipt : 0 < d.provision.delivered h) :
    d.assigned ≠ none := by
  intro vacant
  have funded := receipt.trans_le (d.provision.funded h)
  exact (d.vacantAllocation vacant h).not_gt funded

/-- With a live claim for each household, the audited receipt total decides
whether every household in this cohort actually received its full share. -/
theorem households_served_iff_receipts_cover_claims {O H : Type} (d : Distribution O H)
    (cohort : Finset H) (claims : ∀ h ∈ cohort, 0 < d.provision.entitled h) :
    (∀ h ∈ cohort, d.served h) ↔
      ∑ h ∈ cohort, d.provision.delivered h = ∑ h ∈ cohort, d.provision.entitled h := by
  rw [← d.provision.full_delivery_iff_total]
  exact ⟨fun all h hh => (all h hh).2, fun all h hh => ⟨claims h hh, all h hh⟩⟩

theorem staffed_office_can_fail_and_be_corrected :
    ∃ before after : Distribution Bool Bool,
      before.assigned ≠ none ∧ before.served false ∧ ¬ before.served true ∧
      before.assigned ≠ after.assigned ∧ before.provision.entitled = after.provision.entitled ∧
      before.provision.allocated = after.provision.allocated ∧
      before.provision.delivered true = 0 ∧ ∀ h, after.served h := by
  let before : Distribution Bool Bool :=
    ⟨some false, ⟨fun h => Pipeline.capped 1 1 (if h then 0 else 1) (by norm_num)
      (by split <;> norm_num) le_rfl⟩, by simp⟩
  let after : Distribution Bool Bool :=
    ⟨some true, ProvisionPipeline.faithfulDelivery (fun _ => 1) (fun _ => by norm_num), by simp⟩
  refine ⟨before, after, by decide, ⟨zero_lt_one, ?_⟩, ?_, by decide, rfl, rfl, ?_,
    fun _ => ⟨zero_lt_one, le_rfl⟩⟩
  · exact le_min le_rfl le_rfl
  · intro served
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (served.2.trans (min_le_right ..))
  · exact min_eq_right zero_le_one

inductive ReviewPower where
  | appoint | fund | holdEvidence | decideAppeal
  deriving DecidableEq

def Independent (controlled : ReviewPower → Prop) : Prop := ∀ p, ¬ controlled p

/-- Formal recusal can remove appointment and appeal control while budget
control alone still captures the review (c24-captured). -/
theorem recusal_alone_does_not_secure_review :
    ∃ captured free : ReviewPower → Prop,
      ¬ captured .appoint ∧ ¬ captured .decideAppeal ∧
      captured .fund ∧ ¬ Independent captured ∧ Independent free := by
  exact ⟨fun p => p = .fund, fun _ => False, by decide, by decide, rfl,
    fun h => h .fund rfl, fun _ h => h⟩

/-- If an unresolved report is compatible with two histories, safety can
be justified by the documented risk in both, while guilt still differs
(c24-discipline, c24-captured). No count of reports specifies a verdict. -/
structure Complaint where
  reports : Nat
  exposureContinues : Bool
  coercionOccurred : Bool

def Complaint.groundsForPrecaution (c : Complaint) : Prop :=
  0 < c.reports ∧ c.exposureContinues = true

theorem one_report_can_warrant_care_before_verdict :
    ∃ a b : Complaint, a.reports = 1 ∧ b.reports = a.reports ∧
      a.groundsForPrecaution ∧ b.groundsForPrecaution ∧
      a.coercionOccurred = true ∧ b.coercionOccurred = false := by
  exact ⟨⟨1, true, true⟩, ⟨1, true, false⟩, rfl, rfl, ⟨by decide, rfl⟩,
    ⟨by decide, rfl⟩, rfl, rfl⟩

structure CouncilDecision where
  hearsTestimony : Bool
  examinesScripture : Bool
  publishesDecision : Bool
  requiresCircumcisionForGentiles : Bool

def CouncilDecision.followsProcedure (d : CouncilDecision) : Prop :=
  d.hearsTestimony = true ∧ d.examinesScripture = true ∧ d.publishesDecision = true

/-- The Acts 15 procedure can recur in two hearings with opposed decisions.
The outcome also requires a judgment about grace and the recipients (c24-council). -/
theorem council_procedure_does_not_determine_doctrine :
    ∃ a b : CouncilDecision, a.followsProcedure ∧ b.followsProcedure ∧
      a.requiresCircumcisionForGentiles ≠ b.requiresCircumcisionForGentiles := by
  exact ⟨⟨true, true, true, false⟩, ⟨true, true, true, true⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide⟩

/-- A silence in Paul's account transfers to the visit of Acts 15 on visit
identity alone exactly when Galatians 2 describes that visit. The predicate
records what Paul mentions about a visit, independently of what was decreed. -/
theorem galatian_silence_transfers_iff_same_visit {Visit : Type} (galatians acts : Visit) :
    (∀ paulMentionsDecree : Visit → Prop,
      ¬ paulMentionsDecree galatians → ¬ paulMentionsDecree acts) ↔ galatians = acts := by
  constructor
  · intro transfer
    by_contra distinct
    exact transfer (fun visit => visit = acts) distinct rfl
  · rintro rfl _ silent
    exact silent

/-! ## An appointed act and its reception (14) -/

inductive Sign where
  | water | breadAndCup
  deriving DecidableEq

structure Encounter where
  sign : Sign
  outward : Bool
  remembers : Bool
  appointed : Bool
  promisedByChrist : Bool
  receivesThroughSpirit : Bool
  profanes : Bool
  faithfulReception : Bool

/-- This predicate concerns participation through this particular sign.
It places no limit on the Spirit's action outside the rite (c25-preparation). -/
def Encounter.communionThroughSign (e : Encounter) : Prop :=
  e.outward = true ∧ e.appointed = true ∧ e.promisedByChrist = true ∧
    e.receivesThroughSpirit = true

def Encounter.savingBenefit (e : Encounter) : Prop :=
  e.communionThroughSign ∧ e.profanes = false ∧ e.faithfulReception = true

/-- The mental rival may inspect even the sign and performance as well as
recall. It cannot recover communion from these observations alone. The second
rival promises saving benefit to every outward participant in an appointed
rite, including profanation (c25-visible, c25-presence). -/
theorem embodied_promise_separates_both_rivals (s : Sign) :
    (∃ gift ordinary misused : Encounter,
      gift.sign = s ∧ gift.remembers = false ∧ gift.savingBenefit ∧
      ordinary.sign = gift.sign ∧ ordinary.outward = gift.outward ∧
      ordinary.remembers = gift.remembers ∧ ¬ ordinary.communionThroughSign ∧
      misused.sign = s ∧ misused.profanes = true ∧
      misused.communionThroughSign ∧ ¬ misused.savingBenefit) ∧
    (¬ ∃ mental : Sign → Bool → Bool → Prop, ∀ e : Encounter,
      mental e.sign e.outward e.remembers ↔ e.communionThroughSign) ∧
    ¬ (∀ e : Encounter, e.outward = true → e.appointed = true →
      e.promisedByChrist = true → e.savingBenefit) := by
  let gift : Encounter := ⟨s, true, false, true, true, true, false, true⟩
  let ordinary := { gift with
    appointed := false
    promisedByChrist := false
    receivesThroughSpirit := false }
  let misused := { gift with profanes := true, faithfulReception := false }
  have realGift : gift.communionThroughSign := ⟨rfl, rfl, rfl, rfl⟩
  have ordinaryUse : ¬ ordinary.communionThroughSign := fun h => Bool.noConfusion h.2.1
  have abuse : ¬ misused.savingBenefit := fun h => Bool.noConfusion h.2.1
  refine ⟨⟨gift, ordinary, misused, rfl, rfl, ⟨realGift, rfl, rfl⟩, rfl, rfl, rfl,
    ordinaryUse, rfl, rfl, realGift, abuse⟩, ?_, fun automatic => abuse (automatic misused rfl rfl rfl)⟩
  rintro ⟨mental, correct⟩
  exact ordinaryUse ((correct ordinary).mp ((correct gift).mpr realGift))

/-- Holding every other recorded fact fixed isolates the bodily performance
and the promise separately. The giver can act outside this sign. -/
theorem recollection_and_material_cannot_supply_the_appointed_gift (s : Sign) :
    ∃ e : Encounter, e.remembers = true ∧ e.communionThroughSign ∧
      ¬ ({ e with outward := false } : Encounter).communionThroughSign ∧
      ¬ ({ e with promisedByChrist := false } : Encounter).communionThroughSign ∧
      ¬ ({ e with receivesThroughSpirit := false } : Encounter).communionThroughSign ∧ e.sign = s := by
  exact ⟨⟨s, true, true, true, true, true, false, true⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.2.2.1,
    fun h => Bool.noConfusion h.2.2.2, rfl⟩

/-! ## Arithmetic in the cited data

These checks use the reported inputs. They are separate from calibration,
historical identification, and causal interpretation.
-/

namespace SourceArithmetic

/-- Bruins and van der Plicht, table 1, first six rows, in radiocarbon years BP.
Each pair contains the central estimate and its reported standard error. -/
def jerichoGrains : List (Rat × Rat) :=
  [(3312, 14), (3288, 20), (3331, 18), (3312, 15), (3240, 18), (3375, 25)]

def precision (sample : Rat × Rat) : Rat := 1 / (sample.2 * sample.2)
def totalPrecision : Rat := (jerichoGrains.map precision).sum
def weightedAge : Rat :=
  (jerichoGrains.map (fun sample => sample.1 * precision sample)).sum / totalPrecision

/-- Under the independent-error inverse-variance calculation, the weighted
mean rounds to 3306 and its standard error rounds to 7 (c19-archaeology).
Squaring the positive half-year bounds keeps the calculation exact. -/
theorem jericho_weighted_age_rounds_as_reported :
    0 < totalPrecision ∧ 3305 + 1/2 < weightedAge ∧ weightedAge < 3306 + 1/2 ∧
      (13/2 : Rat) * (13/2) < 1 / totalPrecision ∧
      1 / totalPrecision < (15/2 : Rat) * (15/2) := by decide +kernel

/-- The residual variation in the six central dates, measured in reported
error units, matters if one wants to interpret the internal precision as a
complete uncertainty for a common date. -/
def grainResidualSum : Rat :=
  (jerichoGrains.map (fun s => (s.1 - weightedAge) * (s.1 - weightedAge) * precision s)).sum

theorem jericho_scatter_exceeds_five_residual_degrees :
    jerichoGrains.length - 1 = 5 ∧ 24 < grainResidualSum ∧ grainResidualSum < 25 := by
  decide +kernel

/-- Benson et al., primary STEP outcome, in the order uncertain with
study prayer, uncertain without it, and certain with it (c20-prayer-rivals). -/
def roundedPercent (events total : Nat) : Nat := (200 * events + total) / (2 * total)

theorem step_arm_counts_and_percentages :
    604 + 597 + 601 = 1802 ∧ roundedPercent 315 604 = 52 ∧
      roundedPercent 304 597 = 51 ∧ roundedPercent 352 601 = 59 ∧
      352 * 604 > 315 * 601 := by decide

theorem cycles_collection_and_trial_counts :
    7 * 7 = 49 ∧ 27 - 5 = 22 ∧ 24 + 30 + 21 + 33 = 108 := by decide

end SourceArithmetic

end DDF.CovenantAndCanon
