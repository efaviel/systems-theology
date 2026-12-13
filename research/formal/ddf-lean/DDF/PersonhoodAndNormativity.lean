import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Reality.TimeCausationAndPersistence
import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary

/-!
# Whole-Person Reception and Entrusted Obligation

- **Purpose:** Formal models of embodied, inward, and Godward personhood, unbranched bodily histories, dignity floors, and bearer-indexed obligation.
- **Claims and Loci Covered:** Chapters 13 and 14 (`c13-personhood`, `c14-obligation`); Appendix B Claims `T3`, `T5`, `2A`, `7`, `8`, `8A`, and `41`.
- **Formal Boundaries:** Biological continuation, revealed moral standing, and entrusted responsibility have distinct premises (`bodily_continuity_alone_does_not_confer_standing`).
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary` (`no_cloning`, `bystander_is_unrepaired_maximum`); bridged with `ultrafilter_duality_arrow_and_modal` in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.PersonhoodAndNormativity

open DDF.Reality.HumanBecomingAndDevelopment
open DDF.Reality.TimeCausationAndPersistence (CausalHistory RenewalStage)
open DDF.Foundations.AgencyChoiceAndIncentives (sum_lt_iff_loss_lt_others_gain)
open Relation (EqvGen ReflTransGen)

noncomputable section

inductive Dimension where
  | bodily | inward | godward
  deriving DecidableEq

/-- Edges are continuations of a living body. Two distinct contemporaneous
occurrences cannot belong to one such lineage. This is the physical premise of Claim 8. -/
structure BodilyHistory (Body : Type) extends CausalHistory Body ℕ where
  unbranched : ∀ {x y}, date x = date y → EqvGen step x y → x = y

variable {B N C : Type} {h : BodilyHistory B}

abbrev BodilyHistory.Subject (h : BodilyHistory B) := Quotient (EqvGen.setoid h.step)

def BodilyHistory.subjectOf (h : BodilyHistory B) (body : B) : h.Subject :=
  Quotient.mk _ body

theorem BodilyHistory.same_subject_of_path (h : BodilyHistory B) {x y}
    (path : ReflTransGen h.step x y) : h.subjectOf x = h.subjectOf y :=
  Quotient.sound (EqvGen.reflTransGen_le_eqvGen h.step _ _ path)

/-- A split after an identified participant cannot give both distinct successors
that participant's earlier history. The premise concerns the earlier individual. -/
theorem BodilyHistory.no_shared_predecessor (h : BodilyHistory B) {p x y}
    (contemporary : h.date x = h.date y) (distinct : x ≠ y) :
    ¬ (ReflTransGen h.step p x ∧ ReflTransGen h.step p y) := by
  rintro ⟨left, right⟩
  exact distinct (h.unbranched contemporary
    (Quotient.exact ((h.same_subject_of_path left).symm.trans (h.same_subject_of_path right))))

/-- These observations can change independently of the recorded standing verdict.
Productivity is raw output and recognition records how others treat the person. -/
structure PersonalObservations where
  predatoryOrganization : Bool
  entrustmentForfeited : Bool
  recallIntact : Bool
  inCommunion : Bool
  productivity : ℕ
  recognized : Bool
  independent : Bool
  project : Option ℕ
  deriving DecidableEq

/-- Only the initial occurrence is identified with the trajectory's bearer.
Later identifications must follow from the dated steps of the bodily history. -/
structure HumanLife (h : BodilyHistory B) (N C : Type) where
  trajectory : DevelopmentalTrajectory h.Subject N C
  bodyAt : ℕ → B
  dated : ∀ t, h.date (bodyAt t) = t
  continues : ∀ t, h.step (bodyAt t) (bodyAt (t + 1))
  initial : h.subjectOf (bodyAt 0) = trajectory.bearer
  observe : ℕ → PersonalObservations

theorem HumanLife.bodily_path (l : HumanLife h N C) {i j : ℕ} (order : i ≤ j) :
    ReflTransGen h.step (l.bodyAt i) (l.bodyAt j) := by
  induction j, order using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact ih.tail (l.continues j)

theorem HumanLife.subject_at (l : HumanLife h N C) (t : ℕ) :
    h.subjectOf (l.bodyAt t) = l.trajectory.bearer :=
  (h.same_subject_of_path (l.bodily_path (Nat.zero_le t))).symm.trans l.initial

structure HumanStage (h : BodilyHistory B) (N C : Type) where
  life : HumanLife h N C
  time : ℕ

namespace HumanStage

variable (s t : HumanStage h N C)

def body := s.life.bodyAt s.time
def bearerId := s.life.trajectory.bearer
def state := s.life.trajectory.state s.time
def capacity := s.state.cognitiveCapacity.val
def observations := s.life.observe s.time

def BodilyContinuous : Prop := ReflTransGen h.step s.body t.body

/-- Equality of personal subjects has an exact physical test, including for visits
drawn from independently supplied trajectories. -/
theorem same_bearer_iff : s.bearerId = t.bearerId ↔ EqvGen h.step s.body t.body := by
  unfold bearerId
  rw [← s.life.subject_at s.time, ← t.life.subject_at t.time]
  exact ⟨Quotient.exact, @Quotient.sound B (EqvGen.setoid h.step) s.body t.body⟩

theorem same_bearer_of_continuity (path : s.BodilyContinuous t) : s.bearerId = t.bearerId :=
  (s.same_bearer_iff t).2 (EqvGen.reflTransGen_le_eqvGen h.step _ _ path)

/-- At ordered visits, even on separately supplied trajectories, identity
requires a forward bodily path. The later visit's contemporary on the first
trajectory is fixed by the clock and the unbranched lineage. -/
theorem same_bearer_iff_bodily_continuous (order : s.time ≤ t.time) :
    s.bearerId = t.bearerId ↔ s.BodilyContinuous t := by
  refine ⟨?_, s.same_bearer_of_continuity t⟩
  intro same
  let later : HumanStage h N C := ⟨s.life, t.time⟩
  have coincide : later.body = t.body := h.unbranched
    ((s.life.dated t.time).trans (t.life.dated t.time).symm) ((later.same_bearer_iff t).mp same)
  show ReflTransGen h.step s.body t.body
  rw [← coincide]
  exact s.life.bodily_path order

end HumanStage

/-- Each description has its own source occurrence. Its attribution needs a
bodily path from that source to the visit at which the person receives. -/
structure WholeReception (s : HumanStage h N C) where
  source : Dimension → B
  provenance : ∀ d, ReflTransGen h.step (source d) s.body

def WholeReception.subject {s : HumanStage h N C} (r : WholeReception s) (d : Dimension) :=
  h.subjectOf (r.source d)

theorem WholeReception.subject_eq_bearer {s : HumanStage h N C} (r : WholeReception s)
    (d : Dimension) : r.subject d = s.bearerId :=
  (h.same_subject_of_path (r.provenance d)).trans (s.life.subject_at s.time)

theorem one_receiver (s : HumanStage h N C) (r : WholeReception s) :
    ∃! b, ∀ d, r.subject d = b :=
  ⟨s.bearerId, r.subject_eq_bearer,
    fun _ all => (all .bodily).symm.trans (r.subject_eq_bearer .bodily)⟩

theorem reception_is_not_three_subjects (s : HumanStage h N C) (r : WholeReception s) :
    ¬ Function.Injective r.subject := by
  intro separate
  cases separate ((r.subject_eq_bearer .inward).trans (r.subject_eq_bearer .bodily).symm)

/-- Without provenance, the same three descriptions can name separate owners. -/
theorem descriptions_alone_leave_unity_open :
    ∃ owner : Dimension → Nat, ∀ a b, owner a = owner b → a = b := by
  refine ⟨(fun | .bodily => 0 | .inward => 1 | .godward => 2), ?_⟩
  intro a b
  cases a <;> cases b <;> decide

/-- Moral ownership adds a premise about the original participant. -/
theorem original_history_cannot_branch {Person : Type} (owns : Person → Person → Prop)
    (originalParticipantOnly : ∀ p h, owns p h → p = h) {p q historyBearer : Person}
    (distinct : p ≠ q) : ¬ (owns p historyBearer ∧ owns q historyBearer) := by
  intro ⟨hp, hq⟩
  exact distinct ((originalParticipantOnly _ _ hp).trans (originalParticipantOnly _ _ hq).symm)

/-- The image and vocation premises confer positive worth and basic claims.
A recorded assessment on an actual trajectory may or may not honor this account. -/
structure DignityAccount (h : BodilyHistory B) (N C : Type) where
  worth : ℝ
  positiveWorth : 0 < worth
  basic : Set C
  hasClaim : basic.Nonempty
  addressedAsImage : h.Subject → Prop
  receivesVocation : h.Subject → Prop
  ground : h.Subject → N → PersonalStanding C
  commonAddress : ∀ p, addressedAsImage p
  commonVocation : ∀ p, receivesVocation p
  confersStanding : ∀ p n, addressedAsImage p → receivesVocation p →
    FullAt worth basic (ground p n)

def DignityAccount.fullStanding (a : DignityAccount h N C) (s : HumanStage h N C) : Prop :=
  FullAt a.worth a.basic (a.ground s.bearerId s.state.biologicalNature)

theorem equal_standing_across_profiles (a : DignityAccount h N C) (s t : HumanStage h N C) :
    a.fullStanding s ∧ a.fullStanding t := by
  have standing (v : HumanStage h N C) : a.fullStanding v :=
    a.confersStanding _ _ (a.commonAddress _) (a.commonVocation _)
  exact ⟨standing s, standing t⟩

theorem DignityAccount.recorded_standing (a : DignityAccount h N C) (l : HumanLife h N C)
    (recorded : Grounded l.trajectory a.ground) (t : ℕ) :
    FullAt a.worth a.basic (l.trajectory.state t).moralStanding := by
  apply fullAt_all_times (grounded_standing_invariant recorded) (anchor := 0)
  rw [recorded 0]
  exact a.confersStanding _ _ (a.commonAddress _) (a.commonVocation _)

/-- The compiled renewal model supplies two independently renewing lineages. -/
def renewalHistory : BodilyHistory RenewalStage where
  toCausalHistory := RenewalStage.history
  unbranched := by
    rintro ⟨a, i⟩ ⟨b, j⟩ date lineage
    exact congrArg₂ RenewalStage.mk ((RenewalStage.lineage_iff_stock _ _).mp lineage) date

private def observedLife (stock : Bool)
    (rule : PerformanceProfile → PersonalStanding Unit := fun _ => Witnesses.fullStanding) :
    HumanLife renewalHistory Unit Unit :=
  let sample := Witnesses.observedLife rule
  { trajectory := {
      bearer := renewalHistory.subjectOf ⟨stock, 0⟩
      state := sample.state
      stage_monotone := sample.stage_monotone
      nature_continues := sample.nature_continues }
    bodyAt := fun t => ⟨stock, t⟩
    dated := fun _ => rfl
    continues := fun _ => rfl
    initial := rfl
    observe := fun t => {
      predatoryOrganization := false, entrustmentForfeited := false, inCommunion := false
      recallIntact := decide (t < 5), recognized := decide (t < 5), independent := decide (t < 5)
      productivity := if t < 5 then 1 else 0
      project := if t < 5 then some 1 else none } }

private def visit (stock : Bool) (t : ℕ) : HumanStage renewalHistory Unit Unit := ⟨observedLife stock, t⟩

theorem impairment_and_loss_witness (a : DignityAccount renewalHistory Unit Unit) :
    ∃ s t : HumanStage renewalHistory Unit Unit, s.BodilyContinuous t ∧ s.bearerId = t.bearerId ∧
      s.capacity > t.capacity ∧ s.observations.productivity > t.observations.productivity ∧
      s.observations.recognized ≠ t.observations.recognized ∧
      s.observations.independent ≠ t.observations.independent ∧
      s.observations.recallIntact ≠ t.observations.recallIntact ∧
      s.observations.project ≠ t.observations.project ∧
      a.addressedAsImage s.bearerId ∧ s.observations.inCommunion = false ∧
      a.fullStanding s ∧ a.fullStanding t := by
  have path : (visit false 3).BodilyContinuous (visit false 5) :=
    (observedLife false).bodily_path (by decide : 3 ≤ 5)
  exact ⟨visit false 3, visit false 5, path, HumanStage.same_bearer_of_continuity _ _ path,
    by decide, by decide, by decide, by decide, by decide, by decide, a.commonAddress _, rfl,
    equal_standing_across_profiles a _ _⟩

/-- Even the entire developmental state and all additional observations can agree.
A source on the other body cannot be used as an inward observation of this person. -/
theorem same_profile_distinct_bearer :
    ∃ s t : HumanStage renewalHistory Unit Unit,
      s.state = t.state ∧ s.observations = t.observations ∧ s.bearerId ≠ t.bearerId ∧
      ¬ s.BodilyContinuous t ∧ ¬ ∃ r : WholeReception t, r.source .inward = s.body := by
  let s := visit false 5
  let t := visit true 5
  have apart : s.bearerId ≠ t.bearerId := fun eq =>
    Bool.false_ne_true ((RenewalStage.lineage_iff_stock _ _).mp ((s.same_bearer_iff t).mp eq))
  have noPath : ¬ s.BodilyContinuous t := fun path => apart (s.same_bearer_of_continuity t path)
  refine ⟨s, t, rfl, rfl, apart, noPath, ?_⟩
  rintro ⟨r, source⟩
  apply noPath
  show ReflTransGen renewalHistory.step s.body t.body
  rw [← source]
  exact r.provenance .inward

theorem dignity_account_witness :
    ∃ (a : DignityAccount renewalHistory Unit Unit) (s : HumanStage renewalHistory Unit Unit)
      (r : WholeReception s), r.source .bodily ≠ r.source .inward ∧
      a.fullStanding s ∧ FullAt a.worth a.basic s.state.moralStanding ∧
      s.capacity = 0 ∧ s.observations.productivity = 0 ∧ s.observations.recognized = false := by
  let a : DignityAccount renewalHistory Unit Unit :=
    ⟨1, zero_lt_one, Set.univ, ⟨(), trivial⟩, fun _ => True, fun _ => True,
      fun _ _ => Witnesses.fullStanding, fun _ => trivial, fun _ => trivial,
      fun _ _ _ _ => ⟨rfl, Set.Subset.rfl⟩⟩
  let l := observedLife false
  let time : Dimension → ℕ := fun | .bodily => 5 | .inward => 3 | .godward => 4
  let r : WholeReception (visit false 5) :=
    ⟨fun d => l.bodyAt (time d), fun d => l.bodily_path (by cases d <;> decide : time d ≤ 5)⟩
  exact ⟨a, visit false 5, r, by decide, a.confersStanding _ _ (a.commonAddress _) (a.commonVocation _),
    a.recorded_standing l (fun _ => rfl) 5, rfl, rfl, rfl⟩

/-- A constant assessment can withhold worth and the basic claim throughout
the very same bodily history. No positive dignity account grounds that record. -/
theorem bodily_continuity_alone_does_not_confer_standing :
    ∃ l : HumanLife renewalHistory Unit Unit,
      l.bodyAt = (observedLife false).bodyAt ∧ l.observe = (observedLife false).observe ∧
      StandingInvariant l.trajectory ∧
      (∀ t, (l.trajectory.state t).moralStanding.1 = 0 ∧ () ∉ (l.trajectory.state t).moralStanding.2) ∧
      ∀ a : DignityAccount renewalHistory Unit Unit, ¬ Grounded l.trajectory a.ground := by
  let l := observedLife false (fun _ => Witnesses.withheldStanding)
  obtain ⟨invariant, withheld⟩ := Witnesses.invariant_withholding_is_possible
  refine ⟨l, rfl, rfl, invariant, withheld, ?_⟩
  intro a recorded
  have worth := (a.recorded_standing l recorded 0).1
  exact a.positiveWorth.ne' (worth.symm.trans (withheld 0).1)

/-! ## Types of teleological attribution -/

structure Disposition (Condition Effect : Type) where
  condition : Condition
  manifestation : Effect

inductive FunctionBasis where
  | selectedEffect | organizationalContribution

structure BiologicalFunction (Bearer End : Type) where
  bearer : Bearer
  effect : End
  basis : FunctionBasis

inductive GoalKind where
  | regulatory | developmental | organismic

structure SystemGoal (System End : Type) where
  system : System
  target : End
  kind : GoalKind

structure AgentIntention (Person End : Type) where
  agent : Person
  represented : End

structure Episode (Person End : Type) where
  intention : AgentIntention Person End
  outcome : End

structure MoralObligation (Person End : Type) where
  trustee : Person
  beneficiary : Person
  required : End
  deriving DecidableEq

structure UltimateEnd (Creature End : Type) where
  creature : Creature
  fulfillment : End

/-- T5 adds claims about both the origin of the creature's form and the
direction of its life toward fulfillment in the personal Logos. -/
structure LogosAccount (Creature End : Type) where
  formGivenByLogos : Creature → Prop
  directedByLogos : UltimateEnd Creature End → Prop

def LogosAccount.Grounds (a : LogosAccount C E) (u : UltimateEnd C E) : Prop :=
  a.formGivenByLogos u.creature ∧ a.directedByLogos u

inductive Party where
  | teacher | child
  deriving DecidableEq

inductive Response where
  | protect | conceal
  deriving DecidableEq

def claimFor (r : Response) : MoralObligation Party Response :=
  ⟨.teacher, .child, r⟩

/-- The same observed concealment can be deliberate or the outcome of a
failed effort to protect. No function of outcome recovers both intentions. -/
theorem outcome_does_not_identify_intention :
    ∃ a b : Episode Party Response, a.intention.agent = b.intention.agent ∧
      a.outcome = b.outcome ∧ ¬ ∃ infer : Response → Response,
        infer a.outcome = a.intention.represented ∧ infer b.outcome = b.intention.represented := by
  refine ⟨⟨⟨.teacher, .conceal⟩, .conceal⟩, ⟨⟨.teacher, .protect⟩, .conceal⟩, rfl, rfl, ?_⟩
  intro ⟨_, ha, hb⟩
  cases ha.symm.trans hb

/-- A superior can sincerely approve the observed act while owing protection. -/
theorem outcome_power_and_sentiment_countermodel :
    ∃ (actual : Response) (power : Party → Nat) (endorses : Party → Response → Prop)
      (binding : MoralObligation Party Response → Prop),
      actual = .conceal ∧ power .teacher > power .child ∧ endorses .teacher actual ∧
      ¬ binding (claimFor actual) ∧ binding (claimFor .protect) := by
  refine ⟨.conceal, (fun | .teacher => 1 | .child => 0), (fun _ r => r = .conceal),
    (fun o => o = claimFor .protect), rfl, ?_, rfl, ?_, rfl⟩ <;> decide

inductive Organism where
  | parasite | host
  deriving DecidableEq

inductive LivingEnd where
  | parasiteFed | hostNourished | fulfilledInGod
  deriving DecidableEq

/-- One trait can function for a parasite while a carer's duty concerns its
host. The very same function is interpretable with or without a Logos ground. -/
theorem function_countermodel :
    ∃ (f : BiologicalFunction Organism LivingEnd) (u : UltimateEnd Organism LivingEnd)
      (binding : MoralObligation Party LivingEnd → Prop) (a b : LogosAccount Organism LivingEnd),
      f.bearer = .parasite ∧ f.effect = .parasiteFed ∧ u.creature = f.bearer ∧
      u.fulfillment = .fulfilledInGod ∧ u.fulfillment ≠ f.effect ∧
      ¬ binding ⟨.teacher, .child, f.effect⟩ ∧
      binding ⟨.teacher, .child, .hostNourished⟩ ∧ a.Grounds u ∧ ¬ b.Grounds u := by
  exact ⟨⟨.parasite, .parasiteFed, .selectedEffect⟩, ⟨.parasite, .fulfilledInGod⟩,
    fun o => o = ⟨.teacher, .child, .hostNourished⟩,
    ⟨fun _ => True, fun _ => True⟩, ⟨fun _ => False, fun _ => False⟩,
    rfl, rfl, rfl, rfl, by decide, by decide, rfl, ⟨trivial, trivial⟩, fun h => h.1⟩

/-! ## From a beneficiary's good to a particular trustee's duty -/

/-- The charge states what the trustee owes. The means describe how the trustee
might act here. Several different means can implement the same response. -/
structure TrustCase (Person Act Means : Type) where
  trustee : Person
  beneficiary : Person
  charge : Act
  goodAtStake : Prop
  equalStanding : Prop
  entrusted : Prop
  implements : Means → Act
  practicableAndAuthorized : Means → Prop
  servesBeneficiary : Means → Prop
  respectsOtherClaims : Means → Prop

def TrustCase.fitting (c : TrustCase P A M) (m : M) : Prop :=
  c.practicableAndAuthorized m ∧ c.servesBeneficiary m ∧ c.respectsOtherClaims m

def TrustCase.permissible (c : TrustCase P A M) (x : A) (m : M) : Prop :=
  c.implements m = x ∧ c.fitting m

def TrustCase.available (c : TrustCase P A M) (x : A) : Prop := ∃ m, c.permissible x m

def TrustCase.soleFitting (c : TrustCase P A M) (x : A) : Prop :=
  c.available x ∧ ∀ y, c.available y → y = x

structure Norms (Person Act Desire : Type) where
  reasonToServe : Desire → Person → Person → Prop
  binding : Desire → MoralObligation Person Act → Prop

/-- Equal regard gives a reason. A feasible entrusted charge binds. Any duty
assigned to this trustee for this beneficiary in this case needs a fitting means. -/
structure NormativeBridge (c : TrustCase P A M) (n : Norms P A D) : Prop where
  equalRegard : ∀ d, c.goodAtStake → c.equalStanding →
    n.reasonToServe d c.trustee c.beneficiary
  roleResponsibility : ∀ d, n.reasonToServe d c.trustee c.beneficiary →
    c.entrusted → c.available c.charge → n.binding d ⟨c.trustee, c.beneficiary, c.charge⟩
  bindingHasMeans : ∀ d x, n.binding d ⟨c.trustee, c.beneficiary, x⟩ → c.available x

theorem duty_survives_changed_desires (c : TrustCase P A M) (n : Norms P A D)
    (bridge : NormativeBridge c n) (good : c.goodAtStake) (standing : c.equalStanding)
    (powerInTrust : c.entrusted) (feasible : c.available c.charge) (before after : D) :
    n.binding before ⟨c.trustee, c.beneficiary, c.charge⟩ ∧
    n.binding after ⟨c.trustee, c.beneficiary, c.charge⟩ := by
  have owes (d : D) := bridge.roleResponsibility d (bridge.equalRegard d good standing)
    powerInTrust feasible
  exact ⟨owes before, owes after⟩

theorem sole_charge_binds_iff (c : TrustCase P A M) (n : Norms P A D)
    (bridge : NormativeBridge c n) (good : c.goodAtStake) (standing : c.equalStanding)
    (trust : c.entrusted) (settled : c.soleFitting c.charge) (d : D) (x : A) :
    n.binding d ⟨c.trustee, c.beneficiary, x⟩ ↔ x = c.charge := by
  refine ⟨fun duty => settled.2 x (bridge.bindingHasMeans d x duty), ?_⟩
  rintro rfl
  exact bridge.roleResponsibility d (bridge.equalRegard d good standing) trust settled.1

inductive MeansOfAccess where
  | gesture | writing | silence
  deriving DecidableEq

/-- Either accessible signal alerts a responsible adult to the established injury.
Remaining silent is within the teacher's power and leaves the pupil unprotected. -/
def classroom : TrustCase Party Response MeansOfAccess where
  trustee := .teacher
  beneficiary := .child
  charge := .protect
  goodAtStake := True
  equalStanding := True
  entrusted := True
  implements := fun | .gesture | .writing => .protect | .silence => .conceal
  practicableAndAuthorized := fun _ => True
  servesBeneficiary := fun m => m ≠ .silence
  respectsOtherClaims := fun _ => True

private theorem gesturePermitted : classroom.permissible .protect .gesture :=
  ⟨rfl, trivial, MeansOfAccess.noConfusion, trivial⟩

private theorem writingPermitted : classroom.permissible .protect .writing :=
  ⟨rfl, trivial, MeansOfAccess.noConfusion, trivial⟩

private theorem protectionSettled : classroom.soleFitting .protect := by
  refine ⟨⟨.gesture, gesturePermitted⟩, ?_⟩
  rintro _ ⟨m, rfl, _, serves, _⟩
  cases m with
  | gesture | writing => rfl
  | silence => exact (serves rfl).elim

/-- Every admissible account binds protection and excludes concealment under
every desire. Neither individual signal is necessary for discharging the duty. -/
theorem two_fitting_means (n : Norms Party Response D) (bridge : NormativeBridge classroom n)
    (d : D) :
    n.binding d (claimFor .protect) ∧ ¬ n.binding d (claimFor .conceal) ∧
      classroom.permissible .protect .gesture ∧ classroom.permissible .protect .writing ∧
      ¬ ∃! m, classroom.permissible .protect m := by
  have verdict := sole_charge_binds_iff classroom n bridge trivial trivial trivial protectionSettled d
  refine ⟨(verdict .protect).2 rfl, fun contrary => Response.noConfusion ((verdict .conceal).1 contrary),
    gesturePermitted, writingPermitted, ?_⟩
  rintro ⟨m, _, only⟩
  exact MeansOfAccess.noConfusion ((only .gesture gesturePermitted).trans (only .writing writingPermitted).symm)

/-- Fixed facts and even a reason to serve are compatible with an empty duty
relation once the normative principle assigning the charge is removed. -/
theorem entrusted_facts_need_a_bridge :
    ∃ n : Norms Party Response Response,
      classroom.goodAtStake ∧ classroom.equalStanding ∧ classroom.entrusted ∧
      classroom.soleFitting .protect ∧ n.reasonToServe .conceal .teacher .child ∧
      ¬ n.binding .conceal (claimFor .protect) ∧ ¬ NormativeBridge classroom n := by
  let n : Norms Party Response Response := ⟨fun _ _ _ => True, fun _ _ => False⟩
  refine ⟨n, trivial, trivial, trivial, protectionSettled, trivial, id, ?_⟩
  intro bridge
  exact bridge.roleResponsibility .conceal trivial trivial protectionSettled.1

/-! ## Appendix B, lines 238 and 240: two accounts of one local verdict -/

inductive PersonalEnd where
  | truthfulCommunion

def communion (p : Party) : UltimateEnd Party PersonalEnd := ⟨p, .truthfulCommunion⟩

def divineGiving : LogosAccount Party PersonalEnd :=
  ⟨fun _ => True, fun _ => True⟩

def withoutDivineGiving : LogosAccount Party PersonalEnd :=
  ⟨fun _ => False, fun _ => False⟩

private def entrustedPair (p b : Party) : Prop := p = .teacher ∧ b = .child

/-- This interpretation takes both lives as given and directed, and takes the
teacher's commission to authorize a fitting response for this pupil. -/
def giftNorms (g : LogosAccount Party PersonalEnd) : Norms Party Response Response where
  reasonToServe := fun _ p b => g.Grounds (communion p) ∧ g.Grounds (communion b)
  binding := fun _ o => (g.Grounds (communion o.trustee) ∧ g.Grounds (communion o.beneficiary)) ∧
    entrustedPair o.trustee o.beneficiary ∧ o.required = classroom.charge ∧
    classroom.available o.required

private theorem giftBridge : NormativeBridge classroom (giftNorms divineGiving) where
  equalRegard := fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  roleResponsibility := fun _ reason _ feasible => ⟨reason, ⟨rfl, rfl⟩, rfl, feasible⟩
  bindingHasMeans := fun _ _ duty => duty.2.2.2

/-- The Pareto comparison uses only the ordering within each person's interests. -/
def paretoDominates (value : Party → Response → ℝ) (r s : Response) : Prop :=
  (∀ p, value p s ≤ value p r) ∧ ∃ p, value p s < value p r

def paretoNorms (value : Party → Response → ℝ) : Norms Party Response Response where
  reasonToServe := fun _ _ b => ∃ r s, value b s < value b r
  binding := fun _ o => entrustedPair o.trustee o.beneficiary ∧
    ∀ other, other ≠ o.required → paretoDominates value o.required other

/-- Protection secures the child's benefit and costs the teacher the advantage
of concealment. Setting that cost to zero recovers the tied-interest case. -/
def classroomInterests (cost benefit : ℝ) : Party → Response → ℝ
  | .teacher, .conceal => cost
  | .child, .protect => benefit
  | _, _ => 0

def interestNorms := paretoNorms (classroomInterests 0 1)

private theorem protectionDominates : paretoDominates (classroomInterests 0 1) .protect .conceal :=
  ⟨fun p => by cases p <;> norm_num [classroomInterests], .child, zero_lt_one⟩

private theorem realistVerdict (d r : Response) :
    interestNorms.binding d (claimFor r) ↔ r = .protect := by
  cases r with
  | protect =>
    refine ⟨fun _ => rfl, fun _ => ⟨⟨rfl, rfl⟩, ?_⟩⟩
    intro other different
    cases other with
    | protect => exact False.elim (different rfl)
    | conceal => exact protectionDominates
  | conceal =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    have noLoss := (h.2 .protect (by decide)).1 .child
    exact False.elim (zero_lt_one.not_ge noLoss)

/-- With opposing strict interests, neither response dominates the other.
Every interpretation satisfying the entrusted-role premises still binds protection. -/
theorem protection_at_strict_cost (value : Party → Response → ℝ)
    (cost : value .teacher .protect < value .teacher .conceal)
    (benefit : value .child .conceal < value .child .protect)
    (n : Norms Party Response Response) (bridge : NormativeBridge classroom n) (d : Response) :
    (∀ r, ¬ (paretoNorms value).binding d (claimFor r)) ∧
      n.binding d (claimFor .protect) ∧ ¬ n.binding d (claimFor .conceal) := by
  obtain ⟨duty, excludes, _⟩ := two_fitting_means n bridge d
  refine ⟨?_, duty, excludes⟩
  rintro r assigned
  cases r with
  | protect => exact cost.not_ge ((assigned.2 .conceal (by decide)).1 .teacher)
  | conceal => exact benefit.not_ge ((assigned.2 .protect (by decide)).1 .child)

/-- On a common cardinal scale the sum favors protection exactly when the
benefit exceeds the cost. The entrusted duty holds on both sides of this
threshold, including equality. -/
theorem costly_classroom_verdict (cost benefit : ℝ) (hc : 0 < cost) (hb : 0 < benefit) (d : Response) :
    let v := classroomInterests cost benefit
    let parties : Finset Party := {.teacher, .child}
    (∀ r, ¬ (paretoNorms v).binding d (claimFor r)) ∧
      (giftNorms divineGiving).binding d (claimFor .protect) ∧
      ¬ (giftNorms divineGiving).binding d (claimFor .conceal) ∧
      ((∑ p ∈ parties, v p .conceal) < ∑ p ∈ parties, v p .protect ↔ cost < benefit) := by
  intro v parties
  obtain ⟨neither, duty, excludes⟩ := protection_at_strict_cost v hc hb _ giftBridge d
  refine ⟨neither, duty, excludes, ?_⟩
  have others : parties.erase .teacher = {.child} := by decide
  have tradeoff := sum_lt_iff_loss_lt_others_gain (s := parties) (a := Party.teacher)
    (by decide) (fun p => v p .conceal) (fun p => v p .protect)
  simpa only [others, Finset.sum_singleton, v, classroomInterests, sub_zero] using tradeoff

/-- An objective-interest account and the gift account agree for both
responses under every preference. Removing the personal ground defeats the
gift derivation while leaving the realist verdict available (Appendix B). -/
theorem local_duty_does_not_determine_ground :
    NormativeBridge classroom (giftNorms divineGiving) ∧
    (∀ d r, (giftNorms divineGiving).binding d (claimFor r) ↔
      interestNorms.binding d (claimFor r)) ∧
    (giftNorms divineGiving).binding .protect (claimFor .protect) ∧
    (giftNorms divineGiving).binding .conceal (claimFor .protect) ∧
    interestNorms.binding .conceal (claimFor .protect) ∧
    ¬ withoutDivineGiving.Grounds (communion .child) ∧
    ¬ (giftNorms withoutDivineGiving).binding .conceal (claimFor .protect) := by
  obtain ⟨first, second⟩ := duty_survives_changed_desires classroom _ giftBridge
    trivial trivial trivial protectionSettled.1 .protect .conceal
  refine ⟨giftBridge, ?_, first, second, (realistVerdict _ _).2 rfl, fun h => h.1,
    fun h => h.1.2.1⟩
  intro d r
  rw [realistVerdict]
  exact sole_charge_binds_iff classroom _ giftBridge trivial trivial trivial protectionSettled d r

/-- A model of the local verdict includes an interpretation of the disputed
ground, so the counterexample tests the inference in a single structure. -/
structure MoralAccount where
  origin : LogosAccount Party PersonalEnd
  norms : Norms Party Response Response

theorem naturalistic_realist_countermodel :
    ∃ a : MoralAccount, (∀ d r, a.norms.binding d (claimFor r) ↔ r = .protect) ∧
      a.norms.binding .conceal (claimFor .protect) ∧
      ¬ a.origin.Grounds (communion .child) :=
  ⟨⟨withoutDivineGiving, interestNorms⟩, realistVerdict, (realistVerdict _ _).2 rfl,
    fun h => h.1⟩

/-! ## The rescue lottery (Chapter 14, line 87) -/

/-- The two faces select the singleton or the other three as a group. -/
def selectedForRescue (face : Bool) (p : Fin 4) : Bool :=
  if face then p == 0 else p != 0

/-- Under a fair choice of group each stranger is selected on one of two
faces. Always choosing the larger group would save three on certain success. -/
theorem rescue_lottery_counts :
    (∀ p, [true, false].countP (fun face => selectedForRescue face p) = 1) ∧
    ([0, 1, 2, 3] : List (Fin 4)).countP (selectedForRescue true) = 1 ∧
    ([0, 1, 2, 3] : List (Fin 4)).countP (selectedForRescue false) = 3 := by
  constructor
  · intro p
    by_cases h : p = 0 <;> simp [selectedForRescue, h, List.countP, List.countP.go]
  · decide

end

end DDF.PersonhoodAndNormativity
