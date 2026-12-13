import DDF.Foundations.StatisticalPowerAndEvidence
import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Reality.MindModelAndArtificialAgency
import DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
import DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
import Mathlib.Tactic.NormNum

/-!
# Formation, Participatory Attribution, CRM, and Institutional Mediation

- **Purpose:** Formal models of diachronic personal formation, Cognitive Resonance Model (`CRM`) routing and trial design, institutional mediation, and multi-team statistical power.
- **Claims and Loci Covered:** Chapters 15 and 16 and Appendix D (`c15-crm`, `c16-mediation`, `ap:working-forms`); Appendix B Claims `8B`, `13`, `26`, `27`, `33`.
- **Formal Boundaries:** Constructions are finite possibilities or conditional deductions whose existence does not estimate empirical frequency; normal-quantile rounding (`477456/10000` vs. `47.79968` in `ImplicitDDFClaims`) both yield `appendixD_min_teams = 48` (and `56` in CRM's `DEFF` example).
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.AumannWassersteinDisagreementBound` (`common_component_report_gap_le_wasserstein`), `DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier` (`private_audit_deterrence_frontier`).
-/

namespace DDF.FormationAndCRM

/-! ## The same person over time (Claim 8B) -/

/-- Coordinate domains may be qualitative and need not share a scale. -/
structure Domains where
  Nature : Type
  Disposition : Type
  Context : Type
  Trust : Type
  Valuation : Type
  Habit : Type
  Openness : Type
  Environment : Type

/-- Seven observations made at the visit. Nature is read from the bearer’s trajectory. -/
structure Observations (d : Domains) where
  disposition : d.Disposition
  context : d.Context
  sourceTrust : d.Trust
  valuation : d.Valuation
  embodiedHabit : d.Habit
  relationalOpenness : d.Openness
  environment : d.Environment

structure FormationState (d : Domains) extends Observations d where
  nature : d.Nature

open DDF.Reality.HumanBecomingAndDevelopment (Lives DevelopmentalState DevelopmentalTrajectory)

/-- A person-indexed family of shared trajectories with a typed reading of each visit. -/
structure FormationHistory (Person : Type) (d : Domains) where
  Claim : Type
  lives : Lives Person d.Nature Claim
  observe : Person → Nat → DevelopmentalState d.Nature Claim → Observations d

def FormationHistory.atTime {P d} (h : FormationHistory P d) (p : P) (t : Nat) :
    FormationState d :=
  let visit := (h.lives p).val.state t
  ⟨h.observe p t visit, visit.biologicalNature⟩

theorem nature_at_any_two_times {P d} (h : FormationHistory P d) (p : P) (s t : Nat) :
    (h.atTime p s).nature = (h.atTime p t).nature :=
  ((h.lives p).val.nature_eq_initial s).trans ((h.lives p).val.nature_eq_initial t).symm

/-- If standing is grounded in the bearer and given nature, practice cannot
create or extinguish it. The grounding premise is independent of the tuple. -/
theorem standing_persists {P d} (h : FormationHistory P d)
    (standing : P → Nat → Prop) (ground : P → d.Nature → Prop)
    (grounded : ∀ p t, standing p t ↔ ground p (h.atTime p t).nature)
    (p : P) (s t : Nat) : standing p s ↔ standing p t := by
  rw [grounded p s, grounded p t, nature_at_any_two_times h p s t]

def practiceDomains : Domains :=
  ⟨Unit, Bool, Bool, Unit, Unit, Unit, Unit, Unit⟩

/-- A completed session can first affect the following visit. -/
def retained (session : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => retained session t || session t

theorem retained_iff (session : Nat → Bool) (t : Nat) :
    retained session t = true ↔ ∃ day < t, session day = true := by
  induction t with
  | zero => simp [retained]
  | succ t ih =>
    rw [retained, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨day, lt, done⟩ | done)
      · exact ⟨day, Nat.lt_succ_of_lt lt, done⟩
      · exact ⟨t, Nat.lt_succ_self _, done⟩
    · rintro ⟨day, lt, done⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
      · exact Or.inl ⟨day, earlier, done⟩
      · exact Or.inr done

/-- A gift of rehearsal support at intake opens a day-one session. The person
may attend or decline. The dated context also permits supported speech on day two. -/
def rehearsalSession (support attend : Bool) (day : Nat) : Bool :=
  support && attend && decide (day = 1)

/-- Intake is day zero. Each person's own receipt at intake determines access
to this rehearsal and the two supported visits. -/
def rehearsalAfterIntake (delivered : Bool → Nat → Bool) (attend : Bool) :
    FormationHistory Bool practiceDomains where
  Claim := Unit
  lives p := ⟨{
    bearer := p
    state := fun t => {
      attachmentSecurity := 0, traumaLoad := 0, regulatoryBandwidth := 1
      epistemicReadiness := if retained (rehearsalSession (delivered p 0) attend) t then 1 else 0
      enactedHabit := 0, habit_bounds := ⟨le_rfl, zero_le_one⟩
      biologicalNature := (), bodilyCapacity := 1, stage := 1, performance := fun _ => 0
      moralStanding := (1, Set.univ) }
    stage_monotone := monotone_const
    nature_continues := fun _ => rfl }, rfl⟩
  observe := fun p t visit =>
    ⟨decide (0 < visit.epistemicReadiness), delivered p 0 && decide (t = 1 ∨ t = 2),
      (), (), (), (), ()⟩

def rehearsalWith (support attend : Bool) : FormationHistory Bool practiceDomains :=
  rehearsalAfterIntake (fun _ day => if day = 0 then support else false) attend

abbrev rehearsal := rehearsalWith true true

theorem practiced_at_visit_iff (support attend : Bool) (p : Bool) (t : Nat) :
    ((rehearsalWith support attend).atTime p t).disposition = true ↔
      support = true ∧ attend = true ∧ 2 ≤ t := by
  change decide (0 < (if retained (rehearsalSession support attend) t then 1 else 0 : Nat)) =
    true ↔ _
  have ready : decide (0 < (if retained (rehearsalSession support attend) t then 1 else 0 : Nat))
      = retained (rehearsalSession support attend) t := by
    cases retained (rehearsalSession support attend) t <;> rfl
  rw [ready, retained_iff]
  simp only [rehearsalSession, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, earlier, ⟨offered, attended⟩, rfl⟩
    exact ⟨offered, attended, earlier⟩
  · rintro ⟨offered, attended, later⟩
    exact ⟨1, later, ⟨offered, attended⟩, rfl⟩

def ableToSpeak (s : FormationState practiceDomains) : Bool :=
  s.context || s.disposition

theorem practice_and_support_change_available_power :
    ∃ (h : FormationHistory Bool practiceDomains) (p : Bool),
      (h.atTime p 0).context ≠ (h.atTime p 1).context ∧
      (h.atTime p 0).disposition = (h.atTime p 1).disposition ∧
      (h.atTime p 1).disposition ≠ (h.atTime p 2).disposition ∧
      (h.atTime p 0).context = (h.atTime p 3).context ∧
      ableToSpeak (h.atTime p 0) = false ∧ ableToSpeak (h.atTime p 3) = true ∧
      (∀ t, 2 ≤ t → (h.atTime p t).disposition = true) ∧
      (∀ t, (h.atTime p t).nature = (h.atTime p 0).nature) := by
  refine ⟨rehearsal, false, Bool.false_ne_true, rfl, Bool.false_ne_true, rfl, rfl, rfl, ?_,
    fun t => nature_at_any_two_times rehearsal false t 0⟩
  intro t ht
  exact (practiced_at_visit_iff true true false t).2 ⟨rfl, rfl, ht⟩

/-- Equality of nature, even of the whole observed tuple, does not identify a person. -/
theorem matching_states_do_not_identify_the_bearer :
    ∃ p q : Bool, p ≠ q ∧ ∀ t, rehearsal.atTime p t = rehearsal.atTime q t :=
  ⟨false, true, by decide, fun _ => rfl⟩

/-- For the same bearer, support alone opens speech on day one. Both the
offer accepted at intake and the later practice are needed for retained ability
in this schedule. This causal comparison concerns the modeled rehearsal. -/
theorem reception_can_precede_practiced_ability (p : Bool) :
    ableToSpeak (rehearsal.atTime p 0) = false ∧
    ableToSpeak (rehearsal.atTime p 1) = true ∧
    (∀ t, (rehearsal.atTime p t).disposition = true ↔ 2 ≤ t) ∧
    (∀ t, ((rehearsalWith true false).atTime p t).disposition = false) ∧
    (∀ t, ((rehearsalWith false true).atTime p t).disposition = false) := by
  refine ⟨rfl, rfl, fun t => by simp [practiced_at_visit_iff], ?_, ?_⟩
  · intro t
    exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
      ((practiced_at_visit_iff true false p t).mp h).2.1
  · intro t
    exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
      ((practiced_at_visit_iff false true p t).mp h).1

/-- In one history both people would attend. Only one receives support, speaks
with help on day one, and retains the skill from day two onward. -/
theorem dated_gift_to_one_recipient :
    let delivered := fun (p : Bool) (day : Nat) => if day = 0 then p else false
    let h := rehearsalAfterIntake delivered true
    (∀ p t, delivered p t = true ↔ p = true ∧ t = 0) ∧
      ableToSpeak (h.atTime true 0) = false ∧ ableToSpeak (h.atTime true 1) = true ∧
      (∀ t, (h.atTime true t).disposition = true ↔ 2 ≤ t) ∧
      (∀ t, ableToSpeak (h.atTime false t) = false) := by
  refine ⟨fun p t => ?_, rfl, rfl, (reception_can_precede_practiced_ability true).2.2.1,
    (reception_can_precede_practiced_ability false).2.2.2.2⟩
  by_cases atIntake : t = 0 <;> simp [atIntake]

/-! ## Situated agency (Claim 26 and Appendix A, premise 1) -/
namespace Agency

inductive Answer where
  | defer | seekReview | attest
  deriving DecidableEq, Repr

/-- The settled answer is computed from the witness's response to the finding.
A constant response rule models endorsement insensitive to that evidence. -/
structure Deliberation where
  unconfirmed : Answer
  confirmed : Answer
  deriving DecidableEq, Repr

def Deliberation.answer (d : Deliberation) (finding : Bool) : Answer :=
  if finding then d.confirmed else d.unconfirmed

inductive Episode where
  | settled (reasoning : Deliberation) (finding : Bool)
  | imposed (movement : Answer)
  deriving DecidableEq, Repr

def Episode.publicAnswer : Episode → Answer
  | .settled d b => d.answer b
  | .imposed a => a

structure Antecedent where
  practiced : Bool
  confirmed : Bool
  canContest : Bool
  deriving DecidableEq

abbrev Law := Antecedent → Episode → Prop

def possibleAnswers (law : Law) (p : Antecedent) : Set Answer :=
  {a | ∃ e, law p e ∧ e.publicAnswer = a}

def CausalInfluence (law : Law) (p : Antecedent) : Prop :=
  possibleAnswers law {p with practiced := true} ≠ possibleAnswers law {p with practiced := false}

def CausalSufficiency (law : Law) (p : Antecedent) : Prop :=
  ∃ e, law p e ∧ ∀ other, law p other → other = e

def Branches (law : Law) (p : Antecedent) : Prop :=
  ∃ e f, law p e ∧ law p f ∧ e.publicAnswer ≠ f.publicAnswer

theorem branching_excludes_sufficiency {law p} (h : Branches law p) :
    ¬ CausalSufficiency law p := by
  obtain ⟨e, f, he, hf, distinct⟩ := h
  rintro ⟨_, _, unique⟩
  exact distinct (congrArg Episode.publicAnswer ((unique _ he).trans (unique _ hf).symm))

def Bypass (e : Episode) : Prop := ∃ a, e = .imposed a

/-- For confirmed testimony the person had access to challenge and used the
actual finding in a deliberation whose answer changes when the finding changes. -/
def AttributableAgency (p : Antecedent) (e : Episode) : Prop :=
  p.confirmed = true ∧ p.canContest = true ∧
  ∃ d, e = .settled d p.confirmed ∧ d.answer true ≠ d.answer false

/-- Consequence of the episode representation. Attribution supplies a `settled` episode,
and bypass requires the disjoint `imposed` constructor. Evidence sensitivity and the
opportunity to contest play no role in this exclusion. The attribution comparison is
`endorsement_under_evidence_intervention`. -/
theorem attributable_excludes_bypass {p e} (h : AttributableAgency p e) : ¬ Bypass e := by
  obtain ⟨_, _, d, rfl, _⟩ := h
  rintro ⟨_, h⟩
  cases h

private def guidedRule (practiced : Bool) : Deliberation :=
  if practiced then ⟨.seekReview, .attest⟩ else ⟨.defer, .defer⟩

private def cautious : Deliberation := ⟨.defer, .seekReview⟩

def consideredAnswer (p : Antecedent) : Answer := (guidedRule p.practiced).answer p.confirmed

def guidance : Law := fun p e => e = .settled (guidedRule p.practiced) p.confirmed

def leeway : Law := fun p e =>
  guidance p e ∨ (p.practiced = true ∧ e = .settled cautious p.confirmed)

def witnessPast : Antecedent := ⟨true, true, true⟩

def SituatedCore (law : Law) (p : Antecedent) : Prop :=
  CausalInfluence law p ∧ ∃ e, law p e ∧ AttributableAgency p e ∧ ¬ Bypass e

private theorem guided_attribution :
    AttributableAgency witnessPast (.settled (guidedRule true) true) :=
  ⟨rfl, rfl, _, rfl, by decide⟩

private theorem influence_of_gain {law p a}
    (gain : a ∈ possibleAnswers law {p with practiced := true})
    (absent : a ∉ possibleAnswers law {p with practiced := false}) : CausalInfluence law p :=
  fun same => absent (same ▸ gain)

theorem compatibilist_model :
    SituatedCore guidance witnessPast ∧ (∀ p, CausalSufficiency guidance p) ∧
      consideredAnswer { witnessPast with confirmed := false } ≠ consideredAnswer witnessPast := by
  refine ⟨⟨influence_of_gain (a := .attest) ⟨_, rfl, rfl⟩ ?_,
    ⟨_, rfl, guided_attribution, attributable_excludes_bypass guided_attribution⟩⟩,
    fun _ => ⟨_, rfl, fun _ h => h⟩, by decide⟩
  rintro ⟨_, rfl, h⟩
  cases h

theorem libertarian_model :
    SituatedCore leeway witnessPast ∧ ¬ CausalSufficiency leeway witnessPast ∧
      ∃ e f, leeway witnessPast e ∧ leeway witnessPast f ∧
        AttributableAgency witnessPast e ∧ AttributableAgency witnessPast f ∧
        e.publicAnswer ≠ f.publicAnswer := by
  have first : leeway witnessPast (.settled (guidedRule true) true) := Or.inl rfl
  have second : leeway witnessPast (.settled cautious true) := Or.inr ⟨rfl, rfl⟩
  have two : Branches leeway witnessPast := ⟨_, _, first, second, by decide⟩
  refine ⟨⟨influence_of_gain (a := .attest) ⟨_, first, rfl⟩ ?_,
    ⟨_, first, guided_attribution, attributable_excludes_bypass guided_attribution⟩⟩,
    branching_excludes_sufficiency two,
    ⟨_, _, first, second, guided_attribution, ⟨rfl, rfl, _, rfl, by decide⟩, by decide⟩⟩
  rintro ⟨e, h | ⟨h, _⟩, ha⟩
  · cases h
    cases ha
  · cases h

theorem same_public_answer_different_attribution :
    ∃ e f, e.publicAnswer = f.publicAnswer ∧ AttributableAgency witnessPast e ∧
      Bypass f ∧ ¬ AttributableAgency witnessPast f := by
  have imposed : Bypass (.imposed .attest) := ⟨_, rfl⟩
  exact ⟨.settled (guidedRule true) true, .imposed .attest, rfl, guided_attribution, imposed,
    fun h => attributable_excludes_bypass h imposed⟩

/-- Both mechanisms produce a personal endorsement at confirmation. Removing
confirmation changes only the evidence-sensitive mechanism. Even among settled
histories the public answer cannot classify ownership. -/
theorem endorsement_under_evidence_intervention :
    let scripted : Deliberation := ⟨.attest, .attest⟩
    (guidedRule true).answer true = scripted.answer true ∧
    (guidedRule true).answer false ≠ scripted.answer false ∧
    ¬ ∃ classify : Answer → Prop, ∀ d : Deliberation,
      classify (d.answer true) ↔ AttributableAgency witnessPast (.settled d true) := by
  refine ⟨rfl, by decide, ?_⟩
  intro classifier
  have congruent := (DDF.Reality.MindModelAndArtificialAgency.observable_property_iff
    (fun d : Deliberation => d.answer true)
    (fun d => AttributableAgency witnessPast (.settled d true))).mp classifier
  obtain ⟨_, _, d, eqn, changes⟩ := (congruent (guidedRule true) ⟨.attest, .attest⟩ rfl).mp
    guided_attribution
  cases eqn
  exact changes rfl

/-- Even an observer who knows both the public answer and whether the episode was
bypassed cannot classify attribution. The evidence comparison already defeats such
a classifier on settled testimony, where every episode has the same bypass status. -/
theorem public_answer_and_bypass_cannot_classify_attribution :
    ¬ ∃ classify : Answer → Prop → Prop, ∀ e : Episode,
      classify e.publicAnswer (Bypass e) ↔ AttributableAgency witnessPast e := by
  rintro ⟨classify, correct⟩
  apply endorsement_under_evidence_intervention.2.2
  refine ⟨fun a => classify a False, fun d => ?_⟩
  simpa [Episode.publicAnswer, Bypass] using correct (.settled d true)

/-- Removing an option with no compensating gain changes the attainable set. -/
theorem practice_can_only_remove_an_option :
    ∃ law : Law, CausalInfluence law witnessPast ∧
      possibleAnswers law witnessPast ⊂ possibleAnswers law {witnessPast with practiced := false} := by
  let law : Law := fun p e => e = .imposed .attest ∨ (p.practiced = false ∧ e = .imposed .defer)
  have sub : possibleAnswers law witnessPast ⊆ possibleAnswers law {witnessPast with practiced := false} := by
    rintro a ⟨e, he | ⟨h, _⟩, ha⟩
    · exact ⟨e, Or.inl he, ha⟩
    · cases h
  have lost : .defer ∈ possibleAnswers law {witnessPast with practiced := false} :=
    ⟨_, Or.inr ⟨rfl, rfl⟩, rfl⟩
  have absent : .defer ∉ possibleAnswers law witnessPast := by
    rintro ⟨_, rfl | ⟨h, _⟩, ha⟩ <;> contradiction
  exact ⟨law, fun eqn => absent (eqn ▸ lost), sub, fun back => absent (back lost)⟩

theorem sufficiency_and_leeway_each_allow_bypass :
    ∃ fixed branching : Law,
      CausalSufficiency fixed witnessPast ∧ ¬ CausalInfluence fixed witnessPast ∧
      Branches branching witnessPast ∧ ¬ CausalSufficiency branching witnessPast ∧
      branching witnessPast (.imposed .attest) ∧ branching witnessPast (.imposed .defer) ∧
      (∀ e, fixed witnessPast e ∨ branching witnessPast e → Bypass e) := by
  let fixed : Law := fun _ e => e = .imposed .attest
  let branching : Law := fun _ e => fixed witnessPast e ∨ e = .imposed .defer
  have two : Branches branching witnessPast := ⟨_, _, Or.inl rfl, Or.inr rfl, by decide⟩
  refine ⟨fixed, branching, ⟨_, rfl, fun _ h => h⟩, fun h => h rfl, two,
    branching_excludes_sufficiency two, Or.inl rfl, Or.inr rfl, ?_⟩
  intro e he
  rcases he with h | h | h <;> exact ⟨_, h⟩

theorem empty_law_cannot_branch (p : Antecedent) : ¬ Branches (fun _ _ => False) p := by
  rintro ⟨_, _, impossible, _⟩
  exact impossible

theorem present_endorsement_cannot_supply_history :
    ∃ e, guidance witnessPast e ∧ guidance { witnessPast with canContest := false } e ∧
      AttributableAgency witnessPast e ∧ ¬ Bypass e ∧
      ¬ AttributableAgency { witnessPast with canContest := false } e :=
  ⟨_, rfl, rfl, guided_attribution, attributable_excludes_bypass guided_attribution,
    fun h => Bool.false_ne_true h.2.1⟩

theorem rehearsed_witness_acts_through_formation :
    let pastAt := fun t => { witnessPast with practiced := (rehearsal.atTime false t).disposition }
    consideredAnswer (pastAt 0) ≠ consideredAnswer (pastAt 3) ∧
      SituatedCore guidance (pastAt 3) :=
  ⟨by decide, compatibilist_model.1⟩

end Agency

/-! ## Cognitive Resonance Model (Claim 27) -/
namespace CRM

inductive Judgment where
  | low | high | insufficient
  deriving DecidableEq, Repr

inductive Concern where
  | identity | duty | hope | loyalty | vocation
  deriving DecidableEq, Repr

/-- Bool is the answer to one specific factual question. An absent prior or
unestablished event is unknown. A known empty appraisal records negligible
pressure. A listed concern has substantial reported pressure. -/
structure Case where
  prior : Option Bool
  establishedEvent : Option Bool
  pressuredConcerns : Option (List Concern)
  deriving DecidableEq

def PredictionError (c : Case) : Judgment :=
  match c.prior, c.establishedEvent with
  | some expected, some observed => if expected = observed then .low else .high
  | _, _ => .insufficient

def MeaningPressure (c : Case) : Judgment :=
  match c.pressuredConcerns with
  | none => .insufficient
  | some [] => .low
  | some (_ :: _) => .high

/-- All nine coding pairs have witnesses, including missing evidence on one
axis with a determinate judgment on the other. -/
theorem all_crm_pairs (error pressure : Judgment) :
    ∃ c, PredictionError c = error ∧ MeaningPressure c = pressure := by
  let observed := match error with
    | .low => some true | .high => some false | .insufficient => none
  let concerns : Option (List Concern) := match pressure with
    | .low => some [] | .high => some [.hope] | .insufficient => none
  refine ⟨⟨some true, observed, concerns⟩, ?_⟩
  cases error <;> cases pressure <;> exact ⟨rfl, rfl⟩

theorem neither_axis_identifies_the_other :
    (¬ ∀ c, PredictionError c = .high → MeaningPressure c = .high) ∧
    (¬ ∀ c, MeaningPressure c = .high → PredictionError c = .high) := by
  obtain ⟨bus, err, calm⟩ := all_crm_pairs .high .low
  obtain ⟨loss, expected, pressured⟩ := all_crm_pairs .low .high
  exact ⟨fun h => Judgment.noConfusion (calm.symm.trans (h bus err)),
    fun h => Judgment.noConfusion (expected.symm.trans (h loss pressured))⟩

/-- A vow may bind in both factual states. Even substantial pressure together
with a definite mismatch does not imply that the warranted obligation failed. -/
theorem failed_prediction_can_leave_a_binding_duty :
    ∃ (c : Case) (isOwed : Bool → Prop) (expected observed : Bool),
      c.prior = some expected ∧ c.establishedEvent = some observed ∧
      PredictionError c = .high ∧ MeaningPressure c = .high ∧
      c.pressuredConcerns = some [.duty] ∧ isOwed expected ∧ isOwed observed :=
  ⟨⟨some true, some false, some [.duty]⟩, fun _ => True, true, false,
    rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

inductive RepairObject where
  | prediction | sourceTrust | falseConviction | practicalNeed | availablePower
  | injury | chosenWrong | damagedRelation | institutionalConcealment
  deriving DecidableEq, Repr

inductive Capacity where
  | ready | limited | urgent | unknown
  deriving DecidableEq

inductive SourceStatus where
  | warranted | unresolved | defeated | unknown
  deriving DecidableEq

inductive Authority (Actor : Type) where
  | direct | other (responsible : Actor) | shared (partner : Actor) | unknown
  deriving DecidableEq

/-- The record is for one proposed action and one claimant. Mixed cases can
have several such entries with different responsible people and review times. -/
structure Proposal (Actor : Type) where
  observation : Case
  focal : Actor
  recipient : Actor
  target : Option RepairObject
  source : SourceStatus
  capacity : Capacity
  authority : Authority Actor
  reviewedNoIndication : Bool := false

inductive NextStep (Actor : Type) where
  | protectAndGetHelp | supportAndPace | assessCapacity | checkSource
  | withdrawDefeatedWarrant | identifyTarget | identifyAuthority
  | clarifyExpectation | clarifyAppraisal | examineMismatch | exploreConcern | nonintervention
  | act (actor recipient : Actor) (target : RepairObject)
  | coordinate (actor partner recipient : Actor) (target : RepairObject)
  deriving DecidableEq

/-- With no identified target, the two observations guide the next question.
A documented review can instead recommend leaving a sound arrangement in place. -/
def assessTarget {A} (p : Proposal A) : NextStep A :=
  if p.reviewedNoIndication then .nonintervention else
    match PredictionError p.observation, MeaningPressure p.observation with
    | .insufficient, _ => .clarifyExpectation
    | _, .insufficient => .clarifyAppraisal
    | .high, _ => .examineMismatch
    | .low, .high => .exploreConcern
    | .low, .low => .identifyTarget

/-- One admissible ordering for extended interpretation. Safety has priority.
The source status concerns the particular warrant for the proposed action. -/
def route {A} (p : Proposal A) : NextStep A :=
  match p.capacity with
  | .urgent => .protectAndGetHelp
  | .limited => .supportAndPace
  | .unknown => .assessCapacity
  | .ready =>
    match p.source, p.target with
    | .defeated, _ => .withdrawDefeatedWarrant
    | .unresolved, _ | .unknown, _ => .checkSource
    | .warranted, none => assessTarget p

    | .warranted, some obj =>
      match p.authority with
      | .direct => .act p.focal p.recipient obj
      | .other a => .act a p.recipient obj
      | .shared a => .coordinate p.focal a p.recipient obj
      | .unknown => .identifyAuthority

theorem individual_action_requires_warrant_and_authority {A} (p : Proposal A)
    (actor recipient : A) (obj : RepairObject)
    (h : route p = .act actor recipient obj) :
    p.capacity = .ready ∧ p.source = .warranted ∧ p.target = some obj ∧
    p.recipient = recipient ∧
    ((p.authority = .direct ∧ p.focal = actor) ∨ p.authority = .other actor) := by
  rcases p with ⟨obs, f, r, t, s, c, a, reviewed⟩
  cases c <;> cases s <;> simp_all [route]
  cases t with
  | none =>
    cases reviewed <;> cases he : PredictionError obs <;> cases hp : MeaningPressure obs <;>
      simp_all [assessTarget]
  | some obj => cases a <;> simp_all

/-- Hold the entire CRM observation and the proposed repair fixed. Source,
capacity, and authority can each independently change the warranted next step. -/
theorem same_event_different_routes :
    ∃ p : Proposal Bool,
      PredictionError p.observation = .high ∧ MeaningPressure p.observation = .low ∧
      route p = .act true false .institutionalConcealment ∧
      route { p with source := .unresolved } = .checkSource ∧
      route { p with source := .unresolved, capacity := .urgent } = .protectAndGetHelp ∧
      route { p with authority := .unknown } = .identifyAuthority ∧
      route { p with target := some .sourceTrust } = .act true false .sourceTrust := by
  exact ⟨⟨⟨some true, some false, some []⟩, false, false,
    some .institutionalConcealment, .warranted, .ready, .other true, false⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same proposal with only the factual prior or appraisal changed leads
to different questions. An absent entry calls for evidence on that axis. -/
theorem changing_only_the_observation_changes_triage :
    ∃ p : Proposal Bool,
      route p = .identifyTarget ∧
      route {p with observation.prior := some false} = .examineMismatch ∧
      route {p with observation.pressuredConcerns := some [.hope]} = .exploreConcern ∧
      route {p with observation.prior := none} = .clarifyExpectation ∧
      route {p with observation.pressuredConcerns := none} = .clarifyAppraisal :=
  ⟨⟨⟨some true, some true, some []⟩, false, false, none, .warranted, .ready, .unknown, false⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Independent review of the named recipient, the object, and each actor's
jurisdiction. A finding that it is safe to wait is assessed for this recipient. -/
structure ReviewFacts (A : Type) where
  warrantConfirmed : Bool
  ready : A → Bool
  fitting : A → RepairObject → Bool
  authorized : A → A → RepairObject → Bool
  safeToWait : A → Bool

/-- Review returns an action only when its external factual and authority
checks succeed. Other triage outputs are requests for further work. -/
def reviewedAction {A} (facts : ReviewFacts A) (p : Proposal A) : Option (NextStep A) :=
  if facts.warrantConfirmed && facts.ready p.focal then
    match route p with
    | .act a r o =>
      if facts.fitting r o && facts.authorized a r o then some (.act a r o) else none
    | .coordinate a b r o =>
      if facts.fitting r o && facts.authorized a r o && facts.authorized b r o then
        some (.coordinate a b r o) else none
    | .nonintervention => if facts.safeToWait p.recipient then some .nonintervention else none
    | _ => none
  else none

theorem reviewed_individual_action_iff {A} (facts : ReviewFacts A) (p : Proposal A)
    (a r : A) (o : RepairObject) :
    reviewedAction facts p = some (.act a r o) ↔
      route p = .act a r o ∧ facts.warrantConfirmed ∧ facts.ready p.focal ∧
      facts.fitting r o ∧ facts.authorized a r o := by
  cases step : route p <;> simp [reviewedAction, step, and_assoc]
  grind

theorem nonintervention_requires_independent_review {A} (facts : ReviewFacts A) (p : Proposal A) :
    reviewedAction facts p = some .nonintervention ↔
      route p = .nonintervention ∧ facts.warrantConfirmed ∧ facts.ready p.focal ∧
      facts.safeToWait p.recipient := by
  cases step : route p <;> simp [reviewedAction, step, and_assoc]

private def officeFacts : ReviewFacts Bool where
  warrantConfirmed := true
  ready := fun _ => true
  fitting r o := !r && decide (o = .institutionalConcealment)
  authorized a r o := a && !r && decide (o = .institutionalConcealment)
  safeToWait := fun r => r

/-- Neither an incorrect actor nor an invented object passes independent
review. A coordinated recommendation also needs authority for its partner. -/
theorem reliable_event_report_can_coexist_with_wrong_target :
    ∃ p : Proposal Bool, p.source = .warranted ∧
      reviewedAction officeFacts p = some (.act true false .institutionalConcealment) ∧
      route {p with authority := .direct} = .act false false .institutionalConcealment ∧
      reviewedAction officeFacts {p with authority := .direct} = none ∧
      route {p with target := some .falseConviction} = .act true false .falseConviction ∧
      reviewedAction officeFacts {p with target := some .falseConviction} = none ∧
      reviewedAction officeFacts {p with focal := true, authority := .shared false} = none :=
  ⟨⟨⟨some true, some false, some []⟩, false, false, some .institutionalConcealment,
    .warranted, .ready, .other true, false⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- High meaning pressure can accompany a justified decision to wait. Merely
omitting a target, changing the recipient, or recording urgency changes the result. -/
theorem justified_nonintervention_at_followup :
    ∃ p : Proposal Bool, MeaningPressure p.observation = .high ∧
      reviewedAction officeFacts p = some .nonintervention ∧
      route {p with reviewedNoIndication := false} = .exploreConcern ∧
      reviewedAction officeFacts {p with recipient := false} = none ∧
      route {p with capacity := .urgent} = .protectAndGetHelp :=
  ⟨⟨⟨some false, some false, some [.hope]⟩, true, true, none, .warranted, .ready,
    .unknown, true⟩, rfl, rfl, rfl, rfl, rfl⟩

open DDF.Reality.HumanBecomingAndDevelopment (TaskDemand CanAnswer)

/-- Immediate danger takes priority. With safety established, task demands
and noise are assessed at the focal person's own visit. -/
def atVisit {A N C} (p : Proposal A) (lives : Lives A N C) (t : Nat)
    (danger : Option Bool) (task : Option (TaskDemand × Nat)) : Proposal A :=
  let s := (lives p.focal).val.state t
  {p with capacity := match danger, task with
    | some true, _ => .urgent
    | some false, some (d, noise) =>
      if CanAnswer s.toFormationState s.bodilyCapacity d noise then .ready else .limited
    | _, _ => .unknown}

theorem crm_route_limited_at_visit {A N C} (p : Proposal A) (lives : Lives A N C)
    (t : Nat) (d : TaskDemand) (noise : Nat)
    (limited : ¬ CanAnswer ((lives p.focal).val.state t).toFormationState
      ((lives p.focal).val.state t).bodilyCapacity d noise) :
    let assessed := fun b => atVisit p lives t (some b) (some (d, noise))
    (assessed false).observation = (assessed true).observation ∧
    route (assessed false) = .supportAndPace ∧ route (assessed true) = .protectAndGetHelp ∧
    route (atVisit p lives t (some false) none) = .assessCapacity ∧
    route (atVisit p lives t none (some (d, noise))) = .assessCapacity := by
  simp [atVisit, route, limited]

end CRM

/-! ## A continuing public undertaking (Claims 4, 5, 33) -/
namespace Mediation

inductive Medium where
  | writtenRecord | spokenTestimony
  deriving DecidableEq

inductive Origin where
  | created | uncreated
  deriving DecidableEq

/-- Both media in this small domain are creaturely means of embodied reception. -/
def Medium.origin : Medium → Origin
  | .writtenRecord | .spokenTestimony => .created

inductive Rule where
  | suppressClaim | hearClaim
  deriving DecidableEq

inductive Office where
  | archivist | board | reviewer | steward
  deriving DecidableEq, Repr

structure OfficeID where
  serial : Nat
  deriving DecidableEq

structure ClaimID where
  serial : Nat
  deriving DecidableEq

inductive Remedy where
  | restitution | hearing
  deriving DecidableEq

structure Obligation (P : Type) where
  claimId : ClaimID
  claimant : P
  owed : Remedy
  deriving DecidableEq

/-- Exhibits identify the actual evidence sent with this claim. -/
structure ClaimFile (P : Type) extends Obligation P where
  exhibits : List Nat
  originalReport : Bool
  correctionOnFile : Bool
  deriving DecidableEq

open DDF.Reality.InstitutionsPowerAndAccountability (EntrustedInstitution ReviewLever)

/-- A case record at a visit. The office ID survives changes of staff and policy. -/
structure Institution (Person : Type) extends ClaimFile Person where
  officeId : OfficeID
  holder : Office → Person
  medium : Medium
  rule : Rule
  reviewExposure : Finset ReviewLever := ∅
  authorizedRemedy : Bool
  funded : Bool
  accessible : Bool
  received : Bool

/-- Deliberate administrative suppression is the corruption modeled here.
A missing record or resource may impede delivery for other reasons. -/
def AdministrativeCorruption {P} (i : Institution P) : Prop := i.rule = .suppressClaim

/-- A reference records either a named person or an institutional case record. -/
inductive Referent (P : Type) where
  | soul (p : P)
  | institution (i : Institution P)

def personalBearer {P} : Referent P → Option P
  | .soul p => some p
  | .institution _ => none

/-- Consequence of the reference representation. The institutional tag makes
`personalBearer` return `none` and is disjoint from the personal tag.
`office_id_cannot_identify_a_continuing_holder` gives the result about incumbency.
A conclusion about a subject of experience would require an independent criterion
for personal subjecthood. -/
theorem institution_is_no_personal_bearer {P} (i : Institution P) :
    ¬ ∃ p, personalBearer (.institution i) = some p ∨
      Referent.institution i = .soul p := by
  rintro ⟨p, h | h⟩ <;> cases h

def succession {P} (i : Institution P) (next : Office → P) : Institution P :=
  { i with holder := next }

def independentReview {P} [DecidableEq P] (i : Institution P) : Bool :=
  i.correctionOnFile && decide (i.rule = .hearClaim) &&
    decide (i.holder .board ≠ i.holder .reviewer) && decide (i.reviewExposure = ∅)

/-- Commission and exposure are specific to this board and this claimant. -/
def reviewRights {P} [DecidableEq P] (i : Institution P) : EntrustedInstitution P P where
  commissioned board claimant := if board = i.holder .board ∧ claimant = i.claimant
    then {i.holder .reviewer} else ∅
  eligible _ _ _ := i.correctionOnFile = true ∧ i.rule = .hearClaim
  exposure _ _ _ := ↑i.reviewExposure

theorem review_iff_independent_accountability {P} [DecidableEq P] (i : Institution P) :
    independentReview i = true ↔
      (reviewRights i).IndependentAccountability (i.holder .board) i.claimant := by
  rw [EntrustedInstitution.independent_iff_protected_route]
  simp [independentReview, reviewRights, and_assoc]

/-- The office determines what can change. The named actor must hold it. A
funded payment reaches the claimant only on the assumed usable delivery route. -/
def exercise {P} [DecidableEq P] (i : Institution P) (actor : P) (office : Office) :
    Institution P :=
  if actor ≠ i.holder office then i else
    match office with
    | .archivist => { i with correctionOnFile := true }
    | .board => { i with rule := .hearClaim }
    | .reviewer => { i with authorizedRemedy := i.authorizedRemedy || independentReview i }
    | .steward =>
      { i with received := i.received || (i.authorizedRemedy && i.funded && i.accessible) }

def byHolder {P} [DecidableEq P] (i : Institution P) (o : Office) : Institution P :=
  exercise i (i.holder o) o

def repair {P} [DecidableEq P] (i : Institution P) : Institution P :=
  let annotated := byHolder i .archivist
  let openRule := byHolder annotated .board
  let reviewed := byHolder openRule .reviewer
  byHolder reviewed .steward

/-- Replaying any sequence, including actions attempted by outsiders, preserves
the office, the obligation and its original evidence throughout the history. -/
theorem exercise_history_preserves_identity {P} [DecidableEq P] (i : Institution P)
    (acts : List (P × Office)) :
    let last := acts.foldl (fun s a => exercise s a.1 a.2) i
    last.officeId = i.officeId ∧ last.toObligation = i.toObligation ∧
      last.exhibits = i.exhibits ∧ last.originalReport = i.originalReport := by
  induction acts generalizing i with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons act rest ih =>
    rcases act with ⟨actor, office⟩
    have h := ih (exercise i actor office)
    cases office <;> simp only [List.foldl_cons, exercise] at h ⊢ <;> split at h <;> simp_all

/-- Consequence of the action representation. The holder check in `exercise` returns
the input record when the named actor lacks the office. The effect on claimant receipt
is established by `receipt_depends_on_authorized_acts_after_turnover`. -/
theorem unauthorized_actor_cannot_revise {P} [DecidableEq P] (i : Institution P)
    (actor : P) (o : Office) (outsideOffice : actor ≠ i.holder o) :
    (exercise i actor o).correctionOnFile = i.correctionOnFile ∧
    (exercise i actor o).rule = i.rule ∧ (exercise i actor o).received = i.received := by
  simp [exercise, outsideOffice]

/-- With a fresh, unpaid claim, the four accountable acts can deliver precisely
when the independent review, resource, and access conditions hold in this model. -/
theorem repair_reaches_claimant_iff {P} [DecidableEq P] (i : Institution P)
    (fresh : i.authorizedRemedy = false) (unpaid : i.received = false) :
    ((repair i).received = true ↔
      i.holder .board ≠ i.holder .reviewer ∧ i.reviewExposure = ∅ ∧
        i.funded = true ∧ i.accessible = true) ∧
    (repair i).originalReport = i.originalReport ∧ (repair i).claimant = i.claimant ∧
    (repair i).correctionOnFile = true ∧ (repair i).rule = .hearClaim := by
  simp [repair, byHolder, exercise, independentReview,
    fresh, unpaid, and_assoc]

inductive Resident where
  | witness | ada | ben | chen | dev | erin | farah | giulia | hugo
  deriving DecidableEq

private def roster : Office → Resident
  | .archivist => .ada | .board => .ben | .reviewer => .chen | .steward => .dev

private def successors : Office → Resident
  | .archivist => .erin | .board => .farah | .reviewer => .giulia | .steward => .hugo

private def suppressed : Institution Resident :=
  { officeId := ⟨1⟩, claimId := ⟨7⟩, owed := .restitution, exhibits := [11, 23],
    holder := roster, claimant := .witness, medium := .writtenRecord, originalReport := true,
    correctionOnFile := false, rule := .suppressClaim, authorizedRemedy := false,
    funded := true, accessible := true, received := false }

theorem same_created_medium_different_administration :
    ∃ bad good : Institution Resident, bad.medium = good.medium ∧
      bad.medium.origin = .created ∧ AdministrativeCorruption bad ∧
      ¬ AdministrativeCorruption good ∧ bad.received = false ∧ good.received = true :=
  ⟨suppressed, repair suppressed, rfl, rfl, rfl, by
    unfold AdministrativeCorruption
    decide, rfl, rfl⟩

theorem replacing_staff_alone_leaves_suppression_operative :
    ∃ i : Institution Resident, ∃ next : Office → Resident,
      let successor := succession i next
      (∀ old new, i.holder old ≠ successor.holder new) ∧
      successor.officeId = i.officeId ∧ successor.toClaimFile = i.toClaimFile ∧
      AdministrativeCorruption i ∧ AdministrativeCorruption successor ∧
      (byHolder (byHolder successor .reviewer) .steward).received = false ∧
      (repair successor).received = true := by
  refine ⟨suppressed, successors, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro old new
  cases old <;> cases new <;> decide

/-- The office ID and claim file persist through a full turnover. Any resident
selected by that ID would have to hold a role on both disjoint rosters to qualify
as a continuing incumbent. -/
theorem office_id_cannot_identify_a_continuing_holder :
    ¬ ∃ bearer : OfficeID → Resident, ∀ i : Institution Resident,
      ∃ role, i.holder role = bearer i.officeId := by
  rintro ⟨bearer, holds⟩
  obtain ⟨i, next, disjoint, sameId, _⟩ := replacing_staff_alone_leaves_suppression_operative
  obtain ⟨oldRole, oldHeld⟩ := holds i
  obtain ⟨newRole, newHeld⟩ := holds (succession i next)
  exact disjoint oldRole newRole (oldHeld.trans ((congrArg bearer sameId).symm.trans newHeld.symm))

/-- After full turnover, the former archivist's attempt leaves the claim unpaid.
The same remaining three acts deliver when the new archivist acts. Giving the
board control over the evidence prevents delivery even with all four acts. -/
theorem receipt_depends_on_authorized_acts_after_turnover :
    let successor := succession suppressed successors
    let finish := fun s : Institution Resident =>
      byHolder (byHolder (byHolder s .board) .reviewer) .steward
    (finish (exercise successor (roster .archivist) .archivist)).received = false ∧
    (finish (byHolder successor .archivist)).received = true ∧
    (repair {successor with reviewExposure := {.evidence}}).received = false := by
  decide

/-- Receipt at a given follow-up can fail after record, rule, oversight, and
funding have all been repaired. The operative delivery route must work too. -/
theorem approved_remedy_can_still_be_unreceived :
    ∃ i : Institution Resident, i.correctionOnFile = true ∧ i.rule = .hearClaim ∧
      i.authorizedRemedy = true ∧ i.funded = true ∧ i.received = false ∧
      (byHolder { i with accessible := true } .steward).received = true :=
  ⟨repair { suppressed with accessible := false }, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A receiving desk supplies its own staff, review rights and delivery resources. -/
structure ReceivingDesk (P : Type) where
  officeId : OfficeID
  holder : Office → P
  medium : Medium
  reviewExposure : Finset ReviewLever
  funded : Bool
  accessible : Bool

structure Handoff (P : Type) where
  source : OfficeID
  destination : OfficeID
  file : ClaimFile P
  releasedBy : P
  acceptedBy : Option P

/-- Intake verifies the two office addresses, both officeholders and the
entire outgoing file. Receipt requires a later act on the receiving channel. -/
def acceptHandoff {P} [DecidableEq P] (old : Institution P) (desk : ReceivingDesk P)
    (h : Handoff P) : Option (Institution P) :=
  if h.source = old.officeId ∧ h.destination = desk.officeId ∧ h.source ≠ h.destination ∧
      old.received = false ∧ h.file = old.toClaimFile ∧ h.releasedBy = old.holder .board ∧
      h.acceptedBy = some (desk.holder .board) then
    some {
      toClaimFile := h.file, officeId := desk.officeId, holder := desk.holder
      medium := desk.medium, rule := .hearClaim, reviewExposure := desk.reviewExposure
      authorizedRemedy := false, funded := desk.funded, accessible := desk.accessible
      received := false }
  else none

theorem accepted_handoff_preserves_file {P} [DecidableEq P] {old next : Institution P}
    {desk : ReceivingDesk P} {h : Handoff P} (accepted : acceptHandoff old desk h = some next) :
    next.toClaimFile = old.toClaimFile ∧ next.officeId = h.destination ∧
      old.officeId ≠ next.officeId ∧ h.releasedBy = old.holder .board ∧
      h.acceptedBy = some (next.holder .board) ∧ next.received = false := by
  unfold acceptHandoff at accepted
  split at accepted
  · rename_i valid
    obtain ⟨src, dst, apart, _, file, released, signed⟩ := valid
    cases accepted
    exact ⟨file, dst.symm, src ▸ dst ▸ apart, released, signed, rfl⟩
  · contradiction

/-- Delivery on the second channel follows signed intake. Rejection, changing
the claimant, and dropping an exhibit each independently defeat that intake. -/
theorem transfer_can_use_a_different_channel :
    ∃ (old next : Institution Resident) (desk : ReceivingDesk Resident) (h : Handoff Resident),
      acceptHandoff old desk h = some next ∧ h.acceptedBy = some (next.holder .board) ∧
      old.officeId ≠ next.officeId ∧ old.medium ≠ next.medium ∧
      old.holder .reviewer ≠ next.holder .reviewer ∧ old.accessible = false ∧
      (repair old).received = false ∧ next.received = false ∧
      (byHolder (byHolder next .reviewer) .steward).received = true ∧
      next.toClaimFile = old.toClaimFile ∧ old.exhibits ≠ [] ∧
      acceptHandoff old desk {h with acceptedBy := none} = none ∧
      acceptHandoff old desk {h with file.claimant := .ada} = none ∧
      acceptHandoff old desk {h with file.exhibits := [11]} = none := by
  let old := byHolder {suppressed with accessible := false} .archivist
  let desk : ReceivingDesk Resident := ⟨⟨2⟩, successors, .spokenTestimony, ∅, true, true⟩
  let h : Handoff Resident := ⟨old.officeId, desk.officeId, old.toClaimFile, .ben, some .farah⟩
  let next : Institution Resident := {
    toClaimFile := h.file, officeId := desk.officeId
    holder := desk.holder, medium := desk.medium, rule := .hearClaim, authorizedRemedy := false
    funded := true, accessible := true, received := false }
  refine ⟨old, next, desk, h, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  all_goals decide +revert

/-- A delivery names its channel and obligation independently of mutable records. -/
inductive Receipt (P : Type) where
  | byOffice (office : OfficeID) (claim : Obligation P) (medium : Medium)
  | byNeighbor (giver : P) (claim : Obligation P) (medium : Medium)

def Receipt.carrier {P} : Receipt P → Medium
  | .byOffice _ _ m => m
  | .byNeighbor _ _ m => m

def Receipt.forClaim {P} : Receipt P → Obligation P
  | .byOffice _ c _ | .byNeighbor _ c _ => c

def Receipt.usesOffice {P} (i : Institution P) : Receipt P → Prop
  | .byOffice id _ _ => id = i.officeId
  | .byNeighbor _ _ _ => False

/-- Office status, offers, physical access and uptake at a single visit. -/
structure Visit (P : Type) where
  offices : OfficeID → Option (Institution P)
  offered : P → Obligation P → Medium → Prop
  reaches : P → P → Medium → Prop
  accepts : P → Obligation P → Medium → Prop

def Receipt.DeliveredAt {P} (v : Visit P) : Receipt P → Prop
  | .byOffice id c medium => ∃ s, v.offices id = some s ∧ s.officeId = id ∧
      s.toObligation = c ∧ s.medium = medium ∧ s.rule = .hearClaim ∧ s.received = true
  | .byNeighbor giver c medium =>
      v.offered giver c medium ∧ v.reaches giver c.claimant medium ∧ v.accepts giver c medium

theorem office_delivery_at_current_record {P} (v : Visit P) (i : Institution P)
    (current : v.offices i.officeId = some i) (c : Obligation P) (m : Medium) :
    (Receipt.byOffice i.officeId c m).DeliveredAt v ↔
      i.toObligation = c ∧ i.medium = m ∧ i.rule = .hearClaim ∧ i.received = true := by
  simp [Receipt.DeliveredAt, current]

theorem annotation_preserves_office_use :
    ∃ old : Institution Resident, let updated := byHolder old .archivist
      let entry := Receipt.byOffice updated.officeId updated.toObligation updated.medium
      old.correctionOnFile ≠ updated.correctionOnFile ∧ entry.usesOffice old ∧
        entry.usesOffice updated ∧ entry.forClaim = old.toObligation :=
  ⟨suppressed, by decide, rfl, rfl, rfl⟩

/-- One receipt describes the same office and claim at both visits. It becomes
deliverable after repair. Reusing the claimant and remedy for a different
claim number fails even at that successful visit. -/
theorem reopened_office_delivers_only_its_live_claim :
    ∃ (old : Institution Resident) (before after : Visit Resident),
      let next := repair old
      let entry := Receipt.byOffice old.officeId old.toObligation old.medium
      before.offices old.officeId = some old ∧ after.offices old.officeId = some next ∧
      entry.usesOffice next ∧ ¬ entry.DeliveredAt before ∧ entry.DeliveredAt after ∧
      ∀ otherId ≠ old.claimId, ¬ (Receipt.byOffice old.officeId
        {old.toObligation with claimId := otherId} old.medium).DeliveredAt after := by
  let visit := fun s : Institution Resident => (⟨fun id => if id = s.officeId then some s else none,
    fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩ : Visit Resident)
  have current (s : Institution Resident) : (visit s).offices s.officeId = some s := by simp [visit]
  let old := suppressed
  let next := repair old
  refine ⟨old, visit old, visit next, current old, current next, rfl, ?_, ?_, ?_⟩
  · intro delivered
    have h := (office_delivery_at_current_record _ _ (current old) _ _).mp delivered
    exact Rule.noConfusion h.2.2.1
  · exact (office_delivery_at_current_record _ _ (current next) _ _).mpr ⟨rfl, rfl, rfl, rfl⟩
  · intro otherId different delivered
    have h := (office_delivery_at_current_record _ _ (current next) _ _).mp delivered
    exact different (congrArg Obligation.claimId h.1).symm

/-- Failure of a particular office excludes effective receipt only with a
premise that every effective route for this claim still uses that office. -/
theorem blocked_sole_route_prevents_receipt {P} (i : Institution P) (v : Visit P)
    (current : v.offices i.officeId = some i) (blocked : i.rule ≠ .hearClaim)
    (soleRoute : ∀ r : Receipt P, r.forClaim = i.toObligation → r.DeliveredAt v → r.usesOffice i) :
    ¬ ∃ r : Receipt P, r.forClaim = i.toObligation ∧ r.DeliveredAt v := by
  rintro ⟨r, claim, delivered⟩
  have uses := soleRoute r claim delivered
  cases r with
  | byOffice id c m =>
    change id = i.officeId at uses
    obtain ⟨s, lookup, _, _, _, hears, _⟩ := delivered
    rw [uses, current] at lookup
    exact blocked (Option.some.inj lookup ▸ hears)
  | byNeighbor => exact uses

theorem local_mediation_without_office_permission :
    (∀ r : Receipt Resident, r.carrier.origin = .created) ∧
    ∃ (i : Institution Resident) (r : Receipt Resident),
      i.rule ≠ .hearClaim ∧ r = .byNeighbor .dev i.toObligation .spokenTestimony := by
  constructor
  · intro r
    cases r.carrier <;> rfl
  · exact ⟨suppressed, _, by decide, rfl⟩

/-- One source can offer through a neighbor while the board suppresses the
case. At matched office status and offer, the encounter and the recipient's
uptake each make a difference to delivery. This witnesses a possible route. -/
theorem office_cannot_veto_every_gift :
    ∃ (i : Institution Resident) (v : Visit Resident) (r : Receipt Resident),
      v.offices i.officeId = some i ∧ i.rule ≠ .hearClaim ∧
      r.forClaim = i.toObligation ∧ r.carrier.origin = .created ∧ ¬ r.usesOffice i ∧
      r.DeliveredAt v ∧ ¬ r.DeliveredAt {v with reaches := fun _ _ _ => False} ∧
      ¬ r.DeliveredAt {v with accepts := fun _ _ _ => False} ∧
      ¬ r.DeliveredAt {v with offered := fun _ _ _ => False} := by
  let i := suppressed
  let v : Visit Resident := {
    offices := fun id => if id = i.officeId then some i else none
    offered := fun giver c m => giver = .dev ∧ c = i.toObligation ∧ m = .spokenTestimony
    reaches := fun giver recipient _ => giver = .dev ∧ recipient = .witness
    accepts := fun giver c _ => giver = .dev ∧ c = i.toObligation }
  refine ⟨i, v, .byNeighbor .dev i.toObligation .spokenTestimony, by simp [v], by decide,
    rfl, rfl, id, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact fun h => h.2.1
  · exact fun h => h.2.2
  · exact fun h => h.1

end Mediation

/-! ## Arithmetic checks on the locked examples -/
namespace SourceChecks

open MeasureTheory ProbabilityTheory DDF.Foundations.StatisticalPowerAndEvidence
open scoped BigOperators ProbabilityTheory

/-- Algebraic compatibility of the two variance summaries. The observation-level
derivation is given below for two balanced arms. -/
theorem design_effect_under_cluster_assumptions (m k v ρ teamVar contrastVar : ℚ)
    (positiveSize : 0 < m) (positiveTeams : 0 < k)
    (withinTeam : m^2 * teamVar = m*v + m*(m-1)*(ρ*v))
    (acrossTeamsAndArms : k * contrastVar = 2 * teamVar) :
    contrastVar = 2*v*(1 + (m-1)*ρ) / (k*m) := by
  have adjusted : m * teamVar = v * (1 + (m-1)*ρ) := by
    apply mul_left_cancel₀ (ne_of_gt positiveSize)
    calc
      m * (m * teamVar) = m^2 * teamVar := by ring
      _ = m*v + m*(m-1)*(ρ*v) := withinTeam
      _ = m * (v * (1 + (m-1)*ρ)) := by ring
  apply (eq_div_iff (ne_of_gt (mul_pos positiveTeams positiveSize))).2
  calc
    contrastVar * (k*m) = (k * contrastVar) * m := by ring
    _ = (2 * teamVar) * m := by rw [acrossTeamsAndArms]
    _ = 2 * (m * teamVar) := by ring
    _ = 2*v*(1 + (m-1)*ρ) := by rw [adjusted, mul_assoc]

/-- Equal weights within each team and among the teams in each arm. -/
noncomputable def sampleMean {Ω : Type*} {n : Nat} (x : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun w => (∑ j, x j w) / n

private theorem mean_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Nat}
    {x : Fin n → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 μ) : MemLp (sampleMean x) 2 μ := by
  unfold sampleMean
  simpa only [div_eq_mul_inv] using
    (memLp_finsetSum Finset.univ (fun j _ => hx j)).mul_const (n : ℝ)⁻¹

private theorem covariance_means_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : Nat} {x : Fin m → Ω → ℝ}
    {y : Fin n → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 μ) (hy : ∀ j, MemLp (y j) 2 μ)
    (apart : ∀ i j, cov[x i, y j; μ] = 0) : cov[sampleMean x, sampleMean y; μ] = 0 := by
  unfold sampleMean
  rw [covariance_fun_div_left, covariance_fun_div_right, covariance_fun_sum_fun_sum hx hy]
  simp [apart]

private theorem mean_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : Nat} (hn : 0 < n)
    {x : Fin n → Ω → ℝ} {v ρ : ℝ} (hx : ∀ i, MemLp (x i) 2 μ)
    (marginal : ∀ i, Var[x i; μ] = v)
    (within : ∀ i j, i ≠ j → cov[x i, x j; μ] = ρ*v) :
    Var[sampleMean x; μ] = v / n * designEffect n ρ := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold sampleMean
  simpa using variance_mean_eq_designEffect
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun i _ => hx i) (fun i _ => marginal i) (fun i _ j _ => within i j)

/-- From person-level observations, the variance of treatment mean minus control
mean for k teams per arm and m observations per team. The cross-team hypothesis
includes pairs in opposite arms. It is a sampling assumption about families. -/
theorem variance_balanced_arm_difference {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k m : Nat} (hk : 0 < k) (hm : 0 < m)
    (x : (Bool × Fin k) → Fin m → Ω → ℝ) {v ρ : ℝ}
    (square : ∀ g i, MemLp (x g i) 2 μ) (marginal : ∀ g i, Var[x g i; μ] = v)
    (within : ∀ g i j, i ≠ j → cov[x g i, x g j; μ] = ρ*v)
    (between : ∀ g h, g ≠ h → ∀ i j, cov[x g i, x h j; μ] = 0) :
    let arm := fun a => sampleMean (fun team => sampleMean (x (a, team)))
    Var[fun w => arm true w - arm false w; μ] = 2*v*designEffect m ρ/(k*m) := by
  let team := fun g => sampleMean (x g)
  have integrableTeam g : MemLp (team g) 2 μ := mean_memLp (square g)
  have teamVar g : Var[team g; μ] = v / m * designEffect m ρ :=
    mean_variance hm (square g) (marginal g) (within g)
  have teamCov g h (hne : g ≠ h) : cov[team g, team h; μ] = 0 :=
    covariance_means_zero (square g) (square h) (between g h hne)
  let arm := fun a => sampleMean (fun t => team (a, t))
  have armVar a : Var[arm a; μ] = v / m * designEffect m ρ / k := by
    have h := mean_variance hk (fun t => integrableTeam (a, t)) (fun t => teamVar (a, t))
      (ρ := 0) (fun i j hij => by simpa using teamCov (a, i) (a, j) (by simpa using hij))
    simpa [arm, designEffect] using h
  have armCov : cov[arm true, arm false; μ] = 0 :=
    covariance_means_zero (fun i => integrableTeam (true, i)) (fun j => integrableTeam (false, j))
      (fun i j => teamCov (true, i) (false, j) (by simp))
  change Var[fun w => arm true w - arm false w; μ] = _
  rw [variance_fun_sub (mean_memLp (fun i => integrableTeam (true, i)))
    (mean_memLp (fun i => integrableTeam (false, i))), armCov, armVar, armVar]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Scalar part of the balanced-arm benefit planner in either exact rationals or reals. -/
def planValue {K : Type*} [Field K] (zAlpha zPower p deff m gap : K) : K :=
  2 * (zAlpha + zPower)^2 * p * (1-p) * deff / (m * gap^2)

/-- Arithmetic part of the planning approximation. Superiority planning needs
a positive net benefit above the margin. Squaring the gap hides its sign. -/
def plannedTeams (zAlpha zPower p designEffect m netMargin : ℚ) : Option ℚ :=
  if 0 < m ∧ 0 < netMargin then
    some (planValue zAlpha zPower p designEffect m netMargin)
  else none

theorem planValue_cast (za zb p deff m gap : ℚ) :
    ((planValue za zb p deff m gap : ℚ) : ℝ) = planValue (za : ℝ) zb p deff m gap := by
  simp [planValue]

theorem planning_example_rounds_up_to_48 :
    let deff : ℚ := 1 + (10 - 1) * (5 / 100)
    let plan := plannedTeams (196/100) (84/100) (70/100) deff 10
    let k : ℚ := 477456/10000
    deff = 145/100 ∧ plan (10/100) = some k ∧ 47 < k ∧ k ≤ 48 ∧
      plan (-10/100) = none := by norm_num [plannedTeams, planValue]

/-- Least teams per arm for the benefit endpoint under the stated common
Bernoulli variance approximation and rounded quantiles. -/
theorem appendixD_min_teams :
    let n := planValue (196/100 : ℝ) (84/100) (70/100) (designEffect 10 (5/100)) 10 (10/100)
    n = 477456/10000 ∧ ∀ k : Nat, n ≤ k ↔ 48 ≤ k := by
  dsimp [planValue, designEffect]
  constructor
  · norm_num
  · intro k
    norm_num
    constructor
    · intro h
      by_contra! small
      have bound : (k : ℝ) ≤ 47 := by exact_mod_cast (show k ≤ 47 by omega)
      linarith
    · intro h
      have bound : (48 : ℝ) ≤ k := by exact_mod_cast h
      linarith

inductive TrialClaim where
  | superiorBenefit | lowerCostWithProtections
  deriving DecidableEq

/-- Alternative success claims each receive an error budget. Shared endpoints
are allowed because the sum bound needs no independence premise. -/
theorem alternative_routes_fwer_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (trueNulls : Finset TrialClaim)
    (reject : TrialClaim → Set Ω) (budget : TrialClaim → ℝ) {α : ℝ}
    (bound : ∀ r ∈ trueNulls, μ.real (reject r) ≤ budget r)
    (allocated : ∑ r ∈ trueNulls, budget r ≤ α) :
    μ.real (⋃ r ∈ trueNulls, reject r) ≤ α :=
  prob_any_rejection_le_of_sum_le trueNulls bound allocated

/-- Two equally weighted binary family draws give four equally likely worlds.
Team one sees the first draw. Team two sees either an independent family or
the same family. Both teams individually have a one-half success rate. -/
def expectation (f : Bool → Bool → ℚ) : ℚ :=
  (f false false + f false true + f true false + f true true) / 4

def variance (f : Bool → Bool → ℚ) : ℚ :=
  expectation (fun a b => (f a b - expectation f)^2)

def success (a : Bool) : ℚ := if a then 1 else 0

theorem shared_family_changes_precision :
    let first := fun (a _ : Bool) => success a
    let second := fun (_ b : Bool) => success b
    expectation first = expectation second ∧ expectation first = 1/2 ∧
      variance first = 1/4 ∧ variance second = 1/4 ∧
      variance (fun a b => first a b - second a b) = 1/2 ∧
      variance (fun a b => first a b - first a b) = 0 ∧
      variance (fun a b => (first a b + second a b) / 2) = 1/8 ∧
      variance (fun a b => (first a b + first a b) / 2) = 1/4 := by
  norm_num [expectation, variance, success]

/-- Four independent fair family draws, with two teams per arm. Under partial
overlap one control team draws on the first treatment family. The other two
teams retain independent outcomes, so the paired contrast still varies. -/
theorem one_shared_family_changes_arm_contrast :
    let treatment := fun a b => (success a + success b) / 2
    let control := fun c d => (success c + success d) / 2
    let average := fun f : Bool → Bool → Bool → Bool → ℚ =>
      expectation (fun a b => expectation (f a b))
    let var := fun f : Bool → Bool → Bool → Bool → ℚ =>
      average (fun a b c d => (f a b c d - average f)^2)
    let independent := fun a b c d => treatment a b - control c d
    let overlapping := fun a b (_ : Bool) d => treatment a b - control a d
    average independent = 0 ∧ average overlapping = 0 ∧
      var independent = 1/4 ∧ var overlapping = 1/8 := by
  norm_num [expectation, success]

theorem reported_counts :
    16 * 96 = 1536 ∧ 16 * 32 = 512 ∧
    1024 * 48 + 48 + 48 * 2 + 2 = 49298 ∧
    (3/6 : ℚ) = 1/2 ∧ (4/8 : ℚ) = 1/2 := by norm_num

end SourceChecks

/-!
## Founding CRM 15-Code Action Taxonomy and Non-Scalar Safety Impossibility

Formalizes the fifteen distinct individual field action tokens (`CRMActionCode`),
the unconditional `CAP-red` mandatory bypass (`protect`, `document`, `refer`,
`escalate`) independent of `PE` and `ST`, and the impossibility of faithfully
embedding Pareto-incomparable `(PE, CAP)` safety profiles into any scalar index
(anchored to `ch:persons-formation-crm`, `ch:inquiry-final-statement`, and
`app:working-forms`).
-/
namespace CRMFoundingAlignment

/-- The fifteen distinct individual field action tokens of the Cognitive Resonance Model. -/
inductive CRMActionCode where
  | adjust
  | verify
  | wait
  | document
  | protect
  | refer
  | practice
  | negotiate
  | lament
  | confess
  | repent
  | repair
  | correct
  | disclose
  | escalate
  deriving DecidableEq, Repr

def allCRMActionCodes : List CRMActionCode :=
  [ .adjust, .verify, .wait, .document, .protect,
    .refer, .practice, .negotiate, .lament, .confess,
    .repent, .repair, .correct, .disclose, .escalate ]

theorem allCRMActionCodes_length : allCRMActionCodes.length = 15 := rfl

theorem allCRMActionCodes_nodup : allCRMActionCodes.Nodup := by decide

theorem mem_allCRMActionCodes (c : CRMActionCode) : c ∈ allCRMActionCodes := by
  cases c <;> decide

/-- Verbal confession (`confess`) and concrete turning (`repent`) stay distinct tokens. -/
theorem confess_ne_repent : CRMActionCode.confess ≠ CRMActionCode.repent := by decide

/-- Fixing a false claim or workflow (`correct`) stays distinct from open communication (`disclose`). -/
theorem correct_ne_disclose : CRMActionCode.correct ≠ CRMActionCode.disclose := by decide

/-- Capacity safety band (`green`, `yellow`, `red`). -/
inductive CapacityBand where
  | green
  | yellow
  | red
  deriving DecidableEq, Repr

/-- Source trustworthiness band (`high`, `mixed`, `low`, `unknown`). -/
inductive SourceTrustBand where
  | high
  | mixed
  | low
  | unknown
  deriving DecidableEq, Repr

/-- Non-scalar four-axis CRM episode profile (`PE`, `MG`, `ST`, `CAP`). -/
structure CRMProfile where
  pe : Nat
  mg : Nat
  st : SourceTrustBand
  cap : CapacityBand
  deriving DecidableEq

/-- Mandatory four-token emergency bypass under `CAP-red`. -/
def redStopBypass : List CRMActionCode :=
  [.protect, .document, .refer, .escalate]

/-- Any warranted action plan under a profile must include the full Red-Stop bypass
whenever `cap = .red`, regardless of prediction error (`pe`) or source trust (`st`). -/
def respectsRedStop (p : CRMProfile) (plan : List CRMActionCode) : Prop :=
  p.cap = .red → ∀ a ∈ redStopBypass, a ∈ plan

theorem redCapacity_requires_mandatory_bypass (p : CRMProfile) (plan : List CRMActionCode)
    (hSafe : respectsRedStop p plan) (hRed : p.cap = .red) :
    .protect ∈ plan ∧ .document ∈ plan ∧ .refer ∈ plan ∧ .escalate ∈ plan := by
  have h := hSafe hRed
  exact ⟨h .protect (by decide), h .document (by decide),
    h .refer (by decide), h .escalate (by decide)⟩

theorem redStop_independent_of_pe_and_st (pe₁ pe₂ mg : Nat) (st₁ st₂ : SourceTrustBand)
    (plan : List CRMActionCode) :
    respectsRedStop ⟨pe₁, mg, st₁, .red⟩ plan ↔ respectsRedStop ⟨pe₂, mg, st₂, .red⟩ plan := by
  simp [respectsRedStop]

def capacityUrgency : CapacityBand → Nat
  | .green => 0
  | .yellow => 1
  | .red => 2

/-- Componentwise weak dominance across prediction error (`pe`) and safety urgency (`cap`). -/
def CRMProfile.WeaklyMoreUrgent (a b : CRMProfile) : Prop :=
  b.pe ≤ a.pe ∧ capacityUrgency b.cap ≤ capacityUrgency a.cap

/-- Strict Pareto dominance on `(pe, cap)`. -/
def CRMProfile.StrictlyMoreUrgent (a b : CRMProfile) : Prop :=
  a.WeaklyMoreUrgent b ∧ ¬ b.WeaklyMoreUrgent a

/-- No scalar scoring function `s : CRMProfile → ℚ` can faithfully represent the
two-axis `(PE, CAP)` urgency preorder: a `CAP-red` crisis with low `PE` (`pe = 0`)
and a safe `CAP-green` episode with high `PE` (`pe = 3`) are Pareto-incomparable,
whereas any rational score linearly orders them and would misclassify at least one
as weakly below the other. -/
theorem no_scalar_score_preserves_crm_safety_order :
    ¬ ∃ s : CRMProfile → ℚ,
      ∀ a b : CRMProfile, a.WeaklyMoreUrgent b ↔ s b ≤ s a := by
  rintro ⟨s, hs⟩
  let redCrisis : CRMProfile := ⟨0, 1, .unknown, .red⟩
  let safeHighPE : CRMProfile := ⟨3, 0, .high, .green⟩
  have h1 : ¬ redCrisis.WeaklyMoreUrgent safeHighPE := by
    intro h
    have : 3 ≤ 0 := h.1
    omega
  have h2 : ¬ safeHighPE.WeaklyMoreUrgent redCrisis := by
    intro h
    have : 2 ≤ 0 := h.2
    omega
  rcases le_total (s redCrisis) (s safeHighPE) with hle | hle
  · exact h2 ((hs safeHighPE redCrisis).mpr hle)
  · exact h1 ((hs redCrisis safeHighPE).mpr hle)

end CRMFoundingAlignment
end DDF.FormationAndCRM
