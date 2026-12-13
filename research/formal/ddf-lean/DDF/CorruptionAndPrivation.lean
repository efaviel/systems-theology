import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary

/-!
# Corruption, the First Defect, and the Powers

- **Purpose:** Formal models of privation relative to grounded capacities, sustaining-good premises (`supported`), inaugural rupture vs. participating-pair inference, and causal-contact transmission.
- **Claims and Loci Covered:** Chapter 17 (`c17-privation`, `c17-fall`, `c17-powers`) and Appendix A, premise 2; Appendix B Claims `9`, `9A`, `9B`, `11`.
- **Formal Boundaries:** Privation is indexed by an existing power; excluding a bearer upon total loss of good requires the substantive ontological `supported` premise (`grounding_alone_does_not_exclude_the_bearer`).
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary`; bridged with `DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge` (`DirectedRedress`) in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.CorruptionAndPrivation

open DDF.Reality.GoodPrivationAndSuffering
open DDF.Reality.HumanBecomingAndDevelopment
  (Act CanAnswer KnowingRefusal KnowingRefusalAt Lives TaskDemand no_knowing_refusal_at_exhaustion)
open DDF.Foundations.CausalGraphsAndProvenance

variable {Subject Capacity Regard : Type}

/-- A concrete bearer and a capacity that is good as a created power. -/
structure CreatedGood (Subject Capacity : Type) where
  bearer : Subject
  capacity : Capacity

/-- The respects owed by this power in this situation and stage of life. -/
structure OrderedPower (Subject Capacity Regard : Type) extends CreatedGood Subject Capacity where
  due : Regard → Prop

/-- A positive power together with the respects actually realized in its use or condition. -/
structure Exercise (Subject Capacity Regard : Type) where
  power : OrderedPower Subject Capacity Regard
  realizes : Regard → Prop

/-- A missing respect must be due in the indexed exercise. The empty index
records no current exercise and makes no assertion about its bearer's existence. -/
inductive PrivativeCorruption : Option (Exercise Subject Capacity Regard) → Prop where
  | missing (e : Exercise Subject Capacity Regard) (r : Regard)
      (owed : e.power.due r) (absent : ¬ e.realizes r) : PrivativeCorruption (some e)

def underlyingGood (s : Option (Exercise Subject Capacity Regard)) :
    Option (CreatedGood Subject Capacity) := s.map (fun e => e.power.toCreatedGood)

/-- Definitional inversion recovers the power, the due respect and its absence. -/
theorem evil_parasitic_on_good {s : Option (Exercise Subject Capacity Regard)}
    (corrupt : PrivativeCorruption s) :
    ∃ g : CreatedGood Subject Capacity, underlyingGood s = some g ∧
      ∃ e r, s = some e ∧ e.power.toCreatedGood = g ∧ e.power.due r ∧ ¬ e.realizes r := by
  cases corrupt with
  | missing e r owed absent => exact ⟨_, rfl, e, r, rfl, rfl, owed, absent⟩

/-- The legacy name concerns the power recorded by this optional exercise. -/
theorem no_privation_after_loss_of_all_good {s : Option (Exercise Subject Capacity Regard)}
    (empty : underlyingGood s = none) : ¬ PrivativeCorruption s := by
  intro corrupt
  obtain ⟨_, present, _⟩ := evil_parasitic_on_good corrupt
  rw [empty] at present
  cases present

/-- The unit coordinate denotes the particular bearer and capacity fixed by
`e.power`. A respect is measured on the two levels zero and one. -/
noncomputable def profileOf (e : Exercise Subject Capacity Regard) : GoodProfile Unit Regard := by
  classical
  exact {
    capacity := fun _ _ => 1
    due := fun _ r => if e.power.due r then 1 else 0
    realized := fun _ r => if e.realizes r then 1 else 0
    realized_le_capacity := fun _ r => by split <;> simp }

theorem profileOf_grounded (e : Exercise Subject Capacity Regard) : GroundedNorms (profileOf e) := by
  intro _ r
  by_cases h : e.power.due r <;> simp [profileOf, h]

theorem profileOf_privation_iff (e : Exercise Subject Capacity Regard) (r : Regard) :
    Privation (profileOf e) () r ↔ e.power.due r ∧ ¬ e.realizes r := by
  by_cases due : e.power.due r <;> by_cases realized : e.realizes r <;>
    simp [Privation, profileOf, due, realized]

theorem privativeCorruption_iff_profile (e : Exercise Subject Capacity Regard) :
    PrivativeCorruption (some e) ↔ ∃ r, Privation (profileOf e) () r := by
  constructor
  · rintro ⟨_, r, due, absent⟩
    exact ⟨r, (profileOf_privation_iff _ _).2 ⟨due, absent⟩⟩
  · rintro ⟨r, missing⟩
    obtain ⟨due, absent⟩ := (profileOf_privation_iff _ _).1 missing
    exact .missing _ r due absent

theorem corrupt_exercise_has_grounded_damage {e : Exercise Subject Capacity Regard}
    (corrupt : PrivativeCorruption (some e)) :
    ∃ r, PrimaryGood (profileOf e) () r ∧ 0 < damage (profileOf e) () r := by
  obtain ⟨r, missing⟩ := (privativeCorruption_iff_profile e).1 corrupt
  exact ⟨r, privation_requires_primaryGood (profileOf_grounded e) missing,
    (damage_pos_iff_privation ..).2 missing⟩

/-- An observed exercise identifies a present bearer. Presence can also be
recorded while that bearer is idle. -/
structure BearerSituation (Subject Capacity Regard : Type) where
  present : Subject → Prop
  current : Option (Exercise Subject Capacity Regard)
  bearer_present : ∀ e, current = some e → present e.power.bearer

/-- The subject-loss inference requires the substantive premise that each
present bearer has some positive capacity of its own. -/
theorem no_bearer_after_loss_of_all_primary_goods (s : BearerSituation Subject Capacity Regard)
    (p : GoodProfile Subject Capacity)
    (supported : ∀ b, s.present b → ∃ k, PrimaryGood p b k)
    (b : Subject) (lost : ¬ ∃ k, PrimaryGood p b k) : ¬ s.present b :=
  fun present => lost (supported b present)

/-- If each present bearer needs a positive level of some sustaining good, grounded
norms turn the loss of all of this bearer's capacities into a test for absence. -/
theorem zero_capacity_excludes_bearer_and_exercise (s : BearerSituation Subject Capacity Regard)
    (p : GoodProfile Subject Capacity) (grounded : GroundedNorms p)
    (needs : ∀ b, s.present b → ∃ k, 0 < p.due b k)
    (b : Subject) (zero : ∀ k, p.capacity b k = 0) :
    ¬ s.present b ∧ ∀ e, s.current = some e → e.power.bearer ≠ b := by
  have absent : ¬ s.present b := by
    intro present
    obtain ⟨k, required⟩ := needs b present
    exact (required.trans_le (grounded b k)).ne (zero k).symm
  exact ⟨absent, fun e observed same => absent (same ▸ s.bearer_present e observed)⟩

/-- Grounding alone permits an idle bearer even when every measured level is zero. -/
theorem grounding_alone_does_not_exclude_the_bearer :
    ∃ (s : BearerSituation Unit Unit Unit) (p : GoodProfile Unit Unit),
      GroundedNorms p ∧ (∀ k, p.capacity () k = 0) ∧ s.current = none ∧ s.present () := by
  exact ⟨⟨fun _ => True, none, fun _ _ => trivial⟩, .atLevels 0 0 0,
    fun _ _ => le_rfl, fun _ => rfl, rfl, trivial⟩

theorem present_bearer_without_current_exercise :
    ∃ (s : BearerSituation Unit Unit Unit) (p : GoodProfile Unit Unit),
      s.current = none ∧ s.present () ∧ GroundedNorms p ∧
      (∀ b, s.present b → ∃ k, PrimaryGood p b k) ∧ ¬ PrivativeCorruption s.current := by
  refine ⟨⟨fun _ => True, none, fun _ _ => trivial⟩, .atLevels 1 0 0, rfl, trivial,
    fun _ _ => zero_le_one, fun _ _ => ⟨(), zero_lt_one⟩, ?_⟩
  exact no_privation_after_loss_of_all_good rfl

/-- Restore every due respect and retain every respect already realized. -/
def Exercise.heal (e : Exercise Subject Capacity Regard) : Exercise Subject Capacity Regard :=
  { e with realizes := fun r => e.realizes r ∨ e.power.due r }

theorem removing_privation_preserves_bearer {s : Option (Exercise Subject Capacity Regard)}
    (corrupt : PrivativeCorruption s) :
    ∃ e healed, s = some e ∧ healed.power = e.power ∧
      (∀ r, e.realizes r → healed.realizes r) ∧ ¬ PrivativeCorruption (some healed) ∧
      healed ≠ e := by
  cases corrupt with
  | missing e r owed absent =>
    refine ⟨e, e.heal, rfl, rfl, fun _ h => Or.inl h, ?_, ?_⟩
    · intro bad
      cases bad with
      | missing _ _ due lacks => exact lacks (Or.inr due)
    · intro same
      have restored : e.heal.realizes r := Or.inr owed
      rw [same] at restored
      exact absent restored

/-- For a finite list of obligations, feasible single-respect repairs suffice
if each preserves the same power and every respect already realized. This
extra hypothesis is needed to turn an abstract completion into a feasible one. -/
theorem feasible_repair_of_finitely_many_respects (e : Exercise Subject Capacity Regard)
    (feasible : Exercise Subject Capacity Regard → Prop) (initial : feasible e)
    (respects : List Regard) (listsDue : ∀ r, r ∈ respects ↔ e.power.due r)
    (canRestoreOne : ∀ x : Exercise Subject Capacity Regard, feasible x → x.power = e.power →
      ∀ r, e.power.due r → ∃ y, feasible y ∧ y.power = e.power ∧
        (∀ q, x.realizes q → y.realizes q) ∧ y.realizes r) :
    ∃ y, feasible y ∧ y.power = e.power ∧ (∀ q, e.realizes q → y.realizes q) ∧
      ¬ PrivativeCorruption (some y) := by
  have restoreList (rs : List Regard) (owed : ∀ r ∈ rs, e.power.due r) :
      ∃ y, feasible y ∧ y.power = e.power ∧ (∀ q, e.realizes q → y.realizes q) ∧
        (∀ r ∈ rs, y.realizes r) := by
    induction rs with
    | nil => exact ⟨e, initial, rfl, fun _ h => h, by simp⟩
    | cons r rs ih =>
      obtain ⟨x, fx, px, keep, done⟩ := ih (fun q h => owed q (List.mem_cons_of_mem _ h))
      obtain ⟨y, fy, py, retain, fixed⟩ := canRestoreOne x fx px r (owed r (by simp))
      refine ⟨y, fy, py, fun q h => retain q (keep q h), ?_⟩
      intro q member
      rcases List.mem_cons.mp member with eq | earlier
      · exact eq ▸ fixed
      · exact retain q (done q earlier)
  obtain ⟨y, fy, py, keep, done⟩ := restoreList respects (fun r => (listsDue r).mp)
  refine ⟨y, fy, py, keep, ?_⟩
  intro bad
  cases bad with
  | missing _ r owed absent => exact absent (done r ((listsDue r).mpr (py ▸ owed)))

/-! ## An attributable act, bondage, and injury (c17-good-damage-blame and c17-formation-propagates) -/

inductive Person where | speaker | neighbor deriving DecidableEq
inductive CapacityKind where | speech
inductive SpeechGood where | intelligibility | truth deriving DecidableEq
inductive Testimony where | truthful | deceptive deriving DecidableEq

def speechUse (mode : Testimony) : Exercise Person CapacityKind SpeechGood where
  power := { bearer := .speaker, capacity := .speech, due := fun _ => True }
  realizes := fun r => r = .intelligibility ∨ mode = .truthful

theorem deception_lacks_truth : PrivativeCorruption (some (speechUse .deceptive)) := by
  exact .missing _ .truth trivial (by simp [speechUse])

theorem truthful_speech_is_sound : ¬ PrivativeCorruption (some (speechUse .truthful)) := by
  intro bad
  cases bad with
  | missing _ _ _ absent => exact absent (Or.inr rfl)

/-- At a stage where a power owes only intelligibility (for example, sound
practice before assertions), the same realized respects can be entirely fitting. -/
theorem the_norm_matters_to_the_diagnosis :
    ∃ practice : Exercise Person CapacityKind SpeechGood,
      practice.power.toCreatedGood = (speechUse .deceptive).power.toCreatedGood ∧
      practice.realizes = (speechUse .deceptive).realizes ∧
      ¬ practice.realizes .truth ∧ ¬ PrivativeCorruption (some practice) := by
  let practice : Exercise Person CapacityKind SpeechGood :=
    { speechUse .deceptive with
      power := { (speechUse .deceptive).power with due := (· = .intelligibility) } }
  refine ⟨practice, rfl, rfl, by simp [practice, speechUse], ?_⟩
  intro bad
  cases bad with
  | missing _ _ owed absent => exact absent (Or.inl owed)

/-- The responsibility assessment of this particular speech act. -/
structure SpeechCase where
  testimony : Testimony
  knowsWhatIsOwed : Bool
  couldAnswerTruthfully : Bool
  freelyAssents : Bool
  deriving DecidableEq

def SpeechCase.attributable (c : SpeechCase) : Prop :=
  c.knowsWhatIsOwed = true ∧ c.couldAnswerTruthfully = true ∧ c.freelyAssents = true

def SpeechCase.guilty (c : SpeechCase) (p : Person) : Prop :=
  p = (speechUse c.testimony).power.bearer ∧ c.attributable ∧
    PrivativeCorruption (some (speechUse c.testimony))

/-- In this transaction the neighbor relies on the report. A false report
diverts the entire payment, while honest reporting directs it to its owner. -/
def paidToNeighbor (mode : Testimony) (payment : Nat) : Nat :=
  match mode with
  | .truthful => payment
  | .deceptive => 0

inductive Response where | disclose | staySilent deriving DecidableEq

/-- In this history continued standing is made conditional on concealing
the fraud. Disclosure remains an action the speaker can take at a cost. -/
def keepsStanding (mode : Testimony) (response : Response) : Prop :=
  mode = .truthful ∨ response = .staySilent

/-- One culpable privation leaves intelligible speech intact, costs another
person any stipulated positive payment, and strictly restricts the speaker's
responses compatible with keeping standing. Guilt attaches to the speaker. -/
theorem privation_preserves_real_guilt_and_injury (payment : Nat) (positive : 0 < payment) :
    ∃ c : SpeechCase, PrivativeCorruption (some (speechUse c.testimony)) ∧
      (speechUse c.testimony).realizes .intelligibility ∧ c.guilty .speaker ∧
      ¬ c.guilty .neighbor ∧
      paidToNeighbor c.testimony payment < paidToNeighbor .truthful payment ∧
      (∀ r, keepsStanding c.testimony r → keepsStanding .truthful r) ∧
      keepsStanding c.testimony .staySilent ∧
      (keepsStanding .truthful .disclose ∧ ¬ keepsStanding c.testimony .disclose) := by
  refine ⟨⟨.deceptive, true, true, true⟩, deception_lacks_truth, Or.inl rfl,
    ⟨rfl, ⟨rfl, rfl, rfl⟩, deception_lacks_truth⟩, ?_, positive, fun _ _ => Or.inl rfl,
    Or.inr rfl, Or.inl rfl, ?_⟩
  · intro h
    cases h.1
  · simp [keepsStanding]

/-- The same damage can accompany different findings of responsibility.
Here only the assessment of the speaker's free assent changes. -/
theorem observed_loss_does_not_settle_guilt (payment : Nat) (positive : 0 < payment) :
    ∃ willing compelled : SpeechCase, willing.testimony = compelled.testimony ∧
      paidToNeighbor willing.testimony payment = paidToNeighbor compelled.testimony payment ∧
      paidToNeighbor compelled.testimony payment < payment ∧
      willing.guilty .speaker ∧ ¬ compelled.guilty .speaker := by
  refine ⟨⟨.deceptive, true, true, true⟩, ⟨.deceptive, true, true, false⟩,
    rfl, rfl, positive, ⟨rfl, ⟨rfl, rfl, rfl⟩, deception_lacks_truth⟩, ?_⟩
  intro h
  cases h.2.1.2.2

/-! ## Asymmetric concurrence (Appendix A, premise 2) -/

/-- Scope the claims about divine intention to the due respects of the act.
Sustaining the bearer and power, aiming at their fitting good, and consistency
of intention are distinct premises. -/
structure Concurrence (Subject Capacity Regard : Type) where
  sustainsBearer : Subject → Prop
  sustainsPower : CreatedGood Subject Capacity → Prop
  sustainsEveryBearer : ∀ b, sustainsBearer b
  sustainsEveryPower : ∀ g, sustainsPower g
  seeks : OrderedPower Subject Capacity Regard → Regard → Prop
  intendsOmission : OrderedPower Subject Capacity Regard → Regard → Prop
  seeksDue : ∀ p r, p.due r → seeks p r
  consistentIntention : ∀ p r, seeks p r → ¬ intendsOmission p r

theorem asymmetric_concurrence (ground : Concurrence Subject Capacity Regard)
    (adopts : Subject → Exercise Subject Capacity Regard → Prop)
    (e : Exercise Subject Capacity Regard) (chosen : adopts e.power.bearer e)
    (corrupt : PrivativeCorruption (some e)) :
    ground.sustainsBearer e.power.bearer ∧ ground.sustainsPower e.power.toCreatedGood ∧
      ∃ r, adopts e.power.bearer e ∧ e.power.due r ∧ ¬ e.realizes r ∧
        ground.seeks e.power r ∧ ¬ ground.intendsOmission e.power r := by
  cases corrupt with
  | missing _ r owed absent =>
    have aimed := ground.seeksDue e.power r owed
    exact ⟨ground.sustainsEveryBearer _, ground.sustainsEveryPower _, r, chosen, owed,
      absent, aimed, ground.consistentIntention _ _ aimed⟩

/-- A speaker chooses deception in an inhabited model of the concurrence premises. -/
theorem concurrence_with_chosen_deception :
    ∃ (g : Concurrence Person CapacityKind SpeechGood) (choice : Person → Option Testimony)
        (act : Testimony), choice (speechUse act).power.bearer = some act ∧
      choice .neighbor = none ∧ g.sustainsBearer (speechUse act).power.bearer ∧
      g.sustainsPower (speechUse act).power.toCreatedGood ∧
      ∃ r, (speechUse act).power.due r ∧ ¬ (speechUse act).realizes r ∧
        g.seeks (speechUse act).power r ∧ ¬ g.intendsOmission (speechUse act).power r := by
  let g : Concurrence Person CapacityKind SpeechGood :=
    { sustainsBearer := fun _ => True, sustainsPower := fun _ => True,
      sustainsEveryBearer := fun _ => trivial, sustainsEveryPower := fun _ => trivial,
      seeks := fun p r => p.due r, intendsOmission := fun _ _ => False,
      seeksDue := fun _ _ h => h, consistentIntention := fun _ _ _ h => h }
  let choice : Person → Option Testimony
    | .speaker => some .deceptive
    | .neighbor => none
  let adopts := fun b (e : Exercise Person CapacityKind SpeechGood) =>
    ∃ mode, choice b = some mode ∧ e = speechUse mode
  have h := asymmetric_concurrence g adopts (speechUse .deceptive) ⟨.deceptive, rfl, rfl⟩
    deception_lacks_truth
  obtain ⟨r, _, rest⟩ := h.2.2
  exact ⟨g, choice, .deceptive, rfl, rfl, h.1, h.2.1, r, rest⟩

/-! ## Mutability, first occurrence, and permission -/

structure History {State : Type} (step : State → State → Prop) where
  atTime : Nat → State
  allowed : AdmissibleHistory step atTime

abbrev MutableAt {State : Type} := @Mutability State

/-- The prefix through time n is free of the defect, which occurs at n + 1. -/
def FirstDefect {State : Type} {step : State → State → Prop}
    (defect : State → Prop) (h : History step) (n : Nat) : Prop :=
  (∀ k, k ≤ n → ¬ defect (h.atTime k)) ∧ defect (h.atTime (n + 1))

theorem first_defect_requires_mutability {State : Type} {step : State → State → Prop}
    {defect : State → Prop} {h : History step} {n : Nat} (first : FirstDefect defect h n) :
    MutableAt step (h.atTime n) := by
  refine ⟨h.atTime (n + 1), h.allowed n, ?_⟩
  intro same
  exact first.1 n (Nat.le_refl _) (same ▸ first.2)

inductive SpeechAction where | affirm | misreport | conceal | confess
  deriving DecidableEq

/-- Confession reopens truthful speech through an attributable act by the speaker. -/
def SpeechAction.permits (a : SpeechAction) (s t : SpeechCase) : Prop :=
  match a with
  | .affirm => s.testimony = .truthful ∧ t.testimony = .truthful
  | .misreport => s.testimony = .truthful ∧ t.testimony = .deceptive
  | .conceal => s.testimony = .deceptive ∧ t.testimony = .deceptive
  | .confess => s.testimony = .deceptive ∧ t.testimony = .truthful ∧ t.attributable

def speechStep (s t : SpeechCase) : Prop := ∃ a : SpeechAction, a.permits s t

theorem recovery_step_iff_confession {s t : SpeechCase} (before : s.testimony = .deceptive)
    (after : t.testimony = .truthful) (a : SpeechAction) :
    a.permits s t ↔ a = .confess ∧ t.attributable := by
  cases a <;> simp [SpeechAction.permits, before, after]

private def assessedReport (t : Testimony) (assentToDeception : Bool) : SpeechCase :=
  ⟨t, true, true, t == .truthful || assentToDeception⟩

private def speechHistory (report : Nat → Testimony) (assentToDeception : Bool) :
    History speechStep where
  atTime k := assessedReport (report k) assentToDeception
  allowed k := by
    cases hs : report k <;> cases ht : report (k + 1)
    · exact ⟨.affirm, hs, ht⟩
    · exact ⟨.misreport, hs, ht⟩
    · exact ⟨.confess, hs, ht, rfl, rfl, by simp [assessedReport, ht]⟩
    · exact ⟨.conceal, hs, ht⟩

def soundHistory : History speechStep := speechHistory (fun _ => .truthful) true

/-- A false report occurs at exactly the next act. The histories below can
agree on every report while differing on assent to that act. -/
def defectsAfter (n : Nat) (assents : Bool := true) : History speechStep :=
  speechHistory (fun k => if k = n + 1 then .deceptive else .truthful) assents

def speechDefect (c : SpeechCase) : Prop := PrivativeCorruption (some (speechUse c.testimony))

theorem speechDefect_iff (c : SpeechCase) : speechDefect c ↔ c.testimony = .deceptive := by
  cases h : c.testimony <;> simp [speechDefect, h, truthful_speech_is_sound, deception_lacks_truth]

/-- The demand is the cost of giving a truthful answer on this occasion.
Knowledge and control are assessed at the speaker's visit at this time. -/
structure SpeechOccasion where
  testimony : Testimony
  time : Nat
  truthfulAnswer : TaskDemand
  interference : Nat
  recognizesClaim : Bool
  assents : Bool
  uncoerced : Bool

def SpeechOccasion.act (o : SpeechOccasion) : Act Person where
  actor := (speechUse o.testimony).power.bearer
  time := o.time
  alternative := o.truthfulAnswer
  noise := o.interference
  wrongful := o.testimony == .deceptive
  recognizesClaim := o.recognizesClaim
  deliberateRefusal := o.assents && (o.testimony == .deceptive)
  freeOfCoercion := o.uncoerced

def SpeechOccasion.assess {Nature Claim : Type} (o : SpeechOccasion)
    (lives : Lives Person Nature Claim) : SpeechCase :=
  let s := (lives o.act.actor).val.state o.time
  { testimony := o.testimony
    knowsWhatIsOwed := o.recognizesClaim && decide (0 < s.epistemicReadiness)
    couldAnswerTruthfully := decide (CanAnswer s.toFormationState s.bodilyCapacity
      o.truthfulAnswer o.interference ∧ o.interference < s.usableBandwidth)
    freelyAssents := o.assents && o.uncoerced }

theorem assessed_speech_guilt_iff_knowing_refusal {Nature Claim : Type} (o : SpeechOccasion)
    (lives : Lives Person Nature Claim) (p : Person) :
    (o.assess lives).guilty p ↔ p = o.act.actor ∧ KnowingRefusal lives o.act := by
  change (_ ∧ _ ∧ speechDefect (o.assess lives)) ↔ _
  rw [speechDefect_iff]
  simp only [SpeechOccasion.assess, SpeechCase.attributable, KnowingRefusal, KnowingRefusalAt,
    SpeechOccasion.act, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨actor, ⟨⟨knows, ready⟩, control, assent, free⟩, defect⟩
    exact ⟨actor, defect, knows, of_decide_eq_true ready, ⟨assent, defect⟩, free,
      of_decide_eq_true control⟩
  · rintro ⟨actor, defect, knows, ready, ⟨assent, _⟩, free, control⟩
    exact ⟨actor, ⟨⟨knows, decide_eq_true ready⟩, decide_eq_true control, assent, free⟩, defect⟩

theorem exhausted_speaker_lacks_guilt_for_this_report {Nature Claim : Type} (o : SpeechOccasion)
    (lives : Lives Person Nature Claim)
    (exhausted : ((lives o.act.actor).val.state o.time).usableBandwidth ≤ o.interference) :
    ¬ (o.assess lives).guilty .speaker := by
  intro guilty
  exact no_knowing_refusal_at_exhaustion (a := o.act) exhausted
    ((assessed_speech_guilt_iff_knowing_refusal o lives .speaker).mp guilty).2

/-- Keep the speaker, visit, report, demand, knowledge and assent fixed. Raising
interference to the available reserve leaves the same defect and removes guilt. -/
theorem loss_of_practicable_answer_changes_attribution :
    ∃ (lives : Lives Person Unit Unit) (o : SpeechOccasion),
      let blocked := { o with interference := ((lives .speaker).val.state o.time).usableBandwidth }
      o.testimony = .deceptive ∧ o.interference < blocked.interference ∧
        (o.assess lives).guilty .speaker ∧ speechDefect (blocked.assess lives) ∧
        ¬ (blocked.assess lives).guilty .speaker := by
  let course := DDF.Reality.HumanBecomingAndDevelopment.Witnesses.observedLife
    (fun _ => DDF.Reality.HumanBecomingAndDevelopment.Witnesses.fullStanding)
  let lives : Lives Person Unit Unit := fun p =>
    ⟨⟨p, course.state, course.stage_monotone, course.nature_continues⟩, rfl⟩
  let o : SpeechOccasion := ⟨.deceptive, 0, ⟨1, 1, 1⟩, 1, true, true, true⟩
  refine ⟨lives, o, rfl, by decide, ?_, deception_lacks_truth, ?_⟩
  · exact ⟨rfl, ⟨rfl, rfl, rfl⟩, deception_lacks_truth⟩
  · exact exhausted_speaker_lacks_guilt_for_this_report _ lives le_rfl

/-- The first sin of this speaker is the first culpable act in the history. -/
def FirstSin (h : History speechStep) (n : Nat) := FirstDefect (fun c => c.guilty .speaker) h n

theorem first_sin_iff_attributable_of_first_defect {h : History speechStep} {n : Nat}
    (first : FirstDefect speechDefect h n) :
    FirstSin h n ↔ (h.atTime (n + 1)).attributable := by
  refine ⟨fun sin => sin.2.2.1, fun attribution => ⟨?_, rfl, attribution, first.2⟩⟩
  exact fun k hk guilty => first.1 k hk guilty.2.2

/-- At the first missing truth, the developmental assessment must concern the
same speaker's act at that date. Recognizing and freely refusing a practicable
truthful answer at that visit is then necessary and sufficient for first sin. -/
theorem first_sin_iff_knowing_refusal_at_first_defect {Nature Claim : Type}
    {h : History speechStep} {n : Nat} (first : FirstDefect speechDefect h n)
    (o : SpeechOccasion) (lives : Lives Person Nature Claim) (date : o.time = n + 1)
    (observed : h.atTime o.time = o.assess lives) :
    FirstSin h n ↔ KnowingRefusal lives o.act := by
  have atAct : (h.atTime (n + 1)).guilty .speaker ↔ KnowingRefusal lives o.act := by
    rw [← date, observed, assessed_speech_guilt_iff_knowing_refusal]
    exact and_iff_right rfl
  exact ⟨fun sin => atAct.mp sin.2, fun refusal =>
    (first_sin_iff_attributable_of_first_defect first).2 (atAct.mpr refusal).2.1⟩

theorem first_speech_defect_after (n : Nat) (assents : Bool) :
    FirstDefect speechDefect (defectsAfter n assents) n := by
  constructor
  · intro k hk
    have earlier : k ≠ n + 1 := by omega
    simp [speechDefect_iff, defectsAfter, speechHistory, assessedReport, earlier]
  · simp [speechDefect_iff, defectsAfter, speechHistory, assessedReport]

/-- Even the entire actual prefix and the transition law leave open both
indefinite fidelity and a first defect at any specified next step. -/
theorem mutability_does_not_determine_first_defect (n : Nat) :
    MutableAt speechStep (soundHistory.atTime n) ∧
      (∀ k, k ≤ n → (defectsAfter n).atTime k = soundHistory.atTime k) ∧
      (∀ k, ¬ speechDefect (soundHistory.atTime k)) ∧
      FirstDefect speechDefect (defectsAfter n) n := by
  refine ⟨⟨assessedReport .deceptive true, ⟨.misreport, rfl, rfl⟩, ?_⟩, ?_,
    fun _ => truthful_speech_is_sound, first_speech_defect_after n true⟩
  · change assessedReport .deceptive true ≠ assessedReport .truthful true
    decide
  · intro k hk
    have earlier : k ≠ n + 1 := by omega
    simp [defectsAfter, soundHistory, speechHistory, earlier]

theorem identical_reports_can_differ_on_first_sin (n : Nat) :
    (∀ k, ((defectsAfter n true).atTime k).testimony =
      ((defectsAfter n false).atTime k).testimony) ∧
    FirstDefect speechDefect (defectsAfter n false) n ∧
    FirstSin (defectsAfter n true) n ∧ ¬ FirstSin (defectsAfter n false) n := by
  have criterion := fun a => first_sin_iff_attributable_of_first_defect (first_speech_defect_after n a)
  refine ⟨fun _ => rfl, first_speech_defect_after n false, (criterion true).2 ?_,
    fun sin => ?_⟩
  · simp [defectsAfter, speechHistory, assessedReport, SpeechCase.attributable]
  · simpa [defectsAfter, speechHistory, assessedReport, SpeechCase.attributable] using
      (criterion false).1 sin

theorem confession_after_first_sin (n : Nat) :
    let h := defectsAfter n
    FirstSin h n ∧ SpeechAction.confess.permits (h.atTime (n + 1)) (h.atTime (n + 2)) ∧
      ∀ k, n + 2 ≤ k → (h.atTime k).testimony = .truthful := by
  refine ⟨(identical_reports_can_differ_on_first_sin n).2.2.1, ?_, ?_⟩
  · simp [SpeechAction.permits, defectsAfter, speechHistory, assessedReport, SpeechCase.attributable]
  · intro k hk
    have later : k ≠ n + 1 := by omega
    simp [defectsAfter, speechHistory, assessedReport, later]

/-- Growth can stay within positive vitality for every reachable state, even
though zero vitality is a genuine defective state in the same space. -/
theorem mutable_sound_only_component :
    let grow := fun s t : Nat => t = s + 1
    MutableAt grow 1 ∧ (∃ h : History grow, h.atTime 0 = 1) ∧ VitalityLost 0 ∧
      ∀ t, Relation.ReflTransGen grow 1 t → ¬ VitalityLost t := by
  dsimp only
  refine ⟨⟨2, rfl, by decide⟩, ⟨⟨fun k => 1 + k, fun _ => rfl⟩, rfl⟩,
    (vitalityLost_iff 0).2 rfl, ?_⟩
  have closed : ForwardClosed (fun s t : Nat => t = s + 1) (fun s => 0 < s) := by
    intro s t _ edge
    exact edge ▸ Nat.zero_lt_succ s
  exact fun _ reachable lost =>
    (Nat.ne_of_gt (closed.mem_of_path Nat.zero_lt_one reachable)) ((vitalityLost_iff _).1 lost)

/-! ## The speaker's recovery, the neighbor's payment, and permission of the injury -/

inductive TransactionGood where | truthfulSpeech | payment deriving DecidableEq

abbrev TransactionKey := LossKey Nat Person TransactionGood

def speakerTruth (event : Nat) : TransactionKey := ⟨event, .speaker, .truthfulSpeech⟩
def neighborPayment (event : Nat) : TransactionKey := ⟨event, .neighbor, .payment⟩

private def transactionLevel (event : Nat) (report : Testimony) (received : Nat)
    (key : TransactionKey) : ℝ :=
  if key = speakerTruth event then (if report = .truthful then 1 else 0)
  else if key = neighborPayment event then received else 0

/-- The neighbor keeps the original disbursement plus any actual restitution.
The later report measures the speaker's truthfulness at review. -/
def transactionCourse (event : Nat) (act review : Testimony) (payment restitution : Nat) :
    WelfareHistory TransactionKey where
  baseline := transactionLevel event .truthful payment
  acute := transactionLevel event act (paidToNeighbor act payment)
  review := transactionLevel event review (paidToNeighbor act payment + restitution)

theorem healing_speech_leaves_the_neighbors_claim (event payment restitution : Nat) :
    let h := transactionCourse event .deceptive .truthful payment restitution
    SubsequentRestoration h (speakerTruth event) ∧ h.loss (neighborPayment event) = payment ∧
      (IndividualRedress h (neighborPayment event) ↔ payment ≤ restitution) := by
  simp [SubsequentRestoration, IndividualRedress, WelfareHistory.loss, transactionCourse,
    transactionLevel, neighborPayment, speakerTruth, paidToNeighbor]

/-- The assessment is restricted to the named recipient's payment for this event.
Both permission models see these same three readings. -/
private def atTransactionKey (h : WelfareHistory TransactionKey) (key : TransactionKey) :
    WelfareHistory Unit := ⟨fun _ => h.baseline key, fun _ => h.acute key, fun _ => h.review key⟩

/-- Hold the first culpable report, confession and full repayment fixed. On the
actual route a distinct protective benefit is delivered to the injured neighbor.
Permission of that exposure turns on whether a feasible, loss-free route could
deliver the same protection. The speaker's blame is fixed in both comparisons. -/
theorem first_defect_does_not_supply_permission_warrant (n : Nat) :
    let h := defectsAfter n
    let event := n + 1
    let course := transactionCourse event (h.atTime event).testimony
      (h.atTime (event + 1)).testimony 1 1
    let actual := atTransactionKey course (neighborPayment event)
    let necessary := exposureMechanism 1 false
    let avoidable := exposureMechanism 1 true
    FirstDefect speechDefect h n ∧ FirstSin h n ∧
      actual = necessary.course true ∧ actual = avoidable.course true ∧ 0 < actual.loss () ∧
      (∃ c : Continuation actual Bool, c.level true 2 () ≠ c.level false 2 () ∧
        ∀ b k, actual.baseline () ≤ c.level b (1 + k) ()) ∧
      MoralPermissionJustification protectionStandard necessary true () ∧
      ¬ MoralPermissionJustification protectionStandard avoidable true () := by
  dsimp only
  obtain ⟨same, loss, branches, justified, excluded⟩ :=
    restoration_on_every_branch_leaves_permission_open
  have aligned : atTransactionKey (transactionCourse (n + 1)
      (((defectsAfter n).atTime (n + 1)).testimony)
      (((defectsAfter n).atTime (n + 1 + 1)).testimony) 1 1) (neighborPayment (n + 1)) =
      (exposureMechanism 1 false).course true := by
    simp [atTransactionKey, transactionCourse, transactionLevel, neighborPayment, speakerTruth,
      defectsAfter, speechHistory, assessedReport, paidToNeighbor, exposureMechanism, CausalMechanism.course]
  rw [aligned]
  exact ⟨first_speech_defect_after n true, (confession_after_first_sin n).1,
    rfl, same, loss, branches, justified, excluded⟩

/-! ## Discernment (section c17-discernment) -/

/-- Candidate causes can coexist. Each suffices for an intense presentation
in this finite countermodel. No frequencies or clinical rules are assumed. -/
structure Episode where
  sleepDisruption : Bool
  coercion : Bool
  hostileParticipation : Bool

structure Observation where
  intense : Bool
  sleepExcluded : Bool
  deriving DecidableEq

def Episode.observe (e : Episode) : Observation :=
  ⟨e.sleepDisruption || e.coercion || e.hostileParticipation, !e.sleepDisruption⟩

theorem intense_experience_and_one_exclusion_do_not_identify_hostile_agency :
    ∃ ordinary mixed : Episode, ordinary.observe = ⟨true, true⟩ ∧
      mixed.observe = ordinary.observe ∧ ordinary.coercion = true ∧
      mixed.coercion = true ∧ ordinary.hostileParticipation = false ∧
      mixed.hostileParticipation = true := by
  exact ⟨⟨false, true, false⟩, ⟨false, true, true⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem no_sound_and_complete_attribution_from_these_observations :
    ¬ ∃ classify : Observation → Bool, ∀ e : Episode, classify e.observe = e.hostileParticipation := by
  intro ⟨classify, correct⟩
  obtain ⟨a, b, _, same, _, _, ha, hb⟩ :=
    intense_experience_and_one_exclusion_do_not_identify_hostile_agency
  have clash : false = true :=
    ha.symm.trans ((correct a).symm.trans ((congrArg classify same.symm).trans ((correct b).trans hb)))
  cases clash

/-! ## Scope of the historical inference (c17-adam-history and c17-before-headwater) -/

/-- A historical originator is compatible with other people existing and only
the originator participating in the inaugural act. The pair reading also
uses the Genesis account of a distinct participant. -/
theorem one_actual_originator_does_not_entail_a_participating_pair :
    ∃ (originates participates : Bool → Prop) (head other : Bool),
      head ≠ other ∧ originates head ∧ (∀ p, originates p → participates p) ∧
      ¬ ∃ a b, a ≠ b ∧ participates a ∧ participates b := by
  refine ⟨(· = true), (· = true), true, false, by decide, rfl, fun _ h => h, ?_⟩
  intro ⟨a, b, distinct, ha, hb⟩
  exact distinct (ha.trans hb.symm)

/-- The accounts identify a pair at the inaugural rupture when the second
participant is distinct and the second account refers to that same event. -/
theorem participating_pair_of_same_rupture {Agent Event : Type}
    (participates : Agent → Event → Prop) {head second : Agent} {inaugural reported : Event}
    (firstAccount : participates head inaugural) (secondAccount : participates second reported)
    (distinct : head ≠ second) (sameRupture : reported = inaugural) :
    ∃ p, p ≠ head ∧ participates head inaugural ∧ participates p inaugural :=
  ⟨second, distinct.symm, firstAccount, sameRupture ▸ secondAccount⟩

theorem distinct_participants_at_different_events_do_not_establish_a_pair :
    ∃ (participates : Bool → Bool → Prop) (first second : Bool),
      first ≠ second ∧ participates false first ∧ participates true second ∧
      ∀ event, ¬ ∃ a b, a ≠ b ∧ participates a event ∧ participates b event := by
  refine ⟨Eq, false, true, by decide, rfl, rfl, ?_⟩
  rintro event ⟨a, b, distinct, ha, hb⟩
  exact distinct (ha.trans hb.symm)

/-- Excluding population settings can bear on existence if the candidates
exhaust the settings an actual pair could occupy and the evidence excludes
every such candidate. Exclusion of one proposed setting needs no such reach. -/
theorem ruling_out_settings {Setting : Type} {pairExists : Prop}
    (candidate fitsEvidence : Setting → Prop)
    (settingCoverage : pairExists → ∃ s, candidate s ∧ fitsEvidence s)
    (allExcluded : ∀ s, candidate s → ¬ fitsEvidence s) : ¬ pairExists := by
  intro actual
  obtain ⟨s, proposed, fits⟩ := settingCoverage actual
  exact allExcluded s proposed fits

theorem excluding_one_setting_leaves_another_open :
    ∃ (candidate fitsEvidence : Bool → Prop) (ruledOut : Bool),
      candidate ruledOut ∧ ¬ fitsEvidence ruledOut ∧
      ∃ other, other ≠ ruledOut ∧ candidate other ∧ fitsEvidence other := by
  exact ⟨fun _ => True, (· = true), false, trivial, by decide, true, by decide, trivial, rfl⟩

/-- Local rules compute conditions at dated events from incoming contacts. If
changing only the origin changes a distinct recipient's condition, the contacts
carry a positive path to the recipient and the origin strictly precedes it. -/
theorem transmitted_change_requires_contact_and_priority {Event Condition : Type}
    (g : RankedDAG Event) (before after : ∀ e, g.Rule Condition e)
    {origin recipient : Event} (distinct : origin ≠ recipient)
    (elsewhere : ∀ e, e ≠ origin → before e = after e)
    (changed : g.evaluate before recipient ≠ g.evaluate after recipient) :
    g.Pos origin recipient ∧ g.rank origin < g.rank recipient := by
  have reached := g.blastRadius_sound before after origin elsewhere recipient changed
  have path := (g.pos_iff_reach_ne origin recipient).2 ⟨reached, distinct⟩
  exact ⟨path, g.rank_lt_of_path path⟩

/-- Both scenarios date the rupture at zero and the later act at two. Both
transmit to the first neighbor. Only one has onward contact by the later act. -/
theorem chronological_priority_leaves_transmission_open :
    ∃ linked isolated : RankedDAG Nat, linked.rank = isolated.rank ∧
      isolated.rank 0 < isolated.rank 2 ∧ linked.edges 0 1 ∧ isolated.edges 0 1 ∧
      linked.Pos 0 2 ∧ ¬ isolated.Reach 0 2 := by
  let linked : RankedDAG Nat := ⟨fun a b => b = a + 1, id, fun _ _ h => h ▸ Nat.lt_succ_self _⟩
  let isolated : RankedDAG Nat := ⟨fun a b => a = 0 ∧ b = 1, id, by
    rintro _ _ ⟨rfl, rfl⟩
    decide⟩
  have closed : ForwardClosed isolated.edges (fun n => n ≤ 1) := by
    intro a b _ edge
    exact edge.2 ▸ le_rfl
  exact ⟨linked, isolated, rfl, by decide, rfl, ⟨rfl, rfl⟩,
    (Relation.TransGen.single (b := 1) (r := linked.edges) rfl).tail rfl,
    fun reached => (by decide : ¬ 2 ≤ 1) (closed.mem_of_path (a := 0) (by decide) reached)⟩

end DDF.CorruptionAndPrivation
