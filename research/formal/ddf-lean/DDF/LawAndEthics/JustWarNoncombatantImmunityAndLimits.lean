import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Data.Finset.Max

/-!
# Just war, noncombatant immunity and the limits of future benefit

Initiating hostilities requires a warranted resort and permissible conduct.
During an existing conflict, the conduct assessment applies regardless of who
had just cause. The two proportionality judgments use separate estimates in
stipulated comparable units.

A forecast assigns benefits to particular persons at future dates. A theory of
duty may use that forecast in any way consistent with the requirement that its
duties be permissible. A finite model tests this requirement even when the
prohibited option has the highest projected benefit for the very person targeted.
-/

namespace DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits

open DDF.Reality.JusticeRedressAndFinality (Wrongdoing Verdict TruthfulCondemnation)

variable {Peaceful Person Event Choice Evidence : Type*}

/-- An adequate peaceful means would secure the just end. Availability asks
whether that means can still be used. The success threshold is a premise of the
particular assessment and lies strictly above zero. -/
structure ResortCase (Peaceful : Type*) where
  justCause : Prop
  competentPublicAuthority : Prop
  rightIntention : Prop
  available : Set Peaceful
  adequate : Set Peaceful
  successEstimate : ℚ
  estimate_nonneg : 0 ≤ successEstimate
  estimate_le_one : successEstimate ≤ 1
  successThreshold : ℚ
  threshold_pos : 0 < successThreshold
  threshold_le_one : successThreshold ≤ 1
  expectedWarHarm : ℕ
  expectedDefensiveGood : ℕ

structure JusAdBellum (c : ResortCase Peaceful) : Prop where
  justCause : c.justCause
  competentPublicAuthority : c.competentPublicAuthority
  rightIntention : c.rightIntention
  lastResort : ∀ m ∈ c.available, m ∉ c.adequate
  reasonableChance : c.successThreshold ≤ c.successEstimate
  macroProportionality : c.expectedWarHarm ≤ c.expectedDefensiveGood

/-- Once a previously unavailable remedy becomes available, exactly its adequacy
decides whether the original warrant survives this change. -/
theorem peaceful_option_reopened {c : ResortCase Peaceful} (warrant : JusAdBellum c)
    (m : Peaceful) :
    JusAdBellum { c with available := insert m c.available } ↔ m ∉ c.adequate := by
  constructor
  · intro updated
    exact updated.lastResort m (Set.mem_insert m _)
  · intro insufficient
    refine ⟨warrant.justCause, warrant.competentPublicAuthority, warrant.rightIntention,
      ?_, warrant.reasonableChance, warrant.macroProportionality⟩
    intro n hn
    rcases Set.mem_insert_iff.mp hn with rfl | old
    · exact insufficient
    · exact warrant.lastResort n old

/-- The two noncombatant cases make infancy an unconditional ground of immunity. -/
inductive Standing
  | combatant | otherNoncombatant | infant
  deriving DecidableEq

def Noncombatant (standing : Person → Standing) (p : Person) : Prop :=
  standing p ≠ .combatant

/-- Targets are persons against whom force is intentionally directed. Intended deaths form a subset.
Expected incidental harm is a separate estimate and does not establish intent. -/
structure MilitaryAction (Person : Type*) where
  agent : Person
  targets : Set Person
  intendedDeaths : Set Person
  deaths_targeted : intendedDeaths ⊆ targets
  expectedIncidentalHarm : ℕ
  directMilitaryAdvantage : ℕ

structure JusInBello (standing : Person → Standing) (a : MilitaryAction Person) : Prop where
  distinction : ∀ p ∈ a.targets, standing p = .combatant
  microProportionality : a.expectedIncidentalHarm ≤ a.directMilitaryAdvantage

def Permissible (c : ResortCase Peaceful) (standing : Person → Standing)
    (a : MilitaryAction Person) : Prop :=
  JusAdBellum c ∧ JusInBello standing a

def ImmunityViolation (standing : Person → Standing) (a : MilitaryAction Person) : Prop :=
  ∃ p ∈ a.targets, Noncombatant standing p

/-- Innocence here is immunity from intentional attack by virtue of noncombatant
standing. No inference about the victim's personal character is required. -/
def ProhibitedLethalAct (standing : Person → Standing) (a : MilitaryAction Person)
    (victim : Person) : Prop :=
  victim ∈ a.intendedDeaths ∧ Noncombatant standing victim

/-- A single protected target defeats conduct and defeats joint permission under
every possible resort assessment, including one with all six warrants. -/
theorem immunity_violation_refutes_permissibility {s : Person → Standing}
    {a : MilitaryAction Person} (h : ImmunityViolation s a) :
    ¬ JusInBello s a ∧ ∀ c : ResortCase Peaceful, ¬ Permissible c s a := by
  obtain ⟨p, targeted, protectedPerson⟩ := h
  have veto : ¬ JusInBello s a := fun conduct => protectedPerson (conduct.distinction p targeted)
  exact ⟨veto, fun _ permission => veto permission.2⟩

theorem targeting_infant_refutes_permissibility {s : Person → Standing}
    {a : MilitaryAction Person} {p : Person} (targeted : p ∈ a.targets)
    (infancy : s p = .infant) :
    ¬ JusInBello s a ∧ ∀ c : ResortCase Peaceful, ¬ Permissible c s a :=
  immunity_violation_refutes_permissibility
    ⟨p, targeted, by simp [Noncombatant, infancy]⟩

/-- Completed years of age are supplied independently of standing. Either
noncombatant label protects a person in the first year of life. -/
def RespectsInfantImmunity (completedYears : Person → ℕ) (s : Person → Standing) : Prop :=
  ∀ p, completedYears p = 0 → Noncombatant s p

theorem targeting_infant_by_age_refutes_permissibility {completedYears : Person → ℕ}
    {s : Person → Standing} {a : MilitaryAction Person} {p : Person}
    (sound : RespectsInfantImmunity completedYears s) (infancy : completedYears p = 0)
    (targeted : p ∈ a.targets) :
    ¬ JusInBello s a ∧ ∀ c : ResortCase Peaceful, ¬ Permissible c s a :=
  immunity_violation_refutes_permissibility ⟨p, targeted, sound p infancy⟩

/-- A verdict records the agent, victim and event of each breach of immunity. -/
def immunityVerdict (standing : Event → Person → Standing) (acts : Event → MilitaryAction Person) :
    Verdict Person Event :=
  {w | w.offender = (acts w.event).agent ∧ w.victim ∈ (acts w.event).targets ∧
    Noncombatant (standing w.event) w.victim}

/-- At a given event, proportionality and the absence of any victim-specific
immunity breach exactly characterize conduct. This works for arbitrary populations. -/
theorem conduct_iff_proportionate_and_no_condemnation
    (s : Event → Person → Standing) (acts : Event → MilitaryAction Person) (e : Event) :
    JusInBello (s e) (acts e) ↔
      (acts e).expectedIncidentalHarm ≤ (acts e).directMilitaryAdvantage ∧
      ∀ w : Wrongdoing Person Event, w.event = e → ¬ TruthfulCondemnation (immunityVerdict s acts) w := by
  constructor
  · intro h
    refine ⟨h.microProportionality, ?_⟩
    rintro ⟨agent, victim, event⟩ rfl ⟨_, targeted, immune⟩
    exact immune (h.distinction victim targeted)
  · rintro ⟨bound, clear⟩
    refine ⟨fun p targeted => ?_, bound⟩
    by_contra immune
    exact clear ⟨(acts e).agent, p, e⟩ rfl ⟨rfl, targeted, immune⟩

/-! ## Forecasts and duties -/

/-- Index zero denotes the first date after the decision. The values are projected
benefits for each person conditional on each choice. -/
abbrev Forecast (Choice Person : Type*) := Choice → Person → ℕ → ℕ

inductive DecisionKind
  | initiateHostilities | duringConflict
  deriving DecidableEq

structure Menu (Choice Person : Type*) where
  available : Finset Choice
  act : Choice → MilitaryAction Person
  /-- Existing menus default to the joint assessment for initiating hostilities. -/
  kind : Choice → DecisionKind := fun _ => .initiateHostilities

/-- An initiating choice includes both the public decision and the proposed act. -/
def Menu.ResortEligible (m : Menu Choice Person) (c : ResortCase Peaceful) (s : Person → Standing)
    (i : Choice) : Prop :=
  i ∈ m.available ∧ Permissible c s (m.act i)

/-- Conduct and care in an ongoing conflict are assessed independently of resort. -/
def Menu.ConductEligible (m : Menu Choice Person) (s : Person → Standing) (i : Choice) : Prop :=
  i ∈ m.available ∧ JusInBello s (m.act i)

def Menu.Eligible (m : Menu Choice Person) (c : ResortCase Peaceful) (s : Person → Standing)
    (i : Choice) : Prop :=
  match m.kind i with
  | .initiateHostilities => m.ResortEligible c s i
  | .duringConflict => m.ConductEligible s i

theorem Menu.conductEligible_of_eligible {m : Menu Choice Person} {c : ResortCase Peaceful}
    {s : Person → Standing} {i : Choice} (h : m.Eligible c s i) : m.ConductEligible s i := by
  unfold Menu.Eligible at h
  split at h
  · exact ⟨h.1, h.2.2⟩
  · exact h

theorem Menu.eligible_during_conflict {m : Menu Choice Person} {i : Choice}
    (during : m.kind i = .duringConflict) (c : ResortCase Peaceful) (s : Person → Standing) :
    m.Eligible c s i ↔ m.ConductEligible s i := by
  simp [Menu.Eligible, during]

theorem Menu.eligible_to_initiate {m : Menu Choice Person} {i : Choice}
    (initiation : m.kind i = .initiateHostilities) (c : ResortCase Peaceful) (s : Person → Standing) :
    m.Eligible c s i ↔ JusAdBellum c ∧ m.ConductEligible s i := by
  rw [Menu.Eligible, initiation]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

/-- The single constraint on a theory of duty is that ought implies permission.
Its judgments may otherwise depend on all the evidence supplied to it. -/
structure DutyRule (Evidence Choice : Type*) (eligible : Choice → Prop) where
  obligates : Evidence → Choice → Prop
  respectsPermission : ∀ f i, obligates f i → eligible i

/-- An intrinsically forbidden choice cannot acquire permission or become a duty,
under any forecast whatsoever, even one that credits the victim personally. -/
theorem no_retroactive_justification {m : Menu Choice Person} {s : Person → Standing}
    {i : Choice} {victim : Person} (h : ProhibitedLethalAct s (m.act i) victim)
    (c : ResortCase Peaceful) :
    ¬ Permissible c s (m.act i) ∧
    ∀ (rule : DutyRule (Forecast Choice Person) Choice (m.Eligible c s)) (f : Forecast Choice Person),
      ¬ rule.obligates f i := by
  have breach : ImmunityViolation s (m.act i) :=
    ⟨victim, (m.act i).deaths_targeted h.1, h.2⟩
  obtain ⟨conductVeto, resortVeto⟩ := immunity_violation_refutes_permissibility (Peaceful := Peaceful) breach
  exact ⟨resortVeto c, fun rule f duty =>
    conductVeto (Menu.conductEligible_of_eligible (rule.respectsPermission f i duty)).2⟩

def Best (eligible : Choice → Prop) (value : Choice → ℕ) (i : Choice) : Prop :=
  eligible i ∧ ∀ j, eligible j → value j ≤ value i

/-- Uniqueness leaves ties open. No single option is required solely by a tied ranking. -/
def SoleBest (eligible : Choice → Prop) (value : Choice → ℕ) (i : Choice) : Prop :=
  Best eligible value i ∧ ∀ j, Best eligible value j → j = i

theorem soleBest_iff_strict {eligible : Choice → Prop} {value : Choice → ℕ} {i : Choice} :
    SoleBest eligible value i ↔
      eligible i ∧ ∀ j, eligible j → j ≠ i → value j < value i := by
  constructor
  · rintro ⟨⟨hi, greatest⟩, unique⟩
    refine ⟨hi, fun j hj different => lt_of_le_of_ne (greatest j hj) ?_⟩
    intro tie
    exact different (unique j ⟨hj, fun k hk => tie.symm ▸ greatest k hk⟩)
  · rintro ⟨hi, strict⟩
    constructor
    · refine ⟨hi, fun j hj => ?_⟩
      by_cases same : j = i
      · exact same ▸ le_rfl
      · exact (strict j hj same).le
    · intro j best
      by_contra different
      exact (not_lt_of_ge (best.2 i hi)) (strict j best.1 different)

/-- Revising the scores of forbidden options can leave an entirely different
unrestricted ranking. Every duty selected by the lawful ranking is invariant. -/
theorem soleBest_invariant_on_eligible {eligible : Choice → Prop} {v w : Choice → ℕ}
    (agree : ∀ j, eligible j → v j = w j) (i : Choice) :
    SoleBest eligible v i ↔ SoleBest eligible w i := by
  by_cases hi : eligible i
  · simp only [soleBest_iff_strict, hi, true_and]
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [agree i hi, agree j hj]
  · simp [soleBest_iff_strict, hi]

/-- A nonempty permissible part of a finite menu always has a best choice, even
when several permissible choices tie or a forbidden choice outscores them all. -/
theorem exists_best_iff_eligible (m : Menu Choice Person) (c : ResortCase Peaceful)
    (s : Person → Standing) (value : Choice → ℕ) :
    (∃ i, Best (m.Eligible c s) value i) ↔ ∃ i, m.Eligible c s i := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.1⟩
  · rintro ⟨i, eligible⟩
    let pool := m.available.filter (m.Eligible c s)
    have member (j : Choice) : j ∈ pool ↔ m.Eligible c s j :=
      Finset.mem_filter.trans ⟨And.right, fun hj => ⟨(Menu.conductEligible_of_eligible hj).1, hj⟩⟩
    obtain ⟨winner, hw, greatest⟩ := pool.exists_max_image value ⟨i, (member i).2 eligible⟩
    exact ⟨winner, (member winner).1 hw, fun j hj => greatest j ((member j).2 hj)⟩

/-- One example of a duty rule. The evaluation may depend on the entire forecast. -/
def soleBestRule (eligible : Choice → Prop) (value : Evidence → Choice → ℕ) :
    DutyRule Evidence Choice eligible where
  obligates f := SoleBest eligible (value f)
  respectsPermission _ _ h := h.1.1

/-! ## Finite witnesses -/

namespace Witness

/-- One peaceful option is available and insufficient. A different one would be
adequate but is unavailable. War-level harm and the chance of success are positive. -/
def resort : ResortCase Bool where
  justCause := True
  competentPublicAuthority := True
  rightIntention := True
  available := {false}
  adequate := {true}
  successEstimate := 3 / 4
  estimate_nonneg := by norm_num
  estimate_le_one := by norm_num
  successThreshold := 1 / 2
  threshold_pos := by norm_num
  threshold_le_one := by norm_num
  expectedWarHarm := 3
  expectedDefensiveGood := 5

theorem warranted_resort : JusAdBellum resort := by
  refine ⟨trivial, trivial, trivial, ?_, ?_, by decide⟩
  · rintro m (rfl : m = false)
    simp [resort]
  · norm_num [resort]

/-- An abstract act with a single intentional target and equal local estimates. -/
def directedAt (agent p : Person) : MilitaryAction Person where
  agent := agent
  targets := {p}
  intendedDeaths := {p}
  deaths_targeted := fun _ hp => hp
  expectedIncidentalHarm := 1
  directMilitaryAdvantage := 1

theorem directedAt_conduct_iff (s : Person → Standing) (agent p : Person) :
    JusInBello s (directedAt agent p) ↔ s p = .combatant := by
  constructor
  · exact fun h => h.distinction p rfl
  · intro hp
    exact ⟨fun _ h => (congrArg s (Set.mem_singleton_iff.mp h)).trans hp, le_rfl⟩

inductive Participant
  | actor | opponent | patient
  deriving DecidableEq

def completedYears : Participant → ℕ
  | .actor => 30
  | .opponent => 25
  | .patient => 0

def incidentStanding : Participant → Standing
  | .actor | .opponent => .combatant
  | .patient => .infant

theorem incident_classifier_respects_age : RespectsInfantImmunity completedYears incidentStanding := by
  intro p
  cases p <;> simp [completedYears, Noncombatant, incidentStanding]

/-- The two events have the same actor. The first targets a distinct combatant.
At the second, the patient's age rules out conduct under every sound classifier. -/
def incident (e : Bool) : MilitaryAction Participant :=
  directedAt .actor (if e then .patient else .opponent)

theorem incident_distinction :
    (incident false).agent ∉ (incident false).targets ∧ JusInBello incidentStanding (incident false) ∧
    ∀ s, RespectsInfantImmunity completedYears s → ¬ JusInBello s (incident true) := by
  refine ⟨by simp [incident, directedAt], (directedAt_conduct_iff _ _ _).2 rfl, fun s sound => ?_⟩
  exact (targeting_infant_by_age_refutes_permissibility (Peaceful := Bool)
    (a := incident true) (p := .patient) sound rfl rfl).1

/-- The recorded verdict is a singleton specified independently of the conduct test. -/
def incidentVerdict : Verdict Participant Bool := {⟨.actor, .patient, true⟩}

theorem incident_verdict_exact (w : Wrongdoing Participant Bool) :
    TruthfulCondemnation incidentVerdict w ↔
      TruthfulCondemnation (immunityVerdict (fun _ => incidentStanding) incident) w := by
  obtain ⟨a, p, e⟩ := w
  cases e <;> cases a <;> cases p <;>
    simp [TruthfulCondemnation, incidentVerdict, immunityVerdict, incident, directedAt,
      Noncombatant, incidentStanding]

/-- The standing-only specialization used by the ranking witnesses. -/
def directed (p : Standing) : MilitaryAction Standing := directedAt .combatant p

theorem directed_conduct_iff (p : Standing) : JusInBello id (directed p) ↔ p = .combatant :=
  directedAt_conduct_iff id _ _

/-- Both judgments vary independently, including sound conduct in an unwarranted
war and a breach of immunity under fully warranted resort. -/
theorem all_four_judgments (authorize distinguish : Bool) :
    ∃ (c : ResortCase Bool) (a : MilitaryAction Standing),
      (JusAdBellum c ↔ authorize = true) ∧ (JusInBello id a ↔ distinguish = true) ∧
      (Permissible c id a ↔ authorize = true ∧ distinguish = true) := by
  let c := { resort with available := if authorize then resort.available else Set.univ }
  let p : Standing := if distinguish then .combatant else .otherNoncombatant
  have war : JusAdBellum c ↔ authorize = true := by
    cases authorize with
    | true => exact ⟨fun _ => rfl, fun _ => warranted_resort⟩
    | false => exact ⟨fun h => (h.lastResort true trivial rfl).elim, Bool.noConfusion⟩
  have act : JusInBello id (directed p) ↔ distinguish = true := by
    rw [directed_conduct_iff]
    cases distinguish <;> simp [p]
  exact ⟨c, directed p, war, act, and_congr war act⟩

/-- A distinguished target alone cannot overcome excessive incidental harm. An
arbitrarily large direct advantage alone cannot overcome a protected target. -/
theorem neither_conduct_limit_substitutes_for_the_other (n : ℕ) :
    (∃ a : MilitaryAction Standing, (∀ p ∈ a.targets, id p = .combatant) ∧
      a.directMilitaryAdvantage < a.expectedIncidentalHarm ∧ ¬ JusInBello id a) ∧
    (∃ a : MilitaryAction Standing, a.expectedIncidentalHarm + n ≤ a.directMilitaryAdvantage ∧
      ImmunityViolation id a ∧ ¬ JusInBello id a) := by
  let excess := { directed .combatant with expectedIncidentalHarm := 2 }
  let breach := { directed .otherNoncombatant with directMilitaryAdvantage := 1 + n }
  have violates : ImmunityViolation id breach := ⟨.otherNoncombatant, rfl, by simp [Noncombatant]⟩
  exact ⟨⟨excess, ((directed_conduct_iff _).2 rfl).distinction, by decide,
      fun h => (by decide : ¬ 2 ≤ 1) h.microProportionality⟩,
    ⟨breach, le_rfl, violates, (immunity_violation_refutes_permissibility (Peaceful := Bool) violates).1⟩⟩

inductive Option
  | observe | care | breach
  deriving DecidableEq

def menu : Menu Option Standing where
  available := {.observe, .care, .breach}
  kind := fun _ => .duringConflict
  act
    | .observe => { directed .combatant with intendedDeaths := ∅, deaths_targeted := Set.empty_subset _ }
    | .care =>
      { directed .combatant with
        targets := ∅
        intendedDeaths := ∅
        deaths_targeted := Set.empty_subset _
        expectedIncidentalHarm := 0 }
    | .breach => directed .infant

/-- Both lawful choices are available. The third is available and fails solely
at distinction, irrespective of its score. -/
theorem eligible_in_conflict_iff (c : ResortCase Peaceful) (i : Option) :
    menu.Eligible c id i ↔ i ≠ .breach := by
  rw [Menu.eligible_during_conflict (by rfl)]
  cases i with
  | observe =>
    have conduct := (directed_conduct_iff .combatant).2 rfl
    exact ⟨fun _ => by decide, fun _ => ⟨by decide,
      ⟨conduct.distinction, conduct.microProportionality⟩⟩⟩
  | care =>
    exact ⟨fun _ => by decide, fun _ => ⟨by decide,
      ⟨fun _ h => False.elim h, Nat.zero_le _⟩⟩⟩
  | breach =>
    exact ⟨fun h => fun _ => (by decide : Standing.infant ≠ .combatant) ((directed_conduct_iff _).1 h.2),
      fun h => (h rfl).elim⟩

theorem eligible_iff (i : Option) : menu.Eligible resort id i ↔ i ≠ .breach :=
  eligible_in_conflict_iff resort i

def childForecast (margin : ℕ) : Forecast Option Standing := fun i p t =>
  if p = .infant then
    match i with
    | .observe => t
    | .care => t + 1
    | .breach => t + 2 + margin
  else 0

theorem child_forecast_gap (margin : ℕ) (i : Option) (different : i ≠ .breach) (t : ℕ) :
    childForecast margin i .infant t + margin < childForecast margin .breach .infant t := by
  cases i <;> simp_all [childForecast]

/-- On the same projection for the same child and date, the unrestricted menu
has the breach as its unique winner. Among eligible acts, care is uniquely best. -/
theorem child_forecast_winners (c : ResortCase Peaceful) (margin t : ℕ) :
    SoleBest (fun i => i ∈ menu.available) (fun i => childForecast margin i .infant t) .breach ∧
    (soleBestRule (menu.Eligible c id) (fun (g : Forecast Option Standing) i => g i .infant t)).obligates
      (childForecast margin) .care := by
  constructor
  · apply soleBest_iff_strict.mpr
    refine ⟨by decide, fun i _ different => ?_⟩
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (child_forecast_gap margin i different t)
  · apply soleBest_iff_strict.mpr
    refine ⟨(eligible_in_conflict_iff c _).2 (by decide), fun j hj different => ?_⟩
    have lawful := (eligible_in_conflict_iff c j).1 hj
    cases j <;> simp_all [childForecast]

def unjustResort : ResortCase Bool := { resort with justCause := False }

/-- Changing just cause alone defeats every initiation. In the ongoing conflict,
the constrained rule still requires care, and every admissible rule excludes the breach. -/
theorem care_duty_in_unwarranted_conflict (margin : ℕ) :
    ¬ JusAdBellum unjustResort ∧
    (∀ i, ¬ menu.ResortEligible unjustResort id i) ∧
    (∀ t, (soleBestRule (menu.Eligible unjustResort id)
      (fun (g : Forecast Option Standing) i => g i .infant t)).obligates (childForecast margin) .care) ∧
    ¬ menu.Eligible unjustResort id .breach ∧
    ∀ (rule : DutyRule (Forecast Option Standing) Option (menu.Eligible unjustResort id))
      (f : Forecast Option Standing), ¬ rule.obligates f .breach := by
  have unjust : ¬ JusAdBellum unjustResort := fun h => h.justCause
  have forbidden : ¬ menu.Eligible unjustResort id .breach :=
    fun h => (eligible_in_conflict_iff _ _).1 h rfl
  exact ⟨unjust, fun _ h => unjust h.2.1, fun t => (child_forecast_winners unjustResort margin t).2,
    forbidden, fun rule f h => forbidden (rule.respectsPermission f _ h)⟩

/-- For every margin there is a forecast favoring the prohibited act by more
than that margin for the child at every future date. The lawful ranking still
has a unique winner, and every permission-respecting rule excludes the breach. -/
theorem unbounded_child_benefit_countermodel (margin : ℕ) :
    ∃ f : Forecast Option Standing,
      ProhibitedLethalAct id (menu.act .breach) .infant ∧
      (∀ i ≠ .breach, ∀ t, f i .infant t + margin < f .breach .infant t) ∧
      (∀ t, (soleBestRule (menu.Eligible resort id)
        (fun (g : Forecast Option Standing) i => g i .infant t)).obligates f .care) ∧
      ∀ rule : DutyRule (Forecast Option Standing) Option (menu.Eligible resort id), ¬ rule.obligates f .breach := by
  have lethal : ProhibitedLethalAct id (menu.act .breach) .infant := ⟨rfl, by simp [Noncombatant]⟩
  exact ⟨childForecast margin, lethal, child_forecast_gap margin,
    fun t => (child_forecast_winners resort margin t).2,
    fun rule => (no_retroactive_justification lethal resort).2 rule _⟩

end Witness

end DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits
