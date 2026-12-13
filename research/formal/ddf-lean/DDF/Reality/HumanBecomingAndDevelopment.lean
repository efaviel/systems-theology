import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Positivity

/-!
# Human becoming and lifespan development

One bearer has a history of powers, injuries, relationships and practice. A standing
assessment, an attribution of wrongdoing and an observation of conduct are different
readouts of that history. The definitions allow them to disagree.

The quantitative dynamics describe one consolidation mechanism for one target habit.
A tick is one scheduled encounter of a fixed observation protocol. The model applies
uptake once per encounter. Repartitioning the observations changes that assumption.
Rest denotes recovered capacity measured in repetition units. Elapsed minutes require
a separate conversion. The coefficients and observation scales have no clinical calibration.
-/

namespace DDF.Reality.HumanBecomingAndDevelopment

open scoped BigOperators
open DDF.Foundations

/-- Chronological phases. Functional losses and recoveries are dated observations. -/
abbrev LifeStage := Fin 4

namespace LifeStage

def Infancy : LifeStage := 0
def Childhood : LifeStage := 1
def Adolescence : LifeStage := 2
def Adulthood : LifeStage := 3

end LifeStage

inductive PerformanceDimension
  | cognition | productivity | memory | recognition
  deriving DecidableEq, Repr

/-- Each functional or social observation lies on a bounded ordinal scale. -/
abbrev PerformanceProfile := PerformanceDimension → Fin 101

/-- The real coordinate is basic worth. The set records the content of basic claims to care.
The product order compares both, with inclusion ordering the claims. -/
abbrev PersonalStanding (Claim : Type*) := ℝ × Set Claim

structure FormationState where
  attachmentSecurity : ℕ
  traumaLoad : ℕ
  regulatoryBandwidth : ℕ
  epistemicReadiness : ℕ
  enactedHabit : ℝ
  habit_bounds : enactedHabit ∈ Set.Icc (0 : ℝ) 1

structure DevelopmentalState (Nature Claim : Type*) extends FormationState where
  biologicalNature : Nature
  bodilyCapacity : ℕ
  stage : LifeStage
  performance : PerformanceProfile
  moralStanding : PersonalStanding Claim

def DevelopmentalState.cognitiveCapacity (s : DevelopmentalState Nature Claim) : Fin 101 :=
  s.performance .cognition

/-- Both observed capacities are at the floor of the scale at this visit. -/
def DevelopmentalState.memoryAndCognitionAtFloor (s : DevelopmentalState N C) : Prop :=
  s.performance .memory = 0 ∧ s.cognitiveCapacity = 0

/-- Times index observations of one identified subject. Only stage is required to advance
weakly. Nature persists locally, while functional measures and recorded verdicts can fall. -/
structure DevelopmentalTrajectory (Person Nature Claim : Type*) where
  bearer : Person
  state : ℕ → DevelopmentalState Nature Claim
  stage_monotone : Monotone fun t => (state t).stage
  nature_continues : ∀ t, (state (t + 1)).biologicalNature = (state t).biologicalNature

/-- Looking up a person supplies a history with a proof of that person's identity. -/
abbrev Lives (P N C : Type*) := (p : P) → { life : DevelopmentalTrajectory P N C // life.bearer = p }

theorem DevelopmentalTrajectory.nature_eq_initial (life : DevelopmentalTrajectory P N C) (t : ℕ) :
    (life.state t).biologicalNature = (life.state 0).biologicalNature := by
  induction t with
  | zero => rfl
  | succ t ih => exact (life.nature_continues t).trans ih

/-- Agreement with a proposed interpretation is testable on a trajectory. Rival rules
can be applied to identical functional observations. -/
def DevelopmentalTrajectory.AssessedBy (life : DevelopmentalTrajectory P N C)
    (rule : N → PerformanceProfile → PersonalStanding C) : Prop :=
  ∀ t, (life.state t).moralStanding =
    rule (life.state t).biologicalNature (life.state t).performance

/-- An order-preserving assessment on any bounded profile space is constant precisely
when it agrees at total dependency and maximal performance. Intermediate profiles need
not be mutually comparable. -/
theorem endpoint_agreement_iff_constant {Profile Verdict : Type*}
    [PartialOrder Profile] [BoundedOrder Profile] [PartialOrder Verdict]
    {rule : Profile → Verdict} (hm : Monotone rule) :
    rule ⊥ = rule ⊤ ↔ ∀ p q, rule p = rule q := by
  constructor
  · intro endpoints
    have anchor (p : Profile) : rule p = rule ⊥ := by
      apply le_antisymm _ (hm bot_le)
      exact (hm (le_top (a := p))).trans endpoints.ge
    exact fun p q => (anchor p).trans (anchor q).symm
  · exact fun h => h ⊥ ⊤

theorem DevelopmentalTrajectory.standing_invariant (life : DevelopmentalTrajectory P N C)
    {rule : N → PerformanceProfile → PersonalStanding C} (recorded : life.AssessedBy rule)
    (ordered : ∀ n, Monotone (rule n)) (equalExtremes : ∀ n, rule n ⊥ = rule n ⊤)
    (t u : ℕ) : (life.state t).moralStanding = (life.state u).moralStanding := by
  rw [recorded t, recorded u, life.nature_eq_initial t, life.nature_eq_initial u]
  exact (endpoint_agreement_iff_constant (ordered _)).mp (equalExtremes _) _ _

def StandingInvariant (life : DevelopmentalTrajectory P N C) : Prop :=
  ∀ t u, (life.state t).moralStanding = (life.state u).moralStanding

def FullAt (worth : ℝ) (basic : Set C) (v : PersonalStanding C) : Prop :=
  v.1 = worth ∧ basic ⊆ v.2

def Grounded (life : DevelopmentalTrajectory P N C) (g : P → N → PersonalStanding C) : Prop :=
  life.AssessedBy (fun n _ => g life.bearer n)

theorem grounded_standing_invariant {life : DevelopmentalTrajectory P N C}
    {g : P → N → PersonalStanding C} (recorded : Grounded life g) : StandingInvariant life := by
  intro t u
  rw [recorded t, recorded u, life.nature_eq_initial t, life.nature_eq_initial u]

theorem fullAt_all_times {life : DevelopmentalTrajectory P N C} {worth : ℝ} {basic : Set C}
    (invariant : StandingInvariant life) {anchor : ℕ}
    (attested : FullAt worth basic (life.state anchor).moralStanding) (t : ℕ) :
    FullAt worth basic (life.state t).moralStanding := invariant t anchor ▸ attested

/-- Inherited burdens enter the bodily and relational history before any action ledger
is consulted. Fragility reduces reserve and learned threat adds to the load on it. -/
structure InheritedVulnerability where
  environmentalDamage : ℕ
  biologicalFragility : ℕ
  learnedThreat : ℕ

def InheritedVulnerability.Exposed (v : InheritedVulnerability) : Prop :=
  0 < v.environmentalDamage ∨ 0 < v.biologicalFragility ∨ 0 < v.learnedThreat

def InheritedFrom (parent : P → Option P) (v : P → InheritedVulnerability)
    (child ancestor : P) : Prop :=
  parent child = some ancestor ∧ (v child).Exposed

def InheritedVulnerability.initialFormation (v : InheritedVulnerability)
    (security reserve readiness : ℕ) : FormationState where
  attachmentSecurity := security
  traumaLoad := v.environmentalDamage + v.learnedThreat
  regulatoryBandwidth := reserve - v.biologicalFragility
  epistemicReadiness := readiness
  enactedHabit := 0
  habit_bounds := ⟨le_rfl, zero_le_one⟩

def FormationState.usableBandwidth (s : FormationState) : ℕ :=
  s.regulatoryBandwidth - s.traumaLoad

structure TaskDemand where
  bodilyEffort : ℕ
  understanding : ℕ
  regulation : ℕ
  deriving DecidableEq

def CanAnswer (s : FormationState) (body : ℕ) (task : TaskDemand) (noise : ℕ) : Prop :=
  task.bodilyEffort ≤ body ∧ task.understanding ≤ s.epistemicReadiness ∧
    task.regulation + noise ≤ s.usableBandwidth

instance (s : FormationState) (body : ℕ) (task : TaskDemand) (noise : ℕ) :
    Decidable (CanAnswer s body task noise) := by unfold CanAnswer; infer_instance

structure Act (P : Type*) where
  actor : P
  time : ℕ
  alternative : TaskDemand
  noise : ℕ
  wrongful : Bool
  recognizesClaim : Bool
  deliberateRefusal : Bool
  freeOfCoercion : Bool

/-- Control available for this particular alternative after interference. -/
def Act.effectiveControlAt (a : Act P) (s : DevelopmentalState N C) : ℕ :=
  if a.freeOfCoercion ∧ CanAnswer s.toFormationState s.bodilyCapacity a.alternative a.noise then
    s.usableBandwidth - a.noise
  else 0

/-- Even a zero-cost alternative requires understanding and spare control for knowing refusal. -/
def KnowingRefusalAt (a : Act P) (s : DevelopmentalState N C) : Prop :=
  a.wrongful ∧ a.recognizesClaim ∧ 0 < s.epistemicReadiness ∧
    a.deliberateRefusal ∧ a.freeOfCoercion ∧
    CanAnswer s.toFormationState s.bodilyCapacity a.alternative a.noise ∧
    a.noise < s.usableBandwidth

def KnowingRefusal (lives : Lives P N C) (a : Act P) : Prop :=
  KnowingRefusalAt a ((lives a.actor).val.state a.time)

theorem no_knowing_refusal_at_exhaustion {a : Act P} {s : DevelopmentalState N C}
    (exhausted : s.usableBandwidth ≤ a.noise) : ¬ KnowingRefusalAt a s :=
  fun ⟨_, _, _, _, _, _, spare⟩ => (not_lt_of_ge exhausted) spare

/-- Each entry records its attribution and effective control. A missing actor leaves
the entry unattributed. All judgments below are relative to the contents of the ledger. -/
structure ActionHistory (Person Event : Type*) where
  actor : Event → Option Person
  wrongful : Event → Prop
  understood : Event → Prop
  effectiveControl : Event → ℕ

def ActionHistory.CulpableFor (h : ActionHistory P E) (p : P) (e : E) : Prop :=
  h.actor e = some p ∧ h.wrongful e ∧ h.understood e ∧ 0 < h.effectiveControl e

def ActionHistory.PersonallyGuilty (h : ActionHistory P E) (p : P) : Prop :=
  ∃ e, h.CulpableFor p e

def ActionHistory.RecordedFault (h : ActionHistory P E) (basis : E → Prop) (p : P) : Prop :=
  ∃ e, h.actor e = some p ∧ basis e

theorem ActionHistory.personallyGuilty_iff_recordedFault (h : ActionHistory P E) (p : P) :
    h.PersonallyGuilty p ↔ h.RecordedFault
      (fun e => h.wrongful e ∧ h.understood e ∧ 0 < h.effectiveControl e) p := Iff.rfl

/-- Specification check for authorship in this ledger. -/
theorem ActionHistory.no_guilt_for_uncommitted_act (h : ActionHistory P E) {p : P} {e : E}
    (uncommitted : h.actor e ≠ some p) : ¬ h.CulpableFor p e :=
  fun culpable => uncommitted culpable.1

theorem ActionHistory.no_personal_guilt_without_acts (h : ActionHistory P E) {p : P}
    (noActs : ∀ e, h.actor e ≠ some p) : ¬ h.PersonallyGuilty p :=
  fun ⟨e, he⟩ => h.no_guilt_for_uncommitted_act (noActs e) he

/-- A finite ledger looks up the bearer and the visit for every recorded occurrence. -/
def ActionHistory.ofActs (lives : Lives P N C) (deeds : List (Act P)) :
    ActionHistory P (Fin deeds.length) where
  actor e := some (deeds.get e).actor
  wrongful e := (deeds.get e).wrongful
  understood e := let a := deeds.get e
    a.recognizesClaim ∧ 0 < ((lives a.actor).val.state a.time).epistemicReadiness
  effectiveControl e := let a := deeds.get e
    a.effectiveControlAt ((lives a.actor).val.state a.time)

theorem ActionHistory.ofActs_recordedFault_iff (lives : Lives P N C) (deeds : List (Act P))
    (basis : Act P → Prop) (p : P) :
    (ofActs lives deeds).RecordedFault (fun e => basis (deeds.get e)) p ↔
      ∃ a ∈ deeds, a.actor = p ∧ basis a := by
  constructor
  · rintro ⟨e, actor, assessed⟩
    exact ⟨deeds.get e, List.get_mem .., Option.some.inj actor, assessed⟩
  · rintro ⟨a, ha, actor, assessed⟩
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨e, congrArg some actor, assessed⟩

/-- If all entries are deliberate refusals, the general fault test agrees with knowing
refusal at the recorded visits. Deliberateness is independent of available control. -/
theorem ActionHistory.ofActs_guilty_iff_of_deliberate (lives : Lives P N C) (deeds : List (Act P))
    (p : P) (deliberate : ∀ a ∈ deeds, a.deliberateRefusal = true) :
    (ofActs lives deeds).PersonallyGuilty p ↔
      ∃ a ∈ deeds, a.actor = p ∧ KnowingRefusal lives a := by
  have atEvent (e : Fin deeds.length) :
      (ofActs lives deeds).CulpableFor p e ↔
        (deeds.get e).actor = p ∧ KnowingRefusal lives (deeds.get e) := by
    simp only [CulpableFor, ofActs, Option.some.injEq, KnowingRefusal, KnowingRefusalAt,
      Act.effectiveControlAt, deliberate _ (List.get_mem ..), true_and]
    split <;> simp_all [and_assoc]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨deeds.get e, List.get_mem .., (atEvent e).mp he⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨e, (atEvent e).mpr hp⟩

/-! ## Supported practice and retention -/

/-- Identifiers are local to the encounter. Outcome codes use the same scale as reports. -/
structure AttemptObservation where
  voluntary : Bool
  actual : ℕ
  report : Option ℕ := none
  actionable : Bool := false
  deriving Inhabited

structure PracticeWindow where
  observed : Finset ℕ := ∅
  attempt : ℕ → AttemptObservation := fun _ => default
  practiceTime : ℕ := 0
  rest : ℕ := 0
  demands : ℕ := 0
  coercion : ℕ := 0
  newThreat : ℕ := 0
  repair : ℕ := 0
  reliableCare : ℕ := 0
  guidedUnderstanding : ℕ := 0
  disorientation : ℕ := 0
  deriving Inhabited

def PracticeWindow.observedCompliance (w : PracticeWindow) : ℕ := w.observed.card

def PracticeWindow.correctedAttempts (w : PracticeWindow) : Finset ℕ :=
  w.observed.filter fun e =>
    let a := w.attempt e
    a.voluntary ∧ a.report = some a.actual ∧ a.actionable

/-- Attach feedback by attempt identifier while preserving the observed outcome and voluntariness
of each response. Several reports about one response can support at most one repetition. -/
def PracticeWindow.withAuditedFeedback (w : PracticeWindow) (report : ℕ → Option ℕ)
    (actionable : ℕ → Bool) : PracticeWindow :=
  { w with attempt := fun e => { w.attempt e with report := report e, actionable := actionable e } }

theorem PracticeWindow.audited_feedback_pos_iff (w : PracticeWindow) (report : ℕ → Option ℕ)
    (actionable : ℕ → Bool) :
    0 < (w.withAuditedFeedback report actionable).correctedAttempts.card ↔
      ∃ e ∈ w.observed, (w.attempt e).voluntary ∧ report e = some (w.attempt e).actual ∧
        actionable e := by
  rw [Finset.card_pos]
  exact Finset.filter_nonempty_iff

def PracticeWindow.safeCapacity (w : PracticeWindow) (s : FormationState) : ℕ :=
  s.attachmentSecurity - w.coercion

def PracticeWindow.availableBandwidth (w : PracticeWindow) (s : FormationState) : ℕ :=
  (s.regulatoryBandwidth + w.rest) - (s.traumaLoad + w.demands)

/-- Competing demands are paid first. Trauma encumbers part of the remaining reserve.
Both charges saturate at the available supply, including during overload. -/
def PracticeWindow.bandwidthPlan (w : PracticeWindow) (s : FormationState) (k : ℕ) : Prop :=
  let supply := s.regulatoryBandwidth + w.rest
  ResourceAllocationAndFairness.BudgetFeasible (Finset.univ : Finset (Fin 2))
    ![min w.demands supply, k] ![min s.traumaLoad (supply - w.demands), 0] supply

theorem PracticeWindow.bandwidthPlan_iff (w : PracticeWindow) (s : FormationState) (k : ℕ) :
    w.bandwidthPlan s k ↔ k ≤ w.availableBandwidth s := by
  simp [bandwidthPlan, ResourceAllocationAndFairness.budgetFeasible_iff,
    ResourceAllocationAndFairness.FloorOn, Fin.sum_univ_two, availableBandwidth]
  omega

/-- A feasible dose requires distinct corrected attempts and a funded spending plan. -/
def PracticeWindow.Feasible (w : PracticeWindow) (s : FormationState) (k : ℕ) : Prop :=
  (∃ selected ⊆ w.correctedAttempts, selected.card = k) ∧
    k ≤ s.epistemicReadiness ∧ k ≤ w.safeCapacity s ∧ w.bandwidthPlan s k ∧ k ≤ w.practiceTime

def PracticeWindow.consolidated (w : PracticeWindow) (s : FormationState) : ℕ :=
  min w.correctedAttempts.card (min s.epistemicReadiness
    (min (w.safeCapacity s) (min (w.availableBandwidth s) w.practiceTime)))

theorem PracticeWindow.feasible_iff_le_consolidated (w : PracticeWindow) (s : FormationState)
    (k : ℕ) : w.Feasible s k ↔ k ≤ w.consolidated s := by
  have selected : (∃ t ⊆ w.correctedAttempts, t.card = k) ↔ k ≤ w.correctedAttempts.card := by
    constructor
    · rintro ⟨t, h, rfl⟩
      exact Finset.card_le_card h
    · exact Finset.exists_subset_card_eq
  simp only [Feasible, consolidated, selected, w.bandwidthPlan_iff, le_min_iff]

def PracticeWindow.Opportunity (w : PracticeWindow) (s : FormationState) : Prop :=
  w.correctedAttempts.Nonempty ∧ 0 < s.epistemicReadiness ∧
    w.coercion < s.attachmentSecurity ∧ s.traumaLoad + w.demands < s.regulatoryBandwidth + w.rest ∧
    0 < w.practiceTime

theorem PracticeWindow.consolidated_pos_iff (w : PracticeWindow) (s : FormationState) :
    0 < w.consolidated s ↔ w.Opportunity s := by
  simp only [consolidated, Opportunity, lt_min_iff, safeCapacity, availableBandwidth,
    Nat.sub_pos_iff_lt, Finset.card_pos]

/-- This obstruction applies to every uptake mechanism satisfying the resource budgets,
including mechanisms that use less than the feasible maximum. -/
theorem PracticeWindow.no_feasible_repetition_iff (w : PracticeWindow) (s : FormationState) :
    (∀ k, w.Feasible s k → k = 0) ↔ ¬ w.Opportunity s := by
  rw [← w.consolidated_pos_iff s]
  simp only [w.feasible_iff_le_consolidated]
  constructor
  · intro h
    have := h _ (le_refl (w.consolidated s))
    omega
  · intro h k hk
    omega

/-- A supported dose divides the remaining distance to mastery by one plus the dose.
The recurrence models retention between windows for a single habit. -/
noncomputable def PracticeWindow.advance (w : PracticeWindow) (s : FormationState) :
    FormationState where
  attachmentSecurity := w.safeCapacity s + w.reliableCare
  traumaLoad := (s.traumaLoad + w.newThreat + w.coercion) - w.repair
  regulatoryBandwidth := (s.regulatoryBandwidth + w.rest) - w.demands - w.consolidated s
  epistemicReadiness := (s.epistemicReadiness - w.disorientation) + w.guidedUnderstanding
  enactedHabit := 1 - (1 - s.enactedHabit) / ((w.consolidated s : ℝ) + 1)
  habit_bounds := by
    have hk : (0 : ℝ) ≤ w.consolidated s := Nat.cast_nonneg _
    have hd : (0 : ℝ) < (w.consolidated s : ℝ) + 1 := by positivity
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hd).mpr
      linarith [s.habit_bounds.1]
    · exact sub_le_self _ (div_nonneg (sub_nonneg.mpr s.habit_bounds.2) hd.le)

theorem PracticeWindow.advance_habit (w : PracticeWindow) (s : FormationState) :
    (w.advance s).enactedHabit = 1 - (1 - s.enactedHabit) / ((w.consolidated s : ℝ) + 1) := rfl

theorem PracticeWindow.habit_mem_unit_interval (w : PracticeWindow) (s : FormationState) :
    (w.advance s).enactedHabit ∈ Set.Icc (0 : ℝ) 1 := (w.advance s).habit_bounds

/-- Every unit of reserve or restored bandwidth is carried forward, spent meeting demands,
or spent on an actual repetition. A continuing trauma load encumbers reserve at each visit. -/
theorem PracticeWindow.bandwidth_conservation (w : PracticeWindow) (s : FormationState) :
    (w.advance s).regulatoryBandwidth + min w.demands (s.regulatoryBandwidth + w.rest) +
      w.consolidated s = s.regulatoryBandwidth + w.rest := by
  have feasible := (w.feasible_iff_le_consolidated s _).mpr le_rfl
  have fits := (w.bandwidthPlan_iff s _).mp feasible.2.2.2.1
  change _ ≤ s.regulatoryBandwidth + w.rest - (s.traumaLoad + w.demands) at fits
  change (s.regulatoryBandwidth + w.rest - w.demands - w.consolidated s) + _ + _ = _
  omega

/-- A participant can protect enough time for this rest credit after funding the other
activities. The conversion gives the positive number of minutes per recovered capacity unit. -/
def PracticeWindow.RestFunded (w : PracticeWindow) (jobs : Finset I) (work overhead : I → ℕ)
    (minutesPerUnit : ℕ+) (availableMinutes : ℕ) : Prop :=
  ∃ otherMinutes, ResourceAllocationAndFairness.BudgetFeasible jobs work overhead otherMinutes ∧
    otherMinutes + w.rest * (minutesPerUnit : ℕ) ≤ availableMinutes

theorem PracticeWindow.restFunded_iff (w : PracticeWindow) (jobs : Finset I) (work overhead : I → ℕ)
    (minutesPerUnit : ℕ+) (availableMinutes : ℕ) :
    w.RestFunded jobs work overhead minutesPerUnit availableMinutes ↔
      (∑ i ∈ jobs, work i) + (∑ i ∈ jobs, overhead i) + w.rest * minutesPerUnit ≤ availableMinutes := by
  simp only [RestFunded, ResourceAllocationAndFairness.budgetFeasible_iff,
    ResourceAllocationAndFairness.FloorOn, DDF.Foundations.OrderAndLattices.FloorOn,
    Nat.zero_le, implies_true, true_and]
  constructor
  · rintro ⟨minutes, cost, paid⟩
    exact (Nat.add_le_add_right cost _).trans paid
  · exact fun paid => ⟨_, le_rfl, paid⟩

/-- When baseline reserve is exhausted, every consolidated repetition needs recovered
capacity. Its time cost and the other commitments must fit in the participant's day. -/
theorem PracticeWindow.time_bound_when_depleted (w : PracticeWindow) (s : FormationState)
    {jobs : Finset I} {work overhead : I → ℕ} {minutesPerUnit : ℕ+} {availableMinutes : ℕ}
    (funded : w.RestFunded jobs work overhead minutesPerUnit availableMinutes)
    (depleted : s.regulatoryBandwidth ≤ s.traumaLoad + w.demands) :
    (∑ i ∈ jobs, work i) + (∑ i ∈ jobs, overhead i) +
      w.consolidated s * minutesPerUnit ≤ availableMinutes := by
  have fits := ((w.bandwidthPlan_iff s _).mp
    ((w.feasible_iff_le_consolidated s _).mpr le_rfl).2.2.2.1)
  unfold availableBandwidth at fits
  have needed : w.consolidated s ≤ w.rest := by omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ needed) _).trans
    ((w.restFunded_iff ..).mp funded)

theorem PracticeWindow.trauma_decreases_iff (w : PracticeWindow) (s : FormationState) :
    (w.advance s).traumaLoad < s.traumaLoad ↔
      0 < s.traumaLoad ∧ w.newThreat + w.coercion < w.repair := by
  change (s.traumaLoad + w.newThreat + w.coercion) - w.repair < s.traumaLoad ↔ _
  omega

theorem PracticeWindow.stalls_of_no_opportunity (w : PracticeWindow) (s : FormationState)
    (blocked : ¬ w.Opportunity s) : (w.advance s).enactedHabit = s.enactedHabit := by
  have hz : w.consolidated s = 0 := by
    have := mt (w.consolidated_pos_iff s).mp blocked
    omega
  simp [advance, hz]

theorem PracticeWindow.growth_iff (w : PracticeWindow) (s : FormationState)
    (unsaturated : s.enactedHabit < 1) :
    s.enactedHabit < (w.advance s).enactedHabit ↔ w.Opportunity s := by
  constructor
  · contrapose!
    intro blocked
    exact (w.stalls_of_no_opportunity s blocked).le
  · intro opportunity
    have hk : (0 : ℝ) < w.consolidated s := by
      exact_mod_cast (w.consolidated_pos_iff s).mpr opportunity
    have hgap : 0 < (1 - s.enactedHabit) * (w.consolidated s : ℝ) :=
      mul_pos (sub_pos.mpr unsaturated) hk
    change s.enactedHabit < 1 - (1 - s.enactedHabit) / ((w.consolidated s : ℝ) + 1)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

def scan (initial : X) (step : ℕ → X → X) : ℕ → X := Nat.rec initial step

noncomputable def formationRun (initial : FormationState) (schedule : ℕ → PracticeWindow) :
    ℕ → FormationState := scan initial fun t => (schedule t).advance

@[simp] theorem formationRun_zero (initial : FormationState) (schedule : ℕ → PracticeWindow) :
    formationRun initial schedule 0 = initial := rfl

theorem formationRun_succ (initial : FormationState) (schedule : ℕ → PracticeWindow) (t : ℕ) :
    formationRun initial schedule (t + 1) = (schedule t).advance (formationRun initial schedule t) := rfl

/-- A later segment can start from the retained state at the end of an earlier segment. -/
theorem formationRun_shift (initial : FormationState) (schedule : ℕ → PracticeWindow) (t n : ℕ) :
    formationRun initial schedule (t + n) =
      formationRun (formationRun initial schedule t) (fun k => schedule (t + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (schedule (t + n)).advance ih

/-- Retained habit persists through an arbitrarily long stretch of blocked windows,
even if the other developmental coordinates continue to change. -/
theorem retention_during_stall (initial : FormationState) (schedule : ℕ → PracticeWindow) (t n : ℕ)
    (blocked : ∀ k < n, ¬ (schedule (t + k)).Opportunity (formationRun initial schedule (t + k))) :
    (formationRun initial schedule (t + n)).enactedHabit =
      (formationRun initial schedule t).enactedHabit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, formationRun_succ,
      PracticeWindow.stalls_of_no_opportunity _ _ (blocked n (Nat.lt_succ_self _))]
    exact ih fun k hk => blocked k (Nat.lt_succ_of_lt hk)

/-- A schedule-dependent product gives the exact remaining gap at every finite horizon. -/
theorem remaining_gap_product (initial : FormationState) (schedule : ℕ → PracticeWindow) (n : ℕ) :
    1 - (formationRun initial schedule n).enactedHabit =
      (1 - initial.enactedHabit) / ((∏ t ∈ Finset.range n,
        ((schedule t).consolidated (formationRun initial schedule t) + 1) : ℕ) : ℝ) := by
  change _ = (1 - initial.enactedHabit) / ((DynamicalSystemsAndControl.«prefix»
    (fun t => (schedule t).consolidated (formationRun initial schedule t) + 1) n : ℕ) : ℝ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [DynamicalSystemsAndControl.prefix_succ, Nat.cast_mul, ← div_div, ← ih, Nat.cast_add_one]
    rw [formationRun_succ, PracticeWindow.advance_habit, sub_sub_cancel]

/-- A measured dose sustained across the first encounters gives a geometric gap law. -/
theorem remaining_gap_of_constant_dose (initial : FormationState) (w : ℕ → PracticeWindow)
    (n dose : ℕ) (stable : ∀ t < n, (w t).consolidated (formationRun initial w t) = dose) :
    1 - (formationRun initial w n).enactedHabit =
      (1 - initial.enactedHabit) / (((dose + 1) ^ n : ℕ) : ℝ) := by
  let factor (i : ℕ) := (w i).consolidated (formationRun initial w i) + 1
  have step (i : ℕ) (hi : i < n) : DynamicalSystemsAndControl.«prefix» factor (i + 1) =
      DynamicalSystemsAndControl.«prefix» factor i * (dose + 1) := by
    rw [DynamicalSystemsAndControl.prefix_succ]
    simp only [factor, stable i hi]
  rw [remaining_gap_product]
  exact congrArg (fun k : ℕ => (1 - initial.enactedHabit) / (k : ℝ))
    (DynamicalSystemsAndControl.prefix_eq_pow n (DynamicalSystemsAndControl.prefix_zero factor) step)

/-- Every finite product of dose factors is positive. A learner below mastery stays
strictly below it at each finite visit, even when every encounter is productive. -/
theorem formationRun_below_mastery (initial : FormationState) (schedule : ℕ → PracticeWindow)
    (below : initial.enactedHabit < 1) (n : ℕ) : (formationRun initial schedule n).enactedHabit < 1 := by
  apply sub_pos.mp
  rw [remaining_gap_product]
  exact div_pos (sub_pos.mpr below) (Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => Nat.zero_lt_succ _))

/-- Elapsed time gives strict improvement exactly when one window before the horizon
had all the necessary conditions together. The factor at each time uses its actual state. -/
theorem finite_horizon_growth_iff (initial : FormationState) (schedule : ℕ → PracticeWindow)
    (n : ℕ) (unsaturated : initial.enactedHabit < 1) :
    initial.enactedHabit < (formationRun initial schedule n).enactedHabit ↔
      ∃ t < n, (schedule t).Opportunity (formationRun initial schedule t) := by
  let factor (t : ℕ) := (schedule t).consolidated (formationRun initial schedule t) + 1
  have lower (t : ℕ) : 1 ≤ factor t := by simp [factor]
  have hp : 1 ≤ ∏ t ∈ Finset.range n, factor t := Finset.one_le_prod fun t _ => lower t
  have hpReal : (1 : ℝ) ≤ (↑(∏ t ∈ Finset.range n, factor t) : ℝ) := by exact_mod_cast hp
  have gap := sub_pos.mpr unsaturated
  calc
    _ ↔ 1 - (formationRun initial schedule n).enactedHabit < 1 - initial.enactedHabit := by
      constructor <;> intro h <;> linarith
    _ ↔ (1 : ℝ) < (↑(∏ t ∈ Finset.range n, factor t) : ℝ) := by
      rw [remaining_gap_product]
      change (1 - initial.enactedHabit) / (↑(∏ t ∈ Finset.range n, factor t) : ℝ) < _ ↔ _
      rw [div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hpReal)]
      constructor
      · intro improved
        by_contra! bounded
        have := mul_le_mul_of_nonneg_left bounded gap.le
        linarith
      · intro productive
        simpa using mul_lt_mul_of_pos_left productive gap
    _ ↔ 1 < ∏ t ∈ Finset.range n, factor t := by norm_cast
    _ ↔ _ := by
      rw [Finset.one_lt_prod_iff_of_one_le (fun t _ => lower t)]
      simp [factor, PracticeWindow.consolidated_pos_iff]

/-- A fixed bearer, an observed stage clock and a stream of functional observations
can be equipped with practice dynamics and any proposed standing rule. -/
noncomputable def DevelopmentalTrajectory.fromPractice (person : P) (nature : N)
    (stages : ℕ →o LifeStage) (observations : ℕ → PerformanceProfile)
    (rule : N → PerformanceProfile → PersonalStanding C)
    (initial : FormationState) (schedule : ℕ → PracticeWindow) (body : ℕ → ℕ) :
    DevelopmentalTrajectory P N C where
  bearer := person
  state t := {
    toFormationState := formationRun initial schedule t
    biologicalNature := nature
    bodilyCapacity := body t
    stage := stages t
    performance := observations t
    moralStanding := rule nature (observations t) }
  stage_monotone := stages.monotone
  nature_continues _ := rfl

def ScaffoldedBy (life : DevelopmentalTrajectory P N C) (w : ℕ → PracticeWindow) : Prop :=
  ∀ t, (life.state (t + 1)).toFormationState = (w t).advance (life.state t).toFormationState

theorem fromPractice_scaffolded (p : P) (nature : N) (stages : ℕ →o LifeStage)
    (obs : ℕ → PerformanceProfile) (rule : N → PerformanceProfile → PersonalStanding C)
    (s : FormationState) (w : ℕ → PracticeWindow) (body : ℕ → ℕ) :
    ScaffoldedBy (.fromPractice p nature stages obs rule s w body) w := fun _ => rfl

theorem scaffolded_run_unique {life : DevelopmentalTrajectory P N C} {w : ℕ → PracticeWindow}
    (h : ScaffoldedBy life w) (t : ℕ) :
    (life.state t).toFormationState = formationRun (life.state 0).toFormationState w t := by
  induction t with
  | zero => rfl
  | succ t ih => exact (h t).trans (congrArg (w t).advance ih)

/-- An assessment that awards a different basic verdict at a functional threshold. -/
def thresholdAssessment (dimension : PerformanceDimension) (cutoff : Fin 101)
    (below above : PersonalStanding C) (p : PerformanceProfile) : PersonalStanding C :=
  if cutoff ≤ p dimension then above else below

theorem thresholdAssessment_monotone (d : PerformanceDimension) (cutoff : Fin 101)
    {below above : PersonalStanding C} (ordered : below ≤ above) :
    Monotone (thresholdAssessment d cutoff below above) := by
  intro p q hpq
  by_cases hp : cutoff ≤ p d
  · simp [thresholdAssessment, hp, hp.trans (hpq d)]
  · by_cases hq : cutoff ≤ q d <;> simp [thresholdAssessment, hp, hq, ordered]

theorem PracticeWindow.overload_or_coercion_stalls (w : PracticeWindow) (s : FormationState)
    (blocked : s.regulatoryBandwidth + w.rest ≤ s.traumaLoad + w.demands ∨
      s.attachmentSecurity ≤ w.coercion) : (w.advance s).enactedHabit = s.enactedHabit := by
  apply w.stalls_of_no_opportunity
  rintro ⟨_, _, safe, rested, _⟩
  rcases blocked with load | pressure
  · exact (not_lt_of_ge load) rested
  · exact (not_lt_of_ge pressure) safe

/-! ## Witness histories and competing interpretations -/

namespace Witnesses

def fullStanding : PersonalStanding Unit := (1, Set.univ)
def withheldStanding : PersonalStanding Unit := (0, ∅)

theorem standing_verdicts_separated : withheldStanding ≤ fullStanding ∧
    withheldStanding ≠ fullStanding := by
  constructor
  · exact ⟨zero_le_one, Set.empty_subset _⟩
  · intro h
    have := congrArg Prod.fst h
    norm_num [withheldStanding, fullStanding] at this

def inheritedExposure : InheritedVulnerability := ⟨1, 1, 1⟩

def exposedLearner : FormationState := inheritedExposure.initialFormation 2 6 2

def supportedPractice : PracticeWindow where
  observed := {0}
  attempt := fun _ => ⟨true, 1, some 1, true⟩
  practiceTime := 1

/-- After the fourth observation the phase stays adult. Function can still change. -/
def stageClock : ℕ →o LifeStage where
  toFun t := ⟨min t 3, Nat.lt_succ_of_le (min_le_right _ _)⟩
  monotone' _ _ h := min_le_min_right 3 h

def observedPowers : ℕ → PerformanceProfile
  | 0 => fun _ => 3
  | 1 => fun _ => 20
  | 2 => fun _ => 60
  | 3 => ⊤
  | 4 => fun _ => 25
  | 5 => ⊥
  | _ => fun _ => 20

def lifespanPractice : ℕ → PracticeWindow
  | 0 => { reliableCare := 1, repair := 1, guidedUnderstanding := 1 }
  | 1 | 2 | 3 => supportedPractice
  | 4 => { newThreat := 2, disorientation := 3, demands := 1 }
  | _ => { rest := 1 }

noncomputable def observedLife (rule : PerformanceProfile → PersonalStanding Unit) :
    DevelopmentalTrajectory Unit Unit Unit :=
  .fromPractice () () stageClock observedPowers (fun _ => rule)
    exposedLearner lifespanPractice (fun t => if t < 5 then 2 else 1)

theorem observedLife_reaches_every_stage (rule : PerformanceProfile → PersonalStanding Unit)
    (s : LifeStage) : ∃ t, ((observedLife rule).state t).stage = s := by
  refine ⟨s.val, Fin.ext ?_⟩
  change min s.val 3 = s.val
  have := s.isLt
  exact min_eq_left (by omega)

/-- Specification check for the chosen standing anchor on a history with measured losses. -/
theorem maximal_loss_with_full_standing :
    let life := observedLife (fun _ => fullStanding)
    (life.state 3).stage = LifeStage.Adulthood ∧
    (life.state 5).stage = LifeStage.Adulthood ∧
    (life.state 3).performance = ⊤ ∧ (life.state 5).performance = ⊥ ∧
    (∀ d, (life.state 5).performance d < (life.state 3).performance d) ∧
    (∀ t, (life.state t).moralStanding = fullStanding) := by
  let life := observedLife (fun _ => fullStanding)
  have grounded : Grounded life (fun _ _ => fullStanding) := fun _ => rfl
  exact ⟨rfl, rfl, rfl, rfl, fun _ => (by decide : (0 : Fin 101) < 100),
    fun t => (grounded_standing_invariant grounded t 3).trans rfl⟩

/-- The same adult reaches the floor on two measures and later recovers on both. -/
theorem impairment_can_recede_within_phase (rule : PerformanceProfile → PersonalStanding Unit) :
    let life := observedLife rule
    (life.state 5).stage = (life.state 6).stage ∧ (life.state 5).memoryAndCognitionAtFloor ∧
      (life.state 5).performance .memory < (life.state 6).performance .memory ∧
      (life.state 5).cognitiveCapacity < (life.state 6).cognitiveCapacity :=
  ⟨rfl, ⟨rfl, rfl⟩, (by decide : (0 : Fin 101) < 20), (by decide : (0 : Fin 101) < 20)⟩

/-- Invariance by itself permits universal deprivation. The value of the anchor
determines whether the invariant verdict actually carries worth and a claim. -/
theorem invariant_withholding_is_possible :
    let life := observedLife (fun _ => withheldStanding)
    (∀ t u, (life.state t).moralStanding = (life.state u).moralStanding) ∧
    (∀ t, (life.state t).moralStanding.1 = 0 ∧ () ∉ (life.state t).moralStanding.2) := by
  exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, fun h => h⟩⟩

/-- On that same course any positive cutoff on any one axis withdraws standing.
Such rules really are monotone. They fail the ethical endpoint premise. -/
theorem gate_revokes_standing_on_decline (d : PerformanceDimension) (c : Fin 101)
    (positive : ⊥ < c) :
    let gate := thresholdAssessment d c withheldStanding fullStanding
    let life := observedLife gate
    Monotone gate ∧ (life.state 3).moralStanding = fullStanding ∧
      (life.state 5).moralStanding = withheldStanding ∧
      (life.state 3).moralStanding ≠ (life.state 5).moralStanding := by
  change Monotone _ ∧ thresholdAssessment d c _ _ ⊤ = _ ∧
    thresholdAssessment d c _ _ ⊥ = _ ∧ thresholdAssessment d c _ _ ⊤ ≠
    thresholdAssessment d c _ _ ⊥
  refine ⟨thresholdAssessment_monotone d c standing_verdicts_separated.1, ?_⟩
  simp [thresholdAssessment, positive.not_ge, Ne.symm standing_verdicts_separated.2]

/-- An individual can pass a cognitive gate and fail a productivity gate.
Interchanging the two observed profiles reverses both verdicts. -/
theorem capacity_and_productivity_gates_disagree :
    ∃ p q : PerformanceProfile,
      let capacity := thresholdAssessment .cognition 50 withheldStanding fullStanding
      let productivity := thresholdAssessment .productivity 50 withheldStanding fullStanding
      capacity p = fullStanding ∧ productivity p = withheldStanding ∧
        capacity q = withheldStanding ∧ productivity q = fullStanding := by
  exact ⟨fun d => if d = .cognition then ⊤ else ⊥,
    fun d => if d = .productivity then ⊤ else ⊥, rfl, rfl, rfl, rfl⟩

/-- Checking just the two endpoints misses selective withdrawal at an intermediate grade. -/
theorem endpoints_alone_insufficient :
    ∃ rule : PerformanceProfile → PersonalStanding Unit,
      rule ⊥ = rule ⊤ ∧ (∃ p, rule p ≠ rule ⊥) ∧ ¬ Monotone rule := by
  let rule (p : PerformanceProfile) :=
    if p .cognition = 50 then withheldStanding else fullStanding
  have ends : rule ⊥ = rule ⊤ := rfl
  have middle : rule (fun _ => 50) ≠ rule ⊥ := standing_verdicts_separated.2
  exact ⟨rule, ends, ⟨(fun _ => 50), middle⟩, fun hm =>
    middle ((endpoint_agreement_iff_constant hm).mp ends (fun _ => 50) ⊥)⟩

/-- Two bearers share a full developmental profile at every visit. -/
noncomputable def sharedLives : Lives Bool Unit Unit := fun p =>
  ⟨.fromPractice p () stageClock observedPowers (fun _ _ => fullStanding)
    exposedLearner lifespanPractice (fun _ => 2), rfl⟩

def refusal : Act Bool where
  actor := true
  time := 0
  alternative := ⟨1, 1, 1⟩
  noise := 1
  wrongful := true
  recognizesClaim := true
  deliberateRefusal := true
  freeOfCoercion := true

noncomputable def witnessedWrong := ActionHistory.ofActs sharedLives [refusal]

theorem vulnerability_and_impaired_regulation_separate_from_guilt :
    inheritedExposure.Exposed ∧ 0 < exposedLearner.traumaLoad ∧
    0 < exposedLearner.usableBandwidth ∧
    exposedLearner.usableBandwidth < exposedLearner.regulatoryBandwidth ∧
    exposedLearner.regulatoryBandwidth < 6 ∧
    ¬ witnessedWrong.PersonallyGuilty false ∧ witnessedWrong.PersonallyGuilty true := by
  refine ⟨Or.inl (by decide), by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [witnessedWrong, ActionHistory.ofActs_guilty_iff_of_deliberate _ _ _ (by simp [refusal])]
    simp [refusal]
  · rw [witnessedWrong, ActionHistory.ofActs_guilty_iff_of_deliberate _ _ _ (by simp [refusal])]
    exact ⟨refusal, by simp, rfl, rfl, rfl, by decide, rfl, rfl,
      ⟨by decide, by decide, by decide⟩, by decide⟩

theorem no_state_only_guilt_classifier (t : ℕ) :
    (sharedLives false).val.state t = (sharedLives true).val.state t ∧
    ¬ ∃ classify : DevelopmentalState Unit Unit → Prop,
      ∀ p, classify ((sharedLives p).val.state t) ↔ witnessedWrong.PersonallyGuilty p := by
  refine ⟨rfl, ?_⟩
  rintro ⟨classify, agrees⟩
  obtain ⟨_, _, _, _, _, innocent, guilty⟩ := vulnerability_and_impaired_regulation_separate_from_guilt
  exact innocent ((agrees false).mp ((agrees true).mpr guilty))

/-- The recorded act is assessed at its occurrence. The same demand is inaccessible later. -/
theorem later_loss_preserves_prior_attribution :
    witnessedWrong.PersonallyGuilty true ∧ ¬ KnowingRefusal sharedLives { refusal with time := 5 } := by
  refine ⟨vulnerability_and_impaired_regulation_separate_from_guilt.2.2.2.2.2.2, ?_⟩
  apply no_knowing_refusal_at_exhaustion
  decide

/-- Both actors understand the same zero-cost alternative. A competing demand exhausts
one actor's reserve after the first visit. Changing either actor or date changes access to control. -/
theorem zero_demand_does_not_supply_agency :
    let lives : Lives Bool Unit Unit := fun p =>
      ⟨.fromPractice p () stageClock observedPowers (fun _ _ => fullStanding) exposedLearner
        (fun t => if p = true ∧ t = 0 then { demands := 3 } else {}) (fun _ => 2), rfl⟩
    let act := { refusal with time := 1, alternative := ⟨0, 0, 0⟩, noise := 0 }
    let visit := (lives act.actor).val.state act.time
    0 < visit.epistemicReadiness ∧ visit.usableBandwidth = 0 ∧
      CanAnswer visit.toFormationState visit.bodilyCapacity act.alternative act.noise ∧
      ¬ KnowingRefusal lives act ∧ KnowingRefusal lives { act with time := 0 } ∧
      KnowingRefusal lives { act with actor := false } := by
  dsimp only
  refine ⟨by decide, rfl, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · apply no_knowing_refusal_at_exhaustion
    decide
  all_goals exact ⟨rfl, rfl, by decide, rfl, rfl, ⟨by decide, by decide, by decide⟩, by decide⟩

theorem overridden_act_without_culpability :
    let a := { refusal with freeOfCoercion := false }
    (ActionHistory.ofActs sharedLives [a]).actor 0 = some true ∧ a.wrongful ∧
      ¬ (ActionHistory.ofActs sharedLives [a]).PersonallyGuilty true := by
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  rw [ActionHistory.ofActs_guilty_iff_of_deliberate _ _ _ (by simp [refusal])]
  simp [KnowingRefusal, KnowingRefusalAt]

def overloadedPractice : PracticeWindow := { supportedPractice with demands := 3 }

def coercivePractice : PracticeWindow :=
  { supportedPractice with
    attempt := fun e => { supportedPractice.attempt e with voluntary := false }
    coercion := 2 }

/-- All three schedules elicit one visible response per window. After two windows
the supported learner has retained three quarters of the target habit. -/
theorem identical_compliance_different_formation :
    supportedPractice.observedCompliance = 1 ∧ overloadedPractice.observedCompliance = 1 ∧
    coercivePractice.observedCompliance = 1 ∧
    (formationRun exposedLearner (fun _ => supportedPractice) 2).enactedHabit = 3 / 4 ∧
    (formationRun exposedLearner (fun _ => overloadedPractice) 2).enactedHabit = 0 ∧
    (formationRun exposedLearner (fun _ => coercivePractice) 2).enactedHabit = 0 := by
  have doses :
      supportedPractice.consolidated exposedLearner = 1 ∧
      supportedPractice.consolidated (supportedPractice.advance exposedLearner) = 1 ∧
      overloadedPractice.consolidated exposedLearner = 0 ∧
      overloadedPractice.consolidated (overloadedPractice.advance exposedLearner) = 0 ∧
      coercivePractice.consolidated exposedLearner = 0 ∧
      coercivePractice.consolidated (coercivePractice.advance exposedLearner) = 0 := by decide
  obtain ⟨s₀, s₁, o₀, o₁, c₀, c₁⟩ := doses
  have initial : exposedLearner.enactedHabit = 0 := rfl
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [formationRun_succ, PracticeWindow.advance_habit, s₀, s₁, o₀, o₁, c₀, c₁, initial]

/-- Even the entire sequence of response counts leaves the retained outcome at the
second window unidentified. A reader of the observations must agree on equal inputs. -/
theorem no_compliance_only_estimator :
    ¬ ∃ estimate : (ℕ → ℕ) → ℝ, ∀ schedule : ℕ → PracticeWindow,
      estimate (fun t => (schedule t).observedCompliance) =
        (formationRun exposedLearner schedule 2).enactedHabit := by
  rintro ⟨estimate, correct⟩
  obtain ⟨_, _, _, supported, overloaded, _⟩ := identical_compliance_different_formation
  have conflated := (correct (fun _ => supportedPractice)).symm.trans
    (correct (fun _ => overloadedPractice))
  rw [supported, overloaded] at conflated
  norm_num at conflated

/-- Each of the event, time, safety, bandwidth and understanding requirements can bind. -/
theorem independent_limits_on_practice :
    supportedPractice.Opportunity exposedLearner ∧
    { supportedPractice with observed := ∅ }.consolidated exposedLearner = 0 ∧
    { supportedPractice with practiceTime := 0 }.consolidated exposedLearner = 0 ∧
    { supportedPractice with coercion := 2 }.consolidated exposedLearner = 0 ∧
    overloadedPractice.consolidated exposedLearner = 0 ∧
    supportedPractice.consolidated { exposedLearner with epistemicReadiness := 0 } = 0 ∧
    supportedPractice.Feasible exposedLearner 0 ∧ supportedPractice.Feasible exposedLearner 1 := by
  refine ⟨(supportedPractice.consolidated_pos_iff _).mp (by decide), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals rw [PracticeWindow.feasible_iff_le_consolidated]; decide

theorem rest_restores_overloaded_practice :
    overloadedPractice.consolidated exposedLearner = 0 ∧
    { overloadedPractice with rest := 1 }.consolidated exposedLearner = 1 := ⟨rfl, rfl⟩

/-- The inaccurate report blocks new consolidation while the previously acquired half persists. -/
theorem inaccurate_feedback_blocks_consolidation :
    let prior := supportedPractice.advance exposedLearner
    let missed := supportedPractice.withAuditedFeedback (fun _ => some 0) (fun _ => true)
    supportedPractice.observedCompliance = missed.observedCompliance ∧
      supportedPractice.consolidated prior = 1 ∧ missed.consolidated prior = 0 ∧
      prior.enactedHabit = 1 / 2 ∧ (missed.advance prior).enactedHabit = prior.enactedHabit := by
  dsimp only
  have dose : supportedPractice.consolidated exposedLearner = 1 := by decide
  have initial : exposedLearner.enactedHabit = 0 := rfl
  refine ⟨rfl, by decide, rfl, ?_, ?_⟩
  · norm_num [PracticeWindow.advance, dose, initial]
  · apply PracticeWindow.stalls_of_no_opportunity
    rw [← PracticeWindow.consolidated_pos_iff]
    decide

/-- The two reports contain one accurate correction in either arrangement. Only one
arrangement attaches it to the voluntary event. Both attempts actually occurred. -/
theorem swapping_feedback_changes_consolidation :
    let pair : PracticeWindow := { supportedPractice with
      observed := {0, 1}
      attempt := fun e => ⟨e == 0, 1, none, false⟩
      practiceTime := 2 }
    let audited (id : ℕ) := pair.withAuditedFeedback (fun e => some (if e = id then 1 else 0))
      (fun _ => true)
    (audited 0).observedCompliance = 2 ∧ (audited 1).observedCompliance = 2 ∧
      (audited 0).correctedAttempts = {0} ∧ (audited 1).correctedAttempts = ∅ ∧
      (audited 0).consolidated exposedLearner = 1 ∧ (audited 1).consolidated exposedLearner = 0 := by
  decide

/-- Starting below mastery, one encounter with two supported attempts and an idle encounter
has a different modeled uptake from two encounters each containing one supported attempt. -/
theorem grouping_two_repetitions_changes_uptake :
    let double := { supportedPractice with observed := {0, 1}, practiceTime := 2 }
    let idle : PracticeWindow := {}
    let packed := idle.advance (double.advance exposedLearner)
    let spaced := supportedPractice.advance (supportedPractice.advance exposedLearner)
    double.consolidated exposedLearner = 2 ∧
      idle.consolidated (double.advance exposedLearner) = 0 ∧
      supportedPractice.consolidated exposedLearner = 1 ∧
      supportedPractice.consolidated (supportedPractice.advance exposedLearner) = 1 ∧
      double.practiceTime + idle.practiceTime = 2 * supportedPractice.practiceTime ∧
      packed.regulatoryBandwidth = spaced.regulatoryBandwidth ∧
      packed.enactedHabit = 2 / 3 ∧ spaced.enactedHabit = 3 / 4 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · norm_num [PracticeWindow.advance, PracticeWindow.consolidated, PracticeWindow.correctedAttempts,
      PracticeWindow.safeCapacity, PracticeWindow.availableBandwidth, supportedPractice,
      exposedLearner, InheritedVulnerability.initialFormation, inheritedExposure]
  · exact identical_compliance_different_formation.2.2.2.1

/-- Mastery is an admissible initial boundary. It is unreachable in finite time from below. -/
theorem mastered_habit_has_no_strict_growth (w : PracticeWindow) (s : FormationState)
    (atMastery : s.enactedHabit = 1) : (w.advance s).enactedHabit = 1 := by
  simp [PracticeWindow.advance, atMastery]

def threatenedLearner : FormationState := (⟨2, 1, 4⟩ : InheritedVulnerability).initialFormation 0 6 2

def restorativeCare : PracticeWindow where
  repair := 2
  reliableCare := 1

/-- Swapping the same care and practice windows leaves identical final security and trauma.
The learner who can practice spends one unit of reserve and retains the resulting gain. -/
theorem repair_before_practice_changes_retention :
    let before := supportedPractice.advance (restorativeCare.advance threatenedLearner)
    let after := restorativeCare.advance (supportedPractice.advance threatenedLearner)
    before.attachmentSecurity = after.attachmentSecurity ∧
    before.traumaLoad = after.traumaLoad ∧ before.regulatoryBandwidth + 1 = after.regulatoryBandwidth ∧
    before.traumaLoad < threatenedLearner.traumaLoad ∧
    before.enactedHabit = 1 / 2 ∧ after.enactedHabit = 0 := by
  refine ⟨rfl, rfl, rfl, (by decide : 4 < 6), ?_, ?_⟩ <;>
    norm_num [PracticeWindow.advance, PracticeWindow.consolidated, PracticeWindow.correctedAttempts,
      PracticeWindow.availableBandwidth, PracticeWindow.safeCapacity, supportedPractice, restorativeCare, threatenedLearner,
      InheritedVulnerability.initialFormation]

end Witnesses

end DDF.Reality.HumanBecomingAndDevelopment
