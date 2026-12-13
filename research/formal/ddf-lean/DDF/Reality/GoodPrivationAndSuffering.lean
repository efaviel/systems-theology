import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.AgencyChoiceAndIncentives

/-!
# Goodness, privation and suffering

A due good has a bearer and an aspect. A loss has a recipient and a history.
A permission judgment also needs counterfactual options. A likelihood judgment needs
two forecasts of the same observation. These indices allow independent uses of the
model, from the evaluation of a care decision to the comparison of population policies.
-/

namespace DDF.Reality.GoodPrivationAndSuffering

noncomputable section

open scoped NNReal
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Foundations.AgencyChoiceAndIncentives (FloorOn exists_sacrifice_with_gain)

/-- Capacity is the underlying resource or power in the bearer's history. The due level
can vary with circumstances and development. Realization is measured at assessment. -/
structure GoodProfile (Subject Aspect : Type*) where
  capacity : Subject → Aspect → ℝ≥0
  due : Subject → Aspect → ℝ≥0
  realized : Subject → Aspect → ℝ≥0
  realized_le_capacity : ∀ s k, realized s k ≤ capacity s k

variable {S K : Type*}

def PrimaryGood (p : GoodProfile S K) (s : S) (k : K) : Prop := 0 < p.capacity s k

def GroundedNorms (p : GoodProfile S K) : Prop := ∀ s k, p.due s k ≤ p.capacity s k

def Privation (p : GoodProfile S K) (s : S) (k : K) : Prop := p.realized s k < p.due s k

/-- Surplus in an aspect leaves zero damage on that aspect. -/
def damage (p : GoodProfile S K) (s : S) (k : K) : ℝ :=
  max 0 ((p.due s k : ℝ) - p.realized s k)

theorem damage_pos_iff_privation (p : GoodProfile S K) (s : S) (k : K) :
    0 < damage p s k ↔ Privation p s k := by
  simp [damage, Privation, lt_max_iff, sub_pos]

theorem damage_le_capacity {p : GoodProfile S K} (hg : GroundedNorms p) (s : S) (k : K) :
    damage p s k ≤ p.capacity s k := by
  exact max_le (p.capacity s k).coe_nonneg
    ((sub_le_self _ (p.realized s k).coe_nonneg).trans (by exact_mod_cast hg s k))

theorem privation_requires_primaryGood {p : GoodProfile S K} (hg : GroundedNorms p)
    {s : S} {k : K} (hp : Privation p s k) : PrimaryGood p s k :=
  zero_le.trans_lt (lt_of_lt_of_le hp (hg s k))

theorem no_privation_without_primaryGood {p : GoodProfile S K} (hg : GroundedNorms p)
    (empty : ¬ ∃ s k, PrimaryGood p s k) : ¬ ∃ s k, Privation p s k := by
  rintro ⟨s, k, hp⟩
  exact empty ⟨s, k, privation_requires_primaryGood hg hp⟩

/-- The weakest support condition that works for every possible level of exercise.
Testing complete absence of exercise recovers the necessity of the condition. -/
theorem primaryGood_support_iff (p : GoodProfile S K) :
    (∀ s k, 0 < p.due s k → PrimaryGood p s k) ↔
      ∀ (exercise : S → K → ℝ≥0) (bound : ∀ s k, exercise s k ≤ p.capacity s k) s k,
        Privation {p with realized := exercise, realized_le_capacity := bound} s k →
        PrimaryGood p s k := by
  constructor
  · intro support exercise bound s k shortfall
    exact support s k (lt_of_le_of_lt zero_le shortfall)
  · intro supported s k due
    exact supported (fun _ _ => 0) (fun _ _ => zero_le) s k due

def GoodProfile.atLevels (capacity due realized : ℝ≥0)
    (bound : realized ≤ capacity := by norm_num) : GoodProfile Unit Unit :=
  ⟨fun _ _ => capacity, fun _ _ => due, fun _ _ => realized, fun _ _ => bound⟩

/-- The same underlying power admits integrity, a complete loss of its exercise, and
an innocent limitation when no exercise is due. -/
theorem intact_injured_and_undemanded :
    let intact := GoodProfile.atLevels 1 1 1
    let injured := GoodProfile.atLevels 1 1 0
    let limited := GoodProfile.atLevels 1 0 0
    GroundedNorms intact ∧ PrimaryGood intact () () ∧ ¬ Privation intact () () ∧
    GroundedNorms injured ∧ Privation injured () () ∧ damage injured () () = 1 ∧
    GroundedNorms limited ∧ ¬ Privation limited () () := by
  norm_num [GroundedNorms, PrimaryGood, Privation, damage, GoodProfile.atLevels]

theorem ungrounded_standard_can_impute_damage :
    ∃ p : GoodProfile Unit Unit, ¬ GroundedNorms p ∧ Privation p () () ∧
      ¬ ∃ s k, PrimaryGood p s k := by
  exact ⟨.atLevels 0 1 0, by norm_num [GoodProfile.atLevels, GroundedNorms,
    PrimaryGood, Privation]⟩

section Change

variable {State : Type*}

def AdmissibleHistory (step : State → State → Prop) (path : ℕ → State) : Prop :=
  ∀ n, step (path n) (path (n + 1))

def Mutability (step : State → State → Prop) (initial : State) : Prop :=
  ∃ next, step initial next ∧ next ≠ initial

/-- A finite history ends exactly at a state with no successor. Values of the
function beyond its endpoint do not belong to the history. -/
def TerminalHistory (step : State → State → Prop) (path : ℕ → State) (last : ℕ) : Prop :=
  (∀ n < last, step (path n) (path (n + 1))) ∧ ∀ x, ¬ step (path last) x

/-- Every maximal history encounters corruption strictly after the initial state.
An actual maximal history is required, including when the starting state is terminal. -/
def InevitableCorruption (step : State → State → Prop) (corrupt : State → Prop)
    (initial : State) : Prop :=
  (∃ path : ℕ → State, path 0 = initial ∧
    (AdmissibleHistory step path ∨ ∃ last, TerminalHistory step path last)) ∧
  (∀ path, path 0 = initial → AdmissibleHistory step path → ∃ n, corrupt (path (n + 1))) ∧
  ∀ path last, path 0 = initial → TerminalHistory step path last →
    ∃ n, n + 1 ≤ last ∧ corrupt (path (n + 1))

theorem safe_terminal_history_refutes_inevitability {step : State → State → Prop}
    {corrupt : State → Prop} {path : ℕ → State} {last : ℕ}
    (terminal : TerminalHistory step path last)
    (safe : ∀ n, n + 1 ≤ last → ¬ corrupt (path (n + 1))) :
    ¬ InevitableCorruption step corrupt (path 0) := by
  intro h
  obtain ⟨n, hn, hc⟩ := h.2.2 path last rfl terminal
  exact safe n hn hc

/-- One unit of functioning is due. Positive states may develop beyond this level. -/
def vitality (n : ℕ) : GoodProfile Unit Unit := .atLevels (n + 1) 1 n (by simp)

def VitalityLost (n : ℕ) : Prop := Privation (vitality n) () ()

theorem vitalityLost_iff (n : ℕ) : VitalityLost n ↔ n = 0 := by
  change (n : ℝ≥0) < 1 ↔ n = 0
  rw [← Nat.cast_one (R := ℝ≥0), Nat.cast_lt]
  omega

def growthOrCollapse (n next : ℕ) : Prop := next = n + 1 ∨ next = 0

theorem mutability_without_inevitableCorruption :
    Mutability growthOrCollapse 1 ∧ (∃ next, growthOrCollapse 1 next ∧ VitalityLost next) ∧
      ¬ InevitableCorruption growthOrCollapse VitalityLost 1 := by
  refine ⟨⟨2, Or.inl rfl, by decide⟩, ⟨0, Or.inr rfl, (vitalityLost_iff 0).2 rfl⟩, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := h.2.1 (fun n => n + 1) rfl (fun _ => Or.inl rfl)
  exact Nat.succ_ne_zero _ ((vitalityLost_iff _).1 hn)

/-- A constrained dynamics can force loss, and has an actual infinite trajectory. -/
theorem forced_collapse_is_inevitable :
    let step := fun (_ next : ℕ) => next = 0
    Mutability step 1 ∧ ¬ VitalityLost 1 ∧ InevitableCorruption step VitalityLost 1 := by
  refine ⟨⟨0, rfl, by decide⟩, by simp [vitalityLost_iff], ⟨fun n => if n = 0 then 1 else 0, by simp,
    Or.inl (fun n => by simp)⟩, ?_, ?_⟩
  · exact fun path _ h => ⟨0, (vitalityLost_iff _).2 (h 0)⟩
  · exact fun _ _ _ terminal => (terminal.2 0 rfl).elim

/-- The infinite branch enters corruption and loops. The other branch terminates
healthy after one step, which defeats inevitability from the common start. -/
theorem safe_terminal_alternative_to_corrupt_loop :
    let step := fun (x y : ℕ) => (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 1)
    let corrupt := fun (x : ℕ) => x = 1
    (∃ path, path 0 = 0 ∧ AdmissibleHistory step path ∧ ∀ n, corrupt (path (n + 1))) ∧
      ¬ InevitableCorruption step corrupt 0 := by
  dsimp only
  constructor
  · refine ⟨fun n => if n = 0 then 0 else 1, by simp, ?_, by simp⟩
    intro n
    cases n <;> simp
  · let path (n : ℕ) := if n = 0 then 0 else 2
    apply safe_terminal_history_refutes_inevitability (path := path) (last := 1)
    · constructor
      · intro n hn
        obtain rfl : n = 0 := by omega
        simp [path]
      · simp [path]
    · simp [path]

/-- Corruption confined to the starting state cannot count as a future occurrence,
even when the dynamics is deterministic and the initial state really is corrupt. -/
theorem initial_corruption_alone_is_insufficient :
    ¬ InevitableCorruption (fun (_ y : ℕ) => y = 0) (fun x => x = 1) 1 := by
  intro h
  obtain ⟨n, hc⟩ := h.2.1 (fun t => if t = 0 then 1 else 0) (by simp) (fun _ => by simp)
  simp at hc

end Change

/-- An assessment coordinate identifies the event, the enduring bearer and the good. -/
structure LossKey (Event Subject Good : Type*) where
  event : Event
  bearer : Subject
  good : Good
  deriving DecidableEq

/-- Values track one specified good of each enduring recipient on a common scale.
Historical injury remains accessible even after a successful intervention. -/
structure WelfareHistory (Subject : Type*) where
  baseline : Subject → ℝ
  acute : Subject → ℝ
  review : Subject → ℝ

def WelfareHistory.loss (h : WelfareHistory S) (s : S) : ℝ := max 0 (h.baseline s - h.acute s)

/-- Meeting the recipient's baseline at review is the local condition tested here. -/
def IndividualRedress (h : WelfareHistory S) (s : S) : Prop := h.baseline s ≤ h.review s

def SubsequentRestoration (h : WelfareHistory S) (s : S) : Prop :=
  0 < h.loss s ∧ IndividualRedress h s

/-- The historical baseline is an earlier measurement of the same aspect. -/
def GoodProfile.followUp (p : GoodProfile S K) (k : K) (earlier later : S → ℝ) : WelfareHistory S :=
  ⟨earlier, fun s => p.realized s k, later⟩

theorem privation_damage_eq_acute_loss (p : GoodProfile S K) (k : K) (earlier later : S → ℝ)
    (s : S) (aligned : earlier s = p.due s k) :
    damage p s k = (p.followUp k earlier later).loss s := by
  simp [damage, GoodProfile.followUp, WelfareHistory.loss, aligned]

theorem standing_deficit_without_historical_decline :
    let p := GoodProfile.atLevels 1 1 0
    GroundedNorms p ∧ damage p () () = 1 ∧ (p.followUp () (fun _ => 0) (fun _ => 0)).loss () = 0 := by
  norm_num [GroundedNorms, damage, GoodProfile.atLevels, GoodProfile.followUp, WelfareHistory.loss]

/-- For an injured subject, the gain since injury must cover that subject's own loss. -/
theorem individualRedress_iff_recovery_covers_loss {h : WelfareHistory S} {s : S}
    (injured : h.acute s < h.baseline s) :
    IndividualRedress h s ↔ h.loss s ≤ h.review s - h.acute s := by
  rw [WelfareHistory.loss, max_eq_right (sub_nonneg.mpr injured.le)]
  exact (sub_le_sub_iff_right _).symm

/-- At each time slot, duration records observed exposure for this bearer. Zero
exposure represents a missing reading. Intensities are measured on a common scale. -/
structure DistressTrace (Key : Type*) where
  duration : Key → ℕ → ℝ≥0
  intensity : Key → ℕ → ℝ≥0

def DistressTrace.burden (trace : DistressTrace S) (window : Finset ℕ) (s : S) : ℝ≥0 :=
  ∑ t ∈ window, trace.duration s t * trace.intensity s t

theorem distress_burden_pos_iff (trace : DistressTrace S) (window : Finset ℕ) (s : S) :
    0 < trace.burden window s ↔ ∃ t ∈ window, 0 < trace.duration s t ∧ 0 < trace.intensity s t := by
  unfold DistressTrace.burden
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)]
  simp [pos_iff_ne_zero]

/-- The three sampling windows and the total exposure per window are specified
before comparing forecasts. The last scheduled review reading fixes the horizon. -/
structure ObservationProtocol (Key : Type*) where
  key : Key
  baseline : Finset ℕ
  acute : Finset ℕ
  review : Finset ℕ
  horizon : ℕ
  baseline_nonempty : baseline.Nonempty
  acute_nonempty : acute.Nonempty
  baseline_before : ∀ b ∈ baseline, ∀ a ∈ acute, b < a
  acute_before : ∀ a ∈ acute, ∀ r ∈ review, a < r
  at_horizon : horizon ∈ review
  review_by : ∀ r ∈ review, r ≤ horizon
  exposure : ℝ≥0
  exposure_pos : 0 < exposure
  threshold : ℝ
  threshold_pos : 0 < threshold

def ObservationProtocol.threeReadings (s : S) (severity : ℝ) (pos : 0 < severity) :
    ObservationProtocol S where
  key := s
  baseline := {0}
  acute := {1}
  review := {2}
  horizon := 2
  baseline_nonempty := Finset.singleton_nonempty _
  acute_nonempty := Finset.singleton_nonempty _
  baseline_before := by simp
  acute_before := by simp
  at_horizon := by simp
  review_by := by simp
  exposure := 1
  exposure_pos := zero_lt_one
  threshold := severity
  threshold_pos := pos

def DistressTrace.Covers (trace : DistressTrace S) (p : ObservationProtocol S)
    (window : Finset ℕ) : Prop :=
  (∀ t ∈ window, 0 < trace.duration p.key t) ∧
    (∑ t ∈ window, trace.duration p.key t) = p.exposure

structure DistressTrace.Covered (trace : DistressTrace S) (p : ObservationProtocol S) : Prop where
  baseline : trace.Covers p p.baseline
  acute : trace.Covers p p.acute
  review : trace.Covers p p.review

/-- The result describes the one coordinate selected by the protocol.
All three levels come from measured felt burden, including the earlier baseline. -/
def DistressTrace.welfare (trace : DistressTrace S) (p : ObservationProtocol S)
    (_observed : trace.Covered p) : WelfareHistory Unit :=
  ⟨fun _ => -(trace.burden p.baseline p.key : ℝ), fun _ => -(trace.burden p.acute p.key : ℝ),
    fun _ => -(trace.burden p.review p.key : ℝ)⟩

def DistressTrace.observedWelfare (trace : DistressTrace S) (p : ObservationProtocol S) :
    Option (WelfareHistory Unit) := by
  classical
  exact if observed : trace.Covered p then some (trace.welfare p observed) else none

theorem missed_review_is_unobserved (trace : DistressTrace S) (p : ObservationProtocol S)
    {t : ℕ} (scheduled : t ∈ p.review) (missing : trace.duration p.key t = 0) :
    trace.observedWelfare p = none := by
  have incomplete : ¬ trace.Covered p := fun h => (h.review.1 t scheduled).ne' missing
  simp [DistressTrace.observedWelfare, incomplete]

theorem relief_after_distress_iff (trace : DistressTrace S) (p : ObservationProtocol S)
    (observed : trace.Covered p) :
    SubsequentRestoration (trace.welfare p observed) () ↔
      trace.burden p.baseline p.key < trace.burden p.acute p.key ∧
      trace.burden p.review p.key ≤ trace.burden p.baseline p.key := by
  simp [SubsequentRestoration, IndividualRedress, WelfareHistory.loss, DistressTrace.welfare,
    lt_max_iff]

section Permission

variable {A : Type*}

/-- Evidence about the required good is external to the permission standard.
The delivery record identifies distinct receipts for each recipient under each act.
Every act uses the same independent valuation of a receipt in units of the good. -/
structure BenefitRecord (Action Subject Receipt : Type*) where
  delivered : Action → Subject → Finset Receipt
  value : Receipt → ℝ≥0

variable {R : Type*}

def BenefitRecord.secured (record : BenefitRecord A S R) (a : A) (s : S) : ℝ :=
  ∑ r ∈ record.delivered a s, (record.value r : ℝ)

/-- The mechanism fixes feasible actions, delivery evidence and one predecision
reading per bearer. Changing the standard cannot alter any of these inputs. -/
structure CausalMechanism (Action Subject Receipt : Type*) where
  benefits : BenefitRecord Action Subject Receipt
  feasible : Set Action
  baseline : Subject → ℝ
  acute : Action → Subject → ℝ
  review : Action → Subject → ℝ

def CausalMechanism.course (m : CausalMechanism A S R) (a : A) : WelfareHistory S :=
  ⟨m.baseline, m.acute a, m.review a⟩

def CausalExplanation (m : CausalMechanism A S R) (a : A) (s : S) (observed : ℝ) : Prop :=
  (m.course a).loss s = observed ∧ 0 < observed ∧ ∃ b, (m.course b).loss s < observed

structure PermissionStandard (Subject : Type*) where
  required : Subject → ℝ
  positive : ∀ s, 0 < required s

/-- A local permission judgment conditional on the supplied deliveries and their
independent valuation. The standard specifies only the required level of the good. -/
structure MoralPermissionJustification (d : PermissionStandard S) (m : CausalMechanism A S R)
    (a : A) (s : S) : Prop where
  feasible : a ∈ m.feasible
  adequate : d.required s ≤ m.benefits.secured a s
  proportionate : (m.course a).loss s ≤ m.benefits.secured a s
  leastHarm : ∀ b ∈ m.feasible, d.required s ≤ m.benefits.secured b s →
    (m.course a).loss s ≤ (m.course b).loss s

/-- No choice of the required level can excuse a dominated act on fixed evidence. -/
theorem safer_delivery_excludes_permission (m : CausalMechanism A S R)
    {a b : A} {s : S} (available : b ∈ m.feasible)
    (benefit : m.benefits.secured a s ≤ m.benefits.secured b s)
    (safer : (m.course b).loss s < (m.course a).loss s) :
    ∀ d, ¬ MoralPermissionJustification d m a s := by
  intro d h
  exact safer.not_ge (h.leastHarm b available (h.adequate.trans benefit))

/-- With common initial levels, a better acute outcome below baseline is strictly
safer. A rival that also delivers every receipt excludes permission for any standard. -/
theorem better_outcome_with_same_receipts_excludes_permission (m : CausalMechanism A S R)
    {a b : A} {s : S} (available : b ∈ m.feasible)
    (receipts : m.benefits.delivered a s ⊆ m.benefits.delivered b s)
    (injured : m.acute a s < m.baseline s) (better : m.acute a s < m.acute b s) :
    ∀ d, ¬ MoralPermissionJustification d m a s := by
  apply safer_delivery_excludes_permission m available
  · exact Finset.sum_le_sum_of_subset_of_nonneg receipts (fun r _ _ => (m.benefits.value r).coe_nonneg)
  · change max 0 (m.baseline s - m.acute b s) < max 0 (m.baseline s - m.acute a s)
    rw [max_eq_right (sub_nonneg.mpr injured.le), max_lt_iff]
    exact ⟨sub_pos.mpr injured, sub_lt_sub_left better _⟩

/-- A single dose delivers two units of protection to this recipient.
The empirical alternative either delivers that same dose or delivers nothing. -/
def protectionDeliveries (saferDelivers : Bool) : BenefitRecord Bool Unit Unit where
  delivered exposed _ := if exposed || saferDelivers then {()} else ∅
  value _ := 2

def exposureMechanism (later : ℝ) (saferDelivers : Bool) : CausalMechanism Bool Unit Unit where
  benefits := protectionDeliveries saferDelivers
  feasible := Set.univ
  baseline _ := 1
  acute exposed _ := if exposed then 0 else 1
  review exposed _ := if exposed then later else 1

def protectionStandard : PermissionStandard Unit := ⟨fun _ => 2, fun _ => by norm_num⟩

theorem exposure_has_causalExplanation (later : ℝ) (saferDelivers : Bool) :
    CausalExplanation (exposureMechanism later saferDelivers) true () 1 := by
  refine ⟨by norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss],
    by norm_num, false, ?_⟩
  norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss]

theorem exposure_justified_iff (later : ℝ) (saferDelivers : Bool) :
    MoralPermissionJustification protectionStandard (exposureMechanism later saferDelivers)
      true () ↔ saferDelivers = false := by
  cases saferDelivers with
  | true =>
    apply iff_of_false _ (by decide)
    exact safer_delivery_excludes_permission _ (b := false) (Set.mem_univ _) (by rfl)
      (by norm_num [CausalMechanism.course, WelfareHistory.loss, exposureMechanism]) _
  | false =>
    refine ⟨fun _ => rfl, fun _ => ⟨Set.mem_univ _, ?_, ?_, ?_⟩⟩
    · norm_num [protectionStandard, exposureMechanism, protectionDeliveries, BenefitRecord.secured]
    · norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss,
        protectionDeliveries, BenefitRecord.secured]
    · intro b _ hb
      cases b with
      | true => exact le_rfl
      | false =>
        norm_num [protectionStandard, exposureMechanism, protectionDeliveries, BenefitRecord.secured] at hb

theorem explained_and_restored_without_justified_permission :
    let m := exposureMechanism 1 true
    CausalExplanation m true () 1 ∧ SubsequentRestoration (m.course true) () ∧
      ¬ MoralPermissionJustification protectionStandard m true () := by
  exact ⟨exposure_has_causalExplanation 1 true, by
    norm_num [SubsequentRestoration, IndividualRedress, WelfareHistory.loss, CausalMechanism.course,
      exposureMechanism], fun h => Bool.noConfusion ((exposure_justified_iff 1 true).1 h)⟩

theorem justified_exposure_with_or_without_restoration (later : ℝ) :
    let m := exposureMechanism later false
    CausalExplanation m true () 1 ∧
      MoralPermissionJustification protectionStandard m true () ∧
      (SubsequentRestoration (m.course true) () ↔ 1 ≤ later) := by
  exact ⟨exposure_has_causalExplanation later false, (exposure_justified_iff later false).2 rfl, by
    norm_num [SubsequentRestoration, IndividualRedress, WelfareHistory.loss, CausalMechanism.course,
      exposureMechanism]⟩

/-- Possible continuations start at the actual trough and pass through the measured
review level at the review time, one step after the trough in this model. -/
structure Continuation (h : WelfareHistory S) (Branch : Type*) where
  level : Branch → ℕ → S → ℝ
  atInjury : ∀ b s, level b 0 s = h.acute s
  atReview : ∀ b s, level b 1 s = h.review s

/-- Both branches recover durably after the same injury. Permission still changes
when a feasible safer route delivers the same protection. -/
theorem restoration_on_every_branch_leaves_permission_open :
    let necessary := exposureMechanism 1 false
    let avoidable := exposureMechanism 1 true
    let h := necessary.course true
    h = avoidable.course true ∧ 0 < h.loss () ∧
      (∃ c : Continuation h Bool, c.level true 2 () ≠ c.level false 2 () ∧
        ∀ b n, h.baseline () ≤ c.level b (1 + n) ()) ∧
      MoralPermissionJustification protectionStandard necessary true () ∧
      ¬ MoralPermissionJustification protectionStandard avoidable true () := by
  dsimp only
  refine ⟨rfl, ?_, ?_, (exposure_justified_iff 1 false).2 rfl,
    fun h => Bool.noConfusion ((exposure_justified_iff 1 true).1 h)⟩
  · norm_num [CausalMechanism.course, WelfareHistory.loss, exposureMechanism]
  · let levels (b : Bool) (n : ℕ) (_ : Unit) : ℝ :=
      if n = 0 then 0 else if b && decide (2 ≤ n) then 2 else 1
    refine ⟨⟨levels, by simp [levels, CausalMechanism.course, exposureMechanism],
      by simp [levels, CausalMechanism.course, exposureMechanism]⟩, ?_, ?_⟩
    · norm_num [levels]
    · intro b n
      change 1 ≤ levels b (1 + n) ()
      simp only [levels, Nat.add_eq_zero_iff, one_ne_zero, false_and, ite_false]
      split <;> norm_num

end Permission

section Population

/-- Net change at review, aggregated over identified members of a finite population. -/
def populationBalance (h : WelfareHistory S) (population : Finset S) : ℝ :=
  ∑ s ∈ population, (h.review s - h.baseline s)

/-- Transport all three assessments along an identity-preserving change of labels. -/
def WelfareHistory.relabel {T : Type*} (h : WelfareHistory S) (e : S ≃ T) : WelfareHistory T :=
  ⟨h.baseline ∘ e.symm, h.acute ∘ e.symm, h.review ∘ e.symm⟩

theorem relabel_preserves_population_and_redress {T : Type*} (h : WelfareHistory S)
    (e : S ≃ T) (population : Finset S) (s : S) :
    populationBalance (h.relabel e) (population.map e.toEmbedding) = populationBalance h population ∧
      (IndividualRedress (h.relabel e) (e s) ↔ IndividualRedress h s) := by
  simp [populationBalance, WelfareHistory.relabel, IndividualRedress]

/-- The comparison with the balance of everyone else recovers the missing coordinate. -/
theorem individualRedress_iff_others_le_total [DecidableEq S] (h : WelfareHistory S)
    {population : Finset S} {s : S} (member : s ∈ population) :
    IndividualRedress h s ↔ populationBalance h (population.erase s) ≤
      populationBalance h population := by
  have split := Finset.sum_erase_add (s := population) (fun x => h.review x - h.baseline x) member
  unfold IndividualRedress populationBalance
  constructor <;> intro comparison <;> linarith

/-- Any change confined to a different recipient preserves the injured party's status. -/
theorem giving_to_another_preserves_redress [DecidableEq S] (h : WelfareHistory S)
    {s other : S} (distinct : s ≠ other) (amount : ℝ) :
    IndividualRedress {h with review := Function.update h.review other (h.review other + amount)} s
      ↔ IndividualRedress h s := by
  simp [IndividualRedress, Function.update_of_ne distinct]

/-- Paying another coordinate can restore that coordinate in full while the
original bearer and good retain the entire measured deficit. -/
theorem other_key_repair_preserves_unanswered_loss {Event Subject Good : Type*}
    [DecidableEq Event] [DecidableEq Subject] [DecidableEq Good]
    (h : WelfareHistory (LossKey Event Subject Good)) {k j : LossKey Event Subject Good}
    (distinct : k ≠ j) (short : h.review k < h.baseline k) (injury : 0 < h.loss j) :
    let repaired := { h with review := Function.update h.review j (h.baseline j) }
    ¬ IndividualRedress repaired k ∧ SubsequentRestoration repaired j ∧ repaired.loss k = h.loss k := by
  classical
  simp [IndividualRedress, SubsequentRestoration, WelfareHistory.loss, Function.update_of_ne distinct,
    short.not_ge] at *
  exact injury

/-- In a one-member population the total suffices to test the one recipient's redress. -/
theorem singleton_redress_iff (h : WelfareHistory S) (s : S) :
    IndividualRedress h s ↔ 0 ≤ populationBalance h {s} := by
  simp [IndividualRedress, populationBalance]

/-- Even at a prescribed nonnegative surplus, no decision rule on the total alone
can identify redress across injured histories of a population with two distinct members. -/
theorem no_aggregate_redress_rule [DecidableEq S] {population : Finset S} {s other : S}
    (hs : s ∈ population) (ho : other ∈ population) (distinct : s ≠ other)
    (surplus : ℝ) (nonneg : 0 ≤ surplus) :
    ¬ ∃ rule : ℝ → Prop, ∀ h : WelfareHistory S, 0 < h.loss s →
      populationBalance h population = surplus →
        (rule (populationBalance h population) ↔ IndividualRedress h s) := by
  let allocate (recipient : S) : WelfareHistory S :=
    ⟨fun x => if x = s then 1 else 0, fun _ => 0, fun x => if x = recipient then 1 + surplus else 0⟩
  have balance (r : S) (hr : r ∈ population) : populationBalance (allocate r) population = surplus := by
    simp [populationBalance, allocate, Finset.sum_sub_distrib, hs, hr]
  have injury (r : S) : 0 < (allocate r).loss s := by norm_num [allocate, WelfareHistory.loss]
  rintro ⟨rule, agrees⟩
  have verdict (r : S) (hr : r ∈ population) : rule surplus ↔ IndividualRedress (allocate r) s := by
    simpa only [balance r hr] using agrees (allocate r) (injury r) (balance r hr)
  have positive := (verdict s hs).2
    (by simpa [IndividualRedress, allocate] using nonneg)
  have negative := (verdict other ho).1 positive
  norm_num [IndividualRedress, allocate, distinct] at negative

/-- On any populated finite guild of this size a prescribed positive total gain
can accompany a prescribed individual deficit. The depth bound keeps every
review level nonnegative, including the injured bearer's level. -/
theorem feasible_deficit_with_prescribed_gain {guild : Finset S} {s : S} (hs : s ∈ guild)
    (size : 2 ≤ guild.card) {floor depth gain : ℝ} (hurt : 0 < depth)
    (budget : depth ≤ floor) (growth : 0 < gain) :
    ∃ h : WelfareHistory S, FloorOn guild 0 h.review ∧ populationBalance h guild = gain ∧
      h.loss s = depth ∧ h.baseline s - h.review s = depth ∧ ¬ IndividualRedress h s := by
  obtain ⟨v, hv, others, total⟩ := exists_sacrifice_with_gain size hs
    (u := fun _ => floor) (fun _ _ => le_rfl) hurt growth
  refine ⟨⟨fun _ => floor, v, v⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases hi : i = s
    · subst i
      change 0 ≤ v s
      rw [hv]
      exact sub_nonneg.mpr budget
    · exact (hurt.le.trans budget).trans (others i hi)
  · unfold populationBalance
    simp only [Finset.sum_sub_distrib, total, add_sub_cancel_left]
  · simp [WelfareHistory.loss, hv, max_eq_right hurt.le]
  · simp [hv]
  · change ¬ floor ≤ v s
    rw [hv]
    linarith

/-- Recovery of a specified ecological function after a shock, measured by the combined
functioning of a guild at baseline, at the trough, and at review. -/
def EcosystemRecovery (h : WelfareHistory S) (guild : Finset S) : Prop :=
  (∑ s ∈ guild, h.acute s) < ∑ s ∈ guild, h.baseline s ∧
  (∑ s ∈ guild, h.baseline s) ≤ ∑ s ∈ guild, h.review s

/-- Counts of qualified acts of care by an observer toward identified recipients. -/
structure CarePractice (Subject : Type*) where
  earlier : Subject → Subject → ℕ
  later : Subject → Subject → ℕ

/-- A behavioral criterion of moral growth on the chosen practice of care. -/
def ObserverMoralGrowth (practice : CarePractice S) (observer : S) (recipients : Finset S) : Prop :=
  (∀ s ∈ recipients, practice.earlier observer s ≤ practice.later observer s) ∧
    (∑ s ∈ recipients, practice.earlier observer s) < ∑ s ∈ recipients, practice.later observer s

/-- The two animals are distinct sentient individuals of the same kind. -/
inductive CommunityMember
  | injuredAnimal | conspecific | caregiver
  deriving DecidableEq

namespace CommunityMember

def animalGuild : Finset CommunityMember := {injuredAnimal, conspecific}

def community : Finset CommunityMember := insert caregiver animalGuild

/-- The caregiver adopts a practice that reaches the conspecific. -/
def observedCare : CarePractice CommunityMember where
  earlier _ _ := 0
  later actor recipient := if actor = caregiver ∧ recipient = conspecific then 1 else 0

/-- Matched unit readings at baseline, injury and review for a sentient animal. -/
def animalTrace (reviewIntensity : ℝ≥0) : DistressTrace CommunityMember where
  duration _ _ := 1
  intensity s t := if s = injuredAnimal then
    (if t = 1 then 1 else if t = 2 then reviewIntensity else 0) else 0

def animalProtocol : ObservationProtocol CommunityMember :=
  .threeReadings injuredAnimal 1 zero_lt_one

theorem animal_observed (i : ℝ≥0) : (animalTrace i).Covered animalProtocol := by
  constructor <;> simp [DistressTrace.Covers, animalProtocol, ObservationProtocol.threeReadings,
    animalTrace]

theorem animal_relief_preserves_experienced_loss (i : ℝ≥0) :
    let h := (animalTrace i).welfare animalProtocol (animal_observed i)
    h.loss () = 1 ∧ (SubsequentRestoration h () ↔ i = 0) := by
  simp [DistressTrace.welfare, DistressTrace.burden, WelfareHistory.loss, SubsequentRestoration,
    IndividualRedress, animalProtocol, ObservationProtocol.threeReadings, animalTrace]
  exact_mod_cast (nonpos_iff_eq_zero : i ≤ 0 ↔ i = 0)

/-- Both animals start at one unit. The injured animal's share must be within
the actual guild budget. The conspecific receives the remainder. -/
def recoveryAllocation (surplus received : ℝ≥0) (_budget : received ≤ 2 + surplus) :
    WelfareHistory CommunityMember where
  baseline _ := 1
  acute s := if s = injuredAnimal then 0 else 1
  review
    | injuredAnimal => received
    | conspecific => 2 + (surplus : ℝ) - received
    | caregiver => 1

theorem recoveryAllocation_feasible (surplus received : ℝ≥0) (budget : received ≤ 2 + surplus) :
    FloorOn community 0 (recoveryAllocation surplus received budget).review := by
  intro s _
  cases s with
  | injuredAnimal => exact received.coe_nonneg
  | conspecific => exact sub_nonneg.mpr (by exact_mod_cast budget)
  | caregiver => exact zero_le_one

/-- Aggregate functioning, observed care, guild recovery and conspecific gain are
distinct observations. Biological feasibility applies to every represented stage. -/
def CommunityRecoveryIndicators (h : WelfareHistory CommunityMember) (care : CarePractice CommunityMember)
    (surplus : ℝ) : Prop :=
  FloorOn community 0 h.baseline ∧ FloorOn community 0 h.acute ∧ FloorOn community 0 h.review ∧
    populationBalance h community = surplus ∧ ObserverMoralGrowth care caregiver animalGuild ∧
    EcosystemRecovery h animalGuild ∧ h.baseline conspecific < h.review conspecific

theorem recovery_indicators_of_allocation {surplus received : ℝ≥0} (hs : 0 < surplus)
    (hr : received ≤ 1) (budget : received ≤ 2 + surplus) (care : CarePractice CommunityMember) :
    CommunityRecoveryIndicators (recoveryAllocation surplus received budget) care surplus ↔
      ObserverMoralGrowth care caregiver animalGuild := by
  refine ⟨fun h => h.2.2.2.2.1, fun observed => ⟨fun _ _ => zero_le_one, ?_,
    recoveryAllocation_feasible surplus received budget, ?_, observed, ?_, ?_⟩⟩
  · intro s _
    cases s <;> norm_num [recoveryAllocation]
  · simp [populationBalance, community, animalGuild, recoveryAllocation]
    ring
  · simp [EcosystemRecovery, animalGuild, recoveryAllocation]
  · change 1 < 2 + (surplus : ℝ) - received
    have positive : 0 < (surplus : ℝ) := by exact_mod_cast hs
    have bounded : (received : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith

/-- At any positive surplus all four observations agree across two feasible
allocations with opposite verdicts for the same injured animal. -/
theorem sentient_loss_is_nonfungible (surplus : ℝ≥0) (hs : 0 < surplus) :
    ∃ unpaid repaired : WelfareHistory CommunityMember,
      CommunityRecoveryIndicators unpaid observedCare surplus ∧
      CommunityRecoveryIndicators repaired observedCare surplus ∧
      unpaid.loss injuredAnimal = 1 ∧ repaired.loss injuredAnimal = 1 ∧
      ¬ IndividualRedress unpaid injuredAnimal ∧ SubsequentRestoration repaired injuredAnimal := by
  have budget : (1 : ℝ≥0) ≤ 2 + surplus := (by norm_num : (1 : ℝ≥0) ≤ 2).trans le_self_add
  have care : ObserverMoralGrowth observedCare caregiver animalGuild := by
    simp [ObserverMoralGrowth, observedCare, animalGuild]
  refine ⟨recoveryAllocation surplus 0 zero_le, recoveryAllocation surplus 1 budget,
    (recovery_indicators_of_allocation hs zero_le_one zero_le _).2 care,
    (recovery_indicators_of_allocation hs le_rfl budget _).2 care, ?_⟩
  norm_num [recoveryAllocation, IndividualRedress, WelfareHistory.loss, SubsequentRestoration]

end CommunityMember
end Population

section Evidence

/-- A common observation space for forecasts made before the injury. Review time,
recipient, good, and severity threshold must be shared by the competing forecasts. -/
inductive SufferingOutcome
  | belowThreshold | redressedHorror | uncompensatedHorror
  deriving DecidableEq

/-- Severity of a historical decline against the measured earlier level. -/
def HorrificInjury (h : WelfareHistory S) (s : S) (threshold : ℝ) : Prop :=
  0 < threshold ∧ threshold ≤ h.loss s

theorem horrific_privation_requires_capacity {p : GoodProfile S K} (hg : GroundedNorms p)
    {s : S} {k : K} {earlier later : S → ℝ} {threshold : ℝ}
    (aligned : earlier s = p.due s k)
    (severe : HorrificInjury (p.followUp k earlier later) s threshold) :
    PrimaryGood p s k ∧ threshold ≤ p.capacity s k := by
  have loss := severe.2
  rw [← privation_damage_eq_acute_loss _ _ _ _ _ aligned] at loss
  exact ⟨privation_requires_primaryGood hg ((damage_pos_iff_privation ..).1 (severe.1.trans_le loss)),
    loss.trans (damage_le_capacity hg s k)⟩

/-- Classification is partial when a scheduled reading is missing. Each observed
result uses the same bearer, timing, exposure and threshold as the forecast. -/
def classifyAtReview (p : ObservationProtocol S) (trace : DistressTrace S) : Option SufferingOutcome :=
  (trace.observedWelfare p).map fun h =>
    if p.threshold ≤ h.loss () then
      if h.baseline () ≤ h.review () then .redressedHorror else .uncompensatedHorror
    else .belowThreshold

theorem missed_horizon_precludes_classification (p : ObservationProtocol S) (trace : DistressTrace S)
    (missing : trace.duration p.key p.horizon = 0) : classifyAtReview p trace = none := by
  simp [classifyAtReview, missed_review_is_unobserved trace p p.at_horizon missing]

/-- This criterion is in raw measured burdens, including the earlier reading.
It entails positive aversive intensity in the acute and review windows. -/
theorem classified_uncompensated_iff (p : ObservationProtocol S) (trace : DistressTrace S) :
    classifyAtReview p trace = some .uncompensatedHorror ↔
      trace.Covered p ∧
      p.threshold ≤ (trace.burden p.acute p.key : ℝ) - trace.burden p.baseline p.key ∧
      trace.burden p.baseline p.key < trace.burden p.review p.key := by
  classical
  by_cases covered : trace.Covered p
  · simp [classifyAtReview, DistressTrace.observedWelfare, covered, DistressTrace.welfare,
      WelfareHistory.loss, le_max_iff, p.threshold_pos.not_ge, apply_ite]
    split_ifs <;> simp_all <;> linarith
  · simp [classifyAtReview, DistressTrace.observedWelfare, covered]

/-- A fully observed acute window with zero felt burden cannot cross a positive
severity threshold, whatever the recipient's functional allocation. -/
theorem painless_acute_window_is_below_threshold (p : ObservationProtocol S) (trace : DistressTrace S)
    (covered : trace.Covered p) (painless : trace.burden p.acute p.key = 0) :
    classifyAtReview p trace = some .belowThreshold := by
  have tooSmall := (neg_nonpos.mpr (trace.burden p.baseline p.key).coe_nonneg).trans_lt p.threshold_pos
  simp [classifyAtReview, DistressTrace.observedWelfare, covered, WelfareHistory.loss,
    DistressTrace.welfare, painless, le_max_iff, p.threshold_pos.not_ge, tooSmall.not_ge]

theorem uncompensated_requires_felt_distress {p : ObservationProtocol S} {trace : DistressTrace S}
    (outcome : classifyAtReview p trace = some .uncompensatedHorror) :
    (∃ t ∈ p.acute, 0 < trace.duration p.key t ∧ 0 < trace.intensity p.key t) ∧
    ∃ t ∈ p.review, 0 < trace.duration p.key t ∧ 0 < trace.intensity p.key t := by
  obtain ⟨_, severe, ongoing⟩ := (classified_uncompensated_iff ..).1 outcome
  have injury := sub_pos.mp (p.threshold_pos.trans_le severe)
  exact ⟨(distress_burden_pos_iff ..).1 (by exact_mod_cast
    (trace.burden p.baseline p.key).coe_nonneg.trans_lt injury),
    (distress_burden_pos_iff ..).1 (zero_le.trans_lt ongoing)⟩

/-- Forecasts are conditional on complete observation under the indexed protocol.
Incidence and conditional redress determine the three masses by the chain rule. -/
structure SufferingForecast {Key : Type*} (protocol : ObservationProtocol Key) where
  incidence : Set.Icc (0 : ℝ) 1
  redressGivenHorror : Set.Icc (0 : ℝ) 1

variable {p : ObservationProtocol S}

def SufferingForecast.mass (f : SufferingForecast p) : SufferingOutcome → ℝ
  | .belowThreshold => 1 - f.incidence
  | .redressedHorror => f.incidence * (f.redressGivenHorror : ℝ)
  | .uncompensatedHorror => f.incidence * (1 - f.redressGivenHorror)

theorem SufferingForecast.mass_nonneg (f : SufferingForecast p) (outcome : SufferingOutcome) :
    0 ≤ f.mass outcome := by
  cases outcome with
  | belowThreshold => exact sub_nonneg.mpr f.incidence.property.2
  | redressedHorror => exact mul_nonneg f.incidence.property.1 f.redressGivenHorror.property.1
  | uncompensatedHorror =>
    exact mul_nonneg f.incidence.property.1 (sub_nonneg.mpr f.redressGivenHorror.property.2)

theorem SufferingForecast.mass_total (f : SufferingForecast p) :
    f.mass .belowThreshold + f.mass .redressedHorror + f.mass .uncompensatedHorror = 1 := by
  unfold SufferingForecast.mass
  ring

/-- Extend the finite ratio to its three support boundaries using the shared
evidence type. Only the positive-support branch forms a real quotient. -/
def supportOdds (left right : ℝ) (hl : 0 ≤ left) (_hr : 0 ≤ right) : EvidenceFactor :=
  if l : 0 < left then
    if r : 0 < right then .positive ⟨BayesFactor left right hl r, div_pos l r⟩ else .leftOnly
  else if 0 < right then .rightOnly else .impossible

def bayesFactor (design rival : SufferingForecast p) (e : SufferingOutcome) : EvidenceFactor :=
  supportOdds (design.mass e) (rival.mass e) (design.mass_nonneg e) (rival.mass_nonneg e)

def priorOdds (prior : unitInterval) : EvidenceFactor :=
  supportOdds prior (1 - prior) prior.property.1 (sub_nonneg.mpr prior.property.2)

/-- Prior-weighted joint masses decide support, including at the two prior endpoints. -/
def posteriorOdds (prior : unitInterval) (design rival : SufferingForecast p) (e : SufferingOutcome) :
    EvidenceFactor :=
  supportOdds (prior * design.mass e) ((1 - prior) * rival.mass e)
    (mul_nonneg prior.property.1 (design.mass_nonneg e))
    (mul_nonneg (sub_nonneg.mpr prior.property.2) (rival.mass_nonneg e))

def finiteBayesFactor (design rival : SufferingForecast p) (e : SufferingOutcome)
    (hr : 0 < rival.mass e) : ℝ :=
  BayesFactor (design.mass e) (rival.mass e) (design.mass_nonneg e) hr

def finitePriorOdds (prior : unitInterval) (hp : (prior : ℝ) < 1) : ℝ :=
  BayesFactor prior (1 - prior) prior.property.1 (sub_pos.mpr hp)

/-- The support-based posterior agrees with the shared Bayesian update when both
joint masses are positive. This identifies the value inside the positive constructor. -/
theorem posteriorOdds_factorization (prior : unitInterval) {design rival : SufferingForecast p}
    {e : SufferingOutcome} (hp : 0 < (prior : ℝ)) (hq : (prior : ℝ) < 1)
    (hd : 0 < design.mass e) (hr : 0 < rival.mass e) :
    let odds := finitePriorOdds prior hq
    let factor := finiteBayesFactor design rival e hr
    ∃ u : PositiveOdds, posteriorOdds prior design rival e = .positive u ∧
      u.val = PosteriorOdds odds [factor] := by
  have left := mul_pos hp hd
  have right := mul_pos (sub_pos.mpr hq) hr
  refine ⟨⟨_, div_pos left right⟩, ?_, ?_⟩
  · simp [posteriorOdds, supportOdds, left, right, BayesFactor]
  · simp [PosteriorOdds, finitePriorOdds, finiteBayesFactor, BayesFactor, div_mul_div_comm]

theorem log_odds_increment (prior : unitInterval) {design rival : SufferingForecast p}
    {e : SufferingOutcome} (hp : 0 < (prior : ℝ)) (hq : (prior : ℝ) < 1)
    (hd : 0 < design.mass e) (hr : 0 < rival.mass e) :
    ∃ u : PositiveOdds, posteriorOdds prior design rival e = .positive u ∧
      Real.log u.val - Real.log (finitePriorOdds prior hq) =
        Real.log (design.mass e) - Real.log (rival.mass e) := by
  obtain ⟨u, hu, update⟩ := posteriorOdds_factorization prior hp hq hd hr
  have odds : 0 < finitePriorOdds prior hq := div_pos hp (sub_pos.mpr hq)
  have factor : 0 < finiteBayesFactor design rival e hr := div_pos hd hr
  refine ⟨u, hu, ?_⟩
  rw [update, log_posteriorOdds odds (List.forall_mem_singleton.mpr factor)]
  simpa [LLR, finiteBayesFactor] using (llr_bayesFactor hd hr)

theorem bayesFactor_lt_one_iff {design rival : SufferingForecast p} {e : SufferingOutcome}
    (hr : 0 < rival.mass e) : finiteBayesFactor design rival e hr < 1 ↔ design.mass e < rival.mass e := by
  simp [finiteBayesFactor, BayesFactor, div_lt_iff₀ hr]

/-- A lower or equal incidence and a strictly higher conditional chance of reaching
the sufferer predict strictly fewer unanswered horrors. -/
theorem uncompensated_mass_lt_of_better_redress {design rival : SufferingForecast p}
    (occurs : 0 < (design.incidence : ℝ)) (incidence : design.incidence ≤ rival.incidence)
    (redress : rival.redressGivenHorror < design.redressGivenHorror) :
    design.mass .uncompensatedHorror < rival.mass .uncompensatedHorror := by
  change (rival.redressGivenHorror : ℝ) < design.redressGivenHorror at redress
  calc
    _ < (design.incidence : ℝ) * (1 - rival.redressGivenHorror) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_left redress 1) occurs
    _ ≤ _ := mul_le_mul_of_nonneg_right (show (design.incidence : ℝ) ≤ rival.incidence from incidence)
      (sub_nonneg.mpr rival.redressGivenHorror.property.2)

/-- A measured, unanswered rise in distress is compatible with the first forecast
and lowers every interior prior when the incidence and redress comparisons hold. -/
theorem honestEvidentialCost {design rival : SufferingForecast p} {trace : DistressTrace S}
    (observed : trace.Covered p)
    (severe : p.threshold ≤ (trace.burden p.acute p.key : ℝ) - trace.burden p.baseline p.key)
    (unpaid : trace.burden p.baseline p.key < trace.burden p.review p.key)
    (occurs : 0 < (design.incidence : ℝ)) (canRemain : (design.redressGivenHorror : ℝ) < 1)
    (incidence : design.incidence ≤ rival.incidence)
    (redress : rival.redressGivenHorror < design.redressGivenHorror)
    (prior : unitInterval) (hp : 0 < (prior : ℝ)) (hq : (prior : ℝ) < 1) :
    let e := SufferingOutcome.uncompensatedHorror
    classifyAtReview p trace = some e ∧ 0 < design.mass e ∧
      ∃ f u : PositiveOdds, bayesFactor design rival e = .positive f ∧
        posteriorOdds prior design rival e = .positive u ∧ f.val < 1 ∧ LLR f < 0 ∧
        u.val < finitePriorOdds prior hq := by
  dsimp only
  have hd : 0 < design.mass .uncompensatedHorror := mul_pos occurs (sub_pos.mpr canRemain)
  have hlt := uncompensated_mass_lt_of_better_redress occurs incidence redress
  have hr := hd.trans hlt
  obtain ⟨u, hu, update⟩ := posteriorOdds_factorization prior hp hq hd hr
  let f : PositiveOdds := ⟨finiteBayesFactor design rival _ hr, div_pos hd hr⟩
  have cost : f.val < 1 := (bayesFactor_lt_one_iff hr).2 hlt
  refine ⟨(classified_uncompensated_iff ..).2 ⟨observed, severe, unpaid⟩, hd, f, u, ?_, hu,
    cost, Real.log_neg f.property cost, ?_⟩
  · simp [bayesFactor, supportOdds, hd, hr, f, finiteBayesFactor]
  · rw [update]
    simpa [PosteriorOdds, f] using mul_lt_mul_of_pos_left cost
      (show 0 < finitePriorOdds prior hq from div_pos hp (sub_pos.mpr hq))

/-- At a dogmatic prior a supported observation retains certainty. An observation
excluded by the only live hypothesis has no posterior. -/
theorem certain_prior_boundary (design rival : SufferingForecast p) (e : SufferingOutcome) :
    priorOdds 1 = .leftOnly ∧
    (0 < design.mass e → posteriorOdds 1 design rival e = .leftOnly) ∧
    (design.mass e = 0 → posteriorOdds 1 design rival e = .impossible) := by
  simp [priorOdds, posteriorOdds, supportOdds]
  intro h
  simp [h]

theorem decisive_and_impossible_forecasts (p : ObservationProtocol S) :
    let certain : SufferingForecast p := ⟨1, 0⟩
    let absent : SufferingForecast p := ⟨0, 0⟩
    let prior : unitInterval := ⟨1/2, by norm_num⟩
    let e := SufferingOutcome.uncompensatedHorror
    bayesFactor certain absent e = .leftOnly ∧ posteriorOdds prior certain absent e = .leftOnly ∧
      bayesFactor absent absent e = .impossible ∧ posteriorOdds prior absent absent e = .impossible ∧
      bayesFactor absent certain e = .rightOnly ∧ posteriorOdds prior absent certain e = .rightOnly := by
  norm_num [bayesFactor, posteriorOdds, supportOdds, SufferingForecast.mass]

/-- In these forecasts an observed animal's acute and persistent aversive intensity
halves the odds from four to two. Both models assign positive mass to this observation. -/
theorem compatible_horror_halves_odds :
    let p := CommunityMember.animalProtocol
    let design : SufferingForecast p := ⟨⟨1/2, by norm_num⟩, ⟨3/4, by norm_num⟩⟩
    let rival : SufferingForecast p := ⟨⟨1/2, by norm_num⟩, ⟨1/2, by norm_num⟩⟩
    let prior : unitInterval := ⟨4/5, by norm_num⟩
    let e := SufferingOutcome.uncompensatedHorror
    classifyAtReview p (CommunityMember.animalTrace 1) = some e ∧
      design.mass e = 1/8 ∧ rival.mass e = 1/4 ∧
      bayesFactor design rival e = .positive ⟨1/2, by norm_num⟩ ∧
      priorOdds prior = .positive ⟨4, by norm_num⟩ ∧
      posteriorOdds prior design rival e = .positive ⟨2, by norm_num⟩ := by
  refine ⟨(classified_uncompensated_iff ..).2 ⟨CommunityMember.animal_observed 1, ?_, ?_⟩, ?_⟩
  · norm_num [CommunityMember.animalProtocol, ObservationProtocol.threeReadings,
      CommunityMember.animalTrace, DistressTrace.burden]
  · norm_num [CommunityMember.animalProtocol, ObservationProtocol.threeReadings,
      CommunityMember.animalTrace, DistressTrace.burden]
  · norm_num [SufferingForecast.mass, bayesFactor, priorOdds, posteriorOdds, supportOdds, BayesFactor,
      Subtype.ext_iff]

/-- Changing incidence can make better conditional redress neutral or favorable. -/
theorem better_redress_allows_neutral_and_favorable_evidence (p : ObservationProtocol S) :
    let design : SufferingForecast p := ⟨⟨1/2, by norm_num⟩, ⟨1/2, by norm_num⟩⟩
    let neutral : SufferingForecast p := ⟨⟨1/3, by norm_num⟩, ⟨1/4, by norm_num⟩⟩
    let favorable : SufferingForecast p := ⟨⟨1/4, by norm_num⟩, ⟨1/4, by norm_num⟩⟩
    neutral.redressGivenHorror < design.redressGivenHorror ∧
      favorable.redressGivenHorror < design.redressGivenHorror ∧
      bayesFactor design neutral .uncompensatedHorror = .positive ⟨1, by norm_num⟩ ∧
      bayesFactor design favorable .uncompensatedHorror = .positive ⟨4/3, by norm_num⟩ := by
  norm_num [bayesFactor, supportOdds, BayesFactor, SufferingForecast.mass, Subtype.mk_lt_mk,
    Subtype.ext_iff]

theorem guaranteed_redress_excludes_uncompensated {design rival : SufferingForecast p}
    (guarantee : (design.redressGivenHorror : ℝ) = 1) (hr : 0 < rival.mass .uncompensatedHorror) :
    design.mass .uncompensatedHorror = 0 ∧
      bayesFactor design rival .uncompensatedHorror = .rightOnly ∧
      finiteBayesFactor design rival .uncompensatedHorror hr = 0 := by
  have excluded : design.mass .uncompensatedHorror = 0 := by simp [SufferingForecast.mass, guarantee]
  simp [bayesFactor, supportOdds, finiteBayesFactor, BayesFactor, excluded, hr]

end Evidence
end
end DDF.Reality.GoodPrivationAndSuffering
