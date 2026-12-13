import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Relational and epistemic rupture

Each coordinate measures an outstanding shortfall on its own scale. The source
coordinate tracks trust expressed in truthful acknowledgment. The inner coordinate
tracks agreement between avowed commitments and operative desires. The interpersonal
coordinate tracks fidelity to others, including their freedom to refuse. The material
coordinate tracks care for the resources on which others and their environment depend.

The model posits four local dependencies. Coercion gives a reason to hide or shift
blame. Concealment compromises inner honesty. Divided commitments allow resources
to serve conflicting ends. Control of those resources can in turn constrain another
person's choices. A gain converts units across one such dependency. These are modeling
assumptions, and the results specify which conclusions require each gain to be positive.

A balance is a simultaneous assessment of direct and relayed shortfalls from one
incident. A repair is credited where the outstanding shortfall is actually reduced.
-/

namespace DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture

noncomputable section

open scoped NNReal
open DDF.Reality.GoodPrivationAndSuffering (GoodProfile GroundedNorms Privation damage
  damage_pos_iff_privation)
open DDF.Reality.JusticeRedressAndFinality (VictimLoss Verdict Redress EffectiveRedress
  RedressCondition deniedCare effective_redress_possible)
open DDF.Reality.TruthEncounterAndEpistemicLight (truth_recoverable_iff_constant_on_fibers)
open DDF.Foundations.AgencyChoiceAndIncentives (FloorOn floorOn_univ)

inductive Axis where
  | sourceTrust | innerIntegrity | interpersonalFidelity | stewardship
  deriving DecidableEq, Repr

instance : Fintype Axis where
  elems := {.sourceTrust, .innerIntegrity, .interpersonalFidelity, .stewardship}
  complete i := by cases i <;> simp

abbrev Ecology := Axis → ℝ

/-- The incoming edge is indexed by the coordinate that receives its effect. -/
def Axis.previous : Axis → Axis
  | .sourceTrust => .interpersonalFidelity
  | .innerIntegrity => .sourceTrust
  | .interpersonalFidelity => .stewardship
  | .stewardship => .innerIntegrity

def relay (gain x : Ecology) (i : Axis) : ℝ :=
  gain i * x i.previous

def loopGain (gain : Ecology) : ℝ :=
  gain .sourceTrust * gain .innerIntegrity * gain .stewardship * gain .interpersonalFidelity

/-- One trip around the cycle returns to the same axis, with a common multiplier
even when the units and the four individual gains differ. -/
theorem four_relays (gain x : Ecology) (i : Axis) :
    relay gain (relay gain (relay gain (relay gain x))) i = loopGain gain * x i := by
  cases i <;> simp only [relay, Axis.previous, loopGain] <;> ring

/-- These four terms account for every path before its first repeated vertex. -/
def firstPass (gain seed : Ecology) (i : Axis) : ℝ :=
  seed i + relay gain seed i + relay gain (relay gain seed) i +
    relay gain (relay gain (relay gain seed)) i

private theorem firstPass_balance (gain seed : Ecology) (i : Axis) :
    firstPass gain seed i + loopGain gain * seed i =
      seed i + relay gain (firstPass gain seed) i := by
  rw [← four_relays]
  unfold firstPass relay
  ring

/-- A seed is direct damage. Each balance equation adds only the incoming local effect. -/
def Balanced (gain seed x : Ecology) : Prop :=
  ∀ i, x i = seed i + relay gain x i

/-- The return term is evaluated on the unknown balance itself. This identity works
even at unit gain, where division to solve the system would lose information. -/
theorem balance_after_one_circuit {gain seed x : Ecology} (h : Balanced gain seed x) (i : Axis) :
    x i = firstPass gain seed i + loopGain gain * x i := by
  rw [← four_relays]
  unfold firstPass relay
  unfold Balanced relay at h
  linear_combination h i + gain i * h i.previous +
    (gain i * gain i.previous) * h i.previous.previous +
    (gain i * gain i.previous * gain i.previous.previous) * h i.previous.previous.previous

/-- The unique signed response is defined only for a regular circuit. The default
proof also accepts the stability field of a caller's circuit record. -/
def response (gain seed : Ecology)
    (regular : loopGain gain ≠ 1 := by
      first
      | assumption
      | apply ne_of_lt
        first | assumption | exact? -star) : Ecology :=
  let denominator := Units.mk0 (1 - loopGain gain) (sub_ne_zero.mpr regular.symm)
  fun i => firstPass gain seed i / (denominator : ℝ)

/-- Existence and uniqueness follow from the four local equations. The algebra also
applies above unit gain, although a signed solution can then have negative entries. -/
theorem balanced_iff_response {gain seed x : Ecology} (regular : loopGain gain ≠ 1) :
    Balanced gain seed x ↔ x = response gain seed regular := by
  have den : (1 : ℝ) - loopGain gain ≠ 0 := sub_ne_zero.mpr (Ne.symm regular)
  constructor
  · intro h
    funext i
    apply (eq_div_iff den).2
    linear_combination balance_after_one_circuit h i
  · rintro rfl i
    change firstPass gain seed i / (1 - loopGain gain) =
      seed i + gain i * (firstPass gain seed i.previous / (1 - loopGain gain))
    field_simp [den]
    have circuit := firstPass_balance gain seed i
    unfold relay at circuit
    linear_combination circuit

/-- Direct action at a single coordinate. The intensity is measured at its origin. -/
def pulse (origin : Axis) (amount : ℝ) (i : Axis) : ℝ :=
  if i = origin then amount else 0

theorem firstPass_pulse_origin (gain : Ecology) (origin : Axis) (amount : ℝ) :
    firstPass gain (pulse origin amount) origin = amount := by
  cases origin <;> simp [firstPass, relay, Axis.previous, pulse]

theorem firstPass_pulse_pos {gain : Ecology} (linked : ∀ i, 0 < gain i)
    (origin : Axis) {amount : ℝ} (positive : 0 < amount) (i : Axis) :
    0 < firstPass gain (pulse origin amount) i := by
  have hs := linked .sourceTrust
  have hi := linked .innerIntegrity
  have hf := linked .interpersonalFidelity
  have hm := linked .stewardship
  cases origin <;> cases i <;> simp [firstPass, relay, Axis.previous, pulse] <;> positivity

/-- At unit loop gain the circuit identity forces a localized input to vanish
at its origin. Every nonzero pulse is therefore inconsistent, for any signs
of the four gains or of the proposed balance. -/
theorem no_balance_at_unit_gain {gain : Ecology} (critical : loopGain gain = 1)
    (origin : Axis) {amount : ℝ} (nonzero : amount ≠ 0) :
    ¬ ∃ x, Balanced gain (pulse origin amount) x := by
  rintro ⟨x, balanced⟩
  have circuit := balance_after_one_circuit balanced origin
  rw [critical, one_mul, firstPass_pulse_origin] at circuit
  exact nonzero (by linarith)

theorem response_pulse_pos {gain : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (origin : Axis) {amount : ℝ} (positive : 0 < amount)
    (i : Axis) : 0 < response gain (pulse origin amount) stable.ne i :=
  div_pos (firstPass_pulse_pos linked origin positive i) (sub_pos.mpr stable)

/-- A positive localized input has a nonnegative simultaneous balance exactly below
unit loop gain. This excludes the singular case without a limiting argument. -/
theorem nonnegative_balance_iff_subcritical {gain : Ecology} (linked : ∀ i, 0 < gain i)
    (origin : Axis) {amount : ℝ} (positive : 0 < amount) :
    (∃ x, Balanced gain (pulse origin amount) x ∧ FloorOn Finset.univ 0 x) ↔
      loopGain gain < 1 := by
  constructor
  · rintro ⟨x, hx, floor⟩
    have h := balance_after_one_circuit hx origin
    have hp := firstPass_pulse_pos linked origin positive origin
    have hn := (floorOn_univ.mp floor) origin
    by_contra! high
    nlinarith [mul_nonneg (sub_nonneg.mpr high) hn]
  · intro stable
    exact ⟨response gain (pulse origin amount) stable.ne, (balanced_iff_response stable.ne).2 rfl,
      floorOn_univ.mpr fun i => (response_pulse_pos linked stable origin positive i).le⟩

/-- Superposition compares two simultaneous balances against an arbitrary prior
burden. A fresh local input has a strictly positive marginal effect everywhere. -/
theorem localized_rupture_strictly_increases_every_axis {gain seed before after : Ecology}
    (linked : ∀ i, 0 < gain i) (stable : loopGain gain < 1) (origin : Axis)
    {amount : ℝ} (positive : 0 < amount) (prior : Balanced gain seed before)
    (next : Balanced gain (seed + pulse origin amount) after) (i : Axis) :
    after i - before i = response gain (pulse origin amount) stable.ne i ∧ before i < after i := by
  have delta : Balanced gain (pulse origin amount) (after - before) := by
    intro j
    have ha := next j
    have hb := prior j
    simp only [Pi.add_apply, Pi.sub_apply, relay] at ha hb ⊢
    linear_combination ha - hb
  have eq := congrFun ((balanced_iff_response stable.ne).1 delta) i
  change after i - before i = _ at eq
  exact ⟨eq, sub_pos.mp (eq.symm ▸ response_pulse_pos linked stable origin positive i)⟩

inductive Rupture where
  | deceit | coercion | selfAbsolutizingPride
  deriving DecidableEq, Repr

/-- Deceit begins with divided inner commitments, coercion with violated fidelity,
and self-absolutizing pride with refusal of accountability to the source. -/
def Rupture.origin : Rupture → Axis
  | .deceit => .innerIntegrity
  | .coercion => .interpersonalFidelity
  | .selfAbsolutizingPride => .sourceTrust

/-- The assessment of a linked, subcritical rupture carries its balance equations
and a proof that each reading is strictly positive. -/
def ruptureAssessment {gain : Ecology} (linked : ∀ i, 0 < gain i) (stable : loopGain gain < 1)
    (r : Rupture) {amount : ℝ} (positive : 0 < amount) :
    {x : Ecology // Balanced gain (pulse r.origin amount) x ∧ ∀ i, 0 < x i} :=
  ⟨response gain (pulse r.origin amount) stable.ne, (balanced_iff_response stable.ne).2 rfl,
    response_pulse_pos linked stable r.origin positive⟩

/-- One assessment witnesses all four positive readings for each named initiating act. -/
theorem rupture_has_unique_positive_balance {gain : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (r : Rupture) {amount : ℝ} (positive : 0 < amount) :
    ∃! x, Balanced gain (pulse r.origin amount) x ∧ ∀ i, 0 < x i := by
  let assessed := ruptureAssessment linked stable r positive
  exact ⟨assessed.val, assessed.property, fun _ h => (balanced_iff_response stable.ne).1 h.1⟩

/-! ## Repair measured at the affected coordinate -/

def Whole (x : Ecology) : Prop := ∀ i, x i = 0

def Active (x : Ecology) : Prop := ∃ i, 0 < x i

/-- Effort is credited in the units of its recipient axis. Excess credit on one
axis cannot erase an outstanding shortfall on another. -/
def residual (x effort : Ecology) (i : Axis) : ℝ := max 0 (x i - effort i)

def onAxes (s : Finset Axis) (x : Ecology) (i : Axis) : ℝ :=
  if i ∈ s then x i else 0

theorem repair_criteria (x effort : Ecology) :
    (Whole (residual x effort) ↔ ∀ i, x i ≤ effort i) ∧
      (Active (residual x effort) ↔ ∃ i, effort i < x i) := by
  constructor
  · constructor
    · intro h i
      have le := le_max_right 0 (x i - effort i)
      exact sub_nonpos.mp (le.trans (h i).le)
    · exact fun h i => max_eq_left (sub_nonpos.mpr (h i))
  · simp [Active, residual, lt_max_iff, sub_pos]

/-- Even arbitrarily large efforts on the chosen axes suffice only if every
omitted axis was already clear. Conversely, covering every shortfall suffices. -/
theorem supported_repair_iff (x : Ecology) (s : Finset Axis) :
    (∃ effort, (∀ i ∉ s, effort i = 0) ∧ Whole (residual x effort)) ↔
      ∀ i ∉ s, x i ≤ 0 := by
  constructor
  · rintro ⟨effort, supp, healed⟩ i hi
    simpa [supp i hi] using (repair_criteria x effort).1.mp healed i
  · intro clear
    refine ⟨onAxes s x, fun i hi => by simp [onAxes, hi], (repair_criteria ..).1.mpr ?_⟩
    intro i
    by_cases hi : i ∈ s <;> simp [onAxes, hi, clear]

/-- For a propagated rupture the least possible support of a successful repair
is the full set of axes. This tests every partial intervention, including triples. -/
theorem rupture_requires_all_four {gain : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (r : Rupture) {amount : ℝ} (positive : 0 < amount)
    (s : Finset Axis) :
    (∃ effort, (∀ i ∉ s, effort i = 0) ∧
      Whole (residual (response gain (pulse r.origin amount) stable.ne) effort)) ↔
      s = Finset.univ := by
  rw [supported_repair_iff]
  constructor
  · intro clear
    apply Finset.eq_univ_of_forall
    intro i
    by_contra missing
    exact (not_lt_of_ge (clear i missing)) (response_pulse_pos linked stable _ positive i)
  · rintro rfl
    simp

/-- An action occurrence can deliver credit to several recipients. Its identity
is the index in the finite plan, and its effect records the credit on each axis. -/
def actionCredit {Action : Type*} (effect : Action → Ecology) (plan : Finset Action) : Ecology :=
  fun i => ∑ a ∈ plan, effect a i

def creditedAxes (credit : Ecology) : Finset Axis := Finset.univ.filter fun i => 0 < credit i

/-- A cleared positive shortfall has at least one contributing action, even if
some other actions in the plan had adverse effects on the same axis. -/
theorem repair_covers_positive_axes {Action : Type*} {effect : Action → Ecology}
    {plan : Finset Action} {x : Ecology} (healed : Whole (residual x (actionCredit effect plan))) :
    creditedAxes x ⊆ plan.biUnion (fun a => creditedAxes (effect a)) := by
  intro i hi
  have shortfall := (Finset.mem_filter.mp hi).2
  have covered := (repair_criteria ..).1.mp healed i
  by_contra absent
  have noCredit (a) (ha : a ∈ plan) : effect a i ≤ 0 := by
    apply le_of_not_gt
    intro contributes
    exact absent (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      contributes⟩⟩)
  exact shortfall.not_ge (covered.trans (Finset.sum_nonpos noCredit))

/-- If each selected action gives positive credit to at most `width` axes, its
plan can cover at most that many axes per action. Width one requires four
distinct actions for a propagated rupture. -/
theorem rupture_action_count_bound {Action : Type*} {effect : Action → Ecology}
    {plan : Finset Action} {width : ℕ} (bounded : ∀ a ∈ plan, (creditedAxes (effect a)).card ≤ width)
    {gain x : Ecology} (linked : ∀ i, 0 < gain i) (stable : loopGain gain < 1)
    (r : Rupture) {amount : ℝ} (positive : 0 < amount)
    (balance : Balanced gain (pulse r.origin amount) x)
    (healed : Whole (residual x (actionCredit effect plan))) : 4 ≤ plan.card * width := by
  have allAxes : creditedAxes x = Finset.univ := by
    rw [(balanced_iff_response stable.ne).1 balance]
    exact Finset.eq_univ_of_forall fun i => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, response_pulse_pos linked stable _ positive i⟩
  calc
    4 = (creditedAxes x).card := by rw [allAxes]; decide
    _ ≤ _ := Finset.card_le_card (repair_covers_positive_axes healed)
    _ ≤ plan.card * width := Finset.card_biUnion_le_card_mul _ _ _ bounded

/-- One unrestricted action can clear the entire state using nonnegative credits. -/
theorem one_joint_action_repairs (x : Ecology) :
    ∃ effect : Unit → Ecology, (∀ a i, 0 ≤ effect a i) ∧
      Whole (residual x (actionCredit effect {()})) := by
  refine ⟨fun _ i => max 0 (x i), fun _ i => le_max_left _ _, ?_⟩
  apply (repair_criteria ..).1.mpr
  simp [actionCredit]

/-- When each axis has a shortfall, one local action per axis attains the
width-one bound. Each action supplies exactly its recipient's shortfall. -/
theorem four_local_actions_attain_bound {x : Ecology} (positive : ∀ i, 0 < x i) :
    let effect := fun a => pulse a (x a)
    (∀ a, creditedAxes (effect a) = {a}) ∧ Whole (residual x (actionCredit effect Finset.univ)) := by
  constructor
  · intro a
    apply Finset.ext
    intro i
    change i ∈ Finset.univ.filter (fun j => 0 < pulse a (x a) j) ↔ i ∈ ({a} : Finset Axis)
    rw [Finset.mem_filter, Finset.mem_singleton]
    by_cases h : i = a
    · simp [pulse, h, positive a]
    · simp [pulse, h]
  · apply (repair_criteria ..).1.mpr
    intro i
    simp [actionCredit, pulse]

/-- With a common accounting unit, the exact least total budget is attained by
paying each coordinate its shortfall. The support condition alone gives no price. -/
theorem sufficient_budget_iff (x : Ecology) (hn : FloorOn Finset.univ 0 x) (budget : ℝ) :
    (∃ effort : Ecology, FloorOn Finset.univ 0 effort ∧ (∑ i, effort i) ≤ budget ∧
      Whole (residual x effort)) ↔ (∑ i, x i) ≤ budget := by
  constructor
  · rintro ⟨effort, _, affordable, healed⟩
    exact (Finset.sum_le_sum fun i _ => (repair_criteria x effort).1.mp healed i).trans affordable
  · intro affordable
    exact ⟨x, hn, affordable, (repair_criteria x x).1.mpr fun _ => le_rfl⟩

private theorem firstPass_monotone {gain : Ecology} (hn : ∀ i, 0 ≤ gain i) :
    Monotone (firstPass gain) := by
  intro x y h i
  unfold firstPass relay
  gcongr <;> first | exact hn _ | exact h _

/-- Suppose outstanding damage is allowed to seed another round of the same
dependencies. Full coverage gives a whole balance. A single unpaid shortfall
then reactivates even the coordinates that the intervention had cleared. -/
theorem balance_after_repair {gain x effort after : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (next : Balanced gain (residual x effort) after) :
    ((∀ i, x i ≤ effort i) ∧ Whole after) ∨
      ((∃ i, effort i < x i) ∧ ∀ i, 0 < after i) := by
  by_cases covers : ∀ i, x i ≤ effort i
  · refine Or.inl ⟨covers, ?_⟩
    have cleared : residual x effort = 0 := funext ((repair_criteria x effort).1.mpr covers)
    have zeroBalance : Balanced gain (residual x effort) 0 := by
      rw [cleared]
      intro i
      simp [relay]
    have eq := ((balanced_iff_response stable.ne).1 next).trans
      ((balanced_iff_response stable.ne).1 zeroBalance).symm
    exact fun i => congrFun eq i
  · push Not at covers
    refine Or.inr ⟨covers, ?_⟩
    obtain ⟨j, hj⟩ := (repair_criteria x effort).2.mpr covers
    have lower : pulse j (residual x effort j) ≤ residual x effort := by
      intro k
      by_cases hk : k = j
      · simp [pulse, hk]
      · simp [pulse, hk, residual]
    rw [(balanced_iff_response stable.ne).1 next]
    intro i
    apply div_pos _ (sub_pos.mpr stable)
    exact (firstPass_pulse_pos linked j hj i).trans_le
      (firstPass_monotone (fun k => (linked k).le) lower i)

/-! ## What an assessment or a delivery establishes -/

/-- Compare two independently recorded profiles at the same due levels. When
realization increases, the credited change predicts the observed residual
damage, including when the new realization exceeds what was due. -/
theorem residual_eq_observed_damage {Subject : Type*} (before after : GoodProfile Subject Axis)
    (s : Subject) (sameDue : after.due s = before.due s)
    (improved : ∀ i, before.realized s i ≤ after.realized s i) :
    residual (damage before s) (fun i => (after.realized s i : ℝ) - before.realized s i) =
      damage after s := by
  funext i
  have growth : (before.realized s i : ℝ) ≤ after.realized s i := by exact_mod_cast improved i
  simp only [residual, damage, sameDue, max_def]
  split_ifs <;> linarith

/-- Convert shortfalls to a due-good profile at a fixed capacity. The bounds
express that each purported loss fits the actual good due at that coordinate. -/
def goodProfile (capacity : Axis → ℝ≥0) (x : Ecology) (hn : ∀ i, 0 ≤ x i)
    (fits : ∀ i, x i ≤ (capacity i : ℝ)) : GoodProfile Unit Axis where
  capacity _ := capacity
  due _ := capacity
  realized _ i := ⟨(capacity i : ℝ) - x i, sub_nonneg.mpr (fits i)⟩
  realized_le_capacity _ i := show (capacity i : ℝ) - x i ≤ capacity i from
    sub_le_self _ (hn i)

/-- Calibration of the constructed profile against its input shortfalls. -/
theorem measured_damage_and_privation (capacity : Axis → ℝ≥0) (x : Ecology)
    (hn : ∀ i, 0 ≤ x i) (fits : ∀ i, x i ≤ (capacity i : ℝ)) :
    let p := goodProfile capacity x hn fits
    GroundedNorms p ∧ ∀ i, damage p () i = x i ∧ (Privation p () i ↔ 0 < x i) := by
  dsimp only
  refine ⟨fun _ _ => le_rfl, fun i => ?_⟩
  have eq : damage (goodProfile capacity x hn fits) () i = x i := by
    change max 0 ((capacity i : ℝ) - ((capacity i : ℝ) - x i)) = x i
    rw [sub_sub_cancel, max_eq_right (hn i)]
  exact ⟨eq, (damage_pos_iff_privation _ _ _).symm.trans (by rw [eq])⟩

/-- If even one coordinate is unobserved, a unit shortfall there and a whole
ecology give exactly the same report. This is about an audit of arbitrary states,
including states reached after repair. -/
theorem wholeness_recoverable_iff_full_audit (s : Finset Axis) :
    (∃ decoded : Set Ecology, {x | Whole x} = (onAxes s) ⁻¹' decoded) ↔ s = Finset.univ := by
  rw [truth_recoverable_iff_constant_on_fibers]
  constructor
  · intro faithful
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have collision : onAxes s 0 = onAxes s (pulse i 1) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [onAxes, hi]
      · simp [onAxes, pulse, hj]
    have whole : Whole (pulse i 1) :=
      (faithful 0 (pulse i 1) collision).1 (show Whole 0 from fun _ => rfl)
    simpa [pulse] using whole i
  · rintro rfl x y same
    have eq : x = y := by
      funext i
      simpa [onAxes] using congrFun same i
    rw [eq]

/-- Prior to any partial repair, an admissible state is either clear or in
balance with one named rupture of positive intensity. -/
def UnrepairedState (gain x : Ecology) : Prop :=
  x = 0 ∨ ∃ (r : Rupture) (amount : ℝ), 0 < amount ∧ Balanced gain (pulse r.origin amount) x

theorem whole_iff_zero_on_axis {gain x : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (state : UnrepairedState gain x) (i : Axis) :
    Whole x ↔ x i = 0 := by
  refine ⟨fun whole => whole i, fun reading => ?_⟩
  rcases state with rfl | ⟨r, amount, positive, balanced⟩
  · exact fun _ => rfl
  · rw [(balanced_iff_response stable.ne).1 balanced] at reading
    exact ((response_pulse_pos linked stable r.origin positive i).ne' reading).elim

/-- Any nonempty choice of readings recovers wholeness on unrepaired states.
An empty report conflates an actual unit rupture with the clear state. -/
theorem wholeness_recoverable_on_unrepaired_iff {gain : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (s : Finset Axis) :
    (∃ decoded : Set Ecology, ∀ x, UnrepairedState gain x →
      (Whole x ↔ onAxes s x ∈ decoded)) ↔ s.Nonempty := by
  constructor
  · rintro ⟨decoded, reads⟩
    by_contra empty
    obtain rfl := Finset.not_nonempty_iff_eq_empty.mp empty
    obtain ⟨x, ⟨balanced, positive⟩, _⟩ :=
      rupture_has_unique_positive_balance linked stable .coercion (show (0 : ℝ) < 1 by norm_num)
    have same : onAxes ∅ x = onAxes ∅ 0 := by ext i; simp [onAxes]
    have accepted := (reads 0 (Or.inl rfl)).mp (fun _ => rfl)
    have whole := (reads x (Or.inr ⟨.coercion, 1, zero_lt_one, balanced⟩)).mpr (same ▸ accepted)
    exact (positive .sourceTrust).ne' (whole .sourceTrust)
  · rintro ⟨i, observed⟩
    refine ⟨{report | report i = 0}, fun x state => ?_⟩
    simpa [onAxes, observed] using whole_iff_zero_on_axis linked stable state i

/-- Restrict an offer to the choices independently available to each person. -/
def restrictChoices {P E G C R : Type*} (r : Redress P E G C R) (feasible : P → Set C) :
    Redress P E G C R :=
  { r with available := fun p => r.available p ∩ feasible p }

theorem effective_redress_with_feasible_choices_iff {P E G C R : Type*} (verdict : Verdict P E)
    (loss : VictimLoss P E G C) (r : Redress P E G C R) (feasible : P → Set C) :
    EffectiveRedress verdict loss (restrictChoices r feasible) ↔
      EffectiveRedress verdict loss r ∧ loss.lostChoice ∈ feasible loss.wrong.victim := by
  have holds (c : RedressCondition) :
      c.Holds verdict loss (restrictChoices r feasible) ↔ c.Holds verdict loss r ∧
        (c = .restoresAgency → loss.lostChoice ∈ feasible loss.wrong.victim) := by
    cases c <;> simp [RedressCondition.Holds, restrictChoices]
  simp [EffectiveRedress, holds, forall_and]

/-- In this incident model positive interpersonal pressure rules out the lost
choice for the victim recorded in this loss. -/
def underPressure {P E G C R : Type*} (x : Ecology) (loss : VictimLoss P E G C)
    (r : Redress P E G C R) : Redress P E G C R :=
  restrictChoices r fun p => {c | ¬ (0 < x .interpersonalFidelity ∧
    p = loss.wrong.victim ∧ c = loss.lostChoice)}

theorem effective_redress_under_pressure_iff {P E G C R : Type*} (x : Ecology)
    (verdict : Verdict P E) (loss : VictimLoss P E G C) (r : Redress P E G C R) :
    EffectiveRedress verdict loss (underPressure x loss r) ↔
      EffectiveRedress verdict loss r ∧ x .interpersonalFidelity ≤ 0 := by
  simp [underPressure, effective_redress_with_feasible_choices_iff]

/-! ## A coercive incident and its possible repairs -/

/-- Each edge transmits half the incoming shortfall. Fifteen direct units enter
at the interpersonal axis. The balance includes feedback from the material axis. -/
def coerciveBurden : Ecology :=
  response (fun _ => 1 / 2) (pulse .interpersonalFidelity 15) (by norm_num [loopGain])

theorem coercive_balance_values :
    Balanced (fun _ => 1 / 2) (pulse .interpersonalFidelity 15) coerciveBurden ∧
    coerciveBurden .sourceTrust = 8 ∧ coerciveBurden .innerIntegrity = 4 ∧
    coerciveBurden .interpersonalFidelity = 16 ∧ coerciveBurden .stewardship = 2 := by
  refine ⟨(balanced_iff_response (by norm_num [loopGain])).2 rfl, ?_⟩
  norm_num [coerciveBurden, response, firstPass, loopGain, relay, Axis.previous, pulse]

/-- Grant each proposal complete success on its own axis. Outward rule compliance
still leaves inner dishonesty, private integration leaves the victim under pressure,
and redistribution leaves coercive power intact. Each residual is strictly positive. -/
theorem three_single_axis_countermodels :
    let remaining := fun i => residual coerciveBurden (onAxes {i} coerciveBurden)
    (remaining .interpersonalFidelity .interpersonalFidelity = 0 ∧
      remaining .interpersonalFidelity .innerIntegrity = 4 ∧ Active (remaining .interpersonalFidelity)) ∧
    (remaining .innerIntegrity .innerIntegrity = 0 ∧ remaining .innerIntegrity .interpersonalFidelity = 16 ∧
      Active (remaining .innerIntegrity)) ∧
    (remaining .stewardship .stewardship = 0 ∧ remaining .stewardship .interpersonalFidelity = 16 ∧
      Active (remaining .stewardship)) := by
  obtain ⟨_, _, hInner, hFidelity, hMaterial⟩ := coercive_balance_values
  dsimp only
  refine ⟨⟨?_, ?_, ⟨.innerIntegrity, ?_⟩⟩, ⟨?_, ?_, ⟨.interpersonalFidelity, ?_⟩⟩,
    ⟨?_, ?_, ⟨.interpersonalFidelity, ?_⟩⟩⟩ <;> norm_num [residual, onAxes, hInner, hFidelity, hMaterial]

/-- The same delivery can satisfy every redress condition after full repair and
fail for its actual victim after either private or material repair alone. -/
theorem victim_redress_countermodel :
    ∃ (v : Verdict Bool Bool) (r : Redress Bool Bool Bool Bool Bool),
      let remaining := fun s => residual coerciveBurden (onAxes s coerciveBurden)
      EffectiveRedress v deniedCare (underPressure (remaining Finset.univ) deniedCare r) ∧
      ¬ EffectiveRedress v deniedCare (underPressure (remaining {.innerIntegrity}) deniedCare r) ∧
      ¬ EffectiveRedress v deniedCare (underPressure (remaining {.stewardship}) deniedCare r) := by
  obtain ⟨schedule, r, _, good⟩ := effective_redress_possible
  refine ⟨schedule.verdict, r, ?_⟩
  obtain ⟨_, _, _, hf, _⟩ := coercive_balance_values
  norm_num [effective_redress_under_pressure_iff, good, residual, onAxes, hf]

/-- Severing the concealment edge yields a stable counterexample to unconditional
spillover. Coercion persists at its origin while all three other readings are zero. -/
theorem broken_edge_blocks_propagation :
    let gain : Ecology := fun i => if i = .sourceTrust then 0 else 1 / 2
    let seed := pulse .interpersonalFidelity 15
    loopGain gain < 1 ∧ Balanced gain seed seed ∧ Active seed ∧
      Whole (residual seed (onAxes {.interpersonalFidelity} seed)) := by
  dsimp only
  refine ⟨by norm_num [loopGain], ?_, ⟨.interpersonalFidelity, by norm_num [pulse]⟩, ?_⟩
  · intro i
    cases i <;> norm_num [relay, Axis.previous, pulse]
  · intro i
    cases i <;> norm_num [residual, onAxes, pulse]

end

namespace CompatibilityCheck

private structure Circuit where
  gain : Ecology
  stable : loopGain gain < 1

private noncomputable def load (c : Circuit) (seed : Ecology) : Ecology := response c.gain seed

private example (c : Circuit) (seed : Ecology) : Balanced c.gain seed (load c seed) :=
  (balanced_iff_response c.stable.ne).2 rfl

private example (c : Circuit) (origin i : Axis) : load c (pulse origin 0) i = 0 := by
  simp [load, response, firstPass, relay, pulse]

private example (c : Circuit) (linked : ∀ i, 0 < c.gain i) (origin i : Axis)
    {amount : ℝ} (positive : 0 < amount) : 0 < load c (pulse origin amount) i :=
  div_pos (firstPass_pulse_pos linked origin positive i) (sub_pos.mpr c.stable)

private example (c : Circuit) (linked : ∀ i, 0 < c.gain i) (r : Rupture)
    {amount : ℝ} (positive : 0 < amount) (s : Finset Axis) :
    (∃ effort, (∀ i ∉ s, effort i = 0) ∧
      Whole (residual (load c (pulse r.origin amount)) effort)) ↔ s = Finset.univ :=
  rupture_requires_all_four linked c.stable r positive s

end CompatibilityCheck

#print axioms no_balance_at_unit_gain
#print axioms ruptureAssessment
#print axioms rupture_action_count_bound
#print axioms one_joint_action_repairs
#print axioms four_local_actions_attain_bound
#print axioms wholeness_recoverable_on_unrepaired_iff
#print axioms residual_eq_observed_damage
#print axioms effective_redress_under_pressure_iff

end DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture
