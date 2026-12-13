import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic

/-!
# Intergenerational vulnerability and personal attribution

Follow one line of caregivers, with one distinct person at each natural-number index.
Risk is a nonnegative stress load measured on a common scale. The environment supplies
a floor at each transition. A positive fraction of parental load can reach the child.
These are assumptions of a deterministic model. Its parameters carry no clinical units.

A finite record identifies who acted and under what conditions. Each recorded
occurrence can add exposure on its author's outgoing edge. Removing one occurrence
holds the founding load, environmental floor and all other exposures fixed.
Protection can also be compared with its absence at every later generation.
-/

namespace DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission

open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Reality.HumanBecomingAndDevelopment
open DDF.Reality.JusticeRedressAndFinality
open Filter
open scoped Topology NNReal

noncomputable section

/-- Edges run from the caregiver to the child along the chosen lineage. -/
def lineage : RankedDAG ℕ where
  edges a b := b = a + 1
  rank := id
  rank_lt a _ edge := edge ▸ Nat.lt_succ_self a

theorem descendant_iff_lt {a d : ℕ} : lineage.Pos a d ↔ a < d := by
  constructor
  · exact lineage.rank_lt_of_path
  · intro h
    induction d, h using Nat.le_induction with
    | base => exact .single rfl
    | succ d _ ih => exact ih.tail rfl

/-- The environmental floor is incurred anew per generation. Retention is strictly
between zero and one, so positive inherited differences decay geometrically. -/
structure Environment where
  retention : ℝ
  baseline : ℝ
  retention_pos : 0 < retention
  retention_lt_one : retention < 1
  baseline_nonneg : 0 ≤ baseline

namespace Environment

variable (p : Environment)

/-- Real affine trajectory, also used by signed algebraic comparisons.
`stressLoad` restricts the founding load and every generation to the physical domain. -/
def risk (x : ℝ) : ℕ → ℝ :=
  scan x fun _ parent => p.retention * parent + p.baseline

/-- The founding load and affine recurrence uniquely characterize the trajectory. -/
theorem risk_eq_iff (x : ℝ) (r : ℕ → ℝ) :
    r = p.risk x ↔ r 0 = x ∧ ∀ g, r (g + 1) = p.retention * r g + p.baseline := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨initial, step⟩
    funext g
    induction g with
    | zero => exact initial
    | succ g ih => rw [step, ih]; rfl

theorem risk_nonneg {x : ℝ} (initial : 0 ≤ x) (g : ℕ) : 0 ≤ p.risk x g := by
  induction g with
  | zero => exact initial
  | succ g ih => exact add_nonneg (mul_nonneg p.retention_pos.le ih) p.baseline_nonneg

theorem risk_add (x : ℝ) (g k : ℕ) :
    p.risk x (g + k) = p.risk (p.risk x g) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change p.retention * p.risk x (g + k) + p.baseline =
      p.retention * p.risk (p.risk x g) k + p.baseline
    rw [ih]

/-- Exact contribution of changing only the initial load, with environment held fixed. -/
theorem risk_difference (x y : ℝ) (k : ℕ) :
    p.risk x k - p.risk y k = p.retention ^ k * (x - y) := by
  induction k with
  | zero => simp [risk, scan]
  | succ k ih =>
    change (p.retention * p.risk x k + p.baseline) -
      (p.retention * p.risk y k + p.baseline) = _
    rw [pow_succ, show p.retention ^ k * p.retention * (x - y) =
      p.retention * (p.retention ^ k * (x - y)) by ring, ← ih]
    ring

/-- Compare two founders in the same environment, including when both lines have a
positive environmental floor. Each finite descendant retains a strict difference. -/
theorem risk_strictMono (k : ℕ) : StrictMono (fun x => p.risk x k) := by
  intro x y h
  exact sub_pos.mp ((p.risk_difference y x k).symm ▸
    mul_pos (pow_pos p.retention_pos k) (sub_pos.mpr h))

/-- The unbuffered steady load includes the environmental input from earlier generations. -/
def equilibrium : ℝ := p.baseline / (1 - p.retention)

theorem equilibrium_unique (z : ℝ) :
    p.retention * z + p.baseline = z ↔ z = p.equilibrium := by
  rw [equilibrium, eq_div_iff (sub_pos.mpr p.retention_lt_one).ne']
  constructor <;> intro h <;> linarith only [h]

theorem risk_closed_form (x : ℝ) (k : ℕ) :
    p.risk x k = p.equilibrium + p.retention ^ k * (x - p.equilibrium) := by
  have stationary (n : ℕ) : p.risk p.equilibrium n = p.equilibrium := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change p.retention * p.risk p.equilibrium n + p.baseline = _
      rw [ih]
      exact (p.equilibrium_unique _).2 rfl
  linarith only [p.risk_difference x p.equilibrium k, stationary k]

theorem risk_tendsto_equilibrium (x : ℝ) : Tendsto (p.risk x) atTop (𝓝 p.equilibrium) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one p.retention_pos.le p.retention_lt_one
  have limit := tendsto_const_nhds (x := p.equilibrium) |>.add (decay.mul_const (x - p.equilibrium))
  rw [funext (p.risk_closed_form x)]
  simpa only [zero_mul, add_zero] using limit

/-- Positive load at any ancestor raises every strict unbuffered descendant above the
environmental floor. This also covers a zero floor and arbitrarily distant descendants. -/
theorem elevated_along_path {x : ℝ} {a d : ℕ} (path : lineage.Pos a d)
    (burden : 0 < p.risk x a) : p.baseline < p.risk x d := by
  have step {g child : ℕ} (edge : lineage.edges g child) (h : 0 < p.risk x g) :
      p.baseline < p.risk x child := by
    change child = g + 1 at edge
    subst child
    exact lt_add_of_pos_left _ (mul_pos p.retention_pos h)
  induction path with
  | single edge => exact step edge burden
  | tail _ edge ih => exact step edge (p.baseline_nonneg.trans_lt ih)

end Environment

/-! ## Attribution on a finite record -/

/-- Event identifiers distinguish occurrences. A positive weight measures the
gravity of an occurrence if it qualifies as personal wrongdoing. -/
structure Conduct (Event : Type*) where
  actor : Event → ℕ
  wrongful : Event → Bool
  understood : Event → Bool
  voluntary : Event → Bool
  control : Event → ℕ
  gravity : Event → ℕ
  gravity_pos : ∀ e, 0 < gravity e

namespace Conduct

variable {Event : Type*} (c : Conduct Event)

/-- A voluntary wrong requires recognition and effective control at the occurrence. -/
def VoluntaryWrong (e : Event) : Prop :=
  c.wrongful e = true ∧ c.understood e = true ∧ c.voluntary e = true ∧ 0 < c.control e

/-- Withheld consent sets the effective voluntary control in the accountability record
to zero, even if the person possessed the physical capacity to act. -/
def history : ActionHistory ℕ Event where
  actor e := some (c.actor e)
  wrongful e := c.wrongful e
  understood e := c.understood e
  effectiveControl e := if c.voluntary e then c.control e else 0

theorem culpableFor_iff (g : ℕ) (e : Event) :
    c.history.CulpableFor g e ↔ c.actor e = g ∧ c.VoluntaryWrong e := by
  cases h : c.voluntary e <;> simp [history, ActionHistory.CulpableFor, VoluntaryWrong, h]

/-- Assess the same recorded occurrence from the perspective of person `g`. -/
def assessment (g : ℕ) (e : Event) : AssessedAct where
  author := if c.actor e = g then .subject else .other (c.actor e)
  culpable := c.wrongful e && c.understood e && c.voluntary e && decide (0 < c.control e)
  gravity := c.gravity e

theorem liability_pos_iff (g : ℕ) (e : Event) :
    0 < (c.assessment g e).liability ↔ c.history.CulpableFor g e := by
  rw [c.culpableFor_iff]
  by_cases own : c.actor e = g
  · simp [AssessedAct.liability, assessment, own, VoluntaryWrong, and_assoc]
    split <;> simp_all [c.gravity_pos]
  · simp [AssessedAct.liability, assessment, own]

/-- Total personal liability on the indicated set of distinct recorded events. -/
def guilt (events : Finset Event) (g : ℕ) : ℕ := ∑ e ∈ events, (c.assessment g e).liability

theorem guilt_pos_iff (events : Finset Event) (g : ℕ) :
    0 < c.guilt events g ↔ ∃ e ∈ events, c.actor e = g ∧ c.VoluntaryWrong e := by
  rw [guilt, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [c.liability_pos_iff, c.culpableFor_iff]

theorem guilt_eq_zero_iff (events : Finset Event) (g : ℕ) :
    c.guilt events g = 0 ↔ ∀ e ∈ events, c.actor e = g → ¬ c.VoluntaryWrong e := by
  constructor
  · intro zero e mem own wrong
    have positive := (c.guilt_pos_iff events g).2 ⟨e, mem, own, wrong⟩
    omega
  · intro innocent
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨e, mem, own, wrong⟩ := (c.guilt_pos_iff events g).1 positive
    exact innocent e mem own wrong

/-- A descendant's own misconduct on another occasion cannot change the author of
this event. The result applies to every strict descendant, including the victim. -/
theorem ancestor_liability_zero {a d : ℕ} {e : Event} (path : lineage.Pos a d)
    (authored : c.actor e = a) : (c.assessment d e).liability = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have own := ((c.culpableFor_iff d e).1 ((c.liability_pos_iff d e).1 h)).1
  exact (descendant_iff_lt.mp path).ne (authored.symm.trans own)

/-- Adding an ancestor's event leaves even a culpable descendant's total unchanged. -/
theorem inserting_ancestor_event [DecidableEq Event] (events : Finset Event) {a d : ℕ} {e : Event}
    (path : lineage.Pos a d) (authored : c.actor e = a) :
    c.guilt (insert e events) d = c.guilt events d := by
  by_cases recorded : e ∈ events
  · rw [Finset.insert_eq_of_mem recorded]
  · simp [guilt, Finset.sum_insert, recorded, c.ancestor_liability_zero path authored]

end Conduct

/-- Compatibility result for a given ancestral burden and an arbitrary assessment
set. The burden supplies the risk premise independently of the act. The matched
comparison for an act in the ledger is `recorded_vulnerability_without_inherited_guilt`. -/
theorem vulnerability_without_inherited_guilt {Event : Type*} (p : Environment)
    (c : Conduct Event) (events : Finset Event) {x : ℝ} {a d : ℕ} {e : Event}
    (path : lineage.Pos a d) (burden : 0 < p.risk x a) (fault : c.history.CulpableFor a e) :
    p.baseline < p.risk x d ∧ (c.assessment d e).liability = 0 ∧
      (c.guilt events d = 0 ↔ ∀ f ∈ events, c.actor f = d → ¬ c.VoluntaryWrong f) :=
  ⟨p.elevated_along_path path burden,
    c.ancestor_liability_zero path ((c.culpableFor_iff a e).1 fault).1, c.guilt_eq_zero_iff events d⟩

/-! ## A single protective intervention -/

inductive SupportSource
  | caregiver | community
  deriving DecidableEq

/-- Targeted care can address at most the load identified, the protection pledged,
and the resources actually available. All three quantities use the same stress scale. -/
structure Support where
  source : SupportSource
  reported : ℝ≥0
  pledged : ℝ≥0
  available : ℝ≥0

def Support.buffer (s : Support) : ℝ := min (s.reported : ℝ) (min (s.pledged : ℝ) (s.available : ℝ))

/-- The deliverable buffer on the nonnegative stress scale. -/
def Support.bufferLoad (s : Support) : ℝ≥0 := min s.reported (min s.pledged s.available)

@[simp] theorem Support.coe_bufferLoad (s : Support) : (s.bufferLoad : ℝ) = s.buffer := rfl

namespace Environment

variable (p : Environment)

/-- Only the incoming component can be offset. Excess protection saturates at the floor. -/
def buffered (parent buffer : ℝ) : ℝ :=
  p.baseline + max 0 (p.retention * parent - buffer)

theorem buffered_eq_baseline_iff (parent buffer : ℝ) :
    p.buffered parent buffer = p.baseline ↔ p.retention * parent ≤ buffer := by
  simp [buffered]

theorem insufficient_buffer {parent buffer : ℝ} (short : buffer < p.retention * parent) :
    p.buffered parent buffer - p.baseline = p.retention * parent - buffer ∧
      p.baseline < p.buffered parent buffer := by
  have residual := sub_pos.mpr short
  simp [buffered, max_eq_right residual.le, residual]

/-- The threshold can be tested on the three independently recorded limits of one
provider. Overpromising or underestimating the exposure can leave a shortfall. -/
theorem support_restores_iff (parent : ℝ) (s : Support) :
    p.buffered parent s.buffer = p.baseline ↔
      p.retention * parent ≤ s.reported ∧ p.retention * parent ≤ s.pledged ∧
      p.retention * parent ≤ s.available := by
  rw [p.buffered_eq_baseline_iff]
  simp only [Support.buffer, le_min_iff]

/-- Real extension of the intervention recurrence. The physical interface is
`intervenedLoad`, which requires both founding load and protection to be nonnegative. -/
def intervene (x : ℝ) (g : ℕ) (buffer : ℝ) : ℕ → ℝ :=
  scan x fun t parent =>
    if t = g then p.buffered parent buffer else p.retention * parent + p.baseline

theorem intervene_before (x buffer : ℝ) {g t : ℕ} (before : t ≤ g) :
    p.intervene x g buffer t = p.risk x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if t = g then _ else p.retention * p.intervene x g buffer t + p.baseline) =
      p.retention * p.risk x t + p.baseline
    rw [ite_eq_right (by omega), ih (by omega)]

/-- Restart the full future at the protected child's actual load. -/
theorem intervene_tail (x buffer : ℝ) (g k : ℕ) :
    p.intervene x g buffer (g + 1 + k) = p.risk (p.buffered (p.risk x g) buffer) k := by
  induction k with
  | zero =>
    change (if g = g then p.buffered (p.intervene x g buffer g) buffer else _) = _
    rw [ite_eq_left rfl, p.intervene_before x buffer (le_refl g)]
    rfl
  | succ k ih =>
    change (if g + 1 + k = g then _ else p.retention * p.intervene x g buffer (g + 1 + k) +
      p.baseline) = p.retention * p.risk (p.buffered (p.risk x g) buffer) k + p.baseline
    rw [ite_eq_right (by omega), ih]

/-- The amount removed on the protected edge is capped by the incoming load.
Each later unbuffered edge multiplies the difference by retention. -/
theorem intervene_difference (x buffer : ℝ) (g k : ℕ) :
    p.risk x (g + 1 + k) - p.intervene x g buffer (g + 1 + k) =
      p.retention ^ k * min buffer (p.retention * p.risk x g) := by
  rw [p.intervene_tail, p.risk_add x (g + 1) k, p.risk_difference]
  congr 1
  change p.retention * p.risk x g + p.baseline -
    (p.baseline + max 0 (p.retention * p.risk x g - buffer)) = _
  rcases le_total buffer (p.retention * p.risk x g) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]
    ring

/-- One sufficient buffer restores baseline at the next generation. Every later
unbuffered generation coincides with a lineage restarted at that baseline. The exact
counterfactual reduction is strictly positive at every finite horizon if load was present. -/
theorem cycle_breaker (x buffer : ℝ) (g : ℕ) (burden : 0 < p.risk x g)
    (covers : p.retention * p.risk x g ≤ buffer) :
    p.intervene x g buffer (g + 1) = p.baseline ∧
      ∀ k, p.intervene x g buffer (g + 1 + k) = p.risk p.baseline k ∧
        p.risk x (g + 1 + k) - p.intervene x g buffer (g + 1 + k) =
          p.retention ^ (k + 1) * p.risk x g ∧
        p.intervene x g buffer (g + 1 + k) < p.risk x (g + 1 + k) := by
  have reset := (p.buffered_eq_baseline_iff _ _).2 covers
  have tail (k : ℕ) := (p.intervene_tail x buffer g k).trans (congrArg (fun y => p.risk y k) reset)
  refine ⟨tail 0, fun k => ⟨tail k, ?_⟩⟩
  have gap : p.risk x (g + 1 + k) - p.intervene x g buffer (g + 1 + k) =
      p.retention ^ (k + 1) * p.risk x g := by
    rw [p.intervene_difference, min_eq_right covers, pow_succ, mul_assoc]
  exact ⟨gap, sub_pos.mp (gap ▸ mul_pos (pow_pos p.retention_pos _) burden)⟩

/-- Either kind of provider can supply the intervention alone. Truthful reporting
identifies the incoming load, the pledge covers it, and the provider can deliver it. -/
theorem one_provider_suffices (x : ℝ) (g : ℕ) (s : Support) (burden : 0 < p.risk x g)
    (truthful : (s.reported : ℝ) = p.retention * p.risk x g)
    (protective : p.retention * p.risk x g ≤ s.pledged)
    (funded : p.retention * p.risk x g ≤ s.available) :
    p.intervene x g s.buffer (g + 1) = p.baseline ∧
      ∀ k, p.intervene x g s.buffer (g + 1 + k) < p.risk x (g + 1 + k) := by
  have covers : p.retention * p.risk x g ≤ s.buffer :=
    le_min truthful.ge (le_min protective funded)
  obtain ⟨reset, tail⟩ := p.cycle_breaker x s.buffer g burden covers
  exact ⟨reset, fun k => (tail k).2.2⟩

/-- Continued environmental input can raise the grandchild above the floor again.
The restarted trajectory is independent of the ancestor's pre-intervention load. -/
theorem rebound_of_positive_baseline (x buffer : ℝ) (g : ℕ) (ambient : 0 < p.baseline)
    (covers : p.retention * p.risk x g ≤ buffer) :
    p.baseline < p.intervene x g buffer (g + 2) := by
  rw [show g + 2 = g + 1 + 1 by omega, p.intervene_tail, (p.buffered_eq_baseline_iff _ _).2 covers]
  exact lt_add_of_pos_left _ (mul_pos p.retention_pos ambient)

/-- A one-time reset keeps every later generation at the floor exactly when the
environment supplies zero fresh load. This includes the case of exact threshold cover. -/
theorem permanent_reset_iff (x buffer : ℝ) (g : ℕ) (covers : p.retention * p.risk x g ≤ buffer) :
    (∀ k, p.intervene x g buffer (g + 1 + k) = p.baseline) ↔ p.baseline = 0 := by
  constructor
  · intro stays
    by_contra nonzero
    have positive := lt_of_le_of_ne p.baseline_nonneg (Ne.symm nonzero)
    exact (p.rebound_of_positive_baseline x buffer g positive covers).ne' (stays 1)
  · intro zero k
    rw [p.intervene_tail, (p.buffered_eq_baseline_iff _ _).2 covers, zero]
    induction k with
    | zero => rfl
    | succ k ih =>
      change p.retention * p.risk 0 k + p.baseline = 0
      rw [ih, zero, mul_zero, add_zero]

/-! ## Nonnegative stress loads -/

/-- Unbuffered stress on the physical domain, including the founding generation. -/
def stressLoad (x : ℝ≥0) (g : ℕ) : ℝ≥0 := ⟨p.risk x g, p.risk_nonneg x.2 g⟩

@[simp] theorem coe_stressLoad (x : ℝ≥0) (g : ℕ) : (p.stressLoad x g : ℝ) = p.risk x g := rfl

/-- The protected child's load includes the environmental floor even at full cover. -/
def bufferedLoad (parent buffer : ℝ≥0) : ℝ≥0 :=
  ⟨p.buffered parent buffer, add_nonneg p.baseline_nonneg (le_max_left _ _)⟩

@[simp] theorem coe_bufferedLoad (parent buffer : ℝ≥0) :
    (p.bufferedLoad parent buffer : ℝ) = p.buffered parent buffer := rfl

/-- A nonnegative buffer is applied only on the edge leaving generation `g`. -/
def intervenedLoad (x : ℝ≥0) (g : ℕ) (buffer : ℝ≥0) : ℕ → ℝ≥0 :=
  scan x fun t parent => if t = g then p.bufferedLoad parent buffer else p.stressLoad parent 1

@[simp] theorem coe_intervenedLoad (x : ℝ≥0) (g : ℕ) (buffer : ℝ≥0) (t : ℕ) :
    (p.intervenedLoad x g buffer t : ℝ) = p.intervene x g buffer t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((if t = g then p.bufferedLoad _ buffer else p.stressLoad _ 1 : ℝ≥0) : ℝ) =
      (if t = g then p.buffered _ buffer else p.retention * _ + p.baseline)
    split
    · exact congrArg (fun y => p.buffered y buffer) ih
    · exact congrArg (fun y => p.retention * y + p.baseline) ih

/-- Partial cover removes precisely the smaller of the buffer and the incoming load,
attenuated once per later edge. The additive equality also orders the two loads. -/
theorem intervenedLoad_reduction (x buffer : ℝ≥0) (g k : ℕ) :
    let rate : ℝ≥0 := ⟨p.retention, p.retention_pos.le⟩
    p.stressLoad x (g + 1 + k) = p.intervenedLoad x g buffer (g + 1 + k) +
      rate ^ k * min buffer (rate * p.stressLoad x g) := by
  apply NNReal.eq
  change p.risk x (g + 1 + k) = (p.intervenedLoad x g buffer (g + 1 + k) : ℝ) +
    p.retention ^ k * min (buffer : ℝ) (p.retention * p.risk x g)
  rw [p.coe_intervenedLoad]
  exact sub_eq_iff_eq_add'.mp (p.intervene_difference x buffer g k)

/-- A zero buffer reproduces the whole trajectory, including its unprotected prefix. -/
@[simp] theorem intervenedLoad_zero (x : ℝ≥0) (g : ℕ) :
    p.intervenedLoad x g 0 = p.stressLoad x := by
  funext t
  by_cases before : t ≤ g
  · apply NNReal.eq
    exact (p.coe_intervenedLoad x g 0 t).trans (p.intervene_before _ _ before)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show g + 1 ≤ t by omega)
    simpa using (p.intervenedLoad_reduction x 0 g k).symm

end Environment

/-! ## Removing one recorded exposure -/

namespace Conduct

variable {Event : Type*} (c : Conduct Event) (p : Environment)
  (exposure : Event → ℝ≥0) (events : Finset Event) (x : ℝ≥0)

/-- Distinct occurrences attributed to the same caregiver contribute separately
to the load received by that caregiver's child. -/
def edgeExposure (g : ℕ) : ℝ≥0 :=
  ∑ e ∈ events, if c.actor e = g then exposure e else 0

/-- Each child receives retained parental load, fresh environmental input and the
exposures on that edge. Exposure and culpability are assessed independently. -/
def recordedLoad : ℕ → ℝ≥0 :=
  scan x fun g parent => p.stressLoad parent 1 + c.edgeExposure exposure events g

private theorem recordedLoad_succ (g : ℕ) :
    (c.recordedLoad p exposure events x (g + 1) : ℝ) =
      p.retention * c.recordedLoad p exposure events x g + p.baseline +
        c.edgeExposure exposure events g := rfl

@[simp] theorem recordedLoad_empty : c.recordedLoad p exposure ∅ x = p.stressLoad x := by
  funext g
  induction g with
  | zero => rfl
  | succ g ih =>
    change p.stressLoad (c.recordedLoad p exposure ∅ x g) 1 + c.edgeExposure exposure ∅ g = _
    simp only [ih, edgeExposure, Finset.sum_empty, add_zero]
    rfl

variable [DecidableEq Event] {e : Event}

private theorem recordedLoad_erase_step (mem : e ∈ events) (g : ℕ) :
    (c.recordedLoad p exposure events x (g + 1) : ℝ) -
        c.recordedLoad p exposure (events.erase e) x (g + 1) =
      p.retention * ((c.recordedLoad p exposure events x g : ℝ) -
        c.recordedLoad p exposure (events.erase e) x g) +
        (if c.actor e = g then (exposure e : ℝ) else 0) := by
  have splitSum : c.edgeExposure exposure events g = c.edgeExposure exposure (events.erase e) g +
      (if c.actor e = g then exposure e else 0) :=
    (events.sum_erase_add (fun f => if c.actor f = g then exposure f else 0) mem).symm
  rw [c.recordedLoad_succ, c.recordedLoad_succ, splitSum, NNReal.coe_add]
  split
  · ring
  · rw [NNReal.coe_zero]
    ring

/-- Erasing an occurrence leaves every load through the author's generation unchanged. -/
theorem recordedLoad_erase_before (mem : e ∈ events) {t : ℕ} (before : t ≤ c.actor e) :
    c.recordedLoad p exposure events x t = c.recordedLoad p exposure (events.erase e) x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply NNReal.eq
    apply sub_eq_zero.mp
    rw [c.recordedLoad_erase_step p exposure events x mem, ih (by omega),
      sub_self, mul_zero, ite_eq_right (by omega), add_zero]

/-- At the author's child, erasing this event removes exactly its exposure.
At each later edge the remaining difference is multiplied by retention, even
when other recorded occurrences contribute on the same edge or a later one. -/
theorem recordedLoad_erase_difference (mem : e ∈ events) (k : ℕ) :
    (c.recordedLoad p exposure events x (c.actor e + 1 + k) : ℝ) -
        c.recordedLoad p exposure (events.erase e) x (c.actor e + 1 + k) =
      p.retention ^ k * exposure e := by
  induction k with
  | zero =>
    rw [Nat.add_zero, c.recordedLoad_erase_step p exposure events x mem,
      c.recordedLoad_erase_before p exposure events x mem le_rfl]
    simp
  | succ k ih =>
    rw [Nat.add_succ, c.recordedLoad_erase_step p exposure events x mem,
      ih, ite_eq_right (by omega), add_zero, pow_succ]
    ring

end Conduct

/-- Removing one recorded, culpable act with positive exposure strictly reduces
the author's guilt and every strict descendant's load. The descendant incurs no
liability for this act and keeps exactly the guilt due for the rest of the ledger. -/
theorem recorded_vulnerability_without_inherited_guilt {Event : Type*} [DecidableEq Event]
    (p : Environment) (c : Conduct Event) (exposure : Event → ℝ≥0) (events : Finset Event)
    (x : ℝ≥0) {a d : ℕ} {e : Event} (mem : e ∈ events) (fault : c.history.CulpableFor a e)
    (positive : 0 < exposure e) (path : lineage.Pos a d) :
    c.guilt (events.erase e) a < c.guilt events a ∧
      c.recordedLoad p exposure (events.erase e) x d < c.recordedLoad p exposure events x d ∧
      (c.assessment d e).liability = 0 ∧ c.guilt (events.erase e) d = c.guilt events d := by
  have authored := ((c.culpableFor_iff a e).mp fault).1
  have counted := (c.liability_pos_iff a e).mpr fault
  have total (g : ℕ) : c.guilt (events.erase e) g + (c.assessment g e).liability =
      c.guilt events g := events.sum_erase_add (fun f => (c.assessment g f).liability) mem
  have exempt := c.ancestor_liability_zero path authored
  refine ⟨(total a) ▸ Nat.lt_add_of_pos_right counted, ?_, exempt, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (descendant_iff_lt.mp path)
    have gap := c.recordedLoad_erase_difference p exposure events x mem k
    rw [authored] at gap
    apply NNReal.coe_lt_coe.mp
    exact sub_pos.mp (gap ▸ mul_pos (pow_pos p.retention_pos k) positive)
  · simpa only [exempt, Nat.add_zero] using total d

/-! ## Witnesses and countermodels -/

namespace Witnesses

/-- Half the load carries forward in a unit environment. -/
def household : Environment := ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num⟩

/-- The two occurrences have different authors. The child's participation in the
second can be voluntary or coerced while the entire developmental trajectory is fixed. -/
def record (free : Bool) : Conduct Bool where
  actor e := if e then 1 else 0
  wrongful _ := true
  understood _ := true
  voluntary e := if e then free else true
  control _ := 1
  gravity e := if e then 2 else 3
  gravity_pos e := by cases e <;> decide

/-- One culpable founder and an infinite line of exposed, personally innocent
descendants, including a child recorded as participating under coercion. -/
theorem innocent_descendants :
    (record false).guilt Finset.univ 0 = 3 ∧
      ∀ d, 0 < d → household.baseline < household.risk 4 d ∧
        (record false).guilt Finset.univ d = 0 := by
  constructor
  · decide
  intro d hd
  refine ⟨household.elevated_along_path (descendant_iff_lt.mpr hd) (by change (0 : ℝ) < 4; norm_num),
    ((record false).guilt_eq_zero_iff _ _).2 ?_⟩
  intro e _ own
  cases e with
  | false => change 0 = d at own; omega
  | true => simp [Conduct.VoluntaryWrong, record]

/-- Same risk at every generation and the same ancestor's act, yet the child's own
choice changes personal liability. No function of the risk trajectory can recover both verdicts. -/
theorem no_risk_only_guilt_rule :
    ¬ ∃ classify : (ℕ → ℝ) → ℕ, ∀ free : Bool,
      classify (household.risk 4) = (record free).guilt Finset.univ 1 := by
  rintro ⟨classify, agrees⟩
  have incompatible := (agrees false).symm.trans (agrees true)
  exact (by decide : (record false).guilt Finset.univ 1 ≠ (record true).guilt Finset.univ 1)
    incompatible

/-- With zero founding load, the founder's act adds two units at the child and
half as much at each successive generation. Erasure retains the child's separate
occurrence, its exposure and its two units of personal guilt. -/
theorem removing_founder_preserves_child_guilt :
    let c := record true
    let exposure := fun e : Bool => if e then (1 : ℝ≥0) else 2
    let events : Finset Bool := Finset.univ
    let remaining := events.erase false
    c.guilt remaining 1 = 2 ∧ c.guilt events 1 = 2 ∧
      ∀ k : ℕ, (c.recordedLoad household exposure events 0 (1 + k) : ℝ) -
        c.recordedLoad household exposure remaining 0 (1 + k) = (1 / 2 : ℝ) ^ k * 2 := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  exact (record true).recordedLoad_erase_difference household
    (fun e => if e then 1 else 2) Finset.univ 0 (Finset.mem_univ false) k

/-- A single caregiver or a single community can meet the threshold exactly. Cutting
the available resources in half leaves excess risk, despite the same report and pledge. -/
theorem exact_and_underfunded_support (source : SupportSource) :
    ∃ full short : Support, full.source = source ∧ short.source = source ∧
      full.reported = short.reported ∧ full.pledged = short.pledged ∧
      household.intervene 4 0 full.buffer 1 = 1 ∧
      household.intervene 4 0 full.buffer 2 = 3 / 2 ∧
      household.intervene 4 0 short.buffer 1 = 2 ∧ household.risk 4 1 = 3 := by
  refine ⟨⟨source, 2, 2, 2⟩, ⟨source, 2, 2, 1⟩, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 + max 0 ((1 / 2 : ℝ) * 4 - min 2 (min 2 2)) = 1
    norm_num
  · change 1 / 2 * (1 + max 0 ((1 / 2 : ℝ) * 4 - min 2 (min 2 2))) + 1 = 3 / 2
    norm_num
  · change 1 + max 0 ((1 / 2 : ℝ) * 4 - min 2 (min 2 1)) = 2
    norm_num
  · change (1 / 2 : ℝ) * 4 + 1 = 3
    norm_num

end Witnesses

end

end DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
