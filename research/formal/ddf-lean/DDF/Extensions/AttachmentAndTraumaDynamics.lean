import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.HumanBecomingAndDevelopment
import Mathlib.Data.List.Induction

/-!
# Attachment, threat calibration, and witnessed recovery

One tick is one encounter. Injury and coercion add load. A voluntary, responsive,
uncoerced contact converts delivered support into repair. Each repair unit discharges
up to one unit of load and adds one unit of attachment security. External repair can
therefore start even when all internal regulatory bandwidth is occupied.

After these changes, a two-threshold relay samples the current cue plus residual load
less security, floored at zero. Guarded vigilance reserves capacity for the current
task. The model keeps gross bandwidth fixed across these encounters. All coefficients,
thresholds, and integer units are modeling choices.
-/

namespace DDF.Extensions.AttachmentAndTraumaDynamics

open DDF.Foundations.ResourceAllocationAndFairness
open DDF.Reality.HumanBecomingAndDevelopment

inductive Alarm
  | settled | guarded
  deriving DecidableEq, Repr

structure Calibration where
  release : ℕ
  trip : ℕ
  ordered : release < trip

/-- Endpoints force a mode. Strictly between them the previous mode persists. -/
def Calibration.sample (b : Calibration) (prior : Alarm) (pressure : ℕ) : Alarm :=
  if b.trip ≤ pressure then .guarded else if pressure ≤ b.release then .settled else prior

theorem Calibration.sample_settled_iff (b : Calibration) (prior : Alarm) (p : ℕ) :
    b.sample prior p = .settled ↔ p ≤ b.release ∨ (prior = .settled ∧ p < b.trip) := by
  have := b.ordered
  by_cases high : b.trip ≤ p
  · simp [sample, high, show ¬ p ≤ b.release by omega, show ¬ p < b.trip by omega]
  · by_cases low : p ≤ b.release <;> simp [sample, high, low, Nat.lt_of_not_ge high]

theorem Calibration.sample_separates_iff (b : Calibration) (p : ℕ) :
    b.sample .settled p ≠ b.sample .guarded p ↔ b.release < p ∧ p < b.trip := by
  by_cases high : b.trip ≤ p
  · simp [sample, high, Nat.not_lt_of_ge high]
  · by_cases low : p ≤ b.release
    · simp [sample, high, low, Nat.not_lt_of_ge low]
    · simp [sample, high, low, Nat.lt_of_not_ge low, Nat.lt_of_not_ge high]

/-- Replay pressures in chronological order. -/
def Calibration.replay (b : Calibration) (prior : Alarm) (pressures : List ℕ) : Alarm :=
  pressures.foldl b.sample prior

/-- A single decisive observation erases all dependence on the initial mode. -/
theorem Calibration.replay_separates_iff (b : Calibration) (pressures : List ℕ) :
    b.replay .settled pressures ≠ b.replay .guarded pressures ↔
      ∀ p ∈ pressures, b.release < p ∧ p < b.trip := by
  induction pressures with
  | nil => simp [replay]
  | cons p ps ih =>
    rw [List.forall_mem_cons]
    change b.replay (b.sample .settled p) ps ≠ b.replay (b.sample .guarded p) ps ↔ _
    by_cases high : b.trip ≤ p
    · simp [sample, high, Nat.not_lt_of_ge high]
    · by_cases low : p ≤ b.release
      · simp [sample, high, low, Nat.not_lt_of_ge low]
      · simp [sample, high, low, ih, Nat.lt_of_not_ge high, Nat.lt_of_not_ge low]

/-- Starting from a common mode, two histories ending at the same pressure can
disagree exactly at the interior pressures. A single preparatory cue suffices. -/
theorem Calibration.reachable_split_iff (b : Calibration) (initial : Alarm) (p : ℕ) :
    (∃ x y, b.replay initial [x, p] ≠ b.replay initial [y, p]) ↔
      b.release < p ∧ p < b.trip := by
  have ordered := b.ordered
  constructor
  · rintro ⟨x, y, h⟩
    change b.sample _ p ≠ b.sample _ p at h
    by_cases high : b.trip ≤ p
    · simp [sample, high] at h
    · by_cases low : p ≤ b.release
      · simp [sample, high, low] at h
      · omega
  · rintro ⟨lo, hi⟩
    exact ⟨b.release, b.trip, by simp [replay, sample, lo.not_ge, hi.not_ge, ordered.not_ge]⟩

theorem Calibration.memory_exists_iff (b : Calibration) (initial : Alarm) :
    (∃ p x y, b.replay initial [x, p] ≠ b.replay initial [y, p]) ↔ b.release + 1 < b.trip := by
  simp_rw [b.reachable_split_iff]
  constructor
  · rintro ⟨p, lo, hi⟩
    omega
  · exact fun h => ⟨b.release + 1, Nat.lt_succ_self _, h⟩

structure Encounter where
  cue : ℕ := 0
  injury : ℕ := 0
  coercion : ℕ := 0
  voluntary : Bool := false
  responsive : Bool := false
  support : Pipeline ℕ := Pipeline.full 0 (Nat.zero_le _)

/-- Delivered units count only when the witness responds and participation is free. -/
def Encounter.repair (e : Encounter) : ℕ :=
  if e.voluntary = true ∧ e.responsive = true ∧ e.coercion = 0 then e.support.delivered else 0

def Encounter.window (e : Encounter) : PracticeWindow where
  newThreat := e.injury
  coercion := e.coercion
  reliableCare := e.repair
  repair := e.repair

/-- Attachment buffers both current cues and carried load on the same scale. -/
def pressure (s : FormationState) (cue : ℕ) : ℕ :=
  cue + s.traumaLoad - s.attachmentSecurity

structure State where
  formation : FormationState
  alarm : Alarm

noncomputable def State.step (s : State) (b : Calibration) (e : Encounter) : State :=
  let next := e.window.advance s.formation
  ⟨next, b.sample s.alarm (pressure next e.cue)⟩

noncomputable def run (b : Calibration) (s : State) (visits : List Encounter) : State :=
  visits.foldl (fun prior e => prior.step b e) s

private theorem step_bandwidth (s : State) (b : Calibration) (e : Encounter) :
    (s.step b e).formation.regulatoryBandwidth = s.formation.regulatoryBandwidth := by
  simp [State.step, PracticeWindow.advance, PracticeWindow.consolidated,
    PracticeWindow.correctedAttempts, Encounter.window]

/-- Strict recovery requires an existing load and usable delivery exceeding new injury. -/
theorem step_load_decreases_iff (s : State) (b : Calibration) (e : Encounter) :
    (s.step b e).formation.traumaLoad < s.formation.traumaLoad ↔
      0 < s.formation.traumaLoad ∧ e.voluntary = true ∧ e.responsive = true ∧
        e.coercion = 0 ∧ e.injury < e.support.delivered := by
  rw [show (s.step b e).formation = e.window.advance s.formation from rfl,
    PracticeWindow.trauma_decreases_iff]
  by_cases h : e.voluntary = true ∧ e.responsive = true ∧ e.coercion = 0
  · simp [Encounter.window, Encounter.repair, h]
  · simp only [Encounter.window, Encounter.repair, h, ↓reduceIte]
    constructor
    · omega
    · exact fun ⟨_, hv, hr, hc, _⟩ => (h ⟨hv, hr, hc⟩).elim

def totalInjury (visits : List Encounter) : ℕ :=
  (visits.map fun e => e.injury + e.coercion).sum

def totalRepair (visits : List Encounter) : ℕ :=
  (visits.map Encounter.repair).sum

/-- A terminal load cap must cover the initial debt over the whole history and the
unpaid injury on every suffix. Surplus repair expires when load reaches zero. -/
theorem run_load_le_iff (b : Calibration) (s : State) (visits : List Encounter) (cap : ℕ) :
    (run b s visits).formation.traumaLoad ≤ cap ↔
      s.formation.traumaLoad + totalInjury visits ≤ cap + totalRepair visits ∧
        ∀ tail, tail.IsSuffix visits → totalInjury tail ≤ cap + totalRepair tail := by
  induction visits generalizing s with
  | nil => simp [run, totalInjury, totalRepair]
  | cons e es ih =>
    change (run b (s.step b e) es).formation.traumaLoad ≤ cap ↔ _
    rw [ih]
    change ((_ + e.injury + e.coercion - e.repair) + totalInjury es ≤ _ ∧ _) ↔ _
    have hin : totalInjury (e :: es) = e.injury + e.coercion + totalInjury es := rfl
    have hout : totalRepair (e :: es) = e.repair + totalRepair es := rfl
    constructor
    · rintro ⟨h, tails⟩
      have full : s.formation.traumaLoad + totalInjury (e :: es) ≤
          cap + totalRepair (e :: es) := by omega
      refine ⟨full, fun tail ht => ?_⟩
      rcases List.suffix_cons_iff.mp ht with rfl | ht
      · omega
      · exact tails _ ht
    · rintro ⟨h, tails⟩
      have ht := tails es (List.suffix_cons e es)
      exact ⟨by omega, fun tail ht' => tails _ (ht'.trans (List.suffix_cons e es))⟩

/-- Closed form for repeated exposure to the same encounter, allowing either sign of
the per-visit imbalance. Natural subtraction implements the floor at zero. -/
theorem repeated_load (b : Calibration) (s : State) (e : Encounter) (n : ℕ) :
    let charge := e.injury + e.coercion
    (run b s (List.replicate n e)).formation.traumaLoad =
      s.formation.traumaLoad + n * (charge - e.repair) - n * (e.repair - charge) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ]
    change (run b (s.step b e) (List.replicate n e)).formation.traumaLoad = _
    rw [ih]
    change (s.formation.traumaLoad + e.injury + e.coercion - e.repair) + _ - _ = _
    by_cases h : e.injury + e.coercion ≤ e.repair
    · simp only [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.add_zero, Nat.succ_mul]
      omega
    · have reverse := Nat.le_of_not_ge h
      simp only [Nat.sub_eq_zero_of_le reverse, Nat.mul_zero, Nat.sub_zero, Nat.succ_mul]
      omega

/-- A positive initial load clears by a given deadline exactly when cumulative
per-visit repair surplus covers it. Equal repair and injury can stall indefinitely. -/
theorem repeated_clearance_iff (b : Calibration) (s : State) (e : Encounter) (n : ℕ)
    (loaded : 0 < s.formation.traumaLoad) :
    (run b s (List.replicate n e)).formation.traumaLoad = 0 ↔
      s.formation.traumaLoad ≤ n * (e.repair - (e.injury + e.coercion)) := by
  rw [repeated_load]
  by_cases h : e.injury + e.coercion ≤ e.repair
  · simp [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_iff_le]
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), loaded.ne']

/-- Gross reserve is available for regulation after paying carried load and any
guarded vigilance cost. The underlying feasibility predicate quantifies over spending plans. -/
def State.canRegulate (s : State) (vigilance demand : ℕ) : Prop :=
  let w : PracticeWindow := { demands := if s.alarm = .guarded then vigilance else 0 }
  w.bandwidthPlan s.formation demand

theorem canRegulate_iff (s : State) (vigilance demand : ℕ) :
    s.canRegulate vigilance demand ↔ demand = 0 ∨
      s.formation.traumaLoad + (if s.alarm = .guarded then vigilance else 0) + demand ≤
        s.formation.regulatoryBandwidth := by
  unfold State.canRegulate
  rw [PracticeWindow.bandwidthPlan_iff]
  simp only [PracticeWindow.availableBandwidth, Nat.add_zero]
  omega

/-- A secure base for a positive task must release either incoming alarm throughout
the cue range and fund a regulatory spending plan for the task once settled. -/
def SecureBase (b : Calibration) (f : FormationState) (cueCeiling : ℕ) (task : ℕ+) : Prop :=
  (∀ cue ≤ cueCeiling, ∀ old, b.sample old (pressure f cue) = .settled) ∧
    ({} : PracticeWindow).bandwidthPlan f task

theorem secureBase_iff (b : Calibration) (f : FormationState) (cueCeiling : ℕ) (task : ℕ+) :
    SecureBase b f cueCeiling task ↔
      cueCeiling + f.traumaLoad ≤ f.attachmentSecurity + b.release ∧
        f.traumaLoad + task ≤ f.regulatoryBandwidth := by
  unfold SecureBase
  rw [PracticeWindow.bandwidthPlan_iff]
  simp only [PracticeWindow.availableBandwidth, Nat.add_zero]
  constructor
  · rintro ⟨hs, ht⟩
    change (task : ℕ) ≤ f.regulatoryBandwidth - f.traumaLoad at ht
    have spare := lt_of_lt_of_le task.property ht
    have fits := (Nat.le_sub_iff_add_le (Nat.sub_pos_iff_lt.mp spare).le).mp ht
    have h := (b.sample_settled_iff .guarded _).mp (hs cueCeiling le_rfl .guarded)
    simp only [reduceCtorEq, false_and, or_false, pressure] at h
    exact ⟨by omega, by simpa [Nat.add_comm] using fits⟩
  · rintro ⟨hs, ht⟩
    refine ⟨fun cue hc old => (b.sample_settled_iff old _).mpr (Or.inl ?_), by omega⟩
    unfold pressure
    omega

/-- Without effective repair, coercion adds load and also removes up to the entire
existing attachment buffer. Only its load component encumbers gross bandwidth. -/
theorem unrepaired_secureBase_iff (b : Calibration) (s : State) (e : Encounter)
    (unrepaired : e.repair = 0) (cueCeiling : ℕ) (task : ℕ+) :
    SecureBase b (s.step b e).formation cueCeiling task ↔
      cueCeiling + s.formation.traumaLoad + e.injury + e.coercion +
          min e.coercion s.formation.attachmentSecurity ≤ s.formation.attachmentSecurity + b.release ∧
        s.formation.traumaLoad + e.injury + e.coercion + task ≤ s.formation.regulatoryBandwidth := by
  rw [secureBase_iff, step_bandwidth]
  change (cueCeiling + (s.formation.traumaLoad + e.injury + e.coercion - e.repair) ≤
      s.formation.attachmentSecurity - e.coercion + e.repair + b.release ∧
    (s.formation.traumaLoad + e.injury + e.coercion - e.repair) + task ≤ _) ↔ _
  rw [unrepaired]
  omega

/-- A responsive, voluntary contact at a given cue with no new injury or coercion. -/
def witnessed (cue : ℕ) (offer : Pipeline ℕ) : Encounter :=
  { cue, support := offer, voluntary := true, responsive := true }

noncomputable def course (b : Calibration) (s : State) (cue : ℕ) (offers : List (Pipeline ℕ)) :
    State := run b s (offers.map (witnessed cue))

def delivered (offers : List (Pipeline ℕ)) : ℕ :=
  (offers.map Pipeline.delivered).sum

/-- The common bandwidth stock stays fixed. Delivery grows security even after load
has reached its floor. All three formulas hold for every finite partition of the dose. -/
theorem course_balance (b : Calibration) (s : State) (cue : ℕ) (offers : List (Pipeline ℕ)) :
    let f := (course b s cue offers).formation
    f.attachmentSecurity = s.formation.attachmentSecurity + delivered offers ∧
      f.traumaLoad = s.formation.traumaLoad - delivered offers ∧
      f.regulatoryBandwidth = s.formation.regulatoryBandwidth := by
  induction offers generalizing s with
  | nil => simp [course, run, delivered]
  | cons p ps ih =>
    let next := s.step b (witnessed cue p)
    obtain ⟨sec, load, bw⟩ := ih next
    change (course b next cue ps).formation.attachmentSecurity = _ ∧
      (course b next cue ps).formation.traumaLoad = _ ∧
      (course b next cue ps).formation.regulatoryBandwidth = _
    have hs : next.formation.attachmentSecurity = s.formation.attachmentSecurity + p.delivered := by
      simp [next, State.step, PracticeWindow.advance, PracticeWindow.safeCapacity, Encounter.window,
        Encounter.repair, witnessed]
    have hl : next.formation.traumaLoad = s.formation.traumaLoad - p.delivered := by
      simp [next, State.step, PracticeWindow.advance, Encounter.window, Encounter.repair, witnessed]
    have hd : delivered (p :: ps) = p.delivered + delivered ps := rfl
    exact ⟨by omega, by omega, bw.trans (step_bandwidth ..)⟩

/-- One term covers the cue even after all load clears. The second accounts for
simultaneous security gain and load reduction. The third frees room for the task. -/
def minimumDose (b : Calibration) (f : FormationState) (cueCeiling : ℕ) (task : ℕ+) : ℕ :=
  let buffer := f.attachmentSecurity + b.release
  max (cueCeiling - buffer) (max ((cueCeiling + f.traumaLoad - buffer + 1) / 2)
    (f.traumaLoad + task - f.regulatoryBandwidth))

/-- An exact inverse solution in delivered units, including the permanent bandwidth floor. -/
theorem course_secureBase_iff (b : Calibration) (s : State) (cue cueCeiling : ℕ) (task : ℕ+)
    (offers : List (Pipeline ℕ)) :
    SecureBase b (course b s cue offers).formation cueCeiling task ↔
      (task : ℕ) ≤ s.formation.regulatoryBandwidth ∧
        minimumDose b s.formation cueCeiling task ≤ delivered offers := by
  obtain ⟨hs, hl, hb⟩ := course_balance b s cue offers
  rw [secureBase_iff, hs, hl, hb]
  simp only [minimumDose, max_le_iff]
  omega

/-- Feasibility with fixed entitlement, an allocation ceiling, and a delivery channel
of finite capacity. Capping the funded amount at each stage constructs a feasible offer. -/
theorem funded_recovery_iff (b : Calibration) (s : State) (cue cueCeiling : ℕ) (task : ℕ+)
    (pledged funds capacity : ℕ) :
    (∃ p : Pipeline ℕ, p.entitled = pledged ∧ p.allocated ≤ funds ∧ p.delivered ≤ capacity ∧
      SecureBase b (course b s cue [p]).formation cueCeiling task) ↔
        (task : ℕ) ≤ s.formation.regulatoryBandwidth ∧
          minimumDose b s.formation cueCeiling task ≤ min pledged (min funds capacity) := by
  let need := minimumDose b s.formation cueCeiling task
  constructor
  · rintro ⟨p, he, hf, hc, base⟩
    obtain ⟨ht, hd⟩ := (course_secureBase_iff ..).mp base
    change need ≤ p.delivered + 0 at hd
    have h : need ≤ p.delivered := by omega
    exact ⟨ht, le_min (he ▸ h.trans p.delivered_le_entitled)
      (le_min ((h.trans p.delivered_le_allocated).trans hf) (h.trans hc))⟩
  · rintro ⟨ht, h⟩
    obtain ⟨he, hf, hc⟩ := (le_min_iff.mp h).imp_right le_min_iff.mp
    let p := Pipeline.capped pledged (min pledged funds) capacity (Nat.zero_le _)
      (Nat.zero_le _) (min_le_left _ _)
    refine ⟨p, rfl, min_le_right _ _, min_le_right _ _, (course_secureBase_iff ..).mpr ⟨ht, ?_⟩⟩
    simpa [delivered, p, Pipeline.capped] using le_min (le_min he hf) hc

private theorem course_snoc (b : Calibration) (s : State) (cue : ℕ) (ps : List (Pipeline ℕ))
    (p : Pipeline ℕ) : course b s cue (ps ++ [p]) = (course b s cue ps).step b (witnessed cue p) := by
  simp [course, run, List.foldl_append]

/-- Starting guarded, a nonempty course at a fixed cue releases the alarm exactly
when its terminal pressure meets the release threshold. Partitioning the dose is allowed. -/
theorem course_releases_iff (b : Calibration) (s : State) (guard : s.alarm = .guarded)
    (cue : ℕ) (offers : List (Pipeline ℕ)) :
    (course b s cue offers).alarm = .settled ↔
      offers ≠ [] ∧ pressure (course b s cue offers).formation cue ≤ b.release := by
  induction offers using List.reverseRecOn with
  | nil => simp [course, run, guard]
  | append_singleton ps p ih =>
    let prior := course b s cue ps
    let next := prior.step b (witnessed cue p)
    have down : pressure next.formation cue ≤ pressure prior.formation cue := by
      obtain ⟨hs, hl, _⟩ := course_balance b prior cue [p]
      change next.formation.attachmentSecurity = prior.formation.attachmentSecurity + _ at hs
      change next.formation.traumaLoad = prior.formation.traumaLoad - _ at hl
      unfold pressure
      omega
    rw [course_snoc]
    change b.sample prior.alarm (pressure next.formation cue) = .settled ↔
      ps ++ [p] ≠ [] ∧ pressure next.formation cue ≤ b.release
    rw [b.sample_settled_iff]
    exact ⟨fun h => ⟨by simp, h.elim id (fun old => down.trans (ih.mp old.1).2)⟩,
      fun h => Or.inl h.2⟩

/-- A full offer attains the least dose whenever the task fits the gross reserve.
Every course delivering strictly less fails, regardless of its number of encounters. -/
theorem least_dose_attained (b : Calibration) (s : State) (cue ceiling : ℕ) (task : ℕ+)
    (fits : (task : ℕ) ≤ s.formation.regulatoryBandwidth) :
    let need := minimumDose b s.formation ceiling task
    SecureBase b (course b s cue [Pipeline.full need (Nat.zero_le _)]).formation ceiling task ∧
      ∀ ps, delivered ps < need → ¬ SecureBase b (course b s cue ps).formation ceiling task := by
  dsimp only
  constructor
  · apply (course_secureBase_iff ..).mpr
    exact ⟨fits, by simp [delivered, Pipeline.full]⟩
  · exact fun ps short base => short.not_ge ((course_secureBase_iff ..).mp base).2

namespace Examples

def band : Calibration := ⟨1, 4, by decide⟩

def initial (security load bandwidth : ℕ) (mode : Alarm) : State :=
  ⟨(⟨0, 0, load⟩ : InheritedVulnerability).initialFormation security bandwidth 0, mode⟩

def full (n : ℕ) : Pipeline ℕ := Pipeline.full n (Nat.zero_le _)

/-- Interior observations preserve distinct histories for any length. Either endpoint
resets both histories. Adjacent thresholds leave no integer memory band. -/
theorem relay_boundaries (n : ℕ) :
    band.replay .settled (List.replicate n 2) ≠ band.replay .guarded (List.replicate n 2) ∧
    band.replay .guarded [1, 3] = .settled ∧ band.replay .settled [4, 3] = .guarded ∧
    ¬ ∃ p x y, (⟨1, 2, by decide⟩ : Calibration).replay .settled [x, p] ≠
      (⟨1, 2, by decide⟩ : Calibration).replay .settled [y, p] := by
  refine ⟨(band.replay_separates_iff _).mpr ?_, rfl, rfl, ?_⟩
  · intro p hp
    have eq := List.eq_of_mem_replicate hp
    subst p
    decide
  · rw [Calibration.memory_exists_iff]
    decide

/-- Each safety gate can independently block repair. New injury can exactly offset
full delivery. Undelivered funding can do the same at a smaller incoming injury. -/
theorem independent_repair_limits :
    let s := initial 1 3 2 .guarded
    let e := { witnessed 2 (full 2) with injury := 1 }
    let afterLoad (v : Encounter) := (s.step band v).formation.traumaLoad
    afterLoad e = 2 ∧ afterLoad { e with voluntary := false } = 4 ∧
      afterLoad { e with responsive := false } = 4 ∧ afterLoad { e with coercion := 1 } = 5 ∧
      afterLoad { e with injury := 2 } = 3 ∧
      afterLoad { e with support := Pipeline.capped 2 2 1 (by decide) (by decide) (by decide) } = 3 ∧
      ((initial 1 0 2 .guarded).step band e).formation.traumaLoad = 0 := by
  decide

/-- An injury and a coercive encounter impose equal trauma loads and leave equal
gross reserves. Erosion of the attachment buffer makes only the latter trip the alarm. -/
theorem coercion_erodes_a_secure_base :
    let b : Calibration := ⟨1, 3, by decide⟩
    let s := initial 5 0 4 .settled
    let injury := s.step b { cue := 4, injury := 2 }
    let coercion := s.step b { cue := 4, coercion := 2 }
    SecureBase b s.formation 4 2 ∧ injury.formation.traumaLoad = coercion.formation.traumaLoad ∧
      injury.formation.regulatoryBandwidth = coercion.formation.regulatoryBandwidth ∧
      injury.alarm = .settled ∧ coercion.alarm = .guarded ∧
      SecureBase b injury.formation 4 2 ∧ ¬ SecureBase b coercion.formation 4 2 := by
  dsimp only
  simp only [secureBase_iff]
  decide

/-- Equal totals and equal starting load yield different endpoints when excess repair
expires before the injury. Increasing only the initial debt can defeat a solvent suffix ledger. -/
theorem timing_and_initial_debt :
    let s := initial 0 1 2 .guarded
    let care := witnessed 0 (full 4)
    let shock : Encounter := { injury := 3 }
    totalRepair [care, shock] = totalRepair [shock, care] ∧
      totalInjury [care, shock] = totalInjury [shock, care] ∧
      s.formation.traumaLoad + totalInjury [care, shock] = totalRepair [care, shock] ∧
      (run band s [care, shock]).formation.traumaLoad = 3 ∧
      (run band s [shock, care]).formation.traumaLoad = 0 ∧
      (run band (initial 0 2 2 .guarded) [shock, care]).formation.traumaLoad = 1 := by
  decide

/-- With continuing injury, five units of load require three visits at a surplus of two.
Matching the injury leaves the entire initial load in place at every horizon. -/
theorem chronic_exposure_deadline (n : ℕ) :
    let s := initial 0 5 3 .guarded
    let visit := { witnessed 2 (full 3) with injury := 1 }
    let balanced := { visit with injury := 3 }
    ((run band s (List.replicate n visit)).formation.traumaLoad = 0 ↔ 3 ≤ n) ∧
      (run band s (List.replicate n balanced)).formation.traumaLoad = 5 ∧
      (run band (initial 0 0 3 .guarded) [{ visit with injury := 4 }]).formation.traumaLoad = 1 := by
  dsimp only
  refine ⟨?_, ?_, rfl⟩
  · rw [repeated_clearance_iff _ _ _ _ (by decide)]
    change 5 ≤ n * 2 ↔ 3 ≤ n
    omega
  · rw [repeated_load]
    change 5 + n * 0 - n * 0 = 5
    simp

/-- Reversing two positive doses preserves the cue, the total delivery, and the
final stocks. The different alarm histories change which tasks are feasible. -/
theorem splitting_delivery_changes_regulation :
    let b : Calibration := ⟨1, 6, by decide⟩
    let s := initial 0 7 7 .settled
    let early := course b s 2 [full 2, full 1]
    let spaced := course b s 2 [full 1, full 2]
    delivered [full 2, full 1] = delivered [full 1, full 2] ∧
      early.formation.traumaLoad = spaced.formation.traumaLoad ∧
      early.formation.attachmentSecurity = spaced.formation.attachmentSecurity ∧
      early.formation.regulatoryBandwidth = spaced.formation.regulatoryBandwidth ∧
      pressure early.formation 2 = 3 ∧ early.alarm = .settled ∧ spaced.alarm = .guarded ∧
      early.canRegulate 2 2 ∧ ¬ spaced.canRegulate 2 2 ∧ spaced.canRegulate 1 2 := by
  dsimp only
  simp only [canRegulate_iff]
  decide

/-- Even adding encounter count and cumulative delivery to the three terminal stocks
cannot identify regulatory feasibility at this fixed cue, vigilance cost, and task. -/
theorem no_stock_only_regulation_test :
    let b : Calibration := ⟨1, 6, by decide⟩
    let s := initial 0 7 7 .settled
    ¬ ∃ test : ℕ → ℕ → ℕ → ℕ → ℕ → Prop, ∀ ps : List (Pipeline ℕ),
      let terminal := course b s 2 ps
      test ps.length (delivered ps) terminal.formation.attachmentSecurity
        terminal.formation.traumaLoad terminal.formation.regulatoryBandwidth ↔
        terminal.canRegulate 2 2 := by
  dsimp only
  rintro ⟨test, correct⟩
  obtain ⟨_, _, _, _, _, _, _, paid, blocked, _⟩ := splitting_delivery_changes_regulation
  exact blocked ((correct [full 1, full 2]).mp ((correct [full 2, full 1]).mpr paid))

/-- Each term in the inverse dose formula can be the unique binding term. -/
theorem distinct_dose_limits :
    minimumDose band (initial 0 1 8 .guarded).formation 7 2 = 6 ∧
    minimumDose band (initial 1 8 10 .guarded).formation 2 2 = 4 ∧
    minimumDose band (initial 5 8 3 .guarded).formation 1 2 = 7 ∧
    ∀ ps, ¬ SecureBase band (course band (initial 5 8 1 .guarded) 1 ps).formation 1 2 := by
  refine ⟨rfl, rfl, rfl, fun ps h => ?_⟩
  have impossible := ((course_secureBase_iff ..).mp h).1
  exact (by decide : ¬ (2 : ℕ) ≤ 1) impossible

/-- Each stage of the support pipeline can independently fall one unit short while
the other ceilings stay at the attainable threshold. -/
theorem independent_delivery_limits :
    let s := initial 0 6 3 .guarded
    let possible (pledged funds capacity : ℕ) := ∃ p : Pipeline ℕ,
      p.entitled = pledged ∧ p.allocated ≤ funds ∧ p.delivered ≤ capacity ∧
        SecureBase band (course band s 2 [p]).formation 2 2
    possible 5 5 5 ∧ ¬ possible 4 5 5 ∧ ¬ possible 5 4 5 ∧ ¬ possible 5 5 4 := by
  dsimp only
  simp only [funded_recovery_iff]
  decide

/-- External repair starts at overload. Alarm release precedes recovery of the
two-unit task. Four delivered units fall short and five suffice. -/
theorem recovery_from_overload :
    let s := initial 0 6 3 .guarded
    let after (d : ℕ) := course band s 2 [full d]
    s.formation.usableBandwidth = 0 ∧ s.canRegulate 2 0 ∧ ¬ s.canRegulate 2 1 ∧
      (after 3).alarm = .guarded ∧ (after 4).alarm = .settled ∧
      ¬ (after 4).canRegulate 2 2 ∧ (after 5).canRegulate 2 2 ∧
      ¬ SecureBase band (after 4).formation 2 2 ∧ SecureBase band (after 5).formation 2 2 := by
  dsimp only
  simp only [canRegulate_iff, secureBase_iff]
  decide

/-- A low initial pressure requires an actual sample to release a guarded alarm.
A settled initial mode and a changing cue each break the terminal release test. -/
theorem release_needs_observation_and_history :
    let s := initial 0 0 3 .guarded
    pressure s.formation 0 ≤ band.release ∧ (course band s 0 []).alarm = .guarded ∧
      (course band { s with alarm := .settled } 3 [full 1]).alarm = .settled ∧
      band.release < pressure (course band { s with alarm := .settled } 3 [full 1]).formation 3 ∧
      let varied := run band s [witnessed 0 (full 1), witnessed 5 (full 1)]
      varied.alarm = .settled ∧ band.release < pressure varied.formation 5 := by
  decide

end Examples

end DDF.Extensions.AttachmentAndTraumaDynamics
