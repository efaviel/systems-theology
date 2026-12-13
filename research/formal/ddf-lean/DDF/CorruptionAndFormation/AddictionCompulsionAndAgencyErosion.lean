import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.HumanBecomingAndDevelopment

/-!
# Compulsion, available alternatives, and assisted recovery

A visit records an environment and a personal response. Indulgence sensitizes the
agent by a fixed increment. Resistance requires some spare executive capacity and
relieves a fixed amount of craving, down to zero. Respite allows offered support
to replenish reserve. Rates are parameters of the model.

An escape plan specifies how many further exposures precede a first act of
resistance and how much delay that act requires. Comparing sets of executable
plans makes loss of control observable even before the last available exit closes.
Attribution refers to a particular event and the alternative relevant to it.
-/

namespace DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion

open DDF.Foundations.DynamicalSystemsAndControl
open DDF.Reality.HumanBecomingAndDevelopment
open Filter
open scoped NNReal Topology

noncomputable section

variable {C : Type*}

structure State (C : Type*) where
  craving : ℝ
  reserve : ℝ
  craving_nonneg : 0 ≤ craving
  reserve_nonneg : 0 ≤ reserve
  standing : PersonalStanding C

structure Dynamics where
  gain : ℝ
  relief : ℝ
  gain_pos : 0 < gain
  relief_pos : 0 < relief

/-- Separation is the fraction of trigger pressure removed by the environment.
Support is measured in the same units as the remaining load. -/
structure Care where
  support : ℝ≥0
  separation : Set.Icc (0 : ℝ) 1

def Care.unaided : Care := ⟨0, ⟨0, by norm_num⟩⟩

def Care.barrier (u : Care) (c : ℝ) : ℝ :=
  max 0 ((1 - u.separation.val) * c - u.support)

theorem Care.barrier_mono (u : Care) : Monotone u.barrier := by
  intro a b hab
  exact max_le_max_left _ (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr u.separation.property.2)) _)

theorem Care.unaided_barrier (s : State C) : Care.unaided.barrier s.craving = s.craving := by
  simp [Care.barrier, Care.unaided, max_eq_right s.craving_nonneg]

inductive Choice where
  | indulge
  | respite
  | resist (delay : ℝ≥0)

abbrev Visit := Care × Choice

/-- A strict surplus leaves the agent some control while acting. In respite,
receiving care is itself an available choice even at complete exhaustion. -/
def Enabled (s : State C) (u : Care) : Choice → Prop
  | .indulge | .respite => True
  | .resist d => u.barrier s.craving + d < s.reserve

def advance (k : Dynamics) (s : State C) (u : Care) : Choice → State C
  | .indulge =>
    { s with
      craving := s.craving + k.gain
      craving_nonneg := add_nonneg s.craving_nonneg k.gain_pos.le }
  | .respite =>
    { s with
      reserve := s.reserve + u.support
      reserve_nonneg := add_nonneg s.reserve_nonneg u.support.property }
  | .resist _ =>
    { s with
      craving := max 0 (s.craving - k.relief)
      craving_nonneg := le_max_left .. }

/-- Calculating an endpoint and checking that the agent can reach it are separate operations. -/
def outcome (k : Dynamics) (s : State C) : List Visit → State C
  | [] => s
  | (u, a) :: tail => outcome k (advance k s u a) tail

def Feasible (k : Dynamics) (s : State C) : List Visit → Prop
  | [] => True
  | (u, a) :: tail => Enabled s u a ∧ Feasible k (advance k s u a) tail

theorem outcome_append (k : Dynamics) (s : State C) (xs ys : List Visit) :
    outcome k s (xs ++ ys) = outcome k (outcome k s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons v xs ih => exact ih (advance k s v.1 v.2)

theorem feasible_append (k : Dynamics) (s : State C) (xs ys : List Visit) :
    Feasible k s (xs ++ ys) ↔ Feasible k s xs ∧ Feasible k (outcome k s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Feasible, outcome]
  | cons v xs ih =>
    change (_ ∧ Feasible k _ (xs ++ ys)) ↔ (_ ∧ _) ∧ _
    rw [ih]
    exact and_assoc.symm

theorem outcome_standing (k : Dynamics) (s : State C) (xs : List Visit) :
    (outcome k s xs).standing = s.standing := by
  induction xs generalizing s with
  | nil => rfl
  | cons v xs ih =>
    rw [show outcome k s (v :: xs) = outcome k (advance k s v.1 v.2) xs from rfl, ih]
    cases v.2 <;> rfl

/-- Reserve is held fixed during indulgence, isolating erosion caused by sensitization. -/
def afterBouts (k : Dynamics) (s : State C) (n : ℕ) : State C :=
  { s with craving := s.craving + n * k.gain,
           craving_nonneg := add_nonneg s.craving_nonneg (by positivity [k.gain_pos]) }

/-- Repetition has the same craving law in every offered environment. -/
theorem indulgence_run (k : Dynamics) (s : State C) (u : Care) (n : ℕ) :
    Feasible k s (List.replicate n (u, Choice.indulge)) ∧
      outcome k s (List.replicate n (u, Choice.indulge)) = afterBouts k s n := by
  induction n generalizing s with
  | zero => simp [Feasible, outcome, afterBouts]
  | succ n ih =>
    rw [List.replicate_succ]
    obtain ⟨can, endpoint⟩ := ih (advance k s u .indulge)
    refine ⟨⟨trivial, can⟩, endpoint.trans ?_⟩
    simp [advance, afterBouts, Nat.cast_succ, add_mul]
    ring

def Trapped (s : State C) : Prop := s.reserve < s.craving

theorem eventually_trapped (k : Dynamics) (s : State C) :
    ∃ N : ℕ, ∀ n ≥ N, Trapped (afterBouts k s n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((s.reserve - s.craving) / k.gain)
  refine ⟨N, fun n hn => ?_⟩
  have bound := (div_lt_iff₀ k.gain_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))
  change s.reserve < s.craving + n * k.gain
  linarith

def unassisted (actions : List Choice) : List Visit :=
  actions.map fun a => (Care.unaided, a)

/-- Arbitrary interleavings of unsupported respite and indulgence stay inside the
basin. The conclusion excludes every resistance action at every position. -/
theorem trap_invariant (k : Dynamics) (s : State C) (actions : List Choice)
    (trapped : Trapped s) (can : Feasible k s (unassisted actions)) :
    Trapped (outcome k s (unassisted actions)) ∧ ∀ d, Choice.resist d ∉ actions := by
  induction actions generalizing s with
  | nil => exact ⟨trapped, by simp⟩
  | cons a tail ih =>
    obtain ⟨enabled, rest⟩ := can
    cases a with
    | indulge =>
      have ht : Trapped (advance k s Care.unaided .indulge) :=
        trapped.trans (lt_add_of_pos_right _ k.gain_pos)
      obtain ⟨last, absent⟩ := ih _ ht rest
      exact ⟨last, by simpa using absent⟩
    | respite =>
      have ht : Trapped (advance k s Care.unaided .respite) := by
        simpa [advance, Care.unaided, Trapped] using trapped
      obtain ⟨last, absent⟩ := ih _ ht rest
      exact ⟨last, by simpa using absent⟩
    | resist d =>
      change Care.unaided.barrier s.craving + d < s.reserve at enabled
      rw [Care.unaided_barrier] at enabled
      exact False.elim ((not_lt_of_ge (trapped.le.trans (le_add_of_nonneg_right d.property))) enabled)

/-- The first coordinate counts further indulgences. The second is the delay
burden of the intended first act of resistance. -/
abbrev ExitPlan := ℕ × ℝ≥0

def alternatives (k : Dynamics) (s : State C) : Set ExitPlan :=
  {p | Feasible k s (List.replicate p.1 (Care.unaided, Choice.indulge) ++
    [(Care.unaided, Choice.resist p.2)])}

theorem plan_iff (k : Dynamics) (s : State C) (p : ExitPlan) :
    p ∈ alternatives k s ↔ s.craving + p.1 * k.gain + p.2 < s.reserve := by
  obtain ⟨can, endpoint⟩ := indulgence_run k s Care.unaided p.1
  change Feasible k s (_ ++ _) ↔ _
  rw [feasible_append, endpoint, and_iff_right can]
  change (Care.unaided.barrier (afterBouts k s p.1).craving + p.2 < s.reserve ∧ True) ↔ _
  rw [Care.unaided_barrier, and_true]
  rfl

theorem alternatives_empty_iff (k : Dynamics) (s : State C) :
    alternatives k s = ∅ ↔ s.reserve ≤ s.craving := by
  constructor
  · intro empty
    by_contra! spare
    have feasible : ((0, 0) : ExitPlan) ∈ alternatives k s :=
      (plan_iff ..).mpr (by simpa using spare)
    simp [empty] at feasible
  · intro depleted
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have := (plan_iff ..).mp hp
    have growth : 0 ≤ (p.1 : ℝ) * k.gain := mul_nonneg (Nat.cast_nonneg _) k.gain_pos.le
    exact (not_lt_of_ge ((depleted.trans (le_add_of_nonneg_right growth)).trans
      (le_add_of_nonneg_right (NNReal.coe_nonneg p.2)))) this

/-- The nonnegative delay budget is the boundary of the executable delays at
zero further exposures. At equality the required strict surplus is exhausted. -/
def delayBudget (s : State C) : ℝ := max 0 (s.reserve - s.craving)

theorem erosion_while_spare (k : Dynamics) (s : State C) (n : ℕ)
    (later : 0 < n) (spare : s.craving < s.reserve) :
    delayBudget (afterBouts k s n) < delayBudget s ∧
      alternatives k (afterBouts k s n) ⊂ alternatives k s := by
  let t := afterBouts k s n
  have growth : 0 < (n : ℝ) * k.gain := mul_pos (Nat.cast_pos.mpr later) k.gain_pos
  have higher : s.craving < t.craving := lt_add_of_pos_right _ growth
  have smaller : delayBudget t < s.reserve - s.craving := by
    change max 0 (s.reserve - t.craving) < _
    exact max_lt (sub_pos.mpr spare) (sub_lt_sub_left higher _)
  refine ⟨?_, ?_⟩
  · simpa [delayBudget, max_eq_right (sub_nonneg.mpr spare.le)] using smaller
  · refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro p hp
      have := (plan_iff k t p).mp hp
      exact (plan_iff ..).mpr (by change _ < s.reserve at this; linarith)
    · let d : ℝ≥0 := ⟨delayBudget t, le_max_left ..⟩
      have before : ((0, d) : ExitPlan) ∈ alternatives k s := by
        apply (plan_iff ..).mpr
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact lt_sub_iff_add_lt'.mp smaller
      have after : ((0, d) : ExitPlan) ∉ alternatives k t := by
        intro h
        have h' : t.craving + (d : ℝ) < t.reserve := by simpa using (plan_iff ..).mp h
        have bound : t.reserve - t.craving ≤ (d : ℝ) := le_max_right ..
        linarith
      exact fun eq => after (eq.symm ▸ before)

/-- A counterfactual assessment retains the recorded actor, wrong and knowledge.
The state is the decision context being assessed. An unavailable alternative
supplies zero effective control for the refusal of that particular alternative. -/
def refusalHistory {P E : Type*} (h : ActionHistory P E) (plan : E → ExitPlan)
    (k : Dynamics) (s : State C) : ActionHistory P E := by
  classical
  exact { h with
    effectiveControl := fun e => if plan e ∈ alternatives k s then h.effectiveControl e else 0 }

theorem culpable_refusal_iff {P E : Type*} (h : ActionHistory P E) (plan : E → ExitPlan)
    (k : Dynamics) (s : State C) (p : P) (e : E) :
    (refusalHistory h plan k s).CulpableFor p e ↔
      h.CulpableFor p e ∧ plan e ∈ alternatives k s := by
  classical
  by_cases available : plan e ∈ alternatives k s <;>
    simp [refusalHistory, ActionHistory.CulpableFor, available]

/-- A concrete lost alternative can defeat attribution even with the same
evidence of authorship, wrongfulness, understanding and antecedent control. -/
theorem loss_of_attribution {P E : Type*} (h : ActionHistory P E) (k : Dynamics)
    (s : State C) (n : ℕ) (later : 0 < n) (spare : s.craving < s.reserve)
    {p : P} {e : E} (recorded : h.CulpableFor p e) :
    ∃ q : ExitPlan, (refusalHistory h (fun _ => q) k s).CulpableFor p e ∧
      ¬ (refusalHistory h (fun _ => q) k (afterBouts k s n)).CulpableFor p e := by
  obtain ⟨q, old, lost⟩ := Set.exists_of_ssubset (erosion_while_spare k s n later spare).2
  exact ⟨q, (culpable_refusal_iff ..).mpr ⟨recorded, old⟩,
    fun new => lost ((culpable_refusal_iff ..).mp new).2⟩

/-- Barrier crossing is exact, including the obstruction at zero reserve. -/
theorem barrier_lt_iff (u : Care) (s : State C) :
    u.barrier s.craving < s.reserve ↔ 0 < s.reserve ∧
      (1 - u.separation.val) * s.craving < s.reserve + u.support := by
  rw [Care.barrier, max_lt_iff]
  exact and_congr_right fun _ => sub_lt_iff_lt_add

def recovery (u : Care) (n : ℕ) : List Visit := List.replicate n (u, Choice.resist 0)

/-- Once the first voluntary act is affordable, every subsequent act in the
same environment is affordable. The endpoint formula includes saturation. -/
theorem recovery_run (k : Dynamics) (s : State C) (u : Care) (ready : u.barrier s.craving < s.reserve)
    (n : ℕ) : Feasible k s (recovery u n) ∧
      (outcome k s (recovery u n)).craving = max 0 (s.craving - n * k.relief) ∧
      (outcome k s (recovery u n)).reserve = s.reserve := by
  induction n generalizing s with
  | zero => simp [recovery, Feasible, outcome, max_eq_right s.craving_nonneg]
  | succ n ih =>
    let t := advance k s u (.resist 0)
    have lower : t.craving ≤ s.craving :=
      max_le s.craving_nonneg (sub_le_self _ k.relief_pos.le)
    obtain ⟨can, residual, reserve⟩ := ih t ((u.barrier_mono lower).trans_lt ready)
    change Feasible k s ((u, .resist 0) :: recovery u n) ∧ _
    refine ⟨⟨by simpa [Enabled] using ready, can⟩, residual.trans ?_, reserve⟩
    change max 0 (max 0 (s.craving - k.relief) - n * k.relief) = _
    have nonneg : 0 ≤ (n : ℝ) * k.relief := mul_nonneg (Nat.cast_nonneg _) k.relief_pos.le
    rw [Nat.cast_succ, add_mul, one_mul]
    simp only [max_def]
    split_ifs <;> linarith

/-- This integer horizon certifies a return to zero craving. -/
def horizon (k : Dynamics) (s : State C) : ℕ := ⌈s.craving / k.relief⌉₊

/-- Count the acts which directly reduce craving in a possibly mixed history. -/
def resistanceCount : List Visit → ℕ
  | [] => 0
  | (_, .resist _) :: tail => resistanceCount tail + 1
  | _ :: tail => resistanceCount tail

/-- Each act of resistance can remove at most one relief increment. This lower
bound holds for arbitrary offers, delays, respites and intervening indulgences. -/
theorem craving_balance (k : Dynamics) (s : State C) (xs : List Visit) :
    s.craving ≤ (outcome k s xs).craving + (resistanceCount xs : ℝ) * k.relief := by
  induction xs generalizing s with
  | nil => simp [outcome, resistanceCount]
  | cons v xs ih =>
    obtain ⟨u, a⟩ := v
    have bound := ih (advance k s u a)
    cases a with
    | indulge => exact (le_add_of_nonneg_right k.gain_pos.le).trans bound
    | respite => exact bound
    | resist d =>
      have oneStep : s.craving - k.relief ≤ (advance k s u (.resist d)).craving :=
        le_max_right ..
      change s.craving ≤ (outcome k (advance k s u (.resist d)) xs).craving +
        ((resistanceCount xs + 1 : ℕ) : ℝ) * k.relief
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

theorem horizon_necessary (k : Dynamics) (s : State C) (xs : List Visit)
    (clear : (outcome k s xs).craving = 0) : horizon k s ≤ resistanceCount xs := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ k.relief_pos).mpr
  simpa [clear] using craving_balance k s xs

theorem recovery_by_horizon (k : Dynamics) (s : State C) (u : Care)
    (ready : u.barrier s.craving < s.reserve) :
    let xs := recovery u (horizon k s)
    Feasible k s xs ∧ (outcome k s xs).craving = 0 ∧
      Enabled (outcome k s xs) Care.unaided (.resist 0) ∧
      (outcome k s xs).standing = s.standing := by
  dsimp only
  obtain ⟨can, residual, reserve⟩ := recovery_run k s u ready (horizon k s)
  have bound := (div_le_iff₀ k.relief_pos).mp (Nat.le_ceil (s.craving / k.relief))
  have clear : (outcome k s (recovery u (horizon k s))).craving = 0 :=
    residual.trans (max_eq_left (sub_nonpos.mpr bound))
  refine ⟨can, clear, ?_, outcome_standing ..⟩
  simpa [Enabled, Care.barrier, Care.unaided, clear, reserve] using ((barrier_lt_iff u s).mp ready).1

/-- Trigger pressure retained after a natural number of quiet intervals follows
the sampled first-order decay law. The support offer is independent of time. -/
def shelter (support rate : ℝ≥0) (n : ℕ) : Care where
  support := support
  separation := ⟨1 - Real.exp (-(rate : ℝ) * n), by
    have exponent : -(rate : ℝ) * n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rate.property) (Nat.cast_nonneg _)
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr exponent),
      sub_le_self _ (Real.exp_pos _).le⟩⟩

theorem eventually_ready_in_shelter (s : State C) (spare : 0 < s.reserve)
    (support rate : ℝ≥0) (positive : 0 < rate) :
    ∀ᶠ n : ℕ in atTop, (shelter support rate n).barrier s.craving < s.reserve := by
  have limit : Tendsto (fun n : ℕ => decay s.craving rate n) atTop (𝓝 0) :=
    (tendsto_decay_atTop s.craving positive).comp tendsto_natCast_atTop_atTop
  filter_upwards [limit.eventually_lt_const spare] with n hn
  apply (barrier_lt_iff ..).mpr
  refine ⟨spare, ?_⟩
  simpa [shelter, decay, mul_comm] using hn.trans_le (le_add_of_nonneg_right support.property)

/-- The shelter can take time to establish. During these visits the agent
chooses respite, with trigger separation increasing and no reserve supplement. -/
def quietIntervals (rate : ℝ≥0) (n : ℕ) : List Visit :=
  (List.range n).map fun t => (shelter 0 rate t, Choice.respite)

theorem quiet_intervals_run (k : Dynamics) (s : State C) (rate : ℝ≥0) (n : ℕ) :
    Feasible k s (quietIntervals rate n) ∧ outcome k s (quietIntervals rate n) = s := by
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    have extend : quietIntervals rate (n + 1) =
        quietIntervals rate n ++ [(shelter 0 rate n, Choice.respite)] := by
      simp [quietIntervals, List.range_succ]
    rw [extend, feasible_append, outcome_append, ih.2]
    exact ⟨⟨ih.1, trivial, trivial⟩, by simp [outcome, advance, shelter]⟩

/-- From inside the basin, graded separation followed by a fixed support offer
strictly lowers the barrier and gives an executable finite route to unaided
resistance. Both phases belong to the same history. -/
theorem finite_shelter_path (k : Dynamics) (s : State C) (trapped : Trapped s)
    (spare : 0 < s.reserve) (support rate : ℝ≥0) (positive : 0 < rate) :
    ∃ n : ℕ, let u := shelter support rate n
      let xs := quietIntervals rate n ++ recovery u (horizon k s)
      u.barrier s.craving < s.reserve ∧ u.barrier s.craving < Care.unaided.barrier s.craving ∧
        Feasible k s xs ∧ (outcome k s xs).craving = 0 ∧
        Enabled (outcome k s xs) Care.unaided (.resist 0) ∧
        (outcome k s xs).standing = s.standing := by
  obtain ⟨n, ready⟩ := (eventually_ready_in_shelter s spare support rate positive).exists
  have strictDrop := ready.trans trapped
  obtain ⟨quiet, same⟩ := quiet_intervals_run k s rate n
  obtain ⟨can, clear, free, standing⟩ := recovery_by_horizon k s _ ready
  refine ⟨n, ready, ?_, ?_⟩
  · rwa [Care.unaided_barrier]
  · rw [feasible_append, outcome_append, same]
    exact ⟨⟨quiet, can⟩, clear, free, standing⟩

/-- Any initial reserve, including zero, allows an explicit voluntary recovery
sequence after one accepted respite with positive support and full separation. -/
theorem recovery_from_any_state (k : Dynamics) (s : State C) :
    ∃ (u : Care) (n : ℕ), let xs := (u, Choice.respite) :: recovery u n
      Feasible k s xs ∧ (outcome k s xs).craving = 0 ∧
      Enabled (outcome k s xs) Care.unaided (.resist 0) ∧
      (outcome k s xs).standing = s.standing := by
  let u : Care := ⟨1, ⟨1, by norm_num⟩⟩
  let t := advance k s u .respite
  have ready : u.barrier t.craving < t.reserve := by
    simp [u, t, advance, Care.barrier]
    linarith [s.reserve_nonneg]
  obtain ⟨can, clear, free, standing⟩ := recovery_by_horizon k t u ready
  exact ⟨u, horizon k t, ⟨trivial, can⟩, clear, free, standing⟩

namespace Witnesses

def dynamics : Dynamics := ⟨1, 2, by norm_num, by norm_num⟩

def boundAgent : State Unit := ⟨6, 2, by norm_num, by norm_num, (1, Set.univ)⟩

def combinedCare : Care := ⟨2, ⟨1 / 2, by norm_num⟩⟩

/-- The event records a known wrong by an identified person. Its local control
assessment can be compared for two specified alternatives. -/
def recordedRefusal : ActionHistory Unit Unit where
  actor := fun _ => some ()
  wrongful := fun _ => True
  understood := fun _ => True
  effectiveControl := fun _ => 1

/-- One exposure closes the exit that costs two delay units while leaving the
immediate exit open. The recorded refusal loses its control basis only for the
more demanding alternative. -/
theorem selective_erosion_before_entrapment :
    let early : State Unit := ⟨1, 4, by norm_num, by norm_num, (1, Set.univ)⟩
    let later := afterBouts dynamics early 1
    (refusalHistory recordedRefusal (fun _ => (0, 2)) dynamics early).CulpableFor () () ∧
      ¬ (refusalHistory recordedRefusal (fun _ => (0, 2)) dynamics later).CulpableFor () () ∧
      (refusalHistory recordedRefusal (fun _ => (0, 0)) dynamics later).CulpableFor () () ∧
      later.standing = early.standing := by
  simp only [culpable_refusal_iff, plan_iff]
  norm_num [recordedRefusal, ActionHistory.CulpableFor, afterBouts, dynamics]

/-- Each intervention alone leaves the exit shut. Together they open it with
one unit of spare reserve. The same offer still permits continued indulgence. -/
theorem two_interventions_leave_a_choice :
    Trapped boundAgent ∧
    ¬ Enabled boundAgent { combinedCare with support := 0 } (.resist 0) ∧
    ¬ Enabled boundAgent { combinedCare with separation := Care.unaided.separation } (.resist 0) ∧
    Feasible dynamics boundAgent (recovery combinedCare 3) ∧
    (outcome dynamics boundAgent (recovery combinedCare 3)).craving = 0 ∧
    Feasible dynamics boundAgent (List.replicate 3 (combinedCare, Choice.indulge)) ∧
    (outcome dynamics boundAgent (List.replicate 3 (combinedCare, Choice.indulge))).craving = 9 := by
  have ready : combinedCare.barrier boundAgent.craving < boundAgent.reserve := by
    norm_num [combinedCare, boundAgent, Care.barrier]
  obtain ⟨can, clear, _⟩ := recovery_run dynamics boundAgent combinedCare ready 3
  obtain ⟨other, more⟩ := indulgence_run dynamics boundAgent combinedCare 3
  refine ⟨by norm_num [Trapped, boundAgent], ?_, ?_, can, ?_, other, ?_⟩
  · norm_num [Enabled, Care.barrier, combinedCare, boundAgent]
  · norm_num [Enabled, Care.barrier, combinedCare, Care.unaided, boundAgent]
  · norm_num [dynamics, boundAgent] at clear
    exact clear
  · rw [more]
    norm_num [afterBouts, dynamics, boundAgent]

/-- Equal craving and reserve already close the last unaided exit, while the
strict trap inequality has yet to hold. Full worth and claims persist along
both the worsening branch and the assisted branch of the same person's history. -/
theorem boundary_and_full_standing :
    let boundary := { boundAgent with craving := 2, craving_nonneg := by norm_num }
    ¬ Trapped boundary ∧ alternatives dynamics boundary = ∅ ∧
      ∀ xs : List Visit, FullAt 1 Set.univ (outcome dynamics boundary xs).standing := by
  dsimp only
  refine ⟨by norm_num [Trapped, boundAgent], (alternatives_empty_iff ..).mpr (by norm_num [boundAgent]),
    fun xs => ?_⟩
  rw [outcome_standing]
  exact ⟨rfl, Set.Subset.rfl⟩

end Witnesses

end

end DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
