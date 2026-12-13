import DDF.Foundations.DynamicalSystemsAndControl
import DDF.CorruptionAndFormation.HumanDevelopmentalStages
import Mathlib.Topology.Order.IntermediateValue

/-!
# Developmental morphogenesis and canalization

A Waddington landscape has two wells on a real state axis. At each discrete
visit the potential is frozen while a continuous path traverses it. The left
well deepens with age. Support raises the floor of the right well towards the
common saddle, reducing the energy needed to return.

Inputs are measured in energy units. The response law crosses whenever a path
fits strictly inside the available budget. Equality therefore leaves the
branch unchanged. Each visit starts at its current well floor.
-/

namespace DDF.Biology.DevelopmentalMorphogenesisAndCanalization

open Set
open scoped NNReal
open DDF.Foundations.DynamicalSystemsAndControl (V freeEnergy zero_field_energy_gap)
open DDF.CorruptionAndFormation.HumanDevelopmentalStages (Calendar Phase)

noncomputable section

inductive Branch where
  | healthy
  | impaired
  deriving DecidableEq

open Branch

def Branch.site : Branch → ℝ
  | healthy => -1
  | impaired => 1

def Branch.opposite : Branch → Branch
  | healthy => impaired
  | impaired => healthy

structure Landscape where
  barrier : ℕ → ℝ
  barrier_pos : ∀ t, 0 < barrier t
  deepens : Monotone barrier
  returnDepth : ℕ → ℝ
  return_pos : ∀ t, 0 < returnDepth t

/-- A stage calendar permits long plateaus between successive onsets. -/
def stageLandscape (cal : Calendar) (b : Phase → ℝ) (hb : ∀ p, 0 < b p)
    (hm : Monotone b) (r : ℝ) (hr : 0 < r) : Landscape where
  barrier t := b (cal.phaseAt t)
  barrier_pos t := hb (cal.phaseAt t)
  deepens := hm.comp cal.phase_monotone
  returnDepth _ := r
  return_pos _ := hr

variable (L : Landscape)

/-- Support can flatten the impaired well, with zero as its residual depth. -/
def returnBarrier (t : ℕ) (a : ℝ≥0) : ℝ := max 0 (L.returnDepth t - a)

def depth (t : ℕ) (a : ℝ≥0) : Branch → ℝ
  | healthy => L.barrier t
  | impaired => returnBarrier L t a

/-- Both halves use the zero-field quartic, joined at the saddle at zero. -/
def potential (t : ℕ) (a : ℝ≥0) (x : ℝ) : ℝ :=
  L.barrier t * (4 * V 0 (min x 0)) + returnBarrier L t a * (4 * V 0 (max x 0))

theorem potential_continuous (t : ℕ) (a : ℝ≥0) : Continuous (potential L t a) := by
  unfold potential V freeEnergy
  fun_prop

private theorem left_profile (t : ℕ) (a : ℝ≥0) {x : ℝ} (hx : x ≤ 0) :
    potential L t a x = L.barrier t * (4 * V 0 x) := by
  simp [potential, min_eq_left hx, max_eq_right hx, V, freeEnergy]

private theorem right_profile (t : ℕ) (a : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    potential L t a x = returnBarrier L t a * (4 * V 0 x) := by
  simp [potential, min_eq_right hx, max_eq_left hx, V, freeEnergy]

/-- In either basin the excess over its floor is a nonnegative square. -/
theorem basin_energy_gap (t : ℕ) (a : ℝ≥0) (x : ℝ) :
    let b := if x ≤ 0 then healthy else impaired
    potential L t a x + depth L t a b = depth L t a b * (x ^ 2 - 1) ^ 2 := by
  have h := zero_field_energy_gap x
  by_cases hx : x ≤ 0
  · simp only [ite_eq_left hx, depth, left_profile L t a hx]
    linear_combination (4 * L.barrier t) * h
  · simp only [ite_eq_right hx, depth, right_profile L t a (le_of_not_ge hx)]
    linear_combination (4 * returnBarrier L t a) * h

private theorem saddle_energy (t : ℕ) (a : ℝ≥0) : potential L t a 0 = 0 := by
  norm_num [potential, V, freeEnergy]

private theorem floor_energy (t : ℕ) (a : ℝ≥0) (b : Branch) :
    potential L t a b.site = -depth L t a b := by
  cases b <;> norm_num [potential, Branch.site, depth, V, freeEnergy]

private theorem below_saddle (t : ℕ) (a : ℝ≥0) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    potential L t a x ≤ 0 := by
  have hx₂ : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have hp : 4 * V 0 x ≤ 0 := by
    unfold V freeEnergy
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 - x ^ 2 by linarith)]
  rcases le_total x 0 with h | h
  · rw [left_profile L t a h]
    exact mul_nonpos_of_nonneg_of_nonpos (L.barrier_pos t).le hp
  · rw [right_profile L t a h]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hp

/-- The budget bounds the energy rise above the starting well along the entire path. -/
def CanCross (t : ℕ) (a : ℝ≥0) (b : Branch) (budget : ℝ) : Prop :=
  ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = b.site ∧ γ 1 = b.opposite.site ∧
    ∀ u ∈ Icc (0 : ℝ) 1, potential L t a (γ u) - potential L t a b.site < budget

private theorem hits_saddle (b : Branch) {γ : ℝ → ℝ} (hc : ContinuousOn γ (Icc 0 1))
    (h₀ : γ 0 = b.site) (h₁ : γ 1 = b.opposite.site) : ∃ u ∈ Icc (0 : ℝ) 1, γ u = 0 := by
  cases b with
  | healthy =>
    apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc
    rw [h₀, h₁]
    norm_num [Branch.site, Branch.opposite]
  | impaired =>
    apply intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc
    rw [h₀, h₁]
    norm_num [Branch.site, Branch.opposite]

/-- Even a partial excursion from the healthy floor stays strictly on its side
of the saddle when the path has less energy than the barrier. -/
theorem subthreshold_path_stays (t : ℕ) (a : ℝ≥0) {γ : ℝ → ℝ} {δ : ℝ}
    (hc : ContinuousOn γ (Icc 0 1)) (h₀ : γ 0 = healthy.site)
    (small : |δ| < L.barrier t)
    (bounded : ∀ u ∈ Icc (0 : ℝ) 1, potential L t a (γ u) - potential L t a healthy.site ≤ |δ|) :
    ∀ u ∈ Icc (0 : ℝ) 1, γ u < 0 := by
  intro u hu
  by_contra! h
  have hc' : ContinuousOn γ (Icc 0 u) := hc.mono (Icc_subset_Icc_right hu.2)
  have hz : (0 : ℝ) ∈ Icc (γ 0) (γ u) := ⟨by rw [h₀]; norm_num [Branch.site], h⟩
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hu.1 hc' hz
  have hcost := bounded v ⟨hv.1, hv.2.trans hu.2⟩
  rw [heq, saddle_energy, floor_energy] at hcost
  change 0 - -L.barrier t ≤ |δ| at hcost
  linarith

/-- Every crossing visits the saddle and the straight segment attains its height. -/
theorem canCross_iff (t : ℕ) (a : ℝ≥0) (b : Branch) (budget : ℝ) :
    CanCross L t a b budget ↔ depth L t a b < budget := by
  constructor
  · rintro ⟨γ, hc, h₀, h₁, hbudget⟩
    obtain ⟨u, hu, hz⟩ := hits_saddle b hc h₀ h₁
    simpa [hz, saddle_energy, floor_energy] using hbudget u hu
  · intro h
    let γ : ℝ → ℝ := fun u => (1 - u) * b.site + u * b.opposite.site
    refine ⟨γ, by dsimp [γ]; fun_prop, by simp [γ], by simp [γ], ?_⟩
    intro u hu
    have hseg : γ u ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨hu₀, hu₁⟩ := hu
      cases b <;> constructor <;> dsimp [γ, Branch.site, Branch.opposite] <;> linarith
    rw [floor_energy]
    linarith [below_saddle L t a hseg]

/-- For a fixed signed impulse, these are precisely the susceptible visits. -/
def criticalWindow (δ : ℝ) : Set ℕ := {t | L.barrier t < |δ|}

/-- Once a visit is protected, every later visit is protected from the same impulse. -/
theorem window_is_initial (δ : ℝ) {s t : ℕ} (hst : s ≤ t)
    (ht : t ∈ criticalWindow L δ) : s ∈ criticalWindow L δ :=
  lt_of_le_of_lt (L.deepens hst) ht

/-- If protection occurs at any visit, susceptibility ends exactly at the first such visit. -/
theorem critical_window_cutoff (δ : ℝ) (h : ∃ t, |δ| ≤ L.barrier t) :
    ∃ k, criticalWindow L δ = Iio k ∧ |δ| ≤ L.barrier k := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  ext t
  change L.barrier t < |δ| ↔ t < Nat.find h
  constructor
  · intro ht
    by_contra! hle
    exact ht.not_ge ((Nat.find_spec h).trans (L.deepens hle))
  · intro ht
    exact lt_of_not_ge (Nat.find_min h ht)

/-- A strict increase between two stage depths gives a separating impulse at their onsets. -/
theorem stage_window_witness (cal : Calendar) (b : Phase → ℝ) (hb : ∀ p, 0 < b p)
    (hm : Monotone b) (r : ℝ) (hr : 0 < r) {p q : Phase} (hpq : b p < b q) :
    ∃ δ : ℝ, cal.onset p ∈ criticalWindow (stageLandscape cal b hb hm r hr) δ ∧
      |δ| < (stageLandscape cal b hb hm r hr).barrier (cal.onset q) := by
  refine ⟨(b p + b q) / 2, ?_⟩
  change b (cal.phaseAt (cal.onset p)) < |(b p + b q) / 2| ∧
    |(b p + b q) / 2| < b (cal.phaseAt (cal.onset q))
  rw [cal.phase_at_onset, cal.phase_at_onset, abs_of_pos (by linarith [hb p])]
  constructor <;> linarith

structure Input where
  shock : ℝ
  effort : ℝ≥0
  support : ℝ≥0

/-- At a healthy floor the shock drives the response. At an impaired floor
the directed recovery effort drives it, in the landscape modified by support. -/
def step (t : ℕ) (i : Input) (b : Branch) : Branch := by
  classical
  let budget : ℝ := match b with
    | healthy => |i.shock|
    | impaired => i.effort
  exact if CanCross L t i.support b budget then b.opposite else b

theorem healthy_step (t : ℕ) (i : Input) :
    step L t i healthy = if L.barrier t < |i.shock| then impaired else healthy := by
  simp [step, canCross_iff, depth, Branch.opposite]

theorem impaired_step (t : ℕ) (i : Input) :
    step L t i impaired =
      if returnBarrier L t i.support < i.effort then healthy else impaired := by
  simp [step, canCross_iff, depth, Branch.opposite]

/-- A pulse inside the critical window changes branch. At or below threshold the well holds. -/
theorem critical_period_switch {s t : ℕ} (i : Input) (hs : s ∈ criticalWindow L i.shock)
    (ht : |i.shock| ≤ L.barrier t) :
    s < t ∧ step L s i healthy = impaired ∧ ∀ u ≥ t, step L u i healthy = healthy := by
  change L.barrier s < |i.shock| at hs
  refine ⟨lt_of_not_ge (fun h => hs.not_ge (ht.trans (L.deepens h))), ?_, ?_⟩
  · simp [healthy_step, hs]
  · intro u htu
    simp [healthy_step, not_lt.mpr (ht.trans (L.deepens htu))]

/-- The trace at elapsed time zero starts at absolute visit `start`. -/
def trajectory (L : Landscape) (input : ℕ → Input) (start : ℕ) (initial : Branch) : ℕ → Branch
  | 0 => initial
  | n + 1 => step L (start + n) (input (start + n)) (trajectory L input start initial n)

/-- Exact finite-horizon canalization criterion, allowing either sign at each visit. -/
theorem canalization_stability (input : ℕ → Input) (start n : ℕ) :
    (∀ k ≤ n, trajectory L input start healthy k = healthy) ↔
      ∀ k < n, |(input (start + k)).shock| ≤ L.barrier (start + k) := by
  constructor
  · intro stays k hk
    have next := stays (k + 1) hk
    rw [trajectory, stays k (Nat.le_of_lt hk), healthy_step] at next
    by_contra! h
    simp [h] at next
  · intro safe k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [trajectory, ih (by omega), healthy_step, ite_eq_right (not_lt.mpr (safe k (by omega)))]

/-- A uniform bound below the initial barrier protects an arbitrarily long trajectory. -/
theorem bounded_forcing_stays (input : ℕ → Input) (start : ℕ) {M : ℝ}
    (hm : M < L.barrier start) (bounded : ∀ u ≥ start, |(input u).shock| ≤ M) (n : ℕ) :
    trajectory L input start healthy n = healthy := by
  apply (canalization_stability L input start n).2 _ n le_rfl
  intro k _
  have hle : start ≤ start + k := Nat.le_add_right _ _
  exact (bounded _ hle).trans (hm.le.trans (L.deepens hle))

/-- The support and effort budgets for one return are jointly sharp.
Spending the two caps witnesses sufficiency. -/
theorem assisted_reachability_iff (t : ℕ) (A E : ℝ≥0) :
    (∃ a ≤ A, ∃ e ≤ E, CanCross L t a impaired (e : ℝ)) ↔
      0 < (E : ℝ) ∧ L.returnDepth t < (A : ℝ) + E := by
  constructor
  · rintro ⟨a, ha, e, he, h⟩
    have hd := (canCross_iff L t a impaired e).mp h
    change max 0 (L.returnDepth t - a) < (e : ℝ) at hd
    obtain ⟨hp, hsum⟩ := max_lt_iff.mp hd
    have ha' : (a : ℝ) ≤ A := ha
    have he' : (e : ℝ) ≤ E := he
    exact ⟨hp.trans_le he', by linarith⟩
  · rintro ⟨hpos, htotal⟩
    refine ⟨A, le_rfl, E, le_rfl, (canCross_iff L t A impaired E).2 ?_⟩
    exact max_lt_iff.mpr ⟨hpos, by linarith⟩

/-- A single assisted return initiates a healthy trajectory for as long as
subsequent shocks stay below the current barriers. The same effort alone fails. -/
theorem recanalization_assistance (input : ℕ → Input) (start : ℕ)
    (he : 0 < ((input start).effort : ℝ))
    (halone : ((input start).effort : ℝ) ≤ L.returnDepth start)
    (ha : L.returnDepth start < ((input start).support : ℝ) + (input start).effort)
    (safe : ∀ u > start, |(input u).shock| ≤ L.barrier u) :
    returnBarrier L start (input start).support < returnBarrier L start 0 ∧
    step L start { input start with support := 0 } impaired = impaired ∧
    ∀ n, trajectory L input start impaired (n + 1) = healthy := by
  have hz : returnBarrier L start 0 = L.returnDepth start := by
    simp [returnBarrier, (L.return_pos start).le]
  have hcross : returnBarrier L start (input start).support < (input start).effort :=
    max_lt_iff.mpr ⟨he, by linarith⟩
  refine ⟨hcross.trans_le (halone.trans hz.ge), ?_, ?_⟩
  · simp [impaired_step, hz, not_lt.mpr halone]
  · intro n
    induction n with
    | zero => simp [trajectory, impaired_step, hcross]
    | succ n ih =>
      rw [trajectory, ih, healthy_step, ite_eq_right (not_lt.mpr (safe _ (by omega)))]

/-! ## Explicit trajectories and sharp boundaries -/

/-- The healthy barrier rises by one unit per visit, with a fixed return depth of four. -/
def affineLandscape : Landscape where
  barrier t := (t : ℝ) + 1
  barrier_pos t := by positivity
  deepens := by
    intro s t h
    exact add_le_add_left (Nat.cast_le.mpr h : (s : ℝ) ≤ t) 1
  returnDepth _ := 4
  return_pos _ := by norm_num

/-- The shock occurs at the first visit and the only recovery effort at the second. -/
def twoVisitInput (a : ℝ≥0) : ℕ → Input
  | 0 => ⟨-2, 0, 0⟩
  | 1 => ⟨0, 2, a⟩
  | _ + 2 => ⟨0, 0, 0⟩

/-- The same negative pulse escapes at visit zero, ties at visit one and is
strictly subthreshold thereafter. Its critical window is a singleton. -/
theorem singleton_window :
    criticalWindow affineLandscape (-2) = {0} ∧
    |(-2 : ℝ)| = affineLandscape.barrier 1 ∧
    ∀ t ≥ 2, |(-2 : ℝ)| < affineLandscape.barrier t := by
  refine ⟨?_, by norm_num [affineLandscape], ?_⟩
  · ext t
    change (t : ℝ) + 1 < |(-2 : ℝ)| ↔ t = 0
    cases t with
    | zero => norm_num
    | succ k => norm_num [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro t ht
    have h : (2 : ℝ) ≤ t := by exact_mod_cast ht
    norm_num [affineLandscape]
    linarith

/-- Three support units reverse the early escape. Removing support while
preserving every shock and effort leaves the trajectory impaired indefinitely. -/
theorem assisted_and_unassisted_traces :
    (∀ a, trajectory affineLandscape (twoVisitInput a) 0 healthy 1 = impaired) ∧
    ∀ n, trajectory affineLandscape (twoVisitInput 3) 0 healthy (n + 2) = healthy ∧
      trajectory affineLandscape (twoVisitInput 0) 0 healthy (n + 2) = impaired := by
  have escape (a : ℝ≥0) : trajectory affineLandscape (twoVisitInput a) 0 healthy 1 = impaired := by
    norm_num [trajectory, twoVisitInput, healthy_step, affineLandscape]
  refine ⟨escape, ?_⟩
  intro n
  induction n with
  | zero =>
    change step _ 1 _ (trajectory _ _ _ _ 1) = _ ∧ step _ 1 _ (trajectory _ _ _ _ 1) = _
    rw [escape, escape]
    norm_num [twoVisitInput, impaired_step, returnBarrier, affineLandscape]
  | succ n ih =>
    obtain ⟨hh, hi⟩ := ih
    change step _ (0 + (n + 2)) _ (trajectory _ _ _ _ (n + 2)) = _ ∧
      step _ (0 + (n + 2)) _ (trajectory _ _ _ _ (n + 2)) = _
    rw [hh, hi]
    simp [twoVisitInput, healthy_step, impaired_step, returnBarrier, affineLandscape]
    positivity

/-- At combined budget equal to the depth, the positive effort still cannot
cross. Flattening the return well also cannot produce a strict crossing at zero effort. -/
theorem boundary_countermodels (t : ℕ) :
    (¬ ∃ a ≤ (2 : ℝ≥0), ∃ e ≤ (2 : ℝ≥0), CanCross affineLandscape t a impaired e) ∧
    (¬ CanCross affineLandscape t 4 impaired 0) := by
  rw [assisted_reachability_iff]
  norm_num [canCross_iff, depth, returnBarrier, affineLandscape]

end

end DDF.Biology.DevelopmentalMorphogenesisAndCanalization
