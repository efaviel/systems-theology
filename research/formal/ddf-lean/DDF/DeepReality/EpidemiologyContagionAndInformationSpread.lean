import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.FieldSimp

/-!
# Contagion in a closed population

The mass-action SIR equations track susceptible, active and removed mass.
For a rumor these pools count potential spreaders, current spreaders and people
who no longer transmit it. In a moral contagion model the transmitted quantity
is a specified behavior. All three compartments use the same population units.

The reproduction threshold controls the sign of the active derivative. Its
fractional form measures depletion relative to the initial susceptible pool.
Continuous paths and forward Euler paths share the same instantaneous flows.
-/

namespace DDF.DeepReality.EpidemiologyContagionAndInformationSpread

open Set

noncomputable section

structure Rates where
  β : ℝ
  γ : ℝ
  β_pos : 0 < β
  γ_pos : 0 < γ

@[ext] structure State where
  S : ℝ
  I : ℝ
  R : ℝ

def State.total (x : State) : ℝ := x.S + x.I + x.R

/-- A feasible allocation of a fixed population. -/
structure Feasible (N : ℝ) (x : State) : Prop where
  susceptible : 0 ≤ x.S
  active : 0 ≤ x.I
  removed : 0 ≤ x.R
  population : x.total = N

variable (p : Rates)

def incidence (x : State) : ℝ := p.β * x.S * x.I

def removal (x : State) : ℝ := p.γ * x.I

def flow (x : State) : State :=
  ⟨-incidence p x, incidence p x - removal p x, removal p x⟩

def effective (S : ℝ) : ℝ := p.β * S / p.γ

/-- Basic reproduction number at the reference susceptible mass. -/
def basic (S₀ : ℝ) : ℝ := effective p S₀

def cutoff : ℝ := p.γ / p.β

def criticalFraction (S₀ : ℝ) : ℝ := 1 - 1 / basic p S₀

def depletedFraction (S₀ S : ℝ) : ℝ := 1 - S / S₀

theorem flow_balance (x : State) : (flow p x).total = 0 := by
  unfold State.total flow
  ring

theorem active_factor (x : State) : (flow p x).I = (p.β * x.S - p.γ) * x.I := by
  unfold flow incidence removal
  ring

theorem growth_iff (x : State) (hi : 0 < x.I) :
    0 < (flow p x).I ↔ 1 < effective p x.S := by
  rw [active_factor, mul_pos_iff_of_pos_right hi, sub_pos, effective, lt_div_iff₀ p.γ_pos,
    one_mul]

theorem decay_iff (x : State) (hi : 0 < x.I) :
    (flow p x).I < 0 ↔ x.S < cutoff p := by
  rw [active_factor, mul_neg_iff, cutoff, lt_div_iff₀ p.β_pos, mul_comm x.S]
  simp [hi, hi.not_gt, sub_neg]

theorem stationary_active_iff (x : State) :
    (flow p x).I = 0 ↔ effective p x.S = 1 ∨ x.I = 0 := by
  rw [active_factor, mul_eq_zero, sub_eq_zero, effective, div_eq_iff p.γ_pos.ne', one_mul]

theorem active_nonpos (x : State) (hi : 0 ≤ x.I) (hs : x.S ≤ cutoff p) :
    (flow p x).I ≤ 0 := by
  have h := (le_div_iff₀ p.β_pos).mp hs
  rw [active_factor]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by simpa [mul_comm] using h)) hi

theorem susceptible_nonpos (x : State) (hs : 0 ≤ x.S) (hi : 0 ≤ x.I) :
    (flow p x).S ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (mul_nonneg p.β_pos.le hs) hi)

theorem basic_pos {S₀ : ℝ} (h₀ : 0 < S₀) : 0 < basic p S₀ :=
  div_pos (mul_pos p.β_pos h₀) p.γ_pos

theorem reciprocal_basic {S₀ : ℝ} (h₀ : 0 < S₀) :
    1 / basic p S₀ = cutoff p / S₀ := by
  unfold basic effective cutoff
  field_simp [p.β_pos.ne', p.γ_pos.ne', h₀.ne']

/-- Strictly exceeding the fractional threshold is equivalent to strict decline
of an active outbreak. Equality is the zero-slope boundary. -/
theorem decay_iff_depletion {S₀ : ℝ} (h₀ : 0 < S₀) (x : State) (hi : 0 < x.I) :
    (flow p x).I < 0 ↔ criticalFraction p S₀ < depletedFraction S₀ x.S := by
  rw [decay_iff p x hi, criticalFraction, reciprocal_basic p h₀, depletedFraction,
    sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right h₀]

theorem criticalFraction_pos_iff {S₀ : ℝ} (h₀ : 0 < S₀) :
    0 < criticalFraction p S₀ ↔ 1 < basic p S₀ := by
  rw [criticalFraction, sub_pos, div_lt_iff₀ (basic_pos p h₀), one_mul]

theorem criticalFraction_eq_iff {S₀ : ℝ} (h₀ : 0 < S₀) (S : ℝ) :
    criticalFraction p S₀ = depletedFraction S₀ S ↔ effective p S = 1 := by
  have hc : effective p S = 1 ↔ cutoff p = S := by
    rw [effective, div_eq_iff p.γ_pos.ne', one_mul, cutoff, div_eq_iff p.β_pos.ne', mul_comm S]
    exact eq_comm
  rw [hc, criticalFraction, reciprocal_basic p h₀, depletedFraction]
  constructor
  · intro heq
    have hdiv : cutoff p / S₀ = S / S₀ := by linarith
    simpa [h₀.ne'] using congrArg (fun z : ℝ => z * S₀) hdiv
  · intro heq
    rw [heq]

/-! ## Continuous trajectories -/

/-- Derivatives are taken within the time domain, allowing one-sided endpoints. -/
structure SolutionOn (d : Set ℝ) (u : ℝ → State) : Prop where
  susceptible : ∀ t ∈ d, HasDerivWithinAt (fun s => (u s).S) (flow p (u t)).S d t
  active : ∀ t ∈ d, HasDerivWithinAt (fun s => (u s).I) (flow p (u t)).I d t
  removed : ∀ t ∈ d, HasDerivWithinAt (fun s => (u s).R) (flow p (u t)).R d t

/-- A scalar equation `f' = q f` transports values by a positive factor.
This includes the boundary value zero without taking a logarithm of `f`. -/
private theorem linear_transport {d : Set ℝ} (hd : Convex ℝ d) {f q : ℝ → ℝ}
    (hq : DifferentiableOn ℝ q d) (hf : ∀ s ∈ d, HasDerivWithinAt f (q s * f s) d s)
    {a t : ℝ} (ha : a ∈ d) (ht : t ∈ d) : ∃ m : ℝ, 0 < m ∧ f t = f a * m := by
  obtain ⟨Q, hQ⟩ := hd.exists_forall_hasDerivWithinAt hq
  let F s := f s * Real.exp (-Q s)
  have hF s (hs : s ∈ d) : HasDerivWithinAt F 0 d s := by
    apply ((hf s hs).mul (hQ s hs).neg.exp).congr_deriv
    change q s * f s * Real.exp (-Q s) + f s * (Real.exp (-Q s) * -q s) = 0
    ring
  have bound := hd.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hF (by simp) ha ht
  have heq : F t = F a := by simpa [sub_eq_zero] using bound
  refine ⟨Real.exp (-Q a) / Real.exp (-Q t), div_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  rw [← mul_div_assoc, eq_div_iff (Real.exp_pos _).ne']
  exact heq

namespace SolutionOn

variable {p} {d : Set ℝ} {u : ℝ → State} (sol : SolutionOn p d u)
include sol

theorem restrict {e : Set ℝ} (he : e ⊆ d) : SolutionOn p e u where
  susceptible t ht := (sol.susceptible t (he ht)).mono he
  active t ht := (sol.active t (he ht)).mono he
  removed t ht := (sol.removed t (he ht)).mono he

theorem total_deriv {t : ℝ} (ht : t ∈ d) :
    HasDerivWithinAt (fun s => (u s).total) 0 d t := by
  change HasDerivWithinAt (fun s => (u s).S + (u s).I + (u s).R) 0 d t
  exact (((sol.susceptible t ht).add (sol.active t ht)).add (sol.removed t ht)).congr_deriv
    (flow_balance p (u t))

/-- The population at any reference time determines it throughout the interval. -/
theorem conservation (hd : Convex ℝ d) {a t N : ℝ} (ha : a ∈ d) (ht : t ∈ d)
    (hN : (u a).total = N) : (u t).total = N := by
  have bound := hd.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs => sol.total_deriv hs) (by simp) ha ht
  have heq : (u t).total = (u a).total := by simpa [sub_eq_zero] using bound
  exact heq.trans hN

theorem epidemic_threshold {t : ℝ} (ht : t ∈ d) (hu : UniqueDiffWithinAt ℝ d t)
    (hi : 0 < (u t).I) :
    0 < derivWithin (fun s => (u s).I) d t ↔ 1 < effective p (u t).S := by
  rw [(sol.active t ht).derivWithin hu, growth_iff p (u t) hi]

theorem susceptible_transport (hd : Convex ℝ d) {a t : ℝ} (ha : a ∈ d) (ht : t ∈ d) :
    ∃ m : ℝ, 0 < m ∧ (u t).S = (u a).S * m := by
  apply linear_transport hd (q := fun s => -p.β * (u s).I)
    (fun s hs => ((sol.active s hs).const_mul (-p.β)).differentiableWithinAt) _ ha ht
  intro s hs
  apply (sol.susceptible s hs).congr_deriv
  unfold flow incidence
  ring

theorem active_transport (hd : Convex ℝ d) {a t : ℝ} (ha : a ∈ d) (ht : t ∈ d) :
    ∃ m : ℝ, 0 < m ∧ (u t).I = (u a).I * m := by
  apply linear_transport hd (q := fun s => p.β * (u s).S - p.γ)
    (fun s hs => (((sol.susceptible s hs).const_mul p.β).sub_const p.γ).differentiableWithinAt)
    _ ha ht
  exact fun s hs => (sol.active s hs).congr_deriv (active_factor p (u s))

theorem pools_nonnegative (hd : Convex ℝ d) {a : ℝ} (ha : a ∈ d)
    (hs : 0 ≤ (u a).S) (hi : 0 ≤ (u a).I) :
    (∀ t ∈ d, 0 ≤ (u t).S) ∧ (∀ t ∈ d, 0 ≤ (u t).I) := by
  constructor
  · intro t ht
    obtain ⟨m, hm, heq⟩ := sol.susceptible_transport hd ha ht
    exact heq ▸ mul_nonneg hs hm.le
  · intro t ht
    obtain ⟨m, hm, heq⟩ := sol.active_transport hd ha ht
    exact heq ▸ mul_nonneg hi hm.le

theorem susceptible_antitone (hd : Convex ℝ d) {a : ℝ} (ha : a ∈ d)
    (hs₀ : 0 ≤ (u a).S) (hi₀ : 0 ≤ (u a).I) : AntitoneOn (fun t => (u t).S) d := by
  obtain ⟨hs, hi⟩ := sol.pools_nonnegative hd ha hs₀ hi₀
  apply antitoneOn_of_hasDerivWithinAt_nonpos hd
    (fun t ht => (sol.susceptible t ht).continuousWithinAt)
    (fun t ht => (sol.susceptible t (interior_subset ht)).mono interior_subset)
  exact fun t ht => susceptible_nonpos p (u t) (hs t (interior_subset ht))
    (hi t (interior_subset ht))

theorem susceptible_strictAnti (hd : Convex ℝ d) {a : ℝ} (ha : a ∈ d)
    (hs : 0 < (u a).S) (hi : 0 < (u a).I) : StrictAntiOn (fun t => (u t).S) d := by
  apply strictAntiOn_of_hasDerivWithinAt_neg hd (fun t ht => (sol.susceptible t ht).continuousWithinAt)
    (fun t ht => (sol.susceptible t (interior_subset ht)).mono interior_subset)
  intro t ht
  obtain ⟨m, hm, hS⟩ := sol.susceptible_transport hd ha (interior_subset ht)
  obtain ⟨k, hk, hI⟩ := sol.active_transport hd ha (interior_subset ht)
  exact neg_lt_zero.mpr (mul_pos (mul_pos p.β_pos (hS ▸ mul_pos hs hm)) (hI ▸ mul_pos hi hk))

theorem removed_monotone (hd : Convex ℝ d) (hi : ∀ t ∈ d, 0 ≤ (u t).I) :
    MonotoneOn (fun t => (u t).R) d := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg hd (fun t ht => (sol.removed t ht).continuousWithinAt)
    (fun t ht => (sol.removed t (interior_subset ht)).mono interior_subset)
  exact fun t ht => mul_nonneg p.γ_pos.le (hi t (interior_subset ht))

/-- All three masses stay feasible forward in time from one feasible allocation. -/
theorem feasible_after (hd : Convex ℝ d) {a t N : ℝ} (ha : a ∈ d) (ht : t ∈ d)
    (hat : a ≤ t) (hx : Feasible N (u a)) : Feasible N (u t) := by
  obtain ⟨hs, hi⟩ := sol.pools_nonnegative hd ha hx.susceptible hx.active
  exact ⟨hs t ht, hi t ht, hx.removed.trans (sol.removed_monotone hd hi ha ht hat),
    sol.conservation hd ha ht hx.population⟩

theorem active_antitone_after (hd : Convex ℝ d) {a : ℝ} (ha : a ∈ d) (hs : 0 ≤ (u a).S)
    (hi : 0 ≤ (u a).I) (hcut : (u a).S ≤ cutoff p) :
    AntitoneOn (fun t => (u t).I) (d ∩ Ici a) := by
  have sub := sol.restrict (inter_subset_left (t := Ici a) : d ∩ Ici a ⊆ d)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (hd.inter (convex_Ici a))
    (fun t ht => (sub.active t ht).continuousWithinAt)
    (fun t ht => (sub.active t (interior_subset ht)).mono interior_subset)
  intro t ht
  obtain ⟨htd, hat⟩ := interior_subset ht
  exact active_nonpos p (u t) ((sol.pools_nonnegative hd ha hs hi).2 t htd)
    ((sol.susceptible_antitone hd ha hs hi ha htd hat).trans hcut)

theorem active_strictAnti_after (hd : Convex ℝ d) {a : ℝ} (ha : a ∈ d) (hs : 0 ≤ (u a).S)
    (hcut : (u a).S < cutoff p) (hseed : 0 < (u a).I) :
    StrictAntiOn (fun t => (u t).I) (d ∩ Ici a) := by
  have sub := sol.restrict (inter_subset_left (t := Ici a) : d ∩ Ici a ⊆ d)
  apply strictAntiOn_of_hasDerivWithinAt_neg (hd.inter (convex_Ici a))
    (fun t ht => (sub.active t ht).continuousWithinAt)
    (fun t ht => (sub.active t (interior_subset ht)).mono interior_subset)
  intro t ht
  obtain ⟨htd, hat⟩ := interior_subset ht
  obtain ⟨m, hm, heq⟩ := sol.active_transport hd ha htd
  exact (decay_iff p _ (heq ▸ mul_pos hseed hm)).mpr
    ((sol.susceptible_antitone hd ha hs hseed.le ha htd hat).trans_lt hcut)

end SolutionOn

/-! ## Discrete trajectories -/

/-- One simultaneous forward Euler step of duration `h`. -/
def step (h : ℝ) (x : State) : State :=
  ⟨x.S - h * incidence p x, x.I + h * (flow p x).I, x.R + h * removal p x⟩

theorem step_total (h : ℝ) (x : State) : (step p h x).total = x.total := by
  unfold step State.total flow
  ring

theorem step_growth_iff {h : ℝ} (hh : 0 < h) (x : State) (hi : 0 < x.I) :
    x.I < (step p h x).I ↔ 1 < effective p x.S := by
  change x.I < x.I + h * (flow p x).I ↔ _
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hh, growth_iff p x hi]

theorem step_decay_iff {h : ℝ} (hh : 0 < h) (x : State) (hi : 0 < x.I) :
    (step p h x).I < x.I ↔ x.S < cutoff p := by
  change x.I + h * (flow p x).I < x.I ↔ _
  rw [add_lt_iff_neg_left, mul_neg_iff]
  simp only [hh, hh.not_gt, true_and, false_and, or_false, decay_iff p x hi]

/-- The two bounds ensure that one step can neither spend more susceptible mass
than is present nor remove more than the current active pool. -/
structure StepBounds (N h : ℝ) : Prop where
  duration : 0 ≤ h
  transmission : h * p.β * N ≤ 1
  recovery : h * p.γ ≤ 1

theorem step_feasible {h N : ℝ} (bounds : StepBounds p N h) {x : State}
    (hx : Feasible N x) : Feasible N (step p h x) := by
  have hI : x.I ≤ N := by
    rw [← hx.population, State.total]
    linarith [hx.susceptible, hx.removed]
  have ht : h * p.β * x.I ≤ 1 :=
    (mul_le_mul_of_nonneg_left hI (mul_nonneg bounds.duration p.β_pos.le)).trans bounds.transmission
  have hs : (step p h x).S = x.S * (1 - h * p.β * x.I) := by
    unfold step incidence
    ring
  have hi : (step p h x).I = x.I * (1 - h * p.γ) + h * incidence p x := by
    unfold step flow removal
    ring
  refine ⟨hs ▸ ?_, hi ▸ ?_, ?_, (step_total p h x).trans hx.population⟩
  · exact mul_nonneg hx.susceptible (sub_nonneg.mpr ht)
  · exact add_nonneg (mul_nonneg hx.active (sub_nonneg.mpr bounds.recovery))
      (mul_nonneg bounds.duration (mul_nonneg (mul_nonneg p.β_pos.le hx.susceptible) hx.active))
  · exact add_nonneg hx.removed (mul_nonneg bounds.duration (mul_nonneg p.γ_pos.le hx.active))

/-- Iteration starts at the supplied state, so every discrete path is explicit. -/
def trajectory (h : ℝ) (initial : State) : ℕ → State
  | 0 => initial
  | n + 1 => step p h (trajectory h initial n)

theorem trajectory_total (h : ℝ) (initial : State) (n : ℕ) :
    (trajectory p h initial n).total = initial.total := by
  induction n with
  | zero => rfl
  | succ n ih => exact (step_total p h _).trans ih

theorem trajectory_feasible {h N : ℝ} (bounds : StepBounds p N h) {x : State}
    (hx : Feasible N x) (n : ℕ) : Feasible N (trajectory p h x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact step_feasible p bounds ih

theorem trajectory_susceptible_antitone {h N : ℝ} (bounds : StepBounds p N h) {x : State}
    (hx : Feasible N x) : Antitone (fun n => (trajectory p h x n).S) := by
  apply antitone_nat_of_succ_le
  intro n
  have hn := trajectory_feasible p bounds hx n
  exact sub_le_self _ (mul_nonneg bounds.duration
    (mul_nonneg (mul_nonneg p.β_pos.le hn.susceptible) hn.active))

theorem trajectory_active_antitone_after {h N : ℝ} (bounds : StepBounds p N h) {x : State}
    (hx : Feasible N x) (a : ℕ) (ha : (trajectory p h x a).S ≤ cutoff p) :
    Antitone (fun n => (trajectory p h x (a + n)).I) := by
  apply antitone_nat_of_succ_le
  intro n
  have hn := trajectory_feasible p bounds hx (a + n)
  have hs := trajectory_susceptible_antitone p bounds hx (Nat.le_add_right a n)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos bounds.duration
    (active_nonpos p _ hn.active (hs.trans ha)))

/-! ## Exact examples and boundary cases -/

open DDF.Foundations.DynamicalSystemsAndControl

/-- With no susceptibles, recovery transfers an exponentially decaying active
pool into the removed pool. This is a nonconstant solution whenever `0 < c`. -/
def recoveryPath (N c t : ℝ) : State :=
  ⟨0, decay c p.γ t, N - decay c p.γ t⟩

theorem recoveryPath_solution (N c : ℝ) : SolutionOn p (Ici 0) (recoveryPath p N c) where
  susceptible t _ := by
    simpa [recoveryPath, flow, incidence] using
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  active t _ := by
    simpa [recoveryPath, flow, incidence, removal] using
      (hasDerivAt_decay c p.γ t).hasDerivWithinAt (s := Ici 0)
  removed t _ := by
    simpa [recoveryPath, flow, removal, Pi.sub_def] using
      ((hasDerivAt_const t N).sub (hasDerivAt_decay c p.γ t)).hasDerivWithinAt (s := Ici 0)

theorem recoveryPath_feasible {N c t : ℝ} (hc : 0 < c) (hcN : c ≤ N) (ht : 0 ≤ t) :
    Feasible N (recoveryPath p N c t) := by
  have hle := (strictAnti_decay hc p.γ_pos).antitone ht
  rw [decay_zero] at hle
  refine ⟨le_rfl, (decay_pos hc _ _).le, sub_nonneg.mpr (hle.trans hcN), ?_⟩
  simp [State.total, recoveryPath]

def unitRates : Rates := ⟨1, 1, by norm_num, by norm_num⟩

/-- A feasible discrete path crosses the cutoff in its first step. Its active
pool first rises, then falls on the next step. -/
theorem crossing_witness :
    let x : State := ⟨3 / 2, 3 / 2, 0⟩
    let u := trajectory unitRates (1 / 3) x
    Feasible 3 x ∧ StepBounds unitRates 3 (1 / 3) ∧
      (u 1).S = 3 / 4 ∧ (u 0).I < (u 1).I ∧ (u 2).I < (u 1).I := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [State.total, trajectory, step, incidence, flow, removal, unitRates]

/-- A supercritical disease-free state stays fixed for every step length. -/
theorem seedless_countermodel :
    ∃ x : State, Feasible 2 x ∧ 1 < effective unitRates x.S ∧
      (flow unitRates x).I = 0 ∧ ∀ h, step unitRates h x = x := by
  refine ⟨⟨2, 0, 0⟩, ⟨by norm_num, le_rfl, le_rfl, by norm_num [State.total]⟩,
    by norm_num [effective, unitRates], by norm_num [flow, incidence, removal], ?_⟩
  intro h
  ext <;> simp [step, incidence, flow, removal]

/-- Zero active derivative can coexist with ongoing transmission and recovery. -/
theorem boundary_witness :
    ∃ x : State, Feasible 2 x ∧ 0 < x.I ∧ effective unitRates x.S = 1 ∧
      (flow unitRates x).I = 0 ∧ (flow unitRates x).S < 0 ∧ 0 < (flow unitRates x).R := by
  refine ⟨⟨1, 1, 0⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [State.total, effective, flow, incidence, removal, unitRates]

/-- Total mass alone does not guarantee feasibility for an oversized Euler step. -/
theorem oversized_step_countermodel :
    ∃ x : State, Feasible 2 x ∧ (step unitRates 2 x).total = 2 ∧ (step unitRates 2 x).S < 0 := by
  refine ⟨⟨1, 1, 0⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [State.total, step, incidence, flow, removal, unitRates]

end

end DDF.DeepReality.EpidemiologyContagionAndInformationSpread
