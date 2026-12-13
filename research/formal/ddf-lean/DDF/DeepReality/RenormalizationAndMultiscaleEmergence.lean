import DDF.Reality.LayeredCategories
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Coarse graining and discrete renormalization

At finite resolution a projection intertwines two update rules. At infinite
resolution depth the observable is a limit of running couplings. A basin can
contain distinguishable microscopic Hamiltonians even when every continuous
measurement has the same limiting value throughout the basin.

Exact eigenlines describe perturbations as long as the scaling law holds.
A bounded flow with two absorbing phases illustrates what can happen when
an expanding perturbation leaves the neighborhood of a fixed point.
-/

namespace DDF.DeepReality.RenormalizationAndMultiscaleEmergence

open Filter Function
open scoped Topology

noncomputable section

variable {Micro Macro Coupling Law : Type*}

section FiniteResolution

/-- Projecting a microscopic update agrees with updating the projected state. -/
structure CoarseGraining (microStep : Micro → Micro) (macroStep : Macro → Macro) where
  R : Micro → Macro
  intertwines : Semiconj R microStep macroStep

variable {S : Micro → Micro} {T : Macro → Macro}

theorem CoarseGraining.at_scale (C : CoarseGraining S T) (n : ℕ) (x : Micro) :
    C.R (S^[n] x) = T^[n] (C.R x) :=
  C.intertwines.iterate_right n x

/-- Equal projected inputs give the same finite-scale history. -/
theorem CoarseGraining.same_history (C : CoarseGraining S T) {x y : Micro}
    (h : C.R x = C.R y) (n : ℕ) : C.R (S^[n] x) = C.R (S^[n] y) := by
  rw [C.at_scale, C.at_scale, h]

/-- A section picks a representative of each macrostate. The update descends
precisely when its projection is independent of that representative. -/
theorem existsUnique_macroStep_iff (R : Micro → Macro) (s : Macro → Micro)
    (hs : RightInverse s R) (S : Micro → Micro) :
    (∃! T : Macro → Macro, Semiconj R S T) ↔
      ∀ x y, R x = R y → R (S x) = R (S y) := by
  constructor
  · rintro ⟨T, hT, _⟩ x y h
    rw [hT x, hT y, h]
  · intro hf
    refine ⟨fun m => R (S (s m)), fun x => hf x (s (R x)) (hs _).symm, ?_⟩
    intro T hT
    funext m
    exact (hs m ▸ hT (s m)).symm

/-- A conserved charge is an exact coarse graining with stationary macro dynamics. -/
def conservedCharge {A : DDF.Reality.LayeredCategories.SyntacticSystem}
    (D : DDF.Reality.LayeredCategories.PhysicalDynamics A Macro) :
    CoarseGraining D.step (id : Macro → Macro) :=
  ⟨D.charge, D.conserved⟩

end FiniteResolution

section Infrared

variable [TopologicalSpace Coupling]

/-- Microscopic data set the bare couplings. The infrared map assigns the
limit of their iterates under the RG step. -/
structure InfraredMap (step : Coupling → Coupling) (bare : Micro → Coupling) where
  R : Micro → Coupling
  converges : ∀ x, Tendsto (fun n : ℕ => step^[n] (bare x)) atTop (𝓝 (R x))

variable {step : Coupling → Coupling} {bare : Micro → Coupling}

/-- Every measurement continuous at the limiting coupling has an infrared law. -/
theorem InfraredMap.observable_limit (D : InfraredMap step bare)
    [TopologicalSpace Law] (O : Coupling → Law) (x : Micro) (hO : ContinuousAt O (D.R x)) :
    Tendsto (fun n : ℕ => O (step^[n] (bare x))) atTop (𝓝 (O (D.R x))) :=
  hO.tendsto.comp (D.converges x)

variable [T2Space Coupling]

/-- The fibers of the infrared map are precisely the basins with a common limit. -/
theorem InfraredMap.fiber_iff (D : InfraredMap step bare) (x : Micro) (g : Coupling) :
    D.R x = g ↔ Tendsto (fun n : ℕ => step^[n] (bare x)) atTop (𝓝 g) := by
  constructor
  · intro h
    exact h ▸ D.converges x
  · exact tendsto_nhds_unique (D.converges x)

/-- The trajectories determine the infrared map uniquely. -/
theorem InfraredMap.unique (D E : InfraredMap step bare) : D.R = E.R :=
  funext fun x => (D.fiber_iff x _).2 (E.converges x)

/-- Distinct microscopic inputs converging to one coupling preclude any
unique reconstruction. Every measurement continuous there has the same limit
along both trajectories. Continuity of the RG step there gives fixedness. -/
theorem InfraredMap.universality (D : InfraredMap step bare) {x y : Micro}
    (hxy : x ≠ y) {g : Coupling} (hs : ContinuousAt step g)
    (hx : Tendsto (fun n : ℕ => step^[n] (bare x)) atTop (𝓝 g))
    (hy : Tendsto (fun n : ℕ => step^[n] (bare y)) atTop (𝓝 g))
    [TopologicalSpace Law] (O : Coupling → Law) (hO : ContinuousAt O g) :
    IsFixedPt step g ∧ D.R x = D.R y ∧ ¬ Injective D.R ∧
      Tendsto (fun n : ℕ => O (step^[n] (bare x))) atTop (𝓝 (O g)) ∧
      Tendsto (fun n : ℕ => O (step^[n] (bare y))) atTop (𝓝 (O g)) := by
  have he := ((D.fiber_iff x g).2 hx).trans ((D.fiber_iff y g).2 hy).symm
  exact ⟨isFixedPt_of_tendsto_iterate hx hs, he, fun hi => hxy (hi he),
    hO.tendsto.comp hx, hO.tendsto.comp hy⟩

omit [T2Space Coupling] in
/-- Two real readings approach each other even when they differ at every finite scale. -/
theorem InfraredMap.reading_gap (D : InfraredMap step bare) {x y : Micro}
    (h : D.R x = D.R y) (O : Coupling → ℝ) (hO : ContinuousAt O (D.R x)) :
    Tendsto (fun n : ℕ => O (step^[n] (bare x)) - O (step^[n] (bare y))) atTop (𝓝 0) := by
  have hy := D.observable_limit O y (h ▸ hO)
  rw [← h] at hy
  simpa only [sub_self] using (D.observable_limit O x hO).sub hy

end Infrared

section Eigenlines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full RG step on an affine eigenline through the reference coupling.
The parameter is a signed amplitude, so a negative multiplier reverses direction. -/
def ScalesOnLine (step : E → E) (g v : E) (μ : ℝ) : Prop :=
  ∀ t : ℝ, step (g + t • v) = g + (μ * t) • v

variable {F : E → E} {g v : E} {μ : ℝ}

/-- An eigenvector of a linear RG operator supplies an exact line at the origin. -/
theorem scalesOnLine_of_eigenvector (L : E →ₗ[ℝ] E) (hv : L v = μ • v) :
    ScalesOnLine L 0 v μ := by
  intro t
  simp [hv, smul_smul, mul_comm t μ]

theorem ScalesOnLine.fixed (h : ScalesOnLine F g v μ) : IsFixedPt F g := by
  simpa [IsFixedPt] using h 0

/-- The scale dependence of a perturbation is exact at every iterate. -/
theorem ScalesOnLine.iterate_eq (h : ScalesOnLine F g v μ) (n : ℕ) (t : ℝ) :
    F^[n] (g + t • v) = g + (μ ^ n * t) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, h, pow_succ']
    congr 2
    ring

/-- The distance to the reference coupling scales by the modulus of the multiplier. -/
theorem ScalesOnLine.distance (h : ScalesOnLine F g v μ) (n : ℕ) (t : ℝ) :
    dist (F^[n] (g + t • v)) g = |μ| ^ n * (|t| * ‖v‖) := by
  rw [h.iterate_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_pow, mul_assoc]

/-- An irrelevant perturbation converges back to the fixed point. -/
theorem ScalesOnLine.irrelevant (h : ScalesOnLine F g v μ) (hμ : |μ| < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => F^[n] (g + t • v)) atTop (𝓝 g) := by
  simp_rw [h.iterate_eq]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hμ).mul_const t).smul_const v
  simpa using ht.const_add g

/-- A nonzero relevant perturbation eventually exceeds every fixed distance. -/
theorem ScalesOnLine.relevant (h : ScalesOnLine F g v μ) (hμ : 1 < |μ|)
    (hv : v ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => dist (F^[n] (g + t • v)) g) atTop atTop := by
  simp_rw [h.distance]
  exact (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const
    (mul_pos (abs_pos.mpr ht) (norm_pos_iff.mpr hv))

/-- On the marginal boundary the displacement can persist at its original size. -/
theorem ScalesOnLine.marginal (h : ScalesOnLine F g v μ) (hμ : |μ| = 1) (n : ℕ) (t : ℝ) :
    dist (F^[n] (g + t • v)) g = |t| * ‖v‖ := by
  simp [h.distance, hμ]

end Eigenlines

namespace Quartic

open DDF.Foundations.DynamicalSystemsAndControl (freeEnergy)

/-- The running couplings are the quadratic and quartic coefficients at zero field. -/
abbrev Couplings := ℝ × ℝ

def hamiltonian (p : Couplings) : ℝ → ℝ := freeEnergy p.1 p.2 0

/-- A model RG rule preserves the quadratic coupling and halves the quartic one. -/
def step (p : Couplings) : Couplings := (p.1, (1 / 2 : ℝ) * p.2)

theorem iterate_step (p : Couplings) (n : ℕ) :
    step^[n] p = (p.1, (1 / 2 : ℝ) ^ n * p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    simp only [step, pow_succ', mul_assoc]

/-- Each finite RG iterate is reversible in this model. Doubling the quartic
coefficient recovers its value one scale earlier. -/
theorem finite_scale_bijective (n : ℕ) : Bijective (step^[n]) := by
  apply Bijective.iterate _ n
  let undo (p : Couplings) : Couplings := (p.1, 2 * p.2)
  have left : LeftInverse undo step := by
    intro p
    exact Prod.ext rfl (by dsimp [undo, step]; ring)
  have right : RightInverse undo step := by
    intro p
    exact Prod.ext rfl (by dsimp [undo, step]; ring)
  exact ⟨left.injective, right.surjective⟩

/-- The fixed line is parametrized by the surviving quadratic coupling. -/
theorem fixed_iff (p : Couplings) : IsFixedPt step p ↔ p.2 = 0 := by
  constructor
  · intro h
    have hs : (1 / 2 : ℝ) * p.2 = p.2 := congrArg Prod.snd h
    linarith
  · intro h
    exact Prod.ext rfl (by simp [step, h])

def infrared : InfraredMap step (id : Couplings → Couplings) where
  R p := (p.1, 0)
  converges p := by
    simp only [id_eq, iterate_step]
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_const p.2
    exact tendsto_const_nhds.prodMk_nhds (by simpa using h)

theorem same_basin_iff (p q : Couplings) :
    infrared.R p = infrared.R q ↔ p.1 = q.1 := by
  change (p.1, (0 : ℝ)) = (q.1, 0) ↔ _
  simp

/-- The whole energy law converges pointwise as a function of the field. -/
theorem limiting_hamiltonian (r u : ℝ) :
    Tendsto (fun n : ℕ => hamiltonian (step^[n] (r, u))) atTop
      (𝓝 (hamiltonian (r, 0))) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply infrared.observable_limit (fun p => hamiltonian p x) (r, u)
  unfold hamiltonian freeEnergy
  fun_prop

/-- Different quartic couplings are distinguishable at field one. -/
theorem different_hamiltonians (r : ℝ) {u w : ℝ} (huw : u ≠ w) :
    hamiltonian (r, u) ≠ hamiltonian (r, w) := by
  intro h
  have he := congrFun h 1
  simp [hamiltonian, freeEnergy] at he
  exact huw (by linarith)

/-- The signed energy gap factors into a scale factor and the original
quartic difference, at every field value and every resolution. -/
theorem energy_gap (r u w x : ℝ) (n : ℕ) :
    hamiltonian (step^[n] (r, u)) x - hamiltonian (step^[n] (r, w)) x =
      (1 / 2 : ℝ) ^ n * ((u - w) * x ^ 4 / 4) := by
  simp only [iterate_step, hamiltonian, freeEnergy]
  ring

/-- Even at arbitrarily large finite scales the two energy functions differ.
Their common limiting law retains the quadratic interaction. -/
theorem multiple_realizability (r : ℝ) {u w : ℝ} (huw : u ≠ w) :
    (∀ n : ℕ, hamiltonian (step^[n] (r, u)) ≠ hamiltonian (step^[n] (r, w))) ∧
      Tendsto (fun n : ℕ => hamiltonian (step^[n] (r, u))) atTop (𝓝 (hamiltonian (r, 0))) ∧
      Tendsto (fun n : ℕ => hamiltonian (step^[n] (r, w))) atTop (𝓝 (hamiltonian (r, 0))) := by
  refine ⟨fun n => ?_, limiting_hamiltonian r u, limiting_hamiltonian r w⟩
  rw [iterate_step, iterate_step]
  apply different_hamiltonians
  exact fun he => huw (mul_left_cancel₀ (by positivity : (1 / 2 : ℝ) ^ n ≠ 0) he)

theorem infrared_not_injective : ¬ Injective infrared.R := by
  intro hi
  have he := hi (show infrared.R (0, 0) = infrared.R (0, 1) from rfl)
  have : (0 : ℝ) = 1 := congrArg Prod.snd he
  exact zero_ne_one this

theorem no_microscopic_decoder : ¬ ∃ decode, LeftInverse decode infrared.R := by
  rintro ⟨decode, hd⟩
  exact infrared_not_injective hd.injective

/-- A discontinuous detector can retain a microscopic distinction at every scale. -/
def detectsQuartic (p : Couplings) : ℝ := if p.2 = 0 then 0 else 1

theorem detector_counterexample (r : ℝ) {u : ℝ} (hu : u ≠ 0) :
    (∀ n : ℕ, detectsQuartic (step^[n] (r, u)) = 1) ∧
      detectsQuartic (infrared.R (r, u)) = 0 ∧ ¬ ContinuousAt detectsQuartic (r, 0) := by
  have h (n : ℕ) : detectsQuartic (step^[n] (r, u)) = 1 := by
    simp [iterate_step, detectsQuartic, hu]
  refine ⟨h, by simp [infrared, detectsQuartic], fun hc => ?_⟩
  have hd := infrared.observable_limit detectsQuartic (r, u) hc
  change Tendsto (fun n : ℕ => detectsQuartic (step^[n] (r, u))) atTop
    (𝓝 (detectsQuartic (r, 0))) at hd
  have hzero : detectsQuartic (r, 0) = 0 := by simp [detectsQuartic]
  simp only [h, hzero] at hd
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hd)

end Quartic

namespace TwoPhase

/-- The order parameter doubles near zero and saturates at either phase boundary. -/
def step (x : ℝ) : ℝ := max (-1) (min 1 (2 * x))

theorem fixed_phases : IsFixedPt step (-1) ∧ IsFixedPt step 0 ∧ IsFixedPt step 1 := by
  norm_num [IsFixedPt, step]

theorem step_odd (x : ℝ) : step (-x) = -step x := by
  unfold step
  rw [mul_neg]
  grind

/-- The unstable fixed point has linearized eigenvalue two. -/
theorem derivative_at_origin : HasDerivAt step 2 0 := by
  apply (hasDerivAt_const_mul (x := (0 : ℝ)) 2).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  obtain ⟨hl, hr⟩ := hx
  exact (max_eq_right (le_min (by norm_num) (by linarith : -1 ≤ 2 * x))).trans
    (min_eq_right (by linarith))

/-- In the positive half of the physical interval the unsaturated amplitude
has the exact growth factor two until it reaches the upper phase. -/
theorem positive_iterate {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    step^[n] x = min 1 (2 ^ n * x) := by
  induction n with
  | zero => simp [min_eq_right hx₁]
  | succ n ih =>
    rw [iterate_succ_apply', ih, step, pow_succ', mul_assoc]
    have ha : 0 ≤ (2 : ℝ) ^ n * x := by positivity
    generalize (2 : ℝ) ^ n * x = a at *
    rcases le_total a 1 with h | h
    · rw [min_eq_right h]
      exact max_eq_right (le_min (by norm_num) (by linarith))
    · rw [min_eq_left h, min_eq_left (by linarith : 1 ≤ 2 * a)]
      norm_num

theorem negative_iterate (x : ℝ) (n : ℕ) : step^[n] (-x) = -step^[n] x :=
  ((show Semiconj (fun t : ℝ => -t) step step from fun t => (step_odd t).symm).iterate_right
    n x).symm

/-- Positive and negative seeds reach opposite fixed phases in finite time
and stay there for all later scales. -/
theorem phase_selection {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, step^[n] x = 1 ∧ step^[n] (-x) = -1 := by
  have hg : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hx
  filter_upwards [hg.eventually_ge_atTop 1] with n hn
  have hp := (positive_iterate hx.le hx₁ n).trans (min_eq_left hn)
  exact ⟨hp, by rw [negative_iterate, hp]⟩

/-- Every neighborhood of the critical point contains opposite seeds with
permanent macroscopic separation two. The critical trajectory stays at zero. -/
theorem arbitrarily_small_phase_split {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧
      ∀ᶠ n : ℕ in atTop, step^[n] 0 = 0 ∧ step^[n] x = 1 ∧ step^[n] (-x) = -1 ∧
        dist (step^[n] x) (step^[n] (-x)) = 2 := by
  let x : ℝ := min 1 (ε / 2)
  have hx : 0 < x := lt_min zero_lt_one (half_pos hε)
  refine ⟨x, hx, (min_le_right _ _).trans_lt (half_lt_self hε), ?_⟩
  filter_upwards [phase_selection hx (min_le_left _ _)] with n hn
  exact ⟨iterate_fixed fixed_phases.2.1 n, hn.1, hn.2, by rw [hn.1, hn.2]; norm_num [Real.dist_eq]⟩

end TwoPhase

end

end DDF.DeepReality.RenormalizationAndMultiscaleEmergence
