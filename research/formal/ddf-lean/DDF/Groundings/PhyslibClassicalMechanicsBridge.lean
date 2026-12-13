import Physlib.ClassicalMechanics.EulerLagrange
import Physlib.ClassicalMechanics.DampedHarmonicOscillator.Basic
import DDF.Physics.NoetherSymmetryAndConservation
import DDF.Foundations.DynamicalSystemsAndControl

/-!
# Variational mechanics, dissipation, and stability

An autonomous phase Lagrangian defines a Physlib Lagrangian system at every
time origin. Its canonical momentum is the DDF fiber derivative. This
identification transports the time and space translation conservation laws.

For the damped oscillator, the sole Euclidean coordinate transports the
Caldirola–Kanai equation to the scalar forced Newton equation. Physical
energy measures the work of drag. A second quadratic form also detects a
displacement at instantaneous rest and controls convergence of the phase.
-/

namespace DDF.Groundings.PhyslibClassicalMechanicsBridge

open ClassicalMechanics Filter Function
open scoped ContDiff Manifold Time Topology
open DDF.Physics.NoetherSymmetryAndConservation
open DDF.Foundations.DynamicalSystemsAndControl (decay tendsto_decay_atTop)

noncomputable section

section Autonomous

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable (L : Q × Q → ℝ) (hL : ContDiff ℝ ∞ L)

/-- Regard a smooth phase Lagrangian as a system on the tangent bundle of its
configuration space, independent of the physical time coordinate. -/
def autonomousSystem : LagrangianSystem 𝓘(ℝ, Q) ⟨Q⟩ :=
  LagrangianSystem.ofNormedSpace (fun p : Time × Q × Q => L p.2)
    (hL.contMDiff.comp contMDiff_snd)

/-- Differentiating the velocity slice gives the same covector as restricting
the phase differential to the vertical subspace. -/
theorem canonicalMomentum_eq_fiberDerivative (o : Time) (q : Trajectory Q) (t : ℝ) :
    canonicalMomentum (autonomousSystem L hL) o q.position t =
      fiberDerivative L (q.phase t) := by
  exact (((hL.differentiable (by simp)) (q.phase t)).hasFDerivAt.comp (q.velocity t)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q.position t) (q.velocity t))).fderiv

/-- Vanishing of the Physlib residual is equivalent to DDF's derivative
certificate. Smoothness of the phase Lagrangian ensures that the momentum
derivative exists along every bundled trajectory. -/
theorem eulerLagrange_zero_iff (o : Time) (q : Trajectory Q) :
    ClassicalMechanics.eulerLagrange (autonomousSystem L hL) o q.position = 0 ↔
      EulerLagrange L q := by
  let P := fun t => fiberDerivative L (q.phase t)
  have hreg := hL.differentiable (by simp)
  have mom : canonicalMomentum (autonomousSystem L hL) o q.position = P :=
    funext (canonicalMomentum_eq_fiberDerivative L hL o q)
  have space (t : ℝ) :
      fderiv ℝ (fun x => L (x, q.velocity t)) (q.position t) =
        positionDerivative L (q.phase t) :=
    ((hreg (q.phase t)).hasFDerivAt.comp (q.position t)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q.position t) (q.velocity t))).fderiv
  have hphase : Differentiable ℝ q.phase := fun t => (q.hasDerivAt_phase t).differentiableAt
  have hdiff : Differentiable ℝ (fderiv ℝ L) :=
    (hL.fderiv_right (m := 1) (by simp)).differentiable_one
  have hP : Differentiable ℝ P := by
    dsimp [P, fiberDerivative]
    fun_prop
  have residual (t : ℝ) :
      ClassicalMechanics.eulerLagrange (autonomousSystem L hL) o q.position t =
        positionDerivative L (q.phase t) - deriv P t := by
    unfold ClassicalMechanics.eulerLagrange
    rw [mom, ← space]
    rfl
  constructor
  · intro h
    refine ⟨fun t => hreg (q.phase t), fun t => ?_⟩
    have hz := congrFun h t
    rw [residual] at hz
    exact (hP t).hasDerivAt.congr_deriv (sub_eq_zero.mp hz).symm
  · intro h
    funext t
    rw [residual, show deriv P t = _ from (h.equation t).deriv, sub_self]
    rfl

/-- Physical time translation conserves the canonical energy. Any spatial
translation preserving the Lagrangian also conserves its momentum pairing. -/
theorem noether_conservation (o : Time) (q : Trajectory Q)
    (stationary : ClassicalMechanics.eulerLagrange (autonomousSystem L hL) o q.position = 0)
    (w : Q) (invariant : ∀ (x v : Q) (s : ℝ), L (x + s • w, v) = L (x, v)) :
    IsConst (fun t => canonicalMomentum (autonomousSystem L hL) o q.position t (q.velocity t)
        - L (q.phase t)) ∧
      IsConst (fun t => canonicalMomentum (autonomousSystem L hL) o q.position t w) := by
  have hel := (eulerLagrange_zero_iff L hL o q).mp stationary
  simp only [canonicalMomentum_eq_fiberDerivative]
  exact ⟨hel.lagrangeEnergy_const, noether_of_translation hel w invariant⟩

end Autonomous

section Oscillator

abbrev Line := EuclideanSpace ℝ (Fin 1)

private theorem coordinate_hasDerivAt (x : Time → Line) (hx : Differentiable ℝ x) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x ⟨s⟩ 0) (∂ₜ x ⟨t⟩ 0) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t
    (Time.hasDerivAt_comp_toRealCLE_symm x t (hx _))

/-- Project a smooth physical path to a scalar trajectory, transporting both
derivatives through the time equivalence and the continuous coordinate map. -/
def scalarTrajectory (x : Time → Line) (hx : ContDiff ℝ ∞ x) : Trajectory ℝ :=
  .ofDerivatives (fun t => x ⟨t⟩ 0) (fun t => ∂ₜ x ⟨t⟩ 0) (fun t => ∂ₜ (∂ₜ x) ⟨t⟩ 0)
    (coordinate_hasDerivAt x (hx.differentiable (by simp)))
    (coordinate_hasDerivAt _ (Time.deriv_differentiable_of_contDiff x hx))

variable (S : DampedHarmonicOscillator) (x : Time → Line) (hx : ContDiff ℝ ∞ x)

@[simp] theorem scalarTrajectory_velocity :
    (scalarTrajectory x hx).velocity = fun t => ∂ₜ x ⟨t⟩ 0 := by
  apply Trajectory.velocity_ofDerivatives

@[simp] theorem scalarTrajectory_acceleration :
    (scalarTrajectory x hx).acceleration = fun t => ∂ₜ (∂ₜ x) ⟨t⟩ 0 := by
  apply Trajectory.acceleration_ofDerivatives

/-- The spring potential expressed in the scalar position coordinate. -/
def springPotential (k x : ℝ) : ℝ := k / 2 * x ^ 2

theorem hasDerivAt_springPotential (k y : ℝ) :
    HasDerivAt (springPotential k) (k * y) y := by
  apply (((hasDerivAt_id' y).fun_pow 2).const_mul (k / 2)).congr_deriv
  ring

/-- The vector equation of motion and scalar forced Newton law are equivalent.
Both implications hold at turning points. -/
theorem equationOfMotion_iff_dampedNewton :
    S.EquationOfMotion x ↔ DampedNewton S.m S.γ (springPotential S.k) (scalarTrajectory x hx) := by
  unfold DampedNewton
  simp only [scalarTrajectory_velocity, scalarTrajectory_acceleration]
  constructor
  · intro h t
    have e := congrArg (fun u : Line => u 0) (h ⟨t⟩)
    change S.m * (∂ₜ (∂ₜ x) ⟨t⟩ 0) + S.γ * (∂ₜ x ⟨t⟩ 0) + S.k * (x ⟨t⟩ 0) = 0 at e
    refine ⟨S.k * (x ⟨t⟩ 0), hasDerivAt_springPotential S.k (x ⟨t⟩ 0), ?_⟩
    change S.m * (∂ₜ (∂ₜ x) ⟨t⟩ 0) = -(S.k * (x ⟨t⟩ 0)) - S.γ * (∂ₜ x ⟨t⟩ 0)
    linarith
  · intro h t
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change S.m * (∂ₜ (∂ₜ x) t 0) + S.γ * (∂ₜ x t 0) + S.k * (x t 0) = 0
    obtain ⟨g, hg, e⟩ := h t.val
    have hg_eq : g = S.k * (x t 0) := hg.unique (hasDerivAt_springPotential S.k (x t 0))
    subst hg_eq
    change S.m * (∂ₜ (∂ₜ x) t 0) = -(S.k * (x t 0)) - S.γ * (∂ₜ x t 0) at e
    linarith

/-- Stationarity of the Caldirola–Kanai action reproduces exactly the DDF
dissipative equation, including the zero-damping limit. -/
theorem variational_iff_dampedNewton :
    eulerLagrangeOp S.lagrangian x = 0 ↔
      DampedNewton S.m S.γ (springPotential S.k) (scalarTrajectory x hx) := by
  rw [← S.gradLagrangian_eq_eulerLagrangeOp x hx,
    ← S.equationOfMotion_iff_gradLagrangian_zero x hx, equationOfMotion_iff_dampedNewton]

private theorem norm_sq_coordinate (u : Line) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sq_sqrt, sq_nonneg]

/-- Physical energy equals the energy of the scalar phase trajectory. -/
theorem physicalEnergy_eq (t : ℝ) :
    S.energy x ⟨t⟩ = energy S.m (springPotential S.k) (scalarTrajectory x hx) t := by
  rw [S.energy_eq_norm_sq, norm_sq_coordinate, norm_sq_coordinate, energy,
    scalarTrajectory_velocity]
  change (_ + _) / 2 = S.m / 2 * _ + S.k / 2 * (x ⟨t⟩ 0) ^ 2
  ring

include hx in
/-- In the absence of drag, the scalar autonomous Noether energy is the
conserved physical energy of the variational solution. -/
theorem undamped_energy_conservation (hγ : S.IsUndamped)
    (stationary : eulerLagrangeOp S.lagrangian x = 0) :
    IsConst (fun t : ℝ => S.energy x ⟨t⟩) := by
  let q := scalarTrajectory x hx
  have hV (t : ℝ) := (hasDerivAt_springPotential S.k (q.position t)).differentiableAt
  have hn := (variational_iff_dampedNewton S x hx).mp stationary
  have hzero : S.γ = 0 := hγ
  have hel := (eulerLagrange_iff_newton S.m (springPotential S.k) q hV).mpr
    (fun t => by
      obtain ⟨g, hg, e⟩ := hn t
      change S.m * (scalarTrajectory x hx).acceleration t = -deriv (springPotential S.k) ((scalarTrajectory x hx).position t)
      rw [hg.deriv]
      simpa only [hzero, zero_mul, sub_zero] using e)
  simp only [physicalEnergy_eq S x hx]
  rw [← lagrangeEnergy_eq_energy _ _ q hV]
  exact hel.lagrangeEnergy_const

/-- The physical power of drag is the derivative of DDF energy. -/
theorem scalarEnergy_power (stationary : eulerLagrangeOp S.lagrangian x = 0) (t : ℝ) :
    HasDerivAt (energy S.m (springPotential S.k) (scalarTrajectory x hx))
      (∂ₜ (S.energy x) ⟨t⟩) t := by
  have hn := (variational_iff_dampedNewton S x hx).mp stationary
  have he := (equationOfMotion_iff_dampedNewton S x hx).mpr hn
  rw [S.energy_dissipation_rate x ⟨t⟩ he hx, real_inner_self_eq_norm_sq, norm_sq_coordinate]
  simpa only [scalarTrajectory_velocity] using
    hasDerivAt_damped_energy hn t (hasDerivAt_springPotential _ _).differentiableAt

/-- The finite-time change of scalar energy equals the oriented integral of
damping power, including intervals traversed backwards. -/
theorem scalarEnergy_balance
    (hn : DampedNewton S.m S.γ (springPotential S.k) (scalarTrajectory x hx)) (a b : ℝ) :
    energy S.m (springPotential S.k) (scalarTrajectory x hx) b -
        energy S.m (springPotential S.k) (scalarTrajectory x hx) a =
      -S.γ * ∫ t in a..b, ((scalarTrajectory x hx).velocity t) ^ 2 := by
  simpa only [physicalEnergy_eq S x hx, norm_sq_coordinate, scalarTrajectory_velocity] using
    S.energy_balance x ((equationOfMotion_iff_dampedNewton S x hx).mpr hn) hx a b

include hx in
/-- With positive drag, global conservation fails precisely when the
trajectory moves at some time. -/
theorem energy_nonconstant_iff_motion (hγ : 0 < S.γ)
    (stationary : eulerLagrangeOp S.lagrangian x = 0) :
    ¬ IsConst (fun t : ℝ => S.energy x ⟨t⟩) ↔ ∃ t : ℝ, ∂ₜ x ⟨t⟩ 0 ≠ 0 := by
  have hn := (variational_iff_dampedNewton S x hx).mp stationary
  simpa only [physicalEnergy_eq S x hx, scalarTrajectory_velocity] using
    damped_energy_nonconstant_iff hγ hn (fun _ => (hasDerivAt_springPotential _ _).differentiableAt)

end Oscillator

/-! ## Stability of the damped phase flow -/

/-- Squared Euclidean distance from the equilibrium in scalar phase coordinates. -/
def phaseSquare (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- The shifted momentum `m v + γ x` has derivative `-k x` on solutions.
Adding its square to the other two squares gives a strict Lyapunov function. -/
def lyapunov (S : DampedHarmonicOscillator) (z : ℝ × ℝ) : ℝ :=
  (S.m * z.2) ^ 2 + (S.m * z.2 + S.γ * z.1) ^ 2 + 2 * S.m * S.k * z.1 ^ 2

/-- The Lyapunov function dissipates in proportion to the total mechanical
energy. The identity holds in all three damping regimes. -/
theorem hasDerivAt_lyapunov (S : DampedHarmonicOscillator) (q : Trajectory ℝ)
    (hn : DampedNewton S.m S.γ (springPotential S.k) q) (t : ℝ) :
    HasDerivAt (fun s => lyapunov S (q.phase s))
      (-2 * S.γ * (S.m * (q.velocity t) ^ 2 + S.k * (q.position t) ^ 2)) t := by
  have pos : HasDerivAt q.position (q.velocity t) t := (q.differentiable_position t).hasDerivAt
  have vel : HasDerivAt q.velocity (q.acceleration t) t := (q.differentiable_velocity t).hasDerivAt
  have mom := vel.const_mul S.m
  obtain ⟨g, hg, force⟩ := hn t
  have hg_eq : g = S.k * q.position t := hg.unique (hasDerivAt_springPotential S.k (q.position t))
  subst hg_eq
  have shifted := (mom.add (pos.const_mul S.γ)).congr_deriv
    (show S.m * q.acceleration t + S.γ * q.velocity t = -(S.k * q.position t) by linarith)
  apply (((mom.fun_pow 2).add (shifted.fun_pow 2)).add
    ((pos.fun_pow 2).const_mul (2 * S.m * S.k))).congr_deriv
  simp only [Pi.add_apply]
  linear_combination (2 * (S.m * q.velocity t)) * force

private def lowerWeight (S : DampedHarmonicOscillator) := min (2 * S.m * S.k) (S.m ^ 2)

private def upperWeight (S : DampedHarmonicOscillator) :=
  max (2 * S.γ ^ 2 + 2 * S.m * S.k) (3 * S.m ^ 2)

private theorem lyapunov_bounds (S : DampedHarmonicOscillator) (z : ℝ × ℝ) :
    lowerWeight S * phaseSquare z ≤ lyapunov S z ∧
      lyapunov S z ≤ upperWeight S * phaseSquare z := by
  unfold phaseSquare
  constructor
  · calc
      lowerWeight S * (z.1 ^ 2 + z.2 ^ 2)
          ≤ (2 * S.m * S.k) * z.1 ^ 2 + S.m ^ 2 * z.2 ^ 2 := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
      _ ≤ lyapunov S z := by
        unfold lyapunov
        nlinarith only [sq_nonneg (S.m * z.2 + S.γ * z.1)]
  · calc
      lyapunov S z ≤ (2 * S.γ ^ 2 + 2 * S.m * S.k) * z.1 ^ 2 + (3 * S.m ^ 2) * z.2 ^ 2 := by
        unfold lyapunov
        nlinarith only [sq_nonneg (S.m * z.2 - S.γ * z.1)]
      _ ≤ upperWeight S * (z.1 ^ 2 + z.2 ^ 2) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

private theorem le_decay_of_deriv_le {W : ℝ → ℝ} (hW : Differentiable ℝ W) (r : ℝ)
    (bound : ∀ s, deriv W s ≤ -r * W s) {t : ℝ} (ht : 0 ≤ t) :
    W t ≤ decay (W 0) r t := by
  have hd (s : ℝ) := (hW s).hasDerivAt.mul (hasDerivAt_const_mul (x := s) r).exp
  have anti : Antitone (fun s => W s * Real.exp (r * s)) := by
    apply antitone_of_hasDerivAt_nonpos hd
    intro s
    have h := mul_le_mul_of_nonneg_right (bound s) (Real.exp_pos (r * s)).le
    change deriv W s * Real.exp (r * s) + W s * (Real.exp (r * s) * r) ≤ 0
    linarith only [h]
  have h : W t * Real.exp (r * t) ≤ W 0 := by simpa using anti ht
  rw [decay, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

/-- Every positively damped oscillator has a uniform exponential bound on
squared phase distance. Both constants depend only on the physical parameters. -/
theorem exponential_phase_bound (S : DampedHarmonicOscillator) (hγ : 0 < S.γ) :
    ∃ C > 0, ∃ r > 0, ∀ (x : Time → Line) (hx : ContDiff ℝ ∞ x),
      eulerLagrangeOp S.lagrangian x = 0 → ∀ t : ℝ, 0 ≤ t →
        phaseSquare ((scalarTrajectory x hx).phase t) ≤
          decay (C * phaseSquare ((scalarTrajectory x hx).phase 0)) r t := by
  let d := 2 * S.γ * min S.k S.m
  have hm := S.m_pos
  have hk := S.k_pos
  have hd : 0 < d := mul_pos (by positivity) (lt_min hk hm)
  have ha : 0 < lowerWeight S := lt_min (by positivity) (by positivity)
  have hb : 0 < upperWeight S := lt_of_lt_of_le (by positivity : 0 < 3 * S.m ^ 2) (le_max_right ..)
  let r := d / upperWeight S
  have hr : 0 < r := div_pos hd hb
  have hrate : r * upperWeight S = d := div_mul_cancel₀ _ hb.ne'
  refine ⟨upperWeight S / lowerWeight S, div_pos hb ha, r, hr, ?_⟩
  intro x hx stationary t ht
  let q := scalarTrajectory x hx
  let W (s : ℝ) := lyapunov S (q.phase s)
  have hn := (variational_iff_dampedNewton S x hx).mp stationary
  have hW (s : ℝ) := hasDerivAt_lyapunov S q hn s
  have diss (s : ℝ) :
      d * phaseSquare (q.phase s) ≤
        2 * S.γ * (S.m * (q.velocity s) ^ 2 + S.k * (q.position s) ^ 2) := by
    unfold d phaseSquare Trajectory.phase
    dsimp only
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add, add_comm (S.m * _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
  have rate (s : ℝ) : deriv W s ≤ -r * W s := by
    rw [(show HasDerivAt W _ s from hW s).deriv]
    have upper := mul_le_mul_of_nonneg_left (lyapunov_bounds S (q.phase s)).2 hr.le
    rw [← mul_assoc, hrate] at upper
    change _ ≤ -r * lyapunov S (q.phase s)
    linarith only [upper.trans (diss s)]
  have estimate := le_decay_of_deriv_le (W := W) (fun s => (hW s).differentiableAt) r rate ht
  have h := (lyapunov_bounds S (q.phase t)).1.trans (estimate.trans
    (mul_le_mul_of_nonneg_right (lyapunov_bounds S (q.phase 0)).2 (Real.exp_pos _).le))
  calc
    phaseSquare (q.phase t) ≤ (upperWeight S * phaseSquare (q.phase 0) *
        Real.exp (-r * t)) / lowerWeight S := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    _ = decay ((upperWeight S / lowerWeight S) * phaseSquare (q.phase 0)) r t := by
      unfold decay
      ring

/-- Initial data in a sufficiently small phase ball remain in a prescribed
phase ball for all future times. The radii here are squared Euclidean radii. -/
theorem equilibrium_stable (S : DampedHarmonicOscillator) (hγ : 0 < S.γ) :
    ∀ ε > 0, ∃ radius > 0, ∀ (x : Time → Line) (hx : ContDiff ℝ ∞ x),
      eulerLagrangeOp S.lagrangian x = 0 → phaseSquare ((scalarTrajectory x hx).phase 0) < radius →
      ∀ t : ℝ, 0 ≤ t → phaseSquare ((scalarTrajectory x hx).phase t) < ε := by
  obtain ⟨C, hC, r, hr, bound⟩ := exponential_phase_bound S hγ
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro x hx stationary small t ht
  have hsmall := (lt_div_iff₀ hC).mp small
  have hsize : 0 ≤ C * phaseSquare ((scalarTrajectory x hx).phase 0) := by
    unfold phaseSquare
    positivity
  refine (bound x hx stationary t ht).trans_lt ?_
  unfold decay
  calc
    _ ≤ C * phaseSquare ((scalarTrajectory x hx).phase 0) :=
      mul_le_of_le_one_right hsize (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ht))
    _ < ε := by simpa only [mul_comm C] using hsmall

/-- Physical position and physical velocity tend jointly to the origin for
every smooth stationary path with positive drag. -/
theorem phase_tendsto_equilibrium (S : DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (x : Time → Line) (hx : ContDiff ℝ ∞ x) (stationary : eulerLagrangeOp S.lagrangian x = 0) :
    Tendsto (fun t : ℝ => (x ⟨t⟩, ∂ₜ x ⟨t⟩)) atTop (𝓝 (0 : Line × Line)) := by
  obtain ⟨C, _, r, hr, bound⟩ := exponential_phase_bound S hγ
  let q := scalarTrajectory x hx
  have size : Tendsto (fun t => phaseSquare (q.phase t)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => bound x hx stationary t ht)
      (tendsto_decay_atTop _ hr)
  have component (u : ℝ → Line) (hu : ∀ t, ‖u t‖ ^ 2 ≤ phaseSquare (q.phase t)) :
      Tendsto u atTop (𝓝 0) := by
    have hs := squeeze_zero (fun t => sq_nonneg ‖u t‖) hu size
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.sqrt_sq (norm_nonneg _)] using hs.sqrt
  have pos := component (fun t => x ⟨t⟩) fun t => by
    rw [norm_sq_coordinate]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have vel := component (fun t => ∂ₜ x ⟨t⟩) fun t => by
    rw [norm_sq_coordinate]
    change _ ≤ (q.position t) ^ 2 + ((scalarTrajectory x hx).velocity t) ^ 2
    rw [scalarTrajectory_velocity]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact pos.prodMk_nhds vel

/-- A smooth variational trajectory approaches the origin exactly when the
oscillator has positive damping or the initial mechanical energy vanishes. -/
theorem phase_tendsto_iff (S : DampedHarmonicOscillator)
    (x : Time → Line) (hx : ContDiff ℝ ∞ x) (stationary : eulerLagrangeOp S.lagrangian x = 0) :
    Tendsto (fun t : ℝ => (x ⟨t⟩, ∂ₜ x ⟨t⟩)) atTop (𝓝 (0 : Line × Line)) ↔
      0 < S.γ ∨ S.energy x 0 = 0 := by
  constructor
  · intro limit
    by_cases hγ : 0 < S.γ
    · exact Or.inl hγ
    right
    have hu : S.IsUndamped := le_antisymm (le_of_not_gt hγ) S.γ_nonneg
    have conserved := undamped_energy_conservation S x hx hu stationary
    let E (z : Line × Line) := (S.m * ‖z.2‖ ^ 2 + S.k * ‖z.1‖ ^ 2) / 2
    have cont : Continuous E := by unfold E; fun_prop
    have h0 : E 0 = 0 := by simp [E]
    have limE := (cont.tendsto 0).comp limit
    rw [h0] at limE
    have eqn : (E ∘ fun t : ℝ => (x ⟨t⟩, ∂ₜ x ⟨t⟩)) = fun _ => S.energy x 0 := by
      funext t
      exact (S.energy_eq_norm_sq x ⟨t⟩).symm.trans (conserved t 0)
    rw [eqn] at limE
    exact tendsto_nhds_unique tendsto_const_nhds limE
  · rintro (hγ | zeroEnergy)
    · exact phase_tendsto_equilibrium S hγ x hx stationary
    have he := (equationOfMotion_iff_dampedNewton S x hx).mpr
      ((variational_iff_dampedNewton S x hx).mp stationary)
    have zero_of_bound {a : ℝ} (ha : 0 < a) {u : Line} (h : a * ‖u‖ ^ 2 ≤ 0) : u = 0 := by
      by_contra hne
      exact (not_lt_of_ge h) (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    apply (tendsto_congr' (f₂ := fun _ : ℝ => (0 : Line × Line)) _).mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hE := S.energy_le_initial x he hx ⟨t⟩ ht
    rw [zeroEnergy] at hE
    have h2 : 2 * S.energy x ⟨t⟩ ≤ 0 := by linarith
    exact Prod.ext (zero_of_bound S.k_pos ((S.position_sq_le_energy x ⟨t⟩).trans h2))
      (zero_of_bound S.m_pos ((S.velocity_sq_le_energy x ⟨t⟩).trans h2))

/-! ## Continuum-Regime Validity Ceiling (Idealized PDE vs. Physical Cutoff) -/

/-- Continuum-Regime Validity Ceiling (distilling the physical-regime audit of
idealized continuum PDE blow-ups such as forced 3D Navier-Stokes):
Suppose a continuous physical scale observable `scale : ℝ → ℝ` (such as strain
rate, energy density, or inverse Knudsen length) starts strictly inside the
physical continuum validity regime (`scale t₀ < Λ_phys`) at time `t₀ < tStar`,
yet an idealized continuum model exceeds that cutoff (`Λ_phys < scale tStar`)
at `tStar`. Then:
1. By the Intermediate Value Theorem, there exists a strictly earlier breakdown
   time `tBreak` (`t₀ < tBreak < tStar`) where `scale tBreak = Λ_phys`, so the
   continuum approximation crosses out of its physical domain strictly BEFORE
   the mathematical blow-up occurs.
2. No physical correspondence valid solely inside the continuum regime
   (`scale t ≤ Λ_phys`) can validly export the formal behavior at `tStar` into
   physical reality. -/
theorem continuum_regime_validity_ceiling
    (scale : ℝ → ℝ) (Λ_phys t₀ tStar : ℝ)
    (ht : t₀ < tStar)
    (hCont : ContinuousOn scale (Set.Icc t₀ tStar))
    (hStart : scale t₀ < Λ_phys)
    (hExceed : Λ_phys < scale tStar) :
    (∃ tBreak, t₀ < tBreak ∧ tBreak < tStar ∧ scale tBreak = Λ_phys) ∧
    ¬ (scale tStar ≤ Λ_phys) := by
  refine ⟨?_, not_le.mpr hExceed⟩
  have hmem : Λ_phys ∈ Set.Icc (scale t₀) (scale tStar) := ⟨hStart.le, hExceed.le⟩
  obtain ⟨tBreak, htIcc, htEq⟩ := intermediate_value_Icc ht.le hCont hmem
  have hne0 : tBreak ≠ t₀ := fun h => by rw [h] at htEq; linarith
  have hneStar : tBreak ≠ tStar := fun h => by rw [h] at htEq; linarith
  exact ⟨tBreak, lt_of_le_of_ne htIcc.1 hne0.symm, lt_of_le_of_ne htIcc.2 hneStar, htEq⟩

end

end DDF.Groundings.PhyslibClassicalMechanicsBridge
