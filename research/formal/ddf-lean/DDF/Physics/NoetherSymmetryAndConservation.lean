import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.TimeCausationAndPersistence
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Logic.Function.Const

/-!
# Noether charges and mechanical energy

A variation of a trajectory changes both position and velocity. Along an
Euler–Lagrange trajectory, the first variation of the Lagrangian is the time
derivative of momentum paired with the variation of position. An invariant
family therefore gives a conserved charge. Time translation gives the
autonomous energy identity. An applied force contributes its mechanical power.
-/

namespace DDF.Physics.NoetherSymmetryAndConservation

open Function
open DDF.Foundations.DynamicalSystemsAndControl (decay hasDerivAt_decay decay_pos)
open DDF.Reality.TimeCausationAndPersistence (CausalHistory)

noncomputable section

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A twice differentiable path. The configuration space can be a scalar,
a pair, or a finite coordinate space `Fin n → ℝ`. -/
@[ext] structure Trajectory (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  position : ℝ → Q
  differentiable_position : Differentiable ℝ position
  differentiable_velocity : Differentiable ℝ (deriv position)

def Trajectory.velocity (q : Trajectory Q) := deriv q.position

def Trajectory.acceleration (q : Trajectory Q) := deriv q.velocity

def Trajectory.phase (q : Trajectory Q) (t : ℝ) := (q.position t, q.velocity t)

theorem Trajectory.hasDerivAt_phase (q : Trajectory Q) (t : ℝ) :
    HasDerivAt q.phase (q.velocity t, q.acceleration t) t :=
  ((q.differentiable_position t).hasDerivAt).prodMk (q.differentiable_velocity t).hasDerivAt

/-- Assemble a path from independently verified velocity and acceleration
formulas. Clients can use either derivative certificates or bundled paths. -/
def Trajectory.ofDerivatives (x v a : ℝ → Q) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t) : Trajectory Q where
  position := x
  differentiable_position t := (hx t).differentiableAt
  differentiable_velocity := by
    rw [show deriv x = v from funext fun t => (hx t).deriv]
    exact fun t => (hv t).differentiableAt

@[simp] theorem Trajectory.velocity_ofDerivatives (x v a : ℝ → Q)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    (Trajectory.ofDerivatives x v a hx hv).velocity = v := funext fun t => (hx t).deriv

@[simp] theorem Trajectory.acceleration_ofDerivatives (x v a : ℝ → Q)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    (Trajectory.ofDerivatives x v a hx hv).acceleration = a := by
  rw [Trajectory.acceleration, Trajectory.velocity_ofDerivatives]
  exact funext fun t => (hv t).deriv

/-- Displace an entire trajectory by a fixed configuration vector. -/
def Trajectory.translate (q : Trajectory Q) (w : Q) : Trajectory Q :=
  .ofDerivatives (fun t => q.position t + w) q.velocity q.acceleration
    (fun t => (q.differentiable_position t).hasDerivAt.add_const w)
    (fun t => (q.differentiable_velocity t).hasDerivAt)

private theorem isConst_of_stationary {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) :
    IsConst f :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv)

private theorem stationary_of_isConst {f : ℝ → ℝ} (h : IsConst f) (t : ℝ) :
    HasDerivAt f 0 t := by
  rw [show f = fun _ => f t from funext fun s => h s t]
  exact hasDerivAt_const _ _

/-! ## First variation and the Euler–Lagrange equation -/

/-- Restrict the phase differential to velocity directions. -/
def fiberDerivative (L : Q × Q → ℝ) (z : Q × Q) : Q →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp (ContinuousLinearMap.inr ℝ Q Q)

/-- Restrict the same differential to position directions. -/
def positionDerivative (L : Q × Q → ℝ) (z : Q × Q) : Q →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp (ContinuousLinearMap.inl ℝ Q Q)

/-- The momentum covector evolves according to the position derivative of `L`. -/
structure EulerLagrange (L : Q × Q → ℝ) (q : Trajectory Q) : Prop where
  regular : ∀ t, DifferentiableAt ℝ L (q.phase t)
  equation : ∀ t, HasDerivAt (fun s => fiberDerivative L (q.phase s))
    (positionDerivative L (q.phase t)) t

def noetherCharge (L : Q × Q → ℝ) (q : Trajectory Q) (ξ : ℝ → Q) (t : ℝ) : ℝ :=
  fiberDerivative L (q.phase t) (ξ t)

/-- The product rule converts the Euler–Lagrange equation into the first
variation identity, before imposing any invariance assumption. -/
theorem EulerLagrange.hasDerivAt_charge {L : Q × Q → ℝ} {q : Trajectory Q}
    (h : EulerLagrange L q) {ξ : ℝ → Q} {η : Q} {t : ℝ} (hξ : HasDerivAt ξ η t) :
    HasDerivAt (noetherCharge L q ξ) (fderiv ℝ L (q.phase t) (ξ t, η)) t := by
  apply ((h.equation t).clm_apply hξ).congr_deriv
  change fderiv ℝ L _ (ξ t, 0) + fderiv ℝ L _ (0, η) = _
  rw [← map_add]
  simp

/-- For a fixed-time variation through trajectories, invariance of `L` makes
its first variation zero. Compatibility of the velocity variation with the
time derivative of `ξ` is explicit. Only derivatives at parameter zero enter. -/
theorem noether_of_invariant_family {L : Q × Q → ℝ} {q : Trajectory Q}
    (h : EulerLagrange L q) (family : ℝ → Trajectory Q) (base : family 0 = q)
    {ξ : ℝ → Q} (smooth : Differentiable ℝ ξ)
    (variation : ∀ t, HasDerivAt (fun s => (family s).phase t) (ξ t, deriv ξ t) 0)
    (invariant : ∀ s t, L ((family s).phase t) = L (q.phase t)) :
    (∀ t, HasDerivAt (noetherCharge L q ξ) 0 t) ∧ IsConst (noetherCharge L q ξ) := by
  have zero (t : ℝ) : HasDerivAt (noetherCharge L q ξ) 0 t := by
    have reg : DifferentiableAt ℝ L ((family 0).phase t) := base ▸ h.regular t
    have chain := reg.hasFDerivAt.comp_hasDerivAt (f := fun s => (family s).phase t) 0 (variation t)
    change HasDerivAt (fun s => L ((family s).phase t)) _ 0 at chain
    rw [show (fun s => L ((family s).phase t)) = fun _ => L (q.phase t) from
      funext fun s => invariant s t, base] at chain
    exact (h.hasDerivAt_charge (smooth t).hasDerivAt).congr_deriv
      (chain.unique (hasDerivAt_const _ _))
  exact ⟨zero, isConst_of_stationary zero⟩

/-- Momentum in a fixed direction is conserved if simultaneous translations
of position in that direction preserve the Lagrangian for every real shift. -/
theorem noether_of_translation {L : Q × Q → ℝ} {q : Trajectory Q}
    (h : EulerLagrange L q) (w : Q)
    (invariant : ∀ (x v : Q) (s : ℝ), L (x + s • w, v) = L (x, v)) :
    IsConst (noetherCharge L q (fun _ => w)) := by
  let family (s : ℝ) := q.translate (s • w)
  have base : family 0 = q := by
    apply Trajectory.ext
    funext t
    change q.position t + (0 : ℝ) • w = q.position t
    simp
  have phase (s t : ℝ) : (family s).phase t = (q.position t + s • w, q.velocity t) := by
    exact Prod.ext rfl ((q.differentiable_position t).hasDerivAt.add_const (s • w)).deriv
  have tangent (t : ℝ) : HasDerivAt (fun s => (family s).phase t) (w, 0) 0 := by
    simp only [phase]
    simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add
      (q.position t)).prodMk (hasDerivAt_const 0 (q.velocity t)))
  exact (noether_of_invariant_family h family base (ξ := fun _ => w) (differentiable_const w)
    (fun t => by simpa using tangent t) (fun s t => by rw [phase]; exact invariant _ _ s)).2

/-- The autonomous Noether energy, also called the Beltrami first integral. -/
def lagrangeEnergy (L : Q × Q → ℝ) (q : Trajectory Q) (t : ℝ) : ℝ :=
  noetherCharge L q q.velocity t - L (q.phase t)

theorem EulerLagrange.hasDerivAt_lagrangeEnergy {L : Q × Q → ℝ} {q : Trajectory Q}
    (h : EulerLagrange L q) (t : ℝ) : HasDerivAt (lagrangeEnergy L q) 0 t := by
  have charge := h.hasDerivAt_charge (ξ := q.velocity) (q.differentiable_velocity t).hasDerivAt
  have action := (h.regular t).hasFDerivAt.comp_hasDerivAt t (q.hasDerivAt_phase t)
  exact (charge.sub action).congr_deriv (sub_self _)

theorem EulerLagrange.lagrangeEnergy_const {L : Q × Q → ℝ} {q : Trajectory Q}
    (h : EulerLagrange L q) : IsConst (lagrangeEnergy L q) :=
  isConst_of_stationary h.hasDerivAt_lagrangeEnergy

/-! ## Natural mechanics and applied power -/

def lagrangian (m : ℝ) (V : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  m / 2 * z.2 ^ 2 - V z.1

def hamiltonian (m : ℝ) (V : ℝ → ℝ) (x p : ℝ) : ℝ :=
  p ^ 2 / (2 * m) + V x

def energy (m : ℝ) (V : ℝ → ℝ) (q : Trajectory ℝ) (t : ℝ) : ℝ :=
  m / 2 * (q.velocity t) ^ 2 + V (q.position t)

/-- Inverting canonical momentum for nonzero mass gives the Legendre transform. -/
theorem legendre_identity {m : ℝ} (hm : m ≠ 0) (V : ℝ → ℝ) (x p : ℝ) :
    hamiltonian m V x p = p * (p / m) - lagrangian m V (x, p / m) := by
  unfold hamiltonian lagrangian
  dsimp only
  field_simp [hm]
  ring

private theorem lagrangian_differential (m : ℝ) {V : ℝ → ℝ} (z : ℝ × ℝ)
    (hV : DifferentiableAt ℝ V z.1) :
    HasFDerivAt (lagrangian m V)
      ((m * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        deriv V z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  have kinetic := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2).const_mul (m / 2)
  have potential := hV.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  apply (kinetic.sub potential).congr_fderiv
  rw [smul_smul]
  congr 2
  simp
  ring

private theorem mechanical_partials (m : ℝ) {V : ℝ → ℝ} (z : ℝ × ℝ)
    (hV : DifferentiableAt ℝ V z.1) :
    fiberDerivative (lagrangian m V) z = (m * z.2) • ContinuousLinearMap.id ℝ ℝ ∧
    positionDerivative (lagrangian m V) z = (-deriv V z.1) • ContinuousLinearMap.id ℝ ℝ := by
  unfold fiberDerivative positionDerivative
  rw [(lagrangian_differential m z hV).fderiv]
  constructor <;> apply ContinuousLinearMap.ext <;> intro w <;> simp

/-- For a natural Lagrangian the covector equation is exactly Newton's law,
including at a turning point where velocity vanishes. -/
theorem eulerLagrange_iff_newton (m : ℝ) (V : ℝ → ℝ) (q : Trajectory ℝ)
    (hV : ∀ t, DifferentiableAt ℝ V (q.position t)) :
    EulerLagrange (lagrangian m V) q ↔ ∀ t, m * q.acceleration t = -deriv V (q.position t) := by
  have vel : (fun s => fiberDerivative (lagrangian m V) (q.phase s)) =
      fun s => (m * q.velocity s) • ContinuousLinearMap.id ℝ ℝ :=
    funext fun s => (mechanical_partials m (q.phase s) (hV s)).1
  have mom (t : ℝ) := (((q.differentiable_velocity t).hasDerivAt.const_mul m).smul_const
    (ContinuousLinearMap.id ℝ ℝ))
  constructor
  · intro h t
    have eqn := h.equation t
    rw [vel, (mechanical_partials m (q.phase t) (hV t)).2] at eqn
    have scalar := congrArg (fun a : ℝ →L[ℝ] ℝ => a 1) ((mom t).unique eqn)
    simpa [Trajectory.phase, Trajectory.acceleration, Trajectory.velocity] using scalar
  · intro newton
    refine ⟨fun t => (lagrangian_differential m (q.phase t) (hV t)).differentiableAt, fun t => ?_⟩
    rw [vel, (mechanical_partials m (q.phase t) (hV t)).2]
    change HasDerivAt _ ((-deriv V (q.position t)) • ContinuousLinearMap.id ℝ ℝ) t
    rw [← newton t]
    exact mom t

/-- Mechanical energy specializes the time-translation charge. -/
theorem lagrangeEnergy_eq_energy (m : ℝ) (V : ℝ → ℝ) (q : Trajectory ℝ)
    (hV : ∀ t, DifferentiableAt ℝ V (q.position t)) :
    lagrangeEnergy (lagrangian m V) q = energy m V q := by
  funext t
  unfold lagrangeEnergy noetherCharge
  rw [(mechanical_partials m (q.phase t) (hV t)).1]
  simp [Trajectory.phase, lagrangian, energy]
  ring

theorem energy_conservation (m : ℝ) (V : ℝ → ℝ) (q : Trajectory ℝ)
    (hV : ∀ t, DifferentiableAt ℝ V (q.position t))
    (newton : ∀ t, m * q.acceleration t = -deriv V (q.position t)) :
    (∀ t, HasDerivAt (energy m V q) 0 t) ∧ IsConst (energy m V q) := by
  have h := (eulerLagrange_iff_newton m V q hV).2 newton
  rw [← lagrangeEnergy_eq_energy m V q hV]
  exact ⟨h.hasDerivAt_lagrangeEnergy, h.lagrangeEnergy_const⟩

theorem hamiltonian_conservation {m : ℝ} (hm : m ≠ 0) (V : ℝ → ℝ) (q : Trajectory ℝ)
    (hV : ∀ t, DifferentiableAt ℝ V (q.position t))
    (newton : ∀ t, m * q.acceleration t = -deriv V (q.position t)) :
    IsConst (fun t => hamiltonian m V (q.position t) (m * q.velocity t)) := by
  have equals (t : ℝ) : hamiltonian m V (q.position t) (m * q.velocity t) = energy m V q t := by
    rw [legendre_identity hm]
    simp [hm, lagrangian, energy]
    ring
  intro s t
  exact (equals s).trans (((energy_conservation m V q hV newton).2 s t).trans (equals t).symm)

/-- With an external force, the energy derivative equals the power delivered
along the path. Only the force at the time in question is needed. -/
theorem hasDerivAt_energy_of_force (m : ℝ) {V : ℝ → ℝ} (q : Trajectory ℝ) {t F : ℝ}
    (hV : DifferentiableAt ℝ V (q.position t))
    (force : m * q.acceleration t = -deriv V (q.position t) + F) :
    HasDerivAt (energy m V q) (F * q.velocity t) t := by
  have hv : HasDerivAt q.velocity (q.acceleration t) t := (q.differentiable_velocity t).hasDerivAt
  have hx : HasDerivAt q.position (q.velocity t) t := (q.differentiable_position t).hasDerivAt
  apply (((hv.fun_pow 2).const_mul (m / 2)).add (hV.hasDerivAt.comp t hx)).congr_deriv
  linear_combination q.velocity t * force

theorem energy_const_iff_zero_power (m : ℝ) (V F : ℝ → ℝ) (q : Trajectory ℝ)
    (hV : ∀ t, DifferentiableAt ℝ V (q.position t))
    (force : ∀ t, m * q.acceleration t = -deriv V (q.position t) + F t) :
    IsConst (energy m V q) ↔ ∀ t, F t * q.velocity t = 0 := by
  have power := fun t => hasDerivAt_energy_of_force m q (hV t) (force t)
  exact ⟨fun h t => (power t).unique (stationary_of_isConst h t),
    fun h => isConst_of_stationary fun t => (power t).congr_deriv (h t)⟩

/-! ## Spatial translation of two interacting bodies -/

def relativePotential (V : ℝ → ℝ) (x : ℝ × ℝ) : ℝ := V (x.1 - x.2)

def twoBodyLagrangian (m₁ m₂ : ℝ) (V : ℝ → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  m₁ / 2 * z.2.1 ^ 2 + m₂ / 2 * z.2.2 ^ 2 - relativePotential V z.1

/-- A common position shift preserves the interaction at every separation. -/
theorem relativePotential_shift (V : ℝ → ℝ) (x : ℝ × ℝ) (s : ℝ) :
    relativePotential V (x + s • ((1, 1) : ℝ × ℝ)) = relativePotential V x := by
  simp [relativePotential]

/-- The two coordinate derivatives of the interaction have opposite signs. -/
theorem relativePotential_partials {V : ℝ → ℝ} (x y : ℝ)
    (hV : DifferentiableAt ℝ V (x - y)) :
    HasDerivAt (fun u => relativePotential V (u, y)) (deriv V (x - y)) x ∧
    HasDerivAt (fun u => relativePotential V (x, u)) (-deriv V (x - y)) y :=
  ⟨hV.hasDerivAt.comp_sub_const x y, hV.hasDerivAt.comp_const_sub x y⟩

/-- Vary both velocities at unit rate to read off the translation charge.
No derivative of the interaction enters this velocity variation. -/
private theorem twoBody_charge (m₁ m₂ : ℝ) (V : ℝ → ℝ) (x v : ℝ × ℝ)
    (reg : DifferentiableAt ℝ (twoBodyLagrangian m₁ m₂ V) (x, v)) :
    fiberDerivative (twoBodyLagrangian m₁ m₂ V) (x, v) (1, 1) = m₁ * v.1 + m₂ * v.2 := by
  let orbit (s : ℝ) := (x, (v.1 + s, v.2 + s))
  have h₁ := (hasDerivAt_id' (0 : ℝ)).const_add v.1
  have h₂ := (hasDerivAt_id' (0 : ℝ)).const_add v.2
  have tangent : HasDerivAt orbit (0, (1, 1)) 0 :=
    (hasDerivAt_const 0 x).prodMk (h₁.prodMk h₂)
  have atZero : (x, v) = orbit 0 := by simp [orbit]
  have chain := reg.hasFDerivAt.comp_hasDerivAt_of_eq (f := orbit) 0 tangent atZero
  apply chain.unique
  have kinetic := ((h₁.fun_pow 2).const_mul (m₁ / 2)).add ((h₂.fun_pow 2).const_mul (m₂ / 2))
  apply (kinetic.sub_const (relativePotential V x)).congr_deriv
  simp
  ring

/-- Noether's translation charge is the sum of the two canonical momenta. -/
theorem twoBody_momentum_of_symmetry (m₁ m₂ : ℝ) (V : ℝ → ℝ) (q : Trajectory (ℝ × ℝ))
    (h : EulerLagrange (twoBodyLagrangian m₁ m₂ V) q) :
    IsConst (fun t => m₁ * (q.velocity t).1 + m₂ * (q.velocity t).2) := by
  have conserved := noether_of_translation h (1, 1) (fun x v s => by
    simp only [twoBodyLagrangian, relativePotential_shift])
  have charge (t : ℝ) := twoBody_charge m₁ m₂ V (q.position t) (q.velocity t) (h.regular t)
  intro s t
  exact (charge s).symm.trans ((conserved s t).trans (charge t))

/-- Newton's coordinate form. Both forces are obtained by differentiating
the same interaction with respect to the corresponding position. -/
theorem twoBody_momentum_of_newton (m₁ m₂ : ℝ) (V : ℝ → ℝ) (q₁ q₂ : Trajectory ℝ)
    (hV : ∀ t, DifferentiableAt ℝ V (q₁.position t - q₂.position t))
    (first : ∀ t, m₁ * q₁.acceleration t =
      -deriv (fun x => relativePotential V (x, q₂.position t)) (q₁.position t))
    (second : ∀ t, m₂ * q₂.acceleration t =
      -deriv (fun y => relativePotential V (q₁.position t, y)) (q₂.position t)) :
    let P t := m₁ * q₁.velocity t + m₂ * q₂.velocity t
    (∀ t, HasDerivAt P 0 t) ∧ IsConst P := by
  intro P
  have zero (t : ℝ) : HasDerivAt P 0 t := by
    have grad := relativePotential_partials _ _ (hV t)
    have h₁ : HasDerivAt q₁.velocity (q₁.acceleration t) t := (q₁.differentiable_velocity t).hasDerivAt
    have h₂ : HasDerivAt q₂.velocity (q₂.acceleration t) t := (q₂.differentiable_velocity t).hasDerivAt
    apply ((h₁.const_mul m₁).add (h₂.const_mul m₂)).congr_deriv
    rw [first t, second t, grad.1.deriv, grad.2.deriv]
    ring
  exact ⟨zero, isConst_of_stationary zero⟩

/-! ## Linear drag and the exact obstruction to conservation -/

/-- A condition on a classical potential slope can be evaluated at the
ordinary derivative exactly when the potential is differentiable there. -/
@[scoped simp] theorem exists_potential_slope_iff {V : ℝ → ℝ} {x : ℝ} {P : ℝ → Prop} :
    (∃ g, HasDerivAt V g x ∧ P g) ↔ DifferentiableAt ℝ V x ∧ P (deriv V x) := by
  constructor
  · rintro ⟨g, hg, balance⟩
    exact ⟨hg.differentiableAt, hg.deriv.symm ▸ balance⟩
  · rintro ⟨hV, balance⟩
    exact ⟨deriv V x, hV.hasDerivAt, balance⟩

@[scoped simp] theorem differentiableAt_neg_potential (x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ => -y) x := differentiable_neg x

/-- Forget the slope witnesses when a conservative energy theorem takes the
scalar Newton equation along the path. -/
scoped instance {V x inertia : ℝ → ℝ} :
    Coe (∀ t, ∃ g, HasDerivAt V g (x t) ∧ inertia t = -g)
      (∀ t, inertia t = -deriv V (x t)) where
  coe h t := (exists_potential_slope_iff.mp (h t)).2

/-- Viscous motion requires a classical potential derivative at every
visited position. The potential may be nonsmooth elsewhere. -/
def DampedNewton (m γ : ℝ) (V : ℝ → ℝ) (q : Trajectory ℝ) : Prop :=
  ∀ t, ∃ g, HasDerivAt V g (q.position t) ∧ m * q.acceleration t = -g - γ * q.velocity t

theorem DampedNewton.regular {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (h : DampedNewton m γ V q) (t : ℝ) : DifferentiableAt ℝ V (q.position t) :=
  (exists_potential_slope_iff.mp (h t)).1

theorem DampedNewton.equation {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (h : DampedNewton m γ V q) (t : ℝ) :
    m * q.acceleration t = -deriv V (q.position t) - γ * q.velocity t :=
  (exists_potential_slope_iff.mp (h t)).2

theorem hasDerivAt_damped_energy {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (h : DampedNewton m γ V q) (t : ℝ) (hV : DifferentiableAt ℝ V (q.position t) := h.regular t) :
    HasDerivAt (energy m V q) (-γ * (q.velocity t) ^ 2) t := by
  apply (hasDerivAt_energy_of_force m q (F := -(γ * q.velocity t)) hV
    (by simpa only [sub_eq_add_neg] using h.equation t)).congr_deriv
  ring

theorem damped_energy_rate_nonpos {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (hγ : 0 ≤ γ) (h : DampedNewton m γ V q) (t : ℝ) : deriv (energy m V q) t ≤ 0 := by
  rw [(hasDerivAt_damped_energy h t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sq_nonneg _)

theorem damped_energy_antitone {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (hγ : 0 ≤ γ) (h : DampedNewton m γ V q) : Antitone (energy m V q) :=
  antitone_of_deriv_nonpos (fun t => (hasDerivAt_damped_energy h t).differentiableAt)
    (damped_energy_rate_nonpos hγ h)

theorem damped_energy_rate_neg_iff {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (hγ : 0 < γ) (h : DampedNewton m γ V q) (t : ℝ)
    (hV : DifferentiableAt ℝ V (q.position t) := h.regular t) :
    deriv (energy m V q) t < 0 ↔ q.velocity t ≠ 0 := by
  rw [(hasDerivAt_damped_energy h t hV).deriv, neg_mul, neg_lt_zero,
    mul_pos_iff_of_pos_left hγ, sq_pos_iff]

/-- For positive drag, global conservation fails exactly when the trajectory
moves at some time. Instantaneous rest alone says nothing about other times. -/
theorem damped_energy_nonconstant_iff {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (hγ : 0 < γ) (h : DampedNewton m γ V q)
    (hV : ∀ t, DifferentiableAt ℝ V (q.position t) := h.regular) :
    ¬ IsConst (energy m V q) ↔ ∃ t, q.velocity t ≠ 0 := by
  have iff_zero : IsConst (energy m V q) ↔ ∀ t, q.velocity t = 0 := by
    have balance := energy_const_iff_zero_power m V (fun t => -(γ * q.velocity t)) q hV
      (fun t => by simpa only [sub_eq_add_neg] using h.equation t)
    simpa [mul_eq_zero, hγ.ne'] using balance
  simpa using not_congr iff_zero

private theorem deriv_shift (f : ℝ → Q) (s : ℝ) :
    deriv (fun t => f (t + s)) = fun t => deriv f (t + s) :=
  funext fun t => deriv_comp_add_const f s t

/-- Translate the time origin of a path. -/
def Trajectory.shift (q : Trajectory Q) (s : ℝ) : Trajectory Q where
  position t := q.position (t + s)
  differentiable_position t :=
    ((q.differentiable_position (t + s)).hasDerivAt.comp_add_const t s).differentiableAt
  differentiable_velocity := by
    rw [deriv_shift]
    intro t
    exact ((q.differentiable_velocity (t + s)).hasDerivAt.comp_add_const t s).differentiableAt

/-- Resetting the clock preserves the autonomous Euler–Lagrange equation. -/
theorem EulerLagrange.shift {L : Q × Q → ℝ} {q : Trajectory Q} (h : EulerLagrange L q)
    (s : ℝ) : EulerLagrange L (q.shift s) := by
  have phase (t : ℝ) : (q.shift s).phase t = q.phase (t + s) := by
    simp only [Trajectory.phase, Trajectory.velocity, Trajectory.shift, deriv_shift]
  constructor
  · intro t
    rw [phase]
    exact h.regular (t + s)
  · intro t
    simp only [phase]
    exact (h.equation (t + s)).comp_add_const t s

/-- A constant drag coefficient leaves the equation autonomous. -/
theorem dampedNewton_shift {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (h : DampedNewton m γ V q) (s : ℝ) : DampedNewton m γ V (q.shift s) := by
  intro t
  simpa only [Trajectory.acceleration, Trajectory.velocity, Trajectory.shift, deriv_shift]
    using h (t + s)

/-- Recording a dissipative solution on a causal history preserves its energy
ordering between any two stages joined by a nonempty path. -/
theorem damped_energy_along_history {S : Type*} (history : CausalHistory S ℝ)
    {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ} (hγ : 0 ≤ γ) (h : DampedNewton m γ V q)
    {a b : S} (path : Relation.TransGen history.step a b) :
    energy m V q (history.date b) ≤ energy m V q (history.date a) :=
  damped_energy_antitone hγ h (history.earlier_of_ancestry path).le

/-! ## Exact solutions -/

/-- A trajectory for the tilted absolute-value potential cannot reach its
corner, for any mass or drag coefficient. -/
theorem not_dampedNewton_of_tilted_abs_at_zero {m γ : ℝ} {q : Trajectory ℝ} {t : ℝ}
    (atZero : q.position t = 0) : ¬ DampedNewton m γ (fun x => 2 * x + |x|) q := by
  intro motion
  have h := motion.regular t
  rw [atZero] at h
  have linear := (hasDerivAt_const_mul (x := (0 : ℝ)) 2).differentiableAt
  apply not_differentiableAt_abs_zero
  simpa only [Pi.sub_def, add_sub_cancel_left] using h.sub linear

/-- A particle starting at the origin with constant acceleration. -/
def ballistic (u a : ℝ) : Trajectory ℝ :=
  .ofDerivatives (fun t => u * t + a / 2 * t ^ 2) (fun t => u + a * t) (fun _ => a)
    (fun t => by
      apply ((hasDerivAt_const_mul (x := t) u).add
        ((hasDerivAt_pow 2 t).const_mul (a / 2))).congr_deriv
      ring) (fun t => (hasDerivAt_const_mul (x := t) a).const_add u)

/-- In the linear potential `V(x) = x`, the unit particle turns at time one.
Its kinetic and potential energies vary while their sum stays at one half. -/
theorem ballistic_energy :
    let q := ballistic 1 (-1)
    EulerLagrange (lagrangian 1 id) q ∧ (∀ t, energy 1 id q t = 1 / 2) ∧
      q.velocity 0 = 1 ∧ q.velocity 1 = 0 := by
  intro q
  have newton (t : ℝ) : 1 * q.acceleration t = -deriv id (q.position t) := by
    simp [q, ballistic]
  have hV := fun t => differentiableAt_id (𝕜 := ℝ) (x := q.position t)
  have conserved := (energy_conservation 1 id q hV newton).2
  refine ⟨(eulerLagrange_iff_newton 1 id q hV).2 newton, fun t => (conserved t 0).trans ?_, ?_, ?_⟩
  · have atZero : q.position 0 = 0 := by
      change 1 * (0 : ℝ) + (-1) / 2 * 0 ^ 2 = 0
      norm_num
    rw [energy, atZero]
    norm_num [q, ballistic]
  all_goals norm_num [q, ballistic]

/-- A linear interaction gives equal and opposite unit accelerations. Each
body exchanges momentum, and the total is identically one. -/
theorem interacting_pair :
    let q₁ := ballistic 1 (-1)
    let q₂ := ballistic 0 1
    (∀ t, q₁.acceleration t = -deriv (fun x => relativePotential id (x, q₂.position t)) (q₁.position t) ∧
      q₂.acceleration t = -deriv (fun y => relativePotential id (q₁.position t, y)) (q₂.position t)) ∧
    (∀ t, q₁.velocity t + q₂.velocity t = 1) ∧
    q₁.velocity 0 ≠ q₁.velocity 1 ∧ q₂.velocity 0 ≠ q₂.velocity 1 := by
  intro q₁ q₂
  have forces (t : ℝ) := relativePotential_partials (q₁.position t) (q₂.position t)
    (differentiableAt_id (𝕜 := ℝ))
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [(forces t).1.deriv, (forces t).2.deriv]
    simp [q₁, q₂, ballistic]
  · simp [q₁, q₂, ballistic]
  all_goals norm_num [q₁, q₂, ballistic]

/-- At any critical point a particle can remain at rest for any drag strength. -/
theorem equilibrium_with_drag (m γ x : ℝ) {V : ℝ → ℝ} (hV : HasDerivAt V 0 x) :
    ∃ q : Trajectory ℝ, DampedNewton m γ V q ∧
      (∀ t, q.position t = x) ∧ ∀ t, energy m V q t = V x := by
  let q : Trajectory ℝ := .ofDerivatives (fun _ => x) (fun _ => 0) (fun _ => 0)
    (fun t => hasDerivAt_const t x) (fun t => hasDerivAt_const t 0)
  refine ⟨q, fun t => ?_, fun _ => rfl, fun t => ?_⟩
  · exact ⟨0, hV, by simp [q]⟩
  · simp [energy, q, Trajectory.ofDerivatives, Trajectory.velocity]

/-- A particle can stay at a fixed position exactly when the potential has
classical derivative zero there. This also covers zero mass and zero drag. -/
theorem equilibrium_with_drag_iff (m γ x : ℝ) (V : ℝ → ℝ) :
    (∃ q : Trajectory ℝ, DampedNewton m γ V q ∧ ∀ t, q.position t = x) ↔
      HasDerivAt V 0 x := by
  constructor
  · rintro ⟨q, motion, rest⟩
    have hv : q.velocity = fun _ => 0 := by simp [Trajectory.velocity, funext rest]
    obtain ⟨g, slope, balance⟩ := motion 0
    have hg : g = 0 := by simpa [Trajectory.acceleration, hv] using balance.symm
    simpa only [rest 0, hg] using slope
  · intro slope
    obtain ⟨q, motion, rest, _⟩ := equilibrium_with_drag m γ x slope
    exact ⟨q, motion, rest⟩

/-- The critically damped unit oscillator released from rest at displacement
one has position `(1 + t) exp(-t)` and velocity `-t exp(-t)`. -/
def criticalOscillator : Trajectory ℝ :=
  .ofDerivatives (fun t => (1 + t) * decay 1 1 t) (fun t => -t * decay 1 1 t)
    (fun t => (t - 1) * decay 1 1 t)
    (fun t => by
      apply (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_decay 1 1 t)).congr_deriv
      ring)
    (fun t => by
      apply ((hasDerivAt_id' t).neg.mul (hasDerivAt_decay 1 1 t)).congr_deriv
      simp only [Pi.neg_apply]
      ring)

/-- The initial power is zero, yet energy strictly decreases on the whole
forward time interval. All time shifts obey the same damped equation. -/
theorem criticalOscillator_energy :
    let V := fun x : ℝ => x ^ 2 / 2
    let E := energy 1 V criticalOscillator
    (∀ s, DampedNewton 1 2 V (criticalOscillator.shift s)) ∧
      HasDerivAt E 0 0 ∧ StrictAntiOn E (Set.Ici 0) := by
  intro V E
  have hV (x : ℝ) : HasDerivAt V x x := by
    apply ((hasDerivAt_pow 2 x).div_const 2).congr_deriv
    ring
  have motion : DampedNewton 1 2 V criticalOscillator := by
    intro t
    refine ⟨_, hV _, ?_⟩
    simp only [criticalOscillator, Trajectory.acceleration_ofDerivatives,
      Trajectory.velocity_ofDerivatives]
    change 1 * ((t - 1) * decay 1 1 t) =
      -((1 + t) * decay 1 1 t) - 2 * (-t * decay 1 1 t)
    ring
  have slope (t : ℝ) := hasDerivAt_damped_energy motion t
  refine ⟨dampedNewton_shift motion, (slope 0).congr_deriv ?_, ?_⟩
  · simp [criticalOscillator]
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr (fun t => (slope t).continuousAt)).continuousOn
    intro t ht
    rw [interior_Ici] at ht
    apply (damped_energy_rate_neg_iff (by norm_num) motion t).2
    simpa only [criticalOscillator, Trajectory.velocity_ofDerivatives] using
      mul_ne_zero (neg_ne_zero.mpr (ne_of_gt ht)) (decay_pos zero_lt_one 1 t).ne'

end

end DDF.Physics.NoetherSymmetryAndConservation
