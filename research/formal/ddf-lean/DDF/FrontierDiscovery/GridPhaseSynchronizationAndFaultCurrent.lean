import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.WeightedGraphLaplaciansAndFlows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Grid Phase Synchronization, Isolated Parallel Likeness, and Endogenous Fault Current

This module formalizes AC phasor coupling and Kuramoto / swing-equation phase synchronization
between oscillator nodes and an invariant infinite-bus electrical reference `(V₀, ω₀, φ₀)`
across tie conductance `g ≥ 0` and symmetric nonnegative inter-node coupling `K : ι → ι → ℝ`.

## Main Results

1. **Isolated Parallel Likeness vs. Live Participation**
   (`parallel_likeness_zero_power_exchange`, `isolated_likeness_vs_live_perturbation_response`):
   When tie conductance `g = 0`, even exact parallel state likeness (`V = V₀`, `ω = ω₀`,
   `φ = φ₀`) exchanges identically zero active power, reactive power, fault power, and
   synchronizing torque; any live power exchange or restoring torque requires `g > 0`.

2. **Invariant-Bus Endogenous Fault-Current Law**
   (`phasorMismatchSq_eq_voltage_and_phase`, `fault_power_pos_iff_phase_mismatch`,
   `fault_power_monotone_in_mismatch`, `fault_power_strictMono_in_coupling`,
   `endogenous_fault_power_under_invariant_bus`):
   Connecting the complex phasor squared norm `|V e^{i φ} - V₀ e^{i φ₀}|^2` algebraically to
   `(V - V₀)^2 + 2 * V * V₀ * (1 - cos (φ - φ₀))`, fault dissipation under positive coupling
   `g > 0` and positive voltages `V, V₀ > 0` vanishes if and only if `V = V₀` and
   `cos (φ - φ₀) = 1`, is strictly positive for any amplitude or phase mismatch, increases
   strictly with phase mismatch `|φ - φ₀| ≤ π` and (for any nonzero mismatch) with coupling
   `g`, and arises with the infinite-bus reference `(V₀, ω₀, φ₀)` held completely constant.

3. **Synchronizing Restoring Torque, Antiphase Saddle, and Lyapunov Descent**
   (`synchronizing_torque_sign_and_stability`, `kuramoto_potential_strict_lyapunov_descent`,
   `hasDerivAt_swingEnergy`, `swingEnergy_antitone_of_damping`,
   `swingEnergy_conserved_of_undamped`, `swingEnergy_strictAnti_of_slip`):
   For `syncTorque g V V₀ Δφ = -g * V * V₀ * sin Δφ` and synchronizing potential
   `syncPotential g V V₀ Δφ = g * V * V₀ * (1 - cos Δφ)`, `Δφ = 0` is a stable global minimum
   with positive curvature `g * V * V₀ > 0`, whereas `Δφ = π` is an unstable antiphase
   equilibrium attaining the global maximum of `syncPotential` with negative curvature
   `-(g * V * V₀) < 0` and maximum matched-voltage fault power `4 * g * V₀ * V₀`. Overdamped
   Kuramoto flows remaining in `(-π, π) \ {0}` on the interior of a convex interval `D`
   descend strictly in `syncPotential` on `D`, and damped second-order swing trajectories
   dissipate mechanical plus synchronizing energy at exact rate `-D * ω^2`.

4. **Cross-Strata Nonlinear Integrability Bridge**
   (`kuramoto_halfAngleTangent_eq_decay`, `kuramoto_syncPotential_tendsto_zero`,
   `kuramotoTrajectory_strict_lyapunov_descent_and_sync`,
   `voltage_relaxation_eq_relax_and_tendsto`):
   Via the half-angle tangent `tan(Δφ / 2) = sin(Δφ / 2) / cos(Δφ / 2)`, every nonlinear
   overdamped Kuramoto synchronization trajectory on `[0, ∞)` staying away from antiphase
   transforms exactly into the first-order exponential `decay` of
   `DDF.Foundations.DynamicalSystemsAndControl`, yielding an explicit global analytic
   solution `2 * arctan (decay y₀ (g * V * V₀) t)` with proven asymptotic convergence of
   phase mismatch and potential to zero whenever `g > 0`, `V > 0`, and `V₀ > 0`.

5. **Coupled-Network Harmonic Disturbance Propagation and Dissipation Decomposition**
   (`network_fault_dissipation_decomposition`, `network_dissipation_eq_zero_iff`,
   `misaligned_node_raises_coupled_neighbor_stress`,
   `single_neighbor_drift_strictly_raises_stress`,
   `misaligned_neighbor_exerts_destabilizing_torque`,
   `hasDerivAt_networkPotential_along_kuramoto`, `networkPotential_antitone_along_kuramoto`):
   On any finite coupled network with symmetric inter-node conductances `K`, total nodal plus
   bus active power injection decomposes identically into bus mismatch dissipation plus
   inter-node coupling dissipation. With nonnegative `K`, a bus-aligned node coupled
   (`K i j > 0`) to a drifting neighbor experiences strictly elevated coupling stress (and,
   when all other nodes sit at `φ₀` with `0 < δ < π` and positive voltages, strictly positive
   destabilizing torque) even while its own bus alignment remains intact, and multi-node
   overdamped Kuramoto dynamics dissipate total network synchronizing potential at exact rate
   `-∑ i, (nodeNetTorque ... i)^2`.
-/

namespace DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent

open Filter
open scoped BigOperators Topology
open DDF.Foundations.DynamicalSystemsAndControl
  (decay hasDerivAt_decay tendsto_decay_atTop decay_unique_on
   relax tendsto_relax_atTop relax_unique_on)
open DDF.Foundations.WeightedGraphLaplaciansAndFlows
  (hasDerivAt_pairPotential_sum_of_symm
   dissipative_antitone dissipative_strictAntiOn_of_interior_pos
   damped_mechanical_energy_hasDerivAt damped_mechanical_energy_antitone
   undamped_mechanical_energy_const damped_mechanical_energy_strictAntiOn)

noncomputable section

/-! ## Section 1: AC Phasors, Infinite-Bus Reference, and Isolated Parallel Likeness -/

/-- An invariant infinite-bus electrical reference holding constant voltage magnitude,
synchronous angular frequency, and reference phase angle. -/
structure InfiniteBus where
  voltage : ℝ
  frequency : ℝ
  phase : ℝ

/-- An AC oscillator node characterized by voltage magnitude, angular frequency, and phase. -/
structure OscillatorNode where
  voltage : ℝ
  frequency : ℝ
  phase : ℝ

/-- Real (in-phase) component of the AC voltage phasor `V * exp(i * φ)`. -/
def phasorRe (V φ : ℝ) : ℝ := V * Real.cos φ

/-- Imaginary (quadrature) component of the AC voltage phasor `V * exp(i * φ)`. -/
def phasorIm (V φ : ℝ) : ℝ := V * Real.sin φ

/-- Squared Euclidean norm `|V e^{i φ} - V₀ e^{i φ₀}|^2` of the complex voltage phasor
difference between `(V, φ)` and `(V₀, φ₀)`. -/
def phasorMismatchSq (V φ V₀ φ₀ : ℝ) : ℝ :=
  (phasorRe V φ - phasorRe V₀ φ₀) ^ 2 + (phasorIm V φ - phasorIm V₀ φ₀) ^ 2

/-- Ohmic mismatch dissipation (fault power) across a tie of conductance `g` joining
phasors `(V, φ)` and `(V₀, φ₀)`. -/
def faultPower (g V φ V₀ φ₀ : ℝ) : ℝ :=
  g * phasorMismatchSq V φ V₀ φ₀

/-- Active power injected by the node `(V, φ)` into a resistive tie of conductance `g`
connected to `(V₀, φ₀)`. -/
def activePowerExchange (g V φ V₀ φ₀ : ℝ) : ℝ :=
  g * (V ^ 2 - V * V₀ * Real.cos (φ - φ₀))

/-- Active power injected by the reference bus `(V₀, φ₀)` into a tie of conductance `g`
connected to `(V, φ)`. -/
def busActivePower (g V φ V₀ φ₀ : ℝ) : ℝ :=
  g * (V₀ ^ 2 - V * V₀ * Real.cos (φ - φ₀))

/-- Quadrature / reactive power exchange on a tie of coupling `g` between `(V, φ)` and
`(V₀, φ₀)`. -/
def reactivePowerExchange (g V φ V₀ φ₀ : ℝ) : ℝ :=
  -g * V * V₀ * Real.sin (φ - φ₀)

/-- Kuramoto / swing-equation synchronizing restoring torque acting on a node at phase
mismatch `Δφ = φ - φ₀`. -/
def syncTorque (g V V₀ Δφ : ℝ) : ℝ :=
  -g * V * V₀ * Real.sin Δφ

/-- Synchronizing phase potential energy `U(Δφ) = g * V * V₀ * (1 - cos Δφ)`. -/
def syncPotential (g V V₀ Δφ : ℝ) : ℝ :=
  g * V * V₀ * (1 - Real.cos Δφ)

/-- Exact parallel likeness between a node and an infinite bus: matched voltage magnitude,
matched angular frequency, and matched phase angle. -/
def ParallelLikeness (node : OscillatorNode) (bus : InfiniteBus) : Prop :=
  node.voltage = bus.voltage ∧ node.frequency = bus.frequency ∧ node.phase = bus.phase

/-- Exact algebraic and trigonometric identity linking the squared complex phasor difference
`|V e^{i φ} - V₀ e^{i φ₀}|^2` to amplitude mismatch squared plus the cosine phase defect. -/
theorem phasorMismatchSq_eq_voltage_and_phase (V φ V₀ φ₀ : ℝ) :
    phasorMismatchSq V φ V₀ φ₀ =
      (V - V₀) ^ 2 + 2 * V * V₀ * (1 - Real.cos (φ - φ₀)) := by
  dsimp only [phasorMismatchSq, phasorRe, phasorIm]
  rw [Real.cos_sub]
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h2 : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₀
  calc
    (V * Real.cos φ - V₀ * Real.cos φ₀) ^ 2 + (V * Real.sin φ - V₀ * Real.sin φ₀) ^ 2
        = V ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            V₀ ^ 2 * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) -
            2 * V * V₀ * (Real.cos φ * Real.cos φ₀ + Real.sin φ * Real.sin φ₀) := by ring
    _ = V ^ 2 * 1 + V₀ ^ 2 * 1 -
            2 * V * V₀ * (Real.cos φ * Real.cos φ₀ + Real.sin φ * Real.sin φ₀) := by
          rw [h1, h2]
    _ = (V - V₀) ^ 2 +
            2 * V * V₀ * (1 - (Real.cos φ * Real.cos φ₀ + Real.sin φ * Real.sin φ₀)) := by
          ring

theorem phasorMismatchSq_nonneg (V φ V₀ φ₀ : ℝ) : 0 ≤ phasorMismatchSq V φ V₀ φ₀ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem phasorMismatchSq_comm (V₁ φ₁ V₂ φ₂ : ℝ) :
    phasorMismatchSq V₁ φ₁ V₂ φ₂ = phasorMismatchSq V₂ φ₂ V₁ φ₁ := by
  dsimp only [phasorMismatchSq]
  ring

@[simp] theorem phasorMismatchSq_self (V φ : ℝ) : phasorMismatchSq V φ V φ = 0 := by
  dsimp only [phasorMismatchSq]
  ring

/-- Fault power decomposes identically into resistive amplitude-mismatch dissipation plus
twice the synchronizing phase potential. -/
theorem faultPower_eq_voltage_and_phase (g V φ V₀ φ₀ : ℝ) :
    faultPower g V φ V₀ φ₀ =
      g * ((V - V₀) ^ 2 + 2 * V * V₀ * (1 - Real.cos (φ - φ₀))) := by
  dsimp only [faultPower]
  rw [phasorMismatchSq_eq_voltage_and_phase]

theorem faultPower_eq_voltage_add_two_syncPotential (g V φ V₀ φ₀ : ℝ) :
    faultPower g V φ V₀ φ₀ = g * (V - V₀) ^ 2 + 2 * syncPotential g V V₀ (φ - φ₀) := by
  rw [faultPower_eq_voltage_and_phase]
  dsimp only [syncPotential]
  ring

/-- Single-tie active power balance: the sum of active powers injected by the node and by
the bus into the tie equals the exact Ohmic fault power dissipated across the tie. -/
theorem activePower_sum_eq_faultPower (g V φ V₀ φ₀ : ℝ) :
    activePowerExchange g V φ V₀ φ₀ + busActivePower g V φ V₀ φ₀ =
      faultPower g V φ V₀ φ₀ := by
  rw [faultPower_eq_voltage_and_phase]
  dsimp only [activePowerExchange, busActivePower]
  ring

/-- Single-tie reactive power exchange is skew-symmetric between node and bus. -/
theorem reactivePower_balance (g V φ V₀ φ₀ : ℝ) :
    reactivePowerExchange g V φ V₀ φ₀ + reactivePowerExchange g V₀ φ₀ V φ = 0 := by
  dsimp only [reactivePowerExchange]
  have hsin : Real.sin (φ₀ - φ) = -Real.sin (φ - φ₀) := by
    rw [← Real.sin_neg (φ - φ₀), neg_sub]
  rw [hsin]
  ring

/-- Isolated parallel likeness versus live participation:
1. When tie conductance `g = 0`, even exact parallel likeness (`V = V₀`, `ω = ω₀`, `φ = φ₀`)
   exchanges identically zero active power, bus active power, reactive power, synchronizing
   torque, fault power, and synchronizing potential.
2. Conversely, for `g ≥ 0`, any nonzero active exchange, reactive exchange, synchronizing
   torque, fault power, or synchronizing potential requires strictly positive coupling `0 < g`. -/
theorem parallel_likeness_zero_power_exchange
    (node : OscillatorNode) (bus : InfiniteBus) :
    (ParallelLikeness node bus →
      activePowerExchange 0 node.voltage node.phase bus.voltage bus.phase = 0 ∧
      busActivePower 0 node.voltage node.phase bus.voltage bus.phase = 0 ∧
      reactivePowerExchange 0 node.voltage node.phase bus.voltage bus.phase = 0 ∧
      syncTorque 0 node.voltage bus.voltage (node.phase - bus.phase) = 0 ∧
      faultPower 0 node.voltage node.phase bus.voltage bus.phase = 0 ∧
      syncPotential 0 node.voltage bus.voltage (node.phase - bus.phase) = 0) ∧
    (∀ g : ℝ, 0 ≤ g →
      (activePowerExchange g node.voltage node.phase bus.voltage bus.phase ≠ 0 ∨
       reactivePowerExchange g node.voltage node.phase bus.voltage bus.phase ≠ 0 ∨
       syncTorque g node.voltage bus.voltage (node.phase - bus.phase) ≠ 0 ∨
       faultPower g node.voltage node.phase bus.voltage bus.phase ≠ 0 ∨
       syncPotential g node.voltage bus.voltage (node.phase - bus.phase) ≠ 0) →
      0 < g) := by
  constructor
  · intro _
    simp [activePowerExchange, busActivePower, reactivePowerExchange, syncTorque,
      faultPower, syncPotential]
  · intro g hg hne
    rcases lt_or_eq_of_le hg with hpos | rfl
    · exact hpos
    · simp [activePowerExchange, reactivePowerExchange, syncTorque,
        faultPower, syncPotential] at hne

/-- Perturbation separation between isolated parallel likeness (`g = 0`) and live coupling
(`g > 0`): under any phase displacement `δ ∈ (-π, π) \ {0}` from an invariant bus
with `V₀ > 0`, the isolated node feels zero restoring torque and zero reactive exchange,
whereas the live-coupled node experiences strictly restoring torque (`δ * τ < 0`) and
strictly positive synchronizing potential. -/
theorem isolated_likeness_vs_live_perturbation_response
    {g : ℝ} (hg : 0 < g) (bus : InfiniteBus) (hV₀ : 0 < bus.voltage)
    {δ : ℝ} (hlo : -Real.pi < δ) (hhi : δ < Real.pi) (hδ : δ ≠ 0) :
    syncTorque 0 bus.voltage bus.voltage δ = 0 ∧
    reactivePowerExchange 0 bus.voltage (bus.phase + δ) bus.voltage bus.phase = 0 ∧
    δ * syncTorque g bus.voltage bus.voltage δ < 0 ∧
    0 < syncPotential g bus.voltage bus.voltage δ := by
  have hk : 0 < g * bus.voltage * bus.voltage := mul_pos (mul_pos hg hV₀) hV₀
  have hrestore : δ * syncTorque g bus.voltage bus.voltage δ < 0 := by
    dsimp only [syncTorque]
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · have hsin : Real.sin δ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg hlo
      have htorq : 0 < -g * bus.voltage * bus.voltage * Real.sin δ := by
        have hp : 0 < (g * bus.voltage * bus.voltage) * (-Real.sin δ) :=
          mul_pos hk (neg_pos.mpr hsin)
        linarith
      exact mul_neg_of_neg_of_pos hneg htorq
    · have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hpos hhi
      have htorq : -g * bus.voltage * bus.voltage * Real.sin δ < 0 := by
        have hp : 0 < (g * bus.voltage * bus.voltage) * Real.sin δ := mul_pos hk hsin
        linarith
      exact mul_neg_of_pos_of_neg hpos htorq
  have hcos_lt : Real.cos δ < 1 := by
    have hle : Real.cos δ ≤ 1 := Real.cos_le_one δ
    refine lt_of_le_of_ne hle fun hEq => hδ ?_
    have hlo2 : -(2 * Real.pi) < δ := by linarith [Real.pi_pos]
    have hhi2 : δ < 2 * Real.pi := by linarith [Real.pi_pos]
    exact (Real.cos_eq_one_iff_of_lt_of_lt hlo2 hhi2).mp hEq
  have hpot : 0 < syncPotential g bus.voltage bus.voltage δ := by
    dsimp only [syncPotential]
    exact mul_pos hk (sub_pos.mpr hcos_lt)
  exact ⟨by simp [syncTorque], by simp [reactivePowerExchange], hrestore, hpot⟩

/-! ## Section 2: Invariant-Bus Endogenous Fault-Current Law -/

theorem faultPower_nonneg {g : ℝ} (hg : 0 ≤ g) (V φ V₀ φ₀ : ℝ) :
    0 ≤ faultPower g V φ V₀ φ₀ :=
  mul_nonneg hg (phasorMismatchSq_nonneg V φ V₀ φ₀)

/-- Exact zero-mismatch characterization of the complex phasor squared norm for positive
voltage magnitudes `V, V₀ > 0`. -/
theorem phasorMismatchSq_eq_zero_iff {V V₀ : ℝ} (hV : 0 < V) (hV₀ : 0 < V₀) (φ φ₀ : ℝ) :
    phasorMismatchSq V φ V₀ φ₀ = 0 ↔ V = V₀ ∧ Real.cos (φ - φ₀) = 1 := by
  rw [phasorMismatchSq_eq_voltage_and_phase]
  have h2VV₀_pos : 0 < 2 * V * V₀ := mul_pos (mul_pos (by norm_num) hV) hV₀
  constructor
  · intro h
    have hsq_nn : 0 ≤ (V - V₀) ^ 2 := sq_nonneg (V - V₀)
    have hcos_nn : 0 ≤ 1 - Real.cos (φ - φ₀) := sub_nonneg.mpr (Real.cos_le_one (φ - φ₀))
    have hprod_nn : 0 ≤ 2 * V * V₀ * (1 - Real.cos (φ - φ₀)) :=
      mul_nonneg h2VV₀_pos.le hcos_nn
    have hsq_zero : (V - V₀) ^ 2 = 0 := by linarith
    have hprod_zero : 2 * V * V₀ * (1 - Real.cos (φ - φ₀)) = 0 := by linarith
    have hV_eq : V = V₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have h1cos : 1 - Real.cos (φ - φ₀) = 0 :=
      (mul_eq_zero.mp hprod_zero).resolve_left h2VV₀_pos.ne'
    exact ⟨hV_eq, by linarith⟩
  · rintro ⟨rfl, hcos⟩
    rw [hcos]
    ring

/-- Matched amplitude and unit cosine alignment imply identical real and imaginary phasor
coordinates (providing transitivity of phase-and-amplitude alignment without angle moduli). -/
theorem phasor_eq_of_eq_and_cos_sub_eq_one {V V₀ : ℝ} (hV : V = V₀) {φ φ₀ : ℝ}
    (hcos : Real.cos (φ - φ₀) = 1) :
    phasorRe V φ = phasorRe V₀ φ₀ ∧ phasorIm V φ = phasorIm V₀ φ₀ := by
  have hzero : phasorMismatchSq V φ V₀ φ₀ = 0 := by
    rw [phasorMismatchSq_eq_voltage_and_phase, hV, hcos]
    ring
  dsimp only [phasorMismatchSq] at hzero
  have hre_sq : (phasorRe V φ - phasorRe V₀ φ₀) ^ 2 = 0 := by
    linarith [sq_nonneg (phasorRe V φ - phasorRe V₀ φ₀),
      sq_nonneg (phasorIm V φ - phasorIm V₀ φ₀)]
  have him_sq : (phasorIm V φ - phasorIm V₀ φ₀) ^ 2 = 0 := by
    linarith [sq_nonneg (phasorRe V φ - phasorRe V₀ φ₀),
      sq_nonneg (phasorIm V φ - phasorIm V₀ φ₀)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hre_sq),
    sub_eq_zero.mp (sq_eq_zero_iff.mp him_sq)⟩

/-- Exact zero-fault characterization: for `g > 0`, `V > 0`, and `V₀ > 0`, fault power
vanishes if and only if both voltage magnitude and phase match the bus (`cos (φ - φ₀) = 1`). -/
theorem fault_power_eq_zero_iff {g V V₀ : ℝ}
    (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀) (φ φ₀ : ℝ) :
    faultPower g V φ V₀ φ₀ = 0 ↔ V = V₀ ∧ Real.cos (φ - φ₀) = 1 := by
  dsimp only [faultPower]
  rw [mul_eq_zero, or_iff_right hg.ne', phasorMismatchSq_eq_zero_iff hV hV₀]

/-- Invariant-bus endogenous fault-current law:
Under positive coupling `g > 0` and positive voltages `V, V₀ > 0`, fault dissipation is
strictly positive if and only if either voltage mismatches (`V ≠ V₀`) or phase mismatches
(`cos (φ - φ₀) < 1`). -/
theorem fault_power_pos_iff_phase_mismatch {g V V₀ : ℝ}
    (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀) (φ φ₀ : ℝ) :
    0 < faultPower g V φ V₀ φ₀ ↔ V ≠ V₀ ∨ Real.cos (φ - φ₀) < 1 := by
  have hnn : 0 ≤ faultPower g V φ V₀ φ₀ := faultPower_nonneg hg.le V φ V₀ φ₀
  have hcos_le : Real.cos (φ - φ₀) ≤ 1 := Real.cos_le_one (φ - φ₀)
  have hpos_iff_ne : 0 < faultPower g V φ V₀ φ₀ ↔ faultPower g V φ V₀ φ₀ ≠ 0 :=
    ⟨ne_of_gt, fun h => lt_of_le_of_ne hnn h.symm⟩
  rw [hpos_iff_ne, ne_eq, fault_power_eq_zero_iff hg hV hV₀ φ φ₀, not_and_or]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne hcos_le h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (ne_of_lt h)

/-- Principal-angle specialization: at matched amplitude `V = V₀ > 0` and `φ - φ₀ ∈ (-2π, 2π)`,
fault power under `g > 0` is strictly positive if and only if `φ ≠ φ₀`. -/
theorem fault_power_pos_iff_phase_ne_of_matched_voltage {g V₀ φ φ₀ : ℝ}
    (hg : 0 < g) (hV₀ : 0 < V₀)
    (hlo : -(2 * Real.pi) < φ - φ₀) (hhi : φ - φ₀ < 2 * Real.pi) :
    0 < faultPower g V₀ φ V₀ φ₀ ↔ φ ≠ φ₀ := by
  rw [fault_power_pos_iff_phase_mismatch hg hV₀ hV₀ φ φ₀]
  have hcos_le : Real.cos (φ - φ₀) ≤ 1 := Real.cos_le_one (φ - φ₀)
  constructor
  · rintro (h | h)
    · exact False.elim (h rfl)
    · intro hEq
      subst hEq
      simp at h
  · intro hne
    refine Or.inr (lt_of_le_of_ne hcos_le fun hcos1 => hne ?_)
    exact sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos1)

/-- Strict monotonicity of fault power in phase mismatch magnitude `|φ - φ₀|` on `[0, π]`. -/
theorem fault_power_monotone_in_mismatch {g V V₀ φ₀ φ₁ φ₂ : ℝ}
    (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀)
    (hlt : |φ₁ - φ₀| < |φ₂ - φ₀|) (hpi : |φ₂ - φ₀| ≤ Real.pi) :
    faultPower g V φ₁ V₀ φ₀ < faultPower g V φ₂ V₀ φ₀ := by
  rw [faultPower_eq_voltage_and_phase, faultPower_eq_voltage_and_phase]
  have hcos : Real.cos (φ₂ - φ₀) < Real.cos (φ₁ - φ₀) := by
    rw [← Real.cos_abs (φ₁ - φ₀), ← Real.cos_abs (φ₂ - φ₀)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi hlt
  have h2VV₀ : 0 < 2 * V * V₀ := mul_pos (mul_pos (by norm_num) hV) hV₀
  have hinner :
      (V - V₀) ^ 2 + 2 * V * V₀ * (1 - Real.cos (φ₁ - φ₀)) <
        (V - V₀) ^ 2 + 2 * V * V₀ * (1 - Real.cos (φ₂ - φ₀)) := by
    have hmul := mul_lt_mul_of_pos_left (show 1 - Real.cos (φ₁ - φ₀) < 1 - Real.cos (φ₂ - φ₀) by
      linarith) h2VV₀
    linarith
  exact mul_lt_mul_of_pos_left hinner hg

/-- Strict monotonicity of fault power in coupling conductance `g` for any nonzero mismatch.
Closing the breaker from `g = 0` to `g > 0` or strengthening tie conductance strictly raises
fault dissipation while the bus `(V₀, φ₀)` remains unchanged. -/
theorem fault_power_strictMono_in_coupling {g₁ g₂ V V₀ : ℝ}
    (hg : g₁ < g₂) (hV : 0 < V) (hV₀ : 0 < V₀) {φ φ₀ : ℝ}
    (hmis : V ≠ V₀ ∨ Real.cos (φ - φ₀) < 1) :
    faultPower g₁ V φ V₀ φ₀ < faultPower g₂ V φ V₀ φ₀ := by
  have hpos : 0 < phasorMismatchSq V φ V₀ φ₀ := by
    have h1 := (fault_power_pos_iff_phase_mismatch zero_lt_one hV hV₀ φ φ₀).2 hmis
    simpa only [faultPower, one_mul] using h1
  dsimp only [faultPower]
  exact mul_lt_mul_of_pos_right hg hpos

/-- Endogenous fault power under a completely invariant infinite bus:
Holding `bus` fixed with `0 < bus.voltage`, an aligned node incurs identically zero fault
power at every conductance `g₁ < g₂`, while a misaligned node incurs strictly positive fault
power that increases strictly with coupling conductance. -/
theorem endogenous_fault_power_under_invariant_bus
    (bus : InfiniteBus) (hV₀ : 0 < bus.voltage)
    (aligned misaligned : OscillatorNode)
    (halign : ParallelLikeness aligned bus)
    (hVm : 0 < misaligned.voltage)
    (hmis : misaligned.voltage ≠ bus.voltage ∨
      Real.cos (misaligned.phase - bus.phase) < 1)
    {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg12 : g₁ < g₂) :
    faultPower g₁ aligned.voltage aligned.phase bus.voltage bus.phase = 0 ∧
    faultPower g₂ aligned.voltage aligned.phase bus.voltage bus.phase = 0 ∧
    0 < faultPower g₁ misaligned.voltage misaligned.phase bus.voltage bus.phase ∧
    faultPower g₁ misaligned.voltage misaligned.phase bus.voltage bus.phase <
      faultPower g₂ misaligned.voltage misaligned.phase bus.voltage bus.phase := by
  have halign_zero : ∀ g : ℝ,
      faultPower g aligned.voltage aligned.phase bus.voltage bus.phase = 0 := by
    intro g
    dsimp only [faultPower]
    rw [halign.1, halign.2.2, phasorMismatchSq_self, mul_zero]
  exact ⟨halign_zero g₁, halign_zero g₂,
    (fault_power_pos_iff_phase_mismatch hg₁ hVm hV₀ misaligned.phase bus.phase).2 hmis,
    fault_power_strictMono_in_coupling hg12 hVm hV₀ hmis⟩

/-! ## Section 3: Synchronizing Torque, Antiphase Saddle, and Lyapunov Descent -/

/-- The synchronizing potential `U(Δφ) = g * V * V₀ * (1 - cos Δφ)` has derivative
`g * V * V₀ * sin Δφ`. -/
theorem hasDerivAt_syncPotential (g V V₀ Δφ : ℝ) :
    HasDerivAt (syncPotential g V V₀) (g * V * V₀ * Real.sin Δφ) Δφ := by
  unfold syncPotential
  have hcos : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin Δφ) Δφ := by
    apply ((Real.hasDerivAt_cos Δφ).const_sub 1).congr_deriv
    ring
  exact hcos.const_mul (g * V * V₀)

/-- The Kuramoto restoring torque is the negative gradient of the synchronizing potential. -/
theorem syncTorque_eq_neg_deriv_syncPotential (g V V₀ Δφ : ℝ) :
    syncTorque g V V₀ Δφ = -deriv (syncPotential g V V₀) Δφ := by
  rw [(hasDerivAt_syncPotential g V V₀ Δφ).deriv]
  dsimp only [syncTorque]
  ring

/-- The second derivative (curvature) of the synchronizing potential is `g * V * V₀ * cos Δφ`. -/
theorem hasDerivAt_deriv_syncPotential (g V V₀ Δφ : ℝ) :
    HasDerivAt (deriv (syncPotential g V V₀)) (g * V * V₀ * Real.cos Δφ) Δφ := by
  rw [show deriv (syncPotential g V V₀) = fun x => g * V * V₀ * Real.sin x from
    funext fun x => (hasDerivAt_syncPotential g V V₀ x).deriv]
  exact (Real.hasDerivAt_sin Δφ).const_mul (g * V * V₀)

@[simp] theorem syncPotential_zero (g V V₀ : ℝ) : syncPotential g V V₀ 0 = 0 := by
  simp [syncPotential]

theorem syncPotential_pi (g V V₀ : ℝ) : syncPotential g V V₀ Real.pi = 2 * g * V * V₀ := by
  dsimp only [syncPotential]
  rw [Real.cos_pi]
  ring

theorem syncPotential_bounds {g V V₀ : ℝ} (hg : 0 ≤ g) (hV : 0 ≤ V) (hV₀ : 0 ≤ V₀) (Δφ : ℝ) :
    0 ≤ syncPotential g V V₀ Δφ ∧ syncPotential g V V₀ Δφ ≤ 2 * g * V * V₀ := by
  have hk : 0 ≤ g * V * V₀ := mul_nonneg (mul_nonneg hg hV) hV₀
  have hle1 : Real.cos Δφ ≤ 1 := Real.cos_le_one Δφ
  have hge1 : -1 ≤ Real.cos Δφ := Real.neg_one_le_cos Δφ
  dsimp only [syncPotential]
  constructor
  · exact mul_nonneg hk (by linarith)
  · have h := mul_le_mul_of_nonneg_left (show 1 - Real.cos Δφ ≤ 2 by linarith) hk
    linarith

/-- Antiphase (`φ = φ₀ + π`) attains the global phase maximum of fault power `g * (V + V₀)^2`,
which equals `4 * g * V * V₀` whenever `V = V₀`. -/
theorem antiphase_fault_power_max {g V V₀ : ℝ}
    (hg : 0 ≤ g) (hV : 0 ≤ V) (hV₀ : 0 ≤ V₀) (φ₀ : ℝ) :
    (∀ φ, faultPower g V φ V₀ φ₀ ≤ faultPower g V (φ₀ + Real.pi) V₀ φ₀) ∧
    faultPower g V (φ₀ + Real.pi) V₀ φ₀ = g * (V + V₀) ^ 2 ∧
    (V = V₀ → faultPower g V (φ₀ + Real.pi) V₀ φ₀ = 4 * g * V * V₀) := by
  have hanti : faultPower g V (φ₀ + Real.pi) V₀ φ₀ = g * (V + V₀) ^ 2 := by
    rw [faultPower_eq_voltage_and_phase, add_sub_cancel_left, Real.cos_pi]
    ring
  refine ⟨fun φ => ?_, hanti, fun hEq => by rw [hanti, hEq]; ring⟩
  rw [faultPower_eq_voltage_and_phase, hanti]
  have hge1 : -1 ≤ Real.cos (φ - φ₀) := Real.neg_one_le_cos (φ - φ₀)
  have h2VV₀ : 0 ≤ 2 * V * V₀ := mul_nonneg (mul_nonneg (by norm_num) hV) hV₀
  have hinner :
      (V - V₀) ^ 2 + 2 * V * V₀ * (1 - Real.cos (φ - φ₀)) ≤ (V + V₀) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 - Real.cos (φ - φ₀) ≤ 2 by linarith) h2VV₀
    linarith
  exact mul_le_mul_of_nonneg_left hinner hg

/-- Synchronizing restoring torque sign, equilibria, stable minimum at `0`, and unstable
antiphase saddle / maximum at `π`:
For `g > 0`, `V > 0`, and `V₀ > 0`:
1. `syncTorque < 0` on `(0, π)` and `syncTorque > 0` on `(-π, 0)`, so `Δφ * syncTorque < 0`
   on `(-π, π) \ {0}`.
2. On `[-π, π]`, equilibria occur strictly at `0`, `π`, and `-π`.
3. `Δφ = 0` is a stable global minimum of `syncPotential` with strictly positive curvature.
4. `Δφ = π` is an unstable antiphase equilibrium attaining the global maximum of
   `syncPotential` with strictly negative curvature, and attains maximum matched-voltage
   fault power `4 * g * V₀ * V₀`. -/
theorem synchronizing_torque_sign_and_stability {g V V₀ : ℝ}
    (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀) :
    (∀ Δφ, 0 < Δφ → Δφ < Real.pi → syncTorque g V V₀ Δφ < 0) ∧
    (∀ Δφ, -Real.pi < Δφ → Δφ < 0 → 0 < syncTorque g V V₀ Δφ) ∧
    (∀ Δφ, -Real.pi < Δφ → Δφ < Real.pi → Δφ ≠ 0 → Δφ * syncTorque g V V₀ Δφ < 0) ∧
    (∀ Δφ, -Real.pi ≤ Δφ → Δφ ≤ Real.pi →
      (syncTorque g V V₀ Δφ = 0 ↔ Δφ = 0 ∨ Δφ = Real.pi ∨ Δφ = -Real.pi)) ∧
    (syncTorque g V V₀ 0 = 0 ∧
      IsMinOn (syncPotential g V V₀) Set.univ 0 ∧
      0 < deriv (deriv (syncPotential g V V₀)) 0) ∧
    (syncTorque g V V₀ Real.pi = 0 ∧
      IsMaxOn (syncPotential g V V₀) Set.univ Real.pi ∧
      deriv (deriv (syncPotential g V V₀)) Real.pi < 0) ∧
    (∀ φ₀, faultPower g V₀ (φ₀ + Real.pi) V₀ φ₀ = 4 * g * V₀ * V₀ ∧
      ∀ φ, faultPower g V₀ φ V₀ φ₀ ≤ 4 * g * V₀ * V₀) := by
  have hk : 0 < g * V * V₀ := mul_pos (mul_pos hg hV) hV₀
  have hpos_torq : ∀ Δφ, 0 < Δφ → Δφ < Real.pi → syncTorque g V V₀ Δφ < 0 := by
    intro Δφ h0 hpi
    dsimp only [syncTorque]
    have hp : 0 < (g * V * V₀) * Real.sin Δφ :=
      mul_pos hk (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
    linarith
  have hneg_torq : ∀ Δφ, -Real.pi < Δφ → Δφ < 0 → 0 < syncTorque g V V₀ Δφ := by
    intro Δφ hpi h0
    dsimp only [syncTorque]
    have hsin : Real.sin Δφ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h0 hpi
    have hp : 0 < (g * V * V₀) * (-Real.sin Δφ) := mul_pos hk (neg_pos.mpr hsin)
    linarith
  have hrestore : ∀ Δφ, -Real.pi < Δφ → Δφ < Real.pi → Δφ ≠ 0 →
      Δφ * syncTorque g V V₀ Δφ < 0 := by
    intro Δφ hlo hhi hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact mul_neg_of_neg_of_pos hneg (hneg_torq Δφ hlo hneg)
    · exact mul_neg_of_pos_of_neg hpos (hpos_torq Δφ hpos hhi)
  have heq_char : ∀ Δφ, -Real.pi ≤ Δφ → Δφ ≤ Real.pi →
      (syncTorque g V V₀ Δφ = 0 ↔ Δφ = 0 ∨ Δφ = Real.pi ∨ Δφ = -Real.pi) := by
    intro Δφ hlo hhi
    have htorq_iff : syncTorque g V V₀ Δφ = 0 ↔ Real.sin Δφ = 0 := by
      have hrewrite : syncTorque g V V₀ Δφ = -(g * V * V₀) * Real.sin Δφ := by
        dsimp only [syncTorque]
        ring
      rw [hrewrite, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hk.ne')]
    rw [htorq_iff]
    constructor
    · intro hsin
      by_cases h1 : Δφ = Real.pi
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : Δφ = -Real.pi
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt
            (lt_of_le_of_ne hlo (Ne.symm h2)) (lt_of_le_of_ne hhi h1)).mp hsin)
    · rintro (rfl | rfl | rfl)
      · exact Real.sin_zero
      · exact Real.sin_pi
      · rw [Real.sin_neg, Real.sin_pi, neg_zero]
  have hmin0 : IsMinOn (syncPotential g V V₀) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro Δφ
    rw [syncPotential_zero]
    exact (syncPotential_bounds hg.le hV.le hV₀.le Δφ).1
  have hcurv0 : 0 < deriv (deriv (syncPotential g V V₀)) 0 := by
    rw [(hasDerivAt_deriv_syncPotential g V V₀ 0).deriv, Real.cos_zero, mul_one]
    exact hk
  have hmaxpi : IsMaxOn (syncPotential g V V₀) Set.univ Real.pi := by
    rw [isMaxOn_univ_iff]
    intro Δφ
    rw [syncPotential_pi]
    exact (syncPotential_bounds hg.le hV.le hV₀.le Δφ).2
  have hcurvpi : deriv (deriv (syncPotential g V V₀)) Real.pi < 0 := by
    rw [(hasDerivAt_deriv_syncPotential g V V₀ Real.pi).deriv, Real.cos_pi]
    linarith
  have hanti_matched : ∀ φ₀,
      faultPower g V₀ (φ₀ + Real.pi) V₀ φ₀ = 4 * g * V₀ * V₀ ∧
      ∀ φ, faultPower g V₀ φ V₀ φ₀ ≤ 4 * g * V₀ * V₀ := by
    intro φ₀
    obtain ⟨hmax, _, h4⟩ := antiphase_fault_power_max hg.le hV₀.le hV₀.le φ₀
    have hval := h4 rfl
    exact ⟨hval, fun φ => (hmax φ).trans_eq hval⟩
  exact ⟨hpos_torq, hneg_torq, hrestore, heq_char,
    ⟨by dsimp only [syncTorque]; rw [Real.sin_zero, mul_zero], hmin0, hcurv0⟩,
    ⟨by dsimp only [syncTorque]; rw [Real.sin_pi, mul_zero], hmaxpi, hcurvpi⟩,
    hanti_matched⟩

/-- Instantaneous Lyapunov dissipation along an overdamped Kuramoto trajectory:
the synchronizing potential decreases at exact rate `-(g * V * V₀ * sin (Δφ t))^2`. -/
theorem hasDerivAt_syncPotential_along_kuramoto {Δφ : ℝ → ℝ} {g V V₀ t : ℝ}
    (hode : HasDerivAt Δφ (syncTorque g V V₀ (Δφ t)) t) :
    HasDerivAt (fun s => syncPotential g V V₀ (Δφ s))
      (-(g * V * V₀ * Real.sin (Δφ t)) ^ 2) t := by
  have hd := (hasDerivAt_syncPotential g V V₀ (Δφ t)).comp t hode
  apply hd.congr_deriv
  dsimp only [syncTorque]
  ring

/-- Strict Lyapunov descent of the synchronizing potential along any overdamped Kuramoto
trajectory remaining inside `(-π, π) \ {0}` on the interior of a convex time interval `D`. -/
theorem kuramoto_potential_strict_lyapunov_descent {Δφ : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) {g V V₀ : ℝ} (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀)
    (hode : ∀ t ∈ D, HasDerivAt Δφ (syncTorque g V V₀ (Δφ t)) t)
    (hband : ∀ t ∈ interior D, -Real.pi < Δφ t ∧ Δφ t < Real.pi ∧ Δφ t ≠ 0) :
    StrictAntiOn (fun s => syncPotential g V V₀ (Δφ s)) D :=
  dissipative_strictAntiOn_of_interior_pos
    (D := fun t => (g * V * V₀ * Real.sin (Δφ t)) ^ 2)
    (fun t ht => hasDerivAt_syncPotential_along_kuramoto (hode t ht)) hD fun t ht => by
      obtain ⟨hlo, hhi, hne⟩ := hband t ht
      have hsin_ne : Real.sin (Δφ t) ≠ 0 := fun hzero =>
        hne ((Real.sin_eq_zero_iff_of_lt_of_lt hlo hhi).mp hzero)
      exact sq_pos_of_ne_zero (mul_ne_zero (mul_pos (mul_pos hg hV) hV₀).ne' hsin_ne)

/-- Total mechanical kinetic plus synchronizing potential Lyapunov energy for a second-order
synchronous generator swing equation with inertia `M`, slip velocity `ω`, and phase angle
mismatch `Δφ`. -/
def swingEnergy (M g V V₀ Δφ ω : ℝ) : ℝ :=
  (1 / 2) * M * ω ^ 2 + syncPotential g V V₀ Δφ

/-- Exact energy dissipation law for the damped second-order generator swing equation:
under `Δφ' = ω` and `M * ω' = -D * ω + syncTorque g V V₀ Δφ`, the nonlinear synchronizing
torque cancels identically, leaving exact viscous damping rate `-D * ω^2`. -/
theorem hasDerivAt_swingEnergy {Δφ ω : ℝ → ℝ} {M D g V V₀ α t : ℝ}
    (hφ : HasDerivAt Δφ (ω t) t)
    (hω : HasDerivAt ω α t)
    (hswing : M * α = -D * ω t + syncTorque g V V₀ (Δφ t)) :
    HasDerivAt (fun s => swingEnergy M g V V₀ (Δφ s) (ω s)) (-D * ω t ^ 2) t :=
  damped_mechanical_energy_hasDerivAt (m := M) (γ := D) hφ hω
    (hasDerivAt_syncPotential g V V₀ (Δφ t))
    (by rw [hswing]; dsimp only [syncTorque]; ring)

/-- Any nonnegatively damped global swing trajectory has nonincreasing total swing energy. -/
theorem swingEnergy_antitone_of_damping {Δφ ω α : ℝ → ℝ} {M D g V V₀ : ℝ}
    (hD : 0 ≤ D)
    (hφ : ∀ t, HasDerivAt Δφ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (α t) t)
    (hswing : ∀ t, M * α t = -D * ω t + syncTorque g V V₀ (Δφ t)) :
    Antitone (fun t => swingEnergy M g V V₀ (Δφ t) (ω t)) :=
  damped_mechanical_energy_antitone (m := M) hD hφ hω
    (fun t => hasDerivAt_syncPotential g V V₀ (Δφ t))
    (fun t => by rw [hswing t]; dsimp only [syncTorque]; ring)

/-- An undamped (`D = 0`) swing trajectory conserves total mechanical plus synchronizing
energy identically across all times. -/
theorem swingEnergy_conserved_of_undamped {Δφ ω α : ℝ → ℝ} {M g V V₀ : ℝ}
    (hφ : ∀ t, HasDerivAt Δφ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (α t) t)
    (hswing : ∀ t, M * α t = syncTorque g V V₀ (Δφ t)) (t₁ t₂ : ℝ) :
    swingEnergy M g V V₀ (Δφ t₁) (ω t₁) = swingEnergy M g V V₀ (Δφ t₂) (ω t₂) :=
  undamped_mechanical_energy_const (m := M) hφ hω
    (fun t => hasDerivAt_syncPotential g V V₀ (Δφ t))
    (fun t => by rw [hswing t]; dsimp only [syncTorque]; ring) t₁ t₂

/-- Under positive viscous damping `D > 0`, any swing trajectory with nonzero slip velocity
on the interior of a convex interval `I` loses total swing energy strictly monotonically. -/
theorem swingEnergy_strictAnti_of_slip {Δφ ω α : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) {M D g V V₀ : ℝ} (hD : 0 < D)
    (hφ : ∀ t ∈ I, HasDerivAt Δφ (ω t) t)
    (hω : ∀ t ∈ I, HasDerivAt ω (α t) t)
    (hswing : ∀ t ∈ I, M * α t = -D * ω t + syncTorque g V V₀ (Δφ t))
    (hslip : ∀ t ∈ interior I, ω t ≠ 0) :
    StrictAntiOn (fun s => swingEnergy M g V V₀ (Δφ s) (ω s)) I :=
  damped_mechanical_energy_strictAntiOn (m := M) hI hD hφ hω
    (fun t _ => hasDerivAt_syncPotential g V V₀ (Δφ t))
    (fun t ht => by rw [hswing t ht]; dsimp only [syncTorque]; ring)
    hslip

/-! ## Section 4: Cross-Strata Exact Nonlinear Integration via `DynamicalSystemsAndControl` -/

/-- Half-angle tangent coordinate `tan(Δφ / 2) = sin(Δφ / 2) / cos(Δφ / 2)` that converts
the nonlinear overdamped Kuramoto ODE on `(-π, π)` into exact linear exponential decay. -/
def halfAngleTangent (Δφ : ℝ) : ℝ :=
  Real.sin (Δφ / 2) / Real.cos (Δφ / 2)

/-- Exact Weierstrass half-angle identity expressing `1 - cos Δφ` in terms of
`halfAngleTangent Δφ`. -/
theorem one_sub_cos_eq_two_mul_sq_halfAngleTangent {Δφ : ℝ}
    (hcos : Real.cos (Δφ / 2) ≠ 0) :
    1 - Real.cos Δφ =
      2 * halfAngleTangent Δφ ^ 2 / (1 + halfAngleTangent Δφ ^ 2) := by
  dsimp only [halfAngleTangent]
  have hcos2 : 1 - Real.cos Δφ = 2 * Real.sin (Δφ / 2) ^ 2 := by
    have hcos_eq : Real.cos Δφ = 1 - 2 * Real.sin (Δφ / 2) ^ 2 := by
      calc
        Real.cos Δφ = Real.cos (2 * (Δφ / 2)) := by congr 1; ring
        _ = 1 - 2 * Real.sin (Δφ / 2) ^ 2 := Real.cos_two_mul_eq_one_sub (Δφ / 2)
    linarith
  have hcos_sq_ne : Real.cos (Δφ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hdenom_eq :
      1 + (Real.sin (Δφ / 2) / Real.cos (Δφ / 2)) ^ 2 = 1 / Real.cos (Δφ / 2) ^ 2 := by
    rw [div_pow]
    apply (eq_div_iff hcos_sq_ne).mpr
    calc
      (1 + Real.sin (Δφ / 2) ^ 2 / Real.cos (Δφ / 2) ^ 2) * Real.cos (Δφ / 2) ^ 2
          = Real.cos (Δφ / 2) ^ 2 +
              Real.sin (Δφ / 2) ^ 2 / Real.cos (Δφ / 2) ^ 2 * Real.cos (Δφ / 2) ^ 2 := by ring
      _ = Real.cos (Δφ / 2) ^ 2 + Real.sin (Δφ / 2) ^ 2 := by
            rw [div_mul_cancel₀ (Real.sin (Δφ / 2) ^ 2) hcos_sq_ne]
      _ = 1 := Real.cos_sq_add_sin_sq (Δφ / 2)
  rw [hcos2, hdenom_eq, div_pow]
  apply (eq_div_iff (div_ne_zero one_ne_zero hcos_sq_ne)).mpr
  simp only [div_eq_mul_inv]
  ring

/-- Cross-strata exact nonlinear integration theorem:
Along any overdamped Kuramoto trajectory `Δφ' = -g * V * V₀ * sin Δφ` on `[0, ∞)` staying
away from antiphase (`cos(Δφ t / 2) ≠ 0`), the half-angle tangent equals
`DDF.Foundations.DynamicalSystemsAndControl.decay` identically on `[0, ∞)`. -/
theorem kuramoto_halfAngleTangent_eq_decay {Δφ : ℝ → ℝ} {g V V₀ : ℝ}
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt Δφ (syncTorque g V V₀ (Δφ t)) (Set.Ici 0) t)
    (hcos : ∀ t ∈ Set.Ici (0 : ℝ), Real.cos (Δφ t / 2) ≠ 0) :
    Set.EqOn (fun t => halfAngleTangent (Δφ t))
      (decay (halfAngleTangent (Δφ 0)) (g * V * V₀)) (Set.Ici 0) := by
  apply decay_unique_on
  intro t ht
  have hhalf : HasDerivWithinAt (fun s => Δφ s / 2)
      (syncTorque g V V₀ (Δφ t) / 2) (Set.Ici 0) t :=
    (hode t ht).div_const 2
  have hsin : HasDerivWithinAt (fun s => Real.sin (Δφ s / 2))
      (Real.cos (Δφ t / 2) * (syncTorque g V V₀ (Δφ t) / 2)) (Set.Ici 0) t :=
    hhalf.sin
  have hcosd : HasDerivWithinAt (fun s => Real.cos (Δφ s / 2))
      (-Real.sin (Δφ t / 2) * (syncTorque g V V₀ (Δφ t) / 2)) (Set.Ici 0) t :=
    hhalf.cos
  have hdiv : HasDerivWithinAt (fun s => halfAngleTangent (Δφ s))
      ((Real.cos (Δφ t / 2) * (syncTorque g V V₀ (Δφ t) / 2) * Real.cos (Δφ t / 2) -
          Real.sin (Δφ t / 2) * (-Real.sin (Δφ t / 2) * (syncTorque g V V₀ (Δφ t) / 2))) /
        Real.cos (Δφ t / 2) ^ 2) (Set.Ici 0) t :=
    hsin.fun_div hcosd (hcos t ht)
  apply hdiv.congr_deriv
  have hsin2 : Real.sin (Δφ t) = 2 * Real.sin (Δφ t / 2) * Real.cos (Δφ t / 2) := by
    simpa only [show 2 * (Δφ t / 2) = Δφ t by ring] using Real.sin_two_mul (Δφ t / 2)
  have hpyth : Real.cos (Δφ t / 2) ^ 2 + Real.sin (Δφ t / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Δφ t / 2)
  have hcos_ne : Real.cos (Δφ t / 2) ≠ 0 := hcos t ht
  have hcos_sq_ne : Real.cos (Δφ t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
  dsimp only [halfAngleTangent, syncTorque]
  rw [hsin2]
  apply (div_eq_iff hcos_sq_ne).mpr
  calc
    Real.cos (Δφ t / 2) *
        (-g * V * V₀ * (2 * Real.sin (Δφ t / 2) * Real.cos (Δφ t / 2)) / 2) *
        Real.cos (Δφ t / 2) -
      Real.sin (Δφ t / 2) *
        (-Real.sin (Δφ t / 2) *
          (-g * V * V₀ * (2 * Real.sin (Δφ t / 2) * Real.cos (Δφ t / 2)) / 2))
        = -(g * V * V₀) * Real.sin (Δφ t / 2) * Real.cos (Δφ t / 2) *
            (Real.cos (Δφ t / 2) ^ 2 + Real.sin (Δφ t / 2) ^ 2) := by ring
    _ = -(g * V * V₀) * Real.sin (Δφ t / 2) * Real.cos (Δφ t / 2) * 1 := by rw [hpyth]
    _ = -(g * V * V₀) * (Real.sin (Δφ t / 2) / Real.cos (Δφ t / 2) * Real.cos (Δφ t / 2)) *
          Real.cos (Δφ t / 2) := by
            rw [div_mul_cancel₀ (Real.sin (Δφ t / 2)) hcos_ne]
            ring
    _ = -(g * V * V₀) * (Real.sin (Δφ t / 2) / Real.cos (Δφ t / 2)) *
          Real.cos (Δφ t / 2) ^ 2 := by ring

/-- Asymptotic synchronization from the exact decay bridge:
Whenever `g > 0`, `V > 0`, `V₀ > 0`, and an overdamped Kuramoto trajectory remains in
`(-π, π)` on `[0, ∞)`, both its half-angle tangent and its synchronizing potential converge
to `0` as `t → ∞`. -/
theorem kuramoto_syncPotential_tendsto_zero {Δφ : ℝ → ℝ} {g V V₀ : ℝ}
    (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt Δφ (syncTorque g V V₀ (Δφ t)) (Set.Ici 0) t)
    (hband : ∀ t ∈ Set.Ici (0 : ℝ), -Real.pi < Δφ t ∧ Δφ t < Real.pi) :
    Tendsto (fun t => halfAngleTangent (Δφ t)) atTop (𝓝 0) ∧
    Tendsto (fun t => syncPotential g V V₀ (Δφ t)) atTop (𝓝 0) := by
  have hk : 0 < g * V * V₀ := mul_pos (mul_pos hg hV) hV₀
  have hcos : ∀ t ∈ Set.Ici (0 : ℝ), Real.cos (Δφ t / 2) ≠ 0 := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hband t ht
    have hpos : 0 < Real.cos (Δφ t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact hpos.ne'
  have heq := kuramoto_halfAngleTangent_eq_decay hode hcos
  have hy : Tendsto (fun t => halfAngleTangent (Δφ t)) atTop (𝓝 0) :=
    (tendsto_decay_atTop (halfAngleTangent (Δφ 0)) hk).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (heq ht).symm)
  have hsq : Tendsto (fun t => halfAngleTangent (Δφ t) ^ 2) atTop (𝓝 0) := by
    simpa using hy.pow 2
  have hnum : Tendsto (fun t => 2 * halfAngleTangent (Δφ t) ^ 2) atTop (𝓝 0) := by
    simpa using hsq.const_mul 2
  have hden : Tendsto (fun t => 1 + halfAngleTangent (Δφ t) ^ 2) atTop (𝓝 1) := by
    simpa using hsq.const_add 1
  have hfrac :
      Tendsto (fun t => 2 * halfAngleTangent (Δφ t) ^ 2 / (1 + halfAngleTangent (Δφ t) ^ 2))
        atTop (𝓝 0) := by
    have h := (hnum.div hden one_ne_zero).congr fun t => Pi.div_apply _ _ t
    simpa using h
  have hpot_lim :
      Tendsto
        (fun t => g * V * V₀ *
          (2 * halfAngleTangent (Δφ t) ^ 2 / (1 + halfAngleTangent (Δφ t) ^ 2)))
        atTop (𝓝 0) := by
    simpa using hfrac.const_mul (g * V * V₀)
  have hpot : Tendsto (fun t => syncPotential g V V₀ (Δφ t)) atTop (𝓝 0) := by
    refine hpot_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    dsimp only [syncPotential]
    rw [one_sub_cos_eq_two_mul_sq_halfAngleTangent (hcos t ht)]
  exact ⟨hy, hpot⟩

/-- Explicit global closed-form solution of the nonlinear overdamped Kuramoto ODE
`Δφ' = -g * V * V₀ * sin Δφ` constructed from `DDF.Foundations.DynamicalSystemsAndControl.decay`. -/
def kuramotoTrajectory (y₀ g V V₀ t : ℝ) : ℝ :=
  2 * Real.arctan (decay y₀ (g * V * V₀) t)

theorem sin_two_mul_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + x ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
  apply (eq_div_iff hpos.ne').mpr
  calc
    2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) * (1 + x ^ 2)
        = 2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) *
            Real.sqrt (1 + x ^ 2) ^ 2 := by rw [hsq]
    _ = 2 * ((x / Real.sqrt (1 + x ^ 2)) * Real.sqrt (1 + x ^ 2)) *
            ((1 / Real.sqrt (1 + x ^ 2)) * Real.sqrt (1 + x ^ 2)) := by ring
    _ = 2 * x * 1 := by rw [div_mul_cancel₀ x hs_ne, div_mul_cancel₀ 1 hs_ne]
    _ = 2 * x := by ring

/-- Non-vacuous realizability: `kuramotoTrajectory` satisfies the nonlinear Kuramoto ODE at
every real time `t`. -/
theorem hasDerivAt_kuramotoTrajectory (y₀ g V V₀ t : ℝ) :
    HasDerivAt (kuramotoTrajectory y₀ g V V₀)
      (syncTorque g V V₀ (kuramotoTrajectory y₀ g V V₀ t)) t := by
  have hdec := hasDerivAt_decay y₀ (g * V * V₀) t
  have h2 : HasDerivAt (kuramotoTrajectory y₀ g V V₀)
      (2 * (1 / (1 + decay y₀ (g * V * V₀) t ^ 2) *
        (-(g * V * V₀) * decay y₀ (g * V * V₀) t))) t :=
    hdec.arctan.const_mul 2
  apply h2.congr_deriv
  dsimp only [syncTorque, kuramotoTrajectory]
  rw [sin_two_mul_arctan]
  simp only [div_eq_mul_inv]
  ring

theorem isIntegralCurve_kuramotoTrajectory (y₀ g V V₀ : ℝ) :
    IsIntegralCurve (kuramotoTrajectory y₀ g V V₀) (fun _ x => syncTorque g V V₀ x) :=
  hasDerivAt_kuramotoTrajectory y₀ g V V₀

/-- Non-vacuous witness of strict Lyapunov descent and asymptotic synchronization:
For any nonzero initial half-angle tangent `y₀ ≠ 0` and positive `g, V, V₀ > 0`, the explicit
trajectory `kuramotoTrajectory y₀ g V V₀` stays strictly inside `(-π, π) \ {0}`, descends
strictly in `syncPotential` on `[0, ∞)`, and converges to `0` in both phase angle and
potential; whereas at `g = 0` it remains frozen at its initial phase offset forever. -/
theorem kuramotoTrajectory_strict_lyapunov_descent_and_sync
    {y₀ g V V₀ : ℝ} (hy₀ : y₀ ≠ 0) (hg : 0 < g) (hV : 0 < V) (hV₀ : 0 < V₀) :
    IsIntegralCurve (kuramotoTrajectory y₀ g V V₀) (fun _ x => syncTorque g V V₀ x) ∧
    StrictAntiOn (fun t => syncPotential g V V₀ (kuramotoTrajectory y₀ g V V₀ t)) (Set.Ici 0) ∧
    Tendsto (kuramotoTrajectory y₀ g V V₀) atTop (𝓝 0) ∧
    Tendsto (fun t => syncPotential g V V₀ (kuramotoTrajectory y₀ g V V₀ t)) atTop (𝓝 0) ∧
    (∀ t, kuramotoTrajectory y₀ 0 V V₀ t = 2 * Real.arctan y₀) := by
  have hk : 0 < g * V * V₀ := mul_pos (mul_pos hg hV) hV₀
  have hband : ∀ t : ℝ,
      -Real.pi < kuramotoTrajectory y₀ g V V₀ t ∧
      kuramotoTrajectory y₀ g V V₀ t < Real.pi ∧
      kuramotoTrajectory y₀ g V V₀ t ≠ 0 := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [kuramotoTrajectory]
      linarith [Real.neg_pi_div_two_lt_arctan (decay y₀ (g * V * V₀) t)]
    · dsimp only [kuramotoTrajectory]
      linarith [Real.arctan_lt_pi_div_two (decay y₀ (g * V * V₀) t)]
    · dsimp only [kuramotoTrajectory]
      have hdec_ne : decay y₀ (g * V * V₀) t ≠ 0 := by
        dsimp only [decay]
        exact mul_ne_zero hy₀ (Real.exp_pos _).ne'
      have harc_ne : Real.arctan (decay y₀ (g * V * V₀) t) ≠ 0 :=
        mt Real.arctan_eq_zero_iff.mp hdec_ne
      exact mul_ne_zero (by norm_num) harc_ne
  have hstrict :
      StrictAntiOn (fun t => syncPotential g V V₀ (kuramotoTrajectory y₀ g V V₀ t)) (Set.Ici 0) :=
    kuramoto_potential_strict_lyapunov_descent (convex_Ici 0) hg hV hV₀
      (fun t _ => hasDerivAt_kuramotoTrajectory y₀ g V V₀ t)
      (fun t _ => hband t)
  have hangle : Tendsto (kuramotoTrajectory y₀ g V V₀) atTop (𝓝 0) := by
    unfold kuramotoTrajectory
    simpa only [Function.comp_def, Real.arctan_zero, mul_zero] using
      ((Real.continuous_arctan.tendsto 0).comp (tendsto_decay_atTop y₀ hk)).const_mul 2
  have hpot :
      Tendsto (fun t => syncPotential g V V₀ (kuramotoTrajectory y₀ g V V₀ t)) atTop (𝓝 0) :=
    (kuramoto_syncPotential_tendsto_zero hg hV hV₀
      (fun t _ => (hasDerivAt_kuramotoTrajectory y₀ g V V₀ t).hasDerivWithinAt)
      (fun t _ => ⟨(hband t).1, (hband t).2.1⟩)).2
  have hfrozen : ∀ t, kuramotoTrajectory y₀ 0 V V₀ t = 2 * Real.arctan y₀ := by
    intro t
    simp [kuramotoTrajectory, decay]
  exact ⟨isIntegralCurve_kuramotoTrajectory y₀ g V V₀, hstrict, hangle, hpot, hfrozen⟩

/-- Cross-strata voltage amplitude relaxation bridge:
A node whose voltage amplitude relaxes proportionally to tie conductance via
`V' = -g * (V - V₀)` obeys `DDF.Foundations.DynamicalSystemsAndControl.relax`, converging
to the bus voltage `V₀` whenever `g > 0` and remaining frozen at `V 0` when `g = 0`. -/
theorem voltage_relaxation_eq_relax_and_tendsto {V : ℝ → ℝ} {g V₀ : ℝ}
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (-g * (V t - V₀)) (Set.Ici 0) t) :
    Set.EqOn V (relax g V₀ (V 0)) (Set.Ici 0) ∧
    (0 < g → Tendsto V atTop (𝓝 V₀)) ∧
    (g = 0 → ∀ t ∈ Set.Ici (0 : ℝ), V t = V 0) := by
  have heq : Set.EqOn V (relax g V₀ (V 0)) (Set.Ici 0) := relax_unique_on hode
  refine ⟨heq, fun hg => ?_, fun hg0 t ht => ?_⟩
  · exact (tendsto_relax_atTop V₀ (V 0) hg).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (heq ht).symm)
  · rw [heq ht, hg0]
    dsimp only [relax, decay]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    ring

/-! ## Section 5: Coupled-Network Disturbance Propagation and Conservation Law -/

/-- Bus-tie fault dissipation at node `i`. -/
def nodeBusFault {ι : Type*} (g V φ : ι → ℝ) (V₀ φ₀ : ℝ) (i : ι) : ℝ :=
  faultPower (g i) (V i) (φ i) V₀ φ₀

/-- Sum of pairwise inter-node phasor-mismatch stresses incident on node `i`. -/
def nodeNeighborStress {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (V φ : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, K i j * phasorMismatchSq (V i) (φ i) (V j) (φ j)

/-- Total coupling stress experienced by node `i`: its own bus-tie fault power plus all
inter-node mismatch stresses from coupled neighbors. -/
def nodeTotalStress {ι : Type*} [Fintype ι] (g : ι → ℝ) (K : ι → ι → ℝ)
    (V φ : ι → ℝ) (V₀ φ₀ : ℝ) (i : ι) : ℝ :=
  nodeBusFault g V φ V₀ φ₀ i + nodeNeighborStress K V φ i

/-- Total network bus-tie fault dissipation summed over all nodes. -/
def networkBusFault {ι : Type*} [Fintype ι] (g V φ : ι → ℝ) (V₀ φ₀ : ℝ) : ℝ :=
  ∑ i : ι, nodeBusFault g V φ V₀ φ₀ i

/-- Total network inter-node coupling dissipation across all unordered ties (factor `1 / 2`
accounts for counting each symmetric pair `(i, j)` twice). -/
def networkInterNodeDissipation {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (V φ : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq (V i) (φ i) (V j) (φ j)

/-- Total active power injected into all network ties by the infinite bus and all oscillator
nodes. -/
def totalNetworkPowerInjection {ι : Type*} [Fintype ι] (g : ι → ℝ) (K : ι → ι → ℝ)
    (V φ : ι → ℝ) (V₀ φ₀ : ℝ) : ℝ :=
  (∑ i : ι, busActivePower (g i) (V i) (φ i) V₀ φ₀) +
    ∑ i : ι, (activePowerExchange (g i) (V i) (φ i) V₀ φ₀ +
      ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j))

/-- Net Kuramoto synchronizing torque acting on node `i` from the infinite bus and all coupled
neighbors. -/
def nodeNetTorque {ι : Type*} [Fintype ι] (g : ι → ℝ) (K : ι → ι → ℝ)
    (V φ : ι → ℝ) (V₀ φ₀ : ℝ) (i : ι) : ℝ :=
  syncTorque (g i) (V i) V₀ (φ i - φ₀) +
    ∑ j : ι, syncTorque (K i j) (V i) (V j) (φ i - φ j)

/-- Total coupled-network Kuramoto synchronizing potential energy across all bus ties and
undirected inter-node ties. -/
def networkPotential {ι : Type*} [Fintype ι] (g : ι → ℝ) (K : ι → ι → ℝ)
    (V φ : ι → ℝ) (V₀ φ₀ : ℝ) : ℝ :=
  (∑ i : ι, syncPotential (g i) (V i) V₀ (φ i - φ₀)) +
    (1 / 2) * ∑ i : ι, ∑ j : ι, syncPotential (K i j) (V i) (V j) (φ i - φ j)

/-- Network fault-dissipation conservation and decomposition law:
For any symmetric inter-node coupling matrix `K i j = K j i`, the total active power injected
by the infinite bus and all nodes into every tie decomposes identically into bus mismatch
dissipation plus inter-node coupling dissipation. -/
theorem network_fault_dissipation_decomposition {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} (hKsymm : ∀ i j, K i j = K j i)
    (V φ : ι → ℝ) (V₀ φ₀ : ℝ) :
    totalNetworkPowerInjection g K V φ V₀ φ₀ =
      networkBusFault g V φ V₀ φ₀ + networkInterNodeDissipation K V φ := by
  dsimp only [totalNetworkPowerInjection, networkBusFault, networkInterNodeDissipation, nodeBusFault]
  have hbus :
      (∑ i : ι, busActivePower (g i) (V i) (φ i) V₀ φ₀) +
        ∑ i : ι, activePowerExchange (g i) (V i) (φ i) V₀ φ₀ =
          ∑ i : ι, faultPower (g i) (V i) (φ i) V₀ φ₀ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm, activePower_sum_eq_faultPower]
  have hswap :
      ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j) =
        ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V j) (φ j) (V i) (φ i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hKsymm j i]
  have hinter :
      ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j) =
        (1 / 2) * ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq (V i) (φ i) (V j) (φ j) := by
    have hdouble :
        2 * ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j) =
          ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq (V i) (φ i) (V j) (φ j) := by
      calc
        2 * ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j)
            = (∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j)) +
                ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j) := by
              ring
        _ = (∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V i) (φ i) (V j) (φ j)) +
              ∑ i : ι, ∑ j : ι, activePowerExchange (K i j) (V j) (φ j) (V i) (φ i) :=
              congrArg (_ + ·) hswap
        _ = ∑ i : ι, ∑ j : ι,
              (activePowerExchange (K i j) (V i) (φ i) (V j) (φ j) +
                activePowerExchange (K i j) (V j) (φ j) (V i) (φ i)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.sum_add_distrib]
        _ = ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq (V i) (φ i) (V j) (φ j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              have hcos : Real.cos (φ j - φ i) = Real.cos (φ i - φ j) := by
                rw [← Real.cos_neg (φ i - φ j), neg_sub]
              rw [phasorMismatchSq_eq_voltage_and_phase]
              dsimp only [activePowerExchange]
              rw [hcos]
              ring
    linarith
  rw [Finset.sum_add_distrib]
  linarith

/-- At uniform bus voltage magnitude `V i = V₀`, total network fault dissipation equals
exactly twice the coupled-network Kuramoto synchronizing potential. -/
theorem networkPotential_eq_half_totalInjection_of_uniform_voltage {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} (hKsymm : ∀ i j, K i j = K j i)
    (φ : ι → ℝ) (V₀ φ₀ : ℝ) :
    totalNetworkPowerInjection g K (fun _ => V₀) φ V₀ φ₀ =
      2 * networkPotential g K (fun _ => V₀) φ V₀ φ₀ := by
  rw [network_fault_dissipation_decomposition hKsymm]
  dsimp only [networkBusFault, networkInterNodeDissipation, nodeBusFault, networkPotential]
  have hbus :
      ∑ i : ι, faultPower (g i) V₀ (φ i) V₀ φ₀ =
        2 * ∑ i : ι, syncPotential (g i) V₀ V₀ (φ i - φ₀) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [faultPower_eq_voltage_add_two_syncPotential]
    ring
  have hinter :
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq V₀ (φ i) V₀ (φ j) =
        ∑ i : ι, ∑ j : ι, syncPotential (K i j) V₀ V₀ (φ i - φ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [phasorMismatchSq_eq_voltage_and_phase]
    dsimp only [syncPotential]
    ring
  rw [hbus, hinter]
  ring

/-- Global network zero-dissipation criterion:
With positive bus conductances `g i > 0`, symmetric nonnegative inter-node conductances `K`,
and positive voltages `V i > 0`, `V₀ > 0`, total network power dissipation vanishes if and
only if every node in the network is voltage- and phase-aligned with the invariant bus. -/
theorem network_dissipation_eq_zero_iff {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ}
    (hg : ∀ i, 0 < g i) (hKnn : ∀ i j, 0 ≤ K i j) (hKsymm : ∀ i j, K i j = K j i)
    {V φ : ι → ℝ} {V₀ φ₀ : ℝ} (hV : ∀ i, 0 < V i) (hV₀ : 0 < V₀) :
    totalNetworkPowerInjection g K V φ V₀ φ₀ = 0 ↔
      ∀ i, V i = V₀ ∧ Real.cos (φ i - φ₀) = 1 := by
  rw [network_fault_dissipation_decomposition hKsymm]
  have hbus_nn : 0 ≤ networkBusFault g V φ V₀ φ₀ := by
    dsimp only [networkBusFault, nodeBusFault]
    exact Finset.sum_nonneg fun i _ => faultPower_nonneg (hg i).le (V i) (φ i) V₀ φ₀
  have hinter_nn : 0 ≤ networkInterNodeDissipation K V φ := by
    dsimp only [networkInterNodeDissipation]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (hKnn i j) (phasorMismatchSq_nonneg _ _ _ _))
  constructor
  · intro hzero i
    have hbus0 : networkBusFault g V φ V₀ φ₀ = 0 := by linarith
    dsimp only [networkBusFault, nodeBusFault] at hbus0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ =>
      faultPower_nonneg (hg k).le (V k) (φ k) V₀ φ₀)).mp hbus0
    exact (fault_power_eq_zero_iff (hg i) (hV i) hV₀ (φ i) φ₀).mp (hall i (Finset.mem_univ i))
  · intro halign
    have hbus0 : networkBusFault g V φ V₀ φ₀ = 0 := by
      dsimp only [networkBusFault, nodeBusFault]
      apply Finset.sum_eq_zero
      intro i _
      exact (fault_power_eq_zero_iff (hg i) (hV i) hV₀ (φ i) φ₀).mpr (halign i)
    have hinter0 : networkInterNodeDissipation K V φ = 0 := by
      dsimp only [networkInterNodeDissipation]
      have hsum0 : ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq (V i) (φ i) (V j) (φ j) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        obtain ⟨hre_i, him_i⟩ := phasor_eq_of_eq_and_cos_sub_eq_one (halign i).1 (halign i).2
        obtain ⟨hre_j, him_j⟩ := phasor_eq_of_eq_and_cos_sub_eq_one (halign j).1 (halign j).2
        dsimp only [phasorMismatchSq]
        rw [hre_i, hre_j, him_i, him_j]
        ring
      rw [hsum0, mul_zero]
    rw [hbus0, hinter0, add_zero]

/-- Coupled-network harmonic disturbance propagation:
When node `i` remains phase- and voltage-aligned with the bus (`V i = V₀`, `φ i = φ₀`)
while a coupled neighbor `j` (`K i j > 0`) drifts away from bus alignment
(`V j ≠ V₀ ∨ cos (φ j - φ₀) < 1`), node `i`'s own bus fault power stays identically zero,
yet its total coupling stress strictly exceeds the synchronized baseline (`0`) by at least
`K i j * phasorMismatchSq V₀ φ₀ (V j) (φ j) > 0`. -/
theorem misaligned_node_raises_coupled_neighbor_stress {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} (hKnn : ∀ a b, 0 ≤ K a b)
    {V φ : ι → ℝ} {V₀ φ₀ : ℝ} (hV₀ : 0 < V₀) (hV : ∀ k, 0 < V k)
    {i j : ι} (hiV : V i = V₀) (hiφ : φ i = φ₀)
    (hKij : 0 < K i j) (hj_mis : V j ≠ V₀ ∨ Real.cos (φ j - φ₀) < 1) :
    nodeBusFault g V φ V₀ φ₀ i = 0 ∧
    nodeTotalStress g K (fun _ => V₀) (fun _ => φ₀) V₀ φ₀ i = 0 ∧
    0 < K i j * phasorMismatchSq V₀ φ₀ (V j) (φ j) ∧
    K i j * phasorMismatchSq V₀ φ₀ (V j) (φ j) ≤ nodeTotalStress g K V φ V₀ φ₀ i ∧
    nodeTotalStress g K (fun _ => V₀) (fun _ => φ₀) V₀ φ₀ i <
      nodeTotalStress g K V φ V₀ φ₀ i := by
  have hbus_i : nodeBusFault g V φ V₀ φ₀ i = 0 := by
    dsimp only [nodeBusFault, faultPower]
    rw [hiV, hiφ, phasorMismatchSq_self, mul_zero]
  have hbase : nodeTotalStress g K (fun _ => V₀) (fun _ => φ₀) V₀ φ₀ i = 0 := by
    dsimp only [nodeTotalStress, nodeBusFault, nodeNeighborStress, faultPower]
    simp only [phasorMismatchSq_self, mul_zero, Finset.sum_const_zero, add_zero]
  have hpair_pos : 0 < K i j * phasorMismatchSq V₀ φ₀ (V j) (φ j) := by
    rw [phasorMismatchSq_comm]
    exact (fault_power_pos_iff_phase_mismatch hKij (hV j) hV₀ (φ j) φ₀).2 hj_mis
  have hle : K i j * phasorMismatchSq V₀ φ₀ (V j) (φ j) ≤
      nodeTotalStress g K V φ V₀ φ₀ i := by
    dsimp only [nodeTotalStress, nodeNeighborStress]
    rw [hbus_i, zero_add]
    have hterm :=
      Finset.single_le_sum
        (f := fun k : ι => K i k * phasorMismatchSq (V i) (φ i) (V k) (φ k))
        (fun k _ => mul_nonneg (hKnn i k) (phasorMismatchSq_nonneg _ _ _ _))
        (Finset.mem_univ j)
    simpa only [hiV, hiφ] using hterm
  exact ⟨hbus_i, hbase, hpair_pos, hle, by linarith⟩

/-- Incremental single-neighbor drift over an arbitrary background network state:
Starting from any network state `(V, φ)` in which `i` and a distinct neighbor `j` are both
bus-aligned (`V i = V j = V₀`, `φ i = φ j = φ₀`) with `K i j > 0`, updating only `j`'s phase
to `ψ` with `cos (ψ - φ₀) < 1` leaves `i`'s bus alignment untouched (`nodeBusFault = 0`) while
increasing `i`'s total coupling stress by the exact positive increment
`2 * K i j * V₀ ^ 2 * (1 - cos (ψ - φ₀))`. -/
theorem single_neighbor_drift_strictly_raises_stress {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → ℝ} {K : ι → ι → ℝ}
    {V φ : ι → ℝ} {V₀ φ₀ ψ : ℝ} (hV₀ : 0 < V₀)
    {i j : ι} (hij : i ≠ j) (hiV : V i = V₀) (hiφ : φ i = φ₀)
    (hjV : V j = V₀) (hjφ : φ j = φ₀) (hKij : 0 < K i j)
    (hψ : Real.cos (ψ - φ₀) < 1) :
    let φ' := Function.update φ j ψ
    nodeBusFault g V φ' V₀ φ₀ i = 0 ∧
    nodeTotalStress g K V φ' V₀ φ₀ i - nodeTotalStress g K V φ V₀ φ₀ i =
      2 * K i j * V₀ ^ 2 * (1 - Real.cos (ψ - φ₀)) ∧
    nodeTotalStress g K V φ V₀ φ₀ i < nodeTotalStress g K V φ' V₀ φ₀ i := by
  intro φ'
  have hiφ' : φ' i = φ₀ := by
    dsimp only [φ']
    rw [Function.update_of_ne hij, hiφ]
  have hbus : nodeBusFault g V φ V₀ φ₀ i = 0 := by
    dsimp only [nodeBusFault, faultPower]
    rw [hiV, hiφ, phasorMismatchSq_self, mul_zero]
  have hbus' : nodeBusFault g V φ' V₀ φ₀ i = 0 := by
    dsimp only [nodeBusFault, faultPower]
    rw [hiV, hiφ', phasorMismatchSq_self, mul_zero]
  have hdiff :
      nodeNeighborStress K V φ' i - nodeNeighborStress K V φ i =
        2 * K i j * V₀ ^ 2 * (1 - Real.cos (ψ - φ₀)) := by
    dsimp only [nodeNeighborStress]
    rw [← Finset.sum_sub_distrib]
    have hpoint :
        ∑ k : ι,
            (K i k * phasorMismatchSq (V i) (φ' i) (V k) (φ' k) -
              K i k * phasorMismatchSq (V i) (φ i) (V k) (φ k)) =
          ∑ k : ι, if k = j then 2 * K i j * V₀ ^ 2 * (1 - Real.cos (ψ - φ₀)) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, hkj]
        have hjφ' : φ' j = ψ := Function.update_self j ψ φ
        rw [hiV, hiφ', hiφ, hjV, hjφ', hjφ, phasorMismatchSq_self,
          phasorMismatchSq_comm, phasorMismatchSq_eq_voltage_and_phase]
        ring
      · have hkφ' : φ' k = φ k := Function.update_of_ne hkj ψ φ
        rw [ite_eq_right hkj, hiφ', hiφ, hkφ', sub_self]
    rw [hpoint]
    exact Fintype.sum_ite_eq' j (fun _ => 2 * K i j * V₀ ^ 2 * (1 - Real.cos (ψ - φ₀)))
  have hpos : 0 < 2 * K i j * V₀ ^ 2 * (1 - Real.cos (ψ - φ₀)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hKij) (pow_pos hV₀ 2)) (sub_pos.mpr hψ)
  have htot :
      nodeTotalStress g K V φ' V₀ φ₀ i - nodeTotalStress g K V φ V₀ φ₀ i =
        2 * K i j * V₀ ^ 2 * (1 - Real.cos (ψ - φ₀)) := by
    dsimp only [nodeTotalStress]
    rw [hbus, hbus', zero_add, zero_add, hdiff]
  exact ⟨hbus', htot, by linarith⟩

/-- A misaligned coupled neighbor exerts strictly nonzero destabilizing torque on an aligned
node: when `i` and all nodes other than `j` sit at bus phase `φ₀` while neighbor `j` shifts
to `φ₀ + δ` (`0 < δ < π`) with `K i j > 0`, the bus exerts zero torque on `i` yet the
network exerts positive torque `K i j * V i * V j * sin δ > 0` pulling `i` away from `φ₀`. -/
theorem misaligned_neighbor_exerts_destabilizing_torque {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} {V φ : ι → ℝ} {V₀ φ₀ δ : ℝ}
    {i j : ι} (hKij : 0 < K i j) (hVi : 0 < V i) (hVj : 0 < V j)
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hiφ : φ i = φ₀) (hjφ : φ j = φ₀ + δ) (hothers : ∀ k, k ≠ j → φ k = φ₀) :
    syncTorque (g i) (V i) V₀ (φ i - φ₀) = 0 ∧
    nodeNetTorque g K V φ V₀ φ₀ i = K i j * V i * V j * Real.sin δ ∧
    0 < nodeNetTorque g K V φ V₀ φ₀ i := by
  have hbus0 : syncTorque (g i) (V i) V₀ (φ i - φ₀) = 0 := by
    dsimp only [syncTorque]
    rw [hiφ, sub_self, Real.sin_zero, mul_zero]
  have hnet : nodeNetTorque g K V φ V₀ φ₀ i = K i j * V i * V j * Real.sin δ := by
    dsimp only [nodeNetTorque]
    rw [hbus0, zero_add]
    have hpoint :
        ∑ k : ι, syncTorque (K i k) (V i) (V k) (φ i - φ k) =
          ∑ k : ι, if k = j then K i j * V i * V j * Real.sin δ else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, hkj, hiφ, hjφ]
        have hsub : φ₀ - (φ₀ + δ) = -δ := by ring
        dsimp only [syncTorque]
        rw [hsub, Real.sin_neg]
        ring
      · rw [ite_eq_right hkj, hiφ, hothers k hkj, sub_self]
        dsimp only [syncTorque]
        rw [Real.sin_zero, mul_zero]
    rw [hpoint]
    exact Fintype.sum_ite_eq' j (fun _ => K i j * V i * V j * Real.sin δ)
  have hpos : 0 < K i j * V i * V j * Real.sin δ :=
    mul_pos (mul_pos (mul_pos hKij hVi) hVj) (Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi)
  exact ⟨hbus0, hnet, by rw [hnet]; exact hpos⟩

/-- Multi-node coupled Kuramoto Lyapunov dissipation identity:
Along any coupled overdamped network trajectory `φ : ℝ → ι → ℝ` with symmetric inter-node
coupling `K i j = K j i` obeying `(φ · i)' = nodeNetTorque g K V (φ t) V₀ φ₀ i`, total
network synchronizing potential dissipates at exact rate `-∑ i, (nodeNetTorque ... i)^2`. -/
theorem hasDerivAt_networkPotential_along_kuramoto {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} (hKsymm : ∀ i j, K i j = K j i)
    {V : ι → ℝ} {V₀ φ₀ : ℝ} {φ : ℝ → ι → ℝ} {t : ℝ}
    (hode : ∀ i : ι,
      HasDerivAt (fun s => φ s i) (nodeNetTorque g K V (φ t) V₀ φ₀ i) t) :
    HasDerivAt (fun s => networkPotential g K V (φ s) V₀ φ₀)
      (-∑ i : ι, nodeNetTorque g K V (φ t) V₀ φ₀ i ^ 2) t := by
  let ω : ι → ℝ := fun i => nodeNetTorque g K V (φ t) V₀ φ₀ i
  have hbus :
      HasDerivAt (fun s => ∑ i : ι, syncPotential (g i) (V i) V₀ (φ s i - φ₀))
        (∑ i : ι, g i * V i * V₀ * Real.sin (φ t i - φ₀) * ω i) t :=
    HasDerivAt.fun_sum fun i _ => by
      have hcomp := (hasDerivAt_syncPotential (g i) (V i) V₀ (φ t i - φ₀)).comp t
        ((hode i).sub_const φ₀)
      exact hcomp
  have hpair :
      HasDerivAt
        (fun s => (1 / 2 : ℝ) *
          ∑ i : ι, ∑ j : ι, syncPotential (K i j) (V i) (V j) (φ s i - φ s j))
        (∑ i : ι, (∑ j : ι, K i j * V i * V j * Real.sin (φ t i - φ t j)) * ω i) t :=
    hasDerivAt_pairPotential_sum_of_symm
      (K := fun i j => K i j * V i * V j)
      (fun i j => by rw [hKsymm i j]; ring)
      hode
      (ψ := fun u => 1 - Real.cos u) (ψ' := Real.sin)
      (fun u => ((Real.hasDerivAt_cos u).const_sub 1).congr_deriv (by ring))
      Real.sin_neg
  apply (hbus.fun_add hpair).congr_deriv
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hωi :
      g i * V i * V₀ * Real.sin (φ t i - φ₀) +
        ∑ j : ι, K i j * V i * V j * Real.sin (φ t i - φ t j) = -ω i := by
    dsimp only [ω, nodeNetTorque, syncTorque]
    have hneg :
        ∑ j : ι, -K i j * V i * V j * Real.sin (φ t i - φ t j) =
          -(∑ j : ι, K i j * V i * V j * Real.sin (φ t i - φ t j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hneg]
    ring
  calc
    g i * V i * V₀ * Real.sin (φ t i - φ₀) * ω i +
        (∑ j : ι, K i j * V i * V j * Real.sin (φ t i - φ t j)) * ω i
        = (g i * V i * V₀ * Real.sin (φ t i - φ₀) +
            ∑ j : ι, K i j * V i * V j * Real.sin (φ t i - φ t j)) * ω i := by ring
    _ = (-ω i) * ω i := by rw [hωi]
    _ = -(ω i ^ 2) := by ring

/-- Global monotonicity of network synchronizing potential along symmetric coupled overdamped
Kuramoto dynamics. -/
theorem networkPotential_antitone_along_kuramoto {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} (hKsymm : ∀ i j, K i j = K j i)
    {V : ι → ℝ} {V₀ φ₀ : ℝ} {φ : ℝ → ι → ℝ}
    (hode : ∀ t (i : ι),
      HasDerivAt (fun s => φ s i) (nodeNetTorque g K V (φ t) V₀ φ₀ i) t) :
    Antitone (fun t => networkPotential g K V (φ t) V₀ φ₀) :=
  dissipative_antitone
    (D := fun t => ∑ i : ι, nodeNetTorque g K V (φ t) V₀ φ₀ i ^ 2)
    (fun t => hasDerivAt_networkPotential_along_kuramoto hKsymm (hode t))
    (fun t => Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Strict instantaneous dissipation rate whenever any node experiences nonzero net torque. -/
theorem networkPotential_deriv_neg_of_nonzero_torque {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {K : ι → ι → ℝ} (hKsymm : ∀ i j, K i j = K j i)
    {V : ι → ℝ} {V₀ φ₀ : ℝ} {φ : ℝ → ι → ℝ} {t : ℝ}
    (hode : ∀ i : ι,
      HasDerivAt (fun s => φ s i) (nodeNetTorque g K V (φ t) V₀ φ₀ i) t)
    (hnz : ∃ i : ι, nodeNetTorque g K V (φ t) V₀ φ₀ i ≠ 0) :
    deriv (fun s => networkPotential g K V (φ s) V₀ φ₀) t < 0 := by
  rw [(hasDerivAt_networkPotential_along_kuramoto hKsymm hode).deriv]
  obtain ⟨i, hi⟩ := hnz
  have hsum_pos : 0 < ∑ k : ι, nodeNetTorque g K V (φ t) V₀ φ₀ k ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact neg_lt_zero.mpr hsum_pos

end

end DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
