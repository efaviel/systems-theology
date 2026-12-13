import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import DDF.Foundations.DiscreteAffineDynamics

/-!
# Isolation Overfitting, Multi-Agent Cross-Validation, and Open-System Repeated Reception

This standalone module formalizes three coupled rational-arithmetic dynamics comparing closed
isolation against open-system external reception and multi-agent cross-validation:

1. **Open-System Dissipation vs. Repeated Reception**:
   For a linear dissipative state `S : ℕ → ℚ` obeying `S (t + 1) = α * S t + u t` with retention
   `0 < α < 1`, any closed system (`u t = 0`) decays geometrically (`S t = α ^ t * S 0`) and
   eventually falls below every positive threshold `ε > 0` (proved elementarily in `ℚ` via
   Bernoulli's inequality and the Archimedean property). By contrast, constant positive external
   reception (`u t = c > 0`) sustains a strictly positive invariant equilibrium floor
   `S_eq = c / (1 - α)`, follows `S t = S_eq + α ^ t * (S 0 - S_eq)`, increases monotonically
   toward `S_eq` whenever `0 ≤ S 0 ≤ S_eq` without ever decaying below `S 0`, and strictly
   dominates a matching closed system at every positive time `t ≥ 1`.

2. **Solo-Sample Isolation Overfitting vs. Multi-Agent Variance Reduction**:
   On any finite rational probability space `(s, p)` with `∑ ω ∈ s, p ω = 1`, we prove the exact
   bias-variance decomposition `MSE = Bias^2 + Var` and derive the exact communal mean MSE for `k`
   observers with arbitrary biases `b : Fin k → ℚ` and covariance matrix `estCov`. Defining
   `groupMSE k σ2 ρ` directly as the covariance quadratic form
   `(1 / k^2) * ∑_i ∑_j equicorrCov σ2 ρ i j`, we prove non-tautologically:
   * Closed form: `groupMSE k σ2 ρ = σ2 * (ρ + (1 - ρ) / k)` for `k ≥ 1`.
   * Exact Isolation-vs-Community Hinge: for `k ≥ 2` and `σ2 > 0`, `groupMSE k σ2 ρ < σ2 ↔ ρ < 1`.
   * Echo-Chamber Collapse: at `ρ = 1`, `groupMSE k σ2 1 = σ2` (and with shared bias `b₀`,
     communal MSE equals solo MSE `b₀^2 + σ2` identically).
   * Independent Cross-Validation Sharpness: at `ρ = 0`, `groupMSE k σ2 0 = σ2 / k`, strictly
     decreasing in `k` and falling below every `ε > 0` for large `k`, whereas any positive
     groupthink `0 < ρ < 1` imposes an irreducible floor `ρ * σ2 < groupMSE k σ2 ρ`.
   * General biased variance reduction: for `k ≥ 2`, `σ2 > 0`, `ρ < 1`, communal averaging strictly
     beats the average individual MSE for every bias profile `b`.
   * Non-vacuous realizability: an explicit finite uniform ensemble on `Fin (k + 1) × Bool`
     realizes the equicorrelated model for every `k`, bias profile `b`, and nonzero rational
     loadings `(a, d)` (`0 < a^2 + d^2`), yielding `σ2 = (a^2 + d^2) / (k + 1) > 0` and
     `ρ = a^2 / (a^2 + d^2) ∈ [0, 1]`.

3. **Self-Reinforcing Echo Feedback Amplifies Solo Bias**:
   When an isolated agent feeds its own biased output back as training data via
   `b (t + 1) = b t + γ * b t` with `γ > 0`, every nonzero initial bias blows up strictly
   exponentially: `|b t| = (1 + γ) ^ t * |b 0| > |b 0|` for every `t ≥ 1`, increases strictly at
   every step, and eventually exceeds every finite threshold `M`. By contrast, external corrective
   feedback `b (t + 1) = (1 - η) * b t` (`0 < η < 1`) contracts error below every `ε > 0`.

## Scope and Boundary Notes

* All dynamics in Sections 1 and 3 are deterministic discrete-time (`ℕ`) recurrences over exact
  rational arithmetic (`ℚ`), without stochastic driving shocks, nonlinear saturation, or
  continuous-time differential equations. Section 2 models finite-support rational probability
  distributions `(s, p)` (the algebraic MSE identities require only `∑ ω ∈ s, p ω = 1`, while
  `exists_realizable_equicorr_ensemble` explicitly verifies nonnegativity `0 ≤ witnessWeight k ω`
  in addition to total mass `1`).
* The open-system reception theorems assume constant retention `0 < α < 1` and constant per-step
  reception `u t = c > 0` (the discrete Duhamel formula `dissipative_duhamel_closed_form` holds
  for arbitrary sequences `u : ℕ → ℚ`).
* The multi-agent MSE theorems model equal-weight averaging over finite-support rational
  distributions with symmetric equicorrelated noise covariance (`Var = σ2`, off-diagonal
  `Cov = ρ * σ2`). The explicit realizability witness covers all correlations expressible from
  rational factor loadings as `ρ = a^2 / (a^2 + d^2) ∈ [0, 1]` (including the endpoints `ρ = 0`
  and `ρ = 1`), rather than arbitrary rationals in `[0, 1]` that are not ratios of rational
  squares. Heteroskedastic or weighted estimators, adversarial/Byzantine corruption, and adaptive
  sampling lie outside the scope of this file.
* The echo-feedback blowup theorem models unbounded linear self-reinforcement `γ > 0`; bounded
  nonlinear clamping or saturation mechanisms would cap amplitude rather than diverge unboundedly.
-/

namespace DDF.FrontierDiscovery.IsolationOverfittingAndOpenSystemReception

open scoped BigOperators
open DDF.Foundations.DiscreteAffineDynamics

/-! ## Section 1: Elementary Rational Contraction and Open-System Reception -/

/-- Elementary Bernoulli lower bound in `ℚ`: for `δ ≥ 0` and every `t : ℕ`,
`1 + t * δ ≤ (1 + δ) ^ t`. -/
theorem bernoulli_lower_bound {δ : ℚ} (hδ : 0 ≤ δ) (t : ℕ) :
    1 + (t : ℚ) * δ ≤ (1 + δ) ^ t :=
  bernoulli_lower hδ t

/-- Elementary rational contraction: for `0 < α < 1` and any `ε > 0`, there exists a finite
horizon `T` after which every geometric power `α ^ t` falls strictly below `ε`. -/
theorem geometric_pow_lt_of_pos_lt_one {α ε : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, α ^ t < ε :=
  pow_eventually_lt hα0.le hα1 hε

/-- Discrete linear dissipative state evolution with retention factor `α` and per-step external
input sequence `u`. -/
def IsDissipativeState (α : ℚ) (u S : ℕ → ℚ) : Prop :=
  ∀ t : ℕ, S (t + 1) = α * S t + u t

/-- Constructive trajectory realizing `IsDissipativeState α u` from initial state `S₀`. -/
def stateTrajectory (α S₀ : ℚ) (u : ℕ → ℚ) : ℕ → ℚ
  | 0 => S₀
  | t + 1 => α * stateTrajectory α S₀ u t + u t

theorem stateTrajectory_spec (α S₀ : ℚ) (u : ℕ → ℚ) :
    stateTrajectory α S₀ u 0 = S₀ ∧ IsDissipativeState α u (stateTrajectory α S₀ u) :=
  ⟨rfl, fun _ => rfl⟩

private theorem isDissipativeState_eq_affineTimeVarying {α : ℚ} {u S : ℕ → ℚ}
    (hS : IsDissipativeState α u S) (t : ℕ) :
    S t = affineTimeVarying α u (S 0) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [hS k, affineTimeVarying_succ, ih]

private theorem isDissipativeState_const_eq_affineIter {α c : ℚ} {u S : ℕ → ℚ}
    (hS : IsDissipativeState α u S) (hu : ∀ t, u t = c) (t : ℕ) :
    S t = affineIter α c (S 0) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [hS k, hu k, affineIter_succ, ih]

/-- Discrete Duhamel (variation-of-constants) closed form for any linear dissipative trajectory
satisfying `S (t + 1) = α * S t + u t`. -/
theorem dissipative_duhamel_closed_form {α : ℚ} {u S : ℕ → ℚ}
    (hS : IsDissipativeState α u S) (t : ℕ) :
    S t = α ^ t * S 0 + ∑ j ∈ Finset.range t, α ^ (t - 1 - j) * u j := by
  rw [isDissipativeState_eq_affineTimeVarying hS t]
  exact affineTimeVarying_duhamel α u (S 0) t

/-- Exact geometric decay for a closed (zero-input) dissipative system. -/
theorem closed_system_geometric_decay {α : ℚ} {u S : ℕ → ℚ}
    (hS : IsDissipativeState α u S) (hu : ∀ t, u t = 0) (t : ℕ) :
    S t = α ^ t * S 0 := by
  rw [dissipative_duhamel_closed_form hS t]
  have hzero : ∑ j ∈ Finset.range t, α ^ (t - 1 - j) * u j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hu j, mul_zero]
  rw [hzero, add_zero]

/-- Every closed dissipative system with `0 < α < 1` decays arbitrarily close to zero
(both in magnitude and below any positive threshold `ε`). -/
theorem closed_system_decays_below_any_epsilon {α ε : ℚ} {u S : ℕ → ℚ}
    (hα0 : 0 < α) (hα1 : α < 1) (hS : IsDissipativeState α u S)
    (hu : ∀ t, u t = 0) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, |S t| < ε ∧ S t < ε := by
  obtain ⟨T, hT⟩ := geom_envelope_eventually_lt (u := fun t => |S t|)
    hα0.le hα1 (abs_nonneg (S 0))
    (fun t => le_of_eq (by
      rw [closed_system_geometric_decay hS hu t, abs_mul,
        abs_of_nonneg (pow_nonneg hα0.le t)]
      exact mul_comm (α ^ t) |S 0|)) hε
  exact ⟨T, fun t ht => ⟨hT t ht, lt_of_le_of_lt (le_abs_self (S t)) (hT t ht)⟩⟩

/-- Invariant equilibrium floor sustained by constant per-step external reception `c`
under retention factor `α < 1`. -/
def equilibriumFloor (α c : ℚ) : ℚ :=
  c / (1 - α)

theorem equilibriumFloor_pos {α c : ℚ} (hα1 : α < 1) (hc : 0 < c) :
    0 < equilibriumFloor α c :=
  div_pos hc (sub_pos.mpr hα1)

theorem equilibriumFloor_fixed_point {α c : ℚ} (hα1 : α < 1) :
    α * equilibriumFloor α c + c = equilibriumFloor α c :=
  affineFixedPoint_step hα1.ne c

/-- Exact closed-form trajectory under constant per-step external reception `u t = c`. -/
theorem open_system_constant_reception_closed_form {α c : ℚ} {u S : ℕ → ℚ}
    (hα1 : α < 1) (hS : IsDissipativeState α u S) (hu : ∀ t, u t = c) (t : ℕ) :
    S t = equilibriumFloor α c + α ^ t * (S 0 - equilibriumFloor α c) := by
  rw [isDissipativeState_const_eq_affineIter hS hu t]
  exact affineIter_closed_form hα1.ne c (S 0) t

/-- Exact one-step increment under constant external reception. -/
theorem open_system_step_increment {α c : ℚ} {u S : ℕ → ℚ}
    (hα1 : α < 1) (hS : IsDissipativeState α u S) (hu : ∀ t, u t = c) (t : ℕ) :
    S (t + 1) - S t = (1 - α) * α ^ t * (equilibriumFloor α c - S 0) := by
  rw [open_system_constant_reception_closed_form hα1 hS hu (t + 1),
    open_system_constant_reception_closed_form hα1 hS hu t, pow_succ]
  ring

/-- Under constant external reception `u t = c`, whenever `S 0 ≤ equilibriumFloor α c`,
the state increases monotonically, never decays below `S 0`, remains bounded above by
`equilibriumFloor α c`, and approaches `equilibriumFloor α c` within any `ε > 0`. -/
theorem open_system_monotone_toward_floor {α c : ℚ} {u S : ℕ → ℚ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hS : IsDissipativeState α u S) (hu : ∀ t, u t = c)
    (hS0_le : S 0 ≤ equilibriumFloor α c) :
    (∀ t, S t ≤ S (t + 1)) ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → S t₁ ≤ S t₂) ∧
    (∀ t, S 0 ≤ S t ∧ S t ≤ equilibriumFloor α c) ∧
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, equilibriumFloor α c - ε < S t) := by
  have hstep : ∀ t, S t ≤ S (t + 1) := by
    intro t
    have hinc := open_system_step_increment hα1 hS hu t
    have hnn : 0 ≤ (1 - α) * α ^ t * (equilibriumFloor α c - S 0) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1.le) (pow_nonneg hα0.le t))
        (sub_nonneg.mpr hS0_le)
    linarith
  have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → S t₁ ≤ S t₂ := by
    intro t₁ t₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => simp
    | succ d ih => exact le_trans ih (hstep (t₁ + d))
  have hbounds : ∀ t, S 0 ≤ S t ∧ S t ≤ equilibriumFloor α c := by
    intro t
    refine ⟨hmono 0 t (Nat.zero_le t), ?_⟩
    rw [open_system_constant_reception_closed_form hα1 hS hu t]
    have h1 : 0 ≤ α ^ t * (equilibriumFloor α c - S 0) :=
      mul_nonneg (pow_nonneg hα0.le t) (sub_nonneg.mpr hS0_le)
    have hexp :
        α ^ t * (S 0 - equilibriumFloor α c) = -(α ^ t * (equilibriumFloor α c - S 0)) := by
      ring
    linarith
  have hconv : ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, equilibriumFloor α c - ε < S t := by
    intro ε hε
    obtain ⟨T, hT⟩ := affineIter_contraction_hits_ball (b := c) (x₀ := S 0) hα0.le hα1 hε
    refine ⟨T, fun t ht => ?_⟩
    have hlt : |S t - equilibriumFloor α c| < ε := by
      rw [isDissipativeState_const_eq_affineIter hS hu t]
      exact hT t ht
    linarith [(abs_lt.mp hlt).1]
  exact ⟨hstep, hmono, hbounds, hconv⟩

/-- Global equilibrium attraction: regardless of the initial state `S 0`, constant reception
`u t = c` never drops below `min (S 0) (equilibriumFloor α c)` and converges to
`equilibriumFloor α c` within any `ε > 0`. -/
theorem open_system_converges_to_equilibrium {α c : ℚ} {u S : ℕ → ℚ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hS : IsDissipativeState α u S) (hu : ∀ t, u t = c) :
    (∀ t, min (S 0) (equilibriumFloor α c) ≤ S t) ∧
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, |S t - equilibriumFloor α c| < ε) := by
  refine ⟨fun t => ?_, fun ε hε => ?_⟩
  · rw [open_system_constant_reception_closed_form hα1 hS hu t]
    rcases le_total (S 0) (equilibriumFloor α c) with hle | hge
    · rw [min_eq_left hle]
      have hpow1 : α ^ t ≤ 1 := pow_le_one_of_nonneg_of_le_one hα0.le hα1.le t
      have hgap : 0 ≤ equilibriumFloor α c - S 0 := sub_nonneg.mpr hle
      have hprod : 0 ≤ (1 - α ^ t) * (equilibriumFloor α c - S 0) :=
        mul_nonneg (sub_nonneg.mpr hpow1) hgap
      have hexp :
          equilibriumFloor α c + α ^ t * (S 0 - equilibriumFloor α c) - S 0 =
            (1 - α ^ t) * (equilibriumFloor α c - S 0) := by
        ring
      linarith
    · rw [min_eq_right hge]
      have hnn : 0 ≤ α ^ t * (S 0 - equilibriumFloor α c) :=
        mul_nonneg (pow_nonneg hα0.le t) (sub_nonneg.mpr hge)
      linarith
  · obtain ⟨T, hT⟩ := affineIter_contraction_hits_ball (b := c) (x₀ := S 0) hα0.le hα1 hε
    refine ⟨T, fun t ht => ?_⟩
    rw [isDissipativeState_const_eq_affineIter hS hu t]
    exact hT t ht

/-- Main Theorem (Part 1): Open-system repeated reception versus closed-system dissipation.
For retention `0 < α < 1` and constant positive external reception `c > 0`:
1. Any closed system (`u_closed = 0`) decays geometrically as `S_closed t = α ^ t * S_closed 0`
   and falls strictly below every `ε > 0` after a finite horizon `T`.
2. Any open system (`u_open = c`) sustains a strictly positive invariant floor
   `S_eq = c / (1 - α)` via `S_open t = S_eq + α ^ t * (S_open 0 - S_eq)`, and whenever
   `0 ≤ S_open 0 ≤ S_eq`, increases monotonically toward `S_eq` without ever decaying below
   `S_open 0`. -/
theorem closed_system_decays_while_open_reception_holds_floor
    {α c : ℚ} {u_closed S_closed u_open S_open : ℕ → ℚ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hSc : IsDissipativeState α u_closed S_closed) (huc : ∀ t, u_closed t = 0)
    (hSo : IsDissipativeState α u_open S_open) (huo : ∀ t, u_open t = c)
    (hS0_nonneg : 0 ≤ S_open 0) (hS0_le : S_open 0 ≤ equilibriumFloor α c) :
    (∀ t, S_closed t = α ^ t * S_closed 0) ∧
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, S_closed t < ε) ∧
    0 < equilibriumFloor α c ∧
    (∀ t, S_open t = equilibriumFloor α c + α ^ t * (S_open 0 - equilibriumFloor α c)) ∧
    (∀ t, 0 ≤ S_open t ∧ S_open 0 ≤ S_open t ∧ S_open t ≤ S_open (t + 1) ∧
      S_open t ≤ equilibriumFloor α c) ∧
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, equilibriumFloor α c - ε < S_open t) := by
  have hmono := open_system_monotone_toward_floor hα0 hα1 hSo huo hS0_le
  refine ⟨closed_system_geometric_decay hSc huc, ?_, equilibriumFloor_pos hα1 hc,
    open_system_constant_reception_closed_form hα1 hSo huo, ?_, hmono.2.2.2⟩
  · intro ε hε
    obtain ⟨T, hT⟩ := closed_system_decays_below_any_epsilon hα0 hα1 hSc huc hε
    exact ⟨T, fun t ht => (hT t ht).2⟩
  · intro t
    have hb := hmono.2.2.1 t
    exact ⟨le_trans hS0_nonneg hb.1, hb.1, hmono.1 t, hb.2⟩

/-- Direct trajectory separation: starting from the same initial state `S_closed 0 = S_open 0`,
constant positive external reception `c > 0` strictly dominates closed isolation at every step
`t ≥ 1`, and eventually separates cleanly across the positive threshold `S_eq / 2`. -/
theorem open_reception_strictly_dominates_closed_isolation
    {α c : ℚ} {u_closed S_closed u_open S_open : ℕ → ℚ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hSc : IsDissipativeState α u_closed S_closed) (huc : ∀ t, u_closed t = 0)
    (hSo : IsDissipativeState α u_open S_open) (huo : ∀ t, u_open t = c)
    (hinit : S_closed 0 = S_open 0) :
    (∀ t ≥ 1, S_closed t < S_open t) ∧
    ∃ T : ℕ, ∀ t ≥ T,
      S_closed t < equilibriumFloor α c / 2 ∧ equilibriumFloor α c / 2 < S_open t := by
  have heq_pos : 0 < equilibriumFloor α c := equilibriumFloor_pos hα1 hc
  have hhalf_pos : 0 < equilibriumFloor α c / 2 := by linarith
  refine ⟨fun t ht => ?_, ?_⟩
  · have hc_t := closed_system_geometric_decay hSc huc t
    have ho_t := open_system_constant_reception_closed_form hα1 hSo huo t
    have hpow_lt : α ^ t < 1 := pow_lt_one_of_pos_of_lt_one hα0 hα1 ht
    have hgap : 0 < (1 - α ^ t) * equilibriumFloor α c :=
      mul_pos (sub_pos.mpr hpow_lt) heq_pos
    have hdiff : S_open t - S_closed t = (1 - α ^ t) * equilibriumFloor α c := by
      rw [ho_t, hc_t, hinit]
      ring
    linarith
  · obtain ⟨T₁, hT₁⟩ := closed_system_decays_below_any_epsilon hα0 hα1 hSc huc hhalf_pos
    obtain ⟨T₂, hT₂⟩ := (open_system_converges_to_equilibrium hα0 hα1 hSo huo).2
      (equilibriumFloor α c / 2) hhalf_pos
    refine ⟨max T₁ T₂, fun t ht => ?_⟩
    have h1 : S_closed t < equilibriumFloor α c / 2 :=
      (hT₁ t (le_trans (le_max_left T₁ T₂) ht)).2
    have h2 : |S_open t - equilibriumFloor α c| < equilibriumFloor α c / 2 :=
      hT₂ t (le_trans (le_max_right T₁ T₂) ht)
    have h2_bounds := abs_lt.mp h2
    exact ⟨h1, by linarith [h2_bounds.1]⟩

/-! ## Section 2: Solo-Sample Isolation Overfitting vs. Multi-Agent Variance Reduction -/

/-- Expectation of a rational random variable `Z` under weights `p` on a finite sample space `s`. -/
def expectation {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Z : Ω → ℚ) : ℚ :=
  ∑ ω ∈ s, p ω * Z ω

/-- Estimation bias of an estimator `Y` relative to a true parameter `θ`. -/
def estBias {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (θ : ℚ) (Y : Ω → ℚ) : ℚ :=
  expectation s p (fun ω => Y ω - θ)

/-- Zero-mean centered fluctuation of an estimator `Y`. -/
def centeredNoise {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Y : Ω → ℚ) (ω : Ω) : ℚ :=
  Y ω - expectation s p Y

/-- Covariance between two estimators `Y₁` and `Y₂` under weights `p` on `s`. -/
def estCov {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Y₁ Y₂ : Ω → ℚ) : ℚ :=
  expectation s p (fun ω => centeredNoise s p Y₁ ω * centeredNoise s p Y₂ ω)

/-- Variance of an estimator `Y` under weights `p` on `s`. -/
def estVar {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Y : Ω → ℚ) : ℚ :=
  estCov s p Y Y

/-- Mean squared error of an estimator `Y` around a true parameter `θ`. -/
def estMSE {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (θ : ℚ) (Y : Ω → ℚ) : ℚ :=
  expectation s p (fun ω => (Y ω - θ) ^ 2)

/-- Equal-weight communal average of `k` observer estimators. -/
def groupMean {Ω : Type*} (k : ℕ) (X : Fin k → Ω → ℚ) (ω : Ω) : ℚ :=
  (1 / (k : ℚ)) * ∑ i : Fin k, X i ω

theorem expectation_const {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) (c : ℚ) :
    expectation s p (fun _ => c) = c := by
  unfold expectation
  rw [← Finset.sum_mul, hp, one_mul]

theorem expectation_add {Ω : Type*} (s : Finset Ω) (p Z₁ Z₂ : Ω → ℚ) :
    expectation s p (fun ω => Z₁ ω + Z₂ ω) = expectation s p Z₁ + expectation s p Z₂ := by
  unfold expectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_sub {Ω : Type*} (s : Finset Ω) (p Z₁ Z₂ : Ω → ℚ) :
    expectation s p (fun ω => Z₁ ω - Z₂ ω) = expectation s p Z₁ - expectation s p Z₂ := by
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_const_mul {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (c : ℚ) (Z : Ω → ℚ) :
    expectation s p (fun ω => c * Z ω) = c * expectation s p Z := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_finset_sum {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (p : Ω → ℚ) (X : ι → Ω → ℚ) :
    expectation s p (fun ω => ∑ i ∈ t, X i ω) = ∑ i ∈ t, expectation s p (X i) := by
  unfold expectation
  calc
    ∑ ω ∈ s, p ω * ∑ i ∈ t, X i ω = ∑ ω ∈ s, ∑ i ∈ t, p ω * X i ω := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ t, ∑ ω ∈ s, p ω * X i ω := Finset.sum_comm

theorem expectation_centeredNoise_eq_zero {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) (Y : Ω → ℚ) :
    expectation s p (centeredNoise s p Y) = 0 := by
  unfold centeredNoise
  rw [expectation_sub, expectation_const hp, sub_self]

theorem estBias_eq_expectation_sub {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) (θ : ℚ) (Y : Ω → ℚ) :
    estBias s p θ Y = expectation s p Y - θ := by
  unfold estBias
  rw [expectation_sub, expectation_const hp]

/-- Exact bias-variance decomposition over any finite rational probability distribution:
`MSE(Y, θ) = Bias(Y, θ)^2 + Var(Y)`. -/
theorem estMSE_eq_sq_bias_add_var {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) (θ : ℚ) (Y : Ω → ℚ) :
    estMSE s p θ Y = (estBias s p θ Y) ^ 2 + estVar s p Y := by
  unfold estMSE estVar estCov
  rw [estBias_eq_expectation_sub hp]
  let μ : ℚ := expectation s p Y
  have hpoint :
      (fun ω => (Y ω - θ) ^ 2) =
        fun ω =>
          centeredNoise s p Y ω * centeredNoise s p Y ω +
            ((2 * (μ - θ)) * centeredNoise s p Y ω + (μ - θ) ^ 2) := by
    funext ω
    dsimp [centeredNoise, μ]
    ring
  rw [hpoint, expectation_add, expectation_add, expectation_const_mul,
    expectation_centeredNoise_eq_zero hp, expectation_const hp]
  dsimp only [μ]
  ring

theorem expectation_groupMean {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (k : ℕ)
    (X : Fin k → Ω → ℚ) :
    expectation s p (groupMean k X) = (1 / (k : ℚ)) * ∑ i : Fin k, expectation s p (X i) := by
  unfold groupMean
  rw [expectation_const_mul, expectation_finset_sum]

theorem estBias_groupMean {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) {k : ℕ} (hk : 0 < k) (θ : ℚ) (X : Fin k → Ω → ℚ) :
    estBias s p θ (groupMean k X) = (1 / (k : ℚ)) * ∑ i : Fin k, estBias s p θ (X i) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  rw [estBias_eq_expectation_sub hp, expectation_groupMean]
  have hsum :
      ∑ i : Fin k, estBias s p θ (X i) =
        (∑ i : Fin k, expectation s p (X i)) - (k : ℚ) * θ := by
    calc
      ∑ i : Fin k, estBias s p θ (X i)
          = ∑ i : Fin k, (expectation s p (X i) - θ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact estBias_eq_expectation_sub hp θ (X i)
      _ = (∑ i : Fin k, expectation s p (X i)) - ∑ _i : Fin k, θ := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i : Fin k, expectation s p (X i)) - (k : ℚ) * θ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hk1 : (1 / (k : ℚ)) * ((k : ℚ) * θ) = θ := by
    calc
      (1 / (k : ℚ)) * ((k : ℚ) * θ) = (1 / (k : ℚ) * (k : ℚ)) * θ := by ring
      _ = 1 * θ := by rw [div_mul_cancel₀ 1 hkQ.ne']
      _ = θ := one_mul θ
  calc
    (1 / (k : ℚ)) * ∑ i : Fin k, expectation s p (X i) - θ
        = (1 / (k : ℚ)) * ∑ i : Fin k, expectation s p (X i) -
            (1 / (k : ℚ)) * ((k : ℚ) * θ) := by
          rw [hk1]
    _ = (1 / (k : ℚ)) * ((∑ i : Fin k, expectation s p (X i)) - (k : ℚ) * θ) := by ring

theorem centeredNoise_groupMean {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (k : ℕ)
    (X : Fin k → Ω → ℚ) (ω : Ω) :
    centeredNoise s p (groupMean k X) ω =
      (1 / (k : ℚ)) * ∑ i : Fin k, centeredNoise s p (X i) ω := by
  unfold centeredNoise
  rw [expectation_groupMean, groupMean]
  calc
    (1 / (k : ℚ)) * (∑ i : Fin k, X i ω) -
        (1 / (k : ℚ)) * ∑ i : Fin k, expectation s p (X i)
        = (1 / (k : ℚ)) * ((∑ i : Fin k, X i ω) - ∑ i : Fin k, expectation s p (X i)) := by ring
    _ = (1 / (k : ℚ)) * ∑ i : Fin k, (X i ω - expectation s p (X i)) := by
          rw [Finset.sum_sub_distrib]

/-- Exact variance of the equal-weight communal average:
`Var(groupMean k X) = (1 / k^2) * ∑_i ∑_j Cov(X i, X j)`. -/
theorem estVar_groupMean_eq_double_sum_cov {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (k : ℕ)
    (X : Fin k → Ω → ℚ) :
    estVar s p (groupMean k X) =
      (1 / (k : ℚ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, estCov s p (X i) (X j) := by
  unfold estVar estCov
  have hinv_sq : (1 / (k : ℚ)) * (1 / (k : ℚ)) = 1 / (k : ℚ) ^ 2 := by
    by_cases hk : k = 0
    · subst hk
      simp
    · have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hk2 : (k : ℚ) ^ 2 ≠ 0 := (pow_pos hkQ 2).ne'
      apply (eq_div_iff hk2).mpr
      calc
        (1 / (k : ℚ) * (1 / (k : ℚ))) * (k : ℚ) ^ 2
            = (1 / (k : ℚ) * (k : ℚ)) * (1 / (k : ℚ) * (k : ℚ)) := by ring
        _ = 1 * 1 := by rw [div_mul_cancel₀ 1 hkQ.ne']
        _ = 1 := by ring
  have hpoint :
      (fun ω => centeredNoise s p (groupMean k X) ω * centeredNoise s p (groupMean k X) ω) =
        fun ω =>
          (1 / (k : ℚ) ^ 2) *
            ∑ i : Fin k, ∑ j : Fin k,
              centeredNoise s p (X i) ω * centeredNoise s p (X j) ω := by
    funext ω
    rw [centeredNoise_groupMean]
    calc
      ((1 / (k : ℚ)) * ∑ i : Fin k, centeredNoise s p (X i) ω) *
          ((1 / (k : ℚ)) * ∑ j : Fin k, centeredNoise s p (X j) ω)
          = ((1 / (k : ℚ)) * (1 / (k : ℚ))) *
              ((∑ i : Fin k, centeredNoise s p (X i) ω) *
                ∑ j : Fin k, centeredNoise s p (X j) ω) := by ring
      _ = (1 / (k : ℚ) ^ 2) *
            ∑ i : Fin k, ∑ j : Fin k,
              centeredNoise s p (X i) ω * centeredNoise s p (X j) ω := by
            rw [hinv_sq, Fintype.sum_mul_sum]
  rw [hpoint, expectation_const_mul, expectation_finset_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [expectation_finset_sum]

/-- Exact MSE of the communal mean of `k` biased, correlated observers. -/
theorem estMSE_groupMean_exact {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) {k : ℕ} (hk : 0 < k) (θ : ℚ) (X : Fin k → Ω → ℚ) :
    estMSE s p θ (groupMean k X) =
      ((1 / (k : ℚ)) * ∑ i : Fin k, estBias s p θ (X i)) ^ 2 +
        (1 / (k : ℚ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, estCov s p (X i) (X j) := by
  rw [estMSE_eq_sq_bias_add_var hp, estBias_groupMean hp hk, estVar_groupMean_eq_double_sum_cov]

/-- Symmetric equicorrelated covariance matrix for `k` observers: each observer carries noise
variance `σ2`, and every distinct pair `(i, j)` shares groupthink covariance `ρ * σ2`. -/
def equicorrCov {k : ℕ} (σ2 ρ : ℚ) (i j : Fin k) : ℚ :=
  if i = j then σ2 else ρ * σ2

/-- Exact variance (unbiased MSE) of the equal-weight communal estimator under equicorrelated
covariance `equicorrCov σ2 ρ`, defined directly as the double-sum covariance quadratic form
`(1 / k^2) * ∑_i ∑_j Σ_{ij}`. -/
def groupMSE (k : ℕ) (σ2 ρ : ℚ) : ℚ :=
  (1 / (k : ℚ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, equicorrCov σ2 ρ i j

/-- Non-tautological closed form of `groupMSE`: evaluating the `k × k` equicorrelated covariance
quadratic form yields `groupMSE k σ2 ρ = σ2 * (ρ + (1 - ρ) / k)` for every `k ≥ 1`. -/
theorem groupMSE_eq {k : ℕ} (hk : 0 < k) (σ2 ρ : ℚ) :
    groupMSE k σ2 ρ = σ2 * (ρ + (1 - ρ) / (k : ℚ)) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hk2 : (k : ℚ) ^ 2 ≠ 0 := (pow_pos hkQ 2).ne'
  unfold groupMSE equicorrCov
  have hrow : ∀ i : Fin k,
      ∑ j : Fin k, (if i = j then σ2 else ρ * σ2) = (k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2 := by
    intro i
    have hsplit :
        ∑ j : Fin k, (if i = j then σ2 else ρ * σ2) =
          ∑ j : Fin k, (ρ * σ2 + if i = j then (1 - ρ) * σ2 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j <;> simp [hij] <;> ring
    rw [hsplit, Finset.sum_add_distrib]
    have hconst : ∑ _j : Fin k, ρ * σ2 = (k : ℚ) * (ρ * σ2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiag : ∑ j : Fin k, (if i = j then (1 - ρ) * σ2 else 0) = (1 - ρ) * σ2 :=
      Fintype.sum_ite_eq i (fun _ => (1 - ρ) * σ2)
    rw [hconst, hdiag]
  have hdouble :
      ∑ i : Fin k, ∑ j : Fin k, (if i = j then σ2 else ρ * σ2) =
        (k : ℚ) * ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2) := by
    calc
      ∑ i : Fin k, ∑ j : Fin k, (if i = j then σ2 else ρ * σ2)
          = ∑ _i : Fin k, ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hrow i
      _ = (k : ℚ) * ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdouble]
  have hmul :
      ((1 / (k : ℚ) ^ 2) * ((k : ℚ) * ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2))) * (k : ℚ) ^ 2 =
        (σ2 * (ρ + (1 - ρ) / (k : ℚ))) * (k : ℚ) ^ 2 := by
    calc
      ((1 / (k : ℚ) ^ 2) * ((k : ℚ) * ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2))) * (k : ℚ) ^ 2
          = (1 / (k : ℚ) ^ 2 * (k : ℚ) ^ 2) *
              ((k : ℚ) * ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2)) := by ring
      _ = 1 * ((k : ℚ) * ((k : ℚ) * (ρ * σ2) + (1 - ρ) * σ2)) := by
            rw [div_mul_cancel₀ 1 hk2]
      _ = σ2 * ρ * (k : ℚ) ^ 2 + σ2 * (1 - ρ) * (k : ℚ) := by ring
      _ = σ2 * ρ * (k : ℚ) ^ 2 + σ2 * ((1 - ρ) / (k : ℚ) * (k : ℚ)) * (k : ℚ) := by
            rw [div_mul_cancel₀ (1 - ρ) hkQ.ne']
      _ = (σ2 * (ρ + (1 - ρ) / (k : ℚ))) * (k : ℚ) ^ 2 := by ring
  exact mul_right_cancel₀ hk2 hmul

/-- Exact MSE reduction of communal averaging over solo isolation. -/
theorem solo_minus_groupMSE_eq {k : ℕ} (hk : 0 < k) (σ2 ρ : ℚ) :
    σ2 - groupMSE k σ2 ρ = σ2 * (1 - ρ) * ((k : ℚ) - 1) / (k : ℚ) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  rw [groupMSE_eq hk]
  apply (eq_div_iff hkQ.ne').mpr
  calc
    (σ2 - σ2 * (ρ + (1 - ρ) / (k : ℚ))) * (k : ℚ)
        = σ2 * (k : ℚ) - σ2 * ρ * (k : ℚ) - σ2 * ((1 - ρ) / (k : ℚ) * (k : ℚ)) := by ring
    _ = σ2 * (k : ℚ) - σ2 * ρ * (k : ℚ) - σ2 * (1 - ρ) := by
          rw [div_mul_cancel₀ (1 - ρ) hkQ.ne']
    _ = σ2 * (1 - ρ) * ((k : ℚ) - 1) := by ring

/-- Exact Isolation-vs-Community Hinge: for any community size `k ≥ 2` and positive individual
variance `σ2 > 0`, communal averaging strictly beats solo isolation if and only if shared
groupthink correlation satisfies `ρ < 1`. -/
theorem communal_beats_isolated_iff {k : ℕ} (hk : 2 ≤ k) {σ2 : ℚ} (hσ2 : 0 < σ2) (ρ : ℚ) :
    groupMSE k σ2 ρ < σ2 ↔ ρ < 1 := by
  have hkpos : 0 < k := by omega
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hkpos
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hcoeff : 0 < σ2 * ((k : ℚ) - 1) / (k : ℚ) := div_pos (mul_pos hσ2 hk1) hkQ
  have hgap : σ2 - groupMSE k σ2 ρ = (1 - ρ) * (σ2 * ((k : ℚ) - 1) / (k : ℚ)) := by
    rw [solo_minus_groupMSE_eq hkpos]
    ring
  constructor
  · intro hlt
    have hpos : 0 < (1 - ρ) * (σ2 * ((k : ℚ) - 1) / (k : ℚ)) := by linarith
    have h1ρ : 0 < 1 - ρ := pos_of_mul_pos_left hpos hcoeff.le
    linarith
  · intro hρ
    have hpos : 0 < (1 - ρ) * (σ2 * ((k : ℚ) - 1) / (k : ℚ)) :=
      mul_pos (sub_pos.mpr hρ) hcoeff
    linarith

/-- Echo-Chamber Collapse: at `ρ = 1`, where every observer copies the same perfectly correlated
error, communal averaging of any size `k ≥ 1` yields zero MSE improvement over solo isolation. -/
theorem echo_chamber_equals_isolation {k : ℕ} (hk : 0 < k) (σ2 : ℚ) :
    groupMSE k σ2 1 = σ2 := by
  rw [groupMSE_eq hk, sub_self, zero_div, add_zero, mul_one]

/-- Independent cross-validation (`ρ = 0`) achieves exact `1 / k` MSE scaling. -/
theorem independent_cross_validation_mse {k : ℕ} (hk : 0 < k) (σ2 : ℚ) :
    groupMSE k σ2 0 = σ2 / (k : ℚ) := by
  rw [groupMSE_eq hk, zero_add, sub_zero, mul_one_div]

/-- Whenever `ρ < 1` and `σ2 > 0`, increasing the number of observers strictly decreases
`groupMSE`. -/
theorem groupMSE_strict_anti_in_k {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hlt : k₁ < k₂)
    {σ2 ρ : ℚ} (hσ2 : 0 < σ2) (hρ : ρ < 1) :
    groupMSE k₂ σ2 ρ < groupMSE k₁ σ2 ρ := by
  have hk₂ : 0 < k₂ := lt_trans hk₁ hlt
  have hk₁Q : (0 : ℚ) < (k₁ : ℚ) := Nat.cast_pos.mpr hk₁
  have hltQ : (k₁ : ℚ) < (k₂ : ℚ) := Nat.cast_lt.mpr hlt
  rw [groupMSE_eq hk₁, groupMSE_eq hk₂]
  have hdiv : (1 - ρ) / (k₂ : ℚ) < (1 - ρ) / (k₁ : ℚ) :=
    div_lt_div_of_pos_left (sub_pos.mpr hρ) hk₁Q hltQ
  exact mul_lt_mul_of_pos_left (by linarith) hσ2

/-- Independent cross-validation MSE (`ρ = 0`) is strictly decreasing in community size `k`. -/
theorem independent_cross_validation_strict_anti {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hlt : k₁ < k₂)
    {σ2 : ℚ} (hσ2 : 0 < σ2) :
    groupMSE k₂ σ2 0 < groupMSE k₁ σ2 0 :=
  groupMSE_strict_anti_in_k hk₁ hlt hσ2 zero_lt_one

/-- Independent cross-validation (`ρ = 0`) drives estimation MSE strictly below any positive
tolerance `ε > 0` for all sufficiently large community sizes `k`. -/
theorem independent_cross_validation_below_any_epsilon {σ2 ε : ℚ} (_hσ2 : 0 < σ2) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, groupMSE k σ2 0 < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (σ2 / ε)
  refine ⟨max 2 N, le_max_left 2 N, fun k hk => ?_⟩
  have hkpos : 0 < k := by
    have h2k : 2 ≤ k := le_trans (le_max_left 2 N) hk
    omega
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hkpos
  have hNk : (N : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr (le_trans (le_max_right 2 N) hk)
  have hlt : σ2 / ε < (k : ℚ) := lt_of_lt_of_le hN hNk
  have hmul : σ2 < (k : ℚ) * ε := by
    have hm := mul_lt_mul_of_pos_right hlt hε
    rwa [div_mul_cancel₀ σ2 hε.ne'] at hm
  rw [independent_cross_validation_mse hkpos]
  exact (div_lt_iff₀ hkQ).mpr (by rw [mul_comm]; exact hmul)

/-- For fixed `k ≥ 2` and `σ2 > 0`, higher groupthink correlation `ρ` strictly worsens
`groupMSE`. -/
theorem groupMSE_strict_mono_in_rho {k : ℕ} (hk : 2 ≤ k) {σ2 ρ₁ ρ₂ : ℚ}
    (hσ2 : 0 < σ2) (hρ : ρ₁ < ρ₂) :
    groupMSE k σ2 ρ₁ < groupMSE k σ2 ρ₂ := by
  have hkpos : 0 < k := by omega
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hkpos
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hdiff :
      groupMSE k σ2 ρ₂ - groupMSE k σ2 ρ₁ =
        σ2 * (ρ₂ - ρ₁) * ((k : ℚ) - 1) / (k : ℚ) := by
    have h1 := solo_minus_groupMSE_eq hkpos σ2 ρ₁
    have h2 := solo_minus_groupMSE_eq hkpos σ2 ρ₂
    have hsub :
        σ2 * (1 - ρ₁) * ((k : ℚ) - 1) / (k : ℚ) -
          σ2 * (1 - ρ₂) * ((k : ℚ) - 1) / (k : ℚ) =
        σ2 * (ρ₂ - ρ₁) * ((k : ℚ) - 1) / (k : ℚ) := by
      rw [← sub_div]
      congr 1
      ring
    linarith
  have hpos : 0 < σ2 * (ρ₂ - ρ₁) * ((k : ℚ) - 1) / (k : ℚ) :=
    div_pos (mul_pos (mul_pos hσ2 (sub_pos.mpr hρ)) hk1) hkQ
  linarith

/-- Irreducible groupthink floor: whenever `ρ < 1` and `σ2 > 0`, `groupMSE k σ2 ρ` stays strictly
above `ρ * σ2` for every community size `k ≥ 1`; hence any positive groupthink `ρ > 0` imposes a
strictly positive floor that no finite group size can eliminate. -/
theorem positive_groupthink_irreducible_floor {k : ℕ} (hk : 0 < k) {σ2 ρ : ℚ}
    (hσ2 : 0 < σ2) (hρ1 : ρ < 1) :
    ρ * σ2 < groupMSE k σ2 ρ := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  rw [groupMSE_eq hk]
  have hrem : 0 < σ2 * ((1 - ρ) / (k : ℚ)) := mul_pos hσ2 (div_pos (sub_pos.mpr hρ1) hkQ)
  have hexp : σ2 * (ρ + (1 - ρ) / (k : ℚ)) = ρ * σ2 + σ2 * ((1 - ρ) / (k : ℚ)) := by ring
  linarith

/-- Exact discrete bias-dispersion identity: the mean squared individual bias minus the squared
mean bias equals the mean squared dispersion of the individual biases around their average. -/
theorem mean_sq_bias_sub_sq_mean_bias {k : ℕ} (hk : 0 < k) (b : Fin k → ℚ) :
    let bbar : ℚ := (1 / (k : ℚ)) * ∑ i : Fin k, b i
    (1 / (k : ℚ)) * (∑ i : Fin k, (b i) ^ 2) - bbar ^ 2 =
      (1 / (k : ℚ)) * ∑ i : Fin k, (b i - bbar) ^ 2 := by
  intro bbar
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hsum_b : ∑ i : Fin k, b i = (k : ℚ) * bbar := by
    dsimp [bbar]
    calc
      ∑ i : Fin k, b i = 1 * ∑ i : Fin k, b i := (one_mul _).symm
      _ = ((k : ℚ) * (1 / (k : ℚ))) * ∑ i : Fin k, b i := by
            rw [mul_comm (k : ℚ), div_mul_cancel₀ 1 hkQ.ne']
      _ = (k : ℚ) * ((1 / (k : ℚ)) * ∑ i : Fin k, b i) := by ring
  have hexp :
      ∑ i : Fin k, (b i - bbar) ^ 2 =
        (∑ i : Fin k, (b i) ^ 2) - 2 * bbar * (∑ i : Fin k, b i) + (k : ℚ) * bbar ^ 2 := by
    calc
      ∑ i : Fin k, (b i - bbar) ^ 2
          = ∑ i : Fin k, (((b i) ^ 2 - 2 * bbar * b i) + bbar ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (∑ i : Fin k, ((b i) ^ 2 - 2 * bbar * b i)) + ∑ _i : Fin k, bbar ^ 2 :=
            Finset.sum_add_distrib
      _ = ((∑ i : Fin k, (b i) ^ 2) - ∑ i : Fin k, 2 * bbar * b i) +
            (k : ℚ) * bbar ^ 2 := by
            rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin k, (b i) ^ 2) - 2 * bbar * (∑ i : Fin k, b i) + (k : ℚ) * bbar ^ 2 := by
            rw [← Finset.mul_sum]
  rw [hexp, hsum_b]
  have hk1 : (1 / (k : ℚ)) * ((k : ℚ) * bbar ^ 2) = bbar ^ 2 := by
    calc
      (1 / (k : ℚ)) * ((k : ℚ) * bbar ^ 2) = (1 / (k : ℚ) * (k : ℚ)) * bbar ^ 2 := by ring
      _ = 1 * bbar ^ 2 := by rw [div_mul_cancel₀ 1 hkQ.ne']
      _ = bbar ^ 2 := one_mul _
  calc
    (1 / (k : ℚ)) * (∑ i : Fin k, (b i) ^ 2) - bbar ^ 2
        = (1 / (k : ℚ)) * (∑ i : Fin k, (b i) ^ 2) - (1 / (k : ℚ)) * ((k : ℚ) * bbar ^ 2) := by
          rw [hk1]
    _ = (1 / (k : ℚ)) *
          ((∑ i : Fin k, (b i) ^ 2) - 2 * bbar * ((k : ℚ) * bbar) + (k : ℚ) * bbar ^ 2) := by
          ring

theorem sq_mean_bias_le_mean_sq_bias {k : ℕ} (hk : 0 < k) (b : Fin k → ℚ) :
    ((1 / (k : ℚ)) * ∑ i : Fin k, b i) ^ 2 ≤ (1 / (k : ℚ)) * ∑ i : Fin k, (b i) ^ 2 := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hid := mean_sq_bias_sub_sq_mean_bias hk b
  dsimp only at hid
  have hnn : 0 ≤ (1 / (k : ℚ)) * ∑ i : Fin k, (b i - (1 / (k : ℚ)) * ∑ j : Fin k, b j) ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one hkQ.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Main Theorem (Part 2): Multi-agent communal averaging strictly reduces estimation MSE
relative to average solo isolation whenever `k ≥ 2`, `σ2 > 0`, and shared groupthink correlation
`ρ < 1`, for arbitrary observer biases `b : Fin k → ℚ`. -/
theorem communal_averaging_strictly_reduces_estimation_mse
    {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) {k : ℕ} (hk : 2 ≤ k)
    {θ σ2 ρ : ℚ} (hσ2 : 0 < σ2) (hρ : ρ < 1)
    (b : Fin k → ℚ) (X : Fin k → Ω → ℚ)
    (hbias : ∀ i : Fin k, estBias s p θ (X i) = b i)
    (hvar : ∀ i : Fin k, estVar s p (X i) = σ2)
    (hcov : ∀ i j : Fin k, i ≠ j → estCov s p (X i) (X j) = ρ * σ2) :
    estMSE s p θ (groupMean k X) =
      ((1 / (k : ℚ)) * ∑ i : Fin k, b i) ^ 2 + σ2 * (ρ + (1 - ρ) / (k : ℚ)) ∧
    estMSE s p θ (groupMean k X) < (1 / (k : ℚ)) * ∑ i : Fin k, estMSE s p θ (X i) := by
  have hkpos : 0 < k := by omega
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hkpos
  have hcov_eq : ∀ i j : Fin k, estCov s p (X i) (X j) = equicorrCov σ2 ρ i j := by
    intro i j
    unfold equicorrCov
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact hvar i
    · rw [if_neg hij]
      exact hcov i j hij
  have hsb : ∑ i : Fin k, estBias s p θ (X i) = ∑ i : Fin k, b i :=
    Finset.sum_congr rfl fun i _ => hbias i
  have hsc :
      ∑ i : Fin k, ∑ j : Fin k, estCov s p (X i) (X j) =
        ∑ i : Fin k, ∑ j : Fin k, equicorrCov σ2 ρ i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcov_eq i j
  have hmse_group :
      estMSE s p θ (groupMean k X) =
        ((1 / (k : ℚ)) * ∑ i : Fin k, b i) ^ 2 + groupMSE k σ2 ρ := by
    rw [estMSE_groupMean_exact hp hkpos θ X, hsb, hsc]
    rfl
  have hmse_solo :
      (1 / (k : ℚ)) * ∑ i : Fin k, estMSE s p θ (X i) =
        (1 / (k : ℚ)) * (∑ i : Fin k, (b i) ^ 2) + σ2 := by
    have hsum :
        ∑ i : Fin k, estMSE s p θ (X i) = (∑ i : Fin k, (b i) ^ 2) + (k : ℚ) * σ2 := by
      calc
        ∑ i : Fin k, estMSE s p θ (X i)
            = ∑ i : Fin k, ((b i) ^ 2 + σ2) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [estMSE_eq_sq_bias_add_var hp, hbias i, hvar i]
        _ = (∑ i : Fin k, (b i) ^ 2) + ∑ _i : Fin k, σ2 := Finset.sum_add_distrib
        _ = (∑ i : Fin k, (b i) ^ 2) + (k : ℚ) * σ2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    have hk1 : (1 / (k : ℚ)) * ((k : ℚ) * σ2) = σ2 := by
      calc
        (1 / (k : ℚ)) * ((k : ℚ) * σ2) = (1 / (k : ℚ) * (k : ℚ)) * σ2 := by ring
        _ = 1 * σ2 := by rw [div_mul_cancel₀ 1 hkQ.ne']
        _ = σ2 := one_mul σ2
    calc
      (1 / (k : ℚ)) * ((∑ i : Fin k, (b i) ^ 2) + (k : ℚ) * σ2)
          = (1 / (k : ℚ)) * (∑ i : Fin k, (b i) ^ 2) + (1 / (k : ℚ)) * ((k : ℚ) * σ2) := by ring
      _ = (1 / (k : ℚ)) * (∑ i : Fin k, (b i) ^ 2) + σ2 := by rw [hk1]
  have hbias_le := sq_mean_bias_le_mean_sq_bias hkpos b
  have hvar_lt : groupMSE k σ2 ρ < σ2 := (communal_beats_isolated_iff hk hσ2 ρ).mpr hρ
  refine ⟨?_, ?_⟩
  · rw [hmse_group, groupMSE_eq hkpos]
  · rw [hmse_group, hmse_solo]
    linarith

/-- Biased echo-chamber collapse: when all `k ≥ 1` observers share the exact same private bias
`b₀` and perfectly correlated noise (`ρ = 1`), the communal average has MSE `b₀^2 + σ2`,
identically equal to every solo observer's MSE. -/
theorem echo_chamber_with_shared_bias_equals_isolation
    {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp : ∑ ω ∈ s, p ω = 1) {k : ℕ} (hk : 0 < k)
    {θ b₀ σ2 : ℚ} (X : Fin k → Ω → ℚ)
    (hbias : ∀ i : Fin k, estBias s p θ (X i) = b₀)
    (hvar : ∀ i : Fin k, estVar s p (X i) = σ2)
    (hcov : ∀ i j : Fin k, i ≠ j → estCov s p (X i) (X j) = σ2) :
    estMSE s p θ (groupMean k X) = b₀ ^ 2 + σ2 ∧
    ∀ i : Fin k, estMSE s p θ (groupMean k X) = estMSE s p θ (X i) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hsum_b : (1 / (k : ℚ)) * ∑ i : Fin k, estBias s p θ (X i) = b₀ := by
    calc
      (1 / (k : ℚ)) * ∑ i : Fin k, estBias s p θ (X i)
          = (1 / (k : ℚ)) * ∑ _i : Fin k, b₀ := by
            congr 1
            exact Finset.sum_congr rfl fun i _ => hbias i
      _ = (1 / (k : ℚ)) * ((k : ℚ) * b₀) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 / (k : ℚ) * (k : ℚ)) * b₀ := by ring
      _ = 1 * b₀ := by rw [div_mul_cancel₀ 1 hkQ.ne']
      _ = b₀ := one_mul b₀
  have hcov_eq : ∀ i j : Fin k, estCov s p (X i) (X j) = equicorrCov σ2 1 i j := by
    intro i j
    unfold equicorrCov
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact hvar i
    · rw [if_neg hij, one_mul]
      exact hcov i j hij
  have hsc :
      ∑ i : Fin k, ∑ j : Fin k, estCov s p (X i) (X j) =
        ∑ i : Fin k, ∑ j : Fin k, equicorrCov σ2 1 i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcov_eq i j
  have hgroup : estMSE s p θ (groupMean k X) = b₀ ^ 2 + σ2 := by
    rw [estMSE_groupMean_exact hp hk θ X, hsum_b, hsc]
    change b₀ ^ 2 + groupMSE k σ2 1 = b₀ ^ 2 + σ2
    rw [echo_chamber_equals_isolation hk]
  refine ⟨hgroup, fun i => ?_⟩
  rw [hgroup, estMSE_eq_sq_bias_add_var hp, hbias i, hvar i]

/-! ### Explicit Finite-Ensemble Realizability Witness -/

/-- Symmetric Rademacher sign on `Bool`. -/
def rademacherSign (b : Bool) : ℚ :=
  if b then 1 else -1

/-- Uniform probability weight on the `2 * (k + 1)`-outcome witness space `Fin (k + 1) × Bool`. -/
def witnessWeight (k : ℕ) (_ : Fin (k + 1) × Bool) : ℚ :=
  1 / (2 * ((k : ℚ) + 1))

/-- Orthogonal zero-mean factor basis variable supported on coordinate `r : Fin (k + 1)`. -/
def factorBasis {k : ℕ} (r : Fin (k + 1)) (ω : Fin (k + 1) × Bool) : ℚ :=
  if ω.1 = r then rademacherSign ω.2 else 0

/-- Concrete observer estimator combining true parameter `θ`, individual bias `b i`,
common groupthink shock with loading `a`, and independent noise shock with loading `d`. -/
def witnessEstimator {k : ℕ} (θ a d : ℚ) (b : Fin k → ℚ) (i : Fin k)
    (ω : Fin (k + 1) × Bool) : ℚ :=
  θ + b i + a * factorBasis 0 ω + d * factorBasis i.succ ω

theorem witnessWeight_nonneg (k : ℕ) (ω : Fin (k + 1) × Bool) :
    0 ≤ witnessWeight k ω := by
  unfold witnessWeight
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hden : (0 : ℚ) < 2 * ((k : ℚ) + 1) := by linarith
  exact div_nonneg zero_le_one hden.le

theorem witnessWeight_sum_one (k : ℕ) :
    ∑ ω : Fin (k + 1) × Bool, witnessWeight k ω = 1 := by
  unfold witnessWeight
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hden : (2 * ((k : ℚ) + 1) : ℚ) ≠ 0 := by linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    ((k : ℚ) + 1) * (1 / (2 * ((k : ℚ) + 1)) + 1 / (2 * ((k : ℚ) + 1)))
        = 1 / (2 * ((k : ℚ) + 1)) * (2 * ((k : ℚ) + 1)) := by ring
    _ = 1 := div_mul_cancel₀ 1 hden

theorem expectation_factorBasis {k : ℕ} (r : Fin (k + 1)) :
    expectation Finset.univ (witnessWeight k) (factorBasis r) = 0 := by
  unfold expectation witnessWeight factorBasis rademacherSign
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro m _
  rw [Fintype.sum_bool]
  by_cases hm : m = r <;> simp [hm] <;> ring

theorem expectation_factorBasis_mul {k : ℕ} (r r' : Fin (k + 1)) :
    expectation Finset.univ (witnessWeight k) (fun ω => factorBasis r ω * factorBasis r' ω) =
      if r = r' then 1 / ((k : ℚ) + 1) else 0 := by
  unfold expectation witnessWeight factorBasis
  by_cases hrr : r = r'
  · subst hrr
    rw [if_pos rfl, Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ m : Fin (k + 1),
        ∑ s : Bool,
            (1 / (2 * ((k : ℚ) + 1))) *
              ((if m = r then rademacherSign s else 0) *
                (if m = r then rademacherSign s else 0)) =
          if m = r then 1 / ((k : ℚ) + 1) else 0 := by
      intro m
      rw [Fintype.sum_bool]
      by_cases hm : m = r
      · simp only [if_pos hm]
        have htrue : rademacherSign true = 1 := by simp [rademacherSign]
        have hfalse : rademacherSign false = -1 := by simp [rademacherSign]
        rw [htrue, hfalse]
        have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        have h1 : ((k : ℚ) + 1) ≠ 0 := by linarith
        have h2 : (2 * ((k : ℚ) + 1) : ℚ) ≠ 0 := by linarith
        apply (eq_div_iff h1).mpr
        calc
          (1 / (2 * ((k : ℚ) + 1)) * (1 * 1) + 1 / (2 * ((k : ℚ) + 1)) * (-1 * -1)) *
              ((k : ℚ) + 1)
              = 1 / (2 * ((k : ℚ) + 1)) * (2 * ((k : ℚ) + 1)) := by ring
          _ = 1 := div_mul_cancel₀ 1 h2
      · simp [hm]
    calc
      ∑ m : Fin (k + 1),
          ∑ s : Bool,
            (1 / (2 * ((k : ℚ) + 1))) *
              ((if m = r then rademacherSign s else 0) *
                (if m = r then rademacherSign s else 0))
          = ∑ m : Fin (k + 1), (if m = r then 1 / ((k : ℚ) + 1) else 0) :=
            Finset.sum_congr rfl fun m _ => hinner m
      _ = 1 / ((k : ℚ) + 1) := Fintype.sum_ite_eq' r (fun _ => 1 / ((k : ℚ) + 1))
  · rw [if_neg hrr]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases h1 : ω.1 = r
    · have h2 : ω.1 ≠ r' := fun h2 => hrr (h1.symm.trans h2)
      dsimp only
      rw [if_neg h2, mul_zero, mul_zero]
    · simp [h1]

theorem witnessEstimator_expectation {k : ℕ} (θ a d : ℚ) (b : Fin k → ℚ) (i : Fin k) :
    expectation Finset.univ (witnessWeight k) (witnessEstimator θ a d b i) = θ + b i := by
  unfold witnessEstimator
  have hsplit :
      (fun ω => θ + b i + a * factorBasis 0 ω + d * factorBasis i.succ ω) =
        fun ω => (θ + b i) + (a * factorBasis 0 ω + d * factorBasis i.succ ω) := by
    funext ω
    ring
  rw [hsplit, expectation_add, expectation_const (witnessWeight_sum_one k), expectation_add,
    expectation_const_mul, expectation_const_mul, expectation_factorBasis, expectation_factorBasis]
  ring

theorem witnessEstimator_bias {k : ℕ} (θ a d : ℚ) (b : Fin k → ℚ) (i : Fin k) :
    estBias Finset.univ (witnessWeight k) θ (witnessEstimator θ a d b i) = b i := by
  rw [estBias_eq_expectation_sub (witnessWeight_sum_one k), witnessEstimator_expectation]
  ring

theorem witnessEstimator_centeredNoise {k : ℕ} (θ a d : ℚ) (b : Fin k → ℚ) (i : Fin k)
    (ω : Fin (k + 1) × Bool) :
    centeredNoise Finset.univ (witnessWeight k) (witnessEstimator θ a d b i) ω =
      a * factorBasis 0 ω + d * factorBasis i.succ ω := by
  unfold centeredNoise
  rw [witnessEstimator_expectation]
  unfold witnessEstimator
  ring

theorem witnessEstimator_cov {k : ℕ} (θ a d : ℚ) (b : Fin k → ℚ) (i j : Fin k) :
    estCov Finset.univ (witnessWeight k)
        (witnessEstimator θ a d b i) (witnessEstimator θ a d b j) =
      if i = j then (a ^ 2 + d ^ 2) / ((k : ℚ) + 1) else a ^ 2 / ((k : ℚ) + 1) := by
  unfold estCov
  have hpoint :
      (fun ω =>
          centeredNoise Finset.univ (witnessWeight k) (witnessEstimator θ a d b i) ω *
            centeredNoise Finset.univ (witnessWeight k) (witnessEstimator θ a d b j) ω) =
        fun ω =>
          (a ^ 2) * (factorBasis 0 ω * factorBasis 0 ω) +
            ((a * d) * (factorBasis 0 ω * factorBasis j.succ ω) +
              ((d * a) * (factorBasis i.succ ω * factorBasis 0 ω) +
                (d ^ 2) * (factorBasis i.succ ω * factorBasis j.succ ω))) := by
    funext ω
    rw [witnessEstimator_centeredNoise, witnessEstimator_centeredNoise]
    ring
  rw [hpoint, expectation_add, expectation_add, expectation_add,
    expectation_const_mul, expectation_const_mul, expectation_const_mul, expectation_const_mul,
    expectation_factorBasis_mul, expectation_factorBasis_mul,
    expectation_factorBasis_mul, expectation_factorBasis_mul]
  have h0j : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have hi0 : i.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero i
  rw [if_pos rfl, if_neg h0j, if_neg hi0]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    simp only [div_eq_mul_inv]
    ring
  · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
    rw [if_neg hne, if_neg hij]
    simp only [div_eq_mul_inv]
    ring

/-- Non-vacuous realizability witness: for every community size `k`, true parameter `θ`,
bias profile `b : Fin k → ℚ`, and rational loadings `(a, d)` with `0 < a^2 + d^2`, the finite
uniform ensemble on `Fin (k + 1) × Bool` realizes the exact equicorrelated bias-covariance model
with `σ2 = (a^2 + d^2) / (k + 1) > 0` and `ρ = a^2 / (a^2 + d^2) ∈ [0, 1]`. -/
theorem exists_realizable_equicorr_ensemble {k : ℕ} (θ a d : ℚ) (b : Fin k → ℚ)
    (had : 0 < a ^ 2 + d ^ 2) :
    let σ2 : ℚ := (a ^ 2 + d ^ 2) / ((k : ℚ) + 1)
    let ρ : ℚ := a ^ 2 / (a ^ 2 + d ^ 2)
    0 < σ2 ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧
    (∀ ω, 0 ≤ witnessWeight k ω) ∧
    (∑ ω : Fin (k + 1) × Bool, witnessWeight k ω = 1) ∧
    (∀ i : Fin k, estBias Finset.univ (witnessWeight k) θ (witnessEstimator θ a d b i) = b i) ∧
    (∀ i : Fin k, estVar Finset.univ (witnessWeight k) (witnessEstimator θ a d b i) = σ2) ∧
    (∀ i j : Fin k, i ≠ j →
      estCov Finset.univ (witnessWeight k)
        (witnessEstimator θ a d b i) (witnessEstimator θ a d b j) = ρ * σ2) := by
  intro σ2 ρ
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by linarith
  have hσ2 : 0 < σ2 := div_pos had hk1
  have hρ0 : 0 ≤ ρ := div_nonneg (sq_nonneg a) had.le
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    exact (div_le_one had).mpr (by linarith [sq_nonneg d])
  refine ⟨hσ2, hρ0, hρ1, witnessWeight_nonneg k, witnessWeight_sum_one k,
    witnessEstimator_bias θ a d b, ?_, ?_⟩
  · intro i
    unfold estVar
    rw [witnessEstimator_cov, if_pos rfl]
  · intro i j hij
    rw [witnessEstimator_cov, if_neg hij]
    dsimp [ρ, σ2]
    have hmul :
        (a ^ 2 / (a ^ 2 + d ^ 2)) * ((a ^ 2 + d ^ 2) / ((k : ℚ) + 1)) =
          a ^ 2 / ((k : ℚ) + 1) := by
      calc
        (a ^ 2 / (a ^ 2 + d ^ 2)) * ((a ^ 2 + d ^ 2) / ((k : ℚ) + 1))
            = (a ^ 2 / (a ^ 2 + d ^ 2) * (a ^ 2 + d ^ 2)) * ((k : ℚ) + 1)⁻¹ := by
              rw [div_eq_mul_inv (a ^ 2 + d ^ 2)]
              ring
        _ = a ^ 2 * ((k : ℚ) + 1)⁻¹ := by rw [div_mul_cancel₀ (a ^ 2) had.ne']
        _ = a ^ 2 / ((k : ℚ) + 1) := (div_eq_mul_inv _ _).symm
    exact hmul.symm

/-! ## Section 3: Self-Reinforcing Echo Feedback Amplifies Solo Bias -/

/-- Self-reinforcing echo feedback recurrence: an isolated agent feeds its own biased output
back as training data at reinforcement rate `γ`: `b (t + 1) = b t + γ * b t`. -/
def IsSelfEchoBias (γ : ℚ) (b : ℕ → ℚ) : Prop :=
  ∀ t : ℕ, b (t + 1) = b t + γ * b t

/-- Exact closed-form exponential amplification under self-reinforcing echo feedback. -/
theorem self_echo_bias_closed_form {γ : ℚ} {b : ℕ → ℚ}
    (hb : IsSelfEchoBias γ b) (t : ℕ) :
    b t = (1 + γ) ^ t * b 0 := by
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
  | succ t ih =>
    rw [hb t, ih, pow_succ]
    ring

/-- Exact magnitude law under nonnegative self-reinforcement `γ ≥ 0`. -/
theorem self_echo_abs_bias_closed_form {γ : ℚ} (hγ : 0 ≤ γ) {b : ℕ → ℚ}
    (hb : IsSelfEchoBias γ b) (t : ℕ) :
    |b t| = (1 + γ) ^ t * |b 0| := by
  rw [self_echo_bias_closed_form hb t, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) t)]

/-- Main Theorem (Part 3): Self-reinforcing echo feedback with `γ > 0` strictly amplifies every
nonzero initial bias exponentially: for every `t ≥ 1`, `|b t| = (1 + γ) ^ t * |b 0| > |b 0|`. -/
theorem self_echo_feedback_amplifies_initial_bias {γ : ℚ} (hγ : 0 < γ) {b : ℕ → ℚ}
    (hb : IsSelfEchoBias γ b) (hb0 : b 0 ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    |b t| = (1 + γ) ^ t * |b 0| ∧ |b 0| < |b t| := by
  have habs : |b t| = (1 + γ) ^ t * |b 0| := self_echo_abs_bias_closed_form hγ.le hb t
  have hpos0 : 0 < |b 0| := abs_pos.mpr hb0
  have hbern : 1 + (t : ℚ) * γ ≤ (1 + γ) ^ t := bernoulli_lower_bound hγ.le t
  have htQ : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have htγ : 0 < (t : ℚ) * γ := mul_pos (by linarith) hγ
  have hpow_gt : 1 < (1 + γ) ^ t := by linarith
  have hstrict : |b 0| < (1 + γ) ^ t * |b 0| := by
    have hm := mul_lt_mul_of_pos_right hpow_gt hpos0
    rwa [one_mul] at hm
  exact ⟨habs, by rwa [← habs] at hstrict⟩

/-- Every single iteration of positive self-echo strictly expands a nonzero bias magnitude. -/
theorem self_echo_strict_step_growth {γ : ℚ} (hγ : 0 < γ) {b : ℕ → ℚ}
    (hb : IsSelfEchoBias γ b) (hb0 : b 0 ≠ 0) (t : ℕ) :
    |b t| < |b (t + 1)| := by
  rw [self_echo_abs_bias_closed_form hγ.le hb t,
    self_echo_abs_bias_closed_form hγ.le hb (t + 1), pow_succ]
  have hpos : 0 < (1 + γ) ^ t * |b 0| :=
    mul_pos (pow_pos (by linarith) t) (abs_pos.mpr hb0)
  have hexp : (1 + γ) ^ t * (1 + γ) * |b 0| = ((1 + γ) ^ t * |b 0|) * (1 + γ) := by ring
  rw [hexp]
  have hm := mul_lt_mul_of_pos_left (show (1 : ℚ) < 1 + γ by linarith) hpos
  rwa [mul_one] at hm

/-- Unbounded divergence under self-echo feedback: for any finite bound `M`, there exists a
finite time `T` after which `|b t| > M` permanently for all `t ≥ T`. -/
theorem self_echo_feedback_unbounded_blowup {γ : ℚ} (hγ : 0 < γ) {b : ℕ → ℚ}
    (hb : IsSelfEchoBias γ b) (hb0 : b 0 ≠ 0) (M : ℚ) :
    ∃ T : ℕ, ∀ t ≥ T, M < |b t| := by
  have hpos0 : 0 < |b 0| := abs_pos.mpr hb0
  obtain ⟨T, hT⟩ := pow_eventually_gt (show (1 : ℚ) < 1 + γ by linarith) (M / |b 0|)
  refine ⟨T, fun t ht => ?_⟩
  rw [self_echo_abs_bias_closed_form hγ.le hb t]
  exact (div_lt_iff₀ hpos0).mp (hT t ht)

/-- External corrective feedback recurrence: an open agent reduces its bias by fraction `η`
(`0 < η < 1`) at each step: `b (t + 1) = (1 - η) * b t`. -/
def IsCorrectiveBias (η : ℚ) (b : ℕ → ℚ) : Prop :=
  ∀ t : ℕ, b (t + 1) = (1 - η) * b t

/-- Exact regime bifurcation between isolated self-echo (`γ > 0`) and external corrective
feedback (`0 < η < 1`): self-echo blows up past every finite threshold `M`, while external
correction contracts error below every positive tolerance `ε > 0`. -/
theorem external_correction_contracts_while_self_echo_explodes
    {γ η : ℚ} {b_echo b_corr : ℕ → ℚ}
    (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η < 1)
    (hecho : IsSelfEchoBias γ b_echo) (hcorr : IsCorrectiveBias η b_corr)
    (hb0 : b_echo 0 ≠ 0) :
    (∀ M : ℚ, ∃ T : ℕ, ∀ t ≥ T, M < |b_echo t|) ∧
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, |b_corr t| < ε) := by
  refine ⟨fun M => self_echo_feedback_unbounded_blowup hγ hecho hb0 M, fun ε hε => ?_⟩
  have hα0 : 0 < 1 - η := sub_pos.mpr hη1
  have hα1 : 1 - η < 1 := by linarith [hη0]
  have hclosed : IsDissipativeState (1 - η) (fun _ => 0) b_corr := by
    intro t
    rw [hcorr t, add_zero]
  obtain ⟨T, hT⟩ := closed_system_decays_below_any_epsilon hα0 hα1 hclosed (fun _ => rfl) hε
  exact ⟨T, fun t ht => (hT t ht).1⟩

end DDF.FrontierDiscovery.IsolationOverfittingAndOpenSystemReception
