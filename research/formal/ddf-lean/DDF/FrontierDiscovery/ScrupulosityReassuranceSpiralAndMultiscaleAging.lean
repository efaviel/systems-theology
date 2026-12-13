import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import DDF.Foundations.DiscreteAffineDynamics

/-!
# Scrupulosity Reassurance Spirals, Dementia Diagnostic Overshadowing, and Multiscale Aging

This standalone mathematical module formalizes three coupled clinical and biological
models in exact rational arithmetic (`ℚ`):

1. **Scrupulosity Helper-Induced Reassurance Spiral and Single-Ruling Hysteresis Gate**:
   Models a discrete-time coupled patient-helper compulsion system with compulsion
   baseline `C_t`, helper reassurance intensity `R_t`, immediate distress
   `immediateDistress p C R = C - γ * R` (`γ > 0`), and negative-reinforcement update
   `nextCompulsion p C R = α * C + β * R` (`0 < α < 1`, `β > 0`).
   - **Greedy one-step relief (`greedy_uniquely_minimizes_immediateDistress`)**:
     Issuing `R_max > 0` uniquely minimizes one-step immediate distress over `R ≤ R_max`.
   - **Myopic reassurance steady-state inflation
     (`greedy_reassurance_inflates_compulsion_fixed_point`)**:
     Under constant reassurance `R_t = R_max`, compulsion follows the exact closed form
     `C_t = α ^ t * C_0 + (1 - α ^ t) * (β * R_max / (1 - α))`, stays strictly positive
     for all `t ≥ 1` (and all `t ≥ 0` when `0 < C_0`), inflates strictly monotonically
     whenever `C_0 < β * R_max / (1 - α)`, remains trapped strictly above the fixed
     point whenever `β * R_max / (1 - α) < C_0`, and converges within any `ε > 0` of
     `C_inf = β * R_max / (1 - α) > 0`.
   - **Evidence-gated single-ruling hysteresis Lyapunov convergence
     (`hysteresis_gate_lyapunov_converges_to_zero`,
     `single_ruling_impulse_decays_back_to_zero`,
     `reassurance_distress_reversal_under_strong_reinforcement`)**:
     When no strictly new evidence arrives (`ΔE t ≤ 0`), withholding repeated reassurance
     (`R_t = 0`) yields `C_t = α ^ t * C_0`, scales linear (`C_t`) and quadratic
     (`C_t ^ 2`) Lyapunov energies by exact factors `α ∈ (0, 1)` and `α ^ 2 ∈ (0, 1)`
     at every step (contracting strictly whenever `0 < C_0`), drives `C_t` below any
     `ε > 0` in finitely many steps, and strictly dominates greedy reassurance on
     compulsion baseline for all `t ≥ 1` despite strictly higher step-0 immediate distress.
     Whenever negative reinforcement outpaces one-step relief (`γ * (1 - α) < β`),
     even instantaneous distress eventually strictly reverses in favor of the hysteresis
     gate. A single legitimate evidence-gated ruling at `t = 0` followed by `ΔE t ≤ 0`
     also decays geometrically back to zero.

2. **Bayesian Dementia Diagnostic-Overshadowing Trap and Orthogonal Acute-Channel Rescue**:
   Models a 4-state Bayesian diagnostic space `(D, A) : Bool × Bool` pairing chronic
   dementia prior `P(D) = p_D ∈ (0, 1]` and treatable acute comorbidity prevalence
   `P(A) = p_A ∈ (0, 1)` under two diagnostic architectures:
   - **Single-channel cognitive-decline overshadowing
     (`single_channel_chronic_prior_suppresses_acute_comorbidity_posterior`)**:
     Observing only cognitive decline `O_decline` (with high chronic-only rate
     `P(O_decline | D, ¬A) = q_D > 0` and acute likelihoods bounded by `L_max > 0`)
     forces the exact rational ceiling
     `P(A | O_decline) ≤ (p_A * L_max) / (p_A * L_max + p_D * (1 - p_A) * q_D) < (p_A * L_max) / (p_D * (1 - p_A) * q_D)`.
     Whenever `p_A * L_max < ε * (1 - p_A) * q_D`, the chronic-baseline posterior stays
     strictly below `ε` and an explicit critical prior `p_D_crit ∈ (0, 1)` suppresses the
     full 4-state posterior strictly below `ε` for every `p_D ∈ [p_D_crit, 1]`. Moreover,
     rising `p_D` strictly suppresses `P(A | O_decline)` whenever `q_DA = q_nDA > 0` and
     `q_0 < q_D`.
   - **Orthogonal acute-onset channel rescue
     (`orthogonal_acute_channel_lifts_posterior_above_treatment_threshold`)**:
     Adding an orthogonal acute-onset observation `O_acute` with sensitivity `s_A > 0`
     and chronic-only false-positive rate `f_D > 0` multiplies posterior odds by the
     exact likelihood ratio `s_A / f_D` (on the chronic-dementia cohort `p_D = 1` and on
     the full 4-state model when `f_0 = f_D`), giving the sharp equivalence
     `τ < P(A | D, O_decline, O_acute) ↔ (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) < s_A / f_D`
     and lifting both the chronic-cohort and full 4-state posteriors strictly above any
     clinical treatment threshold `τ ∈ (0, 1)`.

3. **Multiscale Coupled Aging Tradeoffs and WHO Capacity-vs-Scaffolding Separation**:
   - **Antagonistic cross-scale hallmarks refute single-clock scalar readouts
     (`antagonistic_hallmarks_refute_scalar_monotone_aging_clock`,
     `maxFailureRisk_minimax_and_nonmonotone`,
     `no_subsystem1_readout_decides_coupled_viability`)**:
     Under intervention `u` reducing subsystem-1 hazard `d₁(u) = d₁₀ - a₁ * u`
     (`a₁ > 0`) while antagonistically raising subsystem-2 hazard `d₂(u) = d₂₀ + a₂ * u`
     (`a₂ > 0`), `maxFailureRisk` attains a unique global minimax optimum over `ℚ` and
     increases strictly beyond it. Whenever a nonnegative viable intervention exists
     (`max 0 (minViableEffort p) ≤ maxSafeEffort p`), pushing `u` sufficiently far upward
     from the viable baseline `u₀ = max 0 (minViableEffort p)` strictly improves `d₁`
     while driving `d₂` strictly past `τ₂`, destroying organism viability and strictly
     increasing `maxFailureRisk`. Consequently, no strictly monotone (and no strictly
     antitone) scalar readout `g(d₁)` of subsystem 1 alone can soundly predict either
     viability preservation or failure-risk ordering across interventions `u ≥ 0`.
   - **WHO intrinsic capacity versus environmentally scaffolded functional ability
     (`declining_intrinsic_capacity_compatible_with_preserved_functional_ability`,
     `scaffolding_ceiling_sharp_iff`,
     `strict_biological_decline_does_not_entail_functional_loss`)**:
     Along the constructive strictly declining intrinsic-capacity trajectory
     `C_int(t) = c_min + ΔC / (t + 1)` (`c_min > 0`, `ΔC > 0`), bounded finite
     environmental and communal scaffolding `0 ≤ E(t) ≤ E_max` preserves functional
     ability `Phi(C_int t, E t) = C_int t + k_env * E t ≥ Phi_min` for every `t : ℕ`,
     while unscaffolded decline (`E = 0`) eventually drops strictly below `Phi_min`
     whenever `c_min < Phi_min`. Moreover, whenever `c_min < Phi_min`,
     `(Phi_min - c_min) / k_env ≤ B` is necessary and sufficient for a uniform
     scaffolding ceiling `B` to sustain `Phi_min` forever.

## Explicit Scope and Modeling Boundaries

- **Exact rational discrete-time and finite-state scope**: All parameters, probabilities,
  trajectories, hazards, and capacities live in the ordered field `ℚ` over discrete time
  `ℕ` and finite latent state space `Bool × Bool`, avoiding floating-point approximation
  and requiring only the standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
- **Linear negative reinforcement**: Part I models constant retention `0 < α < 1`, linear
  negative reinforcement `β * R_t`, and linear immediate relief `γ * R_t`. When `β = 0`
  (`reassurance_zero_reinforcement_boundary`), the reassurance spiral vanishes identically,
  confirming that positive negative reinforcement `β > 0` is structurally essential.
- **Conditional independence of the orthogonal acute channel**: Part II assumes `O_acute`
  is conditionally independent of `O_decline` given `(D, A)` and has positive separation
  ratio `s_A / f_D`. Correlated error modes shared between `O_decline` and `O_acute`
  would attenuate the effective likelihood ratio below `s_A / f_D`.
- **Linear antagonistic hazard coupling and additive scaffolding**: Part III models
  antagonistic hazard tradeoffs linearly in scalar control effort `u` and environmental
  scaffolding additively via `C_int + k_env * E`. Nonlinear biological saturation,
  stochastic acute shocks, and resource-delivery latency lie outside this exact rational
  abstraction while preserving the structural separations proved here.
-/

namespace DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging

open DDF.Foundations.DiscreteAffineDynamics

private theorem rat_mul_div_mul {x y u v : ℚ} (hy : y ≠ 0) (hv : v ≠ 0) :
    (x * u) / (y * v) = (x / y) * (u / v) := by
  rw [div_eq_iff (mul_ne_zero hy hv)]
  calc
    x * u = ((x / y) * y) * ((u / v) * v) := by
      rw [div_mul_cancel₀ x hy, div_mul_cancel₀ u hv]
    _ = (x / y) * (u / v) * (y * v) := by ring

/-! ## Section 1: Scrupulosity Helper-Induced Reassurance Spiral and Hysteresis Gate -/

/-- Parameters of a coupled discrete-time patient-helper compulsion dynamical system:
- `α ∈ (0, 1)` is the natural baseline urge retention factor per step,
- `β > 0` is the negative-reinforcement compulsion inflation per unit reassurance,
- `γ > 0` is the immediate one-step distress relief per unit reassurance,
- `R_max > 0` is the maximum helper reassurance intensity available per step. -/
structure ReassuranceParams where
  α : ℚ
  β : ℚ
  γ : ℚ
  R_max : ℚ
  α_pos : 0 < α
  α_lt_one : α < 1
  β_pos : 0 < β
  γ_pos : 0 < γ
  R_max_pos : 0 < R_max

/-- Positive steady-state compulsion fixed point `C_inf = β * R_max / (1 - α)` induced by
constant helper reassurance at intensity `R_max`. -/
def ReassuranceParams.fixedPoint (p : ReassuranceParams) : ℚ :=
  p.β * p.R_max / (1 - p.α)

/-- Immediate subjective distress on a step with compulsion baseline `C` and helper
reassurance intensity `R`: `D_immediate(C, R) = C - γ * R`. -/
def immediateDistress (p : ReassuranceParams) (C R : ℚ) : ℚ :=
  C - p.γ * R

/-- One-step compulsion update under negative reinforcement:
`C_{t+1} = α * C_t + β * R_t`. -/
def nextCompulsion (p : ReassuranceParams) (C R : ℚ) : ℚ :=
  p.α * C + p.β * R

/-- Discrete-time compulsion trajectory starting at `C₀` under helper reassurance schedule `R`. -/
def compulsionTraj (p : ReassuranceParams) (C₀ : ℚ) (R : ℕ → ℚ) : ℕ → ℚ
  | 0 => C₀
  | t + 1 => nextCompulsion p (compulsionTraj p C₀ R t) (R t)

/-- Discrete-time immediate distress trajectory starting at `C₀` under helper policy `R`. -/
def distressTraj (p : ReassuranceParams) (C₀ : ℚ) (R : ℕ → ℚ) (t : ℕ) : ℚ :=
  immediateDistress p (compulsionTraj p C₀ R t) (R t)

/-- Greedy one-step distress-minimizing reassurance policy: delivers `R_max` on every step. -/
def greedyPolicy (p : ReassuranceParams) : ℕ → ℚ :=
  fun _ => p.R_max

/-- Evidence-gated single-ruling hysteresis policy: issues reassurance intensity
`rulingIntensity` only when strictly new evidence arrives (`0 < ΔE t`), and issues `0`
whenever no strictly new evidence arrives (`ΔE t ≤ 0`). -/
def hysteresisPolicy (ΔE : ℕ → ℚ) (rulingIntensity : ℚ) : ℕ → ℚ :=
  fun t => if 0 < ΔE t then rulingIntensity else 0

/-- Compulsion trajectory under the greedy constant-reassurance policy. -/
def greedyTraj (p : ReassuranceParams) (C₀ : ℚ) : ℕ → ℚ :=
  compulsionTraj p C₀ (greedyPolicy p)

/-- Compulsion trajectory under the evidence-gated single-ruling hysteresis policy. -/
def hysteresisTraj (p : ReassuranceParams) (C₀ : ℚ) (ΔE : ℕ → ℚ) (rulingIntensity : ℚ) : ℕ → ℚ :=
  compulsionTraj p C₀ (hysteresisPolicy ΔE rulingIntensity)

theorem ReassuranceParams.fixedPoint_pos (p : ReassuranceParams) :
    0 < p.fixedPoint :=
  div_pos (mul_pos p.β_pos p.R_max_pos) (sub_pos.mpr p.α_lt_one)

theorem ReassuranceParams.fixedPoint_mul_one_sub (p : ReassuranceParams) :
    p.fixedPoint * (1 - p.α) = p.β * p.R_max := by
  dsimp only [ReassuranceParams.fixedPoint]
  exact div_mul_cancel₀ (p.β * p.R_max) (sub_pos.mpr p.α_lt_one).ne'

private theorem greedyTraj_eq_affineIter (p : ReassuranceParams) (C₀ : ℚ) (t : ℕ) :
    greedyTraj p C₀ t = affineIter p.α (p.β * p.R_max) C₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change p.α * greedyTraj p C₀ t + p.β * p.R_max =
      p.α * affineIter p.α (p.β * p.R_max) C₀ t + p.β * p.R_max
    rw [ih]

/-- `p.fixedPoint` is an exact fixed point of `nextCompulsion` under `R_max`. -/
theorem nextCompulsion_fixedPoint (p : ReassuranceParams) :
    nextCompulsion p p.fixedPoint p.R_max = p.fixedPoint :=
  affineFixedPoint_step p.α_lt_one.ne (p.β * p.R_max)

/-- Greedy reassurance (`R = R_max`) uniquely minimizes one-step immediate distress over all
admissible reassurance levels `R ≤ R_max`, with strict improvement for every `R < R_max`. -/
theorem greedy_uniquely_minimizes_immediateDistress (p : ReassuranceParams) (C : ℚ) :
    (∀ R : ℚ, R ≤ p.R_max → immediateDistress p C p.R_max ≤ immediateDistress p C R) ∧
    (∀ R : ℚ, R < p.R_max → immediateDistress p C p.R_max < immediateDistress p C R) := by
  constructor
  · intro R hR
    dsimp only [immediateDistress]
    have hdiff : (C - p.γ * R) - (C - p.γ * p.R_max) = p.γ * (p.R_max - R) := by ring
    have hnn : 0 ≤ p.γ * (p.R_max - R) := mul_nonneg p.γ_pos.le (sub_nonneg.mpr hR)
    linarith
  · intro R hR
    dsimp only [immediateDistress]
    have hdiff : (C - p.γ * R) - (C - p.γ * p.R_max) = p.γ * (p.R_max - R) := by ring
    have hpos : 0 < p.γ * (p.R_max - R) := mul_pos p.γ_pos (sub_pos.mpr hR)
    linarith

theorem hysteresisPolicy_eq_zero_of_no_new_evidence
    {ΔE : ℕ → ℚ} {r : ℚ} {t : ℕ} (h : ΔE t ≤ 0) :
    hysteresisPolicy ΔE r t = 0 := by
  dsimp only [hysteresisPolicy]
  exact ite_eq_right (not_lt.mpr h)

theorem hysteresisPolicy_eq_ruling_of_new_evidence
    {ΔE : ℕ → ℚ} {r : ℚ} {t : ℕ} (h : 0 < ΔE t) :
    hysteresisPolicy ΔE r t = r := by
  dsimp only [hysteresisPolicy]
  exact ite_eq_left h

/-- Exact closed form of the greedy constant-reassurance compulsion trajectory:
`C_t = α ^ t * C₀ + (1 - α ^ t) * (β * R_max / (1 - α))`. -/
theorem greedyTraj_closed_form (p : ReassuranceParams) (C₀ : ℚ) :
    ∀ t : ℕ, greedyTraj p C₀ t = p.α ^ t * C₀ + (1 - p.α ^ t) * p.fixedPoint := by
  intro t
  rw [greedyTraj_eq_affineIter, affineIter_closed_form p.α_lt_one.ne (p.β * p.R_max) C₀ t]
  dsimp only [affineFixedPoint, ReassuranceParams.fixedPoint]
  ring

/-- Exact geometric displacement from the steady-state fixed point under greedy reassurance. -/
theorem greedyTraj_sub_fixedPoint (p : ReassuranceParams) (C₀ : ℚ) (t : ℕ) :
    greedyTraj p C₀ t - p.fixedPoint = p.α ^ t * (C₀ - p.fixedPoint) := by
  rw [greedyTraj_eq_affineIter]
  exact affineIter_sub_fixedPoint p.α_lt_one.ne (p.β * p.R_max) C₀ t

/-- Exact one-step increment of the greedy reassurance compulsion trajectory. -/
theorem greedyTraj_step_diff (p : ReassuranceParams) (C₀ : ℚ) (t : ℕ) :
    greedyTraj p C₀ (t + 1) - greedyTraj p C₀ t =
      p.α ^ t * (1 - p.α) * (p.fixedPoint - C₀) := by
  rw [greedyTraj_closed_form, greedyTraj_closed_form, pow_succ p.α t]
  ring

/-- **Part I, Main Theorem 1 (Myopic Reassurance Strict Steady-State Inflation)**:
Under constant greedy reassurance `R_t = R_max > 0` from any initial urge `0 ≤ C₀`:
1. The steady-state fixed point `C_inf = β * R_max / (1 - α)` is strictly positive.
2. The compulsion baseline obeys the exact closed form
   `C_t = α ^ t * C₀ + (1 - α ^ t) * C_inf` for all `t : ℕ`.
3. Compulsion stays strictly positive forever (`0 < C_t` for all `t ≥ 1`, and for all `t ≥ 0`
   whenever `0 < C₀`).
4. Whenever `C₀ < C_inf`, compulsion inflates strictly monotonically (`C_t < C_{t+1}` and
   `C_t < C_inf` for all `t : ℕ`, hence `C_t < C_{t+1} < C_inf`) at every step.
5. At `C₀ = C_inf`, compulsion remains identically at `C_inf`.
6. Whenever `C_inf < C₀`, compulsion decreases strictly monotonically yet stays strictly
   trapped above `C_inf > 0` at every step.
7. For every `ε > 0`, there exists a finite time `T` after which `|C_t - C_inf| < ε`. -/
theorem greedy_reassurance_inflates_compulsion_fixed_point
    (p : ReassuranceParams) {C₀ : ℚ} (hC₀ : 0 ≤ C₀) :
    0 < p.fixedPoint ∧
    (∀ t : ℕ, greedyTraj p C₀ t = p.α ^ t * C₀ + (1 - p.α ^ t) * p.fixedPoint) ∧
    (∀ t : ℕ, 1 ≤ t → 0 < greedyTraj p C₀ t) ∧
    (0 < C₀ → ∀ t : ℕ, 0 < greedyTraj p C₀ t) ∧
    (C₀ < p.fixedPoint → ∀ t : ℕ,
      greedyTraj p C₀ t < greedyTraj p C₀ (t + 1) ∧ greedyTraj p C₀ t < p.fixedPoint) ∧
    (C₀ = p.fixedPoint → ∀ t : ℕ, greedyTraj p C₀ t = p.fixedPoint) ∧
    (p.fixedPoint < C₀ → ∀ t : ℕ,
      p.fixedPoint < greedyTraj p C₀ (t + 1) ∧ greedyTraj p C₀ (t + 1) < greedyTraj p C₀ t) ∧
    (∀ ε : ℚ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → |greedyTraj p C₀ t - p.fixedPoint| < ε) := by
  refine ⟨p.fixedPoint_pos, greedyTraj_closed_form p C₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [greedyTraj_closed_form]
    have h1 : 0 ≤ p.α ^ t * C₀ := mul_nonneg (pow_nonneg p.α_pos.le t) hC₀
    have h2 : 0 < (1 - p.α ^ t) * p.fixedPoint :=
      mul_pos (sub_pos.mpr (pow_lt_one_of_pos_of_lt_one p.α_pos p.α_lt_one ht)) p.fixedPoint_pos
    linarith
  · intro hC₀pos t
    rw [greedyTraj_closed_form]
    have h1 : 0 < p.α ^ t * C₀ := mul_pos (pow_pos p.α_pos t) hC₀pos
    have h2 : 0 ≤ (1 - p.α ^ t) * p.fixedPoint :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one_of_nonneg_of_le_one p.α_pos.le p.α_lt_one.le t))
        p.fixedPoint_pos.le
    linarith
  · intro hlt t
    have hstep := greedyTraj_step_diff p C₀ t
    have hsub := greedyTraj_sub_fixedPoint p C₀ t
    have hpos1 : 0 < p.α ^ t * (1 - p.α) * (p.fixedPoint - C₀) :=
      mul_pos (mul_pos (pow_pos p.α_pos t) (sub_pos.mpr p.α_lt_one)) (sub_pos.mpr hlt)
    have hpos2 : 0 < p.α ^ t * (p.fixedPoint - C₀) :=
      mul_pos (pow_pos p.α_pos t) (sub_pos.mpr hlt)
    have hneg : p.α ^ t * (C₀ - p.fixedPoint) = -(p.α ^ t * (p.fixedPoint - C₀)) := by ring
    exact ⟨by linarith, by linarith⟩
  · intro hEq t
    rw [greedyTraj_closed_form, hEq]
    ring
  · intro hgt t
    have hstep := greedyTraj_step_diff p C₀ t
    have hsub := greedyTraj_sub_fixedPoint p C₀ (t + 1)
    have hpos1 : 0 < p.α ^ (t + 1) * (C₀ - p.fixedPoint) :=
      mul_pos (pow_pos p.α_pos (t + 1)) (sub_pos.mpr hgt)
    have hpos2 : 0 < p.α ^ t * (1 - p.α) * (C₀ - p.fixedPoint) :=
      mul_pos (mul_pos (pow_pos p.α_pos t) (sub_pos.mpr p.α_lt_one)) (sub_pos.mpr hgt)
    have hneg : p.α ^ t * (1 - p.α) * (p.fixedPoint - C₀) =
        -(p.α ^ t * (1 - p.α) * (C₀ - p.fixedPoint)) := by ring
    exact ⟨by linarith, by linarith⟩
  · intro ε hε
    obtain ⟨T, hT⟩ := affineIter_contraction_hits_ball (b := p.β * p.R_max) (x₀ := C₀)
      p.α_pos.le p.α_lt_one hε
    refine ⟨T, fun t ht => ?_⟩
    rw [greedyTraj_eq_affineIter]
    exact hT t ht

/-- Exact geometric closed form under the evidence-gated single-ruling hysteresis policy
whenever no strictly new evidence arrives (`∀ t, ΔE t ≤ 0`). -/
theorem hysteresisTraj_closed_form_of_no_new_evidence
    (p : ReassuranceParams) (C₀ : ℚ) {ΔE : ℕ → ℚ} (r : ℚ)
    (hno : ∀ t : ℕ, ΔE t ≤ 0) :
    ∀ t : ℕ, hysteresisTraj p C₀ ΔE r t = p.α ^ t * C₀ := by
  intro t
  induction t with
  | zero =>
    change C₀ = p.α ^ 0 * C₀
    rw [pow_zero, one_mul]
  | succ t ih =>
    change nextCompulsion p (hysteresisTraj p C₀ ΔE r t) (hysteresisPolicy ΔE r t) =
      p.α ^ (t + 1) * C₀
    dsimp only [nextCompulsion]
    rw [ih, hysteresisPolicy_eq_zero_of_no_new_evidence (hno t), pow_succ p.α t]
    ring

/-- **Part I, Main Theorem 2 (Single-Ruling Hysteresis Lyapunov Convergence)**:
Under the evidence-gated single-ruling policy (`R_t = 0` whenever no strictly new evidence
arrives, `∀ t, ΔE t ≤ 0`) from any initial urge `0 ≤ C₀`:
1. Compulsion follows the exact geometric decay `C_t = α ^ t * C₀`.
2. Both linear (`C_t`) and quadratic (`C_t ^ 2`) Lyapunov energies scale by exact
   contraction factors `α ∈ (0, 1)` and `α ^ 2 ∈ (0, 1)` on every step (contracting
   strictly whenever `0 < C₀`).
3. Whenever `0 < C₀`, `C_t` stays strictly positive and decreases strictly monotonically
   (`C_{t+1} < C_t`) at every step.
4. For every `ε > 0`, `C_t` falls strictly below `ε` in finitely many steps (`∃ T, ∀ t ≥ T,
   0 ≤ C_t ∧ C_t < ε`).
5. On every step `t ≥ 1`, the hysteresis policy strictly dominates greedy reassurance on
   compulsion baseline by the exact growing margin `(1 - α ^ t) * C_inf > 0`.
6. This long-run dominance holds despite strictly higher step-0 immediate distress under
   the hysteresis policy (exact step-0 transient distress cost `γ * R_max > 0`). -/
theorem hysteresis_gate_lyapunov_converges_to_zero
    (p : ReassuranceParams) {C₀ : ℚ} (hC₀ : 0 ≤ C₀)
    {ΔE : ℕ → ℚ} (r : ℚ) (hno : ∀ t : ℕ, ΔE t ≤ 0) :
    (∀ t : ℕ, hysteresisTraj p C₀ ΔE r t = p.α ^ t * C₀) ∧
    (∀ t : ℕ, hysteresisTraj p C₀ ΔE r (t + 1) = p.α * hysteresisTraj p C₀ ΔE r t ∧
      (hysteresisTraj p C₀ ΔE r (t + 1)) ^ 2 = p.α ^ 2 * (hysteresisTraj p C₀ ΔE r t) ^ 2) ∧
    (0 < C₀ → ∀ t : ℕ, 0 < hysteresisTraj p C₀ ΔE r t ∧
      hysteresisTraj p C₀ ΔE r (t + 1) < hysteresisTraj p C₀ ΔE r t) ∧
    (∀ ε : ℚ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      0 ≤ hysteresisTraj p C₀ ΔE r t ∧ hysteresisTraj p C₀ ΔE r t < ε) ∧
    (∀ t : ℕ, 1 ≤ t →
      greedyTraj p C₀ t - hysteresisTraj p C₀ ΔE r t = (1 - p.α ^ t) * p.fixedPoint ∧
      hysteresisTraj p C₀ ΔE r t < greedyTraj p C₀ t) ∧
    (distressTraj p C₀ (greedyPolicy p) 0 < distressTraj p C₀ (hysteresisPolicy ΔE r) 0 ∧
      distressTraj p C₀ (hysteresisPolicy ΔE r) 0 - distressTraj p C₀ (greedyPolicy p) 0 =
        p.γ * p.R_max) := by
  have hclosed := hysteresisTraj_closed_form_of_no_new_evidence p C₀ r hno
  refine ⟨hclosed, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hclosed t, hclosed (t + 1), pow_succ p.α t]
    constructor <;> ring
  · intro hC₀pos t
    rw [hclosed t, hclosed (t + 1), pow_succ p.α t]
    have hpos : 0 < p.α ^ t * C₀ := mul_pos (pow_pos p.α_pos t) hC₀pos
    have hdiff : p.α ^ t * C₀ - p.α ^ t * p.α * C₀ = p.α ^ t * C₀ * (1 - p.α) := by ring
    have hdrop : 0 < p.α ^ t * C₀ * (1 - p.α) := mul_pos hpos (sub_pos.mpr p.α_lt_one)
    exact ⟨hpos, by linarith⟩
  · intro ε hε
    obtain ⟨T, hT⟩ := geom_envelope_eventually_lt
      (u := hysteresisTraj p C₀ ΔE r) p.α_pos.le p.α_lt_one hC₀
      (fun t => le_of_eq (by rw [hclosed t]; exact mul_comm (p.α ^ t) C₀)) hε
    exact ⟨T, fun t ht =>
      ⟨by rw [hclosed t]; exact mul_nonneg (pow_nonneg p.α_pos.le t) hC₀, hT t ht⟩⟩
  · intro t ht
    rw [greedyTraj_closed_form, hclosed t]
    have hgap : (p.α ^ t * C₀ + (1 - p.α ^ t) * p.fixedPoint) - p.α ^ t * C₀ =
        (1 - p.α ^ t) * p.fixedPoint := by ring
    have hpos : 0 < (1 - p.α ^ t) * p.fixedPoint :=
      mul_pos (sub_pos.mpr (pow_lt_one_of_pos_of_lt_one p.α_pos p.α_lt_one ht)) p.fixedPoint_pos
    exact ⟨hgap, by linarith⟩
  · change C₀ - p.γ * p.R_max < C₀ - p.γ * hysteresisPolicy ΔE r 0 ∧
      (C₀ - p.γ * hysteresisPolicy ΔE r 0) - (C₀ - p.γ * p.R_max) = p.γ * p.R_max
    rw [hysteresisPolicy_eq_zero_of_no_new_evidence (hno 0)]
    have hrelief : 0 < p.γ * p.R_max := mul_pos p.γ_pos p.R_max_pos
    exact ⟨by linarith, by ring⟩

/-- **Long-Run Immediate Distress Reversal**:
Whenever steady-state reinforcement exceeds immediate one-step relief (`γ * (1 - α) < β`,
equivalently `γ * R_max < C_inf`), even instantaneous distress strictly reverses after a
finite horizon: the hysteresis policy eventually achieves strictly lower immediate distress
than constant greedy reassurance, independent of the initial urge `C₀`. -/
theorem reassurance_distress_reversal_under_strong_reinforcement
    (p : ReassuranceParams) (C₀ : ℚ) {ΔE : ℕ → ℚ} (r : ℚ)
    (hno : ∀ t : ℕ, ΔE t ≤ 0) (hstrong : p.γ * (1 - p.α) < p.β) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      distressTraj p C₀ (hysteresisPolicy ΔE r) t < distressTraj p C₀ (greedyPolicy p) t := by
  have h1mα : 0 < 1 - p.α := sub_pos.mpr p.α_lt_one
  have hgapEq : p.fixedPoint - p.γ * p.R_max =
      (p.β - p.γ * (1 - p.α)) * p.R_max / (1 - p.α) := by
    rw [eq_div_iff h1mα.ne']
    have hmul := p.fixedPoint_mul_one_sub
    have hexp : (p.fixedPoint - p.γ * p.R_max) * (1 - p.α) =
        p.fixedPoint * (1 - p.α) - p.γ * p.R_max * (1 - p.α) := by ring
    linarith [show p.β * p.R_max - p.γ * p.R_max * (1 - p.α) =
        (p.β - p.γ * (1 - p.α)) * p.R_max by ring]
  have hgapPos : 0 < p.fixedPoint - p.γ * p.R_max := by
    rw [hgapEq]
    exact div_pos (mul_pos (sub_pos.mpr hstrong) p.R_max_pos) h1mα
  obtain ⟨T, hT⟩ := pow_eventually_lt p.α_pos.le p.α_lt_one (div_pos hgapPos p.fixedPoint_pos)
  refine ⟨T, fun t ht => ?_⟩
  have hαlt : p.α ^ t * p.fixedPoint < p.fixedPoint - p.γ * p.R_max := by
    have hm := mul_lt_mul_of_pos_right (hT t ht) p.fixedPoint_pos
    rwa [div_mul_cancel₀ (p.fixedPoint - p.γ * p.R_max) p.fixedPoint_pos.ne'] at hm
  have hclosed := hysteresisTraj_closed_form_of_no_new_evidence p C₀ r hno t
  have hgreedy := greedyTraj_closed_form p C₀ t
  change immediateDistress p (hysteresisTraj p C₀ ΔE r t) (hysteresisPolicy ΔE r t) <
    immediateDistress p (greedyTraj p C₀ t) p.R_max
  dsimp only [immediateDistress]
  rw [hysteresisPolicy_eq_zero_of_no_new_evidence (hno t), hclosed, hgreedy]
  have hdiff :
      (p.α ^ t * C₀ + (1 - p.α ^ t) * p.fixedPoint - p.γ * p.R_max) -
        (p.α ^ t * C₀ - p.γ * 0) =
      (p.fixedPoint - p.γ * p.R_max) - p.α ^ t * p.fixedPoint := by ring
  linarith

/-- **Single Evidence-Gated Ruling Impulse Stability**:
If strictly new evidence arrives once at `t = 0` (`0 < ΔE 0`, triggering a single ruling
of intensity `r ≥ 0`) and no new evidence arrives thereafter (`∀ t ≥ 1, ΔE t ≤ 0`), the
hysteresis gate still prevents a spiral: for all `k : ℕ`,
`C_{k+1} = α ^ k * (α * C₀ + β * r)` decays geometrically below every `ε > 0`. -/
theorem single_ruling_impulse_decays_back_to_zero
    (p : ReassuranceParams) {C₀ r : ℚ} (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r)
    {ΔE : ℕ → ℚ} (h0 : 0 < ΔE 0) (hrest : ∀ t : ℕ, 1 ≤ t → ΔE t ≤ 0) :
    (∀ k : ℕ, hysteresisTraj p C₀ ΔE r (k + 1) = p.α ^ k * (p.α * C₀ + p.β * r)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → hysteresisTraj p C₀ ΔE r t < ε) := by
  have hform : ∀ k : ℕ, hysteresisTraj p C₀ ΔE r (k + 1) = p.α ^ k * (p.α * C₀ + p.β * r) := by
    intro k
    induction k with
    | zero =>
      change nextCompulsion p C₀ (hysteresisPolicy ΔE r 0) = p.α ^ 0 * (p.α * C₀ + p.β * r)
      dsimp only [nextCompulsion]
      rw [hysteresisPolicy_eq_ruling_of_new_evidence h0, pow_zero]
      ring
    | succ k ih =>
      change nextCompulsion p (hysteresisTraj p C₀ ΔE r (k + 1)) (hysteresisPolicy ΔE r (k + 1)) =
        p.α ^ (k + 1) * (p.α * C₀ + p.β * r)
      dsimp only [nextCompulsion]
      rw [ih, hysteresisPolicy_eq_zero_of_no_new_evidence (hrest (k + 1) (by omega)), pow_succ p.α k]
      ring
  refine ⟨hform, fun ε hε => ?_⟩
  let C₁ : ℚ := p.α * C₀ + p.β * r
  have hC₁nn : 0 ≤ C₁ :=
    add_nonneg (mul_nonneg p.α_pos.le hC₀) (mul_nonneg p.β_pos.le hr)
  obtain ⟨N, hN⟩ := geom_envelope_eventually_lt
    (u := fun k => hysteresisTraj p C₀ ΔE r (k + 1)) p.α_pos.le p.α_lt_one hC₁nn
    (fun k => le_of_eq (by rw [hform k]; exact mul_comm (p.α ^ k) (p.α * C₀ + p.β * r))) hε
  refine ⟨N + 1, fun t ht => ?_⟩
  have hsplit : t = (t - 1) + 1 := by omega
  rw [hsplit]
  exact hN (t - 1) (by omega)

/-- Zero-reinforcement (`β = 0`) compulsion trajectory under constant reassurance `R_max`. -/
def zeroReinforcementTraj (α R_max C₀ : ℚ) : ℕ → ℚ
  | 0 => C₀
  | t + 1 => α * zeroReinforcementTraj α R_max C₀ t + 0 * R_max

/-- Boundary sharpness (`β = 0`): without negative reinforcement, repeated reassurance
`R_t = R_max` follows the exact same geometric trajectory `α ^ t * C₀` as zero reassurance
while strictly lowering immediate distress (`C_t - γ * R_max < C_t`) on every step,
confirming that `β > 0` is strictly necessary for the reassurance spiral. -/
theorem reassurance_zero_reinforcement_boundary
    {α γ R_max C₀ : ℚ} (hγ : 0 < γ) (hR : 0 < R_max) :
    (∀ t : ℕ, zeroReinforcementTraj α R_max C₀ t = α ^ t * C₀) ∧
    (∀ t : ℕ, zeroReinforcementTraj α R_max C₀ t - γ * R_max <
      zeroReinforcementTraj α R_max C₀ t) := by
  have hform : ∀ t : ℕ, zeroReinforcementTraj α R_max C₀ t = α ^ t * C₀ := by
    intro t
    induction t with
    | zero =>
      change C₀ = α ^ 0 * C₀
      rw [pow_zero, one_mul]
    | succ t ih =>
      change α * zeroReinforcementTraj α R_max C₀ t + 0 * R_max = α ^ (t + 1) * C₀
      rw [ih, pow_succ α t]
      ring
  refine ⟨hform, fun t => ?_⟩
  have hpos : 0 < γ * R_max := mul_pos hγ hR
  linarith

/-! ## Section 2: Bayesian Dementia Diagnostic-Overshadowing Trap and Acute-Channel Rescue -/

/-- Explicit 4-state prior probability mass function on `(D, A) : Bool × Bool`, where
`D` represents chronic dementia baseline (`P(D = true) = p_D`) and `A` represents a
treatable acute comorbidity (`P(A = true) = p_A`). -/
def diagPriorPMF (p_D p_A : ℚ) : Bool × Bool → ℚ
  | (true, true) => p_D * p_A
  | (true, false) => p_D * (1 - p_A)
  | (false, true) => (1 - p_D) * p_A
  | (false, false) => (1 - p_D) * (1 - p_A)

/-- Total probability mass of a 4-state distribution on `Bool × Bool`. -/
def diagTotalMass (pmf : Bool × Bool → ℚ) : ℚ :=
  pmf (true, true) + pmf (true, false) + pmf (false, true) + pmf (false, false)

/-- `diagPriorPMF p_D p_A` is a valid probability distribution on `Bool × Bool` with exact
marginals `P(D = true) = p_D` and `P(A = true) = p_A` whenever `p_D, p_A ∈ [0, 1]`. -/
theorem diagPriorPMF_is_prob
    {p_D p_A : ℚ} (hpD0 : 0 ≤ p_D) (hpD1 : p_D ≤ 1) (hpA0 : 0 ≤ p_A) (hpA1 : p_A ≤ 1) :
    (∀ s : Bool × Bool, 0 ≤ diagPriorPMF p_D p_A s) ∧
    diagTotalMass (diagPriorPMF p_D p_A) = 1 ∧
    diagPriorPMF p_D p_A (true, true) + diagPriorPMF p_D p_A (true, false) = p_D ∧
    diagPriorPMF p_D p_A (true, true) + diagPriorPMF p_D p_A (false, true) = p_A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨d, a⟩
    cases d with
    | false =>
      cases a with
      | false =>
        simp only [diagPriorPMF]
        exact mul_nonneg (sub_nonneg.mpr hpD1) (sub_nonneg.mpr hpA1)
      | true =>
        simp only [diagPriorPMF]
        exact mul_nonneg (sub_nonneg.mpr hpD1) hpA0
    | true =>
      cases a with
      | false =>
        simp only [diagPriorPMF]
        exact mul_nonneg hpD0 (sub_nonneg.mpr hpA1)
      | true =>
        simp only [diagPriorPMF]
        exact mul_nonneg hpD0 hpA0
  · simp only [diagTotalMass, diagPriorPMF]
    ring
  · simp only [diagPriorPMF]
    ring
  · simp only [diagPriorPMF]
    ring

/-- Joint probability mass `P(A = true ∧ O_decline)` under the single-channel decline model. -/
def declineTrueMass (p_D p_A q_DA q_nDA : ℚ) : ℚ :=
  diagPriorPMF p_D p_A (true, true) * q_DA + diagPriorPMF p_D p_A (false, true) * q_nDA

/-- Joint probability mass `P(A = false ∧ O_decline)` under the single-channel decline model. -/
def declineFalseMass (p_D p_A q_D q_0 : ℚ) : ℚ :=
  diagPriorPMF p_D p_A (true, false) * q_D + diagPriorPMF p_D p_A (false, false) * q_0

/-- Exact Bayesian posterior `P(A = true | O_decline)` under the single-channel model. -/
def singleChannelPosterior (p_D p_A q_DA q_nDA q_D q_0 : ℚ) : ℚ :=
  declineTrueMass p_D p_A q_DA q_nDA /
    (declineTrueMass p_D p_A q_DA q_nDA + declineFalseMass p_D p_A q_D q_0)

/-- Confirmed chronic-dementia baseline (`p_D = 1`) single-channel posterior
`P(A = true | D, O_decline)`. -/
def chronicCohortSinglePosterior (p_A q_A q_D : ℚ) : ℚ :=
  (p_A * q_A) / (p_A * q_A + (1 - p_A) * q_D)

/-- Joint probability mass `P(A = true ∧ O_decline ∧ O_acute)` adding an orthogonal
acute-onset channel with sensitivity `P(O_acute | A = true) = s_A`. -/
def twoChannelTrueMass (p_D p_A q_DA q_nDA s_A : ℚ) : ℚ :=
  diagPriorPMF p_D p_A (true, true) * q_DA * s_A +
    diagPriorPMF p_D p_A (false, true) * q_nDA * s_A

/-- Joint probability mass `P(A = false ∧ O_decline ∧ O_acute)` adding an orthogonal
acute-onset channel with false-positive rates `f_D = P(O_acute | D, ¬A)` and
`f_0 = P(O_acute | ¬D, ¬A)`. -/
def twoChannelFalseMass (p_D p_A q_D q_0 f_D f_0 : ℚ) : ℚ :=
  diagPriorPMF p_D p_A (true, false) * q_D * f_D +
    diagPriorPMF p_D p_A (false, false) * q_0 * f_0

/-- Exact Bayesian posterior `P(A = true | O_decline, O_acute)` under the two-channel model. -/
def twoChannelPosterior (p_D p_A q_DA q_nDA q_D q_0 s_A f_D f_0 : ℚ) : ℚ :=
  twoChannelTrueMass p_D p_A q_DA q_nDA s_A /
    (twoChannelTrueMass p_D p_A q_DA q_nDA s_A + twoChannelFalseMass p_D p_A q_D q_0 f_D f_0)

/-- Confirmed chronic-dementia baseline (`p_D = 1`) two-channel posterior
`P(A = true | D, O_decline, O_acute)`. -/
def chronicCohortTwoPosterior (p_A q_A q_D s_A f_D : ℚ) : ℚ :=
  (p_A * q_A * s_A) / (p_A * q_A * s_A + (1 - p_A) * q_D * f_D)

/-- Odds transformation `Odds(p) = p / (1 - p)`. -/
def probOdds (p : ℚ) : ℚ :=
  p / (1 - p)

/-- Exact odds identity for a ratio `a / (a + b)` with positive denominator `a + b` and
positive complement mass `b`. -/
theorem probOdds_ratio {a b : ℚ} (hb : 0 < b) (hab : 0 < a + b) :
    probOdds (a / (a + b)) = a / b := by
  dsimp only [probOdds]
  have h1 : 1 - a / (a + b) = b / (a + b) := by
    rw [eq_div_iff hab.ne']
    calc
      (1 - a / (a + b)) * (a + b) = (a + b) - (a / (a + b)) * (a + b) := by ring
      _ = (a + b) - a := by rw [div_mul_cancel₀ a hab.ne']
      _ = b := by ring
  rw [h1, div_eq_iff (div_pos hb hab).ne', div_eq_iff hab.ne']
  calc
    a = (a / b) * b := (div_mul_cancel₀ a hb.ne').symm
    _ = (a / b) * ((b / (a + b)) * (a + b)) := by rw [div_mul_cancel₀ b hab.ne']
    _ = a / b * (b / (a + b)) * (a + b) := by ring

/-- At `p_D = 1`, `singleChannelPosterior` reduces identically to `chronicCohortSinglePosterior`. -/
theorem singleChannelPosterior_at_one (p_A q_DA q_nDA q_D q_0 : ℚ) :
    singleChannelPosterior 1 p_A q_DA q_nDA q_D q_0 =
      chronicCohortSinglePosterior p_A q_DA q_D := by
  simp only [singleChannelPosterior, declineTrueMass, declineFalseMass, diagPriorPMF,
    chronicCohortSinglePosterior]
  have h1 : 1 * p_A * q_DA + (1 - 1) * p_A * q_nDA = p_A * q_DA := by ring
  have h2 : 1 * (1 - p_A) * q_D + (1 - 1) * (1 - p_A) * q_0 = (1 - p_A) * q_D := by ring
  rw [h1, h2]

/-- At `p_D = 1`, `twoChannelPosterior` reduces identically to `chronicCohortTwoPosterior`. -/
theorem twoChannelPosterior_at_one (p_A q_DA q_nDA q_D q_0 s_A f_D f_0 : ℚ) :
    twoChannelPosterior 1 p_A q_DA q_nDA q_D q_0 s_A f_D f_0 =
      chronicCohortTwoPosterior p_A q_DA q_D s_A f_D := by
  simp only [twoChannelPosterior, twoChannelTrueMass, twoChannelFalseMass, diagPriorPMF,
    chronicCohortTwoPosterior]
  have h1 : 1 * p_A * q_DA * s_A + (1 - 1) * p_A * q_nDA * s_A = p_A * q_DA * s_A := by ring
  have h2 : 1 * (1 - p_A) * q_D * f_D + (1 - 1) * (1 - p_A) * q_0 * f_0 =
      (1 - p_A) * q_D * f_D := by ring
  rw [h1, h2]

/-- **Part II, Main Theorem 1 (Diagnostic Overshadowing Suppression)**:
Under single-channel observation of cognitive decline `O_decline` alone, with acute
likelihoods bounded by `L_max > 0` (`0 ≤ q_DA, q_nDA ≤ L_max`), high chronic-baseline
decline likelihood `q_D > 0`, and non-negative healthy-baseline decline `0 ≤ q_0`:
1. For every chronic prior `p_D ∈ (0, 1]`, the exact posterior satisfies the closed-form
   rational upper bounds
   `P(A | O_decline) ≤ (p_A * L_max) / (p_A * L_max + p_D * (1 - p_A) * q_D) < (p_A * L_max) / (p_D * (1 - p_A) * q_D)`.
2. Whenever `p_A * L_max < ε * (1 - p_A) * q_D`, the chronic-baseline posterior stays
   strictly below `ε` AND there exists an explicit threshold `p_D_crit ∈ (0, 1)` such that
   every chronic prior `p_D ∈ [p_D_crit, 1]` drives `P(A | O_decline) < ε`.
3. For every fixed chronic prior `p_D ∈ (0, 1]` and target `ε > 0`, there exists an explicit
   prevalence cutoff `p_A_crit ∈ (0, 1)` such that every `0 < p_A' < p_A_crit` satisfies
   `P(A | O_decline) < ε`.
4. Whenever acute decline sensitivity does not depend on dementia (`q_DA = q_nDA > 0`) and
   chronic dementia raises decline rates above healthy baseline (`q_0 < q_D`), increasing
   the chronic prior `p_D₁ < p_D₂ ≤ 1` strictly suppresses `P(A | O_decline)`. -/
theorem single_channel_chronic_prior_suppresses_acute_comorbidity_posterior
    {p_A q_DA q_nDA q_D q_0 L_max ε : ℚ}
    (hpA0 : 0 < p_A) (hpA1 : p_A < 1)
    (hqDA0 : 0 ≤ q_DA) (hqDA_le : q_DA ≤ L_max)
    (hqnDA0 : 0 ≤ q_nDA) (hqnDA_le : q_nDA ≤ L_max)
    (hL_pos : 0 < L_max) (hqD_pos : 0 < q_D) (hq0_nn : 0 ≤ q_0)
    (hε : 0 < ε) :
    (∀ p_D : ℚ, 0 < p_D → p_D ≤ 1 →
      singleChannelPosterior p_D p_A q_DA q_nDA q_D q_0 ≤
        (p_A * L_max) / (p_A * L_max + p_D * (1 - p_A) * q_D) ∧
      singleChannelPosterior p_D p_A q_DA q_nDA q_D q_0 <
        (p_A * L_max) / (p_D * (1 - p_A) * q_D)) ∧
    (p_A * L_max < ε * (1 - p_A) * q_D →
      chronicCohortSinglePosterior p_A q_DA q_D < ε ∧
      ∃ p_D_crit : ℚ, 0 < p_D_crit ∧ p_D_crit < 1 ∧
        ∀ p_D : ℚ, p_D_crit ≤ p_D → p_D ≤ 1 →
          singleChannelPosterior p_D p_A q_DA q_nDA q_D q_0 < ε) ∧
    (∀ p_D : ℚ, 0 < p_D → p_D ≤ 1 →
      ∃ p_A_crit : ℚ, 0 < p_A_crit ∧ p_A_crit < 1 ∧
        ∀ p_A' : ℚ, 0 < p_A' → p_A' < p_A_crit →
          singleChannelPosterior p_D p_A' q_DA q_nDA q_D q_0 < ε) ∧
    (q_DA = q_nDA → 0 < q_DA → q_0 < q_D →
      ∀ p_D₁ p_D₂ : ℚ, 0 < p_D₁ → p_D₁ < p_D₂ → p_D₂ ≤ 1 →
        singleChannelPosterior p_D₂ p_A q_DA q_nDA q_D q_0 <
          singleChannelPosterior p_D₁ p_A q_DA q_nDA q_D q_0) := by
  have hboundGen : ∀ (p_D p_A' : ℚ), 0 < p_D → p_D ≤ 1 → 0 < p_A' → p_A' < 1 →
      singleChannelPosterior p_D p_A' q_DA q_nDA q_D q_0 ≤
        (p_A' * L_max) / (p_A' * L_max + p_D * (1 - p_A') * q_D) ∧
      singleChannelPosterior p_D p_A' q_DA q_nDA q_D q_0 <
        (p_A' * L_max) / (p_D * (1 - p_A') * q_D) := by
    intro p_D p_A' hpD0 hpD1 hpA'0 hpA'1
    have h1mpD : 0 ≤ 1 - p_D := sub_nonneg.mpr hpD1
    have h1mpA' : 0 < 1 - p_A' := sub_pos.mpr hpA'1
    have hnum_nn : 0 ≤ declineTrueMass p_D p_A' q_DA q_nDA := by
      simp only [declineTrueMass, diagPriorPMF]
      exact add_nonneg
        (mul_nonneg (mul_nonneg hpD0.le hpA'0.le) hqDA0)
        (mul_nonneg (mul_nonneg h1mpD hpA'0.le) hqnDA0)
    have hnum_le : declineTrueMass p_D p_A' q_DA q_nDA ≤ p_A' * L_max := by
      simp only [declineTrueMass, diagPriorPMF]
      have h1 : p_D * p_A' * q_DA ≤ p_D * p_A' * L_max :=
        mul_le_mul_of_nonneg_left hqDA_le (mul_nonneg hpD0.le hpA'0.le)
      have h2 : (1 - p_D) * p_A' * q_nDA ≤ (1 - p_D) * p_A' * L_max :=
        mul_le_mul_of_nonneg_left hqnDA_le (mul_nonneg h1mpD hpA'0.le)
      have hsum : p_D * p_A' * L_max + (1 - p_D) * p_A' * L_max = p_A' * L_max := by ring
      linarith
    have hcomp_ge : p_D * (1 - p_A') * q_D ≤ declineFalseMass p_D p_A' q_D q_0 := by
      simp only [declineFalseMass, diagPriorPMF]
      have h0 : 0 ≤ (1 - p_D) * (1 - p_A') * q_0 :=
        mul_nonneg (mul_nonneg h1mpD h1mpA'.le) hq0_nn
      linarith
    have hpDqD_pos : 0 < p_D * (1 - p_A') * q_D :=
      mul_pos (mul_pos hpD0 h1mpA') hqD_pos
    have hcomp_pos : 0 < declineFalseMass p_D p_A' q_D q_0 :=
      lt_of_lt_of_le hpDqD_pos hcomp_ge
    have hden_pos : 0 < declineTrueMass p_D p_A' q_DA q_nDA +
        declineFalseMass p_D p_A' q_D q_0 := by linarith
    have hpL_pos : 0 < p_A' * L_max := mul_pos hpA'0 hL_pos
    have hdenCap_pos : 0 < p_A' * L_max + p_D * (1 - p_A') * q_D := by linarith
    have hle : singleChannelPosterior p_D p_A' q_DA q_nDA q_D q_0 ≤
        (p_A' * L_max) / (p_A' * L_max + p_D * (1 - p_A') * q_D) := by
      dsimp only [singleChannelPosterior]
      rw [div_le_div_iff₀ hden_pos hdenCap_pos]
      have h1 : declineTrueMass p_D p_A' q_DA q_nDA * (p_D * (1 - p_A') * q_D) ≤
          declineTrueMass p_D p_A' q_DA q_nDA * declineFalseMass p_D p_A' q_D q_0 :=
        mul_le_mul_of_nonneg_left hcomp_ge hnum_nn
      have h2 : declineTrueMass p_D p_A' q_DA q_nDA * declineFalseMass p_D p_A' q_D q_0 ≤
          (p_A' * L_max) * declineFalseMass p_D p_A' q_D q_0 :=
        mul_le_mul_of_nonneg_right hnum_le hcomp_pos.le
      have hdiff :
          (p_A' * L_max) * (declineTrueMass p_D p_A' q_DA q_nDA +
              declineFalseMass p_D p_A' q_D q_0) -
            declineTrueMass p_D p_A' q_DA q_nDA * (p_A' * L_max + p_D * (1 - p_A') * q_D) =
          (p_A' * L_max) * declineFalseMass p_D p_A' q_D q_0 -
            declineTrueMass p_D p_A' q_DA q_nDA * (p_D * (1 - p_A') * q_D) := by ring
      linarith
    have hlt_cap :
        (p_A' * L_max) / (p_A' * L_max + p_D * (1 - p_A') * q_D) <
          (p_A' * L_max) / (p_D * (1 - p_A') * q_D) := by
      rw [div_lt_div_iff₀ hdenCap_pos hpDqD_pos]
      have hdiff :
          (p_A' * L_max) * (p_A' * L_max + p_D * (1 - p_A') * q_D) -
            (p_A' * L_max) * (p_D * (1 - p_A') * q_D) =
          (p_A' * L_max) * (p_A' * L_max) := by ring
      have hsq : 0 < (p_A' * L_max) * (p_A' * L_max) := mul_pos hpL_pos hpL_pos
      linarith
    exact ⟨hle, lt_of_le_of_lt hle hlt_cap⟩
  refine ⟨fun p_D hpD0 hpD1 => hboundGen p_D p_A hpD0 hpD1 hpA0 hpA1, ?_, ?_, ?_⟩
  · intro hcond
    have h1mpA : 0 < 1 - p_A := sub_pos.mpr hpA1
    have hdenPos : 0 < ε * (1 - p_A) * q_D := mul_pos (mul_pos hε h1mpA) hqD_pos
    let p_D_crit : ℚ := (p_A * L_max) / (ε * (1 - p_A) * q_D)
    have hcrit0 : 0 < p_D_crit := div_pos (mul_pos hpA0 hL_pos) hdenPos
    have hcrit1 : p_D_crit < 1 := (div_lt_one hdenPos).mpr hcond
    have hall : ∀ p_D : ℚ, p_D_crit ≤ p_D → p_D ≤ 1 →
        singleChannelPosterior p_D p_A q_DA q_nDA q_D q_0 < ε := by
      intro p_D hpD_ge hpD1
      have hpD0 : 0 < p_D := lt_of_lt_of_le hcrit0 hpD_ge
      have hratio := (hboundGen p_D p_A hpD0 hpD1 hpA0 hpA1).2
      have hmul : p_A * L_max ≤ p_D * (ε * (1 - p_A) * q_D) :=
        (div_le_iff₀ hdenPos).mp hpD_ge
      have hre : p_D * (ε * (1 - p_A) * q_D) = ε * (p_D * (1 - p_A) * q_D) := by ring
      have hdenD : 0 < p_D * (1 - p_A) * q_D := mul_pos (mul_pos hpD0 h1mpA) hqD_pos
      have hdiv_le : (p_A * L_max) / (p_D * (1 - p_A) * q_D) ≤ ε := by
        rw [div_le_iff₀ hdenD]
        linarith
      exact lt_of_lt_of_le hratio hdiv_le
    have hchronic : chronicCohortSinglePosterior p_A q_DA q_D < ε := by
      rw [← singleChannelPosterior_at_one p_A q_DA q_nDA q_D q_0]
      exact hall 1 hcrit1.le le_rfl
    exact ⟨hchronic, p_D_crit, hcrit0, hcrit1, hall⟩
  · intro p_D hpD0 hpD1
    have hnumPos : 0 < ε * p_D * q_D := mul_pos (mul_pos hε hpD0) hqD_pos
    have hdenPos : 0 < L_max + ε * p_D * q_D := by linarith
    let p_A_crit : ℚ := (ε * p_D * q_D) / (L_max + ε * p_D * q_D)
    have hcrit0 : 0 < p_A_crit := div_pos hnumPos hdenPos
    have hcrit1 : p_A_crit < 1 := by
      dsimp only [p_A_crit]
      rw [div_lt_one hdenPos]
      linarith
    refine ⟨p_A_crit, hcrit0, hcrit1, fun p_A' hpA'0 hpA'lt => ?_⟩
    have hpA'1 : p_A' < 1 := lt_trans hpA'lt hcrit1
    have hratio := (hboundGen p_D p_A' hpD0 hpD1 hpA'0 hpA'1).2
    have hmul : p_A' * (L_max + ε * p_D * q_D) < ε * p_D * q_D :=
      (lt_div_iff₀ hdenPos).mp hpA'lt
    have hexp : p_A' * (L_max + ε * p_D * q_D) = p_A' * L_max + p_A' * (ε * p_D * q_D) := by
      ring
    have hre : ε * p_D * q_D - p_A' * (ε * p_D * q_D) = ε * (p_D * (1 - p_A') * q_D) := by
      ring
    have hdenD : 0 < p_D * (1 - p_A') * q_D :=
      mul_pos (mul_pos hpD0 (sub_pos.mpr hpA'1)) hqD_pos
    have hdiv_lt : (p_A' * L_max) / (p_D * (1 - p_A') * q_D) < ε := by
      rw [div_lt_iff₀ hdenD]
      linarith
    exact lt_trans hratio hdiv_lt
  · intro hEq hqDA_pos hq0_lt p_D₁ p_D₂ hpD₁0 hpD_lt hpD₂1
    rw [← hEq]
    have h1mpA : 0 < 1 - p_A := sub_pos.mpr hpA1
    have hnum_eq : ∀ p_D : ℚ, declineTrueMass p_D p_A q_DA q_DA = p_A * q_DA := by
      intro p_D
      simp only [declineTrueMass, diagPriorPMF]
      ring
    have hnum_pos : 0 < p_A * q_DA := mul_pos hpA0 hqDA_pos
    have hcomp_diff :
        declineFalseMass p_D₂ p_A q_D q_0 - declineFalseMass p_D₁ p_A q_D q_0 =
          (1 - p_A) * (p_D₂ - p_D₁) * (q_D - q_0) := by
      simp only [declineFalseMass, diagPriorPMF]
      ring
    have hcomp_inc : 0 < declineFalseMass p_D₂ p_A q_D q_0 -
        declineFalseMass p_D₁ p_A q_D q_0 := by
      rw [hcomp_diff]
      exact mul_pos (mul_pos h1mpA (sub_pos.mpr hpD_lt)) (sub_pos.mpr hq0_lt)
    have hcomp₁_pos : 0 < declineFalseMass p_D₁ p_A q_D q_0 := by
      simp only [declineFalseMass, diagPriorPMF]
      have h1 : 0 < p_D₁ * (1 - p_A) * q_D := mul_pos (mul_pos hpD₁0 h1mpA) hqD_pos
      have h2 : 0 ≤ (1 - p_D₁) * (1 - p_A) * q_0 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_trans hpD_lt.le hpD₂1)) h1mpA.le) hq0_nn
      linarith
    have hden₁_pos : 0 < p_A * q_DA + declineFalseMass p_D₁ p_A q_D q_0 := by linarith
    have hden₂_pos : 0 < p_A * q_DA + declineFalseMass p_D₂ p_A q_D q_0 := by linarith
    dsimp only [singleChannelPosterior]
    rw [hnum_eq p_D₂, hnum_eq p_D₁, div_lt_div_iff₀ hden₂_pos hden₁_pos]
    have hden_lt : p_A * q_DA + declineFalseMass p_D₁ p_A q_D q_0 <
        p_A * q_DA + declineFalseMass p_D₂ p_A q_D q_0 := by linarith
    exact mul_lt_mul_of_pos_left hden_lt hnum_pos

/-- **Part II, Main Theorem 2 (Orthogonal Acute-Channel Rescue)**:
Adding an orthogonal acute-onset observation `O_acute` with sensitivity `s_A > 0` and
chronic-only false-positive rate `f_D > 0` (`0 ≤ f_0 ≤ f_D`):
1. Multiplies posterior odds by the exact likelihood ratio `s_A / f_D`, both on the
   confirmed chronic-dementia cohort (`p_D = 1`) and on the full 4-state model when
   `f_0 = f_D`.
2. On the chronic-dementia baseline, lifts the posterior strictly above any clinical
   treatment threshold `τ ∈ (0, 1)` if and only if
   `s_A / f_D > (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A)` (which is strictly
   positive).
3. The full 4-state two-channel posterior always dominates the chronic-baseline
   two-channel posterior across every `p_D ∈ (0, 1]` whenever `q_A ≤ q_DA, q_nDA`,
   `q_0 ≤ q_D`, and `f_0 ≤ f_D`.
4. Consequently, whenever `s_A / f_D > (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A)`,
   both `chronicCohortTwoPosterior` and the full 4-state `twoChannelPosterior` lie
   strictly above `τ`. -/
theorem orthogonal_acute_channel_lifts_posterior_above_treatment_threshold
    {p_D p_A q_A q_DA q_nDA q_D q_0 s_A f_D f_0 τ : ℚ}
    (hpD0 : 0 < p_D) (hpD1 : p_D ≤ 1)
    (hpA0 : 0 < p_A) (hpA1 : p_A < 1)
    (hqA0 : 0 < q_A) (hqA_DA : q_A ≤ q_DA) (hqA_nDA : q_A ≤ q_nDA)
    (hqD0 : 0 < q_D) (hq0_nn : 0 ≤ q_0) (hq0_le : q_0 ≤ q_D)
    (hsA0 : 0 < s_A) (hfD0 : 0 < f_D) (hf0_nn : 0 ≤ f_0) (hf0_le : f_0 ≤ f_D)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) ∧
    (probOdds (chronicCohortTwoPosterior p_A q_A q_D s_A f_D) =
        probOdds (chronicCohortSinglePosterior p_A q_A q_D) * (s_A / f_D) ∧
      probOdds (twoChannelPosterior p_D p_A q_DA q_nDA q_D q_0 s_A f_D f_D) =
        probOdds (singleChannelPosterior p_D p_A q_DA q_nDA q_D q_0) * (s_A / f_D)) ∧
    (τ < chronicCohortTwoPosterior p_A q_A q_D s_A f_D ↔
      (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) < s_A / f_D) ∧
    chronicCohortTwoPosterior p_A q_A q_D s_A f_D ≤
      twoChannelPosterior p_D p_A q_DA q_nDA q_D q_0 s_A f_D f_0 ∧
    ((τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) < s_A / f_D →
      τ < chronicCohortTwoPosterior p_A q_A q_D s_A f_D ∧
      τ < twoChannelPosterior p_D p_A q_DA q_nDA q_D q_0 s_A f_D f_0) := by
  have h1mpD : 0 ≤ 1 - p_D := sub_nonneg.mpr hpD1
  have h1mpA : 0 < 1 - p_A := sub_pos.mpr hpA1
  have h1mτ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hthresh_pos : 0 < (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) :=
    mul_pos (mul_pos (div_pos hτ0 h1mτ) (div_pos h1mpA hpA0)) (div_pos hqD0 hqA0)
  have ha₁ : 0 < p_A * q_A := mul_pos hpA0 hqA0
  have hb₁ : 0 < (1 - p_A) * q_D := mul_pos h1mpA hqD0
  have ha₂ : 0 < p_A * q_A * s_A := mul_pos ha₁ hsA0
  have hb₂ : 0 < (1 - p_A) * q_D * f_D := mul_pos hb₁ hfD0
  have hden₁_pos : 0 < p_A * q_A + (1 - p_A) * q_D := by linarith
  have hden₂_pos : 0 < p_A * q_A * s_A + (1 - p_A) * q_D * f_D := by linarith
  have hoddsChronic :
      probOdds (chronicCohortTwoPosterior p_A q_A q_D s_A f_D) =
        probOdds (chronicCohortSinglePosterior p_A q_A q_D) * (s_A / f_D) := by
    dsimp only [chronicCohortTwoPosterior, chronicCohortSinglePosterior]
    rw [probOdds_ratio hb₂ hden₂_pos, probOdds_ratio hb₁ hden₁_pos]
    exact rat_mul_div_mul hb₁.ne' hfD0.ne'
  have hdecTrue_ge : p_A * q_A ≤ declineTrueMass p_D p_A q_DA q_nDA := by
    simp only [declineTrueMass, diagPriorPMF]
    have h1 : p_D * p_A * q_A ≤ p_D * p_A * q_DA :=
      mul_le_mul_of_nonneg_left hqA_DA (mul_nonneg hpD0.le hpA0.le)
    have h2 : (1 - p_D) * p_A * q_A ≤ (1 - p_D) * p_A * q_nDA :=
      mul_le_mul_of_nonneg_left hqA_nDA (mul_nonneg h1mpD hpA0.le)
    have hsum : p_D * p_A * q_A + (1 - p_D) * p_A * q_A = p_A * q_A := by ring
    linarith
  have hdecTrue_pos : 0 < declineTrueMass p_D p_A q_DA q_nDA :=
    lt_of_lt_of_le ha₁ hdecTrue_ge
  have hdecFalse_pos : 0 < declineFalseMass p_D p_A q_D q_0 := by
    simp only [declineFalseMass, diagPriorPMF]
    have h1 : 0 < p_D * (1 - p_A) * q_D := mul_pos (mul_pos hpD0 h1mpA) hqD0
    have h2 : 0 ≤ (1 - p_D) * (1 - p_A) * q_0 :=
      mul_nonneg (mul_nonneg h1mpD h1mpA.le) hq0_nn
    linarith
  have hoddsFull :
      probOdds (twoChannelPosterior p_D p_A q_DA q_nDA q_D q_0 s_A f_D f_D) =
        probOdds (singleChannelPosterior p_D p_A q_DA q_nDA q_D q_0) * (s_A / f_D) := by
    have htwoT : twoChannelTrueMass p_D p_A q_DA q_nDA s_A =
        declineTrueMass p_D p_A q_DA q_nDA * s_A := by
      simp only [twoChannelTrueMass, declineTrueMass, diagPriorPMF]
      ring
    have htwoF : twoChannelFalseMass p_D p_A q_D q_0 f_D f_D =
        declineFalseMass p_D p_A q_D q_0 * f_D := by
      simp only [twoChannelFalseMass, declineFalseMass, diagPriorPMF]
      ring
    dsimp only [twoChannelPosterior, singleChannelPosterior]
    rw [htwoT, htwoF]
    have hTpos : 0 < declineTrueMass p_D p_A q_DA q_nDA * s_A := mul_pos hdecTrue_pos hsA0
    have hFpos : 0 < declineFalseMass p_D p_A q_D q_0 * f_D := mul_pos hdecFalse_pos hfD0
    have hTFpos : 0 < declineTrueMass p_D p_A q_DA q_nDA * s_A +
        declineFalseMass p_D p_A q_D q_0 * f_D := by linarith
    have hdecSum_pos : 0 < declineTrueMass p_D p_A q_DA q_nDA +
        declineFalseMass p_D p_A q_D q_0 := by linarith
    rw [probOdds_ratio hFpos hTFpos, probOdds_ratio hdecFalse_pos hdecSum_pos]
    exact rat_mul_div_mul hdecFalse_pos.ne' hfD0.ne'
  have hiff :
      τ < chronicCohortTwoPosterior p_A q_A q_D s_A f_D ↔
        (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) < s_A / f_D := by
    have hstep1 :
        τ < chronicCohortTwoPosterior p_A q_A q_D s_A f_D ↔
          τ * ((1 - p_A) * q_D * f_D) < (1 - τ) * (p_A * q_A * s_A) := by
      dsimp only [chronicCohortTwoPosterior]
      rw [lt_div_iff₀ hden₂_pos]
      have hdiff :
          p_A * q_A * s_A - τ * (p_A * q_A * s_A + (1 - p_A) * q_D * f_D) =
            (1 - τ) * (p_A * q_A * s_A) - τ * ((1 - p_A) * q_D * f_D) := by ring
      constructor <;> intro h <;> linarith
    rw [hstep1]
    let D : ℚ := (1 - τ) * p_A * q_A * f_D
    have hD : 0 < D := mul_pos (mul_pos (mul_pos h1mτ hpA0) hqA0) hfD0
    have hLHS :
        ((τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A)) * D =
          τ * ((1 - p_A) * q_D * f_D) := by
      dsimp only [D]
      calc
        ((τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A)) * ((1 - τ) * p_A * q_A * f_D)
            = ((τ / (1 - τ)) * (1 - τ)) * (((1 - p_A) / p_A) * p_A) *
                ((q_D / q_A) * q_A) * f_D := by ring
        _ = τ * (1 - p_A) * q_D * f_D := by
            rw [div_mul_cancel₀ τ h1mτ.ne', div_mul_cancel₀ (1 - p_A) hpA0.ne',
              div_mul_cancel₀ q_D hqA0.ne']
        _ = τ * ((1 - p_A) * q_D * f_D) := by ring
    have hRHS : (s_A / f_D) * D = (1 - τ) * (p_A * q_A * s_A) := by
      dsimp only [D]
      calc
        (s_A / f_D) * ((1 - τ) * p_A * q_A * f_D)
            = (1 - τ) * p_A * q_A * ((s_A / f_D) * f_D) := by ring
        _ = (1 - τ) * p_A * q_A * s_A := by rw [div_mul_cancel₀ s_A hfD0.ne']
        _ = (1 - τ) * (p_A * q_A * s_A) := by ring
    constructor
    · intro h
      by_contra hnot
      have hge : s_A / f_D ≤ (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) :=
        le_of_not_gt hnot
      have hm := mul_le_mul_of_nonneg_right hge hD.le
      rw [hLHS, hRHS] at hm
      linarith
    · intro h
      have hm := mul_lt_mul_of_pos_right h hD
      rwa [hLHS, hRHS] at hm
  have hdom :
      chronicCohortTwoPosterior p_A q_A q_D s_A f_D ≤
        twoChannelPosterior p_D p_A q_DA q_nDA q_D q_0 s_A f_D f_0 := by
    have hnum_ge : p_A * q_A * s_A ≤ twoChannelTrueMass p_D p_A q_DA q_nDA s_A := by
      have hmul := mul_le_mul_of_nonneg_right hdecTrue_ge hsA0.le
      have heq : twoChannelTrueMass p_D p_A q_DA q_nDA s_A =
          declineTrueMass p_D p_A q_DA q_nDA * s_A := by
        simp only [twoChannelTrueMass, declineTrueMass, diagPriorPMF]
        ring
      linarith
    have hcomp_nn : 0 ≤ twoChannelFalseMass p_D p_A q_D q_0 f_D f_0 := by
      simp only [twoChannelFalseMass, diagPriorPMF]
      exact add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hpD0.le h1mpA.le) hqD0.le) hfD0.le)
        (mul_nonneg (mul_nonneg (mul_nonneg h1mpD h1mpA.le) hq0_nn) hf0_nn)
    have hcomp_le : twoChannelFalseMass p_D p_A q_D q_0 f_D f_0 ≤ (1 - p_A) * q_D * f_D := by
      simp only [twoChannelFalseMass, diagPriorPMF]
      have hqf : q_0 * f_0 ≤ q_D * f_D :=
        le_trans (mul_le_mul_of_nonneg_right hq0_le hf0_nn)
          (mul_le_mul_of_nonneg_left hf0_le hqD0.le)
      have hterm : (1 - p_D) * (1 - p_A) * q_0 * f_0 ≤
          (1 - p_D) * (1 - p_A) * (q_D * f_D) := by
        have hm := mul_le_mul_of_nonneg_left hqf (mul_nonneg h1mpD h1mpA.le)
        have hre : (1 - p_D) * (1 - p_A) * (q_0 * f_0) =
            (1 - p_D) * (1 - p_A) * q_0 * f_0 := by ring
        linarith
      have hsum : p_D * (1 - p_A) * q_D * f_D + (1 - p_D) * (1 - p_A) * (q_D * f_D) =
          (1 - p_A) * q_D * f_D := by ring
      linarith
    have hden₂ : 0 < twoChannelTrueMass p_D p_A q_DA q_nDA s_A +
        twoChannelFalseMass p_D p_A q_D q_0 f_D f_0 := by linarith
    dsimp only [chronicCohortTwoPosterior, twoChannelPosterior]
    rw [div_le_div_iff₀ hden₂_pos hden₂]
    have h1 : (p_A * q_A * s_A) * twoChannelFalseMass p_D p_A q_D q_0 f_D f_0 ≤
        (p_A * q_A * s_A) * ((1 - p_A) * q_D * f_D) :=
      mul_le_mul_of_nonneg_left hcomp_le ha₂.le
    have h2 : (p_A * q_A * s_A) * ((1 - p_A) * q_D * f_D) ≤
        twoChannelTrueMass p_D p_A q_DA q_nDA s_A * ((1 - p_A) * q_D * f_D) :=
      mul_le_mul_of_nonneg_right hnum_ge hb₂.le
    have hdiff :
        twoChannelTrueMass p_D p_A q_DA q_nDA s_A * (p_A * q_A * s_A + (1 - p_A) * q_D * f_D) -
          (p_A * q_A * s_A) * (twoChannelTrueMass p_D p_A q_DA q_nDA s_A +
            twoChannelFalseMass p_D p_A q_D q_0 f_D f_0) =
        twoChannelTrueMass p_D p_A q_DA q_nDA s_A * ((1 - p_A) * q_D * f_D) -
          (p_A * q_A * s_A) * twoChannelFalseMass p_D p_A q_D q_0 f_D f_0 := by ring
    linarith
  refine ⟨hthresh_pos, ⟨hoddsChronic, hoddsFull⟩, hiff, hdom, fun hlr => ?_⟩
  have hchr : τ < chronicCohortTwoPosterior p_A q_A q_D s_A f_D := hiff.mpr hlr
  exact ⟨hchr, lt_of_lt_of_le hchr hdom⟩

/-! ## Section 3: Multiscale Coupled Aging Dynamics and WHO Capacity-vs-Scaffolding Separation -/

/-- Parameters of two antagonistically coupled aging-maintenance subsystems under scalar
intervention effort `u ≥ 0` (such as senescence suppression):
- Subsystem 1 (`senescenceHazard p u = d₁₀ - a₁ * u`, `a₁ > 0`) improves as `u` grows.
- Subsystem 2 (`oncogenicHazard p u = d₂₀ + a₂ * u`, `a₂ > 0`) worsens antagonistically
  as `u` grows.
- Whole-organism viability requires both hazards to remain within their safety ceilings
  `τ₁` and `τ₂`. -/
structure AntagonisticAgingParams where
  d₁₀ : ℚ
  d₂₀ : ℚ
  a₁ : ℚ
  a₂ : ℚ
  τ₁ : ℚ
  τ₂ : ℚ
  a₁_pos : 0 < a₁
  a₂_pos : 0 < a₂

/-- Subsystem 1 hazard (e.g., cellular senescence load) under intervention effort `u`. -/
def senescenceHazard (p : AntagonisticAgingParams) (u : ℚ) : ℚ :=
  p.d₁₀ - p.a₁ * u

/-- Subsystem 2 hazard (e.g., oncogenic proliferation risk) under intervention effort `u`. -/
def oncogenicHazard (p : AntagonisticAgingParams) (u : ℚ) : ℚ :=
  p.d₂₀ + p.a₂ * u

/-- Worst-subsystem organism failure risk `max (d₁(u)) (d₂(u))`. -/
def maxFailureRisk (p : AntagonisticAgingParams) (u : ℚ) : ℚ :=
  max (senescenceHazard p u) (oncogenicHazard p u)

/-- Weighted linear organism failure risk `d₁(u) + c * d₂(u)`. -/
def weightedFailureRisk (p : AntagonisticAgingParams) (c : ℚ) (u : ℚ) : ℚ :=
  senescenceHazard p u + c * oncogenicHazard p u

/-- Joint dual-threshold viability predicate: both aging subsystems remain within bounds. -/
def IsOrganismViable (p : AntagonisticAgingParams) (u : ℚ) : Prop :=
  senescenceHazard p u ≤ p.τ₁ ∧ oncogenicHazard p u ≤ p.τ₂

/-- Minimum intervention effort required to bring subsystem 1 below `τ₁`. -/
def minViableEffort (p : AntagonisticAgingParams) : ℚ :=
  (p.d₁₀ - p.τ₁) / p.a₁

/-- Maximum intervention effort tolerated before subsystem 2 breaches `τ₂`. -/
def maxSafeEffort (p : AntagonisticAgingParams) : ℚ :=
  (p.τ₂ - p.d₂₀) / p.a₂

/-- Exact crossing effort balancing both hazards (`d₁(u*) = d₂(u*)`). -/
def minimaxEffort (p : AntagonisticAgingParams) : ℚ :=
  (p.d₁₀ - p.d₂₀) / (p.a₁ + p.a₂)

/-- Exact characterization of the viable intervention band `[minViableEffort p, maxSafeEffort p]`. -/
theorem viable_intervention_band_iff (p : AntagonisticAgingParams) (u : ℚ) :
    IsOrganismViable p u ↔ minViableEffort p ≤ u ∧ u ≤ maxSafeEffort p := by
  dsimp only [IsOrganismViable, senescenceHazard, oncogenicHazard, minViableEffort, maxSafeEffort]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(div_le_iff₀ p.a₁_pos).mpr ?_, (le_div_iff₀ p.a₂_pos).mpr ?_⟩
    · have hcomm : u * p.a₁ = p.a₁ * u := by ring
      linarith
    · have hcomm : u * p.a₂ = p.a₂ * u := by ring
      linarith
  · rintro ⟨h1, h2⟩
    have hm1 : p.d₁₀ - p.τ₁ ≤ u * p.a₁ := (div_le_iff₀ p.a₁_pos).mp h1
    have hm2 : u * p.a₂ ≤ p.τ₂ - p.d₂₀ := (le_div_iff₀ p.a₂_pos).mp h2
    have hc1 : u * p.a₁ = p.a₁ * u := by ring
    have hc2 : u * p.a₂ = p.a₂ * u := by ring
    exact ⟨by linarith, by linarith⟩

/-- Increasing intervention effort `u₀ < u₁` strictly improves subsystem 1 while strictly
worsening subsystem 2. -/
theorem intervention_strict_antagonistic_tradeoff
    (p : AntagonisticAgingParams) {u₀ u₁ : ℚ} (hlt : u₀ < u₁) :
    senescenceHazard p u₁ < senescenceHazard p u₀ ∧
    oncogenicHazard p u₀ < oncogenicHazard p u₁ := by
  dsimp only [senescenceHazard, oncogenicHazard]
  have h1 : 0 < p.a₁ * (u₁ - u₀) := mul_pos p.a₁_pos (sub_pos.mpr hlt)
  have h2 : 0 < p.a₂ * (u₁ - u₀) := mul_pos p.a₂_pos (sub_pos.mpr hlt)
  have he1 : (p.d₁₀ - p.a₁ * u₀) - (p.d₁₀ - p.a₁ * u₁) = p.a₁ * (u₁ - u₀) := by ring
  have he2 : (p.d₂₀ + p.a₂ * u₁) - (p.d₂₀ + p.a₂ * u₀) = p.a₂ * (u₁ - u₀) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Minimax V-Curve Non-Monotonicity of Worst-Subsystem Failure Risk**:
The worst-subsystem failure risk `maxFailureRisk p u` attains its exact global minimum
`(a₂ * d₁₀ + a₁ * d₂₀) / (a₁ + a₂)` at `u* = minimaxEffort p`, decreases strictly for
`u < u*`, and increases strictly for `u > u*` even as subsystem 1 keeps improving. -/
theorem maxFailureRisk_minimax_and_nonmonotone (p : AntagonisticAgingParams) :
    let uStar := minimaxEffort p
    let rStar := (p.a₂ * p.d₁₀ + p.a₁ * p.d₂₀) / (p.a₁ + p.a₂)
    senescenceHazard p uStar = rStar ∧
    oncogenicHazard p uStar = rStar ∧
    maxFailureRisk p uStar = rStar ∧
    (∀ u : ℚ, maxFailureRisk p uStar ≤ maxFailureRisk p u) ∧
    (∀ u₁ u₂ : ℚ, u₁ < u₂ → u₂ ≤ uStar → maxFailureRisk p u₂ < maxFailureRisk p u₁) ∧
    (∀ u₁ u₂ : ℚ, uStar ≤ u₁ → u₁ < u₂ →
      maxFailureRisk p u₁ < maxFailureRisk p u₂ ∧
      senescenceHazard p u₂ < senescenceHazard p u₁) := by
  dsimp only
  have hsumPos : 0 < p.a₁ + p.a₂ := by linarith [p.a₁_pos, p.a₂_pos]
  have hcancel : (p.a₁ + p.a₂) * minimaxEffort p = p.d₁₀ - p.d₂₀ := by
    dsimp only [minimaxEffort]
    exact mul_div_cancel₀ (p.d₁₀ - p.d₂₀) hsumPos.ne'
  have hd1Star : senescenceHazard p (minimaxEffort p) =
      (p.a₂ * p.d₁₀ + p.a₁ * p.d₂₀) / (p.a₁ + p.a₂) := by
    dsimp only [senescenceHazard]
    rw [eq_div_iff hsumPos.ne']
    have hre : (p.d₁₀ - p.a₁ * minimaxEffort p) * (p.a₁ + p.a₂) =
        p.d₁₀ * (p.a₁ + p.a₂) - p.a₁ * ((p.a₁ + p.a₂) * minimaxEffort p) := by ring
    rw [hre, hcancel]
    ring
  have hd2Star : oncogenicHazard p (minimaxEffort p) =
      (p.a₂ * p.d₁₀ + p.a₁ * p.d₂₀) / (p.a₁ + p.a₂) := by
    dsimp only [oncogenicHazard]
    rw [eq_div_iff hsumPos.ne']
    have hre : (p.d₂₀ + p.a₂ * minimaxEffort p) * (p.a₁ + p.a₂) =
        p.d₂₀ * (p.a₁ + p.a₂) + p.a₂ * ((p.a₁ + p.a₂) * minimaxEffort p) := by ring
    rw [hre, hcancel]
    ring
  have hmaxStar : maxFailureRisk p (minimaxEffort p) =
      (p.a₂ * p.d₁₀ + p.a₁ * p.d₂₀) / (p.a₁ + p.a₂) := by
    dsimp only [maxFailureRisk]
    rw [hd1Star, hd2Star]
    exact max_eq_left le_rfl
  have hleft : ∀ u : ℚ, u ≤ minimaxEffort p → maxFailureRisk p u = senescenceHazard p u := by
    intro u hu
    have h1 : senescenceHazard p (minimaxEffort p) ≤ senescenceHazard p u := by
      dsimp only [senescenceHazard]
      have hm : 0 ≤ p.a₁ * (minimaxEffort p - u) := mul_nonneg p.a₁_pos.le (sub_nonneg.mpr hu)
      have he : (p.d₁₀ - p.a₁ * u) - (p.d₁₀ - p.a₁ * minimaxEffort p) =
          p.a₁ * (minimaxEffort p - u) := by ring
      linarith
    have h2 : oncogenicHazard p u ≤ oncogenicHazard p (minimaxEffort p) := by
      dsimp only [oncogenicHazard]
      have hm : 0 ≤ p.a₂ * (minimaxEffort p - u) := mul_nonneg p.a₂_pos.le (sub_nonneg.mpr hu)
      have he : (p.d₂₀ + p.a₂ * minimaxEffort p) - (p.d₂₀ + p.a₂ * u) =
          p.a₂ * (minimaxEffort p - u) := by ring
      linarith
    have hord : oncogenicHazard p u ≤ senescenceHazard p u := by linarith
    dsimp only [maxFailureRisk]
    exact max_eq_left hord
  have hright : ∀ u : ℚ, minimaxEffort p ≤ u → maxFailureRisk p u = oncogenicHazard p u := by
    intro u hu
    have h1 : senescenceHazard p u ≤ senescenceHazard p (minimaxEffort p) := by
      dsimp only [senescenceHazard]
      have hm : 0 ≤ p.a₁ * (u - minimaxEffort p) := mul_nonneg p.a₁_pos.le (sub_nonneg.mpr hu)
      have he : (p.d₁₀ - p.a₁ * minimaxEffort p) - (p.d₁₀ - p.a₁ * u) =
          p.a₁ * (u - minimaxEffort p) := by ring
      linarith
    have h2 : oncogenicHazard p (minimaxEffort p) ≤ oncogenicHazard p u := by
      dsimp only [oncogenicHazard]
      have hm : 0 ≤ p.a₂ * (u - minimaxEffort p) := mul_nonneg p.a₂_pos.le (sub_nonneg.mpr hu)
      have he : (p.d₂₀ + p.a₂ * u) - (p.d₂₀ + p.a₂ * minimaxEffort p) =
          p.a₂ * (u - minimaxEffort p) := by ring
      linarith
    have hord : senescenceHazard p u ≤ oncogenicHazard p u := by linarith
    dsimp only [maxFailureRisk]
    exact max_eq_right hord
  refine ⟨hd1Star, hd2Star, hmaxStar, ?_, ?_, ?_⟩
  · intro u
    rcases le_total u (minimaxEffort p) with hle | hge
    · rw [hleft u hle, hmaxStar, ← hd1Star]
      dsimp only [senescenceHazard]
      have hm : 0 ≤ p.a₁ * (minimaxEffort p - u) := mul_nonneg p.a₁_pos.le (sub_nonneg.mpr hle)
      have he : (p.d₁₀ - p.a₁ * u) - (p.d₁₀ - p.a₁ * minimaxEffort p) =
          p.a₁ * (minimaxEffort p - u) := by ring
      linarith
    · rw [hright u hge, hmaxStar, ← hd2Star]
      dsimp only [oncogenicHazard]
      have hm : 0 ≤ p.a₂ * (u - minimaxEffort p) := mul_nonneg p.a₂_pos.le (sub_nonneg.mpr hge)
      have he : (p.d₂₀ + p.a₂ * u) - (p.d₂₀ + p.a₂ * minimaxEffort p) =
          p.a₂ * (u - minimaxEffort p) := by ring
      linarith
  · intro u₁ u₂ hlt hle
    rw [hleft u₁ (le_trans hlt.le hle), hleft u₂ hle]
    exact (intervention_strict_antagonistic_tradeoff p hlt).1
  · intro u₁ u₂ hge hlt
    rw [hright u₁ hge, hright u₂ (le_trans hge hlt.le)]
    have htr := intervention_strict_antagonistic_tradeoff p hlt
    exact ⟨htr.2, htr.1⟩

/-- Whenever oncogenic penalty weight `c` satisfies `a₁ < c * a₂`, increasing intervention
effort `u₀ < u₁` strictly improves subsystem 1 while strictly increasing linear weighted
organism failure risk `d₁(u) + c * d₂(u)`. -/
theorem weightedFailureRisk_strict_increase_despite_subsystem1_improvement
    (p : AntagonisticAgingParams) {c u₀ u₁ : ℚ} (hc : p.a₁ < c * p.a₂) (hlt : u₀ < u₁) :
    senescenceHazard p u₁ < senescenceHazard p u₀ ∧
    weightedFailureRisk p c u₀ < weightedFailureRisk p c u₁ := by
  refine ⟨(intervention_strict_antagonistic_tradeoff p hlt).1, ?_⟩
  dsimp only [weightedFailureRisk, senescenceHazard, oncogenicHazard]
  have hdiff :
      ((p.d₁₀ - p.a₁ * u₁) + c * (p.d₂₀ + p.a₂ * u₁)) -
        ((p.d₁₀ - p.a₁ * u₀) + c * (p.d₂₀ + p.a₂ * u₀)) =
      (c * p.a₂ - p.a₁) * (u₁ - u₀) := by ring
  have hpos : 0 < (c * p.a₂ - p.a₁) * (u₁ - u₀) :=
    mul_pos (sub_pos.mpr hc) (sub_pos.mpr hlt)
  linarith

/-- **Part III, Main Theorem 1 (Antagonistic Cross-Scale Hallmarks Refute Single-Clock
Scalar Monotone Aging Readouts)**:
For every antagonistic coupled-aging parameter tuple `p` admitting a feasible nonnegative
viable intervention (`max 0 (minViableEffort p) ≤ maxSafeEffort p`):
1. There exist explicit interventions `0 ≤ u₀ < u₁` such that `u₀` is organism-viable,
   pushing effort to `u₁` strictly improves subsystem 1 (`d₁(u₁) < d₁(u₀)`), yet drives
   subsystem 2 strictly past its oncogenic failure boundary (`τ₂ < d₂(u₁)`, destroying
   viability) while strictly increasing worst-subsystem failure risk
   (`maxFailureRisk p u₀ < maxFailureRisk p u₁`).
2. Consequently, NO strictly monotone scalar readout `g : ℚ → ℚ` of subsystem 1 alone
   (`S(d₁, d₂) = g(d₁)`) can soundly certify either viability preservation or
   non-increasing overall failure risk across nonnegative interventions.
3. Dually, NO strictly antitone scalar viability readout `g : ℚ → ℚ` of subsystem 1 alone
   can soundly certify either viability preservation or non-increasing overall failure risk. -/
theorem antagonistic_hallmarks_refute_scalar_monotone_aging_clock
    (p : AntagonisticAgingParams)
    (hfeas : max 0 (minViableEffort p) ≤ maxSafeEffort p) :
    (∃ u₀ u₁ : ℚ,
      0 ≤ u₀ ∧ u₀ < u₁ ∧
      IsOrganismViable p u₀ ∧
      senescenceHazard p u₁ < senescenceHazard p u₀ ∧
      p.τ₂ < oncogenicHazard p u₁ ∧
      ¬ IsOrganismViable p u₁ ∧
      maxFailureRisk p u₀ < maxFailureRisk p u₁) ∧
    (∀ g : ℚ → ℚ, StrictMono g →
      ¬ (∀ u v : ℚ, 0 ≤ u → 0 ≤ v →
          g (senescenceHazard p v) < g (senescenceHazard p u) →
          IsOrganismViable p u → IsOrganismViable p v) ∧
      ¬ (∀ u v : ℚ, 0 ≤ u → 0 ≤ v →
          g (senescenceHazard p v) < g (senescenceHazard p u) →
          maxFailureRisk p v ≤ maxFailureRisk p u)) ∧
    (∀ g : ℚ → ℚ, StrictAnti g →
      ¬ (∀ u v : ℚ, 0 ≤ u → 0 ≤ v →
          g (senescenceHazard p u) < g (senescenceHazard p v) →
          IsOrganismViable p u → IsOrganismViable p v) ∧
      ¬ (∀ u v : ℚ, 0 ≤ u → 0 ≤ v →
          g (senescenceHazard p u) < g (senescenceHazard p v) →
          maxFailureRisk p v ≤ maxFailureRisk p u)) := by
  let u₀ : ℚ := max 0 (minViableEffort p)
  let u₁ : ℚ := max (maxSafeEffort p) ((maxFailureRisk p u₀ - p.d₂₀) / p.a₂) + 1
  have hu₀_nn : 0 ≤ u₀ := le_max_left 0 (minViableEffort p)
  have hu₀_ge_min : minViableEffort p ≤ u₀ := le_max_right 0 (minViableEffort p)
  have hu₀_viab : IsOrganismViable p u₀ :=
    (viable_intervention_band_iff p u₀).mpr ⟨hu₀_ge_min, hfeas⟩
  have hsafe_lt_u₁ : maxSafeEffort p < u₁ := by
    have hle : maxSafeEffort p ≤
        max (maxSafeEffort p) ((maxFailureRisk p u₀ - p.d₂₀) / p.a₂) := le_max_left _ _
    dsimp only [u₁]
    linarith
  have hrisk_lt_u₁ : (maxFailureRisk p u₀ - p.d₂₀) / p.a₂ < u₁ := by
    have hle : (maxFailureRisk p u₀ - p.d₂₀) / p.a₂ ≤
        max (maxSafeEffort p) ((maxFailureRisk p u₀ - p.d₂₀) / p.a₂) := le_max_right _ _
    dsimp only [u₁]
    linarith
  have hu₀_lt_u₁ : u₀ < u₁ := lt_of_le_of_lt hfeas hsafe_lt_u₁
  have hu₁_nn : 0 ≤ u₁ := le_trans hu₀_nn hu₀_lt_u₁.le
  have hd₁_imp : senescenceHazard p u₁ < senescenceHazard p u₀ :=
    (intervention_strict_antagonistic_tradeoff p hu₀_lt_u₁).1
  have hτ₂_lt : p.τ₂ < oncogenicHazard p u₁ := by
    have hsafe_div : (p.τ₂ - p.d₂₀) / p.a₂ < u₁ := hsafe_lt_u₁
    have hm : p.τ₂ - p.d₂₀ < u₁ * p.a₂ := (div_lt_iff₀ p.a₂_pos).mp hsafe_div
    dsimp only [oncogenicHazard]
    have hc : u₁ * p.a₂ = p.a₂ * u₁ := by ring
    linarith
  have hu₁_not_viab : ¬ IsOrganismViable p u₁ := by
    intro hv
    linarith [hv.2]
  have hrisk_inc : maxFailureRisk p u₀ < maxFailureRisk p u₁ := by
    have hm : maxFailureRisk p u₀ - p.d₂₀ < u₁ * p.a₂ := (div_lt_iff₀ p.a₂_pos).mp hrisk_lt_u₁
    have hlt_d₂ : maxFailureRisk p u₀ < oncogenicHazard p u₁ := by
      dsimp only [oncogenicHazard]
      have hc : u₁ * p.a₂ = p.a₂ * u₁ := by ring
      linarith
    exact lt_of_lt_of_le hlt_d₂ (le_max_right (senescenceHazard p u₁) (oncogenicHazard p u₁))
  refine ⟨⟨u₀, u₁, hu₀_nn, hu₀_lt_u₁, hu₀_viab, hd₁_imp, hτ₂_lt, hu₁_not_viab, hrisk_inc⟩,
    ?_, ?_⟩
  · intro g hg
    have hg_lt : g (senescenceHazard p u₁) < g (senescenceHazard p u₀) := hg hd₁_imp
    refine ⟨fun hpred => hu₁_not_viab (hpred u₀ u₁ hu₀_nn hu₁_nn hg_lt hu₀_viab),
      fun hord => ?_⟩
    have hle := hord u₀ u₁ hu₀_nn hu₁_nn hg_lt
    linarith
  · intro g hg
    have hg_lt : g (senescenceHazard p u₀) < g (senescenceHazard p u₁) := hg hd₁_imp
    refine ⟨fun hpred => hu₁_not_viab (hpred u₀ u₁ hu₀_nn hu₁_nn hg_lt hu₀_viab),
      fun hord => ?_⟩
    have hle := hord u₀ u₁ hu₀_nn hu₁_nn hg_lt
    linarith

/-- On the two-dimensional hazard state space `(d₁, d₂) : ℚ × ℚ`, no predicate of subsystem 1
alone (monotone or non-monotone) can decide coupled dual-threshold viability. -/
theorem no_subsystem1_readout_decides_coupled_viability (τ₁ τ₂ : ℚ) :
    ¬ ∃ P : ℚ → Prop, ∀ d₁ d₂ : ℚ, P d₁ ↔ (d₁ ≤ τ₁ ∧ d₂ ≤ τ₂) := by
  rintro ⟨P, hP⟩
  have hgood : P τ₁ := (hP τ₁ τ₂).mpr ⟨le_rfl, le_rfl⟩
  have hbad := (hP τ₁ (τ₂ + 1)).mp hgood
  linarith [hbad.2]

/-! ### Part III-B: WHO Intrinsic Capacity vs. Environmentally Scaffolded Functional Ability -/

/-- Functional ability combining intrinsic biological capacity `C_int` and environmental or
communal scaffolding `E` via positive coupling `k_env`: `Phi(C_int, E) = C_int + k_env * E`. -/
def functionalAbility (k_env C_int E : ℚ) : ℚ :=
  C_int + k_env * E

/-- Constructive strictly declining intrinsic biological capacity trajectory
`C_int(t) = c_min + ΔC / (t + 1)`, starting at `c_min + ΔC` and decreasing strictly at
every step toward its floor `c_min`. -/
def decliningIntrinsicCapacity (c_min ΔC : ℚ) (t : ℕ) : ℚ :=
  c_min + ΔC / ((t : ℚ) + 1)

/-- Minimal nonnegative compensatory environmental/communal scaffolding maintaining
functional ability at or above the dignified participation floor `Phi_min`. -/
def minimalCompensatoryScaffolding (k_env Phi_min : ℚ) (C_int : ℕ → ℚ) (t : ℕ) : ℚ :=
  max 0 ((Phi_min - C_int t) / k_env)

/-- Uniform finite scaffolding ceiling determined by the biological floor `c_min` and
dignified functional ability floor `Phi_min`. -/
def finiteScaffoldingCeiling (k_env Phi_min c_min : ℚ) : ℚ :=
  max 0 ((Phi_min - c_min) / k_env)

/-- Structural properties of the constructive strictly declining intrinsic-capacity trajectory
`C_int(t) = c_min + ΔC / (t + 1)` for `ΔC > 0`. -/
theorem decliningIntrinsicCapacity_properties {c_min ΔC : ℚ} (hΔC : 0 < ΔC) :
    decliningIntrinsicCapacity c_min ΔC 0 = c_min + ΔC ∧
    (∀ t : ℕ, c_min < decliningIntrinsicCapacity c_min ΔC t) ∧
    (∀ t : ℕ, decliningIntrinsicCapacity c_min ΔC (t + 1) <
      decliningIntrinsicCapacity c_min ΔC t) ∧
    (∀ ε : ℚ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      decliningIntrinsicCapacity c_min ΔC t < c_min + ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [decliningIntrinsicCapacity]
    rw [Nat.cast_zero, zero_add, div_one]
  · intro t
    dsimp only [decliningIntrinsicCapacity]
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have ht : (0 : ℚ) < (t : ℚ) + 1 := by linarith
    have hpos : 0 < ΔC / ((t : ℚ) + 1) := div_pos hΔC ht
    linarith
  · intro t
    dsimp only [decliningIntrinsicCapacity]
    rw [Nat.cast_add_one]
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have ha : (0 : ℚ) < (t : ℚ) + 1 := by linarith
    have hb : (0 : ℚ) < (t : ℚ) + 1 + 1 := by linarith
    have hfrac : ΔC / ((t : ℚ) + 1 + 1) < ΔC / ((t : ℚ) + 1) := by
      rw [div_lt_div_iff₀ hb ha]
      have hdiff : ΔC * ((t : ℚ) + 1 + 1) - ΔC * ((t : ℚ) + 1) = ΔC := by ring
      linarith
    linarith
  · intro ε hε
    obtain ⟨T, hT⟩ := exists_nat_gt (ΔC / ε)
    refine ⟨T, fun t ht => ?_⟩
    dsimp only [decliningIntrinsicCapacity]
    have hTt : (T : ℚ) ≤ (t : ℚ) := Nat.cast_le.mpr ht
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have ht1 : (0 : ℚ) < (t : ℚ) + 1 := by linarith
    have hlt1 : ΔC / ε < (t : ℚ) + 1 := by linarith
    have hmul : ΔC < ((t : ℚ) + 1) * ε := (div_lt_iff₀ hε).mp hlt1
    have hcomm : ((t : ℚ) + 1) * ε = ε * ((t : ℚ) + 1) := by ring
    have hdiv : ΔC / ((t : ℚ) + 1) < ε := by
      rw [div_lt_iff₀ ht1]
      linarith
    linarith

/-- General finite-scaffolding preservation law: for ANY intrinsic-capacity trajectory
`C_int : ℕ → ℚ` bounded below by `c_min`, the minimal compensatory scaffolding policy
remains nonnegative, uniformly bounded by `finiteScaffoldingCeiling k_env Phi_min c_min`,
and holds `functionalAbility` at or above `Phi_min` for every `t : ℕ` (and adapts
monotonically whenever `C_int` is non-increasing). -/
theorem general_scaffolding_preserves_functional_ability
    {k_env Phi_min c_min : ℚ} (hk : 0 < k_env)
    (C_int : ℕ → ℚ) (hfloor : ∀ t : ℕ, c_min ≤ C_int t) :
    (∀ t : ℕ, 0 ≤ minimalCompensatoryScaffolding k_env Phi_min C_int t ∧
      minimalCompensatoryScaffolding k_env Phi_min C_int t ≤
        finiteScaffoldingCeiling k_env Phi_min c_min) ∧
    (∀ t : ℕ, Phi_min ≤ functionalAbility k_env (C_int t)
      (minimalCompensatoryScaffolding k_env Phi_min C_int t)) ∧
    ((∀ t : ℕ, C_int (t + 1) ≤ C_int t) →
      ∀ t : ℕ, minimalCompensatoryScaffolding k_env Phi_min C_int t ≤
        minimalCompensatoryScaffolding k_env Phi_min C_int (t + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    dsimp only [minimalCompensatoryScaffolding, finiteScaffoldingCeiling]
    refine ⟨le_max_left 0 _, max_le (le_max_left 0 _) ?_⟩
    have hsub : Phi_min - C_int t ≤ Phi_min - c_min := by linarith [hfloor t]
    have hdiv : (Phi_min - C_int t) / k_env ≤ (Phi_min - c_min) / k_env := by
      rw [div_le_div_iff₀ hk hk]
      exact mul_le_mul_of_nonneg_right hsub hk.le
    exact le_trans hdiv (le_max_right 0 ((Phi_min - c_min) / k_env))
  · intro t
    have hge : (Phi_min - C_int t) / k_env ≤
        minimalCompensatoryScaffolding k_env Phi_min C_int t := le_max_right 0 _
    have hmul := mul_le_mul_of_nonneg_left hge hk.le
    have hcan : k_env * ((Phi_min - C_int t) / k_env) = Phi_min - C_int t :=
      mul_div_cancel₀ (Phi_min - C_int t) hk.ne'
    dsimp only [functionalAbility]
    linarith
  · intro hdec t
    dsimp only [minimalCompensatoryScaffolding]
    refine max_le (le_max_left 0 _) ?_
    have hsub : Phi_min - C_int t ≤ Phi_min - C_int (t + 1) := by linarith [hdec t]
    have hdiv : (Phi_min - C_int t) / k_env ≤ (Phi_min - C_int (t + 1)) / k_env := by
      rw [div_le_div_iff₀ hk hk]
      exact mul_le_mul_of_nonneg_right hsub hk.le
    exact le_trans hdiv (le_max_right 0 ((Phi_min - C_int (t + 1)) / k_env))

/-- **Part III, Main Theorem 2 (WHO Intrinsic Capacity vs. Environmentally Scaffolded
Functional Ability Separation)**:
For any positive biological floor `0 < c_min`, initial biological reserve `0 < ΔC`,
positive environmental coupling `0 < k_env`, and dignified functional participation floor
`Phi_min : ℚ`, there exist an explicit strictly declining intrinsic-capacity trajectory
`C_int : ℕ → ℚ`, a nonnegative monotonically adapting scaffolding schedule `E : ℕ → ℚ`,
and a finite scaffolding ceiling `E_max ≥ 0` such that:
1. `C_int 0 = c_min + ΔC`, `0 < C_int t` and `c_min < C_int t` for all `t : ℕ`,
2. `C_int (t + 1) < C_int t` for all `t : ℕ` (eternal strict biological decline),
3. `0 ≤ E t ≤ E_max` and `E t ≤ E (t + 1)` for all `t : ℕ` (bounded finite scaffolding),
4. `Phi_min ≤ functionalAbility k_env (C_int t) (E t)` for ALL `t : ℕ` (dignified
   functional participation preserved indefinitely),
5. Whenever `c_min < Phi_min`, unscaffolded functional ability (`E = 0`) eventually drops
   strictly below `Phi_min` for all `t ≥ T`, strictly separating biological decline from
   loss of dignified functional participation. -/
theorem declining_intrinsic_capacity_compatible_with_preserved_functional_ability
    {c_min ΔC k_env Phi_min : ℚ}
    (hc_pos : 0 < c_min) (hΔC : 0 < ΔC) (hk : 0 < k_env) :
    ∃ (C_int E : ℕ → ℚ) (E_max : ℚ),
      0 ≤ E_max ∧
      C_int 0 = c_min + ΔC ∧
      (∀ t : ℕ, 0 < C_int t ∧ c_min < C_int t) ∧
      (∀ t : ℕ, C_int (t + 1) < C_int t) ∧
      (∀ t : ℕ, 0 ≤ E t ∧ E t ≤ E_max) ∧
      (∀ t : ℕ, E t ≤ E (t + 1)) ∧
      (∀ t : ℕ, Phi_min ≤ functionalAbility k_env (C_int t) (E t)) ∧
      (c_min < Phi_min →
        ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
          functionalAbility k_env (C_int t) 0 < Phi_min ∧
          Phi_min ≤ functionalAbility k_env (C_int t) (E t)) := by
  let C_int := decliningIntrinsicCapacity c_min ΔC
  let E := minimalCompensatoryScaffolding k_env Phi_min C_int
  let E_max := finiteScaffoldingCeiling k_env Phi_min c_min
  obtain ⟨h0, hgtFloor, hstrictDec, hconv⟩ := decliningIntrinsicCapacity_properties (c_min := c_min) hΔC
  obtain ⟨hEbound, hPhi, hEmono⟩ :=
    general_scaffolding_preserves_functional_ability (Phi_min := Phi_min) hk C_int
      (fun t => (hgtFloor t).le)
  refine ⟨C_int, E, E_max, le_max_left 0 _, h0,
    fun t => ⟨lt_trans hc_pos (hgtFloor t), hgtFloor t⟩, hstrictDec, hEbound,
    hEmono (fun t => (hstrictDec t).le), hPhi, ?_⟩
  intro hneed
  obtain ⟨T, hT⟩ := hconv (Phi_min - c_min) (sub_pos.mpr hneed)
  refine ⟨T, fun t ht => ⟨?_, hPhi t⟩⟩
  dsimp only [C_int, functionalAbility]
  rw [mul_zero, add_zero]
  have hlt := hT t ht
  linarith

/-- **Sharp Finite-Scaffolding Ceiling Criterion**:
When biological decline eventually drops below the participation floor (`c_min < Phi_min`),
there exists a nonnegative scaffolding schedule bounded uniformly by `B` that preserves
`functionalAbility k_env (C_int t) (E t) ≥ Phi_min` for all `t : ℕ` if and only if
`(Phi_min - c_min) / k_env ≤ B`. -/
theorem scaffolding_ceiling_sharp_iff
    {c_min ΔC k_env Phi_min B : ℚ}
    (hΔC : 0 < ΔC) (hk : 0 < k_env) (hneed : c_min < Phi_min) :
    (∃ E : ℕ → ℚ, (∀ t : ℕ, 0 ≤ E t ∧ E t ≤ B) ∧
      (∀ t : ℕ, Phi_min ≤ functionalAbility k_env (decliningIntrinsicCapacity c_min ΔC t) (E t))) ↔
    (Phi_min - c_min) / k_env ≤ B := by
  obtain ⟨_, hgtFloor, _, hconv⟩ := decliningIntrinsicCapacity_properties (c_min := c_min) hΔC
  constructor
  · rintro ⟨E, hEb, hPhi⟩
    by_contra hnot
    have hBlt : B < (Phi_min - c_min) / k_env := lt_of_not_ge hnot
    have hm : B * k_env < Phi_min - c_min := (lt_div_iff₀ hk).mp hBlt
    have hcomm : B * k_env = k_env * B := by ring
    have hgapPos : 0 < Phi_min - (c_min + k_env * B) := by linarith
    obtain ⟨T, hT⟩ := hconv (Phi_min - (c_min + k_env * B)) hgapPos
    have hCT : decliningIntrinsicCapacity c_min ΔC T < c_min + (Phi_min - (c_min + k_env * B)) :=
      hT T le_rfl
    have hET : k_env * E T ≤ k_env * B := mul_le_mul_of_nonneg_left (hEb T).2 hk.le
    have hPhiT := hPhi T
    dsimp only [functionalAbility] at hPhiT
    linarith
  · intro hBge
    obtain ⟨hEbound, hPhi, _⟩ :=
      general_scaffolding_preserves_functional_ability (Phi_min := Phi_min) hk
        (decliningIntrinsicCapacity c_min ΔC) (fun t => (hgtFloor t).le)
    have hceilEq : finiteScaffoldingCeiling k_env Phi_min c_min = (Phi_min - c_min) / k_env := by
      dsimp only [finiteScaffoldingCeiling]
      exact max_eq_right (div_pos (sub_pos.mpr hneed) hk).le
    refine ⟨minimalCompensatoryScaffolding k_env Phi_min (decliningIntrinsicCapacity c_min ΔC),
      fun t => ⟨(hEbound t).1, ?_⟩, hPhi⟩
    have hle := (hEbound t).2
    rw [hceilEq] at hle
    exact le_trans hle hBge

/-- No universal implication derives loss of dignified functional participation from eternal
strict decline of strictly positive intrinsic biological capacity in the presence of bounded
nonnegative scaffolding. -/
theorem strict_biological_decline_does_not_entail_functional_loss
    {k_env Phi_min : ℚ} (hk : 0 < k_env) :
    ¬ (∀ C_int E : ℕ → ℚ,
        (∀ t : ℕ, 0 < C_int t) →
        (∀ t : ℕ, C_int (t + 1) < C_int t) →
        (∃ E_max : ℚ, ∀ t : ℕ, 0 ≤ E t ∧ E t ≤ E_max) →
        ∃ t : ℕ, functionalAbility k_env (C_int t) (E t) < Phi_min) := by
  intro hentail
  obtain ⟨C_int, E, E_max, _, _, hpos, hdec, hEb, _, hPhi, _⟩ :=
    declining_intrinsic_capacity_compatible_with_preserved_functional_ability
      (c_min := 1) (ΔC := 1) (Phi_min := Phi_min) zero_lt_one zero_lt_one hk
  obtain ⟨t, hlt⟩ := hentail C_int E (fun n => (hpos n).1) hdec ⟨E_max, hEb⟩
  linarith [hPhi t]

/-! ## Section 4: Concrete Rational Witnesses and Unified Synthesis -/

/-- Concrete scrupulosity parameter witness (`α = 3/4, β = 1/2, γ = 1, R_max = 1`). -/
def witnessReassuranceParams : ReassuranceParams :=
  ⟨3 / 4, 1 / 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete scrupulosity reassurance-spiral witness (`α = 3/4, β = 1/2, γ = 1, R_max = 1,
C₀ = 1/2`): greedy reassurance yields step-0 distress `-1/2 < 1/2`, yet inflates compulsion
(`1/2 < 7/8 < 37/32 → 2`) and reverses even instantaneous distress in the long run, whereas
the hysteresis gate contracts compulsion monotonically (`1/2 → 3/8 → ... → 0`). -/
theorem reassurance_spiral_witness :
    witnessReassuranceParams.fixedPoint = 2 ∧
    distressTraj witnessReassuranceParams (1 / 2)
      (greedyPolicy witnessReassuranceParams) 0 = -(1 / 2) ∧
    distressTraj witnessReassuranceParams (1 / 2)
      (hysteresisPolicy (fun _ => 0) 1) 0 = 1 / 2 ∧
    greedyTraj witnessReassuranceParams (1 / 2) 1 = 7 / 8 ∧
    greedyTraj witnessReassuranceParams (1 / 2) 2 = 37 / 32 ∧
    hysteresisTraj witnessReassuranceParams (1 / 2) (fun _ => 0) 1 1 = 3 / 8 ∧
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      distressTraj witnessReassuranceParams (1 / 2) (hysteresisPolicy (fun _ => 0) 1) t <
        distressTraj witnessReassuranceParams (1 / 2) (greedyPolicy witnessReassuranceParams) t) := by
  have hstrong : witnessReassuranceParams.γ * (1 - witnessReassuranceParams.α) <
      witnessReassuranceParams.β := by
    change (1 : ℚ) * (1 - 3 / 4) < 1 / 2
    norm_num
  have hrev := reassurance_distress_reversal_under_strong_reinforcement
    witnessReassuranceParams (1 / 2) (ΔE := fun _ => 0) 1 (fun _ => le_rfl) hstrong
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrev⟩
  · change ((1 / 2 : ℚ) * 1) / (1 - 3 / 4) = 2
    norm_num
  · change (1 / 2 : ℚ) - 1 * 1 = -(1 / 2)
    norm_num
  · change (1 / 2 : ℚ) - 1 * hysteresisPolicy (fun _ => 0) 1 0 = 1 / 2
    rw [hysteresisPolicy_eq_zero_of_no_new_evidence (ΔE := fun _ => 0) (r := 1) (t := 0) le_rfl]
    norm_num
  · change (3 / 4 : ℚ) * (1 / 2) + (1 / 2) * 1 = 7 / 8
    norm_num
  · change (3 / 4 : ℚ) * ((3 / 4) * (1 / 2) + (1 / 2) * 1) + (1 / 2) * 1 = 37 / 32
    norm_num
  · change (3 / 4 : ℚ) * (1 / 2) + (1 / 2) * hysteresisPolicy (fun _ => 0) 1 0 = 3 / 8
    rw [hysteresisPolicy_eq_zero_of_no_new_evidence (ΔE := fun _ => 0) (r := 1) (t := 0) le_rfl]
    norm_num

/-- Concrete diagnostic-overshadowing and orthogonal acute-channel rescue witness
(`p_A = 1/20, q_A = 9/10, q_D = 4/5, s_A = 9/10, f_D = 1/100`, treatment threshold `τ = 1/2`):
single-channel decline yields posterior `9 / 161 < 1 / 10`, missing acute illness, while
adding the orthogonal acute-onset test lifts posterior to `405 / 481 > 4 / 5 > 1 / 2`. -/
theorem overshadowing_trap_and_orthogonal_rescue_witness :
    chronicCohortSinglePosterior (1 / 20) (9 / 10) (4 / 5) = 9 / 161 ∧
    chronicCohortSinglePosterior (1 / 20) (9 / 10) (4 / 5) < 1 / 10 ∧
    chronicCohortTwoPosterior (1 / 20) (9 / 10) (4 / 5) (9 / 10) (1 / 100) = 405 / 481 ∧
    (4 / 5 : ℚ) < chronicCohortTwoPosterior (1 / 20) (9 / 10) (4 / 5) (9 / 10) (1 / 100) ∧
    (1 / 2 : ℚ) < chronicCohortTwoPosterior (1 / 20) (9 / 10) (4 / 5) (9 / 10) (1 / 100) := by
  dsimp only [chronicCohortSinglePosterior, chronicCohortTwoPosterior]
  norm_num

/-- Concrete antagonistic-aging parameter witness (`d₁₀ = 2, d₂₀ = 1, a₁ = 1, a₂ = 1,
τ₁ = 2, τ₂ = 2`). -/
def witnessAgingParams : AntagonisticAgingParams :=
  ⟨2, 1, 1, 1, 2, 2, by norm_num, by norm_num⟩

/-- Concrete antagonistic-aging witness (`d₁₀ = 2, d₂₀ = 1, a₁ = 1, a₂ = 1, τ₁ = 2, τ₂ = 2`):
`u = 0` is viable with `maxFailureRisk = 2`, minimax interior effort `u* = 1/2` lowers
`maxFailureRisk` to `3/2`, and over-pushing `u = 2` reduces `d₁` to `0 < 2` while driving
`d₂ = 3 > 2 = τ₂` (non-viable) and raising `maxFailureRisk` to `3 > 2`. -/
theorem antagonistic_aging_witness :
    IsOrganismViable witnessAgingParams 0 ∧
    minimaxEffort witnessAgingParams = 1 / 2 ∧
    maxFailureRisk witnessAgingParams (1 / 2) = 3 / 2 ∧
    senescenceHazard witnessAgingParams 2 < senescenceHazard witnessAgingParams 0 ∧
    ¬ IsOrganismViable witnessAgingParams 2 ∧
    maxFailureRisk witnessAgingParams 0 < maxFailureRisk witnessAgingParams 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (2 : ℚ) - 1 * 0 ≤ 2 ∧ (1 : ℚ) + 1 * 0 ≤ 2
    norm_num
  · change ((2 : ℚ) - 1) / (1 + 1) = 1 / 2
    norm_num
  · change max ((2 : ℚ) - 1 * (1 / 2)) ((1 : ℚ) + 1 * (1 / 2)) = 3 / 2
    have hle : (1 : ℚ) + 1 * (1 / 2) ≤ (2 : ℚ) - 1 * (1 / 2) := by norm_num
    rw [max_eq_left hle]
    norm_num
  · change (2 : ℚ) - 1 * 2 < 2 - 1 * 0
    norm_num
  · intro hv
    have h2 : (1 : ℚ) + 1 * 2 ≤ 2 := hv.2
    norm_num at h2
  · change max ((2 : ℚ) - 1 * 0) ((1 : ℚ) + 1 * 0) <
      max ((2 : ℚ) - 1 * 2) ((1 : ℚ) + 1 * 2)
    have hle₁ : (1 : ℚ) + 1 * 0 ≤ (2 : ℚ) - 1 * 0 := by norm_num
    have hle₂ : (2 : ℚ) - 1 * 2 ≤ (1 : ℚ) + 1 * 2 := by norm_num
    rw [max_eq_left hle₁, max_eq_right hle₂]
    norm_num

/-- Concrete WHO capacity-vs-scaffolding witness (`c_min = 1/2, ΔC = 1, k_env = 1, Phi_min = 1`):
intrinsic capacity starts self-sufficient (`3/2 > 1`) and declines strictly forever, causing
unscaffolded ability to fall below `1` by `t = 2` (`5/6 < 1`), while bounded scaffolding
`E(t) ≤ 1/2` preserves functional ability `≥ 1` for every `t : ℕ`. -/
theorem who_scaffolding_witness :
    decliningIntrinsicCapacity (1 / 2) 1 0 = 3 / 2 ∧
    functionalAbility 1 (decliningIntrinsicCapacity (1 / 2) 1 2) 0 = 5 / 6 ∧
    functionalAbility 1 (decliningIntrinsicCapacity (1 / 2) 1 2) 0 < 1 ∧
    (∀ t : ℕ, decliningIntrinsicCapacity (1 / 2) 1 (t + 1) <
      decliningIntrinsicCapacity (1 / 2) 1 t) ∧
    (∀ t : ℕ, 0 ≤ minimalCompensatoryScaffolding 1 1 (decliningIntrinsicCapacity (1 / 2) 1) t ∧
      minimalCompensatoryScaffolding 1 1 (decliningIntrinsicCapacity (1 / 2) 1) t ≤ 1 / 2) ∧
    (∀ t : ℕ, 1 ≤ functionalAbility 1 (decliningIntrinsicCapacity (1 / 2) 1 t)
      (minimalCompensatoryScaffolding 1 1 (decliningIntrinsicCapacity (1 / 2) 1) t)) := by
  obtain ⟨_, hgt, hdec, _⟩ :=
    decliningIntrinsicCapacity_properties (c_min := (1 / 2 : ℚ)) (ΔC := 1) (by norm_num)
  obtain ⟨hEb, hPhi, _⟩ :=
    general_scaffolding_preserves_functional_ability (k_env := 1) (Phi_min := 1)
      (c_min := 1 / 2) (by norm_num) (decliningIntrinsicCapacity (1 / 2) 1)
      (fun t => (hgt t).le)
  have hceil : finiteScaffoldingCeiling 1 1 (1 / 2) = 1 / 2 := by
    dsimp only [finiteScaffoldingCeiling]
    have hle : (0 : ℚ) ≤ (1 - 1 / 2) / 1 := by norm_num
    rw [max_eq_right hle]
    norm_num
  refine ⟨?_, ?_, ?_, hdec, ?_, hPhi⟩
  · dsimp only [decliningIntrinsicCapacity]
    norm_num
  · dsimp only [functionalAbility, decliningIntrinsicCapacity]
    norm_num
  · dsimp only [functionalAbility, decliningIntrinsicCapacity]
    norm_num
  · intro t
    have hb := hEb t
    rw [hceil] at hb
    exact hb

/-- **Unified Synthesis Across All Three Clinical and Biological Models**:
Simultaneously establishes:
1. Scrupulosity reassurance inflation vs. single-ruling hysteresis Lyapunov convergence,
2. Single-channel dementia diagnostic overshadowing vs. orthogonal acute-channel rescue,
3. Antagonistic cross-scale aging refutation of single-clock monotone readouts, and
4. Constructive WHO separation between declining intrinsic biological capacity and
   boundedly scaffolded dignified functional participation. -/
theorem scrupulosity_overshadowing_multiscale_aging_synthesis
    (pR : ReassuranceParams) {C₀ : ℚ} (hC₀ : 0 ≤ C₀)
    {ΔE : ℕ → ℚ} (r : ℚ) (hno : ∀ t : ℕ, ΔE t ≤ 0)
    {p_A q_A q_D s_A f_D ε τ : ℚ}
    (hpA0 : 0 < p_A) (hpA1 : p_A < 1)
    (hqA0 : 0 < q_A) (hqD0 : 0 < q_D)
    (hsA0 : 0 < s_A) (hfD0 : 0 < f_D)
    (hε : 0 < ε) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hover : p_A * q_A < ε * (1 - p_A) * q_D)
    (hrescue : (τ / (1 - τ)) * ((1 - p_A) / p_A) * (q_D / q_A) < s_A / f_D)
    (pA : AntagonisticAgingParams) (hfeas : max 0 (minViableEffort pA) ≤ maxSafeEffort pA)
    {c_min ΔC k_env Phi_min : ℚ} (hc_pos : 0 < c_min) (hΔC : 0 < ΔC) (hk : 0 < k_env) :
    (0 < pR.fixedPoint ∧
      (∀ t : ℕ, 1 ≤ t → hysteresisTraj pR C₀ ΔE r t < greedyTraj pR C₀ t) ∧
      (∀ δ : ℚ, 0 < δ → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → hysteresisTraj pR C₀ ΔE r t < δ)) ∧
    (chronicCohortSinglePosterior p_A q_A q_D < ε ∧
      τ < chronicCohortTwoPosterior p_A q_A q_D s_A f_D) ∧
    (∀ g : ℚ → ℚ, StrictMono g →
      ¬ (∀ u v : ℚ, 0 ≤ u → 0 ≤ v →
          g (senescenceHazard pA v) < g (senescenceHazard pA u) →
          IsOrganismViable pA u → IsOrganismViable pA v)) ∧
    (∃ (C_int E : ℕ → ℚ) (E_max : ℚ),
      C_int 0 = c_min + ΔC ∧
      (∀ t : ℕ, 0 < C_int t ∧ c_min < C_int t) ∧
      (∀ t : ℕ, C_int (t + 1) < C_int t) ∧
      (∀ t : ℕ, 0 ≤ E t ∧ E t ≤ E_max) ∧
      (∀ t : ℕ, Phi_min ≤ functionalAbility k_env (C_int t) (E t))) := by
  have hg := greedy_reassurance_inflates_compulsion_fixed_point pR hC₀
  have hh := hysteresis_gate_lyapunov_converges_to_zero pR hC₀ r hno
  have hsup :=
    (single_channel_chronic_prior_suppresses_acute_comorbidity_posterior
      (q_DA := q_A) (q_nDA := q_A) (q_0 := 0) (L_max := q_A)
      hpA0 hpA1 hqA0.le le_rfl hqA0.le le_rfl hqA0 hqD0 le_rfl hε).2.1 hover
  have hres :=
    (orthogonal_acute_channel_lifts_posterior_above_treatment_threshold
      (p_D := 1) (q_DA := q_A) (q_nDA := q_A) (q_0 := 0) (f_0 := 0)
      zero_lt_one le_rfl hpA0 hpA1 hqA0 le_rfl le_rfl hqD0 le_rfl hqD0.le
      hsA0 hfD0 le_rfl hfD0.le hτ0 hτ1).2.2.2.2 hrescue
  have hage := antagonistic_hallmarks_refute_scalar_monotone_aging_clock pA hfeas
  obtain ⟨C_int, E, E_max, _, h0, hpos, hdec, hEb, _, hPhi, _⟩ :=
    declining_intrinsic_capacity_compatible_with_preserved_functional_ability
      (Phi_min := Phi_min) hc_pos hΔC hk
  refine ⟨⟨hg.1, fun t ht => (hh.2.2.2.2.1 t ht).2, fun δ hδ => ?_⟩,
    ⟨hsup.1, hres.1⟩, fun g hgMono => (hage.2.1 g hgMono).1,
    ⟨C_int, E, E_max, h0, hpos, hdec, hEb, hPhi⟩⟩
  obtain ⟨T, hT⟩ := hh.2.2.2.1 δ hδ
  exact ⟨T, fun t ht => (hT t ht).2⟩

end DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
