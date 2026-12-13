import Mathlib.Tactic

/-!
# Local-vs-Global Viability Optimization Divergence and Constrained Generativity

This module formalizes the mathematical divergence between myopic local subsystem
optimization and whole-system viability in a coupled `n`-subsystem organism or
shared-host network.

Each subsystem `i : Fin n` chooses a nonnegative uptake or replication rate
`x i : ℚ` (`x i ≥ 0`). Its myopic objective `localFitness p i x` rewards private
uptake while incurring a quadratic self-maintenance cost, ignoring its negative
externality on the shared host. Whole-system viability `hostViability p x` decays
with aggregate extraction `∑ i, x i` and must remain at or above a positive
collapse floor `p.floor` for the host to survive.

## Main Results

1. **Dominant Local Extraction (`dominant_local_extraction`, `unconstrained_nash_iff`)**:
   In the unconstrained local game, deviating unilaterally directly to
   `p.unconstrainedRate = p.gain / p.privCost` (from any rate `≠ p.unconstrainedRate`)
   or upward toward it (`x i < v ≤ p.unconstrainedRate`) strictly increases
   `localFitness`, making the uniform high-extraction profile the unique Nash
   equilibrium for every `n`.
2. **Strict Local-Global Divergence (`local_optimum_destroys_global_viability`,
   `exists_overload_system_for_all_n`, `partial_collapse_divergence`)**:
   For every `n ≥ 2` and every coupled parameter tuple in the overload regime
   `p.capacity ≤ n * p.degrade * (p.gain / p.privCost)`, the unique unconstrained
   Nash equilibrium drives `hostViability` to complete collapse (`0 < p.floor`),
   whereas an explicit coordinated bounded profile keeps `hostViability` strictly
   above `p.floor` and strictly Pareto-dominates the collapsed equilibrium under
   both threshold-gated survival (`realizedPayoff`) and smooth multiplicative
   coupling (`viabilityWeightedPayoff`), even though every subsystem retains a
   strict myopic unilateral incentive to defect.
3. **Non-Equivalence of Persistence, Complexity, and Systemic Goodness
   (`local_persistence_and_complexity_do_not_entail_global_good`,
   `no_monotone_entailment_from_persistence_and_complexity`,
   `complexity_growth_compatible_with_viability`,
   `local_restraint_increases_global_viability_and_survival`)**:
   For every parameter tuple `p` and initial subsystem count `n₁ ≥ 1`, there exist
   state transitions strictly increasing subsystem count (structural complexity),
   every subsystem's replication rate, mean replication rate, per-subsystem local
   fitness, and aggregate local fitness while driving whole-system viability from
   strictly above `p.floor` to `0`. Conversely, complexity growth is compatible
   with preserved host viability when per-subsystem uptake respects the shared
   boundary, and local restraint can strictly improve whole-system survival.
4. **Coupled-Constraint Restoration Threshold and Lagrangian Optimality
   (`regulated_nash_iff`, `feedback_cap_restores_global_viability_iff`,
   `feedback_cap_strict_viability_iff`, `feedback_cap_alive_and_viable_iff`,
   `overregulation_sterilizes_iff`, `constrained_generativity_band_nonempty`,
   `restorationThreshold_pos_iff_unconstrained_collapse`,
   `restorationThreshold_strictMono_in_count`,
   `critical_feedback_maximizes_viable_total_fitness`)**:
   For every `n ≥ 1`, when a shared negative-feedback coupling `γ` charges each
   subsystem `γ` times total host degradation, decentralized Nash equilibria
   remain host-viable if and only if `restorationThreshold n p ≤ γ`. The
   intermediate constrained-generativity band `[restorationThreshold n p, p.gain / p.degrade)`
   is always nonempty: below `restorationThreshold n p` equilibrium extraction
   drives host viability below `p.floor`, at or above `p.gain / p.degrade`
   over-regulation sterilizes all local activity to zero, and inside the band
   subsystems remain strictly generative while preserving host survival. At the
   exact threshold `γ = restorationThreshold n p` in the binding-constraint
   regime (`0 ≤ restorationThreshold n p`), `γ` acts as the exact Lagrange
   multiplier (shadow price of host viability), so the decentralized Nash
   equilibrium attains viability `p.floor` and uniquely maximizes aggregate
   local fitness over all host-viable admissible profiles.

## Scope and Boundary Notes

- All theorems are proved purely over rational parameters (`ℚ`) and finite
  subsystem indices (`Fin n`) with zero custom axioms and zero `sorry`.
- This formalization proves a structural game-theoretic and dynamical separation
  in coupled resource-extraction systems. It does not assert that all biological
  organisms follow quadratic private costs or linear degradation, does not reduce
  normative ethics to dynamical optimization, and does not claim that increasing
  structural complexity is inherently destructive; rather, it demonstrates that
  local persistence and complexity alone neither entail nor preclude whole-system
  viability without boundary coupling.
-/

namespace DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence

open scoped BigOperators

/-! ## Section 1: Coupled Multi-Subsystem Host Model -/

/-- Parameters of a coupled multi-subsystem organism or shared-host network.
Each subsystem gains marginal private uptake benefit `gain` and pays a quadratic
self-maintenance cost with coefficient `privCost`. Aggregate extraction degrades
shared host integrity `capacity` at rate `degrade`, and whole-system survival
requires viability at or above the positive collapse floor `floor`. -/
structure HostParams where
  gain : ℚ
  privCost : ℚ
  degrade : ℚ
  capacity : ℚ
  floor : ℚ
  gain_pos : 0 < gain
  privCost_pos : 0 < privCost
  degrade_pos : 0 < degrade
  floor_pos : 0 < floor
  floor_lt_capacity : floor < capacity

/-- Positive host reserve margin strictly between the survival floor and carrying capacity. -/
def HostParams.margin (p : HostParams) : ℚ :=
  p.capacity - p.floor

theorem HostParams.margin_pos (p : HostParams) : 0 < p.margin :=
  sub_pos.mpr p.floor_lt_capacity

theorem HostParams.capacity_pos (p : HostParams) : 0 < p.capacity :=
  p.floor_pos.trans p.floor_lt_capacity

/-- Unconstrained myopic local extraction/replication rate maximizing private fitness. -/
def HostParams.unconstrainedRate (p : HostParams) : ℚ :=
  p.gain / p.privCost

theorem HostParams.unconstrainedRate_pos (p : HostParams) : 0 < p.unconstrainedRate :=
  div_pos p.gain_pos p.privCost_pos

/-- A profile is admissible when every subsystem has nonnegative uptake/replication rate. -/
def Admissible {n : ℕ} (x : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, 0 ≤ x i

/-- Total resource extraction summed across all `n` subsystems. -/
def totalExtraction {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, x i

/-- Mean per-subsystem extraction/replication rate. -/
def meanRate {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  totalExtraction x / (n : ℚ)

/-- Host integrity degradation induced by aggregate extraction. -/
def hostDegradation (p : HostParams) {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  p.degrade * totalExtraction x

/-- Signed host reserve before truncation at complete collapse (`0`). -/
def rawHostViability (p : HostParams) {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  p.capacity - hostDegradation p x

/-- Global whole-system viability, bounded below by zero (complete host collapse). -/
def hostViability (p : HostParams) {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  max 0 (rawHostViability p x)

/-- Myopic local fitness of subsystem `i` at profile `x` (private gain minus
quadratic self-maintenance cost, ignoring negative externality on the shared host). -/
def localFitness (p : HostParams) {n : ℕ} (i : Fin n) (x : Fin n → ℚ) : ℚ :=
  p.gain * x i - (p.privCost / 2) * (x i) ^ 2

/-- Aggregate private fitness summed across all subsystems. -/
def totalLocalFitness (p : HostParams) {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, localFitness p i x

/-- Realized subsystem survival payoff once host collapse below `p.floor`
eliminates the shared biological substrate. -/
def realizedPayoff (p : HostParams) {n : ℕ} (i : Fin n) (x : Fin n → ℚ) : ℚ :=
  if p.floor ≤ hostViability p x then localFitness p i x else 0

/-- Smooth multiplicative coupling between global host viability and local fitness,
confirming Pareto comparisons do not depend on a discontinuous collapse step. -/
def viabilityWeightedPayoff (p : HostParams) {n : ℕ} (i : Fin n) (x : Fin n → ℚ) : ℚ :=
  hostViability p x * localFitness p i x

/-- Regulated subsystem objective under a shared negative-feedback coupling `γ`
that charges each subsystem `γ` times total host degradation. -/
def regulatedFitness (p : HostParams) (γ : ℚ) {n : ℕ} (i : Fin n) (x : Fin n → ℚ) : ℚ :=
  localFitness p i x - γ * hostDegradation p x

/-- Pure-strategy Nash equilibrium of the unconstrained local-optimization game
on admissible profiles. -/
def IsLocalNash (p : HostParams) {n : ℕ} (x : Fin n → ℚ) : Prop :=
  Admissible x ∧ ∀ i : Fin n, ∀ v : ℚ, 0 ≤ v →
    localFitness p i (Function.update x i v) ≤ localFitness p i x

/-- Pure-strategy Nash equilibrium of the feedback-regulated game with coupling `γ`
on admissible profiles. -/
def IsRegulatedNash (p : HostParams) (γ : ℚ) {n : ℕ} (x : Fin n → ℚ) : Prop :=
  Admissible x ∧ ∀ i : Fin n, ∀ v : ℚ, 0 ≤ v →
    regulatedFitness p γ i (Function.update x i v) ≤ regulatedFitness p γ i x

/-- Unclamped optimal per-subsystem rate under feedback coupling `γ`. -/
def rawEqRate (p : HostParams) (γ : ℚ) : ℚ :=
  (p.gain - γ * p.degrade) / p.privCost

/-- Unique admissible per-subsystem Nash equilibrium rate under feedback coupling `γ`. -/
def regulatedEqRate (p : HostParams) (γ : ℚ) : ℚ :=
  max 0 (rawEqRate p γ)

/-- Uniform Nash equilibrium profile of `n` subsystems under feedback coupling `γ`. -/
def regulatedEqProfile (n : ℕ) (p : HostParams) (γ : ℚ) : Fin n → ℚ :=
  fun _ => regulatedEqRate p γ

/-- Uniform unconstrained myopic Nash equilibrium profile (`γ = 0`). -/
def unconstrainedProfile (n : ℕ) (p : HostParams) : Fin n → ℚ :=
  fun _ => p.unconstrainedRate

/-- Coordinated bounded per-subsystem extraction rate using half of the host's
safe reserve margin `p.capacity - p.floor`. -/
def coordinatedRate (n : ℕ) (p : HostParams) : ℚ :=
  p.margin / (2 * (n : ℚ) * p.degrade)

/-- Symmetric coordinated bounded profile on `n` subsystems. -/
def coordinatedProfile (n : ℕ) (p : HostParams) : Fin n → ℚ :=
  fun _ => coordinatedRate n p

/-- A complete system configuration pairing subsystem count (structural complexity)
with an admissible extraction/replication profile. -/
structure SystemState where
  count : ℕ
  profile : Fin count → ℚ
  admissible : Admissible profile

/-- Exact critical negative-feedback coupling required to keep the unique
decentralized Nash equilibrium at or above the host survival floor `p.floor`. -/
def restorationThreshold (n : ℕ) (p : HostParams) : ℚ :=
  p.gain / p.degrade - p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2)

/-! ## Section 2: Core Algebraic Identities and Monotonicity Lemmas -/

private theorem sum_const_fin {n : ℕ} (c : ℚ) :
    (∑ _ : Fin n, c) = (n : ℚ) * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sq_pos_of_ne {a : ℚ} (h : a ≠ 0) : 0 < a ^ 2 :=
  lt_of_le_of_ne (sq_nonneg a) (fun h0 => h (sq_eq_zero_iff.mp h0.symm))

theorem totalExtraction_const {n : ℕ} (r : ℚ) :
    totalExtraction (fun _ : Fin n => r) = (n : ℚ) * r :=
  sum_const_fin r

theorem meanRate_const {n : ℕ} (hn : 0 < n) (r : ℚ) :
    meanRate (fun _ : Fin n => r) = r := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  unfold meanRate
  rw [totalExtraction_const, mul_div_cancel_left₀ r hn_pos.ne']

private theorem sum_update_eq {n : ℕ} (x : Fin n → ℚ) (i : Fin n) (v : ℚ) :
    (∑ j : Fin n, Function.update x i v j) = (∑ j : Fin n, x j) + (v - x i) := by
  calc
    (∑ j : Fin n, Function.update x i v j)
        = ∑ j : Fin n, (x j + if j = i then v - x i else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : j = i
          · subst j
            rw [Function.update_self, ite_eq_left (rfl : i = i)]
            ring
          · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
    _ = (∑ j : Fin n, x j) + (∑ j : Fin n, if j = i then v - x i else 0) :=
          Finset.sum_add_distrib
    _ = (∑ j : Fin n, x j) + (v - x i) :=
          congrArg ((∑ j : Fin n, x j) + ·) (Fintype.sum_ite_eq' i (fun _ : Fin n => v - x i))

theorem totalExtraction_update {n : ℕ} (x : Fin n → ℚ) (i : Fin n) (v : ℚ) :
    totalExtraction (Function.update x i v) = totalExtraction x + (v - x i) :=
  sum_update_eq x i v

theorem regulatedFitness_zero (p : HostParams) {n : ℕ} (i : Fin n) (x : Fin n → ℚ) :
    regulatedFitness p 0 i x = localFitness p i x := by
  simp [regulatedFitness]

theorem isRegulatedNash_zero_iff (p : HostParams) {n : ℕ} (x : Fin n → ℚ) :
    IsRegulatedNash p 0 x ↔ IsLocalNash p x := by
  simp [IsRegulatedNash, IsLocalNash, regulatedFitness_zero]

theorem regulatedEqRate_zero (p : HostParams) :
    regulatedEqRate p 0 = p.unconstrainedRate := by
  unfold regulatedEqRate rawEqRate HostParams.unconstrainedRate
  have hpos : 0 ≤ p.gain / p.privCost := (div_pos p.gain_pos p.privCost_pos).le
  simp only [zero_mul, sub_zero]
  exact max_eq_right hpos

theorem regulatedEqProfile_zero (n : ℕ) (p : HostParams) :
    regulatedEqProfile n p 0 = unconstrainedProfile n p := by
  funext _
  exact regulatedEqRate_zero p

theorem realizedPayoff_of_viable (p : HostParams) {n : ℕ} {i : Fin n} {x : Fin n → ℚ}
    (h : p.floor ≤ hostViability p x) :
    realizedPayoff p i x = localFitness p i x := by
  unfold realizedPayoff
  exact ite_eq_left h

theorem realizedPayoff_of_collapse (p : HostParams) {n : ℕ} {i : Fin n} {x : Fin n → ℚ}
    (h : hostViability p x < p.floor) :
    realizedPayoff p i x = 0 := by
  unfold realizedPayoff
  exact ite_eq_right (not_le_of_gt h)

theorem hostViability_le_of_profile_le (p : HostParams) {n : ℕ} {x y : Fin n → ℚ}
    (hle : ∀ i : Fin n, x i ≤ y i) :
    hostViability p y ≤ hostViability p x := by
  have hsum : totalExtraction x ≤ totalExtraction y :=
    Finset.sum_le_sum fun i _ => hle i
  have hdeg : hostDegradation p x ≤ hostDegradation p y :=
    mul_le_mul_of_nonneg_left hsum p.degrade_pos.le
  have hraw : rawHostViability p y ≤ rawHostViability p x := by
    unfold rawHostViability
    linarith
  unfold hostViability
  exact max_le (le_max_left 0 _) (hraw.trans (le_max_right 0 _))

theorem regulatedFitness_update_sub (p : HostParams) (γ : ℚ) {n : ℕ}
    (x : Fin n → ℚ) (i : Fin n) (v : ℚ) :
    regulatedFitness p γ i (Function.update x i v) - regulatedFitness p γ i x =
      (p.gain - γ * p.degrade) * (v - x i) - (p.privCost / 2) * (v ^ 2 - (x i) ^ 2) := by
  unfold regulatedFitness localFitness hostDegradation
  rw [Function.update_self, totalExtraction_update]
  ring

theorem regulatedFitness_update_sub_sq (p : HostParams) (γ : ℚ) {n : ℕ}
    (x : Fin n → ℚ) (i : Fin n) (v : ℚ) :
    regulatedFitness p γ i (Function.update x i v) - regulatedFitness p γ i x =
      (p.privCost / 2) * ((x i - rawEqRate p γ) ^ 2 - (v - rawEqRate p γ) ^ 2) := by
  rw [regulatedFitness_update_sub]
  have hr : p.privCost * rawEqRate p γ = p.gain - γ * p.degrade :=
    mul_div_cancel₀ (p.gain - γ * p.degrade) p.privCost_pos.ne'
  rw [← hr]
  ring

theorem localFitness_update_sub_sq (p : HostParams) {n : ℕ}
    (x : Fin n → ℚ) (i : Fin n) (v : ℚ) :
    localFitness p i (Function.update x i v) - localFitness p i x =
      (p.privCost / 2) * ((x i - p.unconstrainedRate) ^ 2 - (v - p.unconstrainedRate) ^ 2) := by
  have h := regulatedFitness_update_sub_sq p 0 x i v
  simpa only [regulatedFitness_zero, rawEqRate, zero_mul, sub_zero,
    HostParams.unconstrainedRate] using h

private theorem scalar_fitness_pos (p : HostParams) {t : ℚ}
    (hpos : 0 < t) (hle : t ≤ p.unconstrainedRate) :
    0 < p.gain * t - (p.privCost / 2) * t ^ 2 := by
  have hcx : p.privCost * t ≤ p.gain := by
    rw [mul_comm]
    exact (le_div_iff₀ p.privCost_pos).mp hle
  have hhalf : 0 < p.gain - (p.privCost / 2) * t := by
    have hcx_pos : 0 < p.privCost * t := mul_pos p.privCost_pos hpos
    have hrewrite : p.gain - (p.privCost / 2) * t =
        (p.gain - p.privCost * t) + (p.privCost * t) / 2 := by ring
    rw [hrewrite]
    linarith
  have hfac : p.gain * t - (p.privCost / 2) * t ^ 2 =
      t * (p.gain - (p.privCost / 2) * t) := by ring
  rw [hfac]
  exact mul_pos hpos hhalf

theorem localFitness_pos_of_pos_le_unconstrained (p : HostParams) {n : ℕ}
    {x : Fin n → ℚ} {i : Fin n} (hpos : 0 < x i) (hle : x i ≤ p.unconstrainedRate) :
    0 < localFitness p i x :=
  scalar_fitness_pos p hpos hle

private theorem scalar_fitness_lt_unconstrained (p : HostParams) {t : ℚ}
    (hne : t ≠ p.unconstrainedRate) :
    p.gain * t - (p.privCost / 2) * t ^ 2 <
      p.gain * p.unconstrainedRate - (p.privCost / 2) * p.unconstrainedRate ^ 2 := by
  have hc_half_pos : 0 < p.privCost / 2 := div_pos p.privCost_pos (by norm_num)
  have hr : p.privCost * p.unconstrainedRate = p.gain :=
    mul_div_cancel₀ p.gain p.privCost_pos.ne'
  have hdiff : (p.gain * p.unconstrainedRate - (p.privCost / 2) * p.unconstrainedRate ^ 2) -
      (p.gain * t - (p.privCost / 2) * t ^ 2) =
      (p.privCost / 2) * (t - p.unconstrainedRate) ^ 2 := by
    rw [← hr]
    ring
  have hsub_ne : t - p.unconstrainedRate ≠ 0 := fun h0 => hne (by linarith)
  have hpos : 0 < (p.privCost / 2) * (t - p.unconstrainedRate) ^ 2 :=
    mul_pos hc_half_pos (sq_pos_of_ne hsub_ne)
  linarith

/-! ## Section 3: Exact Nash Equilibrium Characterization -/

/-- For every subsystem count `n` and every feedback coupling `γ`,
`regulatedEqProfile n p γ` is the unique pure-strategy Nash equilibrium
of the feedback-regulated game on admissible profiles. -/
theorem regulated_nash_iff (p : HostParams) (γ : ℚ) {n : ℕ} (x : Fin n → ℚ) :
    IsRegulatedNash p γ x ↔ x = regulatedEqProfile n p γ := by
  have hc_half_pos : 0 < p.privCost / 2 := div_pos p.privCost_pos (by norm_num)
  constructor
  · rintro ⟨hadm, hne⟩
    funext i
    change x i = max 0 (rawEqRate p γ)
    by_cases hsign : 0 ≤ p.gain - γ * p.degrade
    · have hr_nonneg : 0 ≤ rawEqRate p γ := div_nonneg hsign p.privCost_pos.le
      rw [max_eq_right hr_nonneg]
      have hdev := hne i (rawEqRate p γ) hr_nonneg
      have hdiff := regulatedFitness_update_sub_sq p γ x i (rawEqRate p γ)
      have hzero : (rawEqRate p γ - rawEqRate p γ) ^ 2 = 0 := by ring
      rw [hzero, sub_zero] at hdiff
      have hsq_le : (p.privCost / 2) * (x i - rawEqRate p γ) ^ 2 ≤ 0 := by linarith
      have hprod_nonneg : 0 ≤ (p.privCost / 2) * (x i - rawEqRate p γ) ^ 2 :=
        mul_nonneg hc_half_pos.le (sq_nonneg (x i - rawEqRate p γ))
      have hprod_zero : (p.privCost / 2) * (x i - rawEqRate p γ) ^ 2 = 0 :=
        le_antisymm hsq_le hprod_nonneg
      have hsq_zero : (x i - rawEqRate p γ) ^ 2 = 0 :=
        (mul_eq_zero.mp hprod_zero).resolve_left hc_half_pos.ne'
      have hsub_zero : x i - rawEqRate p γ = 0 := sq_eq_zero_iff.mp hsq_zero
      linarith
    · have hsign_lt : p.gain - γ * p.degrade < 0 := lt_of_not_ge hsign
      have hr_neg : rawEqRate p γ < 0 := div_neg_of_neg_of_pos hsign_lt p.privCost_pos
      rw [max_eq_left hr_neg.le]
      have hdev := hne i 0 le_rfl
      have hdiff := regulatedFitness_update_sub p γ x i 0
      have hrewrite : (p.gain - γ * p.degrade) * (0 - x i) -
          (p.privCost / 2) * ((0 : ℚ) ^ 2 - (x i) ^ 2) =
          (-(p.gain - γ * p.degrade)) * x i + (p.privCost / 2) * (x i) ^ 2 := by ring
      rw [hrewrite] at hdiff
      have hterm1_nonneg : 0 ≤ (-(p.gain - γ * p.degrade)) * x i :=
        mul_nonneg (by linarith) (hadm i)
      have hterm2_nonneg : 0 ≤ (p.privCost / 2) * (x i) ^ 2 :=
        mul_nonneg hc_half_pos.le (sq_nonneg (x i))
      have hterm1_zero : (-(p.gain - γ * p.degrade)) * x i = 0 := by linarith
      have hcoeff_ne : -(p.gain - γ * p.degrade) ≠ 0 := by intro h0; linarith
      exact (mul_eq_zero.mp hterm1_zero).resolve_left hcoeff_ne
  · rintro rfl
    refine ⟨fun _ => le_max_left 0 _, ?_⟩
    intro i v hv
    by_cases hsign : 0 ≤ p.gain - γ * p.degrade
    · have hr_nonneg : 0 ≤ rawEqRate p γ := div_nonneg hsign p.privCost_pos.le
      have hxi : regulatedEqProfile n p γ i = rawEqRate p γ := max_eq_right hr_nonneg
      have hdiff := regulatedFitness_update_sub_sq p γ (regulatedEqProfile n p γ) i v
      rw [hxi] at hdiff
      have hneg : (p.privCost / 2) * ((rawEqRate p γ - rawEqRate p γ) ^ 2 -
          (v - rawEqRate p γ) ^ 2) = -((p.privCost / 2) * (v - rawEqRate p γ) ^ 2) := by ring
      rw [hneg] at hdiff
      have hnonneg : 0 ≤ (p.privCost / 2) * (v - rawEqRate p γ) ^ 2 :=
        mul_nonneg hc_half_pos.le (sq_nonneg (v - rawEqRate p γ))
      linarith
    · have hsign_lt : p.gain - γ * p.degrade < 0 := lt_of_not_ge hsign
      have hr_neg : rawEqRate p γ < 0 := div_neg_of_neg_of_pos hsign_lt p.privCost_pos
      have hxi : regulatedEqProfile n p γ i = 0 := max_eq_left hr_neg.le
      have hdiff := regulatedFitness_update_sub p γ (regulatedEqProfile n p γ) i v
      rw [hxi] at hdiff
      have hrewrite : (p.gain - γ * p.degrade) * (v - 0) -
          (p.privCost / 2) * (v ^ 2 - (0 : ℚ) ^ 2) =
          (p.gain - γ * p.degrade) * v - (p.privCost / 2) * v ^ 2 := by ring
      rw [hrewrite] at hdiff
      have hterm1 : (p.gain - γ * p.degrade) * v ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsign_lt.le hv
      have hterm2 : 0 ≤ (p.privCost / 2) * v ^ 2 :=
        mul_nonneg hc_half_pos.le (sq_nonneg v)
      linarith

/-- `unconstrainedProfile n p` is the unique Nash equilibrium of unconstrained
local optimizers (`γ = 0`). -/
theorem unconstrained_nash_iff (p : HostParams) {n : ℕ} (x : Fin n → ℚ) :
    IsLocalNash p x ↔ x = unconstrainedProfile n p := by
  rw [← isRegulatedNash_zero_iff, regulated_nash_iff, regulatedEqProfile_zero]

/-! ## Section 4: Dominant Local Extraction and Strict Local-Global Divergence -/

/-- **Dominant Local Extraction**:
For any profile `x` and subsystem `i`, unilateral deviation directly to
`p.unconstrainedRate` from any other rate strictly increases `localFitness`,
and every unilateral increase `x i < v ≤ p.unconstrainedRate` strictly increases
`localFitness` independently of all other subsystems. -/
theorem dominant_local_extraction (p : HostParams) {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    (x i ≠ p.unconstrainedRate →
      localFitness p i x < localFitness p i (Function.update x i p.unconstrainedRate)) ∧
    (∀ v : ℚ, x i < v → v ≤ p.unconstrainedRate →
      localFitness p i x < localFitness p i (Function.update x i v)) := by
  have hc_half_pos : 0 < p.privCost / 2 := div_pos p.privCost_pos (by norm_num)
  constructor
  · intro hne
    have hdiff := localFitness_update_sub_sq p x i p.unconstrainedRate
    have hzero : (p.unconstrainedRate - p.unconstrainedRate) ^ 2 = 0 := by ring
    rw [hzero, sub_zero] at hdiff
    have hsub_ne : x i - p.unconstrainedRate ≠ 0 := fun h0 => hne (by linarith)
    have hpos : 0 < (p.privCost / 2) * (x i - p.unconstrainedRate) ^ 2 :=
      mul_pos hc_half_pos (sq_pos_of_ne hsub_ne)
    linarith
  · intro v hlt hle
    have hdiff := localFitness_update_sub_sq p x i v
    have hfac : (x i - p.unconstrainedRate) ^ 2 - (v - p.unconstrainedRate) ^ 2 =
        (v - x i) * ((p.unconstrainedRate - x i) + (p.unconstrainedRate - v)) := by ring
    rw [hfac] at hdiff
    have h1 : 0 < v - x i := by linarith
    have h2 : 0 < (p.unconstrainedRate - x i) + (p.unconstrainedRate - v) := by linarith
    have hpos : 0 < (p.privCost / 2) *
        ((v - x i) * ((p.unconstrainedRate - x i) + (p.unconstrainedRate - v))) :=
      mul_pos hc_half_pos (mul_pos h1 h2)
    linarith

theorem coordinatedRate_pos {n : ℕ} (hn : 1 ≤ n) (p : HostParams) :
    0 < coordinatedRate n p := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  exact div_pos p.margin_pos (mul_pos (mul_pos (by norm_num) hn_pos) p.degrade_pos)

theorem hostViability_coordinatedProfile {n : ℕ} (hn : 1 ≤ n) (p : HostParams) :
    hostViability p (coordinatedProfile n p) = (p.capacity + p.floor) / 2 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2nd_ne : 2 * (n : ℚ) * p.degrade ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) hn_pos) p.degrade_pos).ne'
  have hraw : rawHostViability p (coordinatedProfile n p) = (p.capacity + p.floor) / 2 := by
    unfold rawHostViability hostDegradation coordinatedProfile coordinatedRate HostParams.margin
    rw [totalExtraction_const]
    have hcancel : (2 * (n : ℚ) * p.degrade) *
        ((p.capacity - p.floor) / (2 * (n : ℚ) * p.degrade)) = p.capacity - p.floor :=
      mul_div_cancel₀ (p.capacity - p.floor) h2nd_ne
    have h2 : 2 * (p.degrade * ((n : ℚ) *
        ((p.capacity - p.floor) / (2 * (n : ℚ) * p.degrade)))) = p.capacity - p.floor := by
      calc
        2 * (p.degrade * ((n : ℚ) * ((p.capacity - p.floor) / (2 * (n : ℚ) * p.degrade))))
            = (2 * (n : ℚ) * p.degrade) *
                ((p.capacity - p.floor) / (2 * (n : ℚ) * p.degrade)) := by ring
        _ = p.capacity - p.floor := hcancel
    have hmul : p.degrade * ((n : ℚ) * ((p.capacity - p.floor) / (2 * (n : ℚ) * p.degrade))) =
        (p.capacity - p.floor) / 2 := by linarith
    rw [hmul]
    ring
  unfold hostViability
  rw [hraw]
  exact max_eq_right (by linarith [p.floor_pos, p.floor_lt_capacity])

theorem floor_lt_hostViability_coordinatedProfile {n : ℕ} (hn : 1 ≤ n) (p : HostParams) :
    p.floor < hostViability p (coordinatedProfile n p) := by
  rw [hostViability_coordinatedProfile hn p]
  linarith [p.floor_lt_capacity]

theorem hostViability_unconstrained_eq_zero {n : ℕ} (p : HostParams)
    (hoverload : p.capacity ≤ (n : ℚ) * p.degrade * p.unconstrainedRate) :
    hostViability p (unconstrainedProfile n p) = 0 := by
  unfold hostViability rawHostViability hostDegradation unconstrainedProfile
  rw [totalExtraction_const]
  have hcomm : p.degrade * ((n : ℚ) * p.unconstrainedRate) =
      (n : ℚ) * p.degrade * p.unconstrainedRate := by ring
  exact max_eq_left (by linarith)

theorem hostViability_unconstrained_lt_floor {n : ℕ} (p : HostParams)
    (hcollapse : p.margin < (n : ℚ) * p.degrade * p.unconstrainedRate) :
    hostViability p (unconstrainedProfile n p) < p.floor := by
  unfold hostViability rawHostViability hostDegradation unconstrainedProfile
  rw [totalExtraction_const]
  have hcomm : p.degrade * ((n : ℚ) * p.unconstrainedRate) =
      (n : ℚ) * p.degrade * p.unconstrainedRate := by ring
  have hraw_lt : p.capacity - p.degrade * ((n : ℚ) * p.unconstrainedRate) < p.floor := by
    unfold HostParams.margin at hcollapse
    linarith
  exact max_lt_iff.mpr ⟨p.floor_pos, hraw_lt⟩

theorem coordinatedRate_lt_unconstrained {n : ℕ} (hn : 1 ≤ n) (p : HostParams)
    (hcollapse : p.margin < (n : ℚ) * p.degrade * p.unconstrainedRate) :
    coordinatedRate n p < p.unconstrainedRate := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 2 * (n : ℚ) * p.degrade :=
    mul_pos (mul_pos (by norm_num) hn_pos) p.degrade_pos
  unfold coordinatedRate
  rw [div_lt_iff₀ hden]
  have hpos_rhs : 0 < (n : ℚ) * p.degrade * p.unconstrainedRate :=
    mul_pos (mul_pos hn_pos p.degrade_pos) p.unconstrainedRate_pos
  have hcomm : p.unconstrainedRate * (2 * (n : ℚ) * p.degrade) =
      2 * ((n : ℚ) * p.degrade * p.unconstrainedRate) := by ring
  linarith

/-- **Strict Local-Global Divergence ("Organism vs. Tumor")**:
For every subsystem count `n ≥ 2` and every coupled host parameter tuple in the
overload regime (`p.capacity ≤ n * p.degrade * p.unconstrainedRate`):
1. `unconstrainedProfile n p` is the unique Nash equilibrium of unconstrained
   local optimizers.
2. That equilibrium drives whole-system viability to complete collapse (`0`),
   strictly below the positive survival floor `p.floor`.
3. The coordinated bounded profile `coordinatedProfile n p` is admissible,
   strictly generative (`0 < x i` for all `i`), and maintains whole-system
   viability strictly above `p.floor`.
4. Every subsystem at the coordinated profile still has a strict myopic
   unilateral incentive to defect to `p.unconstrainedRate`.
5. Once host collapse feeds back into subsystem survival, `coordinatedProfile n p`
   strictly Pareto-dominates `unconstrainedProfile n p` for every subsystem under
   both threshold-gated survival (`realizedPayoff`) and smooth multiplicative
   coupling (`viabilityWeightedPayoff`). -/
theorem local_optimum_destroys_global_viability {n : ℕ} (hn : 2 ≤ n) (p : HostParams)
    (hoverload : p.capacity ≤ (n : ℚ) * p.degrade * p.unconstrainedRate) :
    (IsLocalNash p (unconstrainedProfile n p) ∧
      ∀ x : Fin n → ℚ, IsLocalNash p x → x = unconstrainedProfile n p) ∧
    (hostViability p (unconstrainedProfile n p) = 0 ∧
      hostViability p (unconstrainedProfile n p) < p.floor) ∧
    (Admissible (coordinatedProfile n p) ∧
      (∀ i : Fin n, 0 < coordinatedProfile n p i) ∧
      p.floor < hostViability p (coordinatedProfile n p)) ∧
    (∀ i : Fin n, localFitness p i (coordinatedProfile n p) <
      localFitness p i (Function.update (coordinatedProfile n p) i p.unconstrainedRate)) ∧
    ((∀ i : Fin n, realizedPayoff p i (unconstrainedProfile n p) <
        realizedPayoff p i (coordinatedProfile n p)) ∧
      (∀ i : Fin n, viabilityWeightedPayoff p i (unconstrainedProfile n p) <
        viabilityWeightedPayoff p i (coordinatedProfile n p))) := by
  have hn1 : 1 ≤ n := by omega
  have hcollapse : p.margin < (n : ℚ) * p.degrade * p.unconstrainedRate := by
    unfold HostParams.margin
    linarith [p.floor_pos]
  have h_nash_eq : IsLocalNash p (unconstrainedProfile n p) :=
    (unconstrained_nash_iff p (unconstrainedProfile n p)).mpr rfl
  have h_nash_uniq : ∀ x : Fin n → ℚ, IsLocalNash p x → x = unconstrainedProfile n p :=
    fun x hx => (unconstrained_nash_iff p x).mp hx
  have h_viab_zero : hostViability p (unconstrainedProfile n p) = 0 :=
    hostViability_unconstrained_eq_zero p hoverload
  have h_viab_below : hostViability p (unconstrainedProfile n p) < p.floor := by
    rw [h_viab_zero]
    exact p.floor_pos
  have h_coord_pos : ∀ i : Fin n, 0 < coordinatedProfile n p i := fun _ =>
    coordinatedRate_pos hn1 p
  have h_coord_adm : Admissible (coordinatedProfile n p) := fun i => (h_coord_pos i).le
  have h_coord_viab : p.floor < hostViability p (coordinatedProfile n p) :=
    floor_lt_hostViability_coordinatedProfile hn1 p
  have h_rate_lt : coordinatedRate n p < p.unconstrainedRate :=
    coordinatedRate_lt_unconstrained hn1 p hcollapse
  have h_defect : ∀ i : Fin n, localFitness p i (coordinatedProfile n p) <
      localFitness p i (Function.update (coordinatedProfile n p) i p.unconstrainedRate) :=
    fun i => (dominant_local_extraction p (coordinatedProfile n p) i).1 (ne_of_lt h_rate_lt)
  have h_coord_fit_pos : ∀ i : Fin n, 0 < localFitness p i (coordinatedProfile n p) :=
    fun i => localFitness_pos_of_pos_le_unconstrained p (h_coord_pos i) h_rate_lt.le
  have h_pareto_realized : ∀ i : Fin n,
      realizedPayoff p i (unconstrainedProfile n p) <
        realizedPayoff p i (coordinatedProfile n p) := by
    intro i
    rw [realizedPayoff_of_collapse p h_viab_below, realizedPayoff_of_viable p h_coord_viab.le]
    exact h_coord_fit_pos i
  have h_pareto_weighted : ∀ i : Fin n,
      viabilityWeightedPayoff p i (unconstrainedProfile n p) <
        viabilityWeightedPayoff p i (coordinatedProfile n p) := by
    intro i
    unfold viabilityWeightedPayoff
    rw [h_viab_zero, zero_mul]
    exact mul_pos (p.floor_pos.trans h_coord_viab) (h_coord_fit_pos i)
  exact ⟨⟨h_nash_eq, h_nash_uniq⟩, ⟨h_viab_zero, h_viab_below⟩,
    ⟨h_coord_adm, h_coord_pos, h_coord_viab⟩, h_defect,
    ⟨h_pareto_realized, h_pareto_weighted⟩⟩

/-- Non-vacuity family: for every `n ≥ 2` and every choice of positive private
cost `c`, degradation rate `d`, survival floor `V_floor`, and reserve margin `m`,
there is an explicit `HostParams` satisfying the overload condition of
`local_optimum_destroys_global_viability`. -/
theorem exists_overload_system_for_all_n {n : ℕ} (hn : 2 ≤ n)
    {c d V_floor m : ℚ} (hc : 0 < c) (hd : 0 < d) (hV : 0 < V_floor) (hm : 0 < m) :
    ∃ p : HostParams,
      p.privCost = c ∧ p.degrade = d ∧ p.floor = V_floor ∧ p.capacity = V_floor + m ∧
      p.capacity ≤ (n : ℚ) * p.degrade * p.unconstrainedRate := by
  let K : ℚ := V_floor + m
  have hK : 0 < K := by dsimp [K]; linarith
  let b : ℚ := c * (K / d)
  have hb : 0 < b := mul_pos hc (div_pos hK hd)
  refine ⟨⟨b, c, d, K, V_floor, hb, hc, hd, hV, by dsimp [K]; linarith⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  change K ≤ (n : ℚ) * d * (b / c)
  have hbc : d * (b / c) = K := by
    dsimp [b]
    rw [mul_div_cancel_left₀ (K / d) hc.ne', mul_div_cancel₀ K hd.ne']
  have hmul : (n : ℚ) * d * (b / c) = (n : ℚ) * K := by
    calc
      (n : ℚ) * d * (b / c) = (n : ℚ) * (d * (b / c)) := by ring
      _ = (n : ℚ) * K := by rw [hbc]
  rw [hmul]
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (1 : ℚ) ≤ (n : ℚ) := by linarith
  have hle : (1 : ℚ) * K ≤ (n : ℚ) * K := mul_le_mul_of_nonneg_right h1 hK.le
  simpa only [one_mul] using hle

/-- Even in the weaker partial-collapse regime
`p.margin < n * p.degrade * p.unconstrainedRate` (where unconstrained viability
may remain positive yet still falls below `p.floor`), the coordinated bounded
profile strictly restores host viability above `p.floor` and strictly
Pareto-dominates the unconstrained Nash equilibrium in realized survival payoff. -/
theorem partial_collapse_divergence {n : ℕ} (hn : 1 ≤ n) (p : HostParams)
    (hcollapse : p.margin < (n : ℚ) * p.degrade * p.unconstrainedRate) :
    hostViability p (unconstrainedProfile n p) < p.floor ∧
    p.floor < hostViability p (coordinatedProfile n p) ∧
    (∀ i : Fin n, localFitness p i (coordinatedProfile n p) <
      localFitness p i (Function.update (coordinatedProfile n p) i p.unconstrainedRate)) ∧
    (∀ i : Fin n, realizedPayoff p i (unconstrainedProfile n p) <
      realizedPayoff p i (coordinatedProfile n p)) := by
  have h_below : hostViability p (unconstrainedProfile n p) < p.floor :=
    hostViability_unconstrained_lt_floor p hcollapse
  have h_above : p.floor < hostViability p (coordinatedProfile n p) :=
    floor_lt_hostViability_coordinatedProfile hn p
  have h_rate_lt : coordinatedRate n p < p.unconstrainedRate :=
    coordinatedRate_lt_unconstrained hn p hcollapse
  have h_coord_pos : 0 < coordinatedRate n p := coordinatedRate_pos hn p
  refine ⟨h_below, h_above, ?_, ?_⟩
  · intro i
    exact (dominant_local_extraction p (coordinatedProfile n p) i).1 (ne_of_lt h_rate_lt)
  · intro _
    rw [realizedPayoff_of_collapse p h_below, realizedPayoff_of_viable p h_above.le]
    exact scalar_fitness_pos p h_coord_pos h_rate_lt.le

/-! ## Section 5: Non-Equivalence of Persistence, Complexity, and Systemic Goodness -/

/-- **Non-Equivalence of Local Persistence, Complexity, and Systemic Goodness**:
For every host parameter tuple `p` and every initial subsystem count `n₁ ≥ 1`,
there exists a state transition `s₁ ↦ s₂` with `s₁.count = n₁` that strictly
increases:
- subsystem count / structural complexity (`s₁.count < s₂.count`),
- every subsystem's local replication rate and the mean replication rate,
- every subsystem's local persistence / private fitness (from strictly positive
  baseline to strictly higher local fitness), and
- aggregate local fitness (`totalLocalFitness`),
while strictly decreasing whole-system viability from strictly above `p.floor`
to complete collapse (`0 < p.floor`) and strictly reducing realized survival
payoff for every subsystem. -/
theorem local_persistence_and_complexity_do_not_entail_global_good
    (p : HostParams) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∃ s₁ s₂ : SystemState,
      s₁.count = n₁ ∧
      s₁.count < s₂.count ∧
      (∀ i : Fin s₁.count, ∀ j : Fin s₂.count, s₁.profile i < s₂.profile j) ∧
      meanRate s₁.profile < meanRate s₂.profile ∧
      (∀ i : Fin s₁.count, ∀ j : Fin s₂.count,
        0 < localFitness p i s₁.profile ∧
        localFitness p i s₁.profile < localFitness p j s₂.profile) ∧
      totalLocalFitness p s₁.profile < totalLocalFitness p s₂.profile ∧
      p.floor < hostViability p s₁.profile ∧
      hostViability p s₂.profile = 0 ∧
      hostViability p s₂.profile < p.floor ∧
      hostViability p s₂.profile < hostViability p s₁.profile ∧
      (∀ i : Fin s₁.count, ∀ j : Fin s₂.count,
        realizedPayoff p j s₂.profile < realizedPayoff p i s₁.profile) := by
  let r₁ : ℚ := min (p.unconstrainedRate / 2) (coordinatedRate n₁ p)
  have hr₁_pos : 0 < r₁ :=
    lt_min_iff.mpr ⟨div_pos p.unconstrainedRate_pos (by norm_num), coordinatedRate_pos hn₁ p⟩
  have hr₁_le_half : r₁ ≤ p.unconstrainedRate / 2 := min_le_left _ _
  have hr₁_le_coord : r₁ ≤ coordinatedRate n₁ p := min_le_right _ _
  have hr₁_lt_opt : r₁ < p.unconstrainedRate := by linarith [p.unconstrainedRate_pos]
  have hstep_pos : 0 < p.degrade * p.unconstrainedRate :=
    mul_pos p.degrade_pos p.unconstrainedRate_pos
  obtain ⟨n₂, hn₂_gt⟩ :=
    exists_nat_gt (max (n₁ : ℚ) (p.capacity / (p.degrade * p.unconstrainedRate)))
  have hn₁_lt_n₂_q : (n₁ : ℚ) < (n₂ : ℚ) := lt_of_le_of_lt (le_max_left _ _) hn₂_gt
  have hn₁_lt_n₂ : n₁ < n₂ := Nat.cast_lt.mp hn₁_lt_n₂_q
  have hn₂_pos : 0 < n₂ := by omega
  have hcap_div_lt : p.capacity / (p.degrade * p.unconstrainedRate) < (n₂ : ℚ) :=
    lt_of_le_of_lt (le_max_right _ _) hn₂_gt
  have hcap_le : p.capacity ≤ (n₂ : ℚ) * p.degrade * p.unconstrainedRate := by
    have h1 : p.capacity < (n₂ : ℚ) * (p.degrade * p.unconstrainedRate) :=
      (div_lt_iff₀ hstep_pos).mp hcap_div_lt
    have hassoc : (n₂ : ℚ) * (p.degrade * p.unconstrainedRate) =
        (n₂ : ℚ) * p.degrade * p.unconstrainedRate := by ring
    linarith
  let s₁ : SystemState := ⟨n₁, fun _ => r₁, fun _ => hr₁_pos.le⟩
  let s₂ : SystemState := ⟨n₂, unconstrainedProfile n₂ p, fun _ => p.unconstrainedRate_pos.le⟩
  have hs₁_viab : p.floor < hostViability p s₁.profile := by
    change p.floor < hostViability p (fun _ : Fin n₁ => r₁)
    exact lt_of_lt_of_le (floor_lt_hostViability_coordinatedProfile hn₁ p)
      (hostViability_le_of_profile_le p (x := fun _ : Fin n₁ => r₁)
        (y := coordinatedProfile n₁ p) (fun _ => hr₁_le_coord))
  have hs₂_viab_zero : hostViability p s₂.profile = 0 := by
    change hostViability p (unconstrainedProfile n₂ p) = 0
    exact hostViability_unconstrained_eq_zero p hcap_le
  have hs₂_viab_below : hostViability p s₂.profile < p.floor := by
    rw [hs₂_viab_zero]
    exact p.floor_pos
  have hf₁_pos : 0 < p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2 :=
    scalar_fitness_pos p hr₁_pos hr₁_lt_opt.le
  have hf₁_lt_f₂ : p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2 <
      p.gain * p.unconstrainedRate - (p.privCost / 2) * p.unconstrainedRate ^ 2 :=
    scalar_fitness_lt_unconstrained p (ne_of_lt hr₁_lt_opt)
  refine ⟨s₁, s₂, rfl, hn₁_lt_n₂, ?_, ?_, ?_, ?_, hs₁_viab, hs₂_viab_zero,
    hs₂_viab_below, hs₂_viab_below.trans hs₁_viab, ?_⟩
  · intro _ _
    exact hr₁_lt_opt
  · change meanRate (fun _ : Fin n₁ => r₁) < meanRate (fun _ : Fin n₂ => p.unconstrainedRate)
    rw [meanRate_const (by omega : 0 < n₁), meanRate_const hn₂_pos]
    exact hr₁_lt_opt
  · intro _ _
    exact ⟨hf₁_pos, hf₁_lt_f₂⟩
  · have htot₁ : totalLocalFitness p s₁.profile =
        (n₁ : ℚ) * (p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2) := by
      change (∑ _ : Fin n₁, (p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2)) = _
      exact sum_const_fin _
    have htot₂ : totalLocalFitness p s₂.profile =
        (n₂ : ℚ) * (p.gain * p.unconstrainedRate - (p.privCost / 2) * p.unconstrainedRate ^ 2) := by
      change (∑ _ : Fin n₂,
        (p.gain * p.unconstrainedRate - (p.privCost / 2) * p.unconstrainedRate ^ 2)) = _
      exact sum_const_fin _
    rw [htot₁, htot₂]
    have hstep1 : (n₁ : ℚ) * (p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2) <
        (n₂ : ℚ) * (p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2) :=
      mul_lt_mul_of_pos_right hn₁_lt_n₂_q hf₁_pos
    have hstep2 : (n₂ : ℚ) * (p.gain * r₁ - (p.privCost / 2) * r₁ ^ 2) <
        (n₂ : ℚ) * (p.gain * p.unconstrainedRate - (p.privCost / 2) * p.unconstrainedRate ^ 2) :=
      mul_lt_mul_of_pos_left hf₁_lt_f₂ (Nat.cast_pos.mpr hn₂_pos)
    exact hstep1.trans hstep2
  · intro _ _
    rw [realizedPayoff_of_collapse p hs₂_viab_below, realizedPayoff_of_viable p hs₁_viab.le]
    exact hf₁_pos

/-- No sound universal rule can infer non-decreasing whole-system viability from
simultaneous strict increases in subsystem count, local replication rate, and
local private fitness. -/
theorem no_monotone_entailment_from_persistence_and_complexity (p : HostParams) :
    ¬ (∀ s₁ s₂ : SystemState,
      s₁.count < s₂.count →
      (∀ i : Fin s₁.count, ∀ j : Fin s₂.count, s₁.profile i < s₂.profile j) →
      (∀ i : Fin s₁.count, ∀ j : Fin s₂.count,
        localFitness p i s₁.profile < localFitness p j s₂.profile) →
      hostViability p s₁.profile ≤ hostViability p s₂.profile) := by
  intro hmono
  obtain ⟨s₁, s₂, _, hcnt, hrate, _, hfit, _, _, _, _, hviab_lt, _⟩ :=
    local_persistence_and_complexity_do_not_entail_global_good p (le_refl 1)
  have hle := hmono s₁ s₂ hcnt hrate (fun i j => (hfit i j).2)
  linarith

/-- Converse separation: increasing structural complexity (`n₁ < n₂`) does not
inherently degrade whole-system viability. Scaling per-subsystem extraction within
a shared safe host budget preserves identical viability strictly above `p.floor`
while keeping every subsystem strictly active and locally generative. -/
theorem complexity_growth_compatible_with_viability (p : HostParams)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hgt : n₁ < n₂) :
    ∃ s₁ s₂ : SystemState,
      s₁.count = n₁ ∧ s₂.count = n₂ ∧ s₁.count < s₂.count ∧
      (∀ i : Fin s₁.count, 0 < s₁.profile i ∧ 0 < localFitness p i s₁.profile) ∧
      (∀ j : Fin s₂.count, 0 < s₂.profile j ∧ 0 < localFitness p j s₂.profile) ∧
      p.floor < hostViability p s₁.profile ∧
      hostViability p s₁.profile = hostViability p s₂.profile := by
  have hn₁_pos : (0 : ℚ) < (n₁ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hn₂_pos : (0 : ℚ) < (n₂ : ℚ) := Nat.cast_pos.mpr (by omega)
  let T : ℚ := min (p.margin / (2 * p.degrade)) ((n₁ : ℚ) * p.unconstrainedRate)
  have hT_pos : 0 < T :=
    lt_min_iff.mpr ⟨div_pos p.margin_pos (mul_pos (by norm_num) p.degrade_pos),
      mul_pos hn₁_pos p.unconstrainedRate_pos⟩
  have hT_le_cap : T ≤ p.margin / (2 * p.degrade) := min_le_left _ _
  have hT_le_n1 : T ≤ (n₁ : ℚ) * p.unconstrainedRate := min_le_right _ _
  have hn12 : (n₁ : ℚ) ≤ (n₂ : ℚ) := Nat.cast_le.mpr hgt.le
  have hT_le_n2 : T ≤ (n₂ : ℚ) * p.unconstrainedRate :=
    hT_le_n1.trans (mul_le_mul_of_nonneg_right hn12 p.unconstrainedRate_pos.le)
  let r₁ : ℚ := T / (n₁ : ℚ)
  let r₂ : ℚ := T / (n₂ : ℚ)
  have hr₁_pos : 0 < r₁ := div_pos hT_pos hn₁_pos
  have hr₂_pos : 0 < r₂ := div_pos hT_pos hn₂_pos
  have hr₁_le : r₁ ≤ p.unconstrainedRate :=
    (div_le_iff₀ hn₁_pos).mpr (by rw [mul_comm]; exact hT_le_n1)
  have hr₂_le : r₂ ≤ p.unconstrainedRate :=
    (div_le_iff₀ hn₂_pos).mpr (by rw [mul_comm]; exact hT_le_n2)
  let s₁ : SystemState := ⟨n₁, fun _ => r₁, fun _ => hr₁_pos.le⟩
  let s₂ : SystemState := ⟨n₂, fun _ => r₂, fun _ => hr₂_pos.le⟩
  have htot₁ : totalExtraction s₁.profile = T := by
    change totalExtraction (fun _ : Fin n₁ => r₁) = T
    rw [totalExtraction_const]
    exact mul_div_cancel₀ T hn₁_pos.ne'
  have htot₂ : totalExtraction s₂.profile = T := by
    change totalExtraction (fun _ : Fin n₂ => r₂) = T
    rw [totalExtraction_const]
    exact mul_div_cancel₀ T hn₂_pos.ne'
  have hdeg_le : p.degrade * T ≤ p.margin / 2 := by
    have hmul : T * (2 * p.degrade) ≤ p.margin :=
      (le_div_iff₀ (mul_pos (by norm_num) p.degrade_pos)).mp hT_le_cap
    have hcomm : T * (2 * p.degrade) = 2 * (p.degrade * T) := by ring
    linarith
  have hviab₁ : p.floor < hostViability p s₁.profile := by
    unfold hostViability rawHostViability hostDegradation
    rw [htot₁]
    have hraw_gt : p.floor < p.capacity - p.degrade * T := by
      unfold HostParams.margin at hdeg_le
      linarith [p.floor_lt_capacity]
    exact lt_of_lt_of_le hraw_gt (le_max_right 0 _)
  have hviab_eq : hostViability p s₁.profile = hostViability p s₂.profile := by
    unfold hostViability rawHostViability hostDegradation
    rw [htot₁, htot₂]
  refine ⟨s₁, s₂, rfl, rfl, hgt, ?_, ?_, hviab₁, hviab_eq⟩
  · intro _
    exact ⟨hr₁_pos, scalar_fitness_pos p hr₁_pos hr₁_le⟩
  · intro _
    exact ⟨hr₂_pos, scalar_fitness_pos p hr₂_pos hr₂_le⟩

/-- Bidirectional separation: in the collapse regime, decreasing every subsystem's
local extraction rate and private local fitness strictly increases both
whole-system viability and realized survival payoff for every subsystem. -/
theorem local_restraint_increases_global_viability_and_survival {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (hcollapse : p.margin < (n : ℚ) * p.degrade * p.unconstrainedRate) :
    (∀ i : Fin n, coordinatedProfile n p i < unconstrainedProfile n p i) ∧
    (∀ i : Fin n, localFitness p i (coordinatedProfile n p) <
      localFitness p i (unconstrainedProfile n p)) ∧
    hostViability p (unconstrainedProfile n p) < hostViability p (coordinatedProfile n p) ∧
    (∀ i : Fin n, realizedPayoff p i (unconstrainedProfile n p) <
      realizedPayoff p i (coordinatedProfile n p)) := by
  have hdiv := partial_collapse_divergence hn p hcollapse
  have h_rate_lt : coordinatedRate n p < p.unconstrainedRate :=
    coordinatedRate_lt_unconstrained hn p hcollapse
  refine ⟨fun _ => h_rate_lt, ?_, hdiv.1.trans hdiv.2.1, hdiv.2.2.2⟩
  intro _
  exact scalar_fitness_lt_unconstrained p (ne_of_lt h_rate_lt)

/-! ## Section 6: Coupled-Constraint Restoration Threshold and Lagrangian Optimality -/

private theorem rawEqRate_sub_safeRate {n : ℕ} (hn : 1 ≤ n) (p : HostParams) (γ : ℚ) :
    rawEqRate p γ - p.margin / ((n : ℚ) * p.degrade) =
      (p.degrade / p.privCost) * (restorationThreshold n p - γ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hc_ne : p.privCost ≠ 0 := p.privCost_pos.ne'
  have hd_ne : p.degrade ≠ 0 := p.degrade_pos.ne'
  have hnd_ne : (n : ℚ) * p.degrade ≠ 0 := (mul_pos hn_pos p.degrade_pos).ne'
  have hnd2_ne : (n : ℚ) * p.degrade ^ 2 ≠ 0 :=
    (mul_pos hn_pos (pow_pos p.degrade_pos 2)).ne'
  let D : ℚ := p.privCost * ((n : ℚ) * p.degrade ^ 2)
  have hD_ne : D ≠ 0 :=
    (mul_pos p.privCost_pos (mul_pos hn_pos (pow_pos p.degrade_pos 2))).ne'
  apply mul_left_cancel₀ hD_ne
  have h1 : D * rawEqRate p γ = ((n : ℚ) * p.degrade ^ 2) * (p.gain - γ * p.degrade) := by
    dsimp [D, rawEqRate]
    calc
      p.privCost * ((n : ℚ) * p.degrade ^ 2) * ((p.gain - γ * p.degrade) / p.privCost)
          = ((n : ℚ) * p.degrade ^ 2) *
              (p.privCost * ((p.gain - γ * p.degrade) / p.privCost)) := by ring
      _ = ((n : ℚ) * p.degrade ^ 2) * (p.gain - γ * p.degrade) := by
            rw [mul_div_cancel₀ _ hc_ne]
  have h2 : D * (p.margin / ((n : ℚ) * p.degrade)) = p.privCost * p.degrade * p.margin := by
    dsimp [D]
    calc
      p.privCost * ((n : ℚ) * p.degrade ^ 2) * (p.margin / ((n : ℚ) * p.degrade))
          = (p.privCost * p.degrade) *
              (((n : ℚ) * p.degrade) * (p.margin / ((n : ℚ) * p.degrade))) := by ring
      _ = p.privCost * p.degrade * p.margin := by
            rw [mul_div_cancel₀ _ hnd_ne]
  have h3 : D * (p.degrade / p.privCost) = (n : ℚ) * p.degrade ^ 2 * p.degrade := by
    dsimp [D]
    calc
      p.privCost * ((n : ℚ) * p.degrade ^ 2) * (p.degrade / p.privCost)
          = ((n : ℚ) * p.degrade ^ 2) * (p.privCost * (p.degrade / p.privCost)) := by ring
      _ = (n : ℚ) * p.degrade ^ 2 * p.degrade := by
            rw [mul_div_cancel₀ _ hc_ne]
  have h4 : ((n : ℚ) * p.degrade ^ 2 * p.degrade) * (p.gain / p.degrade) =
      ((n : ℚ) * p.degrade ^ 2) * p.gain := by
    calc
      ((n : ℚ) * p.degrade ^ 2 * p.degrade) * (p.gain / p.degrade)
          = ((n : ℚ) * p.degrade ^ 2) * (p.degrade * (p.gain / p.degrade)) := by ring
      _ = ((n : ℚ) * p.degrade ^ 2) * p.gain := by
            rw [mul_div_cancel₀ _ hd_ne]
  have h5 : ((n : ℚ) * p.degrade ^ 2 * p.degrade) *
      (p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2)) =
      p.privCost * p.degrade * p.margin := by
    calc
      ((n : ℚ) * p.degrade ^ 2 * p.degrade) *
          (p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2))
          = p.degrade * (((n : ℚ) * p.degrade ^ 2) *
              (p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2))) := by ring
      _ = p.degrade * (p.privCost * p.margin) := by
            rw [mul_div_cancel₀ _ hnd2_ne]
      _ = p.privCost * p.degrade * p.margin := by ring
  have hLHS : D * (rawEqRate p γ - p.margin / ((n : ℚ) * p.degrade)) =
      ((n : ℚ) * p.degrade ^ 2) * (p.gain - γ * p.degrade) -
        p.privCost * p.degrade * p.margin := by
    rw [mul_sub, h1, h2]
  have hRHS : D * ((p.degrade / p.privCost) * (restorationThreshold n p - γ)) =
      ((n : ℚ) * p.degrade ^ 2) * (p.gain - γ * p.degrade) -
        p.privCost * p.degrade * p.margin := by
    unfold restorationThreshold
    calc
      D * ((p.degrade / p.privCost) *
          (p.gain / p.degrade - p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2) - γ))
          = (D * (p.degrade / p.privCost)) *
              (p.gain / p.degrade - p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2) - γ) := by
            ring
      _ = ((n : ℚ) * p.degrade ^ 2 * p.degrade) *
              (p.gain / p.degrade - p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2) - γ) := by
            rw [h3]
      _ = ((n : ℚ) * p.degrade ^ 2 * p.degrade) * (p.gain / p.degrade) -
          ((n : ℚ) * p.degrade ^ 2 * p.degrade) *
            (p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2)) -
          ((n : ℚ) * p.degrade ^ 2 * p.degrade) * γ := by
            ring
      _ = ((n : ℚ) * p.degrade ^ 2) * p.gain - p.privCost * p.degrade * p.margin -
          ((n : ℚ) * p.degrade ^ 2 * p.degrade) * γ := by
            rw [h4, h5]
      _ = ((n : ℚ) * p.degrade ^ 2) * (p.gain - γ * p.degrade) -
          p.privCost * p.degrade * p.margin := by
            ring
  rw [hLHS, hRHS]

theorem hostViability_regulatedEq_ge_floor_iff {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (γ : ℚ) :
    p.floor ≤ hostViability p (regulatedEqProfile n p γ) ↔
      restorationThreshold n p ≤ γ := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : 0 < (n : ℚ) * p.degrade := mul_pos hn_pos p.degrade_pos
  have hsafe_pos : 0 < p.margin / ((n : ℚ) * p.degrade) := div_pos p.margin_pos hnd_pos
  have hslope_pos : 0 < p.degrade / p.privCost := div_pos p.degrade_pos p.privCost_pos
  have hstep1 : p.floor ≤ hostViability p (regulatedEqProfile n p γ) ↔
      p.floor ≤ rawHostViability p (regulatedEqProfile n p γ) := by
    unfold hostViability
    rw [le_max_iff]
    constructor
    · rintro (h0 | hraw)
      · exfalso
        linarith [p.floor_pos]
      · exact hraw
    · exact Or.inr
  have hstep2 : p.floor ≤ rawHostViability p (regulatedEqProfile n p γ) ↔
      ((n : ℚ) * p.degrade) * regulatedEqRate p γ ≤ p.margin := by
    unfold rawHostViability hostDegradation regulatedEqProfile HostParams.margin
    rw [totalExtraction_const]
    have hcomm : p.degrade * ((n : ℚ) * regulatedEqRate p γ) =
        ((n : ℚ) * p.degrade) * regulatedEqRate p γ := by ring
    constructor <;> intro h <;> linarith
  have hstep3 : ((n : ℚ) * p.degrade) * regulatedEqRate p γ ≤ p.margin ↔
      regulatedEqRate p γ ≤ p.margin / ((n : ℚ) * p.degrade) :=
    (le_div_iff₀' hnd_pos).symm
  have hstep4 : regulatedEqRate p γ ≤ p.margin / ((n : ℚ) * p.degrade) ↔
      rawEqRate p γ ≤ p.margin / ((n : ℚ) * p.degrade) := by
    unfold regulatedEqRate
    rw [max_le_iff]
    exact ⟨fun h => h.2, fun h => ⟨hsafe_pos.le, h⟩⟩
  have hstep5 : rawEqRate p γ ≤ p.margin / ((n : ℚ) * p.degrade) ↔
      restorationThreshold n p ≤ γ := by
    have hid := rawEqRate_sub_safeRate hn p γ
    constructor
    · intro hle
      by_contra hlt
      have hlt_lt : γ < restorationThreshold n p := lt_of_not_ge hlt
      have hpos : 0 < (p.degrade / p.privCost) * (restorationThreshold n p - γ) :=
        mul_pos hslope_pos (by linarith)
      linarith
    · intro hle
      have hnonneg : 0 ≤ (p.degrade / p.privCost) * (γ - restorationThreshold n p) :=
        mul_nonneg hslope_pos.le (by linarith)
      have hneg : (p.degrade / p.privCost) * (restorationThreshold n p - γ) =
          -((p.degrade / p.privCost) * (γ - restorationThreshold n p)) := by ring
      linarith
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

theorem hostViability_regulatedEq_gt_floor_iff {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (γ : ℚ) :
    p.floor < hostViability p (regulatedEqProfile n p γ) ↔
      restorationThreshold n p < γ := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : 0 < (n : ℚ) * p.degrade := mul_pos hn_pos p.degrade_pos
  have hsafe_pos : 0 < p.margin / ((n : ℚ) * p.degrade) := div_pos p.margin_pos hnd_pos
  have hslope_pos : 0 < p.degrade / p.privCost := div_pos p.degrade_pos p.privCost_pos
  have hstep1 : p.floor < hostViability p (regulatedEqProfile n p γ) ↔
      p.floor < rawHostViability p (regulatedEqProfile n p γ) := by
    unfold hostViability
    rw [lt_max_iff]
    constructor
    · rintro (h0 | hraw)
      · exfalso
        linarith [p.floor_pos]
      · exact hraw
    · exact Or.inr
  have hstep2 : p.floor < rawHostViability p (regulatedEqProfile n p γ) ↔
      ((n : ℚ) * p.degrade) * regulatedEqRate p γ < p.margin := by
    unfold rawHostViability hostDegradation regulatedEqProfile HostParams.margin
    rw [totalExtraction_const]
    have hcomm : p.degrade * ((n : ℚ) * regulatedEqRate p γ) =
        ((n : ℚ) * p.degrade) * regulatedEqRate p γ := by ring
    constructor <;> intro h <;> linarith
  have hstep3 : ((n : ℚ) * p.degrade) * regulatedEqRate p γ < p.margin ↔
      regulatedEqRate p γ < p.margin / ((n : ℚ) * p.degrade) :=
    (lt_div_iff₀' hnd_pos).symm
  have hstep4 : regulatedEqRate p γ < p.margin / ((n : ℚ) * p.degrade) ↔
      rawEqRate p γ < p.margin / ((n : ℚ) * p.degrade) := by
    unfold regulatedEqRate
    rw [max_lt_iff]
    exact ⟨fun h => h.2, fun h => ⟨hsafe_pos, h⟩⟩
  have hstep5 : rawEqRate p γ < p.margin / ((n : ℚ) * p.degrade) ↔
      restorationThreshold n p < γ := by
    have hid := rawEqRate_sub_safeRate hn p γ
    constructor
    · intro hlt
      by_contra hle
      have hle_le : γ ≤ restorationThreshold n p := le_of_not_gt hle
      have hnonneg : 0 ≤ (p.degrade / p.privCost) * (restorationThreshold n p - γ) :=
        mul_nonneg hslope_pos.le (by linarith)
      linarith
    · intro hlt
      have hpos : 0 < (p.degrade / p.privCost) * (γ - restorationThreshold n p) :=
        mul_pos hslope_pos (by linarith)
      have hneg : (p.degrade / p.privCost) * (restorationThreshold n p - γ) =
          -((p.degrade / p.privCost) * (γ - restorationThreshold n p)) := by ring
      linarith
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- **Coupled-Constraint Restoration Threshold**:
For every subsystem count `n ≥ 1`, every coupled host parameter tuple `p`, and
every negative-feedback coupling `γ : ℚ`, every Nash equilibrium of the
feedback-regulated game preserves global host viability (`p.floor ≤ hostViability`)
if and only if `γ` meets or exceeds the exact critical threshold
`restorationThreshold n p`. -/
theorem feedback_cap_restores_global_viability_iff {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (γ : ℚ) :
    (∀ x : Fin n → ℚ, IsRegulatedNash p γ x → p.floor ≤ hostViability p x) ↔
      restorationThreshold n p ≤ γ := by
  constructor
  · intro h
    exact (hostViability_regulatedEq_ge_floor_iff hn p γ).mp
      (h (regulatedEqProfile n p γ) ((regulated_nash_iff p γ (regulatedEqProfile n p γ)).mpr rfl))
  · intro hγ x hx
    rw [(regulated_nash_iff p γ x).mp hx]
    exact (hostViability_regulatedEq_ge_floor_iff hn p γ).mpr hγ

/-- Strict-viability threshold: for every `n ≥ 1`, every Nash equilibrium of the
feedback-regulated game maintains whole-system viability strictly above `p.floor`
if and only if `restorationThreshold n p < γ`. -/
theorem feedback_cap_strict_viability_iff {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (γ : ℚ) :
    (∀ x : Fin n → ℚ, IsRegulatedNash p γ x → p.floor < hostViability p x) ↔
      restorationThreshold n p < γ := by
  constructor
  · intro h
    exact (hostViability_regulatedEq_gt_floor_iff hn p γ).mp
      (h (regulatedEqProfile n p γ) ((regulated_nash_iff p γ (regulatedEqProfile n p γ)).mpr rfl))
  · intro hγ x hx
    rw [(regulated_nash_iff p γ x).mp hx]
    exact (hostViability_regulatedEq_gt_floor_iff hn p γ).mpr hγ

theorem regulatedEqRate_pos_iff (p : HostParams) (γ : ℚ) :
    0 < regulatedEqRate p γ ↔ γ < p.gain / p.degrade := by
  unfold regulatedEqRate rawEqRate
  rw [lt_max_iff]
  constructor
  · rintro (h0 | hpos)
    · exact absurd h0 (lt_irrefl 0)
    · have hnum : 0 < p.gain - γ * p.degrade := by
        have h1 := (lt_div_iff₀ p.privCost_pos).mp hpos
        rw [zero_mul] at h1
        exact h1
      exact (lt_div_iff₀ p.degrade_pos).mpr (by linarith)
  · intro hγ
    right
    have hmul : γ * p.degrade < p.gain := (lt_div_iff₀ p.degrade_pos).mp hγ
    exact div_pos (by linarith) p.privCost_pos

theorem regulatedEqRate_eq_zero_iff (p : HostParams) (γ : ℚ) :
    regulatedEqRate p γ = 0 ↔ p.gain / p.degrade ≤ γ := by
  have hnonneg : 0 ≤ regulatedEqRate p γ := le_max_left 0 _
  constructor
  · intro hz
    by_contra hlt
    have hlt_lt : γ < p.gain / p.degrade := lt_of_not_ge hlt
    have hpos := (regulatedEqRate_pos_iff p γ).mpr hlt_lt
    linarith
  · intro hge
    by_contra hne
    have hpos : 0 < regulatedEqRate p γ := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hlt := (regulatedEqRate_pos_iff p γ).mp hpos
    linarith

/-- Constrained-generativity characterization: for every `n ≥ 1`, every Nash
equilibrium of the feedback-regulated game is simultaneously strictly generative
(`∀ i, 0 < x i`) and globally viable (`p.floor ≤ hostViability p x`) if and only
if `γ` lies in the half-open band `[restorationThreshold n p, p.gain / p.degrade)`. -/
theorem feedback_cap_alive_and_viable_iff {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (γ : ℚ) :
    (∀ x : Fin n → ℚ, IsRegulatedNash p γ x →
      (∀ i : Fin n, 0 < x i) ∧ p.floor ≤ hostViability p x) ↔
    (restorationThreshold n p ≤ γ ∧ γ < p.gain / p.degrade) := by
  have i0 : Fin n := ⟨0, by omega⟩
  constructor
  · intro h
    have heq :=
      h (regulatedEqProfile n p γ) ((regulated_nash_iff p γ (regulatedEqProfile n p γ)).mpr rfl)
    exact ⟨(hostViability_regulatedEq_ge_floor_iff hn p γ).mp heq.2,
      (regulatedEqRate_pos_iff p γ).mp (heq.1 i0)⟩
  · rintro ⟨hlow, hhigh⟩ x hx
    rw [(regulated_nash_iff p γ x).mp hx]
    exact ⟨fun _ => (regulatedEqRate_pos_iff p γ).mpr hhigh,
      (hostViability_regulatedEq_ge_floor_iff hn p γ).mpr hlow⟩

/-- Over-regulation boundary: for every `n ≥ 1`, feedback coupling `γ` suppresses
all subsystem activity to zero in equilibrium if and only if `p.gain / p.degrade ≤ γ`. -/
theorem overregulation_sterilizes_iff {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (γ : ℚ) :
    (∀ x : Fin n → ℚ, IsRegulatedNash p γ x → ∀ i : Fin n, x i = 0) ↔
      p.gain / p.degrade ≤ γ := by
  have i0 : Fin n := ⟨0, by omega⟩
  constructor
  · intro h
    have heq :=
      h (regulatedEqProfile n p γ)
        ((regulated_nash_iff p γ (regulatedEqProfile n p γ)).mpr rfl) i0
    exact (regulatedEqRate_eq_zero_iff p γ).mp heq
  · intro hge x hx _
    rw [(regulated_nash_iff p γ x).mp hx]
    exact (regulatedEqRate_eq_zero_iff p γ).mpr hge

/-- For every `n ≥ 1`, the constrained-generativity band
`[restorationThreshold n p, p.gain / p.degrade)` is always nonempty: there exists
a strictly positive feedback strength `γ` strictly inside the band whose unique
Nash equilibrium is strictly generative (`0 < x i`, `0 < localFitness`) and
strictly host-viable (`p.floor < hostViability`), and strictly Pareto-dominates
the unconstrained equilibrium whenever unconstrained optimization violates the
survival floor. -/
theorem constrained_generativity_band_nonempty {n : ℕ} (hn : 1 ≤ n) (p : HostParams) :
    restorationThreshold n p < p.gain / p.degrade ∧
    ∃ γ : ℚ,
      0 < γ ∧
      restorationThreshold n p < γ ∧
      γ < p.gain / p.degrade ∧
      IsRegulatedNash p γ (regulatedEqProfile n p γ) ∧
      (∀ i : Fin n, 0 < regulatedEqProfile n p γ i) ∧
      (∀ i : Fin n, 0 < localFitness p i (regulatedEqProfile n p γ)) ∧
      p.floor < hostViability p (regulatedEqProfile n p γ) ∧
      (hostViability p (unconstrainedProfile n p) < p.floor →
        ∀ i : Fin n,
          realizedPayoff p i (unconstrainedProfile n p) <
            realizedPayoff p i (regulatedEqProfile n p γ)) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hgap_pos : 0 < p.privCost * p.margin / ((n : ℚ) * p.degrade ^ 2) :=
    div_pos (mul_pos p.privCost_pos p.margin_pos)
      (mul_pos hn_pos (pow_pos p.degrade_pos 2))
  have hthresh_lt : restorationThreshold n p < p.gain / p.degrade := by
    unfold restorationThreshold
    linarith
  refine ⟨hthresh_lt, ?_⟩
  have hcut_pos : 0 < p.gain / p.degrade := div_pos p.gain_pos p.degrade_pos
  let low : ℚ := max 0 (restorationThreshold n p)
  have hlow_lt : low < p.gain / p.degrade := max_lt_iff.mpr ⟨hcut_pos, hthresh_lt⟩
  let γ : ℚ := (low + p.gain / p.degrade) / 2
  have hγ_gt_low : low < γ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := lt_of_le_of_lt (le_max_left 0 _) hγ_gt_low
  have hγ_gt_thresh : restorationThreshold n p < γ :=
    lt_of_le_of_lt (le_max_right 0 _) hγ_gt_low
  have hγ_lt_cut : γ < p.gain / p.degrade := by dsimp [γ]; linarith
  have h_nash : IsRegulatedNash p γ (regulatedEqProfile n p γ) :=
    (regulated_nash_iff p γ (regulatedEqProfile n p γ)).mpr rfl
  have h_rate_pos : 0 < regulatedEqRate p γ :=
    (regulatedEqRate_pos_iff p γ).mpr hγ_lt_cut
  have h_rate_le : regulatedEqRate p γ ≤ p.unconstrainedRate := by
    unfold regulatedEqRate rawEqRate HostParams.unconstrainedRate
    rw [max_le_iff]
    refine ⟨p.unconstrainedRate_pos.le, ?_⟩
    rw [div_le_iff₀ p.privCost_pos]
    have hcancel : p.gain / p.privCost * p.privCost = p.gain :=
      div_mul_cancel₀ p.gain p.privCost_pos.ne'
    have hγd_pos : 0 < γ * p.degrade := mul_pos hγ_pos p.degrade_pos
    linarith
  have h_fit_pos : ∀ i : Fin n, 0 < localFitness p i (regulatedEqProfile n p γ) := fun _ =>
    scalar_fitness_pos p h_rate_pos h_rate_le
  have h_viab_gt : p.floor < hostViability p (regulatedEqProfile n p γ) :=
    (hostViability_regulatedEq_gt_floor_iff hn p γ).mpr hγ_gt_thresh
  refine ⟨γ, hγ_pos, hγ_gt_thresh, hγ_lt_cut, h_nash, fun _ => h_rate_pos,
    h_fit_pos, h_viab_gt, ?_⟩
  intro hcol i
  rw [realizedPayoff_of_collapse p hcol, realizedPayoff_of_viable p h_viab_gt.le]
  exact h_fit_pos i

/-- For every `n ≥ 1`, strictly positive regulatory coupling is necessary if and
only if the unconstrained local Nash equilibrium (`γ = 0`) violates the host
survival floor. -/
theorem restorationThreshold_pos_iff_unconstrained_collapse {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) :
    0 < restorationThreshold n p ↔ hostViability p (unconstrainedProfile n p) < p.floor := by
  have h := hostViability_regulatedEq_ge_floor_iff hn p 0
  rw [regulatedEqProfile_zero] at h
  constructor
  · intro hpos
    by_contra hnot
    have hnot_le : p.floor ≤ hostViability p (unconstrainedProfile n p) := le_of_not_gt hnot
    have hle := h.mp hnot_le
    linarith
  · intro hlt
    by_contra hnot
    have hnot_le : restorationThreshold n p ≤ 0 := le_of_not_gt hnot
    have hge := h.mpr hnot_le
    linarith

/-- Increasing the number of subsystems (`1 ≤ n₁ < n₂`) competing for the same
shared host strictly increases the negative-feedback threshold required for
viability. -/
theorem restorationThreshold_strictMono_in_count (p : HostParams)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hlt : n₁ < n₂) :
    restorationThreshold n₁ p < restorationThreshold n₂ p := by
  unfold restorationThreshold
  have hn₁_pos : (0 : ℚ) < (n₁ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hn₂_pos : (0 : ℚ) < (n₂ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hn_lt : (n₁ : ℚ) < (n₂ : ℚ) := Nat.cast_lt.mpr hlt
  have hd2_pos : 0 < p.degrade ^ 2 := pow_pos p.degrade_pos 2
  have hnum_pos : 0 < p.privCost * p.margin := mul_pos p.privCost_pos p.margin_pos
  have hd1_pos : 0 < (n₁ : ℚ) * p.degrade ^ 2 := mul_pos hn₁_pos hd2_pos
  have hd2'_pos : 0 < (n₂ : ℚ) * p.degrade ^ 2 := mul_pos hn₂_pos hd2_pos
  have hden_lt : (n₁ : ℚ) * p.degrade ^ 2 < (n₂ : ℚ) * p.degrade ^ 2 :=
    mul_lt_mul_of_pos_right hn_lt hd2_pos
  have hfrac_lt : p.privCost * p.margin / ((n₂ : ℚ) * p.degrade ^ 2) <
      p.privCost * p.margin / ((n₁ : ℚ) * p.degrade ^ 2) := by
    rw [div_lt_iff₀ hd2'_pos]
    have hmul := mul_lt_mul_of_pos_left hden_lt (div_pos hnum_pos hd1_pos)
    have hcancel : p.privCost * p.margin / ((n₁ : ℚ) * p.degrade ^ 2) *
        ((n₁ : ℚ) * p.degrade ^ 2) = p.privCost * p.margin :=
      div_mul_cancel₀ _ hd1_pos.ne'
    linarith
  linarith

/-- **Lagrangian Shadow-Price Optimality**:
For every `n ≥ 1` in the binding-constraint regime (`0 ≤ restorationThreshold n p`,
covering both strict unconstrained collapse `0 < restorationThreshold n p` and the
tight boundary `restorationThreshold n p = 0`), the decentralized Nash equilibrium
at the exact restoration threshold `γ* = restorationThreshold n p` attains
whole-system viability exactly at `p.floor` and uniquely maximizes aggregate local
fitness `totalLocalFitness` over all admissible host-viable profiles. -/
theorem critical_feedback_maximizes_viable_total_fitness {n : ℕ} (hn : 1 ≤ n)
    (p : HostParams) (hγ_nonneg : 0 ≤ restorationThreshold n p) :
    hostViability p (regulatedEqProfile n p (restorationThreshold n p)) = p.floor ∧
    (∀ x : Fin n → ℚ, Admissible x → p.floor ≤ hostViability p x →
      totalLocalFitness p x ≤
        totalLocalFitness p (regulatedEqProfile n p (restorationThreshold n p)) ∧
      (totalLocalFitness p x =
        totalLocalFitness p (regulatedEqProfile n p (restorationThreshold n p)) →
        x = regulatedEqProfile n p (restorationThreshold n p))) := by
  let γ_star : ℚ := restorationThreshold n p
  let x_star : Fin n → ℚ := regulatedEqProfile n p γ_star
  let r_star : ℚ := p.margin / ((n : ℚ) * p.degrade)
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : 0 < (n : ℚ) * p.degrade := mul_pos hn_pos p.degrade_pos
  have hsafe_pos : 0 < r_star := div_pos p.margin_pos hnd_pos
  have hraw_star : rawEqRate p γ_star = r_star := by
    have hid := rawEqRate_sub_safeRate hn p γ_star
    have hzero : (p.degrade / p.privCost) * (restorationThreshold n p - γ_star) = 0 := by
      dsimp [γ_star]
      ring
    change rawEqRate p γ_star - r_star = _ at hid
    rw [hzero] at hid
    linarith
  have hrate_star : regulatedEqRate p γ_star = r_star := by
    unfold regulatedEqRate
    rw [hraw_star]
    exact max_eq_right hsafe_pos.le
  have hnd_r : p.degrade * ((n : ℚ) * r_star) = p.margin := by
    dsimp [r_star]
    calc
      p.degrade * ((n : ℚ) * (p.margin / ((n : ℚ) * p.degrade)))
          = ((n : ℚ) * p.degrade) * (p.margin / ((n : ℚ) * p.degrade)) := by ring
      _ = p.margin := mul_div_cancel₀ p.margin hnd_pos.ne'
  have hviab_star : hostViability p x_star = p.floor := by
    unfold hostViability rawHostViability hostDegradation
    have htot : totalExtraction x_star = (n : ℚ) * r_star := by
      change totalExtraction (fun _ : Fin n => regulatedEqRate p γ_star) = (n : ℚ) * r_star
      rw [totalExtraction_const, hrate_star]
    rw [htot, hnd_r]
    have hsub : p.capacity - p.margin = p.floor := by
      unfold HostParams.margin
      ring
    rw [hsub]
    exact max_eq_right p.floor_pos.le
  have hgain : p.gain = p.privCost * r_star + γ_star * p.degrade := by
    have hcancel : p.privCost * rawEqRate p γ_star = p.gain - γ_star * p.degrade :=
      mul_div_cancel₀ (p.gain - γ_star * p.degrade) p.privCost_pos.ne'
    rw [hraw_star] at hcancel
    linarith
  refine ⟨hviab_star, ?_⟩
  intro x _ hviab
  change totalLocalFitness p x ≤ totalLocalFitness p x_star ∧
    (totalLocalFitness p x = totalLocalFitness p x_star → x = x_star)
  have hslack : 0 ≤ p.margin - hostDegradation p x := by
    unfold hostViability at hviab
    rcases le_max_iff.mp hviab with h0 | hraw
    · exfalso
      linarith [p.floor_pos]
    · unfold rawHostViability at hraw
      unfold HostParams.margin
      linarith
  have hlag : totalLocalFitness p x_star - totalLocalFitness p x =
      (p.privCost / 2) * (∑ i : Fin n, (x i - r_star) ^ 2) +
      γ_star * (p.margin - hostDegradation p x) := by
    unfold totalLocalFitness
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        localFitness p i x_star - localFitness p i x =
          (p.privCost / 2) * (x i - r_star) ^ 2 +
          γ_star * p.degrade * (r_star - x i) := by
      intro i
      unfold localFitness
      have hxi : x_star i = r_star := hrate_star
      rw [hxi, hgain]
      ring
    calc
      ∑ i : Fin n, (localFitness p i x_star - localFitness p i x)
          = ∑ i : Fin n, ((p.privCost / 2) * (x i - r_star) ^ 2 +
              γ_star * p.degrade * (r_star - x i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin n, (p.privCost / 2) * (x i - r_star) ^ 2) +
            (∑ i : Fin n, γ_star * p.degrade * (r_star - x i)) :=
            Finset.sum_add_distrib
      _ = (p.privCost / 2) * (∑ i : Fin n, (x i - r_star) ^ 2) +
            γ_star * p.degrade * (∑ i : Fin n, (r_star - x i)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (p.privCost / 2) * (∑ i : Fin n, (x i - r_star) ^ 2) +
            γ_star * (p.margin - hostDegradation p x) := by
            rw [Finset.sum_sub_distrib, sum_const_fin r_star]
            unfold hostDegradation totalExtraction
            have hlin : γ_star * p.degrade * ((n : ℚ) * r_star - ∑ i : Fin n, x i) =
                γ_star * (p.degrade * ((n : ℚ) * r_star) - p.degrade * ∑ i : Fin n, x i) := by
              ring
            rw [hlin, hnd_r]
  have hc_half_pos : 0 < p.privCost / 2 := div_pos p.privCost_pos (by norm_num)
  have hsum_sq_nonneg : 0 ≤ ∑ i : Fin n, (x i - r_star) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i - r_star)
  have hq_nonneg : 0 ≤ (p.privCost / 2) * (∑ i : Fin n, (x i - r_star) ^ 2) :=
    mul_nonneg hc_half_pos.le hsum_sq_nonneg
  have hs_nonneg : 0 ≤ γ_star * (p.margin - hostDegradation p x) :=
    mul_nonneg hγ_nonneg hslack
  refine ⟨by linarith, ?_⟩
  intro heq
  have hq_zero : (p.privCost / 2) * (∑ i : Fin n, (x i - r_star) ^ 2) = 0 := by linarith
  have hsum_zero : (∑ i : Fin n, (x i - r_star) ^ 2) = 0 :=
    (mul_eq_zero.mp hq_zero).resolve_left hc_half_pos.ne'
  have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), (x i - r_star) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - r_star)).mp hsum_zero
  funext i
  have hsq0 : (x i - r_star) ^ 2 = 0 := hterm_zero i (Finset.mem_univ i)
  have hsub0 : x i - r_star = 0 := sq_eq_zero_iff.mp hsq0
  change x i = regulatedEqRate p γ_star
  rw [hrate_star]
  linarith

end DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence
