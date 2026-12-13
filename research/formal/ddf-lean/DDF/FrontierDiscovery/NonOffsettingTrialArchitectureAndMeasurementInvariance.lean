import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Foundations.OrderAndLattices
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Non-Offsetting Trial Architecture, Measurement Invariance, and Inference Pitfalls

This module formalizes three interlocking foundations of quantitative evaluation and
comparative inference:

1. **Cross-Cultural Latent-Factor Measurement Invariance (`Configural < Metric < Scalar`)**:
   - Finite-space derivation of the observed mean `E[Y_g] = tau_g + Lambda_g * E[eta_g]`
     and observed covariance `Cov(Y_g, Z_g) = Lambda_g * Cov(eta_g, Z_g)` from a linear
     latent-factor measurement model `Y_g = tau_g + Lambda_g * eta_g + eps_g` under
     normalized weights (`∑ x, p x = 1`), zero-mean error, and error orthogonality.
   - Strict containment `ScalarInvariance -> MetricInvariance -> ConfiguralInvariance`
     with explicit separation witnesses (`scalar_implies_metric_implies_configural_strict`).
   - Exact within-group response-slope equality, unit slope ratio, shift invariance, and
     equal-covariance ratio `1` under metric invariance
     (`metric_invariance_identifies_slope_ratios`), plus exact cross-group covariance-ratio
     identification `Cov(Y_1, Z_1) / Cov(Y_2, Z_2) = Cov(eta_1, Z_1) / Cov(eta_2, Z_2)`
     (`metric_invariance_identifies_cov_ratio`).
   - Mean-sign reversal whenever metric invariance holds without scalar invariance
     (`metric_without_scalar_admits_mean_sign_reversal`).
   - Necessary and sufficient characterization of strict order-preserving cross-group latent
     mean comparison by scalar invariance
     (`scalar_invariance_iff_order_preserving_mean_comparison`).

2. **Non-Offsetting Multi-Endpoint Trial Architecture (IUT / TOST) and Case-Level OR
   Anti-Dilution**:
   - Conjunctive Intersection-Union Test gate `PassesIUT` and Two One-Sided Tests
     equivalence gate `PassesTOST`, proving that TOST is a two-endpoint IUT.
   - Composite scalar offsetting violation: for any positive weights over `k >= 2`
     endpoints, a weighted average can match any target `M` while an endpoint fails
     arbitrarily badly (`<= -B`), whereas `PassesIUT` rejects every such trade-off
     (`weighted_average_passes_despite_endpoint_catastrophe`).
   - Berger's Intersection-Union size control without multiplicity penalty:
     `P(⋂ i, R_i) <= min_i P(R_i)` (`iut_type_i_error_bounded_by_max_component`),
     preserving nominal level `alpha` whenever at least one component test has Type I
     error at most `alpha` (`iut_level_alpha_no_multiplicity_penalty`).
   - Case-level OR anti-dilution: `P(⋃ j, Fail_j) >= max_j P(Fail_j)` and exact `1 / m`
     dilution of a single-endpoint breach under endpoint averaging versus zero dilution
     under case-level OR (`case_level_or_prevents_failure_dilution`).

3. **Post-Randomization ITT Conditioning Bias and the Gelman-Stern Interaction Fallacy**:
   - Exact closed-form collider stratification bias under the sharp null
     (`Y_i(1) = Y_i(0)` for every stratum) when conditioning on post-randomization
     compliers, alongside a concrete zero-ATE trial where unconditioned ITT equals `0`
     while per-protocol conditioning yields a strictly nonzero spurious effect
     (`post_randomization_conditioning_biases_zero_ate`).
   - Exact squared-inequality characterization of the difference z-statistic and a
     constructive proof that a statistically significant study (`z_1 > 1.96`) and a
     non-significant study (`0 < z_2 < 1.96`) can have a difference z-statistic strictly
     below `1.96` and even arbitrarily close to `0`
     (`significant_minus_nonsignificant_not_significant`).

## Explicit Modeling Boundaries

- **Single-factor two-group CFA**: Measurement invariance is formalized for a single
  positively oriented latent factor across two groups (`ConfiguralInvariance` requires
  `0 < Λ_1 ∧ 0 < Λ_2`). Multi-factor loading matrices, rotational indeterminacy, and
  residual-variance (strict) invariance are outside this scope.
- **Finite-space algebraic moments**: `finiteExpect_linear_factor` and
  `finiteCov_linear_factor` are exact identities for any finite-space weight function
  satisfying `∑ x, p x = 1` (in particular, every finite probability distribution).
- **Measure-theoretic IUT and OR bounds**: `iut_type_i_error_bounded_by_max_component`
  and `case_level_or_ge_max_failure` hold for arbitrary probability measures and event
  families without requiring independence across endpoints.
- **Binary-stratum collider model**: ITT versus per-protocol conditioning is formalized
  in a 2x2 randomized assignment and baseline-frailty model (`T ⊥ U`) with stratum-level
  potential outcomes `Y(t, u)` and compliance weights `C(t, u)`.
- **Normal quantile approximation**: `zCrit95 := 196 / 100` uses the standard two-sided
  95% normal critical approximation `1.96` and independent-estimator difference SE
  `√(s_1^2 + s_2^2)` rather than evaluating an inverse Gaussian CDF.
-/

namespace DDF.FrontierDiscovery.NonOffsettingTrialArchitectureAndMeasurementInvariance

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-! ## Part I: Cross-Cultural Latent-Factor Measurement Invariance Hierarchy -/

section MeasurementInvariance

/-- Finite-space expectation `E[f] = ∑ x, p x * f x`. -/
def finiteExpect {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ x, p x * f x

/-- Finite-space covariance `Cov(f, g) = E[(f - E[f]) * (g - E[g])]`. -/
def finiteCov {Ω : Type*} [Fintype Ω] (p f g : Ω → ℝ) : ℝ :=
  finiteExpect p (fun x => (f x - finiteExpect p f) * (g x - finiteExpect p g))

/-- Under a linear latent-factor measurement equation `Y = τ + Λ * η + ε` with normalized
weights `∑ x, p x = 1` and zero-mean error `E[ε] = 0`, the observed mean is
`E[Y] = τ + Λ * E[η]`. -/
theorem finiteExpect_linear_factor {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∑ x, p x = 1)
    (τ Λ : ℝ) (η ε : Ω → ℝ) (hε : finiteExpect p ε = 0) :
    finiteExpect p (fun x => τ + Λ * η x + ε x) = τ + Λ * finiteExpect p η := by
  dsimp only [finiteExpect] at hε ⊢
  have hsplit : ∀ x, p x * (τ + Λ * η x + ε x) = p x * τ + Λ * (p x * η x) + p x * ε x := by
    intro x
    ring
  calc
    ∑ x, p x * (τ + Λ * η x + ε x)
        = ∑ x, (p x * τ + Λ * (p x * η x) + p x * ε x) :=
          Finset.sum_congr rfl (fun x _ => hsplit x)
    _ = (∑ x, p x * τ) + (∑ x, Λ * (p x * η x)) + (∑ x, p x * ε x) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ x, p x) * τ + Λ * (∑ x, p x * η x) + (∑ x, p x * ε x) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = τ + Λ * (∑ x, p x * η x) := by
          rw [hp, hε]
          ring

/-- Under `Y = τ + Λ * η + ε` with normalized weights `∑ x, p x = 1`, zero-mean error
`E[ε] = 0`, and error orthogonal to external variable `Z` (`Cov(ε, Z) = 0`), the observed
covariance scales linearly by `Λ`: `Cov(Y, Z) = Λ * Cov(η, Z)`. -/
theorem finiteCov_linear_factor {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∑ x, p x = 1)
    (τ Λ : ℝ) (η ε Z : Ω → ℝ)
    (hε : finiteExpect p ε = 0)
    (horth : finiteCov p ε Z = 0) :
    finiteCov p (fun x => τ + Λ * η x + ε x) Z = Λ * finiteCov p η Z := by
  dsimp only [finiteCov] at horth ⊢
  rw [hε] at horth
  rw [finiteExpect_linear_factor p hp τ Λ η ε hε]
  dsimp only [finiteExpect] at horth ⊢
  have hsplit : ∀ x,
      p x * ((τ + Λ * η x + ε x - (τ + Λ * ∑ y, p y * η y)) * (Z x - ∑ y, p y * Z y)) =
      Λ * (p x * ((η x - ∑ y, p y * η y) * (Z x - ∑ y, p y * Z y))) +
      p x * ((ε x - 0) * (Z x - ∑ y, p y * Z y)) := by
    intro x
    ring
  calc
    ∑ x, p x * ((τ + Λ * η x + ε x - (τ + Λ * ∑ y, p y * η y)) * (Z x - ∑ y, p y * Z y))
        = ∑ x, (Λ * (p x * ((η x - ∑ y, p y * η y) * (Z x - ∑ y, p y * Z y))) +
            p x * ((ε x - 0) * (Z x - ∑ y, p y * Z y))) :=
          Finset.sum_congr rfl (fun x _ => hsplit x)
    _ = (∑ x, Λ * (p x * ((η x - ∑ y, p y * η y) * (Z x - ∑ y, p y * Z y)))) +
          (∑ x, p x * ((ε x - 0) * (Z x - ∑ y, p y * Z y))) :=
          Finset.sum_add_distrib
    _ = Λ * (∑ x, p x * ((η x - ∑ y, p y * η y) * (Z x - ∑ y, p y * Z y))) +
          (∑ x, p x * ((ε x - 0) * (Z x - ∑ y, p y * Z y))) := by
          rw [← Finset.mul_sum]
    _ = Λ * (∑ x, p x * ((η x - ∑ y, p y * η y) * (Z x - ∑ y, p y * Z y))) := by
          rw [horth, add_zero]

/-- Group-specific parameters of a linear latent-factor measurement model
`Y_g = intercept + loading * eta_g + eps_g` with positive latent variance `latentVar > 0`. -/
structure GroupMeasurementSpec where
  intercept : ℝ
  loading : ℝ
  latentVar : ℝ
  latentVar_pos : 0 < latentVar

/-- Two-group cross-cultural linear latent-factor measurement model (`g ∈ {1, 2}`). -/
structure TwoGroupMeasurementModel where
  group1 : GroupMeasurementSpec
  group2 : GroupMeasurementSpec

/-- Observed group mean `E[Y_g] = τ_g + Λ_g * μ_g` induced by latent mean `μ_g`. -/
def observedMean (g : GroupMeasurementSpec) (μ : ℝ) : ℝ :=
  g.intercept + g.loading * μ

/-- Observed covariance `Cov(Y_g, Z_g) = Λ_g * Cov(η_g, Z_g)` with an external covariate. -/
def observedCov (g : GroupMeasurementSpec) (latentCov : ℝ) : ℝ :=
  g.loading * latentCov

/-- Within-group observed response slope `ΔE[Y_g] / Δμ_g` between two latent mean levels. -/
def responseSlope (g : GroupMeasurementSpec) (μa μb : ℝ) : ℝ :=
  (observedMean g μb - observedMean g μa) / (μb - μa)

/-- Configural invariance: both groups load positively on the common latent factor. -/
def ConfiguralInvariance (m : TwoGroupMeasurementModel) : Prop :=
  0 < m.group1.loading ∧ 0 < m.group2.loading

/-- Metric (weak) invariance: configural invariance plus equal factor loadings across groups. -/
def MetricInvariance (m : TwoGroupMeasurementModel) : Prop :=
  ConfiguralInvariance m ∧ m.group1.loading = m.group2.loading

/-- Scalar (strong) invariance: metric invariance plus equal measurement intercepts across groups. -/
def ScalarInvariance (m : TwoGroupMeasurementModel) : Prop :=
  MetricInvariance m ∧ m.group1.intercept = m.group2.intercept

/-- Strict hierarchy of measurement invariance:
`ScalarInvariance -> MetricInvariance -> ConfiguralInvariance`, with explicit separation
witnesses showing that every converse fails. -/
theorem scalar_implies_metric_implies_configural_strict :
    (∀ m : TwoGroupMeasurementModel, ScalarInvariance m → MetricInvariance m) ∧
    (∀ m : TwoGroupMeasurementModel, MetricInvariance m → ConfiguralInvariance m) ∧
    (∃ m : TwoGroupMeasurementModel, ¬ ConfiguralInvariance m) ∧
    (∃ m : TwoGroupMeasurementModel, ConfiguralInvariance m ∧ ¬ MetricInvariance m) ∧
    (∃ m : TwoGroupMeasurementModel, MetricInvariance m ∧ ¬ ScalarInvariance m) := by
  refine ⟨fun _ hs => hs.1, fun _ hm => hm.1, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨0, 1, 1, zero_lt_one⟩, ⟨0, -1, 1, zero_lt_one⟩⟩, ?_⟩
    rintro ⟨_, h2⟩
    change (0 : ℝ) < -1 at h2
    norm_num at h2
  · refine ⟨⟨⟨0, 1, 1, zero_lt_one⟩, ⟨0, 2, 1, zero_lt_one⟩⟩, ?_, ?_⟩
    · exact ⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 2; norm_num⟩
    · rintro ⟨_, hEq⟩
      change (1 : ℝ) = 2 at hEq
      norm_num at hEq
  · refine ⟨⟨⟨0, 1, 1, zero_lt_one⟩, ⟨1, 1, 1, zero_lt_one⟩⟩, ?_, ?_⟩
    · exact ⟨⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num⟩, rfl⟩
    · rintro ⟨_, hEq⟩
      change (0 : ℝ) = 1 at hEq
      norm_num at hEq

/-- For any distinct latent mean levels within a group, the observed response slope
recovers the group factor loading exactly, independent of the intercept `τ_g`. -/
theorem responseSlope_eq_loading (g : GroupMeasurementSpec) {μa μb : ℝ} (hne : μa ≠ μb) :
    responseSlope g μa μb = g.loading := by
  dsimp only [responseSlope, observedMean]
  have hsub : μb - μa ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [div_eq_iff hsub]
  ring

/-- Under metric invariance (`Λ_1 = Λ_2 > 0`), within-group response slopes are identical
across groups (ratio `1`), equal latent shifts produce identical observed within-group
mean differences, and equal latent covariances produce identical observed covariances
(ratio `1`). -/
theorem metric_invariance_identifies_slope_ratios
    {m : TwoGroupMeasurementModel} (hm : MetricInvariance m)
    {μa₁ μb₁ μa₂ μb₂ : ℝ} (hne₁ : μa₁ ≠ μb₁) (hne₂ : μa₂ ≠ μb₂)
    (μ₁ μ₂ Δ covZ : ℝ) (hcov : covZ ≠ 0) :
    responseSlope m.group1 μa₁ μb₁ = responseSlope m.group2 μa₂ μb₂ ∧
    responseSlope m.group1 μa₁ μb₁ / responseSlope m.group2 μa₂ μb₂ = 1 ∧
    observedMean m.group1 (μ₁ + Δ) - observedMean m.group1 μ₁ =
      observedMean m.group2 (μ₂ + Δ) - observedMean m.group2 μ₂ ∧
    observedCov m.group1 covZ / observedCov m.group2 covZ = 1 := by
  rcases hm with ⟨⟨hΛ₁, _⟩, hΛ⟩
  have hs₁ : responseSlope m.group1 μa₁ μb₁ = m.group1.loading :=
    responseSlope_eq_loading m.group1 hne₁
  have hs₂ : responseSlope m.group2 μa₂ μb₂ = m.group2.loading :=
    responseSlope_eq_loading m.group2 hne₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs₁, hs₂, hΛ]
  · rw [hs₁, hs₂, ← hΛ, div_self hΛ₁.ne']
  · dsimp only [observedMean]
    rw [hΛ]
    ring
  · dsimp only [observedCov]
    rw [← hΛ, div_self (mul_ne_zero hΛ₁.ne' hcov)]

/-- Under metric invariance (`Λ_1 = Λ_2 > 0`), the cross-group ratio of observed covariances
equals the exact ratio of underlying latent covariances (`Cov(Y_1, Z_1) / Cov(Y_2, Z_2) =
Cov(η_1, Z_1) / Cov(η_2, Z_2)` for all `covZ₁, covZ₂ : ℝ`, in particular whenever `covZ₂ ≠ 0`). -/
theorem metric_invariance_identifies_cov_ratio
    {m : TwoGroupMeasurementModel} (hm : MetricInvariance m)
    (covZ₁ covZ₂ : ℝ) :
    observedCov m.group1 covZ₁ / observedCov m.group2 covZ₂ = covZ₁ / covZ₂ := by
  rcases hm with ⟨⟨hΛ₁, _⟩, hΛ⟩
  dsimp only [observedCov]
  rw [← hΛ, mul_div_mul_left covZ₁ covZ₂ hΛ₁.ne']

/-- Directional mean-sign reversal under metric invariance without scalar invariance:
when `Λ_1 = Λ_2 > 0` and `τ_1 < τ_2`, there exist latent means with `μ_1 > μ_2` whose
observed group means strictly reverse order (`E[Y_1] < E[Y_2]`). -/
theorem metric_without_scalar_admits_mean_sign_reversal_of_lt
    {m : TwoGroupMeasurementModel} (hm : MetricInvariance m)
    (hτ : m.group1.intercept < m.group2.intercept) :
    ∃ μ₁ μ₂ : ℝ, μ₂ < μ₁ ∧ observedMean m.group1 μ₁ < observedMean m.group2 μ₂ := by
  rcases hm with ⟨⟨hΛ₁, _⟩, _⟩
  let μ₁ : ℝ := (m.group2.intercept - m.group1.intercept) / (2 * m.group1.loading)
  refine ⟨μ₁, 0, div_pos (sub_pos.mpr hτ) (by linarith), ?_⟩
  have hobs1 : observedMean m.group1 μ₁ = (m.group1.intercept + m.group2.intercept) / 2 := by
    dsimp only [observedMean, μ₁]
    have h2Λ : 2 * m.group1.loading ≠ 0 := by linarith
    have hmul :
        m.group1.loading * ((m.group2.intercept - m.group1.intercept) / (2 * m.group1.loading)) =
          (m.group2.intercept - m.group1.intercept) / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      calc
        m.group1.loading * ((m.group2.intercept - m.group1.intercept) / (2 * m.group1.loading)) * 2
            = ((m.group2.intercept - m.group1.intercept) / (2 * m.group1.loading)) *
                (2 * m.group1.loading) := by ring
        _ = m.group2.intercept - m.group1.intercept := div_mul_cancel₀ _ h2Λ
    rw [hmul]
    ring
  have hobs2 : observedMean m.group2 0 = m.group2.intercept := by
    dsimp only [observedMean]
    ring
  linarith

/-- General mean-sign reversal under metric invariance without scalar invariance:
whenever `Λ_1 = Λ_2 > 0` and `τ_1 ≠ τ_2`, there exist latent means `(μ_1, μ_2)` such that
the latent mean difference and observed mean difference have strictly opposite signs
`(μ_1 - μ_2) * (E[Y_1] - E[Y_2]) < 0` (either `μ_1 > μ_2` with `E[Y_1] < E[Y_2]` when
`τ_1 < τ_2`, or `μ_2 > μ_1` with `E[Y_2] < E[Y_1]` when `τ_2 < τ_1`). -/
theorem metric_without_scalar_admits_mean_sign_reversal
    {m : TwoGroupMeasurementModel} (hm : MetricInvariance m)
    (hτ : m.group1.intercept ≠ m.group2.intercept) :
    ∃ μ₁ μ₂ : ℝ,
      (μ₁ - μ₂) * (observedMean m.group1 μ₁ - observedMean m.group2 μ₂) < 0 ∧
      ((μ₂ < μ₁ ∧ observedMean m.group1 μ₁ < observedMean m.group2 μ₂) ∨
       (μ₁ < μ₂ ∧ observedMean m.group2 μ₂ < observedMean m.group1 μ₁)) := by
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · obtain ⟨μ₁, μ₂, hμ, hobs⟩ := metric_without_scalar_admits_mean_sign_reversal_of_lt hm hlt
    refine ⟨μ₁, μ₂, ?_, Or.inl ⟨hμ, hobs⟩⟩
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hμ) (sub_neg.mpr hobs)
  · rcases hm with ⟨⟨_, hΛ₂⟩, _⟩
    let μ₂ : ℝ := (m.group1.intercept - m.group2.intercept) / (2 * m.group2.loading)
    have hμ₂pos : 0 < μ₂ := div_pos (sub_pos.mpr hgt) (by linarith)
    have hobs2 : observedMean m.group2 μ₂ = (m.group1.intercept + m.group2.intercept) / 2 := by
      dsimp only [observedMean, μ₂]
      have h2Λ : 2 * m.group2.loading ≠ 0 := by linarith
      have hmul :
          m.group2.loading * ((m.group1.intercept - m.group2.intercept) / (2 * m.group2.loading)) =
            (m.group1.intercept - m.group2.intercept) / 2 := by
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
        calc
          m.group2.loading *
                ((m.group1.intercept - m.group2.intercept) / (2 * m.group2.loading)) * 2
              = ((m.group1.intercept - m.group2.intercept) / (2 * m.group2.loading)) *
                  (2 * m.group2.loading) := by ring
          _ = m.group1.intercept - m.group2.intercept := div_mul_cancel₀ _ h2Λ
      rw [hmul]
      ring
    have hobs1 : observedMean m.group1 0 = m.group1.intercept := by
      dsimp only [observedMean]
      ring
    have hobs : observedMean m.group2 μ₂ < observedMean m.group1 0 := by linarith
    refine ⟨0, μ₂, ?_, Or.inr ⟨hμ₂pos, hobs⟩⟩
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hμ₂pos) (sub_pos.mpr hobs)

/-- Under scalar invariance, observed group mean differences are exact positive multiples
of latent mean differences: `E[Y_1] - E[Y_2] = Λ * (μ_1 - μ_2)`. -/
theorem scalar_invariance_mean_diff_eq
    {m : TwoGroupMeasurementModel} (hs : ScalarInvariance m) (μ₁ μ₂ : ℝ) :
    observedMean m.group1 μ₁ - observedMean m.group2 μ₂ =
      m.group1.loading * (μ₁ - μ₂) := by
  rcases hs with ⟨⟨⟨_, _⟩, hΛ⟩, hτ⟩
  dsimp only [observedMean]
  rw [hΛ, hτ]
  ring

/-- Scalar invariance (`Λ_1 = Λ_2 > 0 ∧ τ_1 = τ_2`) is necessary and sufficient for
observed group means to preserve the strict order of latent means across all pairs
`(μ_1, μ_2)`. -/
theorem scalar_invariance_iff_order_preserving_mean_comparison
    (m : TwoGroupMeasurementModel) :
    ScalarInvariance m ↔
      ∀ μ₁ μ₂ : ℝ, observedMean m.group2 μ₂ < observedMean m.group1 μ₁ ↔ μ₂ < μ₁ := by
  constructor
  · intro hs μ₁ μ₂
    have hdiff := scalar_invariance_mean_diff_eq hs μ₁ μ₂
    have hΛ₁ : 0 < m.group1.loading := hs.1.1.1
    constructor
    · intro hlt
      by_contra hle
      have hge : μ₁ ≤ μ₂ := not_lt.mp hle
      have hmul : m.group1.loading * (μ₁ - μ₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hΛ₁.le (sub_nonpos.mpr hge)
      linarith
    · intro hlt
      have hmul : 0 < m.group1.loading * (μ₁ - μ₂) := mul_pos hΛ₁ (sub_pos.mpr hlt)
      linarith
  · intro hord
    have h00 : ¬ (observedMean m.group2 0 < observedMean m.group1 0) := by
      intro hlt
      exact lt_irrefl (0 : ℝ) ((hord 0 0).mp hlt)
    have h00' : observedMean m.group1 0 ≤ observedMean m.group2 0 := not_lt.mp h00
    have hτ_le : m.group1.intercept ≤ m.group2.intercept := by
      dsimp only [observedMean] at h00'
      linarith
    have hτ_ge : m.group2.intercept ≤ m.group1.intercept := by
      by_contra hlt
      have hτlt : m.group1.intercept < m.group2.intercept := not_le.mp hlt
      let M : ℝ := max m.group1.loading 1
      have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right m.group1.loading 1)
      have hΛM : m.group1.loading ≤ M := le_max_left m.group1.loading 1
      let μ₁ : ℝ := (m.group2.intercept - m.group1.intercept) / (2 * M)
      have hμ₁pos : 0 < μ₁ := div_pos (sub_pos.mpr hτlt) (by linarith)
      have hobs := (hord μ₁ 0).mpr hμ₁pos
      dsimp only [observedMean] at hobs
      have hmul : m.group1.loading * μ₁ ≤ M * μ₁ :=
        mul_le_mul_of_nonneg_right hΛM hμ₁pos.le
      have hcancel : M * μ₁ = (m.group2.intercept - m.group1.intercept) / 2 := by
        dsimp only [μ₁]
        have h2M : 2 * M ≠ 0 := by linarith
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
        calc
          M * ((m.group2.intercept - m.group1.intercept) / (2 * M)) * 2
              = ((m.group2.intercept - m.group1.intercept) / (2 * M)) * (2 * M) := by ring
          _ = m.group2.intercept - m.group1.intercept := div_mul_cancel₀ _ h2M
      linarith
    have hτ : m.group1.intercept = m.group2.intercept := le_antisymm hτ_le hτ_ge
    have hΛ₁ : 0 < m.group1.loading := by
      have h10 := (hord 1 0).mpr zero_lt_one
      dsimp only [observedMean] at h10
      linarith
    have hΛ₂ : 0 < m.group2.loading := by
      have h0n := (hord 0 (-1)).mpr (by norm_num)
      dsimp only [observedMean] at h0n
      linarith
    have hΛ_le : m.group1.loading ≤ m.group2.loading := by
      have h11 : ¬ (observedMean m.group2 1 < observedMean m.group1 1) := by
        intro hlt
        exact lt_irrefl (1 : ℝ) ((hord 1 1).mp hlt)
      have h11' : observedMean m.group1 1 ≤ observedMean m.group2 1 := not_lt.mp h11
      dsimp only [observedMean] at h11'
      linarith
    have hΛ_ge : m.group2.loading ≤ m.group1.loading := by
      have hn1 : ¬ (observedMean m.group2 (-1) < observedMean m.group1 (-1)) := by
        intro hlt
        exact lt_irrefl (-1 : ℝ) ((hord (-1) (-1)).mp hlt)
      have hn1' : observedMean m.group1 (-1) ≤ observedMean m.group2 (-1) := not_lt.mp hn1
      dsimp only [observedMean] at hn1'
      linarith
    exact ⟨⟨⟨hΛ₁, hΛ₂⟩, le_antisymm hΛ_le hΛ_ge⟩, hτ⟩

/-- Full characterization pairing sign-preserving cross-group mean comparisons with
exact linear proportionality `E[Y_1] - E[Y_2] = Λ * (μ_1 - μ_2)`. -/
theorem scalar_invariance_characterization (m : TwoGroupMeasurementModel) :
    ScalarInvariance m ↔
      (∀ μ₁ μ₂ : ℝ, observedMean m.group2 μ₂ < observedMean m.group1 μ₁ ↔ μ₂ < μ₁) ∧
      (∀ μ₁ μ₂ : ℝ, observedMean m.group1 μ₁ - observedMean m.group2 μ₂ =
        m.group1.loading * (μ₁ - μ₂)) := by
  constructor
  · intro hs
    exact ⟨(scalar_invariance_iff_order_preserving_mean_comparison m).mp hs,
      scalar_invariance_mean_diff_eq hs⟩
  · rintro ⟨hord, _⟩
    exact (scalar_invariance_iff_order_preserving_mean_comparison m).mpr hord

end MeasurementInvariance

/-! ## Part II: Non-Offsetting IUT / TOST Trial Architecture and Case-Level OR Anti-Dilution -/

section NonOffsettingTrialArchitecture

/-- Non-offsetting Intersection-Union Test (conjunctive gate): every mandatory endpoint
`i` must clear its own threshold `δ i`. -/
def PassesIUT {k : ℕ} (e δ : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, δ i ≤ e i

/-- Weighted linear composite average across `k` endpoints. -/
def weightedComposite {k : ℕ} (w e : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, w i * e i) / (∑ i : Fin k, w i)

/-- Lower one-sided equivalence bound (`-Δ ≤ θ`) in Two One-Sided Tests (TOST). -/
def PassesLowerTOST (θ Δ : ℝ) : Prop :=
  -Δ ≤ θ

/-- Upper one-sided equivalence bound (`θ ≤ Δ`) in Two One-Sided Tests (TOST). -/
def PassesUpperTOST (θ Δ : ℝ) : Prop :=
  θ ≤ Δ

/-- Two One-Sided Tests (TOST) equivalence region `-Δ ≤ θ ≤ Δ`. -/
def PassesTOST (θ Δ : ℝ) : Prop :=
  PassesLowerTOST θ Δ ∧ PassesUpperTOST θ Δ

/-- The TOST equivalence region coincides with `|θ| ≤ Δ`. -/
theorem passesTOST_iff_abs_le (θ Δ : ℝ) :
    PassesTOST θ Δ ↔ |θ| ≤ Δ := by
  dsimp only [PassesTOST, PassesLowerTOST, PassesUpperTOST]
  rw [abs_le]

/-- Two-endpoint representation of TOST as an Intersection-Union Test. -/
def tostEndpoints (θ : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then θ else -θ

/-- Symmetric lower threshold vector `(-Δ, -Δ)` for the two one-sided tests. -/
def tostThresholds (Δ : ℝ) : Fin 2 → ℝ :=
  fun _ => -Δ

/-- TOST is exactly a two-endpoint instance of the non-offsetting conjunctive IUT gate. -/
theorem passesTOST_iff_iut (θ Δ : ℝ) :
    PassesTOST θ Δ ↔ PassesIUT (tostEndpoints θ) (tostThresholds Δ) := by
  dsimp only [PassesTOST, PassesLowerTOST, PassesUpperTOST, PassesIUT, tostEndpoints, tostThresholds]
  constructor
  · rintro ⟨hlo, hhi⟩ i
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      exact hlo
    · rw [ite_eq_right hi]
      linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h1
    exact ⟨h0, by linarith⟩

/-- Any intervention passing the conjunctive IUT gate guarantees a weighted composite
at least as large as the lowest endpoint threshold. -/
theorem passesIUT_implies_weightedComposite_ge_min_threshold
    {k : ℕ} (hk : 0 < k) {w e δ : Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hpass : PassesIUT e δ) :
    Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ δ ≤ weightedComposite w e := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hWpos : 0 < ∑ i : Fin k, w i := Finset.sum_pos (fun i _ => hw i) hne
  set m := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ δ
  dsimp only [weightedComposite]
  rw [le_div_iff₀ hWpos, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hmi : m ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
  have hei : m ≤ e i := le_trans hmi (hpass i)
  calc
    m * w i = w i * m := mul_comm _ _
    _ ≤ w i * e i := mul_le_mul_of_nonneg_left hei (hw i).le

/-- Composite scalar offsetting violation: for any `k ≥ 2` mandatory endpoints, any strictly
positive weights `w`, any designated endpoint `j`, any threshold vector `δ`, any composite
target `M`, and any catastrophe severity `B`, there exists an endpoint profile `e` whose
weighted composite average meets `M` (`weightedComposite w e = M`) while failing endpoint `j`
catastrophically (`e j ≤ -B` and `e j < δ j`), whereas `PassesIUT` strictly rejects `e`. -/
theorem weighted_average_passes_despite_endpoint_catastrophe
    {k : ℕ} (hk : 2 ≤ k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (δ : Fin k → ℝ) (j : Fin k) (M B : ℝ) :
    ∃ e : Fin k → ℝ,
      weightedComposite w e = M ∧
      M ≤ weightedComposite w e ∧
      e j ≤ -B ∧
      e j < δ j ∧
      ¬ PassesIUT e δ := by
  have hcard : 2 ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    exact hk
  let d : ℝ := δ j - min (-B) (δ j - 1)
  have hd : 0 < d := by
    have hle : min (-B) (δ j - 1) ≤ δ j - 1 := min_le_right (-B) (δ j - 1)
    dsimp only [d]
    linarith
  obtain ⟨e, hcomp, hej, hej_lt, _⟩ :=
    DDF.Foundations.OrderAndLattices.weighted_average_violates_box_floor
      hcard w hw j (δ j) d M hd
  refine ⟨e, hcomp, le_of_eq hcomp.symm, ?_, hej_lt, ?_⟩
  · have hcB : min (-B) (δ j - 1) ≤ -B := min_le_left (-B) (δ j - 1)
    dsimp only [d] at hej
    linarith
  · intro hpass
    exact hej_lt.not_ge (hpass j)

/-- Componentwise Berger Intersection-Union probability inequality: the probability of
simultaneously triggering every rejection region `R_j` never exceeds the probability of
any single component rejection region `R_i`. -/
theorem iut_type_i_error_le_component
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} (R : ι → Set Ω) (i : ι) :
    P.real (⋂ j, R j) ≤ P.real (R i) :=
  measureReal_mono (Set.iInter_subset R i) (measure_ne_top P _)

/-- Exact Berger Intersection-Union size bound without multiplicity penalty:
for any nonempty finite family of component rejection events `R_i`,
`P(⋂ i, R_i) ≤ min_i P(R_i)`. -/
theorem iut_type_i_error_bounded_by_max_component
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (R : ι → Set Ω) :
    P.real (⋂ i, R i) ≤ Finset.univ.inf' hne (fun i => P.real (R i)) := by
  rw [Finset.le_inf'_iff]
  intro i _
  exact iut_type_i_error_le_component P R i

/-- Nominal level-`α` control for an Intersection-Union Test without Bonferroni adjustment:
under any null distribution where at least one component test has Type I error at most `α`
(even if all other components reject with probability `1`), the conjunctive IUT rejection
probability remains at most `α`. -/
theorem iut_level_alpha_no_multiplicity_penalty
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (R : ι → Set Ω) {α : ℝ} (hnull : ∃ i : ι, P.real (R i) ≤ α) :
    P.real (⋂ i, R i) ≤ α := by
  have hmin := iut_type_i_error_bounded_by_max_component P hne R
  have hle : Finset.univ.inf' hne (fun i => P.real (R i)) ≤ α := by
    rw [Finset.inf'_le_iff]
    obtain ⟨i, hi⟩ := hnull
    exact ⟨i, Finset.mem_univ i, hi⟩
  exact le_trans hmin hle

/-- Case-level OR breach predicate: case `x` suffers a breach if any monitored endpoint fails. -/
def CaseBreach {Ω ι : Type*} (Fail : ι → Set Ω) (x : Ω) : Prop :=
  ∃ j : ι, x ∈ Fail j

/-- Event of all cases exhibiting at least one safety breach under case-level OR. -/
def breachEvent {Ω ι : Type*} (Fail : ι → Set Ω) : Set Ω :=
  {x | CaseBreach Fail x}

/-- The case-level OR breach event is identically the indexed union `⋃ j, Fail j`. -/
theorem breachEvent_eq_iUnion {Ω ι : Type*} (Fail : ι → Set Ω) :
    breachEvent Fail = ⋃ j, Fail j := by
  ext x
  exact Set.mem_iUnion.symm

/-- Endpoint-averaged failure rate across `m` monitored endpoints. -/
def averageFailureRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (Fail : Fin m → Set Ω) : ℝ :=
  (∑ j : Fin m, P.real (Fail j)) / (m : ℝ)

/-- Case-level OR preserves full sensitivity to the worst-failing endpoint:
`max_j P(Fail_j) ≤ P(⋃ j, Fail_j)`. -/
theorem case_level_or_ge_max_failure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (Fail : ι → Set Ω) :
    Finset.univ.sup' hne (fun j => P.real (Fail j)) ≤ P.real (breachEvent Fail) := by
  rw [breachEvent_eq_iUnion, Finset.sup'_le_iff]
  intro j _
  exact measureReal_mono (Set.subset_iUnion Fail j) (measure_ne_top P _)

/-- The endpoint-averaged failure rate never exceeds the maximum single-endpoint failure rate. -/
theorem averageFailureRate_le_max_failure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (hm : 0 < m) (Fail : Fin m → Set Ω) :
    averageFailureRate P Fail ≤
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => P.real (Fail j)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set M := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => P.real (Fail j))
  dsimp only [averageFailureRate]
  rw [div_le_iff₀ hmpos]
  calc
    ∑ j : Fin m, P.real (Fail j)
        ≤ ∑ _j : Fin m, M := by
          apply Finset.sum_le_sum
          intro j _
          exact Finset.le_sup' (fun j => P.real (Fail j)) (Finset.mem_univ j)
    _ = M * (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Case-level OR anti-dilution theorem:
1. For every family of `m ≥ 1` failure events, `averageFailureRate ≤ max_j P(Fail_j) ≤ P(⋃ j, Fail_j)`.
2. When endpoint `j₀` carries a safety breach while the other `m - 1` endpoints are clean
   (`Fail j = ∅` for `j ≠ j₀`), endpoint averaging dilutes the breach probability by the
   exact factor `1 / m` (`averageFailureRate = P(Fail j₀) / m`), whereas case-level OR
   retains the full undiluted probability `P(breachEvent Fail) = P(Fail j₀)`.
3. Whenever `m ≥ 2` and `P(Fail j₀) > 0`, averaging strictly under-reports the breach
   relative to case-level OR. -/
theorem case_level_or_prevents_failure_dilution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (Fail : Fin m → Set Ω) (j₀ : Fin m)
    (hclean : ∀ j : Fin m, j ≠ j₀ → Fail j = ∅) :
    averageFailureRate P Fail ≤
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => P.real (Fail j)) ∧
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => P.real (Fail j)) ≤
      P.real (breachEvent Fail) ∧
    averageFailureRate P Fail = P.real (Fail j₀) / (m : ℝ) ∧
    P.real (breachEvent Fail) = P.real (Fail j₀) ∧
    (2 ≤ m → 0 < P.real (Fail j₀) → averageFailureRate P Fail < P.real (breachEvent Fail)) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have havg_le := averageFailureRate_le_max_failure P hm Fail
  have hmax_le := case_level_or_ge_max_failure P hne Fail
  have hbreach : breachEvent Fail = Fail j₀ := by
    ext x
    simp only [breachEvent, CaseBreach, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : j = j₀
      · exact h ▸ hj
      · rw [hclean j h] at hj
        exact False.elim hj
    · intro hx
      exact ⟨j₀, hx⟩
  have hsum : ∑ j : Fin m, P.real (Fail j) = P.real (Fail j₀) := by
    have hterm : ∀ j : Fin m, P.real (Fail j) = if j = j₀ then P.real (Fail j₀) else 0 := by
      intro j
      by_cases h : j = j₀
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, hclean j h, measureReal_empty]
    calc
      ∑ j : Fin m, P.real (Fail j)
          = ∑ j : Fin m, (if j = j₀ then P.real (Fail j₀) else 0) :=
            Finset.sum_congr rfl (fun j _ => hterm j)
      _ = P.real (Fail j₀) := by
            rw [Finset.sum_ite_eq' Finset.univ j₀ (fun _ => P.real (Fail j₀)),
                ite_eq_left (Finset.mem_univ j₀)]
  have havg_eq : averageFailureRate P Fail = P.real (Fail j₀) / (m : ℝ) := by
    dsimp only [averageFailureRate]
    rw [hsum]
  have hor_eq : P.real (breachEvent Fail) = P.real (Fail j₀) := by
    rw [hbreach]
  refine ⟨havg_le, hmax_le, havg_eq, hor_eq, ?_⟩
  intro hm2 hpos
  rw [havg_eq, hor_eq]
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmgt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  rw [div_lt_iff₀ hmpos]
  have hprod : 0 < P.real (Fail j₀) * ((m : ℝ) - 1) := mul_pos hpos (sub_pos.mpr hmgt1)
  rw [mul_sub, mul_one] at hprod
  linarith

/-- Asymptotic dilution under endpoint averaging versus invariance of case-level OR:
for any safety-breach event `E` and any tolerance `ε > 0`, padding with sufficiently many
clean endpoints drives the endpoint-averaged failure rate strictly below `ε` while
case-level OR retains the exact breach probability `P(E)`. -/
theorem case_level_or_anti_dilution_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Set Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ Fail : Fin m → Set Ω,
      averageFailureRate P Fail < ε ∧ P.real (breachEvent Fail) = P.real E := by
  obtain ⟨N, hN⟩ := exists_nat_gt (P.real E / ε)
  let m : ℕ := N + 1
  have hm : 0 < m := Nat.succ_pos N
  have hm_gt : P.real E / ε < (m : ℝ) := by
    have h1 : (N : ℝ) < (m : ℝ) := by
      dsimp only [m]
      push_cast
      linarith
    exact lt_trans hN h1
  let j₀ : Fin m := ⟨0, hm⟩
  let Fail : Fin m → Set Ω := fun j => if j = j₀ then E else ∅
  have hclean : ∀ j : Fin m, j ≠ j₀ → Fail j = ∅ := by
    intro j hj
    dsimp only [Fail]
    rw [ite_eq_right hj]
  have h0 : Fail j₀ = E := by
    dsimp only [Fail]
    rw [ite_eq_left rfl]
  have hdil := case_level_or_prevents_failure_dilution P hm Fail j₀ hclean
  refine ⟨m, hm, Fail, ?_, ?_⟩
  · rw [hdil.2.2.1, h0]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [div_lt_iff₀ hmpos, mul_comm]
    exact (div_lt_iff₀ hε).mp hm_gt
  · rw [hdil.2.2.2.1, h0]

end NonOffsettingTrialArchitecture

/-! ## Part III: Post-Randomization ITT Conditioning Bias and Gelman-Stern Fallacy -/

section PostRandomizationBiasAndGelmanStern

/-- Bernoulli probability weight `true ↦ p`, `false ↦ 1 - p`. -/
def armWeight (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

/-- Independent joint distribution over randomized treatment assignment `t : Bool`
(assigned with probability `p`) and baseline frailty `u : Bool` (prevalence `π`). -/
def jointMass (p π : ℝ) (t u : Bool) : ℝ :=
  armWeight p t * armWeight π u

/-- Total randomized probability mass assigned to treatment arm `t`. -/
def armMass (p π : ℝ) (t : Bool) : ℝ :=
  jointMass p π t true + jointMass p π t false

/-- Unconditioned Intention-To-Treat (ITT) conditional mean `E[Y | T = t]`. -/
def ittArmMean (p π : ℝ) (Y : Bool → Bool → ℝ) (t : Bool) : ℝ :=
  (jointMass p π t true * Y t true + jointMass p π t false * Y t false) / armMass p π t

/-- Unconditioned Intention-To-Treat (ITT) contrast `E[Y | T = 1] - E[Y | T = 0]`. -/
def ittEstimate (p π : ℝ) (Y : Bool → Bool → ℝ) : ℝ :=
  ittArmMean p π Y true - ittArmMean p π Y false

/-- Sharp null hypothesis: exact zero individual causal effect `Y_i(1) = Y_i(0)` for
every baseline frailty stratum `u`. -/
def SharpNull (Y : Bool → Bool → ℝ) : Prop :=
  ∀ u : Bool, Y true u = Y false u

/-- True population Average Treatment Effect `E[Y(1) - Y(0)]`. -/
def trueATE (π : ℝ) (Y : Bool → Bool → ℝ) : ℝ :=
  π * (Y true true - Y false true) + (1 - π) * (Y true false - Y false false)

/-- Arm-specific marginal compliance probability `P(C = 1 | T = t)`. -/
def complyRate (π : ℝ) (C : Bool → Bool → ℝ) (t : Bool) : ℝ :=
  π * C t true + (1 - π) * C t false

/-- Joint probability mass `P(T = t, C = 1)` of compliers within arm `t`. -/
def ppArmMass (p π : ℝ) (C : Bool → Bool → ℝ) (t : Bool) : ℝ :=
  jointMass p π t true * C t true + jointMass p π t false * C t false

/-- Post-randomization per-protocol conditional mean `E[Y | T = t, C = 1]`. -/
def ppArmMean (p π : ℝ) (Y C : Bool → Bool → ℝ) (t : Bool) : ℝ :=
  (jointMass p π t true * C t true * Y t true +
    jointMass p π t false * C t false * Y t false) / ppArmMass p π C t

/-- Per-protocol contrast `E[Y | T = 1, C = 1] - E[Y | T = 0, C = 1]` conditioned on
post-randomization compliers. -/
def perProtocolEstimate (p π : ℝ) (Y C : Bool → Bool → ℝ) : ℝ :=
  ppArmMean p π Y C true - ppArmMean p π Y C false

/-- When `0 < p < 1` and `0 < π < 1`, the 4-cell randomized joint law `(T, U)` assigns
strictly positive mass to every cell and sums to `1`. -/
theorem jointMass_is_prob {p π : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hπ0 : 0 < π) (hπ1 : π < 1) :
    (∀ t u : Bool, 0 < jointMass p π t u) ∧
    jointMass p π true true + jointMass p π true false +
      jointMass p π false true + jointMass p π false false = 1 := by
  refine ⟨?_, ?_⟩
  · intro t u
    cases t with
    | false =>
      cases u with
      | false =>
        simp only [jointMass, armWeight]
        exact mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hπ1)
      | true =>
        simp only [jointMass, armWeight]
        exact mul_pos (sub_pos.mpr hp1) hπ0
    | true =>
      cases u with
      | false =>
        simp only [jointMass, armWeight]
        exact mul_pos hp0 (sub_pos.mpr hπ1)
      | true =>
        simp only [jointMass, armWeight]
        exact mul_pos hp0 hπ0
  · simp only [jointMass, armWeight]
    ring

/-- Under randomization (`T ⊥ U`, `0 < p < 1`), the unconditioned ITT arm mean recovers
the population potential-outcome mean `E[Y(t)] = π * Y(t, frail) + (1 - π) * Y(t, robust)`. -/
theorem ittArmMean_eq {p π : ℝ} (Y : Bool → Bool → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (t : Bool) :
    ittArmMean p π Y t = π * Y t true + (1 - π) * Y t false := by
  cases t with
  | false =>
    dsimp only [ittArmMean]
    have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    have hden : armMass p π false = 1 - p := by
      simp only [armMass, jointMass, armWeight]
      ring
    rw [hden, div_eq_iff h1mp]
    simp only [jointMass, armWeight]
    ring
  | true =>
    dsimp only [ittArmMean]
    have hden : armMass p π true = p := by
      simp only [armMass, jointMass, armWeight]
      ring
    rw [hden, div_eq_iff hp0.ne']
    simp only [jointMass, armWeight]
    ring

/-- Unconditioned ITT identifies the exact population Average Treatment Effect. -/
theorem ittEstimate_eq_trueATE {p π : ℝ} (Y : Bool → Bool → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ittEstimate p π Y = trueATE π Y := by
  dsimp only [ittEstimate, trueATE]
  rw [ittArmMean_eq Y hp0 hp1 true, ittArmMean_eq Y hp0 hp1 false]
  ring

/-- Under the sharp null hypothesis (`Y_i(1) = Y_i(0)` for every stratum), both the true
population ATE and the unconditioned ITT estimate vanish identically. -/
theorem itt_unbiased_under_sharp_null {p π : ℝ} {Y : Bool → Bool → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hnull : SharpNull Y) :
    trueATE π Y = 0 ∧ ittEstimate p π Y = 0 := by
  have hate : trueATE π Y = 0 := by
    dsimp only [trueATE]
    rw [hnull true, hnull false]
    ring
  rw [ittEstimate_eq_trueATE Y hp0 hp1]
  exact ⟨hate, hate⟩

/-- Simplification of the treated per-protocol mean `E[Y | T = 1, C = 1]`. -/
theorem ppArmMean_eq_true {p π : ℝ} {Y C : Bool → Bool → ℝ}
    (hp0 : 0 < p) (hD₁ : complyRate π C true ≠ 0) :
    ppArmMean p π Y C true =
      (π * C true true * Y true true + (1 - π) * C true false * Y true false) /
        complyRate π C true := by
  dsimp only [ppArmMean]
  have hmass : ppArmMass p π C true = p * complyRate π C true := by
    simp only [ppArmMass, complyRate, jointMass, armWeight]
    ring
  rw [hmass, div_eq_div_iff (mul_ne_zero hp0.ne' hD₁) hD₁]
  simp only [jointMass, armWeight]
  ring

/-- Simplification of the control per-protocol mean `E[Y | T = 0, C = 1]`. -/
theorem ppArmMean_eq_false {p π : ℝ} {Y C : Bool → Bool → ℝ}
    (hp1 : p < 1) (hD₀ : complyRate π C false ≠ 0) :
    ppArmMean p π Y C false =
      (π * C false true * Y false true + (1 - π) * C false false * Y false false) /
        complyRate π C false := by
  dsimp only [ppArmMean]
  have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hmass : ppArmMass p π C false = (1 - p) * complyRate π C false := by
    simp only [ppArmMass, complyRate, jointMass, armWeight]
    ring
  rw [hmass, div_eq_div_iff (mul_ne_zero h1mp hD₀) hD₀]
  simp only [jointMass, armWeight]
  ring

/-- Exact closed-form collider stratification bias of per-protocol conditioning under the
sharp null (`Y(1, u) = Y(0, u)`): conditioning on post-randomization compliers (`C = 1`)
induces the spurious contrast
`π * (1 - π) * (y_frail - y_robust) * (C_11 * C_00 - C_10 * C_01) / (D_1 * D_0)`. -/
theorem perProtocolEstimate_exact_under_sharp_null
    {p π : ℝ} {Y C : Bool → Bool → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hD₁ : complyRate π C true ≠ 0) (hD₀ : complyRate π C false ≠ 0)
    (hnull : SharpNull Y) :
    perProtocolEstimate p π Y C =
      π * (1 - π) * (Y false true - Y false false) *
        (C true true * C false false - C true false * C false true) /
        (complyRate π C true * complyRate π C false) := by
  dsimp only [perProtocolEstimate]
  rw [ppArmMean_eq_true hp0 hD₁, ppArmMean_eq_false hp1 hD₀, hnull true, hnull false]
  rw [eq_div_iff (mul_ne_zero hD₁ hD₀)]
  set N₁ := π * C true true * Y false true + (1 - π) * C true false * Y false false
  set N₀ := π * C false true * Y false true + (1 - π) * C false false * Y false false
  calc
    (N₁ / complyRate π C true - N₀ / complyRate π C false) *
        (complyRate π C true * complyRate π C false)
        = (N₁ / complyRate π C true * complyRate π C true) * complyRate π C false -
          (N₀ / complyRate π C false * complyRate π C false) * complyRate π C true := by ring
    _ = N₁ * complyRate π C false - N₀ * complyRate π C true := by
          rw [div_mul_cancel₀ N₁ hD₁, div_mul_cancel₀ N₀ hD₀]
    _ = π * (1 - π) * (Y false true - Y false false) *
          (C true true * C false false - C true false * C false true) := by
          dsimp only [N₁, N₀, complyRate]
          ring

private def bernoulliLaw (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ Bool where
  prob := armWeight π
  nonneg := fun b => by cases b <;> dsimp only [armWeight] <;> linarith
  sum_one := by
    rw [Fintype.sum_bool]
    dsimp only [armWeight]
    ring

private theorem expectation_bernoulliLaw {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (f : Bool → ℝ) :
    DDF.Foundations.FiniteProbabilityAndTilting.expectation (bernoulliLaw π h0 h1) f =
      π * f true + (1 - π) * f false := by
  dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation, bernoulliLaw]
  rw [Fintype.sum_bool]
  dsimp only [armWeight]

private theorem bernoulliLaw_covariance {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1)
    (X Y : Bool → ℝ) :
    DDF.Foundations.FiniteProbabilityAndTilting.covariance (bernoulliLaw π h0 h1) X Y =
      π * (1 - π) * (X true - X false) * (Y true - Y false) := by
  rw [DDF.Foundations.FiniteProbabilityAndTilting.covariance_eq_mixed_moment,
    expectation_bernoulliLaw, expectation_bernoulliLaw, expectation_bernoulliLaw]
  ring

private theorem ppArmMean_sub_ittArmMean_eq_robertson_price
    {p π : ℝ} {Y C : Bool → Bool → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (t : Bool) (hDt : complyRate π C t ≠ 0) :
    ppArmMean p π Y C t - ittArmMean p π Y t =
      DDF.Foundations.FiniteProbabilityAndTilting.covariance
        (bernoulliLaw π hπ0 hπ1) (C t) (Y t) / complyRate π C t := by
  have hEC : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (bernoulliLaw π hπ0 hπ1) (C t) = complyRate π C t :=
    expectation_bernoulliLaw hπ0 hπ1 (C t)
  have hW : DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation
      (bernoulliLaw π hπ0 hπ1) (C t) (Y t) = ppArmMean p π Y C t := by
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation]
    rw [hEC, expectation_bernoulliLaw]
    cases t with
    | false => rw [ppArmMean_eq_false hp1 hDt]; congr 1; ring
    | true => rw [ppArmMean_eq_true hp0 hDt]; congr 1; ring
  have hsel := DDF.Foundations.FiniteProbabilityAndTilting.robertson_price_selection_identity
    (bernoulliLaw π hπ0 hπ1) (C t) (Y t) (by rw [hEC]; exact hDt)
  rw [hW, hEC, expectation_bernoulliLaw, ← ittArmMean_eq Y hp0 hp1 t] at hsel
  exact hsel

/-- Under the sharp null, post-randomization per-protocol conditioning yields a strictly
nonzero spurious effect if and only if baseline frailty shifts outcome (`y_frail ≠ y_robust`)
and compliance odds differ across arms by frailty (`C_11 * C_00 ≠ C_10 * C_01`). -/
theorem perProtocolEstimate_ne_zero_iff_under_sharp_null
    {p π : ℝ} {Y C : Bool → Bool → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hπ0 : 0 < π) (hπ1 : π < 1)
    (hD₁ : complyRate π C true ≠ 0) (hD₀ : complyRate π C false ≠ 0)
    (hnull : SharpNull Y) :
    perProtocolEstimate p π Y C ≠ 0 ↔
      Y false true ≠ Y false false ∧
      C true true * C false false ≠ C true false * C false true := by
  have h1 := ppArmMean_sub_ittArmMean_eq_robertson_price (Y := Y) hp0 hp1 hπ0.le hπ1.le true hD₁
  have h0 := ppArmMean_sub_ittArmMean_eq_robertson_price (Y := Y) hp0 hp1 hπ0.le hπ1.le false hD₀
  have hitt : ittArmMean p π Y true - ittArmMean p π Y false = 0 :=
    (itt_unbiased_under_sharp_null hp0 hp1 hnull).2
  have hsub : perProtocolEstimate p π Y C =
      DDF.Foundations.FiniteProbabilityAndTilting.covariance
        (bernoulliLaw π hπ0.le hπ1.le) (C true) (Y true) / complyRate π C true -
      DDF.Foundations.FiniteProbabilityAndTilting.covariance
        (bernoulliLaw π hπ0.le hπ1.le) (C false) (Y false) / complyRate π C false := by
    dsimp only [perProtocolEstimate]
    linarith
  have hpp : perProtocolEstimate p π Y C =
      π * (1 - π) * (Y false true - Y false false) *
        (C true true * C false false - C true false * C false true) /
        (complyRate π C true * complyRate π C false) := by
    rw [hsub, bernoulliLaw_covariance, bernoulliLaw_covariance, hnull true, hnull false]
    field_simp [hD₁, hD₀]
    dsimp only [complyRate]
    ring
  rw [hpp]
  constructor
  · intro hne
    constructor
    · intro hy
      apply hne
      rw [hy, sub_self, mul_zero, zero_mul, zero_div]
    · intro hc
      apply hne
      rw [hc, sub_self, mul_zero, zero_div]
  · rintro ⟨hy, hc⟩
    exact div_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hπ0.ne' (sub_pos.mpr hπ1).ne') (sub_ne_zero.mpr hy))
        (sub_ne_zero.mpr hc))
      (mul_ne_zero hD₁ hD₀)

/-- Zero-effect outcome function depending only on baseline frailty (`true` = frail has
outcome `0`; `false` = robust has outcome `1`), independent of treatment assignment `t`. -/
def frailtyOutcome : Bool → Bool → ℝ
  | _, true => 0
  | _, false => 1

/-- Treatment-and-frailty dependent compliance indicator: all control subjects comply (`1`),
while in the treatment arm frail subjects drop out (`0`) and robust subjects comply (`1`). -/
def sideEffectCompliance : Bool → Bool → ℝ
  | true, true => 0
  | true, false => 1
  | false, true => 1
  | false, false => 1

/-- Constructive post-randomization conditioning / per-protocol selection bias theorem:
in a balanced randomized trial (`p = 1 / 2`, `π = 1 / 2`) with exact zero individual causal
effect (`Y_i(1) = Y_i(0)` for every stratum `u`), true `ATE = 0` and unconditioned ITT
equals `0`, yet conditioning on post-randomization compliers (`C = 1`) produces a strictly
nonzero spurious treatment effect (`E[Y | T = 1, C = 1] = 1 ≠ 1 / 2 = E[Y | T = 0, C = 1]`,
spurious contrast `+1 / 2`). -/
theorem post_randomization_conditioning_biases_zero_ate :
    ∃ (p π : ℝ) (Y C : Bool → Bool → ℝ),
      0 < p ∧ p < 1 ∧ 0 < π ∧ π < 1 ∧
      (∀ t u : Bool, C t u = 0 ∨ C t u = 1) ∧
      SharpNull Y ∧
      trueATE π Y = 0 ∧
      ittEstimate p π Y = 0 ∧
      0 < ppArmMass p π C true ∧
      0 < ppArmMass p π C false ∧
      ppArmMean p π Y C true ≠ ppArmMean p π Y C false ∧
      perProtocolEstimate p π Y C ≠ 0 := by
  have hnull : SharpNull frailtyOutcome := fun u => by cases u <;> rfl
  have hD₁ : complyRate (1 / 2) sideEffectCompliance true ≠ 0 := by
    dsimp only [complyRate, sideEffectCompliance]
    norm_num
  have hD₀ : complyRate (1 / 2) sideEffectCompliance false ≠ 0 := by
    dsimp only [complyRate, sideEffectCompliance]
    norm_num
  have hpp_ne : perProtocolEstimate (1 / 2) (1 / 2) frailtyOutcome sideEffectCompliance ≠ 0 :=
    (perProtocolEstimate_ne_zero_iff_under_sharp_null (p := 1 / 2) (π := 1 / 2)
      (Y := frailtyOutcome) (C := sideEffectCompliance)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD₁ hD₀ hnull).mpr
      ⟨by dsimp only [frailtyOutcome]; norm_num, by dsimp only [sideEffectCompliance]; norm_num⟩
  refine ⟨1 / 2, 1 / 2, frailtyOutcome, sideEffectCompliance,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, hnull, ?_, ?_, ?_, ?_, ?_, hpp_ne⟩
  · intro t u
    cases t <;> cases u <;> simp [sideEffectCompliance]
  · simp only [trueATE, frailtyOutcome]
    ring
  · exact (itt_unbiased_under_sharp_null (p := 1 / 2) (π := 1 / 2)
      (Y := frailtyOutcome) (by norm_num) (by norm_num) hnull).2
  · simp only [ppArmMass, jointMass, armWeight, sideEffectCompliance]
    norm_num
  · simp only [ppArmMass, jointMass, armWeight, sideEffectCompliance]
    norm_num
  · exact sub_ne_zero.mp hpp_ne

/-- Standard two-sided 95% normal critical threshold approximation `1.96 = 196 / 100`. -/
def zCrit95 : ℝ := 196 / 100

/-- Individual Gaussian z-statistic `z = d / s`. -/
def zStat (d s : ℝ) : ℝ := d / s

/-- Standard error `sqrt(s_1^2 + s_2^2)` of the difference of two independent estimators. -/
def diffSE (s₁ s₂ : ℝ) : ℝ := Real.sqrt (s₁ ^ 2 + s₂ ^ 2)

/-- Difference z-statistic `(d_1 - d_2) / sqrt(s_1^2 + s_2^2)` comparing two independent
estimates. -/
def diffZStat (d₁ s₁ d₂ s₂ : ℝ) : ℝ := (d₁ - d₂) / diffSE s₁ s₂

/-- Exact squared-inequality characterization of the difference z-statistic threshold:
for `s_1, s_2, z > 0`, `|z_diff| < z` if and only if `(d_1 - d_2)^2 < z^2 * (s_1^2 + s_2^2)`. -/
theorem abs_diffZStat_lt_iff_sq_lt
    (d₁ d₂ s₁ s₂ z : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hz : 0 < z) :
    |diffZStat d₁ s₁ d₂ s₂| < z ↔ (d₁ - d₂) ^ 2 < z ^ 2 * (s₁ ^ 2 + s₂ ^ 2) := by
  have hsum : 0 < s₁ ^ 2 + s₂ ^ 2 := add_pos (pow_pos hs₁ 2) (pow_pos hs₂ 2)
  have hse : 0 < diffSE s₁ s₂ := Real.sqrt_pos.mpr hsum
  have hse_sq : diffSE s₁ s₂ ^ 2 = s₁ ^ 2 + s₂ ^ 2 := Real.sq_sqrt hsum.le
  have habs : |diffZStat d₁ s₁ d₂ s₂| = |d₁ - d₂| / diffSE s₁ s₂ := by
    dsimp only [diffZStat]
    rw [abs_div, abs_of_pos hse]
  rw [habs, div_lt_iff₀ hse]
  have ha : 0 ≤ |d₁ - d₂| := abs_nonneg (d₁ - d₂)
  have hb : 0 < z * diffSE s₁ s₂ := mul_pos hz hse
  have hsq_a : |d₁ - d₂| ^ 2 = (d₁ - d₂) ^ 2 := sq_abs (d₁ - d₂)
  have hsq_b : (z * diffSE s₁ s₂) ^ 2 = z ^ 2 * (s₁ ^ 2 + s₂ ^ 2) := by
    rw [mul_pow, hse_sq]
  constructor
  · intro hlt
    have hprod : 0 < (z * diffSE s₁ s₂ - |d₁ - d₂|) * (z * diffSE s₁ s₂ + |d₁ - d₂|) :=
      mul_pos (by linarith) (by linarith)
    have hdiff : (z * diffSE s₁ s₂) ^ 2 - |d₁ - d₂| ^ 2 =
        (z * diffSE s₁ s₂ - |d₁ - d₂|) * (z * diffSE s₁ s₂ + |d₁ - d₂|) := by ring
    linarith
  · intro hsq
    by_contra hle
    have hge : z * diffSE s₁ s₂ ≤ |d₁ - d₂| := not_lt.mp hle
    have hprod : 0 ≤ (|d₁ - d₂| - z * diffSE s₁ s₂) * (|d₁ - d₂| + z * diffSE s₁ s₂) :=
      mul_nonneg (by linarith) (by linarith)
    have hdiff : |d₁ - d₂| ^ 2 - (z * diffSE s₁ s₂) ^ 2 =
        (|d₁ - d₂| - z * diffSE s₁ s₂) * (|d₁ - d₂| + z * diffSE s₁ s₂) := by ring
    linarith

/-- Gelman-Stern interaction fallacy: for any target precision `ε > 0`, there constructively
exist two independent estimates `(d_1, s_1)` and `(d_2, s_2)` with positive standard errors
such that:
1. Study 1 is statistically significant (`d_1 / s_1 > 196 / 100`),
2. Study 2 is not statistically significant (`0 < d_2 / s_2 < 196 / 100`),
3. The squared difference satisfies `(d_1 - d_2)^2 < (196 / 100)^2 * (s_1^2 + s_2^2)`,
4. The difference z-statistic is strictly non-significant (`|z_diff| < 196 / 100`), and
5. `|z_diff| < ε`, showing the difference z-statistic can be arbitrarily close to `0`. -/
theorem significant_minus_nonsignificant_not_significant {ε : ℝ} (hε : 0 < ε) :
    ∃ d₁ s₁ d₂ s₂ : ℝ,
      0 < s₁ ∧ 0 < s₂ ∧
      zCrit95 < zStat d₁ s₁ ∧
      0 < zStat d₂ s₂ ∧ zStat d₂ s₂ < zCrit95 ∧
      (d₁ - d₂) ^ 2 < zCrit95 ^ 2 * (s₁ ^ 2 + s₂ ^ 2) ∧
      |diffZStat d₁ s₁ d₂ s₂| < zCrit95 ∧
      |diffZStat d₁ s₁ d₂ s₂| < ε := by
  let δ : ℝ := min ε 1 / 2
  have hδpos : 0 < δ := by
    dsimp only [δ]
    have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
    linarith
  have hδltε : δ < ε := by
    dsimp only [δ]
    have hle : min ε 1 ≤ ε := min_le_left ε 1
    linarith
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hle : min ε 1 ≤ 1 := min_le_right ε 1
    linarith
  let d₁ : ℝ := zCrit95 + δ / 2
  let d₂ : ℝ := zCrit95 - δ / 2
  have hdiff : d₁ - d₂ = δ := by
    dsimp only [d₁, d₂]
    ring
  have hsqCrit : (d₁ - d₂) ^ 2 < zCrit95 ^ 2 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by
    rw [hdiff]
    have hprod : 0 ≤ (1 / 2 - δ) * (1 / 2 + δ) := mul_nonneg (by linarith) (by linarith)
    have hδsq : δ ^ 2 ≤ 1 / 4 := by
      have hid : (1 / 4 : ℝ) - δ ^ 2 = (1 / 2 - δ) * (1 / 2 + δ) := by ring
      linarith
    have hz : (1 / 4 : ℝ) < zCrit95 ^ 2 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by
      dsimp only [zCrit95]
      norm_num
    linarith
  have hsqEps : (d₁ - d₂) ^ 2 < ε ^ 2 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by
    rw [hdiff]
    have hprod : 0 < (ε - δ) * (ε + δ) := mul_pos (by linarith) (by linarith)
    have hδsq : δ ^ 2 < ε ^ 2 := by
      have hid : ε ^ 2 - δ ^ 2 = (ε - δ) * (ε + δ) := by ring
      linarith
    have hεsq : 0 < ε ^ 2 := pow_pos hε 2
    have h2 : ε ^ 2 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 2 * ε ^ 2 := by ring
    linarith
  have hzCritPos : 0 < zCrit95 := by
    dsimp only [zCrit95]
    norm_num
  refine ⟨d₁, 1, d₂, 1, zero_lt_one, zero_lt_one, ?_, ?_, ?_, hsqCrit, ?_, ?_⟩
  · dsimp only [zStat, d₁]
    rw [div_one]
    linarith
  · dsimp only [zStat, d₂, zCrit95]
    rw [div_one]
    linarith
  · dsimp only [zStat, d₂]
    rw [div_one]
    linarith
  · exact (abs_diffZStat_lt_iff_sq_lt d₁ d₂ 1 1 zCrit95 zero_lt_one zero_lt_one hzCritPos).mpr
      hsqCrit
  · exact (abs_diffZStat_lt_iff_sq_lt d₁ d₂ 1 1 ε zero_lt_one zero_lt_one hε).mpr hsqEps

/-- Exact zero-difference Gelman-Stern witness: two studies with identical point estimates
(`d_1 = d_2 = 3`) and different precision (`s_1 = 1`, `s_2 = 2`) yield one significant test
(`z_1 = 3 > 1.96`), one non-significant test (`z_2 = 1.5 < 1.96`), and an identically zero
difference z-statistic (`z_diff = 0`). -/
theorem gelman_stern_exact_zero_difference :
    zCrit95 < zStat 3 1 ∧
    0 < zStat 3 2 ∧ zStat 3 2 < zCrit95 ∧
    diffZStat 3 1 3 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [zCrit95, zStat]
    norm_num
  · dsimp only [zStat]
    norm_num
  · dsimp only [zCrit95, zStat]
    norm_num
  · dsimp only [diffZStat]
    simp only [sub_self, zero_div]

/-- Classic equal-standard-error Gelman-Stern witness (`d_1 = 2.5`, `d_2 = 1.5`,
`s_1 = s_2 = 1`): `z_1 = 2.5 > 1.96`, `z_2 = 1.5 < 1.96`, yet
`(d_1 - d_2)^2 = 1 < 1.96^2 * 2`, so `|z_diff| < 1.96`. -/
theorem gelman_stern_equal_se_classic_witness :
    zCrit95 < zStat (5 / 2) 1 ∧
    0 < zStat (3 / 2) 1 ∧ zStat (3 / 2) 1 < zCrit95 ∧
    ((5 / 2 : ℝ) - 3 / 2) ^ 2 < zCrit95 ^ 2 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ∧
    |diffZStat (5 / 2) 1 (3 / 2) 1| < zCrit95 := by
  have hsq : ((5 / 2 : ℝ) - 3 / 2) ^ 2 < zCrit95 ^ 2 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by
    dsimp only [zCrit95]
    norm_num
  have hzCritPos : 0 < zCrit95 := by
    dsimp only [zCrit95]
    norm_num
  refine ⟨by dsimp only [zCrit95, zStat]; norm_num, by dsimp only [zStat]; norm_num,
    by dsimp only [zCrit95, zStat]; norm_num, hsq, ?_⟩
  exact (abs_diffZStat_lt_iff_sq_lt (5 / 2) (3 / 2) 1 1 zCrit95
    zero_lt_one zero_lt_one hzCritPos).mpr hsq

end PostRandomizationBiasAndGelmanStern

end

end DDF.FrontierDiscovery.NonOffsettingTrialArchitectureAndMeasurementInvariance
