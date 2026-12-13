import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import DDF.Foundations.DiscreteAffineDynamics
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Kernel.BlindDiscoveryMathBridges

/-!
# Dual-Operator Fear Separation and Common-Shock Piety-Correlation Backfire

This module develops two exact rational formalizations and proves their sharp
structural separation:

1. **Coercive Compliance Channel (`coercion_posterior_strict_superlinear_decay`)**:
   Under coercion intensity `τ ∈ [0, 1]`, voluntary assent rates `0 ≤ pC < pL ≤ 1`
   are mixed with forced outward compliance via `coercedRate τ p = (1 - τ) * p + τ`.
   For prior `0 < π < 1`, prior-weighted voluntary mean `pBar := π * pL + (1 - π) * pC`,
   marginal compliance rate `denom τ := (1 - τ) * pBar + τ`, and exact Bayesian
   posterior `posterior τ := π * coercedRate τ pL / denom τ`:
   - Exact monotone decay identity (`coercionPosterior_sub_exact`): for every
     `0 ≤ τ₁ < τ₂ ≤ 1`,
     `posterior τ₁ - posterior τ₂ = π * (1 - π) * (pL - pC) * (τ₂ - τ₁) / (denom τ₁ * denom τ₂) > 0`.
   - Exact strict convexity (`coercionPosterior_strict_convex`) and strict superlinear
     degradation across `(0, 1)`: for every `0 < τ < 1`,
     `posterior τ - π < (1 - τ) * (posterior 0 - π)`.
   - Strict superlinear midpoint degradation (`coercionPosterior_midpoint_exact`):
     half coercion (`τ = 1 / 2`) destroys strictly more than half of posterior
     diagnostic gain (`posterior (1 / 2) - π < (1 / 2) * (posterior 0 - π)`), with
     exact deficit `π * (1 - π) * (pL - pC) * (1 - pBar) / (2 * pBar * (pBar + 1))`.
   - Total epistemic collapse at full coercion: `posterior 1 = π`.
   - Exact strict monotone decay of the diagnostic likelihood ratio
     `coercedRate τ pL / coercedRate τ pC` to `1` (`coercion_likelihoodRatio_strict_decay`).

2. **Common-Shock Anchoring vs. Piety-Correlation Backfire
   (`common_shock_anchoring_and_correlation_backfire`)**:
   For an institutional oversight board of size `k ≥ 2` facing a common institutional
   shock probability `0 < q < 1`, independent personal error probability `0 < r < 1`,
   and `m ≤ k` shock-decoupled (anchored) reviewers:
   - Explicit 4-state probability distributions on `Bool × Bool` (`unanchoredPairPMF`,
     `crossCutPairPMF`, `anchoredPairPMF`) prove directly from the probability mass
     function that two unanchored reviewers have marginal failure probability
     `q + (1 - q) * r`, joint failure probability `q + (1 - q) * r ^ 2`, variance
     `(q + (1 - q) * r) * (1 - q) * (1 - r) > 0`, covariance `q * (1 - q) * (1 - r) ^ 2`,
     and exact Pearson correlation `Cov(X₁, X₂) / Var(X₁) = unanchoredPairwiseCorr q r = q * (1 - r) / (q + (1 - q) * r)`
     (`unanchoredPair_pearson_corr_eq`).
   - An anchored reviewer and an unanchored reviewer have an exact product joint
     distribution (`crossCutPairPMF_factorizes`) and identically zero cross-cut
     covariance (`crossCutPair_moments_and_zero_cov`).
   - Exact algebraic bridge to correlated plural oversight
     (`anchoredCaptureRisk_one_eq_correlatedCaptureRisk` and
     `anchoredCaptureRisk_full_eq_independent`): `m = 1` reproduces the joint
     all-fail formula `correlatedCaptureRisk q r k` identically, and `m = k`
     recovers `r ^ k`.
   - Four sharp structural laws:
     (i) **Unanchored common-shock floor**: `∀ n, q < anchoredCaptureRisk q r n 0`.
         Expanding an unanchored board never reaches or crosses `q`.
     (ii) **Piety-correlation backfire trap**: for fixed `0 < q < 1` and `0 < r₂ < r₁ < 1`,
         improving individual conscientiousness (`r ↓`) strictly increases pairwise
         failure correlation (`unanchoredPairwiseCorr q r₁ < unanchoredPairwiseCorr q r₂`),
         with exact increment `q * (r₁ - r₂) / ((q + (1 - q) * r₁) * (q + (1 - q) * r₂))`.
     (iii) **Co-opted hierarchy backfire**: for fixed `0 < r < 1` and `0 < q₁ < q₂ < 1`,
         increasing shared shock exposure strictly worsens BOTH pairwise correlation
         (`unanchoredPairwiseCorr q₁ r < unanchoredPairwiseCorr q₂ r`) and unanchored
         board capture risk (`anchoredCaptureRisk q₁ r k 0 < anchoredCaptureRisk q₂ r k 0`).
     (iv) **Non-capturable decoupling gain**: `anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m`,
         `anchoredCaptureRisk q r k m < q ↔ (1 - q) * r ^ k < q * (1 - r ^ m)`,
         and for any `1 ≤ m` (even a single anchored reviewer `m = 1`) there exists a
         finite board size `K` such that `anchoredCaptureRisk q r n m < q` for all `n ≥ K`
         (`single_anchored_reviewer_breaches_shock_floor`).

## Explicit Boundary Notes

- **Scope of formalization**: All quantities live in the ordered field `ℚ` with
  explicit finite probability mass functions on `Bool × Bool`. The proofs establish
  exact rational identities, strict monotonicity laws, and finite-horizon thresholds;
  they do not assert empirical parameter values, continuous-time shock processes, or
  endogenous strategic adaptation of the shock probability `q`.
- **Zero voluntary separation (`pC = pL`)**: When both types share the same positive
  voluntary assent rate, `coercionPosterior π pL pL τ = π` identically across all
  `τ ∈ [0, 1]` (`coercionPosterior_constant_when_no_voluntary_gap`). Strict decay
  requires `pC < pL` and `0 < π < 1`.
- **Zero common shock (`q = 0`)**: The two-reviewer joint law factorizes as
  independent `Bernoulli(r) ⊗ Bernoulli(r)` with marginal variance `r * (1 - r)`,
  pairwise unanchored covariance and correlation vanish identically, and
  `anchoredCaptureRisk 0 r k m = r ^ k` is independent of `m`
  (`unanchored_zero_shock_recovers_independence`). Decoupling provides strict gain
  only when `0 < q`.
- **Algebraic bridge vs. generative mechanism (`m = 1`)**: Although
  `anchoredCaptureRisk q r k 1 = correlatedCaptureRisk q r k` holds identically as an
  algebraic identity for joint all-fail probability, the two underlying models have
  different marginal and correlation structures: `correlatedCaptureRisk q r k` assigns
  all `k` reviewers symmetric marginal failure rate `r` and pairwise correlation `q`,
  whereas `anchoredCaptureRisk q r k 1` pairs one shock-decoupled reviewer (marginal
  rate `r`, cross-cut covariance `0`) with `k - 1` unanchored reviewers (marginal rate
  `q + (1 - q) * r`, pairwise correlation `unanchoredPairwiseCorr q r`). Physically,
  `anchoredCaptureRisk q r k m` interprets a board of size `k` with `m ≤ k` anchored
  reviewers.
- **Zero individual error (`r = 0`, `0 < q < 1`)**: Perfect personal conscientiousness
  drives unanchored pairwise correlation to its exact ceiling `1`, leaves every
  nonempty unanchored board trapped at capture risk `q`, and lets even a single
  anchored reviewer drop capture risk to `0`
  (`zero_personal_error_maximizes_correlation_to_one`).
- **Full common shock (`q = 1`)**: Every unanchored reviewer fails deterministically,
  so marginal variance vanishes (`varFst = 0`, `pairCov = 0`) and Pearson correlation
  `Cov / Var` is degenerate (`full_shock_degenerate_variance`). Thus `q < 1` is sharp
  for non-degenerate Pearson correlation.
- **Empty board (`k = 0`)**: `anchoredCaptureRisk q r 0 0 = 1` for all `q, r`
  (`empty_board_capture_risk_constant`), so `1 ≤ k` (in particular `2 ≤ k`) is
  necessary for strict monotonicity of `anchoredCaptureRisk q r k 0` in `q`.
-/

namespace DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring

open DDF.Foundations
open DDF.Kernel.BlindDiscoveryMathBridges

/-! ## Section 1: Exact Rational Bayesian Coercion Channel and Superlinear Posterior Decay -/

/-- Prior-weighted voluntary assent probability `pBar = π * pL + (1 - π) * pC`. -/
def voluntaryAssentMean (π pL pC : ℚ) : ℚ :=
  π * pL + (1 - π) * pC

/-- Marginal outward compliance probability under coercion intensity `τ`:
`complianceDenom π pL pC τ = (1 - τ) * pBar + τ`. -/
def complianceDenom (π pL pC τ : ℚ) : ℚ :=
  (1 - τ) * voluntaryAssentMean π pL pC + τ

/-- Exact Bayesian posterior probability of the high-assent type given observed
outward compliance under coercion intensity `τ`. -/
def coercionPosterior (π pL pC τ : ℚ) : ℚ :=
  π * coercedRate τ pL / complianceDenom π pL pC τ

/-- Diagnostic likelihood ratio `P(comply | L) / P(comply | C)` under coercion `τ`. -/
def coercionLikelihoodRatio (pL pC τ : ℚ) : ℚ :=
  coercedRate τ pL / coercedRate τ pC

/-- Law of total probability: the marginal compliance denominator equals the prior
mixture of the two coerced type compliance rates. -/
theorem complianceDenom_eq_mixture (π pL pC τ : ℚ) :
    complianceDenom π pL pC τ =
      π * coercedRate τ pL + (1 - π) * coercedRate τ pC := by
  unfold complianceDenom voluntaryAssentMean coercedRate
  ring

/-- The marginal compliance denominator equals the coercion channel applied to the
prior-weighted voluntary assent mean `pBar`. -/
theorem complianceDenom_eq_coercedRate_mean (π pL pC τ : ℚ) :
    complianceDenom π pL pC τ = coercedRate τ (voluntaryAssentMean π pL pC) := by
  rfl

/-- At zero coercion (`τ = 0`), the denominator reduces to `pBar`. -/
theorem complianceDenom_zero (π pL pC : ℚ) :
    complianceDenom π pL pC 0 = voluntaryAssentMean π pL pC := by
  unfold complianceDenom
  ring

/-- At full coercion (`τ = 1`), the denominator equals `1`. -/
theorem complianceDenom_one (π pL pC : ℚ) :
    complianceDenom π pL pC 1 = 1 := by
  unfold complianceDenom
  ring

/-- Under `0 < π < 1` and `0 ≤ pC < pL ≤ 1`, the prior-weighted voluntary assent mean
lies strictly in `(0, 1)`. -/
theorem voluntaryAssentMean_bounds
    {π pL pC : ℚ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL) (hpL1 : pL ≤ 1) :
    0 < voluntaryAssentMean π pL pC ∧ voluntaryAssentMean π pL pC < 1 := by
  unfold voluntaryAssentMean
  have hpL0 : 0 < pL := lt_of_le_of_lt hpC0 hpDiff
  have h1mπ : 0 < 1 - π := sub_pos.mpr hπ1
  have hpC1 : pC < 1 := lt_of_lt_of_le hpDiff hpL1
  have hterm1 : 0 < π * pL := mul_pos hπ0 hpL0
  have hterm2 : 0 ≤ (1 - π) * pC := mul_nonneg h1mπ.le hpC0
  have hlow : 0 < π * pL + (1 - π) * pC := by linarith
  have h1mpL : 0 ≤ 1 - pL := sub_nonneg.mpr hpL1
  have h1mpC : 0 < 1 - pC := sub_pos.mpr hpC1
  have hgap1 : 0 ≤ π * (1 - pL) := mul_nonneg hπ0.le h1mpL
  have hgap2 : 0 < (1 - π) * (1 - pC) := mul_pos h1mπ h1mpC
  have hgapEq : 1 - (π * pL + (1 - π) * pC) = π * (1 - pL) + (1 - π) * (1 - pC) := by ring
  exact ⟨hlow, by linarith⟩

/-- For any coercion level `0 ≤ τ ≤ 1`, the marginal compliance denominator lies in
`[pBar, 1]` and is strictly positive. -/
theorem complianceDenom_bounds
    {π pL pC τ : ℚ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL) (hpL1 : pL ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 < complianceDenom π pL pC τ ∧
    voluntaryAssentMean π pL pC ≤ complianceDenom π pL pC τ ∧
    complianceDenom π pL pC τ ≤ 1 := by
  have ⟨hpBar0, hpBar1⟩ := voluntaryAssentMean_bounds hπ0 hπ1 hpC0 hpDiff hpL1
  have h1mpBar : 0 < 1 - voluntaryAssentMean π pL pC := sub_pos.mpr hpBar1
  have hlowEq : complianceDenom π pL pC τ - voluntaryAssentMean π pL pC =
      τ * (1 - voluntaryAssentMean π pL pC) := by
    unfold complianceDenom
    ring
  have hlowNonneg : 0 ≤ τ * (1 - voluntaryAssentMean π pL pC) :=
    mul_nonneg hτ0 h1mpBar.le
  have hhighEq : 1 - complianceDenom π pL pC τ =
      (1 - τ) * (1 - voluntaryAssentMean π pL pC) := by
    unfold complianceDenom
    ring
  have hhighNonneg : 0 ≤ (1 - τ) * (1 - voluntaryAssentMean π pL pC) :=
    mul_nonneg (sub_nonneg.mpr hτ1) h1mpBar.le
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact closed-form diagnostic gain above the prior `π` at coercion level `τ`. -/
theorem coercionPosterior_sub_prior
    {π pL pC τ : ℚ} (hden : complianceDenom π pL pC τ ≠ 0) :
    coercionPosterior π pL pC τ - π =
      π * (1 - π) * (pL - pC) * (1 - τ) / complianceDenom π pL pC τ := by
  unfold coercionPosterior
  rw [eq_div_iff hden]
  calc
    (π * coercedRate τ pL / complianceDenom π pL pC τ - π) * complianceDenom π pL pC τ
        = (π * coercedRate τ pL / complianceDenom π pL pC τ) * complianceDenom π pL pC τ -
          π * complianceDenom π pL pC τ := by ring
    _ = π * coercedRate τ pL - π * complianceDenom π pL pC τ := by
        rw [div_mul_cancel₀ (π * coercedRate τ pL) hden]
    _ = π * (1 - π) * (pL - pC) * (1 - τ) := by
        unfold coercedRate complianceDenom voluntaryAssentMean
        ring

/-- Additive prior-plus-gain representation of `coercionPosterior`. -/
theorem coercionPosterior_eq_prior_add
    {π pL pC τ : ℚ} (hden : complianceDenom π pL pC τ ≠ 0) :
    coercionPosterior π pL pC τ =
      π + π * (1 - π) * (pL - pC) * (1 - τ) / complianceDenom π pL pC τ := by
  have hsub := coercionPosterior_sub_prior hden
  linarith

/-- Full coercion (`τ = 1`) collapses the posterior identically to the prior `π`
(zero diagnostic information). -/
theorem coercionPosterior_at_one (π pL pC : ℚ) :
    coercionPosterior π pL pC 1 = π := by
  have hc : coercedRate 1 pL = 1 := by
    unfold coercedRate
    ring
  have hd : complianceDenom π pL pC 1 = 1 := complianceDenom_one π pL pC
  unfold coercionPosterior
  rw [hc, hd, mul_one, div_one]

/-- Zero coercion (`τ = 0`) recovers the exact voluntary Bayesian posterior. -/
theorem coercionPosterior_at_zero (π pL pC : ℚ) :
    coercionPosterior π pL pC 0 = π * pL / (π * pL + (1 - π) * pC) := by
  have hc : coercedRate 0 pL = pL := by
    unfold coercedRate
    ring
  have hd : complianceDenom π pL pC 0 = π * pL + (1 - π) * pC := by
    rw [complianceDenom_zero]
    rfl
  unfold coercionPosterior
  rw [hc, hd]

/-- Exact rational posterior decay identity between any two coercion levels `τ₁` and `τ₂`. -/
theorem coercionPosterior_sub_exact
    {π pL pC τ₁ τ₂ : ℚ}
    (hd₁ : complianceDenom π pL pC τ₁ ≠ 0)
    (hd₂ : complianceDenom π pL pC τ₂ ≠ 0) :
    coercionPosterior π pL pC τ₁ - coercionPosterior π pL pC τ₂ =
      π * (1 - π) * (pL - pC) * (τ₂ - τ₁) /
        (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂) := by
  unfold coercionPosterior
  rw [eq_div_iff (mul_ne_zero hd₁ hd₂)]
  calc
    (π * coercedRate τ₁ pL / complianceDenom π pL pC τ₁ -
      π * coercedRate τ₂ pL / complianceDenom π pL pC τ₂) *
      (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂)
        = ((π * coercedRate τ₁ pL / complianceDenom π pL pC τ₁) *
              complianceDenom π pL pC τ₁) * complianceDenom π pL pC τ₂ -
          ((π * coercedRate τ₂ pL / complianceDenom π pL pC τ₂) *
              complianceDenom π pL pC τ₂) * complianceDenom π pL pC τ₁ := by ring
    _ = π * coercedRate τ₁ pL * complianceDenom π pL pC τ₂ -
        π * coercedRate τ₂ pL * complianceDenom π pL pC τ₁ := by
        rw [div_mul_cancel₀ (π * coercedRate τ₁ pL) hd₁,
          div_mul_cancel₀ (π * coercedRate τ₂ pL) hd₂]
    _ = π * (1 - π) * (pL - pC) * (τ₂ - τ₁) := by
        unfold coercedRate complianceDenom voluntaryAssentMean
        ring

/-- Exact superlinear deficit identity comparing linear interpolation of diagnostic gain
against the actual coerced posterior gain at any `τ`. -/
theorem coercionPosterior_superlinear_deficit_exact
    {π pL pC τ : ℚ}
    (hpBar : voluntaryAssentMean π pL pC ≠ 0)
    (hdτ : complianceDenom π pL pC τ ≠ 0) :
    (1 - τ) * (coercionPosterior π pL pC 0 - π) -
        (coercionPosterior π pL pC τ - π) =
      π * (1 - π) * (pL - pC) * τ * (1 - τ) * (1 - voluntaryAssentMean π pL pC) /
        (voluntaryAssentMean π pL pC * complianceDenom π pL pC τ) := by
  have hd0 : complianceDenom π pL pC 0 ≠ 0 := by
    rwa [complianceDenom_zero]
  rw [coercionPosterior_sub_prior hd0, coercionPosterior_sub_prior hdτ, complianceDenom_zero]
  rw [eq_div_iff (mul_ne_zero hpBar hdτ)]
  calc
    ((1 - τ) * (π * (1 - π) * (pL - pC) * (1 - 0) / voluntaryAssentMean π pL pC) -
      π * (1 - π) * (pL - pC) * (1 - τ) / complianceDenom π pL pC τ) *
      (voluntaryAssentMean π pL pC * complianceDenom π pL pC τ)
        = (1 - τ) *
            ((π * (1 - π) * (pL - pC) * (1 - 0) / voluntaryAssentMean π pL pC) *
              voluntaryAssentMean π pL pC) * complianceDenom π pL pC τ -
          ((π * (1 - π) * (pL - pC) * (1 - τ) / complianceDenom π pL pC τ) *
            complianceDenom π pL pC τ) * voluntaryAssentMean π pL pC := by ring
    _ = (1 - τ) * (π * (1 - π) * (pL - pC) * (1 - 0)) * complianceDenom π pL pC τ -
        (π * (1 - π) * (pL - pC) * (1 - τ)) * voluntaryAssentMean π pL pC := by
        rw [div_mul_cancel₀ (π * (1 - π) * (pL - pC) * (1 - 0)) hpBar,
          div_mul_cancel₀ (π * (1 - π) * (pL - pC) * (1 - τ)) hdτ]
    _ = π * (1 - π) * (pL - pC) * τ * (1 - τ) * (1 - voluntaryAssentMean π pL pC) := by
        unfold complianceDenom
        ring

/-- Exact midpoint superlinear degradation: at half coercion (`τ = 1 / 2`), the
posterior diagnostic gain falls strictly below half of the voluntary diagnostic gain,
with an exact closed-form rational deficit. -/
theorem coercionPosterior_midpoint_exact
    {π pL pC : ℚ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL) (hpL1 : pL ≤ 1) :
    (1 / 2 : ℚ) * (coercionPosterior π pL pC 0 - π) -
        (coercionPosterior π pL pC (1 / 2) - π) =
      π * (1 - π) * (pL - pC) * (1 - voluntaryAssentMean π pL pC) /
        (2 * voluntaryAssentMean π pL pC * (voluntaryAssentMean π pL pC + 1)) ∧
    coercionPosterior π pL pC (1 / 2) - π <
      (1 / 2 : ℚ) * (coercionPosterior π pL pC 0 - π) := by
  have ⟨hpBar0, hpBar1⟩ := voluntaryAssentMean_bounds hπ0 hπ1 hpC0 hpDiff hpL1
  have hdenHalfPos : 0 < complianceDenom π pL pC (1 / 2) :=
    (complianceDenom_bounds (τ := 1 / 2) hπ0 hπ1 hpC0 hpDiff hpL1 (by norm_num) (by norm_num)).1
  have hdef := coercionPosterior_superlinear_deficit_exact
    (π := π) (pL := pL) (pC := pC) (τ := 1 / 2) hpBar0.ne' hdenHalfPos.ne'
  have hhalfSub : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
  have hdenHalfEq : complianceDenom π pL pC (1 / 2) =
      (1 / 2 : ℚ) * (voluntaryAssentMean π pL pC + 1) := by
    unfold complianceDenom
    ring
  have hbarPlusPos : 0 < voluntaryAssentMean π pL pC + 1 := by linarith
  have hdenTargetPos :
      0 < 2 * voluntaryAssentMean π pL pC * (voluntaryAssentMean π pL pC + 1) :=
    mul_pos (mul_pos (by norm_num : (0 : ℚ) < 2) hpBar0) hbarPlusPos
  have hdenOrigPos : 0 < voluntaryAssentMean π pL pC * complianceDenom π pL pC (1 / 2) :=
    mul_pos hpBar0 hdenHalfPos
  have hEq : (1 / 2 : ℚ) * (coercionPosterior π pL pC 0 - π) -
        (coercionPosterior π pL pC (1 / 2) - π) =
      π * (1 - π) * (pL - pC) * (1 - voluntaryAssentMean π pL pC) /
        (2 * voluntaryAssentMean π pL pC * (voluntaryAssentMean π pL pC + 1)) := by
    rw [hhalfSub] at hdef
    rw [hdef]
    rw [div_eq_div_iff hdenOrigPos.ne' hdenTargetPos.ne']
    rw [hdenHalfEq]
    ring
  have hnumPos : 0 < π * (1 - π) * (pL - pC) * (1 - voluntaryAssentMean π pL pC) :=
    mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hpDiff))
      (sub_pos.mpr hpBar1)
  have hpos : 0 < (1 / 2 : ℚ) * (coercionPosterior π pL pC 0 - π) -
      (coercionPosterior π pL pC (1 / 2) - π) := by
    rw [hEq]
    exact div_pos hnumPos hdenTargetPos
  exact ⟨hEq, by linarith⟩

/-- Strict convexity of `τ ↦ coercionPosterior π pL pC τ` on `[0, 1]`, with exact
closed-form rational Jensen gap. -/
theorem coercionPosterior_strict_convex
    {π pL pC τ₁ τ₂ α : ℚ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL) (hpL1 : pL ≤ 1)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂1 : τ₂ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ((1 - α) * coercionPosterior π pL pC τ₁ + α * coercionPosterior π pL pC τ₂) -
        coercionPosterior π pL pC ((1 - α) * τ₁ + α * τ₂) =
      π * (1 - π) * (pL - pC) * α * (1 - α) * (τ₂ - τ₁) ^ 2 *
        (1 - voluntaryAssentMean π pL pC) /
        (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂ *
          complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) ∧
    coercionPosterior π pL pC ((1 - α) * τ₁ + α * τ₂) <
      (1 - α) * coercionPosterior π pL pC τ₁ + α * coercionPosterior π pL pC τ₂ := by
  have ⟨_, hpBar1⟩ := voluntaryAssentMean_bounds hπ0 hπ1 hpC0 hpDiff hpL1
  have hτ₁1 : τ₁ ≤ 1 := le_trans hτ₁₂.le hτ₂1
  have hτ₂0 : 0 ≤ τ₂ := le_trans hτ₁0 hτ₁₂.le
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hτm0 : 0 ≤ (1 - α) * τ₁ + α * τ₂ := by
    have h1 : 0 ≤ (1 - α) * τ₁ := mul_nonneg h1mα.le hτ₁0
    have h2 : 0 ≤ α * τ₂ := mul_nonneg hα0.le hτ₂0
    linarith
  have hτm1 : (1 - α) * τ₁ + α * τ₂ ≤ 1 := by
    have h1 : (1 - α) * τ₁ ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left hτ₁1 h1mα.le
    have h2 : α * τ₂ ≤ α * 1 := mul_le_mul_of_nonneg_left hτ₂1 hα0.le
    rw [mul_one] at h1 h2
    linarith
  have hd₁ : 0 < complianceDenom π pL pC τ₁ :=
    (complianceDenom_bounds hπ0 hπ1 hpC0 hpDiff hpL1 hτ₁0 hτ₁1).1
  have hd₂ : 0 < complianceDenom π pL pC τ₂ :=
    (complianceDenom_bounds hπ0 hπ1 hpC0 hpDiff hpL1 hτ₂0 hτ₂1).1
  have hdm : 0 < complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂) :=
    (complianceDenom_bounds hπ0 hπ1 hpC0 hpDiff hpL1 hτm0 hτm1).1
  have hdenPos :
      0 < complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂ *
        complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂) :=
    mul_pos (mul_pos hd₁ hd₂) hdm
  have hEq :
      ((1 - α) * coercionPosterior π pL pC τ₁ + α * coercionPosterior π pL pC τ₂) -
          coercionPosterior π pL pC ((1 - α) * τ₁ + α * τ₂) =
        π * (1 - π) * (pL - pC) * α * (1 - α) * (τ₂ - τ₁) ^ 2 *
          (1 - voluntaryAssentMean π pL pC) /
          (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂ *
            complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) := by
    rw [coercionPosterior_eq_prior_add hd₁.ne',
      coercionPosterior_eq_prior_add hd₂.ne',
      coercionPosterior_eq_prior_add hdm.ne']
    rw [eq_div_iff hdenPos.ne']
    calc
      ((1 - α) * (π + π * (1 - π) * (pL - pC) * (1 - τ₁) / complianceDenom π pL pC τ₁) +
          α * (π + π * (1 - π) * (pL - pC) * (1 - τ₂) / complianceDenom π pL pC τ₂) -
          (π + π * (1 - π) * (pL - pC) * (1 - ((1 - α) * τ₁ + α * τ₂)) /
            complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂))) *
          (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂ *
            complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂))
          = (1 - α) *
              ((π * (1 - π) * (pL - pC) * (1 - τ₁) / complianceDenom π pL pC τ₁) *
                complianceDenom π pL pC τ₁) *
              (complianceDenom π pL pC τ₂ *
                complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) +
            α *
              ((π * (1 - π) * (pL - pC) * (1 - τ₂) / complianceDenom π pL pC τ₂) *
                complianceDenom π pL pC τ₂) *
              (complianceDenom π pL pC τ₁ *
                complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) -
            ((π * (1 - π) * (pL - pC) * (1 - ((1 - α) * τ₁ + α * τ₂)) /
                complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) *
              complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) *
              (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂) := by ring
      _ = (1 - α) * (π * (1 - π) * (pL - pC) * (1 - τ₁)) *
              (complianceDenom π pL pC τ₂ *
                complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) +
            α * (π * (1 - π) * (pL - pC) * (1 - τ₂)) *
              (complianceDenom π pL pC τ₁ *
                complianceDenom π pL pC ((1 - α) * τ₁ + α * τ₂)) -
            (π * (1 - π) * (pL - pC) * (1 - ((1 - α) * τ₁ + α * τ₂))) *
              (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂) := by
          rw [div_mul_cancel₀ (π * (1 - π) * (pL - pC) * (1 - τ₁)) hd₁.ne',
            div_mul_cancel₀ (π * (1 - π) * (pL - pC) * (1 - τ₂)) hd₂.ne',
            div_mul_cancel₀ (π * (1 - π) * (pL - pC) * (1 - ((1 - α) * τ₁ + α * τ₂))) hdm.ne']
      _ = π * (1 - π) * (pL - pC) * α * (1 - α) * (τ₂ - τ₁) ^ 2 *
          (1 - voluntaryAssentMean π pL pC) := by
          unfold complianceDenom
          ring
  have hsq : 0 < (τ₂ - τ₁) ^ 2 := by
    have hd : 0 < τ₂ - τ₁ := sub_pos.mpr hτ₁₂
    rw [sq]
    exact mul_pos hd hd
  have hnumPos :
      0 < π * (1 - π) * (pL - pC) * α * (1 - α) * (τ₂ - τ₁) ^ 2 *
        (1 - voluntaryAssentMean π pL pC) :=
    mul_pos
      (mul_pos
        (mul_pos (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hpDiff)) hα0)
          h1mα)
        hsq)
      (sub_pos.mpr hpBar1)
  have hgapPos : 0 < ((1 - α) * coercionPosterior π pL pC τ₁ + α * coercionPosterior π pL pC τ₂) -
      coercionPosterior π pL pC ((1 - α) * τ₁ + α * τ₂) := by
    rw [hEq]
    exact div_pos hnumPos hdenPos
  exact ⟨hEq, by linarith⟩

/-- **Main Theorem 1 (Exact Rational Bayesian Posterior Decay Under Coercion, Strictly
Worse Than Linear)**:
For prior `0 < π < 1` and distinct voluntary assent rates `0 ≤ pC < pL ≤ 1`:
1. The voluntary mean automatically satisfies `0 < pBar < 1`.
2. For every `0 ≤ τ₁ < τ₂ ≤ 1`,
   `coercionPosterior τ₁ - coercionPosterior τ₂ = π * (1 - π) * (pL - pC) * (τ₂ - τ₁) / (denom τ₁ * denom τ₂)`
   and `0 < coercionPosterior τ₁ - coercionPosterior τ₂`.
3. For every interior coercion intensity `0 < τ < 1`, posterior diagnostic gain decays
   strictly faster than linearly: `posterior τ - π < (1 - τ) * (posterior 0 - π)`.
4. At half coercion (`τ = 1 / 2`), strictly more than half of the voluntary diagnostic
   gain is destroyed: `posterior (1 / 2) - π < (1 / 2) * (posterior 0 - π)`.
5. At full coercion (`τ = 1`), all diagnostic information vanishes: `posterior 1 = π`. -/
theorem coercion_posterior_strict_superlinear_decay
    {π pL pC : ℚ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL) (hpL1 : pL ≤ 1) :
    (0 < voluntaryAssentMean π pL pC ∧ voluntaryAssentMean π pL pC < 1) ∧
    (∀ {τ₁ τ₂ : ℚ}, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ 1 →
      coercionPosterior π pL pC τ₁ - coercionPosterior π pL pC τ₂ =
        π * (1 - π) * (pL - pC) * (τ₂ - τ₁) /
          (complianceDenom π pL pC τ₁ * complianceDenom π pL pC τ₂) ∧
      0 < coercionPosterior π pL pC τ₁ - coercionPosterior π pL pC τ₂) ∧
    (∀ {τ : ℚ}, 0 < τ → τ < 1 →
      coercionPosterior π pL pC τ - π < (1 - τ) * (coercionPosterior π pL pC 0 - π)) ∧
    (coercionPosterior π pL pC (1 / 2) - π <
      (1 / 2 : ℚ) * (coercionPosterior π pL pC 0 - π)) ∧
    (coercionPosterior π pL pC 1 = π) := by
  have hpBar := voluntaryAssentMean_bounds hπ0 hπ1 hpC0 hpDiff hpL1
  refine ⟨hpBar, ?_, ?_, (coercionPosterior_midpoint_exact hπ0 hπ1 hpC0 hpDiff hpL1).2,
    coercionPosterior_at_one π pL pC⟩
  · intro τ₁ τ₂ hτ₁0 hτ₁₂ hτ₂1
    have hd₁ : 0 < complianceDenom π pL pC τ₁ :=
      (complianceDenom_bounds hπ0 hπ1 hpC0 hpDiff hpL1 hτ₁0 (le_trans hτ₁₂.le hτ₂1)).1
    have hd₂ : 0 < complianceDenom π pL pC τ₂ :=
      (complianceDenom_bounds hπ0 hπ1 hpC0 hpDiff hpL1 (le_trans hτ₁0 hτ₁₂.le) hτ₂1).1
    have hEq := coercionPosterior_sub_exact hd₁.ne' hd₂.ne'
    have hnum : 0 < π * (1 - π) * (pL - pC) * (τ₂ - τ₁) :=
      mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hpDiff)) (sub_pos.mpr hτ₁₂)
    have hpos : 0 < coercionPosterior π pL pC τ₁ - coercionPosterior π pL pC τ₂ := by
      rw [hEq]
      exact div_pos hnum (mul_pos hd₁ hd₂)
    exact ⟨hEq, hpos⟩
  · intro τ hτ0 hτ1
    have hdτ : 0 < complianceDenom π pL pC τ :=
      (complianceDenom_bounds hπ0 hπ1 hpC0 hpDiff hpL1 hτ0.le hτ1.le).1
    have hdef := coercionPosterior_superlinear_deficit_exact
      (π := π) (pL := pL) (pC := pC) (τ := τ) hpBar.1.ne' hdτ.ne'
    have hnum :
        0 < π * (1 - π) * (pL - pC) * τ * (1 - τ) * (1 - voluntaryAssentMean π pL pC) :=
      mul_pos
        (mul_pos (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hpDiff)) hτ0)
          (sub_pos.mpr hτ1))
        (sub_pos.mpr hpBar.2)
    have hpos : 0 < (1 - τ) * (coercionPosterior π pL pC 0 - π) -
        (coercionPosterior π pL pC τ - π) := by
      rw [hdef]
      exact div_pos hnum (mul_pos hpBar.1 hdτ)
    linarith

/-- Exact monotone decay of the diagnostic likelihood ratio under coercion:
whenever `0 ≤ pC < pL` and `0 ≤ τ₁ < τ₂ ≤ 1` with `0 < coercedRate τ₁ pC`,
the likelihood ratio drops by `(pL - pC) * (τ₂ - τ₁) / (coercedRate τ₁ pC * coercedRate τ₂ pC)`
and collapses to `1` at `τ = 1`. -/
theorem coercion_likelihoodRatio_strict_decay
    {pL pC τ₁ τ₂ : ℚ}
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂1 : τ₂ ≤ 1)
    (hc₁ : 0 < coercedRate τ₁ pC) :
    coercionLikelihoodRatio pL pC τ₁ - coercionLikelihoodRatio pL pC τ₂ =
      (pL - pC) * (τ₂ - τ₁) / (coercedRate τ₁ pC * coercedRate τ₂ pC) ∧
    coercionLikelihoodRatio pL pC τ₂ < coercionLikelihoodRatio pL pC τ₁ ∧
    coercionLikelihoodRatio pL pC 1 = 1 := by
  have hc₂ : 0 < coercedRate τ₂ pC := by
    unfold coercedRate
    have h1 : 0 ≤ (1 - τ₂) * pC := mul_nonneg (sub_nonneg.mpr hτ₂1) hpC0
    have h2 : 0 < τ₂ := lt_of_le_of_lt hτ₁0 hτ₁₂
    linarith
  have hEq : coercionLikelihoodRatio pL pC τ₁ - coercionLikelihoodRatio pL pC τ₂ =
      (pL - pC) * (τ₂ - τ₁) / (coercedRate τ₁ pC * coercedRate τ₂ pC) := by
    unfold coercionLikelihoodRatio
    rw [eq_div_iff (mul_ne_zero hc₁.ne' hc₂.ne')]
    calc
      (coercedRate τ₁ pL / coercedRate τ₁ pC - coercedRate τ₂ pL / coercedRate τ₂ pC) *
          (coercedRate τ₁ pC * coercedRate τ₂ pC)
          = ((coercedRate τ₁ pL / coercedRate τ₁ pC) * coercedRate τ₁ pC) * coercedRate τ₂ pC -
            ((coercedRate τ₂ pL / coercedRate τ₂ pC) * coercedRate τ₂ pC) * coercedRate τ₁ pC := by
          ring
      _ = coercedRate τ₁ pL * coercedRate τ₂ pC - coercedRate τ₂ pL * coercedRate τ₁ pC := by
          rw [div_mul_cancel₀ (coercedRate τ₁ pL) hc₁.ne',
            div_mul_cancel₀ (coercedRate τ₂ pL) hc₂.ne']
      _ = (pL - pC) * (τ₂ - τ₁) := by
          unfold coercedRate
          ring
  have hpos : 0 < coercionLikelihoodRatio pL pC τ₁ - coercionLikelihoodRatio pL pC τ₂ := by
    rw [hEq]
    exact div_pos (mul_pos (sub_pos.mpr hpDiff) (sub_pos.mpr hτ₁₂)) (mul_pos hc₁ hc₂)
  have hat1 : coercionLikelihoodRatio pL pC 1 = 1 := by
    unfold coercionLikelihoodRatio coercedRate
    have hL : (1 - (1 : ℚ)) * pL + 1 = 1 := by ring
    have hC : (1 - (1 : ℚ)) * pC + 1 = 1 := by ring
    rw [hL, hC]
    norm_num
  exact ⟨hEq, by linarith, hat1⟩

/-! ## Section 2: Explicit 2-Reviewer Common-Shock Distribution and Cross-Cut Independence -/

/-- Binary failure indicator mapping `true ↦ 1` (failure/capture) and `false ↦ 0` (integrity). -/
def failInd : Bool → ℚ
  | true => 1
  | false => 0

/-- Bernoulli probability mass function with success probability `p`. -/
def bernoulliMass (p : ℚ) : Bool → ℚ
  | true => p
  | false => 1 - p

/-- Explicit 4-state joint probability distribution of two unanchored reviewers `(X₁, X₂)`
subject to common institutional shock `q` (causing both to fail) and independent
personal error `r` in the non-shock regime. -/
def unanchoredPairPMF (q r : ℚ) : Bool × Bool → ℚ
  | (true, true) => q + (1 - q) * r ^ 2
  | (true, false) => (1 - q) * r * (1 - r)
  | (false, true) => (1 - q) * (1 - r) * r
  | (false, false) => (1 - q) * (1 - r) ^ 2

/-- Explicit 4-state joint probability distribution of one anchored (shock-decoupled)
reviewer `X_A` and one unanchored reviewer `X_U`: during the shock (probability `q`),
`X_U` fails deterministically while `X_A` still fails only via independent error `r`. -/
def crossCutPairPMF (q r : ℚ) : Bool × Bool → ℚ
  | (true, true) => q * r + (1 - q) * r ^ 2
  | (true, false) => (1 - q) * r * (1 - r)
  | (false, true) => q * (1 - r) + (1 - q) * (1 - r) * r
  | (false, false) => (1 - q) * (1 - r) ^ 2

/-- Explicit 4-state joint probability distribution of two shock-decoupled (anchored)
reviewers `(X_{A1}, X_{A2})`: both fail independently with probability `r` in both
shock and non-shock regimes. -/
def anchoredPairPMF (q r : ℚ) : Bool × Bool → ℚ
  | (true, true) => q * r ^ 2 + (1 - q) * r ^ 2
  | (true, false) => q * r * (1 - r) + (1 - q) * r * (1 - r)
  | (false, true) => q * (1 - r) * r + (1 - q) * (1 - r) * r
  | (false, false) => q * (1 - r) ^ 2 + (1 - q) * (1 - r) ^ 2

/-- Exact expectation of an observable `f : Bool → Bool → ℚ` over a 4-state joint
distribution on `Bool × Bool`. -/
def pairExpect (pmf : Bool × Bool → ℚ) (f : Bool → Bool → ℚ) : ℚ :=
  pmf (true, true) * f true true +
  pmf (true, false) * f true false +
  pmf (false, true) * f false true +
  pmf (false, false) * f false false

/-- Total probability mass of a 4-state distribution on `Bool × Bool`. -/
def pairMass (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun _ _ => 1)

/-- Marginal failure probability `E[X₁] = P(X₁ = 1)`. -/
def meanFst (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun b₁ _ => failInd b₁)

/-- Marginal failure probability `E[X₂] = P(X₂ = 1)`. -/
def meanSnd (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun _ b₂ => failInd b₂)

/-- Joint failure probability `E[X₁ * X₂] = P(X₁ = 1 ∧ X₂ = 1)`. -/
def jointFailProb (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun b₁ b₂ => failInd b₁ * failInd b₂)

/-- Exact variance `Var(X₁) = E[(X₁ - E[X₁]) ^ 2]`. -/
def varFst (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun b₁ _ => (failInd b₁ - meanFst pmf) ^ 2)

/-- Exact variance `Var(X₂) = E[(X₂ - E[X₂]) ^ 2]`. -/
def varSnd (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun _ b₂ => (failInd b₂ - meanSnd pmf) ^ 2)

/-- Exact covariance `Cov(X₁, X₂) = E[(X₁ - E[X₁]) * (X₂ - E[X₂])]`. -/
def pairCov (pmf : Bool × Bool → ℚ) : ℚ :=
  pairExpect pmf (fun b₁ b₂ => (failInd b₁ - meanFst pmf) * (failInd b₂ - meanSnd pmf))

/-- Closed-form pairwise failure correlation between two unanchored reviewers under
common institutional shock `q` and independent personal error `r`. -/
def unanchoredPairwiseCorr (q r : ℚ) : ℚ :=
  q * (1 - r) / (q + (1 - q) * r)

/-- `unanchoredPairPMF q r` is a valid probability distribution on `Bool × Bool`
whenever `q, r ∈ [0, 1]`. -/
theorem unanchoredPairPMF_is_prob
    {q r : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ x : Bool × Bool, 0 ≤ unanchoredPairPMF q r x) ∧
    pairMass (unanchoredPairPMF q r) = 1 := by
  refine ⟨?_, ?_⟩
  · intro ⟨b₁, b₂⟩
    cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        simp only [unanchoredPairPMF]
        exact mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg (1 - r))
      | true =>
        simp only [unanchoredPairPMF]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1)) hr0
    | true =>
      cases b₂ with
      | false =>
        simp only [unanchoredPairPMF]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hr0) (sub_nonneg.mpr hr1)
      | true =>
        simp only [unanchoredPairPMF]
        have hterm : 0 ≤ (1 - q) * r ^ 2 := mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg r)
        linarith
  · simp only [pairMass, pairExpect, unanchoredPairPMF]
    ring

/-- `crossCutPairPMF q r` is a valid probability distribution on `Bool × Bool`
whenever `q, r ∈ [0, 1]`. -/
theorem crossCutPairPMF_is_prob
    {q r : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ x : Bool × Bool, 0 ≤ crossCutPairPMF q r x) ∧
    pairMass (crossCutPairPMF q r) = 1 := by
  refine ⟨?_, ?_⟩
  · intro ⟨b₁, b₂⟩
    cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        simp only [crossCutPairPMF]
        exact mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg (1 - r))
      | true =>
        simp only [crossCutPairPMF]
        have h1 : 0 ≤ q * (1 - r) := mul_nonneg hq0 (sub_nonneg.mpr hr1)
        have h2 : 0 ≤ (1 - q) * (1 - r) * r :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1)) hr0
        linarith
    | true =>
      cases b₂ with
      | false =>
        simp only [crossCutPairPMF]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hr0) (sub_nonneg.mpr hr1)
      | true =>
        simp only [crossCutPairPMF]
        have h1 : 0 ≤ q * r := mul_nonneg hq0 hr0
        have h2 : 0 ≤ (1 - q) * r ^ 2 := mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg r)
        linarith
  · simp only [pairMass, pairExpect, crossCutPairPMF]
    ring

/-- `anchoredPairPMF q r` is a valid probability distribution on `Bool × Bool`
whenever `q, r ∈ [0, 1]`. -/
theorem anchoredPairPMF_is_prob
    {q r : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∀ x : Bool × Bool, 0 ≤ anchoredPairPMF q r x) ∧
    pairMass (anchoredPairPMF q r) = 1 := by
  refine ⟨?_, ?_⟩
  · intro ⟨b₁, b₂⟩
    cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        simp only [anchoredPairPMF]
        have h1 : 0 ≤ q * (1 - r) ^ 2 := mul_nonneg hq0 (sq_nonneg (1 - r))
        have h2 : 0 ≤ (1 - q) * (1 - r) ^ 2 := mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg (1 - r))
        linarith
      | true =>
        simp only [anchoredPairPMF]
        have h1 : 0 ≤ q * (1 - r) * r := mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hr1)) hr0
        have h2 : 0 ≤ (1 - q) * (1 - r) * r :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1)) hr0
        linarith
    | true =>
      cases b₂ with
      | false =>
        simp only [anchoredPairPMF]
        have h1 : 0 ≤ q * r * (1 - r) := mul_nonneg (mul_nonneg hq0 hr0) (sub_nonneg.mpr hr1)
        have h2 : 0 ≤ (1 - q) * r * (1 - r) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hr0) (sub_nonneg.mpr hr1)
        linarith
      | true =>
        simp only [anchoredPairPMF]
        have h1 : 0 ≤ q * r ^ 2 := mul_nonneg hq0 (sq_nonneg r)
        have h2 : 0 ≤ (1 - q) * r ^ 2 := mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg r)
        linarith
  · simp only [pairMass, pairExpect, anchoredPairPMF]
    ring

/-- Exact first and second moments of two unanchored reviewers under `unanchoredPairPMF q r`. -/
theorem unanchoredPair_moments (q r : ℚ) :
    meanFst (unanchoredPairPMF q r) = q + (1 - q) * r ∧
    meanSnd (unanchoredPairPMF q r) = q + (1 - q) * r ∧
    jointFailProb (unanchoredPairPMF q r) = q + (1 - q) * r ^ 2 ∧
    varFst (unanchoredPairPMF q r) = (q + (1 - q) * r) * (1 - q) * (1 - r) ∧
    varSnd (unanchoredPairPMF q r) = (q + (1 - q) * r) * (1 - q) * (1 - r) ∧
    pairCov (unanchoredPairPMF q r) = q * (1 - q) * (1 - r) ^ 2 ∧
    pairCov (unanchoredPairPMF q r) =
      jointFailProb (unanchoredPairPMF q r) -
        meanFst (unanchoredPairPMF q r) * meanSnd (unanchoredPairPMF q r) := by
  have hm1 : meanFst (unanchoredPairPMF q r) = q + (1 - q) * r := by
    simp only [meanFst, pairExpect, unanchoredPairPMF, failInd]
    ring
  have hm2 : meanSnd (unanchoredPairPMF q r) = q + (1 - q) * r := by
    simp only [meanSnd, pairExpect, unanchoredPairPMF, failInd]
    ring
  have hj : jointFailProb (unanchoredPairPMF q r) = q + (1 - q) * r ^ 2 := by
    simp only [jointFailProb, pairExpect, unanchoredPairPMF, failInd]
    ring
  have hv1 : varFst (unanchoredPairPMF q r) = (q + (1 - q) * r) * (1 - q) * (1 - r) := by
    unfold varFst
    rw [hm1]
    simp only [pairExpect, unanchoredPairPMF, failInd]
    ring
  have hv2 : varSnd (unanchoredPairPMF q r) = (q + (1 - q) * r) * (1 - q) * (1 - r) := by
    unfold varSnd
    rw [hm2]
    simp only [pairExpect, unanchoredPairPMF, failInd]
    ring
  have hcov : pairCov (unanchoredPairPMF q r) = q * (1 - q) * (1 - r) ^ 2 := by
    unfold pairCov
    rw [hm1, hm2]
    simp only [pairExpect, unanchoredPairPMF, failInd]
    ring
  have hcovAlt : pairCov (unanchoredPairPMF q r) =
      jointFailProb (unanchoredPairPMF q r) -
        meanFst (unanchoredPairPMF q r) * meanSnd (unanchoredPairPMF q r) := by
    rw [hcov, hj, hm1, hm2]
    ring
  exact ⟨hm1, hm2, hj, hv1, hv2, hcov, hcovAlt⟩

/-- Exact Pearson correlation derivation for two unanchored reviewers:
when `0 < q < 1` and `0 < r < 1`, both marginals have strictly positive equal variance,
the covariance-over-variance ratio `Cov(X₁, X₂) / Var(X₁)` equals
`unanchoredPairwiseCorr q r = q * (1 - r) / (q + (1 - q) * r)` identically, and this
correlation lies strictly in `(0, 1)`. -/
theorem unanchoredPair_pearson_corr_eq
    {q r : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < varFst (unanchoredPairPMF q r) ∧
    varFst (unanchoredPairPMF q r) = varSnd (unanchoredPairPMF q r) ∧
    pairCov (unanchoredPairPMF q r) / varFst (unanchoredPairPMF q r) =
      unanchoredPairwiseCorr q r ∧
    0 < unanchoredPairwiseCorr q r ∧
    unanchoredPairwiseCorr q r < 1 := by
  have hm := unanchoredPair_moments q r
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hdenPos : 0 < q + (1 - q) * r := by
    have hprod : 0 < (1 - q) * r := mul_pos h1mq hr0
    linarith
  have hvarPos : 0 < varFst (unanchoredPairPMF q r) := by
    rw [hm.2.2.2.1]
    exact mul_pos (mul_pos hdenPos h1mq) h1mr
  have hvarEq : varFst (unanchoredPairPMF q r) = varSnd (unanchoredPairPMF q r) := by
    rw [hm.2.2.2.1, hm.2.2.2.2.1]
  have hcorrEq : pairCov (unanchoredPairPMF q r) / varFst (unanchoredPairPMF q r) =
      unanchoredPairwiseCorr q r := by
    have hvarNe : (q + (1 - q) * r) * (1 - q) * (1 - r) ≠ 0 := by
      rw [← hm.2.2.2.1]
      exact hvarPos.ne'
    rw [hm.2.2.2.2.2.1, hm.2.2.2.1]
    unfold unanchoredPairwiseCorr
    rw [div_eq_div_iff hvarNe hdenPos.ne']
    ring
  have hcorrPos : 0 < unanchoredPairwiseCorr q r := by
    unfold unanchoredPairwiseCorr
    exact div_pos (mul_pos hq0 h1mr) hdenPos
  have hcorrLt1 : unanchoredPairwiseCorr q r < 1 := by
    unfold unanchoredPairwiseCorr
    rw [div_lt_iff₀ hdenPos]
    have hdiff : 1 * (q + (1 - q) * r) - q * (1 - r) = r := by ring
    linarith
  exact ⟨hvarPos, hvarEq, hcorrEq, hcorrPos, hcorrLt1⟩

/-- Cross-cut independence factorization: an anchored reviewer and an unanchored reviewer
follow the exact product measure `Bernoulli(r) ⊗ Bernoulli(q + (1 - q) * r)`. -/
theorem crossCutPairPMF_factorizes (q r : ℚ) (b₁ b₂ : Bool) :
    crossCutPairPMF q r (b₁, b₂) =
      bernoulliMass r b₁ * bernoulliMass (q + (1 - q) * r) b₂ := by
  cases b₁ with
  | false =>
    cases b₂ with
    | false =>
      simp only [crossCutPairPMF, bernoulliMass]
      ring
    | true =>
      simp only [crossCutPairPMF, bernoulliMass]
      ring
  | true =>
    cases b₂ with
    | false =>
      simp only [crossCutPairPMF, bernoulliMass]
      ring
    | true =>
      simp only [crossCutPairPMF, bernoulliMass]
      ring

/-- Exact moments and zero cross-cut covariance between an anchored (shock-decoupled)
reviewer and an unanchored reviewer. -/
theorem crossCutPair_moments_and_zero_cov (q r : ℚ) :
    meanFst (crossCutPairPMF q r) = r ∧
    meanSnd (crossCutPairPMF q r) = q + (1 - q) * r ∧
    jointFailProb (crossCutPairPMF q r) = r * (q + (1 - q) * r) ∧
    varFst (crossCutPairPMF q r) = r * (1 - r) ∧
    varSnd (crossCutPairPMF q r) = (q + (1 - q) * r) * (1 - q) * (1 - r) ∧
    pairCov (crossCutPairPMF q r) = 0 := by
  have hm1 : meanFst (crossCutPairPMF q r) = r := by
    simp only [meanFst, pairExpect, crossCutPairPMF, failInd]
    ring
  have hm2 : meanSnd (crossCutPairPMF q r) = q + (1 - q) * r := by
    simp only [meanSnd, pairExpect, crossCutPairPMF, failInd]
    ring
  have hj : jointFailProb (crossCutPairPMF q r) = r * (q + (1 - q) * r) := by
    simp only [jointFailProb, pairExpect, crossCutPairPMF, failInd]
    ring
  have hv1 : varFst (crossCutPairPMF q r) = r * (1 - r) := by
    unfold varFst
    rw [hm1]
    simp only [pairExpect, crossCutPairPMF, failInd]
    ring
  have hv2 : varSnd (crossCutPairPMF q r) = (q + (1 - q) * r) * (1 - q) * (1 - r) := by
    unfold varSnd
    rw [hm2]
    simp only [pairExpect, crossCutPairPMF, failInd]
    ring
  have hcov : pairCov (crossCutPairPMF q r) = 0 := by
    unfold pairCov
    rw [hm1, hm2]
    simp only [pairExpect, crossCutPairPMF, failInd]
    ring
  exact ⟨hm1, hm2, hj, hv1, hv2, hcov⟩

/-- Exact moments, product factorization, and zero covariance for two anchored reviewers. -/
theorem anchoredPair_moments_and_zero_cov (q r : ℚ) :
    (∀ b₁ b₂ : Bool, anchoredPairPMF q r (b₁, b₂) = bernoulliMass r b₁ * bernoulliMass r b₂) ∧
    meanFst (anchoredPairPMF q r) = r ∧
    meanSnd (anchoredPairPMF q r) = r ∧
    jointFailProb (anchoredPairPMF q r) = r ^ 2 ∧
    pairCov (anchoredPairPMF q r) = 0 := by
  have hfac : ∀ b₁ b₂ : Bool,
      anchoredPairPMF q r (b₁, b₂) = bernoulliMass r b₁ * bernoulliMass r b₂ := by
    intro b₁ b₂
    cases b₁ with
    | false =>
      cases b₂ with
      | false => simp only [anchoredPairPMF, bernoulliMass]; ring
      | true => simp only [anchoredPairPMF, bernoulliMass]; ring
    | true =>
      cases b₂ with
      | false => simp only [anchoredPairPMF, bernoulliMass]; ring
      | true => simp only [anchoredPairPMF, bernoulliMass]; ring
  have hm1 : meanFst (anchoredPairPMF q r) = r := by
    simp only [meanFst, pairExpect, anchoredPairPMF, failInd]
    ring
  have hm2 : meanSnd (anchoredPairPMF q r) = r := by
    simp only [meanSnd, pairExpect, anchoredPairPMF, failInd]
    ring
  have hj : jointFailProb (anchoredPairPMF q r) = r ^ 2 := by
    simp only [jointFailProb, pairExpect, anchoredPairPMF, failInd]
    ring
  have hcov : pairCov (anchoredPairPMF q r) = 0 := by
    unfold pairCov
    rw [hm1, hm2]
    simp only [pairExpect, anchoredPairPMF, failInd]
    ring
  exact ⟨hfac, hm1, hm2, hj, hcov⟩

/-! ## Section 3: Common-Shock Anchoring, Piety-Correlation Backfire, and Decoupling Gain -/

/-- Joint capture probability of an oversight board of size `k` containing `m` reviewers
decoupled (anchored) from the common institutional shock `q` and `k - m` unanchored
reviewers, with independent individual error rate `r`:
under the shock (probability `q`) all `k - m` unanchored members fail while the `m`
anchored members fail independently (`r ^ m`); without the shock (probability `1 - q`)
all `k` members fail independently (`r ^ k`). -/
def anchoredCaptureRisk (q r : ℚ) (k m : ℕ) : ℚ :=
  FrechetCouplingAndCommonShock.anchoredCaptureRisk q r k m

/-- With zero anchored reviewers (`m = 0`), capture risk reduces to `q + (1 - q) * r ^ k`. -/
theorem anchoredCaptureRisk_zero (q r : ℚ) (k : ℕ) :
    anchoredCaptureRisk q r k 0 = q + (1 - q) * r ^ k :=
  FrechetCouplingAndCommonShock.anchoredCaptureRisk_zero q r k

/-- Exact algebraic bridge: a board with one anchored reviewer (`m = 1`, physical domain
`1 ≤ k`) has the exact same joint all-fail probability as
`BlindDiscoveryMathBridges.correlatedCaptureRisk q r k` (while differing in marginal
and pairwise-correlation structure). -/
theorem anchoredCaptureRisk_one_eq_correlatedCaptureRisk (q r : ℚ) (k : ℕ) :
    anchoredCaptureRisk q r k 1 = correlatedCaptureRisk q r k :=
  FrechetCouplingAndCommonShock.anchoredCaptureRisk_one_eq_correlatedFailureRisk q r k

/-- Full decoupling (`m = k`) eliminates common-shock exposure completely and recovers
the independent capture rate `r ^ k = correlatedCaptureRisk 0 r k`. -/
theorem anchoredCaptureRisk_full_eq_independent (q r : ℚ) (k : ℕ) :
    anchoredCaptureRisk q r k k = r ^ k ∧
    anchoredCaptureRisk q r k k = correlatedCaptureRisk 0 r k :=
  FrechetCouplingAndCommonShock.anchoredCaptureRisk_full_eq_independent q r k

/-- **Law 1 (Unanchored Common-Shock Floor)**:
For `q < 1` and `0 < r < 1` (in particular for any `0 < q < 1`), adding unanchored
board members strictly reduces capture risk at each step yet NEVER reaches or crosses
the common-shock floor `q`: `∀ k, q < anchoredCaptureRisk q r k 0`. -/
theorem unanchored_common_shock_floor
    {q r : ℚ} (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ k : ℕ, q < anchoredCaptureRisk q r k 0) ∧
    (∀ k : ℕ, anchoredCaptureRisk q r (k + 1) 0 < anchoredCaptureRisk q r k 0) :=
  ⟨FrechetCouplingAndCommonShock.unanchored_common_shock_floor hq1 hr0,
   fun k => FrechetCouplingAndCommonShock.anchoredCaptureRisk_strictAnti_in_k hq1 hr0 hr1 0
     (Nat.lt_succ_self k)⟩

/-- **Law 2 (Counterintuitive Piety-Correlation Backfire Trap)**:
For fixed common institutional shock `0 < q < 1` and individual error rates
`0 < r₂ < r₁ < 1`, reducing individual personal error (`r₁ → r₂`) without decoupling
from the shared shock STRICTLY INCREASES pairwise failure correlation, with exact
positive increment `q * (r₁ - r₂) / ((q + (1 - q) * r₁) * (q + (1 - q) * r₂))`.
At the same time, for every nonempty board `k ≥ 1`, unanchored board risk falls while
remaining strictly trapped above `q`. -/
theorem piety_correlation_backfire_exact
    {q r₁ r₂ : ℚ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hr₂0 : 0 < r₂) (hrLt : r₂ < r₁) (hr₁1 : r₁ < 1) :
    unanchoredPairwiseCorr q r₂ - unanchoredPairwiseCorr q r₁ =
      q * (r₁ - r₂) / ((q + (1 - q) * r₁) * (q + (1 - q) * r₂)) ∧
    unanchoredPairwiseCorr q r₁ < unanchoredPairwiseCorr q r₂ ∧
    (∀ k : ℕ, 1 ≤ k →
      q < anchoredCaptureRisk q r₂ k 0 ∧
      anchoredCaptureRisk q r₂ k 0 < anchoredCaptureRisk q r₁ k 0) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hr₁0 : 0 < r₁ := lt_trans hr₂0 hrLt
  have hr₂1 : r₂ < 1 := lt_trans hrLt hr₁1
  have hd₁ : 0 < q + (1 - q) * r₁ := by
    have h := mul_pos h1mq hr₁0
    linarith
  have hd₂ : 0 < q + (1 - q) * r₂ := by
    have h := mul_pos h1mq hr₂0
    linarith
  have hEq : unanchoredPairwiseCorr q r₂ - unanchoredPairwiseCorr q r₁ =
      q * (r₁ - r₂) / ((q + (1 - q) * r₁) * (q + (1 - q) * r₂)) := by
    unfold unanchoredPairwiseCorr
    rw [eq_div_iff (mul_ne_zero hd₁.ne' hd₂.ne')]
    calc
      (q * (1 - r₂) / (q + (1 - q) * r₂) - q * (1 - r₁) / (q + (1 - q) * r₁)) *
          ((q + (1 - q) * r₁) * (q + (1 - q) * r₂))
          = ((q * (1 - r₂) / (q + (1 - q) * r₂)) * (q + (1 - q) * r₂)) * (q + (1 - q) * r₁) -
            ((q * (1 - r₁) / (q + (1 - q) * r₁)) * (q + (1 - q) * r₁)) * (q + (1 - q) * r₂) := by
          ring
      _ = q * (1 - r₂) * (q + (1 - q) * r₁) - q * (1 - r₁) * (q + (1 - q) * r₂) := by
          rw [div_mul_cancel₀ (q * (1 - r₂)) hd₂.ne', div_mul_cancel₀ (q * (1 - r₁)) hd₁.ne']
      _ = q * (r₁ - r₂) := by ring
  have hpos : 0 < unanchoredPairwiseCorr q r₂ - unanchoredPairwiseCorr q r₁ := by
    rw [hEq]
    exact div_pos (mul_pos hq0 (sub_pos.mpr hrLt)) (mul_pos hd₁ hd₂)
  refine ⟨hEq, by linarith, ?_⟩
  intro k hk
  refine ⟨(unanchored_common_shock_floor hq1 hr₂0 hr₂1).1 k, ?_⟩
  rw [anchoredCaptureRisk_zero, anchoredCaptureRisk_zero]
  have hpow : r₂ ^ k < r₁ ^ k :=
    DiscreteAffineDynamics.pow_strictMono_base_of_nonneg hr₂0.le hrLt hk
  have hmul : (1 - q) * r₂ ^ k < (1 - q) * r₁ ^ k := mul_lt_mul_of_pos_left hpow h1mq
  linarith

/-- **Law 3 (Co-Opted Hierarchy Backfire)**:
For fixed individual error `0 < r < 1` and common shock probabilities `0 < q₁ < q₂ < 1`,
increasing shared institutional shock exposure strictly worsens BOTH:
1. Pairwise unanchored failure correlation (`unanchoredPairwiseCorr q₁ r < unanchoredPairwiseCorr q₂ r`),
   with exact increment `r * (1 - r) * (q₂ - q₁) / ((q₁ + (1 - q₁) * r) * (q₂ + (1 - q₂) * r))`.
2. Unanchored board capture risk for every nonempty board `k ≥ 1`
   (`anchoredCaptureRisk q₁ r k 0 < anchoredCaptureRisk q₂ r k 0`), with exact increment
   `(q₂ - q₁) * (1 - r ^ k)`. -/
theorem coopted_hierarchy_backfire_exact
    {r q₁ q₂ : ℚ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hq₁0 : 0 < q₁) (hqLt : q₁ < q₂) (hq₂1 : q₂ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    unanchoredPairwiseCorr q₂ r - unanchoredPairwiseCorr q₁ r =
      r * (1 - r) * (q₂ - q₁) / ((q₁ + (1 - q₁) * r) * (q₂ + (1 - q₂) * r)) ∧
    unanchoredPairwiseCorr q₁ r < unanchoredPairwiseCorr q₂ r ∧
    anchoredCaptureRisk q₂ r k 0 - anchoredCaptureRisk q₁ r k 0 =
      (q₂ - q₁) * (1 - r ^ k) ∧
    anchoredCaptureRisk q₁ r k 0 < anchoredCaptureRisk q₂ r k 0 := by
  have hq₁1 : q₁ < 1 := lt_trans hqLt hq₂1
  have hq₂0 : 0 < q₂ := lt_trans hq₁0 hqLt
  have hd₁ : 0 < q₁ + (1 - q₁) * r := by
    have h := mul_pos (sub_pos.mpr hq₁1) hr0
    linarith
  have hd₂ : 0 < q₂ + (1 - q₂) * r := by
    have h := mul_pos (sub_pos.mpr hq₂1) hr0
    linarith
  have hcorrEq : unanchoredPairwiseCorr q₂ r - unanchoredPairwiseCorr q₁ r =
      r * (1 - r) * (q₂ - q₁) / ((q₁ + (1 - q₁) * r) * (q₂ + (1 - q₂) * r)) := by
    unfold unanchoredPairwiseCorr
    rw [eq_div_iff (mul_ne_zero hd₁.ne' hd₂.ne')]
    calc
      (q₂ * (1 - r) / (q₂ + (1 - q₂) * r) - q₁ * (1 - r) / (q₁ + (1 - q₁) * r)) *
          ((q₁ + (1 - q₁) * r) * (q₂ + (1 - q₂) * r))
          = ((q₂ * (1 - r) / (q₂ + (1 - q₂) * r)) * (q₂ + (1 - q₂) * r)) * (q₁ + (1 - q₁) * r) -
            ((q₁ * (1 - r) / (q₁ + (1 - q₁) * r)) * (q₁ + (1 - q₁) * r)) * (q₂ + (1 - q₂) * r) := by
          ring
      _ = q₂ * (1 - r) * (q₁ + (1 - q₁) * r) - q₁ * (1 - r) * (q₂ + (1 - q₂) * r) := by
          rw [div_mul_cancel₀ (q₂ * (1 - r)) hd₂.ne', div_mul_cancel₀ (q₁ * (1 - r)) hd₁.ne']
      _ = r * (1 - r) * (q₂ - q₁) := by ring
  have hcorrPos : 0 < unanchoredPairwiseCorr q₂ r - unanchoredPairwiseCorr q₁ r := by
    rw [hcorrEq]
    exact div_pos (mul_pos (mul_pos hr0 (sub_pos.mpr hr1)) (sub_pos.mpr hqLt)) (mul_pos hd₁ hd₂)
  have hriskEq : anchoredCaptureRisk q₂ r k 0 - anchoredCaptureRisk q₁ r k 0 =
      (q₂ - q₁) * (1 - r ^ k) := by
    rw [anchoredCaptureRisk_zero, anchoredCaptureRisk_zero]
    ring
  have hrkLt : r ^ k < 1 := DiscreteAffineDynamics.pow_lt_one_of_pos_of_lt_one hr0 hr1 hk
  have hriskPos : 0 < anchoredCaptureRisk q₂ r k 0 - anchoredCaptureRisk q₁ r k 0 := by
    rw [hriskEq]
    exact mul_pos (sub_pos.mpr hqLt) (sub_pos.mpr hrkLt)
  exact ⟨hcorrEq, by linarith, hriskEq, by linarith⟩

/-- **Law 4 (Non-Capturable Decoupling Gain and Exact Floor-Breach Criterion)**:
For `0 < q` and `0 < r < 1` (in particular on the physical board domain `0 < q < 1`, `m ≤ k`):
1. Exact decoupling savings: `anchoredCaptureRisk q r k 0 - anchoredCaptureRisk q r k m = q * (1 - r ^ m)`.
2. Strict gain over an unanchored board holds iff at least one reviewer is anchored:
   `anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m`.
3. Breaching the common-shock floor `q` holds iff `(1 - q) * r ^ k < q * (1 - r ^ m)`. -/
theorem noncapturable_decoupling_gain_iff
    {q r : ℚ} (hq0 : 0 < q) (hr0 : 0 < r) (hr1 : r < 1) (k m : ℕ) :
    anchoredCaptureRisk q r k 0 - anchoredCaptureRisk q r k m = q * (1 - r ^ m) ∧
    (anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m) ∧
    (anchoredCaptureRisk q r k m < q ↔ (1 - q) * r ^ k < q * (1 - r ^ m)) :=
  FrechetCouplingAndCommonShock.anchoredCaptureRisk_decoupling_gain_iff hq0 hr0 hr1 k m

/-- Every additional shock-decoupled reviewer strictly decreases joint board capture risk. -/
theorem anchoredCaptureRisk_strict_anti_in_m
    {q r : ℚ} (hq0 : 0 < q) (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    anchoredCaptureRisk q r k m₂ < anchoredCaptureRisk q r k m₁ :=
  FrechetCouplingAndCommonShock.anchoredCaptureRisk_strictAnti_in_m hq0 hr0 hr1 k hlt

/-- Finite-board floor breach: whenever at least one reviewer is decoupled from the
common shock (`1 ≤ m`, even `m = 1`), there exists a finite board size `K ≥ max 2 m`
such that every board of size `k ≥ K` strictly breaches the common-shock floor `q`. -/
theorem single_anchored_reviewer_breaches_shock_floor
    {q r : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℕ, max 2 m ≤ K ∧ ∀ k : ℕ, K ≤ k → anchoredCaptureRisk q r k m < q :=
  FrechetCouplingAndCommonShock.single_anchored_reviewer_breaches_shock_floor_ge
    hq0 hq1 hr0 hr1 hm

/-- **Main Theorem 2 (Common-Shock Anchoring vs. Piety-Correlation Backfire)**:
For common institutional shock `0 < q < 1`, individual error `0 < r < 1`, board size
`k ≥ 2`, and `m ≤ k` decoupled reviewers:
1. From the explicit 2-reviewer common-shock distributions, both unanchored marginals
   have strictly positive equal variance and `unanchoredPairwiseCorr q r` equals exact
   non-degenerate Pearson `Cov(X₁, X₂) / Var(X₁)`, while cross-cut covariance between
   an anchored reviewer and an unanchored reviewer is identically `0`.
2. **Unanchored common-shock floor**: `∀ n, q < anchoredCaptureRisk q r n 0`.
3. **Piety-correlation backfire trap**: for `0 < r₂ < r₁ < 1`,
   `unanchoredPairwiseCorr q r₁ < unanchoredPairwiseCorr q r₂`.
4. **Co-opted hierarchy backfire**: for `0 < q₁ < q₂ < 1`, both
   `unanchoredPairwiseCorr q₁ r < unanchoredPairwiseCorr q₂ r` and
   `anchoredCaptureRisk q₁ r k 0 < anchoredCaptureRisk q₂ r k 0`.
5. **Non-capturable decoupling gain**:
   `anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m`,
   `anchoredCaptureRisk q r k m < q ↔ (1 - q) * r ^ k < q * (1 - r ^ m)`,
   and full decoupling `m = k` achieves the minimum capture risk across `m ≤ k`. -/
theorem common_shock_anchoring_and_correlation_backfire
    {q r : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {k m : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k) :
    (0 < varFst (unanchoredPairPMF q r) ∧
      varFst (unanchoredPairPMF q r) = varSnd (unanchoredPairPMF q r) ∧
      pairCov (unanchoredPairPMF q r) / varFst (unanchoredPairPMF q r) =
        unanchoredPairwiseCorr q r ∧
      pairCov (crossCutPairPMF q r) = 0) ∧
    (∀ n : ℕ, q < anchoredCaptureRisk q r n 0) ∧
    (∀ {r₁ r₂ : ℚ}, 0 < r₂ → r₂ < r₁ → r₁ < 1 →
      unanchoredPairwiseCorr q r₁ < unanchoredPairwiseCorr q r₂) ∧
    (∀ {q₁ q₂ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < 1 →
      unanchoredPairwiseCorr q₁ r < unanchoredPairwiseCorr q₂ r ∧
      anchoredCaptureRisk q₁ r k 0 < anchoredCaptureRisk q₂ r k 0) ∧
    ((anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m) ∧
      (anchoredCaptureRisk q r k m < q ↔ (1 - q) * r ^ k < q * (1 - r ^ m)) ∧
      anchoredCaptureRisk q r k k ≤ anchoredCaptureRisk q r k m) := by
  have hpearson := unanchoredPair_pearson_corr_eq hq0 hq1 hr0 hr1
  have hcross := crossCutPair_moments_and_zero_cov q r
  have hfloor := (unanchored_common_shock_floor hq1 hr0 hr1).1
  have hgain := noncapturable_decoupling_gain_iff hq0 hr0 hr1 k m
  have hmin : anchoredCaptureRisk q r k k ≤ anchoredCaptureRisk q r k m := by
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact le_rfl
    · exact (anchoredCaptureRisk_strict_anti_in_m hq0 hr0 hr1 k hlt).le
  refine ⟨⟨hpearson.1, hpearson.2.1, hpearson.2.2.1, hcross.2.2.2.2.2⟩,
    hfloor, ?_, ?_, ⟨hgain.2.1, hgain.2.2, hmin⟩⟩
  · intro r₁ r₂ hr₂0 hrLt hr₁1
    exact (piety_correlation_backfire_exact hq0 hq1 hr₂0 hrLt hr₁1).2.1
  · intro q₁ q₂ hq₁0 hqLt hq₂1
    have hk1 : 1 ≤ k := by omega
    have hco := coopted_hierarchy_backfire_exact hr0 hr1 hq₁0 hqLt hq₂1 hk1
    exact ⟨hco.2.1, hco.2.2.2⟩

/-! ## Section 4: Dual-Operator Separation Synthesis and Boundary Sharpness Theorems -/

/-- **Dual-Operator Separation Synthesis**:
Contrasts the two mathematical operators side by side on their exact domains:
- **Coercive compliance operator (`τ`)**: destroys Bayesian posterior diagnostic gain
  strictly faster than linear (`posterior (1 / 2) - π < (1 / 2) * (posterior 0 - π)`)
  and eliminates all diagnostic information at `τ = 1` (`posterior 1 = π`).
- **Shock-decoupling anchoring operator (`m ≥ 1`)**: eliminates cross-cut covariance
  (`pairCov (crossCutPairPMF q r) = 0`), algebraically matches `correlatedCaptureRisk q r k`
  at `m = 1`, strictly beats unanchored boards
  (`anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0`), and guarantees a finite
  board threshold `K` breaking strictly below the unanchored common-shock floor `q`,
  whereas unanchored boards stay strictly above `q` at every size `n` while suffering
  strictly rising pairwise correlation whenever personal error `r` decreases. -/
theorem dual_operator_fear_separation
    {π pL pC q r : ℚ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpC0 : 0 ≤ pC) (hpDiff : pC < pL) (hpL1 : pL ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) :
    (coercionPosterior π pL pC (1 / 2) - π <
        (1 / 2 : ℚ) * (coercionPosterior π pL pC 0 - π) ∧
      coercionPosterior π pL pC 1 = π) ∧
    (pairCov (crossCutPairPMF q r) = 0 ∧
      anchoredCaptureRisk q r k 1 = correlatedCaptureRisk q r k ∧
      anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ∧
      (∀ n : ℕ, q < anchoredCaptureRisk q r n 0) ∧
      (∀ {r₁ r₂ : ℚ}, 0 < r₂ → r₂ < r₁ → r₁ < 1 →
        unanchoredPairwiseCorr q r₁ < unanchoredPairwiseCorr q r₂) ∧
      (∃ K : ℕ, max 2 m ≤ K ∧ ∀ n : ℕ, K ≤ n → anchoredCaptureRisk q r n m < q)) := by
  obtain ⟨_, _, _, hmid, hat1⟩ :=
    coercion_posterior_strict_superlinear_decay hπ0 hπ1 hpC0 hpDiff hpL1
  obtain ⟨⟨_, _, _, hcrossZero⟩, hfloor, hbackfire, _, ⟨hgainIff, _, _⟩⟩ :=
    common_shock_anchoring_and_correlation_backfire hq0 hq1 hr0 hr1 hk hmk
  have hbreach := single_anchored_reviewer_breaches_shock_floor hq0 hq1 hr0 hr1 hm
  exact ⟨⟨hmid, hat1⟩,
    ⟨hcrossZero, anchoredCaptureRisk_one_eq_correlatedCaptureRisk q r k,
      hgainIff.mpr hm, hfloor, hbackfire, hbreach⟩⟩

/-- Boundary sharpness (`pC = pL`): with zero voluntary separation between types and
positive voluntary assent `0 < p ≤ 1`, the posterior stays identically equal to the
prior `π` at every coercion level `0 ≤ τ` (in particular for all `τ ∈ [0, 1]`). -/
theorem coercionPosterior_constant_when_no_voluntary_gap
    {π p τ : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hτ0 : 0 ≤ τ) :
    coercionPosterior π p p τ = π := by
  have hmean : voluntaryAssentMean π p p = p := by
    unfold voluntaryAssentMean
    ring
  have hdenEq : complianceDenom π p p τ = coercedRate τ p := by
    rw [complianceDenom_eq_coercedRate_mean, hmean]
  have hdenPos : 0 < complianceDenom π p p τ := by
    rw [hdenEq]
    unfold coercedRate
    have h1 : 0 ≤ τ * (1 - p) := mul_nonneg hτ0 (sub_nonneg.mpr hp1)
    have h2 : (1 - τ) * p + τ = p + τ * (1 - p) := by ring
    linarith
  have hsub := coercionPosterior_sub_prior (π := π) (pL := p) (pC := p) (τ := τ) hdenPos.ne'
  have hzero : π * (1 - π) * (p - p) * (1 - τ) / complianceDenom π p p τ = 0 := by
    simp only [sub_self, mul_zero, zero_mul, zero_div]
  linarith

/-- Boundary sharpness (`q = 0`): without common institutional shock, the two-reviewer
unanchored joint distribution factorizes as exact independent `Bernoulli(r) ⊗ Bernoulli(r)`
with marginal variance `r * (1 - r)`, zero covariance and zero pairwise correlation,
and board capture risk equals `r ^ k` regardless of `m`. -/
theorem unanchored_zero_shock_recovers_independence (r : ℚ) (k m : ℕ) :
    (∀ b₁ b₂ : Bool, unanchoredPairPMF 0 r (b₁, b₂) = bernoulliMass r b₁ * bernoulliMass r b₂) ∧
    varFst (unanchoredPairPMF 0 r) = r * (1 - r) ∧
    pairCov (unanchoredPairPMF 0 r) = 0 ∧
    unanchoredPairwiseCorr 0 r = 0 ∧
    anchoredCaptureRisk 0 r k m = r ^ k := by
  have hm := unanchoredPair_moments 0 r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂
    cases b₁ with
    | false =>
      cases b₂ with
      | false => simp only [unanchoredPairPMF, bernoulliMass]; ring
      | true => simp only [unanchoredPairPMF, bernoulliMass]; ring
    | true =>
      cases b₂ with
      | false => simp only [unanchoredPairPMF, bernoulliMass]; ring
      | true => simp only [unanchoredPairPMF, bernoulliMass]; ring
  · rw [hm.2.2.2.1]
    ring
  · rw [hm.2.2.2.2.2.1]
    ring
  · unfold unanchoredPairwiseCorr
    simp only [zero_mul, zero_div]
  · unfold anchoredCaptureRisk FrechetCouplingAndCommonShock.anchoredCaptureRisk
    ring

/-- Boundary sharpness (`r = 0`, `0 < q < 1`): perfect individual conscientiousness
eliminates all idiosyncratic error, driving unanchored pairwise correlation to exact `1`,
locking every nonempty unanchored board at risk `q`, while any `m ≥ 1` anchored
reviewers drive board capture risk to exact `0`. -/
theorem zero_personal_error_maximizes_correlation_to_one
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < varFst (unanchoredPairPMF q 0) ∧
    pairCov (unanchoredPairPMF q 0) / varFst (unanchoredPairPMF q 0) = 1 ∧
    unanchoredPairwiseCorr q 0 = 1 ∧
    anchoredCaptureRisk q 0 k 0 = q ∧
    (∀ m : ℕ, 1 ≤ m → anchoredCaptureRisk q 0 k m = 0) := by
  have hm := unanchoredPair_moments q 0
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hvar : varFst (unanchoredPairPMF q 0) = q * (1 - q) := by
    rw [hm.2.2.2.1]
    ring
  have hcov : pairCov (unanchoredPairPMF q 0) = q * (1 - q) := by
    rw [hm.2.2.2.2.2.1]
    ring
  have hvarPos : 0 < varFst (unanchoredPairPMF q 0) := by
    rw [hvar]
    exact mul_pos hq0 h1mq
  have hratio : pairCov (unanchoredPairPMF q 0) / varFst (unanchoredPairPMF q 0) = 1 := by
    rw [hcov, hvar]
    exact div_self (mul_pos hq0 h1mq).ne'
  have hcorr : unanchoredPairwiseCorr q 0 = 1 := by
    unfold unanchoredPairwiseCorr
    have hnum : q * (1 - (0 : ℚ)) = q := by ring
    have hden : q + (1 - q) * 0 = q := by ring
    rw [hnum, hden]
    exact div_self hq0.ne'
  have hzeroPow : (0 : ℚ) ^ k = 0 := zero_pow (by omega : k ≠ 0)
  have hunanch : anchoredCaptureRisk q 0 k 0 = q := by
    rw [anchoredCaptureRisk_zero, hzeroPow]
    ring
  refine ⟨hvarPos, hratio, hcorr, hunanch, ?_⟩
  intro m hm1
  have hmPow : (0 : ℚ) ^ m = 0 := zero_pow (by omega : m ≠ 0)
  unfold anchoredCaptureRisk FrechetCouplingAndCommonShock.anchoredCaptureRisk
  rw [hmPow, hzeroPow]
  ring

/-- Boundary sharpness (`q = 1`): under deterministic institutional shock, unanchored
reviewers fail with probability `1`, so marginal variance and covariance both vanish
and Pearson correlation `Cov / Var` is degenerate. -/
theorem full_shock_degenerate_variance (r : ℚ) :
    meanFst (unanchoredPairPMF 1 r) = 1 ∧
    varFst (unanchoredPairPMF 1 r) = 0 ∧
    pairCov (unanchoredPairPMF 1 r) = 0 := by
  have hm := unanchoredPair_moments 1 r
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.1]; ring
  · rw [hm.2.2.2.1]; ring
  · rw [hm.2.2.2.2.2.1]; ring

/-- Boundary sharpness (`k = 0`): an empty unanchored board has constant capture risk `1`
for every `q, r`, showing `1 ≤ k` is necessary for strict monotonicity in `q`. -/
theorem empty_board_capture_risk_constant (q r : ℚ) :
    anchoredCaptureRisk q r 0 0 = 1 := by
  rw [anchoredCaptureRisk_zero, pow_zero]
  ring

end DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring
