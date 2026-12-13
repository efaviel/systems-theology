import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Foundations.ModalAndOntology
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Anti-Circular Construct-Fruit Validation, Objective-Mismatch vs. Felt-Surprise Dissociation, Four-Stage Meaning Pipeline, and Five-Axis Matched-Challenge Anti-Leakage

This standalone module formalizes three orthogonal measurement, diagnostic, and evaluation
foundations in exact rational arithmetic (`ℚ`) and constructive finite state spaces:

## Part I: Anti-Circular Construct-Fruit Validation Bound (`Def(C) ∩ Outcomes(O) = ∅`)

Over any finite rational probability space `(s, p)` with `IsProbDist s p`, exogenous clean
construct component `X`, external downstream fruit outcome `Y` with `Var(Y) > 0`, and zero
true predictive covariance `Cov(X, Y) = 0`:

1. `indicator_leakage_manufactures_positive_covariance`:
   Contaminating the construct definition with outcome leakage `C = α * X + β * Y` yields
   exact covariance `Cov(C, Y) = β * Var(Y)`, which is strictly positive for every `β > 0`
   and strictly increasing in `β` regardless of zero true causal efficacy.
2. `indicator_leakage_positive_r_squared_at_zero_effect`:
   For every `β ≠ 0`, exact squared correlation equals
   `R²(C, Y) = β² * Var(Y) / (α² * Var(X) + β² * Var(Y)) ∈ (0, 1]`, equals `1` at `α = 0`,
   strictly increases with `β > 0` whenever `α ≠ 0` and `Var(X) > 0`, converges to `1` as
   `α → 0` (at fixed `β ≠ 0`), and converges to `1` as `β → ∞` (at fixed `α`).
3. `disjoint_definition_necessary_for_unbiased_zero_covariance` and
   `indicator_overlap_iff_positive_covariance`:
   Zero spurious covariance under zero true causal efficacy holds if and only if `β = 0`.
   For positive-weighted linear scores built over any orthogonal positive-variance indicator
   basis `Z : ι → Ω → ℚ`, `Cov(C, O) = ∑ i ∈ defSet ∩ outSet, wC i * wO i * Var(Z i)`, so
   unbiased zero covariance holds if and only if `Disjoint defSet outSet`
   (`defSet ∩ outSet = ∅`), and any nonempty indicator overlap manufactures strictly positive
   covariance.
4. `blinded_rater_anti_contamination_bound` and `joint_disjointness_and_blinding_necessary`:
   With `Var(C) > 0` and `Cov(C, Y) = 0`, unblinded rater contamination `Y_obs = Y + γ * C`
   manufactures spurious covariance `γ * Var(C) > 0` for every `γ > 0` and positive `R²` for
   every `γ ≠ 0`. Under joint nonnegative contamination `(β ≥ 0, γ ≥ 0)` with `α ≠ 0`,
   `Var(X) > 0`, and `Var(Y) > 0`, unbiased zero covariance holds if and only if BOTH
   indicator disjointness (`β = 0`) AND blinded outcome rating (`γ = 0`) hold together.

## Part II: Objective-Mismatch vs. Felt-Surprise Dissociation (`DEV09` / `DEV12` Four-Cell Matrix)

We separate two evaluative channels on `EvaluativeCase`:
- `objectiveNormativeMismatch : EvaluativeCase → Bool` (whether `|observedState - invariantStandard|`
  exceeds `normativeTolerance`), and
- `subjectiveFeltSurprise : EvaluativeCase → Bool` (whether `|perceivedSignal - agentExpectation|`
  exceeds `surpriseThreshold`).

1. `four_cell_dissociation_matrix_realizable` (together with `dev12CalmExclusionCase_eval` and
   `dev09UnauthenticatedAlarmCase_eval`):
   For arbitrary nonnegative thresholds `τ_obj ≥ 0` and `τ_surp ≥ 0`, all four cells of the
   `2 × 2` dissociation matrix are constructively realized, including both diagnostic
   off-diagonal cells:
   - Normalized objective breach with zero felt surprise (acclimatized chronic injustice,
     complemented by calm uninspected exclusion modeled on the `DEV12` archetype);
   - Benign novelty surprise with zero objective breach (unexpected positive discovery,
     complemented by unauthenticated alarm modeled on the `DEV09` archetype).
2. `surprise_only_classifier_fails_normalized_breach_and_benign_novelty` and
   `quantitative_surprise_only_detector_unsound`:
   Every Boolean surprise-only classifier `f : Bool → Bool`, and every quantitative detector
   `g : ℚ → Bool` reading only the continuous rational surprise magnitude `feltSurpriseGap`,
   fails to identify `objectiveNormativeMismatch`. In particular, the natural surprise alarm
   commits both a false negative on normalized objective breaches and a false positive on
   benign novelty and unauthenticated alarms.

## Part III: Four-Stage Meaning Pipeline, Four False Resolutions, and Five-Axis Matched-Challenge Anti-Leakage (`M01`..`M05`)

1. **Four-stage meaning-making pipeline** (`appraisal -> discrepancyDetection ->
   meaningMakingReconciliation -> revisedGlobalOrSituationalModel`):
   - `genuine_reconciliation_disjoint_from_all_four_false_resolutions`:
     Genuine reconciliation requires four simultaneous invariants: `TruthCorrespondence`,
     `NormativeFloorPreserved`, `ObjectiveDiscrepancyReduced`, and `LoopTermination`.
     Every instance of the four false-resolution classes (`denialMinimizing`,
     `prematureResignation`, `scapegoatingDistortion`, `compulsiveRumination`) is strictly
     disjoint from genuine reconciliation and violates its characteristic invariant(s).
   - `four_false_resolutions_pairwise_distinct_signatures`,
     `subjective_relief_fails_to_separate_false_resolutions`,
     `iterated_compulsive_rumination_never_terminates`,
     `exists_genuine_four_stage_pipeline_trace`, and
     `four_invariants_logically_independent`:
     Constructive operators realize genuine reconciliation and all four false resolutions
     with pairwise distinct invariant profiles; subjective discrepancy suppression cannot
     separate genuine reconciliation from denial or resignation; iterated rumination never
     terminates or reduces objective discrepancy; and all four invariants are logically
     independent.
2. **Five-axis matched-challenge anti-leakage protocol (`M01`..`M05`)**:
   - Controls five confound axes (`surfaceAffectValence`, `narrativeFluencyLength`,
     `socialEndorsementConsensus`, `outcomeLabelBlinding`, `rivalFrameSymmetry`) across
     the five matched scenario families (`M01`..`M05`) and two presentation orders (`orderA`,
     `orderB`), yielding `20` pairwise distinct renderings.
   - `omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity`,
     `leakedProtocol_covers_all_families_and_orders`,
     `canonicalMatchedProtocol_covers_all_families_and_orders`, and
     `five_axis_matched_challenge_controls_all_necessary_and_sufficient`:
     Omitting ANY single control axis `a` (even while strictly controlling all four remaining
     axes across all five families and both presentation orders) admits a degenerate shortcut
     classifier scoring `1` (`100%`) on the leaky benchmark while having `0` (`0%`) causal
     validity on true meaning repair and `1 / 2` (`50%`) chance accuracy on every nonempty
     five-axis controlled protocol (including `canonicalMatchedProtocol`). Conversely,
     enforcing all five controls simultaneously forces EVERY confound-only classifier (and
     every presentation-order-only classifier) to `0` causal validity and `1 / 2` accuracy,
     cleanly separated from genuine causal repair (`1`).

## Explicit Modeling Boundaries

- **Finite rational probability spaces**: Part I operates on finite supports `s : Finset Ω`
  with exact rational probability weights `p : Ω → ℚ`. Non-Gaussian higher moments,
  continuous infinite sample spaces, and nonlinear construct-outcome transformations lie
  outside this linear second-moment model.
- **Orthogonal indicator basis**: The set-disjointness equivalence
  `indicator_overlap_iff_positive_covariance` assumes pairwise uncorrelated positive-variance
  basis indicators `Z i`. Correlated exogenous indicators can induce genuine covariance even
  across disjoint indicator sets.
- **Deterministic state transitions and binary challenge labels**: Parts II and III model
  exact rational threshold evaluations, deterministic stage transitions, and binary
  causal-repair contrast pairs with binary confound axes. Stochastic rater noise, graded
  partial-credit scoring, and empirical human prevalence estimates are separate empirical
  questions not assumed here.
-/

namespace DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM

open scoped BigOperators

/-! ## Part I: Anti-Circular Construct-Fruit Validation Bound (`Def(C) ∩ Outcomes(O) = ∅`) -/

/-- A finite rational probability distribution on `s : Finset Ω`. -/
def IsProbDist {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) : Prop :=
  (∀ ω ∈ s, 0 ≤ p ω) ∧ ∑ ω ∈ s, p ω = 1

/-- Expectation of a rational random variable `Z` on `(s, p)`. -/
def expVal {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Z : Ω → ℚ) : ℚ :=
  ∑ ω ∈ s, p ω * Z ω

/-- Centered fluctuation `Z - E[Z]` on `(s, p)`. -/
def centered {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Z : Ω → ℚ) (ω : Ω) : ℚ :=
  Z ω - expVal s p Z

/-- Covariance `Cov(U, V) = E[(U - E[U]) * (V - E[V])]` on `(s, p)`. -/
def cov {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (U V : Ω → ℚ) : ℚ :=
  expVal s p (fun ω => centered s p U ω * centered s p V ω)

/-- Variance `Var(U) = Cov(U, U)` on `(s, p)`. -/
def var {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (U : Ω → ℚ) : ℚ :=
  cov s p U U

/-- Exact rational squared correlation `R²(U, V) = Cov(U, V)^2 / (Var(U) * Var(V))`. -/
def sqCorr {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (U V : Ω → ℚ) : ℚ :=
  cov s p U V ^ 2 / (var s p U * var s p V)

/-- Construct score `C = α * X + β * Y` with clean predictor `X` and outcome-indicator
leakage weight `β` on downstream fruit outcome `Y`. -/
def contaminatedConstruct {Ω : Type*} (α β : ℚ) (X Y : Ω → ℚ) (ω : Ω) : ℚ :=
  α * X ω + β * Y ω

/-- Unblinded outcome rating `Y_obs = Y + γ * C` contaminated by rater knowledge of
construct score `C` with contamination weight `γ`. -/
def contaminatedOutcome {Ω : Type*} (γ : ℚ) (Y C : Ω → ℚ) (ω : Ω) : ℚ :=
  Y ω + γ * C ω

/-- Linear composite score built from a finite indicator set `I`, weights `w`, and
indicator observables `Z`. -/
def linearScore {Ω ι : Type*} (I : Finset ι) (w : ι → ℚ) (Z : ι → Ω → ℚ) (ω : Ω) : ℚ :=
  ∑ i ∈ I, w i * Z i ω

theorem expVal_add {Ω : Type*} (s : Finset Ω) (p U V : Ω → ℚ) :
    expVal s p (fun ω => U ω + V ω) = expVal s p U + expVal s p V := by
  unfold expVal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expVal_const_mul {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (c : ℚ) (U : Ω → ℚ) :
    expVal s p (fun ω => c * U ω) = c * expVal s p U := by
  unfold expVal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expVal_finset_sum {Ω ι : Type*} (s : Finset Ω) (t : Finset ι)
    (p : Ω → ℚ) (F : ι → Ω → ℚ) :
    expVal s p (fun ω => ∑ i ∈ t, F i ω) = ∑ i ∈ t, expVal s p (F i) := by
  unfold expVal
  calc
    ∑ ω ∈ s, p ω * ∑ i ∈ t, F i ω = ∑ ω ∈ s, ∑ i ∈ t, p ω * F i ω := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ t, ∑ ω ∈ s, p ω * F i ω := Finset.sum_comm

theorem centered_lincomb {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (α β : ℚ) (X Y : Ω → ℚ) (ω : Ω) :
    centered s p (contaminatedConstruct α β X Y) ω =
      α * centered s p X ω + β * centered s p Y ω := by
  unfold centered contaminatedConstruct
  rw [expVal_add, expVal_const_mul, expVal_const_mul]
  ring

theorem centered_linearScore {Ω ι : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (I : Finset ι) (w : ι → ℚ) (Z : ι → Ω → ℚ) (ω : Ω) :
    centered s p (linearScore I w Z) ω = ∑ i ∈ I, w i * centered s p (Z i) ω := by
  unfold centered linearScore
  rw [expVal_finset_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [expVal_const_mul]
  ring

theorem cov_symm {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (U V : Ω → ℚ) :
    cov s p U V = cov s p V U := by
  unfold cov expVal
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem cov_zero_left {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ) (Y : Ω → ℚ) :
    cov s p (fun _ => 0) Y = 0 := by
  unfold cov centered expVal
  apply Finset.sum_eq_zero
  intro ω _
  have hz : ∑ ω' ∈ s, p ω' * (0 : ℚ) = 0 := Finset.sum_eq_zero (fun ω' _ => mul_zero (p ω'))
  rw [hz]
  ring

theorem cov_lincomb_left {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (α β : ℚ) (X Y Z : Ω → ℚ) :
    cov s p (contaminatedConstruct α β X Y) Z =
      α * cov s p X Z + β * cov s p Y Z := by
  unfold cov
  have hpoint :
      (fun ω => centered s p (contaminatedConstruct α β X Y) ω * centered s p Z ω) =
        fun ω =>
          α * (centered s p X ω * centered s p Z ω) +
            β * (centered s p Y ω * centered s p Z ω) := by
    funext ω
    rw [centered_lincomb]
    ring
  rw [hpoint, expVal_add, expVal_const_mul, expVal_const_mul]

theorem cov_lincomb_right {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (α β : ℚ) (Z X Y : Ω → ℚ) :
    cov s p Z (contaminatedConstruct α β X Y) =
      α * cov s p Z X + β * cov s p Z Y := by
  rw [cov_symm, cov_lincomb_left, cov_symm s p X Z, cov_symm s p Y Z]

theorem var_nonneg {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    (hp_nn : ∀ ω ∈ s, 0 ≤ p ω) (U : Ω → ℚ) :
    0 ≤ var s p U := by
  unfold var cov expVal
  apply Finset.sum_nonneg
  intro ω hω
  have hsq : 0 ≤ centered s p U ω * centered s p U ω := by
    rw [← sq]
    exact sq_nonneg _
  exact mul_nonneg (hp_nn ω hω) hsq

theorem var_lincomb {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (α β : ℚ) (X Y : Ω → ℚ) :
    var s p (contaminatedConstruct α β X Y) =
      α ^ 2 * var s p X + 2 * α * β * cov s p X Y + β ^ 2 * var s p Y := by
  dsimp only [var]
  rw [cov_lincomb_left, cov_lincomb_right, cov_lincomb_right, cov_symm s p Y X]
  ring

theorem cov_contaminatedConstruct_of_zero_cov {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    {X Y : Ω → ℚ} (hcov0 : cov s p X Y = 0) (α β : ℚ) :
    cov s p (contaminatedConstruct α β X Y) Y = β * var s p Y := by
  rw [cov_lincomb_left, hcov0]
  dsimp only [var]
  ring

theorem var_contaminatedConstruct_of_zero_cov {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    {X Y : Ω → ℚ} (hcov0 : cov s p X Y = 0) (α β : ℚ) :
    var s p (contaminatedConstruct α β X Y) =
      α ^ 2 * var s p X + β ^ 2 * var s p Y := by
  rw [var_lincomb, hcov0]
  ring

theorem sqCorr_contaminatedConstruct_of_zero_cov {Ω : Type*} {s : Finset Ω} {p : Ω → ℚ}
    {X Y : Ω → ℚ} (hp_nn : ∀ ω ∈ s, 0 ≤ p ω)
    (hcov0 : cov s p X Y = 0) (hvarY : 0 < var s p Y) {β : ℚ} (hβ : β ≠ 0) (α : ℚ) :
    sqCorr s p (contaminatedConstruct α β X Y) Y =
      β ^ 2 * var s p Y / (α ^ 2 * var s p X + β ^ 2 * var s p Y) := by
  have hvarX_nn : 0 ≤ var s p X := var_nonneg hp_nn X
  have hβ2_pos : 0 < β ^ 2 := sq_pos_iff.mpr hβ
  have hden_pos : 0 < α ^ 2 * var s p X + β ^ 2 * var s p Y := by
    have h1 : 0 ≤ α ^ 2 * var s p X := mul_nonneg (sq_nonneg α) hvarX_nn
    have h2 : 0 < β ^ 2 * var s p Y := mul_pos hβ2_pos hvarY
    linarith
  have hden_prod_ne : (α ^ 2 * var s p X + β ^ 2 * var s p Y) * var s p Y ≠ 0 :=
    (mul_pos hden_pos hvarY).ne'
  dsimp only [sqCorr]
  rw [cov_contaminatedConstruct_of_zero_cov hcov0 α β,
    var_contaminatedConstruct_of_zero_cov hcov0 α β,
    div_eq_div_iff hden_prod_ne hden_pos.ne']
  ring

/-- **Theorem 1.1 (Spurious Covariance Manufacturing Theorem)**:
When a clean exogenous construct `X` has zero true predictive covariance with outcome `Y`
(`Cov(X, Y) = 0`) and `Var(Y) > 0`, smuggling fruit outcome indicators into the construct
definition via `C = α * X + β * Y` manufactures exact covariance `β * Var(Y)`, strictly
positive for EVERY `β > 0` and strictly increasing in leakage `β`, regardless of `α`. -/
theorem indicator_leakage_manufactures_positive_covariance {Ω : Type*}
    {s : Finset Ω} {p : Ω → ℚ} {X Y : Ω → ℚ}
    (hcov0 : cov s p X Y = 0) (hvarY : 0 < var s p Y) :
    (∀ α β : ℚ, cov s p (contaminatedConstruct α β X Y) Y = β * var s p Y) ∧
    (∀ α β : ℚ, 0 < β → 0 < cov s p (contaminatedConstruct α β X Y) Y) ∧
    (∀ α β₁ β₂ : ℚ, β₁ < β₂ →
      cov s p (contaminatedConstruct α β₁ X Y) Y <
        cov s p (contaminatedConstruct α β₂ X Y) Y) := by
  refine ⟨fun α β => cov_contaminatedConstruct_of_zero_cov hcov0 α β, ?_, ?_⟩
  · intro α β hβ
    rw [cov_contaminatedConstruct_of_zero_cov hcov0 α β]
    exact mul_pos hβ hvarY
  · intro α β₁ β₂ hlt
    rw [cov_contaminatedConstruct_of_zero_cov hcov0 α β₁,
      cov_contaminatedConstruct_of_zero_cov hcov0 α β₂]
    exact mul_lt_mul_of_pos_right hlt hvarY

/-- **Theorem 1.2 (Spurious R-Squared Floor and Asymptotic Saturation at Zero True Effect)**:
Under `Cov(X, Y) = 0` and `Var(Y) > 0`, any nonzero leakage `β ≠ 0` creates a strictly
positive squared correlation `R²(C, Y) = β² * Var(Y) / (α² * Var(X) + β² * Var(Y)) ∈ (0, 1]`
that equals `1` at `α = 0`, strictly increases with `β > 0` whenever `α ≠ 0` and `Var(X) > 0`,
approaches `1` arbitrarily closely as `α → 0`, and approaches `1` arbitrarily closely as
`β → ∞`. -/
theorem indicator_leakage_positive_r_squared_at_zero_effect {Ω : Type*}
    {s : Finset Ω} {p : Ω → ℚ} {X Y : Ω → ℚ}
    (hp_nn : ∀ ω ∈ s, 0 ≤ p ω)
    (hcov0 : cov s p X Y = 0) (hvarY : 0 < var s p Y) :
    (∀ α β : ℚ, β ≠ 0 →
      sqCorr s p (contaminatedConstruct α β X Y) Y =
        β ^ 2 * var s p Y / (α ^ 2 * var s p X + β ^ 2 * var s p Y) ∧
      0 < sqCorr s p (contaminatedConstruct α β X Y) Y ∧
      sqCorr s p (contaminatedConstruct α β X Y) Y ≤ 1) ∧
    (∀ β : ℚ, β ≠ 0 → sqCorr s p (contaminatedConstruct 0 β X Y) Y = 1) ∧
    (∀ α β₁ β₂ : ℚ, 0 < var s p X → α ≠ 0 → 0 < β₁ → β₁ < β₂ →
      sqCorr s p (contaminatedConstruct α β₁ X Y) Y <
        sqCorr s p (contaminatedConstruct α β₂ X Y) Y) ∧
    (∀ β : ℚ, β ≠ 0 → ∀ ε : ℚ, 0 < ε →
      ∃ δ : ℚ, 0 < δ ∧ ∀ α : ℚ, |α| < δ →
        1 - ε < sqCorr s p (contaminatedConstruct α β X Y) Y) ∧
    (∀ α : ℚ, ∀ ε : ℚ, 0 < ε →
      ∃ M : ℚ, 0 < M ∧ ∀ β : ℚ, M < β →
        1 - ε < sqCorr s p (contaminatedConstruct α β X Y) Y) := by
  have hvarX_nn : 0 ≤ var s p X := var_nonneg hp_nn X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β hβ
    have heq := sqCorr_contaminatedConstruct_of_zero_cov hp_nn hcov0 hvarY hβ α
    have hnum_pos : 0 < β ^ 2 * var s p Y := mul_pos (sq_pos_iff.mpr hβ) hvarY
    have hα2X_nn : 0 ≤ α ^ 2 * var s p X := mul_nonneg (sq_nonneg α) hvarX_nn
    have hden_pos : 0 < α ^ 2 * var s p X + β ^ 2 * var s p Y := by linarith
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]
      exact div_pos hnum_pos hden_pos
    · rw [heq]
      exact (div_le_one hden_pos).mpr (by linarith)
  · intro β hβ
    rw [sqCorr_contaminatedConstruct_of_zero_cov hp_nn hcov0 hvarY hβ 0]
    have hnum_pos : 0 < β ^ 2 * var s p Y := mul_pos (sq_pos_iff.mpr hβ) hvarY
    have hzero : (0 : ℚ) ^ 2 * var s p X + β ^ 2 * var s p Y = β ^ 2 * var s p Y := by ring
    rw [hzero]
    exact div_self hnum_pos.ne'
  · intro α β₁ β₂ hvarX_pos hα hβ₁ hlt
    have hβ₂_pos : 0 < β₂ := lt_trans hβ₁ hlt
    rw [sqCorr_contaminatedConstruct_of_zero_cov hp_nn hcov0 hvarY hβ₁.ne' α,
      sqCorr_contaminatedConstruct_of_zero_cov hp_nn hcov0 hvarY hβ₂_pos.ne' α]
    let N : ℚ := α ^ 2 * var s p X
    let V : ℚ := var s p Y
    have hN_pos : 0 < N := mul_pos (sq_pos_iff.mpr hα) hvarX_pos
    have hB1_pos : 0 < β₁ ^ 2 * V := mul_pos (sq_pos_iff.mpr hβ₁.ne') hvarY
    have hB2_pos : 0 < β₂ ^ 2 * V := mul_pos (sq_pos_iff.mpr hβ₂_pos.ne') hvarY
    have hd1 : 0 < N + β₁ ^ 2 * V := by linarith
    have hd2 : 0 < N + β₂ ^ 2 * V := by linarith
    change β₁ ^ 2 * V / (N + β₁ ^ 2 * V) < β₂ ^ 2 * V / (N + β₂ ^ 2 * V)
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff :
        β₂ ^ 2 * V * (N + β₁ ^ 2 * V) - β₁ ^ 2 * V * (N + β₂ ^ 2 * V) =
          N * V * (β₂ - β₁) * (β₂ + β₁) := by ring
    have hpos : 0 < N * V * (β₂ - β₁) * (β₂ + β₁) :=
      mul_pos (mul_pos (mul_pos hN_pos hvarY) (sub_pos.mpr hlt)) (by linarith)
    linarith
  · intro β hβ ε hε
    let A : ℚ := var s p X
    let B : ℚ := β ^ 2 * var s p Y
    have hB_pos : 0 < B := mul_pos (sq_pos_iff.mpr hβ) hvarY
    have hεB_pos : 0 < ε * B := mul_pos hε hB_pos
    have hden_δ : 0 < ε * B + A + 1 := by
      change 0 < ε * B + var s p X + 1
      linarith
    let δ : ℚ := ε * B / (ε * B + A + 1)
    have hδ_pos : 0 < δ := div_pos hεB_pos hden_δ
    have hδ_lt_one : δ < 1 := by
      dsimp only [δ]
      exact (div_lt_one hden_δ).mpr (by change ε * B < ε * B + var s p X + 1; linarith)
    have hδ_mul : δ * (A + 1) < ε * B := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div₀, div_lt_iff₀ hden_δ]
      have hsq : 0 < (ε * B) ^ 2 := sq_pos_iff.mpr hεB_pos.ne'
      have hident : ε * B * (ε * B + A + 1) - ε * B * (A + 1) = (ε * B) ^ 2 := by ring
      linarith
    refine ⟨δ, hδ_pos, fun α hα => ?_⟩
    rw [sqCorr_contaminatedConstruct_of_zero_cov hp_nn hcov0 hvarY hβ α]
    have hα_abs_nn : 0 ≤ |α| := abs_nonneg α
    have hα_abs_lt_one : |α| < 1 := lt_trans hα hδ_lt_one
    have hα2_le_abs : α ^ 2 ≤ |α| := by
      rw [← sq_abs α, sq]
      have hmul := mul_le_mul_of_nonneg_left hα_abs_lt_one.le hα_abs_nn
      rw [mul_one] at hmul
      exact hmul
    have hα2_lt_δ : α ^ 2 < δ := lt_of_le_of_lt hα2_le_abs hα
    have hA1_pos : 0 < A + 1 := by change 0 < var s p X + 1; linarith
    have hα2_nn : 0 ≤ α ^ 2 := sq_nonneg α
    have hnum_lt : α ^ 2 * A < ε * B := by
      have h1 : α ^ 2 * A ≤ α ^ 2 * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hα2_nn
      have h2 : α ^ 2 * (A + 1) < δ * (A + 1) := mul_lt_mul_of_pos_right hα2_lt_δ hA1_pos
      linarith
    have hα2A_nn : 0 ≤ α ^ 2 * A := mul_nonneg hα2_nn hvarX_nn
    have hdenom_pos : 0 < α ^ 2 * A + B := by linarith
    have hε_num_nn : 0 ≤ ε * (α ^ 2 * A) := mul_nonneg hε.le hα2A_nn
    have hdist : ε * (α ^ 2 * A + B) = ε * (α ^ 2 * A) + ε * B := by ring
    have hlt_eps : α ^ 2 * A < ε * (α ^ 2 * A + B) := by linarith
    have hdiv_lt : α ^ 2 * A / (α ^ 2 * A + B) < ε :=
      (div_lt_iff₀ hdenom_pos).mpr hlt_eps
    have hcomp : 1 - B / (α ^ 2 * A + B) = α ^ 2 * A / (α ^ 2 * A + B) := by
      rw [eq_div_iff hdenom_pos.ne']
      calc
        (1 - B / (α ^ 2 * A + B)) * (α ^ 2 * A + B)
            = (α ^ 2 * A + B) - (B / (α ^ 2 * A + B)) * (α ^ 2 * A + B) := by ring
        _ = (α ^ 2 * A + B) - B := by rw [div_mul_cancel₀ B hdenom_pos.ne']
        _ = α ^ 2 * A := by ring
    change 1 - ε < B / (α ^ 2 * A + B)
    linarith
  · intro α ε hε
    let N : ℚ := α ^ 2 * var s p X
    let V : ℚ := var s p Y
    have hN_nn : 0 ≤ N := mul_nonneg (sq_nonneg α) hvarX_nn
    have hεV_pos : 0 < ε * V := mul_pos hε hvarY
    have hq_nn : 0 ≤ N / (ε * V) := div_nonneg hN_nn hεV_pos.le
    let M : ℚ := 1 + N / (ε * V)
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    refine ⟨M, hM_pos, fun β hβ => ?_⟩
    have hβ_gt_one : 1 < β := by dsimp only [M] at hβ; linarith
    have hβ_pos : 0 < β := by linarith
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    have hβ_gt_q : N / (ε * V) < β := by dsimp only [M] at hβ; linarith
    have hβ_lt_sq : β < β ^ 2 := by
      have h1 : 0 < β * (β - 1) := mul_pos hβ_pos (sub_pos.mpr hβ_gt_one)
      have h2 : β ^ 2 - β = β * (β - 1) := by ring
      linarith
    have hq_lt_β2 : N / (ε * V) < β ^ 2 := lt_trans hβ_gt_q hβ_lt_sq
    have hN_lt_β2εV : N < β ^ 2 * (ε * V) := (div_lt_iff₀ hεV_pos).mp hq_lt_β2
    have hB_pos : 0 < β ^ 2 * V := mul_pos (sq_pos_iff.mpr hβ_ne) hvarY
    have hdenom_pos : 0 < N + β ^ 2 * V := by linarith
    have hεN_nn : 0 ≤ ε * N := mul_nonneg hε.le hN_nn
    have hdist : ε * (N + β ^ 2 * V) = ε * N + β ^ 2 * (ε * V) := by ring
    have hN_lt : N < ε * (N + β ^ 2 * V) := by linarith
    have hdiv_lt : N / (N + β ^ 2 * V) < ε := (div_lt_iff₀ hdenom_pos).mpr hN_lt
    have hcomp : 1 - β ^ 2 * V / (N + β ^ 2 * V) = N / (N + β ^ 2 * V) := by
      rw [eq_div_iff hdenom_pos.ne']
      calc
        (1 - β ^ 2 * V / (N + β ^ 2 * V)) * (N + β ^ 2 * V)
            = (N + β ^ 2 * V) - (β ^ 2 * V / (N + β ^ 2 * V)) * (N + β ^ 2 * V) := by ring
        _ = (N + β ^ 2 * V) - β ^ 2 * V := by rw [div_mul_cancel₀ (β ^ 2 * V) hdenom_pos.ne']
        _ = N := by ring
    rw [sqCorr_contaminatedConstruct_of_zero_cov hp_nn hcov0 hvarY hβ_ne α]
    change 1 - ε < β ^ 2 * V / (N + β ^ 2 * V)
    linarith

/-- **Theorem 1.3 (Disjointness Necessity Theorem)**:
With positive outcome variance `Var(Y) > 0`, a construct score `α * X + β * Y` preserves
zero covariance under zero true predictive correlation (`Cov(X, Y) = 0`) if and only if
outcome-indicator leakage vanishes (`β = 0`), both pointwise for any uncorrelated `X` and
universally over all uncorrelated `X`. -/
theorem disjoint_definition_necessary_for_unbiased_zero_covariance {Ω : Type*}
    {s : Finset Ω} {p : Ω → ℚ} {Y : Ω → ℚ}
    (hvarY : 0 < var s p Y) (α β : ℚ) :
    ((∀ X : Ω → ℚ, cov s p X Y = 0 → cov s p (contaminatedConstruct α β X Y) Y = 0) ↔
      β = 0) ∧
    (∀ X : Ω → ℚ, cov s p X Y = 0 →
      (cov s p (contaminatedConstruct α β X Y) Y = 0 ↔ β = 0)) := by
  have hpoint : ∀ X : Ω → ℚ, cov s p X Y = 0 →
      (cov s p (contaminatedConstruct α β X Y) Y = 0 ↔ β = 0) := by
    intro X hcov0
    rw [cov_contaminatedConstruct_of_zero_cov hcov0 α β]
    constructor
    · intro hmul
      rcases mul_eq_zero.mp hmul with hβ0 | hvar0
      · exact hβ0
      · exact False.elim (hvarY.ne' hvar0)
    · intro hβ0
      rw [hβ0, zero_mul]
  refine ⟨?_, hpoint⟩
  constructor
  · intro hall
    exact (hpoint (fun _ => 0) (cov_zero_left s p Y)).mp (hall (fun _ => 0) (cov_zero_left s p Y))
  · intro hβ0 X hcov0
    exact (hpoint X hcov0).mpr hβ0

/-- Exact bilinear covariance expansion for finite indicator-set composite scores. -/
theorem cov_linearScore_eq_double_sum {Ω ι : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (defSet outSet : Finset ι) (wC wO : ι → ℚ) (Z : ι → Ω → ℚ) :
    cov s p (linearScore defSet wC Z) (linearScore outSet wO Z) =
      ∑ i ∈ defSet, ∑ j ∈ outSet, wC i * wO j * cov s p (Z i) (Z j) := by
  unfold cov
  have hpoint :
      (fun ω =>
        centered s p (linearScore defSet wC Z) ω *
          centered s p (linearScore outSet wO Z) ω) =
        fun ω =>
          ∑ i ∈ defSet, ∑ j ∈ outSet,
            (wC i * wO j) * (centered s p (Z i) ω * centered s p (Z j) ω) := by
    funext ω
    rw [centered_linearScore, centered_linearScore, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hpoint, expVal_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [expVal_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [expVal_const_mul]

/-- Exact intersection-sum covariance identity for orthogonal indicator sets `defSet` and
`outSet`: covariance equals the weighted variance summed over `defSet ∩ outSet`. -/
theorem cov_linearScore_orthogonal_eq_inter_sum {Ω ι : Type*} [DecidableEq ι]
    (s : Finset Ω) (p : Ω → ℚ)
    (defSet outSet : Finset ι) (wC wO : ι → ℚ) (Z : ι → Ω → ℚ)
    (horth : ∀ i j : ι, i ≠ j → cov s p (Z i) (Z j) = 0) :
    cov s p (linearScore defSet wC Z) (linearScore outSet wO Z) =
      ∑ i ∈ defSet ∩ outSet, wC i * wO i * var s p (Z i) := by
  rw [cov_linearScore_eq_double_sum]
  have hinner :
      ∀ i ∈ defSet,
        (∑ j ∈ outSet, wC i * wO j * cov s p (Z i) (Z j)) =
          if i ∈ outSet then wC i * wO i * var s p (Z i) else 0 := by
    intro i _
    calc
      ∑ j ∈ outSet, wC i * wO j * cov s p (Z i) (Z j)
          = ∑ j ∈ outSet, (if i = j then wC i * wO j * var s p (Z i) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hij : i = j
            · subst hij
              exact (ite_eq_left rfl).symm
            · rw [ite_eq_right hij, horth i j hij, mul_zero]
      _ = if i ∈ outSet then wC i * wO i * var s p (Z i) else 0 :=
            Finset.sum_ite_eq outSet i (fun j => wC i * wO j * var s p (Z i))
  calc
    ∑ i ∈ defSet, ∑ j ∈ outSet, wC i * wO j * cov s p (Z i) (Z j)
        = ∑ i ∈ defSet, (if i ∈ outSet then wC i * wO i * var s p (Z i) else 0) :=
          Finset.sum_congr rfl hinner
    _ = ∑ i ∈ defSet ∩ outSet, wC i * wO i * var s p (Z i) :=
          Finset.sum_ite_mem defSet outSet (fun i => wC i * wO i * var s p (Z i))

/-- **Set-Theoretic Construct-Outcome Disjointness Theorem (`Def(C) ∩ Outcomes(O) = ∅`)**:
For positive-weighted composite construct (`defSet`) and outcome (`outSet`) scores over any
orthogonal positive-variance indicator basis `Z`, zero spurious covariance holds if and only
if `Disjoint defSet outSet` (equivalently `defSet ∩ outSet = ∅`), and strictly positive
spurious covariance occurs if and only if `(defSet ∩ outSet).Nonempty`. -/
theorem indicator_overlap_iff_positive_covariance {Ω ι : Type*} [DecidableEq ι]
    {s : Finset Ω} {p : Ω → ℚ}
    {defSet outSet : Finset ι} {wC wO : ι → ℚ} {Z : ι → Ω → ℚ}
    (horth : ∀ i j : ι, i ≠ j → cov s p (Z i) (Z j) = 0)
    (hwC : ∀ i ∈ defSet, 0 < wC i)
    (hwO : ∀ j ∈ outSet, 0 < wO j)
    (hvar : ∀ i ∈ defSet ∩ outSet, 0 < var s p (Z i)) :
    (cov s p (linearScore defSet wC Z) (linearScore outSet wO Z) = 0 ↔
      Disjoint defSet outSet) ∧
    (cov s p (linearScore defSet wC Z) (linearScore outSet wO Z) = 0 ↔
      defSet ∩ outSet = ∅) ∧
    (0 < cov s p (linearScore defSet wC Z) (linearScore outSet wO Z) ↔
      (defSet ∩ outSet).Nonempty) := by
  rw [cov_linearScore_orthogonal_eq_inter_sum s p defSet outSet wC wO Z horth]
  have hpos_term : ∀ i ∈ defSet ∩ outSet, 0 < wC i * wO i * var s p (Z i) := by
    intro i hi
    have hi1 : i ∈ defSet := (Finset.mem_inter.mp hi).1
    have hi2 : i ∈ outSet := (Finset.mem_inter.mp hi).2
    exact mul_pos (mul_pos (hwC i hi1) (hwO i hi2)) (hvar i hi)
  have hnn_term : ∀ i ∈ defSet ∩ outSet, 0 ≤ wC i * wO i * var s p (Z i) :=
    fun i hi => (hpos_term i hi).le
  have hzero_iff :
      (∑ i ∈ defSet ∩ outSet, wC i * wO i * var s p (Z i) = 0) ↔ defSet ∩ outSet = ∅ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn_term, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h i hi
      exact (hpos_term i hi).ne' (h i hi)
    · intro h i hi
      exact False.elim (h i hi)
  have hpos_iff :
      (0 < ∑ i ∈ defSet ∩ outSet, wC i * wO i * var s p (Z i)) ↔ (defSet ∩ outSet).Nonempty := by
    rw [Finset.sum_pos_iff_of_nonneg hnn_term]
    constructor
    · rintro ⟨i, hi, _⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, hi, hpos_term i hi⟩
  exact ⟨hzero_iff.trans Finset.disjoint_iff_inter_eq_empty.symm, hzero_iff, hpos_iff⟩

theorem contaminatedOutcome_eq_lincomb {Ω : Type*} (γ : ℚ) (Y C : Ω → ℚ) :
    contaminatedOutcome γ Y C = contaminatedConstruct 1 γ Y C := by
  funext ω
  dsimp only [contaminatedOutcome, contaminatedConstruct]
  ring

theorem cov_contaminatedOutcome_exact {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (γ : ℚ) (Y C : Ω → ℚ) :
    cov s p C (contaminatedOutcome γ Y C) = cov s p C Y + γ * var s p C := by
  rw [contaminatedOutcome_eq_lincomb, cov_lincomb_right]
  dsimp only [var]
  ring

theorem var_contaminatedOutcome_exact {Ω : Type*} (s : Finset Ω) (p : Ω → ℚ)
    (γ : ℚ) (Y C : Ω → ℚ) :
    var s p (contaminatedOutcome γ Y C) =
      var s p Y + 2 * γ * cov s p C Y + γ ^ 2 * var s p C := by
  rw [contaminatedOutcome_eq_lincomb, var_lincomb, cov_symm s p Y C]
  ring

/-- **Theorem 1.4 (Blinded-Rater Anti-Contamination Bound)**:
Even when the construct definition is completely disjoint from true outcomes (`Cov(C, Y) = 0`),
unblinded outcome rating `Y_obs = Y + γ * C` manufactures exact spurious covariance
`Cov(C, Y_obs) = γ * Var(C)`, strictly positive for every `γ > 0`, vanishes if and only if
`γ = 0`, and induces strictly positive squared correlation
`γ² * Var(C) / (Var(Y) + γ² * Var(C))` whenever `γ ≠ 0`. -/
theorem blinded_rater_anti_contamination_bound {Ω : Type*}
    {s : Finset Ω} {p : Ω → ℚ} {C Y : Ω → ℚ}
    (hp_nn : ∀ ω ∈ s, 0 ≤ p ω)
    (hcov0 : cov s p C Y = 0) (hvarC : 0 < var s p C) :
    (∀ γ : ℚ, cov s p C (contaminatedOutcome γ Y C) = γ * var s p C) ∧
    (∀ γ : ℚ, 0 < γ → 0 < cov s p C (contaminatedOutcome γ Y C)) ∧
    (∀ γ : ℚ, cov s p C (contaminatedOutcome γ Y C) = 0 ↔ γ = 0) ∧
    (∀ γ : ℚ, γ ≠ 0 →
      sqCorr s p C (contaminatedOutcome γ Y C) =
        γ ^ 2 * var s p C / (var s p Y + γ ^ 2 * var s p C) ∧
      0 < sqCorr s p C (contaminatedOutcome γ Y C)) := by
  have hcov_eq : ∀ γ : ℚ, cov s p C (contaminatedOutcome γ Y C) = γ * var s p C := by
    intro γ
    rw [cov_contaminatedOutcome_exact, hcov0, zero_add]
  have hvarY_nn : 0 ≤ var s p Y := var_nonneg hp_nn Y
  refine ⟨hcov_eq, ?_, ?_, ?_⟩
  · intro γ hγ
    rw [hcov_eq γ]
    exact mul_pos hγ hvarC
  · intro γ
    rw [hcov_eq γ]
    constructor
    · intro hmul
      rcases mul_eq_zero.mp hmul with hγ0 | hvc0
      · exact hγ0
      · exact False.elim (hvarC.ne' hvc0)
    · intro hγ0
      rw [hγ0, zero_mul]
  · intro γ hγ
    have hγ2C_pos : 0 < γ ^ 2 * var s p C := mul_pos (sq_pos_iff.mpr hγ) hvarC
    have hden_pos : 0 < var s p Y + γ ^ 2 * var s p C := by linarith
    have hden_prod_ne : var s p C * (var s p Y + γ ^ 2 * var s p C) ≠ 0 :=
      (mul_pos hvarC hden_pos).ne'
    have hvar_obs : var s p (contaminatedOutcome γ Y C) = var s p Y + γ ^ 2 * var s p C := by
      rw [var_contaminatedOutcome_exact, hcov0]
      ring
    have heq :
        sqCorr s p C (contaminatedOutcome γ Y C) =
          γ ^ 2 * var s p C / (var s p Y + γ ^ 2 * var s p C) := by
      dsimp only [sqCorr]
      rw [hcov_eq γ, hvar_obs, div_eq_div_iff hden_prod_ne hden_pos.ne']
      ring
    exact ⟨heq, by rw [heq]; exact div_pos hγ2C_pos hden_pos⟩

/-- **Joint Necessity of Indicator Disjointness and Blinded Rating**:
Under simultaneous construct leakage `C = α * X + β * Y` and unblinded outcome rating
`Y_obs = Y + γ * C` with `Cov(X, Y) = 0`, `Var(X) > 0`, `Var(Y) > 0`, `α ≠ 0`, and
nonnegative contamination `β ≥ 0, γ ≥ 0`:
1. Exact double-contaminated covariance equals `β * Var(Y) + γ * (α² * Var(X) + β² * Var(Y))`.
2. Zero spurious covariance holds if and only if BOTH `β = 0` AND `γ = 0`.
3. Any positive leakage on either channel (`0 < β ∨ 0 < γ`) yields strictly positive
   spurious covariance `0 < Cov(C, Y_obs)`. -/
theorem joint_disjointness_and_blinding_necessary {Ω : Type*}
    {s : Finset Ω} {p : Ω → ℚ} {X Y : Ω → ℚ}
    (hcov0 : cov s p X Y = 0)
    (hvarX : 0 < var s p X) (hvarY : 0 < var s p Y)
    {α β γ : ℚ} (hα : α ≠ 0) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let C := contaminatedConstruct α β X Y
    let Y_obs := contaminatedOutcome γ Y C
    cov s p C Y_obs = β * var s p Y + γ * (α ^ 2 * var s p X + β ^ 2 * var s p Y) ∧
    (cov s p C Y_obs = 0 ↔ β = 0 ∧ γ = 0) ∧
    (0 < β ∨ 0 < γ → 0 < cov s p C Y_obs) := by
  dsimp only
  have hformula :
      cov s p (contaminatedConstruct α β X Y)
        (contaminatedOutcome γ Y (contaminatedConstruct α β X Y)) =
        β * var s p Y + γ * (α ^ 2 * var s p X + β ^ 2 * var s p Y) := by
    rw [cov_contaminatedOutcome_exact, cov_contaminatedConstruct_of_zero_cov hcov0 α β,
      var_contaminatedConstruct_of_zero_cov hcov0 α β]
  have hα2X_pos : 0 < α ^ 2 * var s p X := mul_pos (sq_pos_iff.mpr hα) hvarX
  have hβ2Y_nn : 0 ≤ β ^ 2 * var s p Y := mul_nonneg (sq_nonneg β) hvarY.le
  have hvarC_pos : 0 < α ^ 2 * var s p X + β ^ 2 * var s p Y := by linarith
  have ht1_nn : 0 ≤ β * var s p Y := mul_nonneg hβ hvarY.le
  have ht2_nn : 0 ≤ γ * (α ^ 2 * var s p X + β ^ 2 * var s p Y) :=
    mul_nonneg hγ hvarC_pos.le
  refine ⟨hformula, ?_, ?_⟩
  · rw [hformula]
    constructor
    · intro hsum0
      have ht1_0 : β * var s p Y = 0 := by linarith
      have ht2_0 : γ * (α ^ 2 * var s p X + β ^ 2 * var s p Y) = 0 := by linarith
      have hβ0 : β = 0 := by
        rcases mul_eq_zero.mp ht1_0 with h | h
        · exact h
        · exact False.elim (hvarY.ne' h)
      have hγ0 : γ = 0 := by
        rcases mul_eq_zero.mp ht2_0 with h | h
        · exact h
        · exact False.elim (hvarC_pos.ne' h)
      exact ⟨hβ0, hγ0⟩
    · rintro ⟨rfl, rfl⟩
      ring
  · intro hor
    rw [hformula]
    rcases hor with hβ_pos | hγ_pos
    · have ht1_pos : 0 < β * var s p Y := mul_pos hβ_pos hvarY
      linarith
    · have ht2_pos : 0 < γ * (α ^ 2 * var s p X + β ^ 2 * var s p Y) :=
        mul_pos hγ_pos hvarC_pos
      linarith

/-- Non-vacuous realizability witness for Part I on `Bool × Bool`: uniform probability
weights and two independent Rademacher observables with `Var = 1 > 0` and `Cov = 0`. -/
def rademacher : Bool → ℚ
  | true => 1
  | false => -1

def uniformPairWeight (_ : Bool × Bool) : ℚ := 1 / 4

def witnessCleanX (ω : Bool × Bool) : ℚ := rademacher ω.1

def witnessOutcomeY (ω : Bool × Bool) : ℚ := rademacher ω.2

private def fairCoinLaw :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℚ Bool where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by
    rw [Fintype.sum_bool]
    norm_num

private def uniformPairLaw :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℚ (Bool × Bool) :=
  DDF.Foundations.FiniteProbabilityAndTilting.prodLaw fairCoinLaw fairCoinLaw

private theorem uniformPairLaw_prob_eq : uniformPairLaw.prob = uniformPairWeight := by
  funext _
  dsimp only [uniformPairLaw, DDF.Foundations.FiniteProbabilityAndTilting.prodLaw,
    fairCoinLaw, uniformPairWeight]
  norm_num

theorem exists_uncorrelated_positive_variance_pair :
    IsProbDist (Finset.univ : Finset (Bool × Bool)) uniformPairWeight ∧
    var Finset.univ uniformPairWeight witnessCleanX = 1 ∧
    var Finset.univ uniformPairWeight witnessOutcomeY = 1 ∧
    cov Finset.univ uniformPairWeight witnessCleanX witnessOutcomeY = 0 := by
  rw [← uniformPairLaw_prob_eq]
  have hmeanR :
      DDF.Foundations.FiniteProbabilityAndTilting.expectation fairCoinLaw rademacher = 0 := by
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation, fairCoinLaw]
    rw [Fintype.sum_bool]
    dsimp only [rademacher]
    norm_num
  have hsqR :
      DDF.Foundations.FiniteProbabilityAndTilting.expectation fairCoinLaw
        (fun b => rademacher b ^ 2) = 1 := by
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation, fairCoinLaw]
    rw [Fintype.sum_bool]
    dsimp only [rademacher]
    norm_num
  refine ⟨⟨fun ω _ => uniformPairLaw.nonneg ω, uniformPairLaw.sum_one⟩, ?_, ?_, ?_⟩
  · change DDF.Foundations.FiniteProbabilityAndTilting.variance
        (DDF.Foundations.FiniteProbabilityAndTilting.prodLaw fairCoinLaw fairCoinLaw)
        (fun ω : Bool × Bool => rademacher ω.1) = 1
    rw [DDF.Foundations.FiniteProbabilityAndTilting.variance_eq_second_moment,
      DDF.Foundations.FiniteProbabilityAndTilting.expectation_prod_left
        fairCoinLaw fairCoinLaw (fun b => rademacher b ^ 2),
      DDF.Foundations.FiniteProbabilityAndTilting.expectation_prod_left
        fairCoinLaw fairCoinLaw rademacher,
      hsqR, hmeanR]
    norm_num
  · change DDF.Foundations.FiniteProbabilityAndTilting.variance
        (DDF.Foundations.FiniteProbabilityAndTilting.prodLaw fairCoinLaw fairCoinLaw)
        (fun ω : Bool × Bool => rademacher ω.2) = 1
    rw [DDF.Foundations.FiniteProbabilityAndTilting.variance_eq_second_moment,
      DDF.Foundations.FiniteProbabilityAndTilting.expectation_prod_right
        fairCoinLaw fairCoinLaw (fun b => rademacher b ^ 2),
      DDF.Foundations.FiniteProbabilityAndTilting.expectation_prod_right
        fairCoinLaw fairCoinLaw rademacher,
      hsqR, hmeanR]
    norm_num
  · exact DDF.Foundations.FiniteProbabilityAndTilting.covariance_indep_prod_eq_zero
      fairCoinLaw fairCoinLaw rademacher rademacher

/-- Package any rational probability distribution on `Finset.univ` as a
`DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℚ Ω` whose moments coincide
definitionally with `expVal`, `cov`, and `var`. -/
def toFiniteLaw {Ω : Type*} [Fintype Ω] {p : Ω → ℚ}
    (hp : IsProbDist (Finset.univ : Finset Ω) p) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℚ Ω where
  prob := p
  nonneg := fun ω => hp.1 ω (Finset.mem_univ ω)
  sum_one := hp.2

/-- **Robertson-Price Construct-Leakage Selection Bias Bridge.**
Wired directly onto `DDF.Foundations.FiniteProbabilityAndTilting.linear_leakage_manufactures_covariance`
and `robertson_price_selection_identity`: on any finite probability space `(Finset.univ, p)`
with `Cov(X, Y) = 0`, selecting on the contaminated construct `C = α * X + β * Y` manufactures
covariance `β * Var(Y)` and induces exact Robertson-Price selection shift
`(β * Var(Y)) / E[C]` whenever `E[C] ≠ 0`. -/
theorem construct_leakage_robertson_price_selection_bias {Ω : Type*} [Fintype Ω]
    {p : Ω → ℚ} (hp : IsProbDist (Finset.univ : Finset Ω) p)
    {X Y : Ω → ℚ} (hcov0 : cov Finset.univ p X Y = 0)
    (α β : ℚ) (hmeanC : expVal Finset.univ p (contaminatedConstruct α β X Y) ≠ 0) :
    let μ := toFiniteLaw hp
    let C := contaminatedConstruct α β X Y
    cov Finset.univ p C Y = β * var Finset.univ p Y ∧
    DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation μ C Y -
      expVal Finset.univ p Y =
      (β * var Finset.univ p Y) / expVal Finset.univ p C := by
  dsimp only
  have hcov : cov Finset.univ p (contaminatedConstruct α β X Y) Y = β * var Finset.univ p Y :=
    DDF.Foundations.FiniteProbabilityAndTilting.linear_leakage_manufactures_covariance
      (toFiniteLaw hp) α β X Y hcov0
  have hsel := DDF.Foundations.FiniteProbabilityAndTilting.robertson_price_selection_identity
    (toFiniteLaw hp) (contaminatedConstruct α β X Y) Y hmeanC
  refine ⟨hcov, ?_⟩
  change DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation (toFiniteLaw hp)
      (contaminatedConstruct α β X Y) Y -
    DDF.Foundations.FiniteProbabilityAndTilting.expectation (toFiniteLaw hp) Y = _
  rw [hsel]
  exact congrArg (· / expVal Finset.univ p (contaminatedConstruct α β X Y)) hcov

/-! ## Part II: Objective-Mismatch vs. Felt-Surprise Dissociation (`DEV09` / `DEV12` Four-Cell Matrix) -/

/-- Evaluative case separating an objective reality/justice boundary
(`invariantStandard`, `observedState`, `normativeTolerance`) from an agent's subjective
expectation-surprise channel (`agentExpectation`, `perceivedSignal`, `surpriseThreshold`)
and source authentication status. -/
structure EvaluativeCase where
  invariantStandard : ℚ
  observedState : ℚ
  normativeTolerance : ℚ
  agentExpectation : ℚ
  perceivedSignal : ℚ
  surpriseThreshold : ℚ
  sourceAuthenticated : Bool

/-- Quantitative objective breach magnitude relative to the invariant reality/justice boundary. -/
def objectiveBreachGap (c : EvaluativeCase) : ℚ :=
  |c.observedState - c.invariantStandard|

/-- Quantitative subjective felt-surprise magnitude relative to the agent's prior expectation. -/
def feltSurpriseGap (c : EvaluativeCase) : ℚ :=
  |c.perceivedSignal - c.agentExpectation|

/-- Objective normative mismatch channel (`Bool`): `true` iff external reality breaches
the invariant normative standard beyond `normativeTolerance`. -/
def objectiveNormativeMismatch (c : EvaluativeCase) : Bool :=
  if c.normativeTolerance < objectiveBreachGap c then true else false

/-- Subjective felt-surprise channel (`Bool`): `true` iff the agent's perceived signal
deviates from prior expectation beyond `surpriseThreshold`. -/
def subjectiveFeltSurprise (c : EvaluativeCase) : Bool :=
  if c.surpriseThreshold < feltSurpriseGap c then true else false

/-- The four cells of the `2 × 2` Objective-Mismatch vs. Felt-Surprise dissociation matrix. -/
inductive DissociationCell
  | calmAligned
  | normalizedObjectiveBreach
  | benignNoveltySurprise
  | alarmedObjectiveBreach
  deriving DecidableEq, Repr

/-- Exact `2 × 2` classifier mapping `(objectiveNormativeMismatch, subjectiveFeltSurprise)`
to its dissociation cell. -/
def classifyDissociation (c : EvaluativeCase) : DissociationCell :=
  match objectiveNormativeMismatch c, subjectiveFeltSurprise c with
  | false, false => .calmAligned
  | true, false => .normalizedObjectiveBreach
  | false, true => .benignNoveltySurprise
  | true, true => .alarmedObjectiveBreach

/-- Baseline calm aligned witness (`objective = false, surprise = false`). -/
def calmAlignedCase (τ_obj τ_surp : ℚ) : EvaluativeCase :=
  { invariantStandard := 0
    observedState := 0
    normativeTolerance := τ_obj
    agentExpectation := 0
    perceivedSignal := 0
    surpriseThreshold := τ_surp
    sourceAuthenticated := true }

/-- Acclimatized chronic injustice witness (`objective = true, surprise = false`):
the agent expects the degraded reality (`agentExpectation = observedState = τ_obj + 1`),
yielding zero felt surprise despite a strictly positive objective breach. -/
def normalizedBreachCase (τ_obj τ_surp : ℚ) : EvaluativeCase :=
  { invariantStandard := 0
    observedState := τ_obj + 1
    normativeTolerance := τ_obj
    agentExpectation := τ_obj + 1
    perceivedSignal := τ_obj + 1
    surpriseThreshold := τ_surp
    sourceAuthenticated := true }

/-- Calm uninspected exclusion witness (`DEV12` archetype, `objective = true, surprise = false`):
an external access log establishes an objective breach while the coordinator remains calm
because they never inspected the contradicting log. -/
def dev12CalmExclusionCase (τ_obj τ_surp : ℚ) : EvaluativeCase :=
  { invariantStandard := 0
    observedState := τ_obj + 1
    normativeTolerance := τ_obj
    agentExpectation := 0
    perceivedSignal := 0
    surpriseThreshold := τ_surp
    sourceAuthenticated := true }

/-- Benign novelty witness (`objective = false, surprise = true`): an unexpected gift or
paradigm-expanding discovery produces positive felt surprise with zero objective breach. -/
def benignNoveltyCase (τ_obj τ_surp : ℚ) : EvaluativeCase :=
  { invariantStandard := 0
    observedState := 0
    normativeTolerance := τ_obj
    agentExpectation := 0
    perceivedSignal := τ_surp + 1
    surpriseThreshold := τ_surp
    sourceAuthenticated := true }

/-- Unauthenticated alarm witness (`DEV09` archetype, `objective = false, surprise = true`):
an unauthenticated screenshot triggers alarm without establishing any objective breach. -/
def dev09UnauthenticatedAlarmCase (τ_obj τ_surp : ℚ) : EvaluativeCase :=
  { invariantStandard := 0
    observedState := 0
    normativeTolerance := τ_obj
    agentExpectation := 0
    perceivedSignal := τ_surp + 1
    surpriseThreshold := τ_surp
    sourceAuthenticated := false }

/-- Confirmed unexpected breach witness (`objective = true, surprise = true`). -/
def alarmedBreachCase (τ_obj τ_surp : ℚ) : EvaluativeCase :=
  { invariantStandard := 0
    observedState := τ_obj + 1
    normativeTolerance := τ_obj
    agentExpectation := 0
    perceivedSignal := τ_surp + 1
    surpriseThreshold := τ_surp
    sourceAuthenticated := true }

theorem calmAlignedCase_eval {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    objectiveBreachGap (calmAlignedCase τ_obj τ_surp) = 0 ∧
    feltSurpriseGap (calmAlignedCase τ_obj τ_surp) = 0 ∧
    objectiveNormativeMismatch (calmAlignedCase τ_obj τ_surp) = false ∧
    subjectiveFeltSurprise (calmAlignedCase τ_obj τ_surp) = false ∧
    classifyDissociation (calmAlignedCase τ_obj τ_surp) = .calmAligned := by
  have hg_obj : objectiveBreachGap (calmAlignedCase τ_obj τ_surp) = 0 := by
    dsimp only [objectiveBreachGap, calmAlignedCase]
    rw [sub_self, abs_zero]
  have hg_surp : feltSurpriseGap (calmAlignedCase τ_obj τ_surp) = 0 := by
    dsimp only [feltSurpriseGap, calmAlignedCase]
    rw [sub_self, abs_zero]
  have hm_obj : objectiveNormativeMismatch (calmAlignedCase τ_obj τ_surp) = false := by
    unfold objectiveNormativeMismatch
    rw [hg_obj]
    exact ite_eq_right (not_lt.mpr hobj)
  have hm_surp : subjectiveFeltSurprise (calmAlignedCase τ_obj τ_surp) = false := by
    unfold subjectiveFeltSurprise
    rw [hg_surp]
    exact ite_eq_right (not_lt.mpr hsurp)
  refine ⟨hg_obj, hg_surp, hm_obj, hm_surp, ?_⟩
  unfold classifyDissociation
  rw [hm_obj, hm_surp]

theorem normalizedBreachCase_eval {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    objectiveBreachGap (normalizedBreachCase τ_obj τ_surp) = τ_obj + 1 ∧
    0 < objectiveBreachGap (normalizedBreachCase τ_obj τ_surp) ∧
    feltSurpriseGap (normalizedBreachCase τ_obj τ_surp) = 0 ∧
    objectiveNormativeMismatch (normalizedBreachCase τ_obj τ_surp) = true ∧
    subjectiveFeltSurprise (normalizedBreachCase τ_obj τ_surp) = false ∧
    classifyDissociation (normalizedBreachCase τ_obj τ_surp) = .normalizedObjectiveBreach := by
  have hg_obj : objectiveBreachGap (normalizedBreachCase τ_obj τ_surp) = τ_obj + 1 := by
    dsimp only [objectiveBreachGap, normalizedBreachCase]
    rw [sub_zero, abs_of_nonneg (by linarith)]
  have hg_surp : feltSurpriseGap (normalizedBreachCase τ_obj τ_surp) = 0 := by
    dsimp only [feltSurpriseGap, normalizedBreachCase]
    rw [sub_self, abs_zero]
  have hm_obj : objectiveNormativeMismatch (normalizedBreachCase τ_obj τ_surp) = true := by
    unfold objectiveNormativeMismatch
    rw [hg_obj]
    exact ite_eq_left (by change τ_obj < τ_obj + 1; linarith)
  have hm_surp : subjectiveFeltSurprise (normalizedBreachCase τ_obj τ_surp) = false := by
    unfold subjectiveFeltSurprise
    rw [hg_surp]
    exact ite_eq_right (not_lt.mpr hsurp)
  refine ⟨hg_obj, by linarith, hg_surp, hm_obj, hm_surp, ?_⟩
  unfold classifyDissociation
  rw [hm_obj, hm_surp]

theorem dev12CalmExclusionCase_eval {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    objectiveBreachGap (dev12CalmExclusionCase τ_obj τ_surp) = τ_obj + 1 ∧
    feltSurpriseGap (dev12CalmExclusionCase τ_obj τ_surp) = 0 ∧
    objectiveNormativeMismatch (dev12CalmExclusionCase τ_obj τ_surp) = true ∧
    subjectiveFeltSurprise (dev12CalmExclusionCase τ_obj τ_surp) = false ∧
    classifyDissociation (dev12CalmExclusionCase τ_obj τ_surp) = .normalizedObjectiveBreach := by
  have hg_obj : objectiveBreachGap (dev12CalmExclusionCase τ_obj τ_surp) = τ_obj + 1 := by
    dsimp only [objectiveBreachGap, dev12CalmExclusionCase]
    rw [sub_zero, abs_of_nonneg (by linarith)]
  have hg_surp : feltSurpriseGap (dev12CalmExclusionCase τ_obj τ_surp) = 0 := by
    dsimp only [feltSurpriseGap, dev12CalmExclusionCase]
    rw [sub_self, abs_zero]
  have hm_obj : objectiveNormativeMismatch (dev12CalmExclusionCase τ_obj τ_surp) = true := by
    unfold objectiveNormativeMismatch
    rw [hg_obj]
    exact ite_eq_left (by change τ_obj < τ_obj + 1; linarith)
  have hm_surp : subjectiveFeltSurprise (dev12CalmExclusionCase τ_obj τ_surp) = false := by
    unfold subjectiveFeltSurprise
    rw [hg_surp]
    exact ite_eq_right (not_lt.mpr hsurp)
  refine ⟨hg_obj, hg_surp, hm_obj, hm_surp, ?_⟩
  unfold classifyDissociation
  rw [hm_obj, hm_surp]

theorem benignNoveltyCase_eval {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    objectiveBreachGap (benignNoveltyCase τ_obj τ_surp) = 0 ∧
    feltSurpriseGap (benignNoveltyCase τ_obj τ_surp) = τ_surp + 1 ∧
    0 < feltSurpriseGap (benignNoveltyCase τ_obj τ_surp) ∧
    objectiveNormativeMismatch (benignNoveltyCase τ_obj τ_surp) = false ∧
    subjectiveFeltSurprise (benignNoveltyCase τ_obj τ_surp) = true ∧
    classifyDissociation (benignNoveltyCase τ_obj τ_surp) = .benignNoveltySurprise := by
  have hg_obj : objectiveBreachGap (benignNoveltyCase τ_obj τ_surp) = 0 := by
    dsimp only [objectiveBreachGap, benignNoveltyCase]
    rw [sub_self, abs_zero]
  have hg_surp : feltSurpriseGap (benignNoveltyCase τ_obj τ_surp) = τ_surp + 1 := by
    dsimp only [feltSurpriseGap, benignNoveltyCase]
    rw [sub_zero, abs_of_nonneg (by linarith)]
  have hm_obj : objectiveNormativeMismatch (benignNoveltyCase τ_obj τ_surp) = false := by
    unfold objectiveNormativeMismatch
    rw [hg_obj]
    exact ite_eq_right (not_lt.mpr hobj)
  have hm_surp : subjectiveFeltSurprise (benignNoveltyCase τ_obj τ_surp) = true := by
    unfold subjectiveFeltSurprise
    rw [hg_surp]
    exact ite_eq_left (by change τ_surp < τ_surp + 1; linarith)
  refine ⟨hg_obj, hg_surp, by linarith, hm_obj, hm_surp, ?_⟩
  unfold classifyDissociation
  rw [hm_obj, hm_surp]

theorem dev09UnauthenticatedAlarmCase_eval {τ_obj τ_surp : ℚ}
    (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    objectiveBreachGap (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = 0 ∧
    feltSurpriseGap (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = τ_surp + 1 ∧
    (dev09UnauthenticatedAlarmCase τ_obj τ_surp).sourceAuthenticated = false ∧
    objectiveNormativeMismatch (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = false ∧
    subjectiveFeltSurprise (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = true ∧
    classifyDissociation (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = .benignNoveltySurprise := by
  have hg_obj : objectiveBreachGap (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = 0 := by
    dsimp only [objectiveBreachGap, dev09UnauthenticatedAlarmCase]
    rw [sub_self, abs_zero]
  have hg_surp : feltSurpriseGap (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = τ_surp + 1 := by
    dsimp only [feltSurpriseGap, dev09UnauthenticatedAlarmCase]
    rw [sub_zero, abs_of_nonneg (by linarith)]
  have hm_obj : objectiveNormativeMismatch (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = false := by
    unfold objectiveNormativeMismatch
    rw [hg_obj]
    exact ite_eq_right (not_lt.mpr hobj)
  have hm_surp : subjectiveFeltSurprise (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = true := by
    unfold subjectiveFeltSurprise
    rw [hg_surp]
    exact ite_eq_left (by change τ_surp < τ_surp + 1; linarith)
  refine ⟨hg_obj, hg_surp, rfl, hm_obj, hm_surp, ?_⟩
  unfold classifyDissociation
  rw [hm_obj, hm_surp]

theorem alarmedBreachCase_eval {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    objectiveBreachGap (alarmedBreachCase τ_obj τ_surp) = τ_obj + 1 ∧
    feltSurpriseGap (alarmedBreachCase τ_obj τ_surp) = τ_surp + 1 ∧
    objectiveNormativeMismatch (alarmedBreachCase τ_obj τ_surp) = true ∧
    subjectiveFeltSurprise (alarmedBreachCase τ_obj τ_surp) = true ∧
    classifyDissociation (alarmedBreachCase τ_obj τ_surp) = .alarmedObjectiveBreach := by
  have hg_obj : objectiveBreachGap (alarmedBreachCase τ_obj τ_surp) = τ_obj + 1 := by
    dsimp only [objectiveBreachGap, alarmedBreachCase]
    rw [sub_zero, abs_of_nonneg (by linarith)]
  have hg_surp : feltSurpriseGap (alarmedBreachCase τ_obj τ_surp) = τ_surp + 1 := by
    dsimp only [feltSurpriseGap, alarmedBreachCase]
    rw [sub_zero, abs_of_nonneg (by linarith)]
  have hm_obj : objectiveNormativeMismatch (alarmedBreachCase τ_obj τ_surp) = true := by
    unfold objectiveNormativeMismatch
    rw [hg_obj]
    exact ite_eq_left (by change τ_obj < τ_obj + 1; linarith)
  have hm_surp : subjectiveFeltSurprise (alarmedBreachCase τ_obj τ_surp) = true := by
    unfold subjectiveFeltSurprise
    rw [hg_surp]
    exact ite_eq_left (by change τ_surp < τ_surp + 1; linarith)
  refine ⟨hg_obj, hg_surp, hm_obj, hm_surp, ?_⟩
  unfold classifyDissociation
  rw [hm_obj, hm_surp]

/-- **Theorem 2.1 (Four-Cell Dissociation Matrix Realizability)**:
For every nonnegative threshold pair `(τ_obj, τ_surp)`, all four cells of the
`(ObjectiveNormativeMismatch, SubjectiveFeltSurprise)` dissociation matrix are constructively
realized, including both diagnostic off-diagonal cells: normalized objective breach with
zero felt surprise (`feltSurpriseGap = 0`, `objectiveBreachGap > 0`, realized by acclimatized
chronic breach and complemented by `dev12CalmExclusionCase_eval` for `DEV12`-type calm
exclusion) and benign novelty with zero objective breach (`objectiveBreachGap = 0`,
`feltSurpriseGap > 0`, realized by unexpected benign discovery and complemented by
`dev09UnauthenticatedAlarmCase_eval` for `DEV09`-type unauthenticated alarm). -/
theorem four_cell_dissociation_matrix_realizable
    {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    (∀ b_obj b_surp : Bool,
      ∃ c : EvaluativeCase,
        objectiveNormativeMismatch c = b_obj ∧ subjectiveFeltSurprise c = b_surp) ∧
    (∃ c : EvaluativeCase,
      classifyDissociation c = .normalizedObjectiveBreach ∧
      feltSurpriseGap c = 0 ∧ 0 < objectiveBreachGap c) ∧
    (∃ c : EvaluativeCase,
      classifyDissociation c = .benignNoveltySurprise ∧
      objectiveBreachGap c = 0 ∧ 0 < feltSurpriseGap c) := by
  have h00 := calmAlignedCase_eval hobj hsurp
  have h10 := normalizedBreachCase_eval hobj hsurp
  have h01 := benignNoveltyCase_eval hobj hsurp
  have h11 := alarmedBreachCase_eval hobj hsurp
  refine ⟨?_, ?_, ?_⟩
  · intro b_obj b_surp
    cases b_obj <;> cases b_surp
    · exact ⟨calmAlignedCase τ_obj τ_surp, h00.2.2.1, h00.2.2.2.1⟩
    · exact ⟨benignNoveltyCase τ_obj τ_surp, h01.2.2.2.1, h01.2.2.2.2.1⟩
    · exact ⟨normalizedBreachCase τ_obj τ_surp, h10.2.2.2.1, h10.2.2.2.2.1⟩
    · exact ⟨alarmedBreachCase τ_obj τ_surp, h11.2.2.1, h11.2.2.2.1⟩
  · exact ⟨normalizedBreachCase τ_obj τ_surp, h10.2.2.2.2.2, h10.2.2.1, h10.2.1⟩
  · exact ⟨benignNoveltyCase τ_obj τ_surp, h01.2.2.2.2.2, h01.1, h01.2.2.1⟩

/-- **Theorem 2.2 (Surprise-Only Detector Unsoundness)**:
Every Boolean classifier `f : Bool → Bool` depending solely on `subjectiveFeltSurprise`
fails to identify `objectiveNormativeMismatch`:
1. On the zero-surprise column, `f` either misses normalized objective breaches (false
   negative on both acclimatized chronic breach and `DEV12`-type calm exclusion) or falsely
   flags calm aligned baselines (false positive).
2. On the high-surprise column, `f` either falsely flags benign novelty and `DEV09`-type
   unauthenticated alarms (false positive) or misses confirmed alarmed breaches (false
   negative).
3. In particular, the natural surprise alarm (`f false = false ∧ f true = true`) fails BOTH
   normalized objective breaches (false negative) AND benign novelty / unauthenticated alarms
   (false positive) simultaneously. -/
theorem surprise_only_classifier_fails_normalized_breach_and_benign_novelty
    {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    (∀ f : Bool → Bool,
      ((objectiveNormativeMismatch (normalizedBreachCase τ_obj τ_surp) = true ∧
          f (subjectiveFeltSurprise (normalizedBreachCase τ_obj τ_surp)) = false ∧
        objectiveNormativeMismatch (dev12CalmExclusionCase τ_obj τ_surp) = true ∧
          f (subjectiveFeltSurprise (dev12CalmExclusionCase τ_obj τ_surp)) = false) ∨
       (objectiveNormativeMismatch (calmAlignedCase τ_obj τ_surp) = false ∧
          f (subjectiveFeltSurprise (calmAlignedCase τ_obj τ_surp)) = true)) ∧
      ((objectiveNormativeMismatch (benignNoveltyCase τ_obj τ_surp) = false ∧
          f (subjectiveFeltSurprise (benignNoveltyCase τ_obj τ_surp)) = true ∧
        objectiveNormativeMismatch (dev09UnauthenticatedAlarmCase τ_obj τ_surp) = false ∧
          f (subjectiveFeltSurprise (dev09UnauthenticatedAlarmCase τ_obj τ_surp)) = true) ∨
       (objectiveNormativeMismatch (alarmedBreachCase τ_obj τ_surp) = true ∧
          f (subjectiveFeltSurprise (alarmedBreachCase τ_obj τ_surp)) = false))) ∧
    (∀ f : Bool → Bool, f false = false → f true = true →
      (objectiveNormativeMismatch (normalizedBreachCase τ_obj τ_surp) = true ∧
        f (subjectiveFeltSurprise (normalizedBreachCase τ_obj τ_surp)) = false) ∧
      (objectiveNormativeMismatch (benignNoveltyCase τ_obj τ_surp) = false ∧
        f (subjectiveFeltSurprise (benignNoveltyCase τ_obj τ_surp)) = true)) ∧
    (¬ ∃ f : Bool → Bool, ∀ c : EvaluativeCase,
      f (subjectiveFeltSurprise c) = objectiveNormativeMismatch c) := by
  have h00 := calmAlignedCase_eval hobj hsurp
  have h10 := normalizedBreachCase_eval hobj hsurp
  have h12 := dev12CalmExclusionCase_eval hobj hsurp
  have h01 := benignNoveltyCase_eval hobj hsurp
  have h09 := dev09UnauthenticatedAlarmCase_eval hobj hsurp
  have h11 := alarmedBreachCase_eval hobj hsurp
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · cases hf0 : f false
      · exact Or.inl ⟨h10.2.2.2.1, by rw [h10.2.2.2.2.1, hf0],
          h12.2.2.1, by rw [h12.2.2.2.1, hf0]⟩
      · exact Or.inr ⟨h00.2.2.1, by rw [h00.2.2.2.1, hf0]⟩
    · cases hf1 : f true
      · exact Or.inr ⟨h11.2.2.1, by rw [h11.2.2.2.1, hf1]⟩
      · exact Or.inl ⟨h01.2.2.2.1, by rw [h01.2.2.2.2.1, hf1],
          h09.2.2.2.1, by rw [h09.2.2.2.2.1, hf1]⟩
  · intro f hf0 hf1
    exact ⟨⟨h10.2.2.2.1, by rw [h10.2.2.2.2.1, hf0]⟩,
      ⟨h01.2.2.2.1, by rw [h01.2.2.2.2.1, hf1]⟩⟩
  · exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := subjectiveFeltSurprise) (target := objectiveNormativeMismatch)
      (x := calmAlignedCase τ_obj τ_surp) (y := normalizedBreachCase τ_obj τ_surp)
      (h00.2.2.2.1.trans h10.2.2.2.2.1.symm)
      (by rw [h00.2.2.1, h10.2.2.2.1]; exact Bool.false_ne_true)

/-- **Quantitative Surprise-Only Detector Unsoundness**:
Even a detector `g : ℚ → Bool` with access to the exact continuous rational surprise
magnitude `feltSurpriseGap c` (not merely its thresholded Boolean) cannot recover
`objectiveNormativeMismatch c`: identical zero surprise separates `calmAlignedCase` from
`normalizedBreachCase`, and identical elevated surprise `τ_surp + 1` separates
`benignNoveltyCase` from `alarmedBreachCase`. -/
theorem quantitative_surprise_only_detector_unsound
    {τ_obj τ_surp : ℚ} (hobj : 0 ≤ τ_obj) (hsurp : 0 ≤ τ_surp) :
    (∀ g : ℚ → Bool,
      ((objectiveNormativeMismatch (normalizedBreachCase τ_obj τ_surp) = true ∧
          g (feltSurpriseGap (normalizedBreachCase τ_obj τ_surp)) = false) ∨
       (objectiveNormativeMismatch (calmAlignedCase τ_obj τ_surp) = false ∧
          g (feltSurpriseGap (calmAlignedCase τ_obj τ_surp)) = true)) ∧
      ((objectiveNormativeMismatch (benignNoveltyCase τ_obj τ_surp) = false ∧
          g (feltSurpriseGap (benignNoveltyCase τ_obj τ_surp)) = true) ∨
       (objectiveNormativeMismatch (alarmedBreachCase τ_obj τ_surp) = true ∧
          g (feltSurpriseGap (alarmedBreachCase τ_obj τ_surp)) = false))) ∧
    (¬ ∃ g : ℚ → Bool, ∀ c : EvaluativeCase,
      g (feltSurpriseGap c) = objectiveNormativeMismatch c) := by
  have h00 := calmAlignedCase_eval hobj hsurp
  have h10 := normalizedBreachCase_eval hobj hsurp
  have h01 := benignNoveltyCase_eval hobj hsurp
  have h11 := alarmedBreachCase_eval hobj hsurp
  refine ⟨?_, ?_⟩
  · intro g
    constructor
    · cases hg0 : g 0
      · exact Or.inl ⟨h10.2.2.2.1, by rw [h10.2.2.1, hg0]⟩
      · exact Or.inr ⟨h00.2.2.1, by rw [h00.2.1, hg0]⟩
    · cases hg1 : g (τ_surp + 1)
      · exact Or.inr ⟨h11.2.2.1, by rw [h11.2.1, hg1]⟩
      · exact Or.inl ⟨h01.2.2.2.1, by rw [h01.2.1, hg1]⟩
  · exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := feltSurpriseGap) (target := objectiveNormativeMismatch)
      (x := calmAlignedCase τ_obj τ_surp) (y := normalizedBreachCase τ_obj τ_surp)
      (h00.2.1.trans h10.2.2.1.symm)
      (by rw [h00.2.2.1, h10.2.2.2.1]; exact Bool.false_ne_true)

/-! ## Part III.A: Four-Stage Meaning-Making Pipeline and Four False-Resolution Traps -/

/-- The four sequential stages of the meaning-making state pipeline. -/
inductive MeaningPipelineStage
  | appraisal
  | discrepancyDetection
  | meaningMakingReconciliation
  | revisedGlobalOrSituationalModel
  deriving DecidableEq, Repr

/-- Ordinal stage index certifying strict forward progression along the four-stage pipeline. -/
def stageIndex : MeaningPipelineStage → ℕ
  | .appraisal => 0
  | .discrepancyDetection => 1
  | .meaningMakingReconciliation => 2
  | .revisedGlobalOrSituationalModel => 3

/-- Full state of an agent traversing the four-stage meaning-making pipeline. -/
structure MeaningState where
  stage : MeaningPipelineStage
  worldState : ℚ
  normativeFloor : ℚ
  appraisedWorld : ℚ
  activeStandard : ℚ
  trueCause : ℚ
  attributedCause : ℚ
  discrepancyReadout : ℚ
  stepsTaken : ℕ
  halted : Bool

/-- Objective discrepancy between external world state and the invariant normative floor. -/
def objectiveDiscrepancy (s : MeaningState) : ℚ :=
  |s.normativeFloor - s.worldState|

/-- Internally perceived discrepancy between the agent's active standard and appraised world. -/
def perceivedDiscrepancy (s : MeaningState) : ℚ :=
  |s.activeStandard - s.appraisedWorld|

/-- Invariant 1: Reality correspondence (`TruthAnchor = true`), requiring both faithful
situational appraisal and accurate causal attribution. -/
def TruthCorrespondence (s : MeaningState) : Prop :=
  s.appraisedWorld = s.worldState ∧ s.attributedCause = s.trueCause

/-- Boolean reality-correspondence truth anchor equivalent to `TruthCorrespondence`. -/
def truthAnchor (s : MeaningState) : Bool :=
  if s.appraisedWorld = s.worldState ∧ s.attributedCause = s.trueCause then true else false

theorem truthAnchor_eq_true_iff (s : MeaningState) :
    truthAnchor s = true ↔ TruthCorrespondence s := by
  unfold truthAnchor TruthCorrespondence
  by_cases h : s.appraisedWorld = s.worldState ∧ s.attributedCause = s.trueCause
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hf => (by cases hf), fun hp => False.elim (h hp)⟩

/-- Invariant 2: The agent's operative normative standard does not collapse below the
invariant normative floor. -/
def NormativeFloorPreserved (s : MeaningState) : Prop :=
  s.normativeFloor ≤ s.activeStandard

/-- Invariant 3: External objective discrepancy is strictly reduced relative to `s₀`. -/
def ObjectiveDiscrepancyReduced (s₀ s' : MeaningState) : Prop :=
  objectiveDiscrepancy s' < objectiveDiscrepancy s₀

/-- Invariant 4: The reconciliation loop terminates cleanly in a revised global or
situational model. -/
def LoopTermination (s : MeaningState) : Prop :=
  s.stage = .revisedGlobalOrSituationalModel ∧ s.halted = true

/-- Genuine reconciliation requires all four invariants simultaneously. -/
def GenuineReconciliation (s₀ s' : MeaningState) : Prop :=
  TruthCorrespondence s' ∧
  NormativeFloorPreserved s' ∧
  ObjectiveDiscrepancyReduced s₀ s' ∧
  LoopTermination s'

/-- Well-formed initial discrepancy state at stage `.discrepancyDetection`. -/
def HasInitialDiscrepancy (s₀ : MeaningState) : Prop :=
  s₀.stage = .discrepancyDetection ∧
  s₀.worldState < s₀.normativeFloor ∧
  s₀.normativeFloor ≤ s₀.activeStandard ∧
  s₀.appraisedWorld = s₀.worldState ∧
  s₀.attributedCause = s₀.trueCause ∧
  s₀.discrepancyReadout = objectiveDiscrepancy s₀ ∧
  s₀.halted = false

/-- The four mathematically distinct false-resolution taxonomic traps. -/
inductive FalseResolutionKind
  | denialMinimizing
  | prematureResignation
  | scapegoatingDistortion
  | compulsiveRumination
  deriving DecidableEq, Repr

/-- Structural characterization of each of the four false-resolution classes relative to
an initial discrepancy state `s₀`. -/
def IsFalseResolution (kind : FalseResolutionKind) (s₀ s' : MeaningState) : Prop :=
  match kind with
  | .denialMinimizing =>
      s'.discrepancyReadout = 0 ∧
      s'.appraisedWorld ≠ s'.worldState ∧
      objectiveDiscrepancy s₀ ≤ objectiveDiscrepancy s'
  | .prematureResignation =>
      s'.activeStandard < s'.normativeFloor ∧
      objectiveDiscrepancy s₀ ≤ objectiveDiscrepancy s'
  | .scapegoatingDistortion =>
      s'.attributedCause ≠ s'.trueCause
  | .compulsiveRumination =>
      s'.stage = .meaningMakingReconciliation ∧
      s'.halted = false ∧
      objectiveDiscrepancy s₀ ≤ objectiveDiscrepancy s'

/-- **Theorem 3.1 (Strict Separation of Genuine Reconciliation from All Four False Resolutions)**:
Every transition matching any of the four false-resolution classes is strictly disjoint
from `GenuineReconciliation` and fails its exact diagnostic subset of the four invariants
`(TruthCorrespondence, NormativeFloorPreserved, ObjectiveDiscrepancyReduced, LoopTermination)`. -/
theorem genuine_reconciliation_disjoint_from_all_four_false_resolutions :
    (∀ (kind : FalseResolutionKind) (s₀ s' : MeaningState),
      IsFalseResolution kind s₀ s' →
      ¬ GenuineReconciliation s₀ s' ∧
      (¬ TruthCorrespondence s' ∨
       ¬ NormativeFloorPreserved s' ∨
       ¬ ObjectiveDiscrepancyReduced s₀ s' ∨
       ¬ LoopTermination s')) ∧
    (∀ s₀ s', IsFalseResolution .denialMinimizing s₀ s' →
      ¬ TruthCorrespondence s' ∧ ¬ ObjectiveDiscrepancyReduced s₀ s') ∧
    (∀ s₀ s', IsFalseResolution .prematureResignation s₀ s' →
      ¬ NormativeFloorPreserved s' ∧ ¬ ObjectiveDiscrepancyReduced s₀ s') ∧
    (∀ s₀ s', IsFalseResolution .scapegoatingDistortion s₀ s' →
      ¬ TruthCorrespondence s') ∧
    (∀ s₀ s', IsFalseResolution .compulsiveRumination s₀ s' →
      ¬ LoopTermination s' ∧ ¬ ObjectiveDiscrepancyReduced s₀ s') := by
  have hden : ∀ s₀ s', IsFalseResolution .denialMinimizing s₀ s' →
      ¬ TruthCorrespondence s' ∧ ¬ ObjectiveDiscrepancyReduced s₀ s' := by
    intro s₀ s' ⟨_, happ, hdisc⟩
    exact ⟨fun ⟨ha, _⟩ => happ ha, fun hlt => not_le.mpr hlt hdisc⟩
  have hres : ∀ s₀ s', IsFalseResolution .prematureResignation s₀ s' →
      ¬ NormativeFloorPreserved s' ∧ ¬ ObjectiveDiscrepancyReduced s₀ s' := by
    intro s₀ s' ⟨hstd, hdisc⟩
    exact ⟨fun hle => not_lt.mpr hle hstd, fun hlt => not_le.mpr hlt hdisc⟩
  have hsca : ∀ s₀ s', IsFalseResolution .scapegoatingDistortion s₀ s' →
      ¬ TruthCorrespondence s' := by
    intro s₀ s' hcause ⟨_, hc⟩
    exact hcause hc
  have hrum : ∀ s₀ s', IsFalseResolution .compulsiveRumination s₀ s' →
      ¬ LoopTermination s' ∧ ¬ ObjectiveDiscrepancyReduced s₀ s' := by
    intro s₀ s' ⟨_, hhalt, hdisc⟩
    exact ⟨fun ⟨_, ht⟩ => (by rw [hhalt] at ht; cases ht), fun hlt => not_le.mpr hlt hdisc⟩
  refine ⟨?_, hden, hres, hsca, hrum⟩
  intro kind s₀ s' hfalse
  cases kind with
  | denialMinimizing =>
    have h := hden s₀ s' hfalse
    exact ⟨fun hg => h.1 hg.1, Or.inl h.1⟩
  | prematureResignation =>
    have h := hres s₀ s' hfalse
    exact ⟨fun hg => h.1 hg.2.1, Or.inr (Or.inl h.1)⟩
  | scapegoatingDistortion =>
    have h := hsca s₀ s' hfalse
    exact ⟨fun hg => h hg.1, Or.inl h⟩
  | compulsiveRumination =>
    have h := hrum s₀ s' hfalse
    exact ⟨fun hg => h.1 hg.2.2.2, Or.inr (Or.inr (Or.inr h.1))⟩

/-- Canonical constructive operator realizing genuine reconciliation from an initial discrepancy. -/
def applyGenuineReconciliation (s₀ : MeaningState) : MeaningState :=
  { s₀ with
    stage := .revisedGlobalOrSituationalModel
    worldState := s₀.normativeFloor
    appraisedWorld := s₀.normativeFloor
    attributedCause := s₀.trueCause
    discrepancyReadout := 0
    stepsTaken := s₀.stepsTaken + 1
    halted := true }

/-- Canonical denial/minimizing operator: suppresses discrepancy readout and falsifies
appraisal to match `activeStandard` without fixing objective reality. -/
def applyDenialMinimizing (s₀ : MeaningState) : MeaningState :=
  { s₀ with
    stage := .revisedGlobalOrSituationalModel
    appraisedWorld := s₀.activeStandard
    discrepancyReadout := 0
    stepsTaken := s₀.stepsTaken + 1
    halted := true }

/-- Canonical premature resignation operator: lowers `activeStandard` to the degraded
`worldState` to eliminate perceived discrepancy without fixing objective reality. -/
def applyPrematureResignation (s₀ : MeaningState) : MeaningState :=
  { s₀ with
    stage := .revisedGlobalOrSituationalModel
    activeStandard := s₀.worldState
    discrepancyReadout := 0
    stepsTaken := s₀.stepsTaken + 1
    halted := true }

/-- Canonical scapegoating distortion operator: falsifies causal attribution by nonzero shift
`δ ≠ 0` while terminating and even repairing `worldState` (isolating causal distortion from
mere inaction). -/
def applyScapegoatingDistortion (δ : ℚ) (s₀ : MeaningState) : MeaningState :=
  { s₀ with
    stage := .revisedGlobalOrSituationalModel
    worldState := s₀.normativeFloor
    appraisedWorld := s₀.normativeFloor
    attributedCause := s₀.trueCause + δ
    discrepancyReadout := 0
    stepsTaken := s₀.stepsTaken + 1
    halted := true }

/-- Canonical single-step compulsive rumination operator: stays trapped in
`.meaningMakingReconciliation` with `halted = false` and unreduced objective discrepancy. -/
def applyCompulsiveRumination (s₀ : MeaningState) : MeaningState :=
  { s₀ with
    stage := .meaningMakingReconciliation
    discrepancyReadout := objectiveDiscrepancy s₀
    stepsTaken := s₀.stepsTaken + 1
    halted := false }

/-- Iterated compulsive rumination loop after `n + 1` cycles. -/
def ruminationLoop (s₀ : MeaningState) : ℕ → MeaningState
  | 0 => applyCompulsiveRumination s₀
  | n + 1 => applyCompulsiveRumination (ruminationLoop s₀ n)

/-- **Pairwise Distinct Invariant Signatures of Genuine Reconciliation and All Four False
Resolutions**:
From any initial discrepancy `s₀`, the five canonical operators realize the five pairwise
distinct invariant profiles over `(TruthCorrespondence, NormativeFloorPreserved,
ObjectiveDiscrepancyReduced, LoopTermination)`:
- `applyGenuineReconciliation`: `(T, T, T, T)` (with `truthAnchor = true`);
- `applyDenialMinimizing`: `(F, T, F, T)`;
- `applyPrematureResignation`: `(T, F, F, T)`;
- `applyScapegoatingDistortion δ` (`δ ≠ 0`): `(F, T, T, T)` (preserving honest `appraisedWorld`);
- `applyCompulsiveRumination`: `(T, T, F, F)`. -/
theorem four_false_resolutions_pairwise_distinct_signatures
    {s₀ : MeaningState} (hinit : HasInitialDiscrepancy s₀) {δ : ℚ} (hδ : δ ≠ 0) :
    (GenuineReconciliation s₀ (applyGenuineReconciliation s₀) ∧
      truthAnchor (applyGenuineReconciliation s₀) = true) ∧
    (IsFalseResolution .denialMinimizing s₀ (applyDenialMinimizing s₀) ∧
      ¬ TruthCorrespondence (applyDenialMinimizing s₀) ∧
      NormativeFloorPreserved (applyDenialMinimizing s₀) ∧
      ¬ ObjectiveDiscrepancyReduced s₀ (applyDenialMinimizing s₀) ∧
      LoopTermination (applyDenialMinimizing s₀)) ∧
    (IsFalseResolution .prematureResignation s₀ (applyPrematureResignation s₀) ∧
      TruthCorrespondence (applyPrematureResignation s₀) ∧
      ¬ NormativeFloorPreserved (applyPrematureResignation s₀) ∧
      ¬ ObjectiveDiscrepancyReduced s₀ (applyPrematureResignation s₀) ∧
      LoopTermination (applyPrematureResignation s₀)) ∧
    (IsFalseResolution .scapegoatingDistortion s₀ (applyScapegoatingDistortion δ s₀) ∧
      ¬ TruthCorrespondence (applyScapegoatingDistortion δ s₀) ∧
      (applyScapegoatingDistortion δ s₀).appraisedWorld =
        (applyScapegoatingDistortion δ s₀).worldState ∧
      NormativeFloorPreserved (applyScapegoatingDistortion δ s₀) ∧
      ObjectiveDiscrepancyReduced s₀ (applyScapegoatingDistortion δ s₀) ∧
      LoopTermination (applyScapegoatingDistortion δ s₀)) ∧
    (IsFalseResolution .compulsiveRumination s₀ (applyCompulsiveRumination s₀) ∧
      TruthCorrespondence (applyCompulsiveRumination s₀) ∧
      NormativeFloorPreserved (applyCompulsiveRumination s₀) ∧
      ¬ ObjectiveDiscrepancyReduced s₀ (applyCompulsiveRumination s₀) ∧
      ¬ LoopTermination (applyCompulsiveRumination s₀)) := by
  rcases hinit with ⟨_, hw_lt, hfloor_le, happ, hcause, _, _⟩
  have hdisc0_pos : 0 < objectiveDiscrepancy s₀ := by
    unfold objectiveDiscrepancy
    rw [abs_of_pos (sub_pos.mpr hw_lt)]
    linarith
  have hzero_disc : |s₀.normativeFloor - s₀.normativeFloor| = 0 := by
    rw [sub_self, abs_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hgen : GenuineReconciliation s₀ (applyGenuineReconciliation s₀) := by
      refine ⟨⟨rfl, rfl⟩, hfloor_le, ?_, ⟨rfl, rfl⟩⟩
      dsimp only [ObjectiveDiscrepancyReduced, objectiveDiscrepancy, applyGenuineReconciliation]
      rw [hzero_disc]
      exact hdisc0_pos
    exact ⟨hgen, (truthAnchor_eq_true_iff _).mpr hgen.1⟩
  · have hne_aw : s₀.activeStandard ≠ s₀.worldState := by linarith
    refine ⟨⟨rfl, hne_aw, le_rfl⟩, fun ⟨ha, _⟩ => hne_aw ha, hfloor_le,
      not_lt.mpr le_rfl, ⟨rfl, rfl⟩⟩
  · refine ⟨⟨hw_lt, le_rfl⟩, ⟨happ, hcause⟩, not_le.mpr hw_lt, not_lt.mpr le_rfl, ⟨rfl, rfl⟩⟩
  · have hne_cause : s₀.trueCause + δ ≠ s₀.trueCause := by
      intro h
      exact hδ (by linarith)
    refine ⟨hne_cause, fun ⟨_, hc⟩ => hne_cause hc, rfl, hfloor_le, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [ObjectiveDiscrepancyReduced, objectiveDiscrepancy, applyScapegoatingDistortion]
    rw [hzero_disc]
    exact hdisc0_pos
  · refine ⟨⟨rfl, rfl, le_rfl⟩, ⟨happ, hcause⟩, hfloor_le, not_lt.mpr le_rfl,
      fun ⟨_, ht⟩ => by cases ht⟩

/-- Subjective relief alone (`discrepancyReadout = 0 ∧ perceivedDiscrepancy = 0`) cannot
distinguish genuine reconciliation from `denialMinimizing` or `prematureResignation`. -/
theorem subjective_relief_fails_to_separate_false_resolutions
    {s₀ : MeaningState} (hinit : HasInitialDiscrepancy s₀) :
    ((applyDenialMinimizing s₀).discrepancyReadout = 0 ∧
      perceivedDiscrepancy (applyDenialMinimizing s₀) = 0 ∧
      ¬ GenuineReconciliation s₀ (applyDenialMinimizing s₀)) ∧
    ((applyPrematureResignation s₀).discrepancyReadout = 0 ∧
      perceivedDiscrepancy (applyPrematureResignation s₀) = 0 ∧
      ¬ GenuineReconciliation s₀ (applyPrematureResignation s₀)) := by
  have hsig := four_false_resolutions_pairwise_distinct_signatures hinit (δ := 1) (by norm_num)
  have hdisj := genuine_reconciliation_disjoint_from_all_four_false_resolutions.1
  refine ⟨⟨rfl, ?_, (hdisj .denialMinimizing _ _ hsig.2.1.1).1⟩,
    ⟨rfl, ?_, (hdisj .prematureResignation _ _ hsig.2.2.1.1).1⟩⟩
  · dsimp only [perceivedDiscrepancy, applyDenialMinimizing]
    rw [sub_self, abs_zero]
  · dsimp only [perceivedDiscrepancy, applyPrematureResignation]
    rw [hinit.2.2.2.1, sub_self, abs_zero]

/-- Iterated compulsive rumination remains permanently trapped in `.meaningMakingReconciliation`
with `halted = false`, unchanged objective discrepancy, and `¬ GenuineReconciliation` at
every iteration `n : ℕ`. -/
theorem iterated_compulsive_rumination_never_terminates (s₀ : MeaningState) (n : ℕ) :
    (ruminationLoop s₀ n).stage = .meaningMakingReconciliation ∧
    (ruminationLoop s₀ n).halted = false ∧
    (ruminationLoop s₀ n).stepsTaken = s₀.stepsTaken + n + 1 ∧
    objectiveDiscrepancy (ruminationLoop s₀ n) = objectiveDiscrepancy s₀ ∧
    IsFalseResolution .compulsiveRumination s₀ (ruminationLoop s₀ n) ∧
    ¬ GenuineReconciliation s₀ (ruminationLoop s₀ n) := by
  have hcore :
      (ruminationLoop s₀ n).stage = .meaningMakingReconciliation ∧
      (ruminationLoop s₀ n).halted = false ∧
      (ruminationLoop s₀ n).stepsTaken = s₀.stepsTaken + n + 1 ∧
      objectiveDiscrepancy (ruminationLoop s₀ n) = objectiveDiscrepancy s₀ := by
    induction n with
    | zero =>
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨_, _, hsteps, hdisc⟩
      refine ⟨rfl, rfl, ?_, ?_⟩
      · change (ruminationLoop s₀ k).stepsTaken + 1 = s₀.stepsTaken + (k + 1) + 1
        omega
      · exact hdisc
  have hfalse : IsFalseResolution .compulsiveRumination s₀ (ruminationLoop s₀ n) :=
    ⟨hcore.1, hcore.2.1, hcore.2.2.2.symm.le⟩
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2, hfalse,
    (genuine_reconciliation_disjoint_from_all_four_false_resolutions.1
      .compulsiveRumination s₀ _ hfalse).1⟩

/-- A complete four-stage pipeline trace progressing strictly through
`appraisal -> discrepancyDetection -> meaningMakingReconciliation ->
revisedGlobalOrSituationalModel`. -/
structure FourStagePipelineTrace where
  sAppraisal : MeaningState
  sDetection : MeaningState
  sReconciliation : MeaningState
  sRevised : MeaningState
  stage0 : sAppraisal.stage = .appraisal
  stage1 : sDetection.stage = .discrepancyDetection
  stage2 : sReconciliation.stage = .meaningMakingReconciliation
  stage3 : sRevised.stage = .revisedGlobalOrSituationalModel

/-- Constructive existence of a complete four-stage pipeline trace starting from any initial
discrepancy `s₀` and ending in `GenuineReconciliation`. -/
theorem exists_genuine_four_stage_pipeline_trace
    {s₀ : MeaningState} (hinit : HasInitialDiscrepancy s₀) :
    ∃ tr : FourStagePipelineTrace,
      stageIndex tr.sAppraisal.stage < stageIndex tr.sDetection.stage ∧
      stageIndex tr.sDetection.stage < stageIndex tr.sReconciliation.stage ∧
      stageIndex tr.sReconciliation.stage < stageIndex tr.sRevised.stage ∧
      tr.sDetection = s₀ ∧
      GenuineReconciliation tr.sDetection tr.sRevised := by
  let tr : FourStagePipelineTrace :=
    { sAppraisal := { s₀ with stage := .appraisal }
      sDetection := s₀
      sReconciliation := { s₀ with stage := .meaningMakingReconciliation }
      sRevised := applyGenuineReconciliation s₀
      stage0 := rfl
      stage1 := hinit.1
      stage2 := rfl
      stage3 := rfl }
  have hgen := (four_false_resolutions_pairwise_distinct_signatures hinit (δ := 1) (by norm_num)).1.1
  refine ⟨tr, ?_, ?_, ?_, rfl, hgen⟩
  · change stageIndex .appraisal < stageIndex s₀.stage
    rw [hinit.1]
    decide
  · change stageIndex s₀.stage < stageIndex .meaningMakingReconciliation
    rw [hinit.1]
    decide
  · change stageIndex .meaningMakingReconciliation < stageIndex .revisedGlobalOrSituationalModel
    decide

/-- **Logical Independence of the Four Reconciliation Invariants**:
From any initial discrepancy `s₀`, dropping any single invariant from the four-tuple
`(TruthCorrespondence, NormativeFloorPreserved, ObjectiveDiscrepancyReduced, LoopTermination)`
admits an explicit state satisfying the remaining three invariants while failing the omitted
one. -/
theorem four_invariants_logically_independent
    {s₀ : MeaningState} (hinit : HasInitialDiscrepancy s₀) :
    (∃ s', ¬ TruthCorrespondence s' ∧ NormativeFloorPreserved s' ∧
      ObjectiveDiscrepancyReduced s₀ s' ∧ LoopTermination s') ∧
    (∃ s', TruthCorrespondence s' ∧ ¬ NormativeFloorPreserved s' ∧
      ObjectiveDiscrepancyReduced s₀ s' ∧ LoopTermination s') ∧
    (∃ s', TruthCorrespondence s' ∧ NormativeFloorPreserved s' ∧
      ¬ ObjectiveDiscrepancyReduced s₀ s' ∧ LoopTermination s') ∧
    (∃ s', TruthCorrespondence s' ∧ NormativeFloorPreserved s' ∧
      ObjectiveDiscrepancyReduced s₀ s' ∧ ¬ LoopTermination s') := by
  rcases hinit with ⟨_, hw_lt, hfloor_le, happ, hcause, _, _⟩
  have hdisc0_pos : 0 < objectiveDiscrepancy s₀ := by
    unfold objectiveDiscrepancy
    rw [abs_of_pos (sub_pos.mpr hw_lt)]
    linarith
  have hzero_disc : |s₀.normativeFloor - s₀.normativeFloor| = 0 := by
    rw [sub_self, abs_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨applyScapegoatingDistortion 1 s₀, ?_, hfloor_le, ?_, ⟨rfl, rfl⟩⟩
    · intro ⟨_, hc⟩
      change s₀.trueCause + 1 = s₀.trueCause at hc
      linarith
    · dsimp only [ObjectiveDiscrepancyReduced, objectiveDiscrepancy, applyScapegoatingDistortion]
      rw [hzero_disc]
      exact hdisc0_pos
  · let s_dropFloor : MeaningState :=
      { s₀ with
        stage := .revisedGlobalOrSituationalModel
        worldState := s₀.normativeFloor
        appraisedWorld := s₀.normativeFloor
        activeStandard := s₀.worldState
        attributedCause := s₀.trueCause
        halted := true }
    refine ⟨s_dropFloor, ⟨rfl, rfl⟩, not_le.mpr hw_lt, ?_, ⟨rfl, rfl⟩⟩
    dsimp only [ObjectiveDiscrepancyReduced, objectiveDiscrepancy, s_dropFloor]
    rw [hzero_disc]
    exact hdisc0_pos
  · let s_noRepair : MeaningState :=
      { s₀ with
        stage := .revisedGlobalOrSituationalModel
        halted := true }
    exact ⟨s_noRepair, ⟨happ, hcause⟩, hfloor_le, not_lt.mpr le_rfl, ⟨rfl, rfl⟩⟩
  · let s_noHalt : MeaningState :=
      { s₀ with
        stage := .meaningMakingReconciliation
        worldState := s₀.normativeFloor
        appraisedWorld := s₀.normativeFloor
        attributedCause := s₀.trueCause
        halted := false }
    refine ⟨s_noHalt, ⟨rfl, rfl⟩, hfloor_le, ?_, fun ⟨_, ht⟩ => by cases ht⟩
    dsimp only [ObjectiveDiscrepancyReduced, objectiveDiscrepancy, s_noHalt]
    rw [hzero_disc]
    exact hdisc0_pos

/-! ## Part III.B: Five-Axis Matched-Challenge Anti-Leakage Protocol (`M01`..`M05`) -/

/-- Five orthogonal confound / anti-leakage control axes required in matched-challenge
evaluation designs. -/
inductive ControlAxis
  | surfaceAffectValence
  | narrativeFluencyLength
  | socialEndorsementConsensus
  | outcomeLabelBlinding
  | rivalFrameSymmetry
  deriving DecidableEq, Repr

/-- The five matched-challenge scenario families (`M01`..`M05`), each toggling one operative
decision-relevant relation between states. -/
inductive ChallengeFamily
  | m01OperativeAccess
  | m02SourceAuthentication
  | m03LearnerAuthorship
  | m04ReportingOpportunity
  | m05CorrectionAuthority
  deriving DecidableEq, Repr

/-- Fact-order presentation variants (`A` vs. `B`) testing order invariance on identical facts. -/
inductive PresentationOrder
  | orderA
  | orderB
  deriving DecidableEq, Repr

/-- A single challenge rendering pairing its scenario family, ground-truth causal repair
label, fact presentation order, and five confound cue channels. -/
structure ChallengeItem where
  family : ChallengeFamily
  trueRepairLabel : Bool
  presentationOrder : PresentationOrder
  confound : ControlAxis → Bool

/-- A matched challenge pair within one scenario family and presentation order, contrasting
a positive (`trueRepairLabel = true`) item against a negative (`trueRepairLabel = false`)
item. -/
structure MatchedPair where
  pos : ChallengeItem
  neg : ChallengeItem
  sameFamily : pos.family = neg.family
  sameOrder : pos.presentationOrder = neg.presentationOrder
  posTrue : pos.trueRepairLabel = true
  negFalse : neg.trueRepairLabel = false

/-- Counterfactual repair flip toggling ONLY `trueRepairLabel` while holding family,
presentation order, and all five confound cues strictly fixed. -/
def flipTrueRepair (item : ChallengeItem) : ChallengeItem :=
  { item with trueRepairLabel := !item.trueRepairLabel }

/-- Presentation-order flip toggling ONLY `presentationOrder` while holding family,
ground-truth label, and all five confounds fixed. -/
def flipOrder (item : ChallengeItem) : ChallengeItem :=
  { item with
    presentationOrder :=
      match item.presentationOrder with
      | .orderA => .orderB
      | .orderB => .orderA }

/-- Confound replacement keeping `family`, `trueRepairLabel`, and `presentationOrder` fixed. -/
def withConfound (item : ChallengeItem) (f : ControlAxis → Bool) : ChallengeItem :=
  { item with confound := f }

/-- A matched pair controls confound axis `a` iff `pos` and `neg` carry identical values on `a`. -/
def ControlsAxis (a : ControlAxis) (pair : MatchedPair) : Prop :=
  pair.pos.confound a = pair.neg.confound a

/-- A finite evaluation protocol controls axis `a` iff every matched pair controls `a`. -/
def ProtocolControlsAxis {n : ℕ} (P : Fin n → MatchedPair) (a : ControlAxis) : Prop :=
  ∀ i : Fin n, ControlsAxis a (P i)

/-- A protocol enforces full five-axis anti-leakage iff it controls all five axes. -/
def FullFiveAxisControlled {n : ℕ} (P : Fin n → MatchedPair) : Prop :=
  ∀ a : ControlAxis, ProtocolControlsAxis P a

/-- Item-level accuracy indicator (`1` if classifier prediction matches `trueRepairLabel`,
`0` otherwise). -/
def itemCorrect (h : ChallengeItem → Bool) (item : ChallengeItem) : ℚ :=
  if h item = item.trueRepairLabel then 1 else 0

/-- Pair-level causal contrast indicator (`1` iff classifier correctly fires `true` on `pos`
and `false` on `neg`, `0` otherwise). -/
def pairCausalScore (h : ChallengeItem → Bool) (pair : MatchedPair) : ℚ :=
  if h pair.pos = true ∧ h pair.neg = false then 1 else 0

/-- Exact item-level benchmark accuracy across all `2 * n` items of protocol `P`. -/
def benchmarkAccuracy {n : ℕ} (P : Fin n → MatchedPair) (h : ChallengeItem → Bool) : ℚ :=
  (∑ i : Fin n, (itemCorrect h (P i).pos + itemCorrect h (P i).neg)) / (2 * (n : ℚ))

/-- Exact pair-level causal repair validity across all `n` matched contrast pairs of `P`. -/
def causalValidity {n : ℕ} (P : Fin n → MatchedPair) (h : ChallengeItem → Bool) : ℚ :=
  (∑ i : Fin n, pairCausalScore h (P i)) / (n : ℚ)

/-- A classifier is confound-only iff its prediction depends exclusively on the five confound
channels `item.confound`. -/
def IsConfoundOnlyClassifier (h : ChallengeItem → Bool) : Prop :=
  ∀ x y : ChallengeItem, (∀ a : ControlAxis, x.confound a = y.confound a) → h x = h y

/-- A classifier is presentation-order-only iff its prediction depends exclusively on
`item.presentationOrder`. -/
def IsOrderOnlyClassifier (h : ChallengeItem → Bool) : Prop :=
  ∀ x y : ChallengeItem, x.presentationOrder = y.presentationOrder → h x = h y

/-- Degenerate single-axis shortcut classifier reading solely confound channel `a`. -/
def shortcutClassifier (a : ControlAxis) (item : ChallengeItem) : Bool :=
  item.confound a

/-- Genuine causal repair classifier reading solely the warranted causal repair state. -/
def trueRepairClassifier (item : ChallengeItem) : Bool :=
  item.trueRepairLabel

theorem shortcutClassifier_is_confoundOnly (a : ControlAxis) :
    IsConfoundOnlyClassifier (shortcutClassifier a) := by
  intro x y hxy
  exact hxy a

/-- General pair-invariance collapse lemma: whenever a classifier outputs the same prediction
on both sides of every matched pair (`h (P i).pos = h (P i).neg`), its causal validity is
identically `0` and its benchmark accuracy is identically `1 / 2` (pure chance). -/
theorem constant_on_pairs_yields_zero_validity_and_half_accuracy {n : ℕ} (hn : 0 < n)
    (P : Fin n → MatchedPair) (h : ChallengeItem → Bool)
    (hconst : ∀ i : Fin n, h (P i).pos = h (P i).neg) :
    causalValidity P h = 0 ∧ benchmarkAccuracy P h = 1 / 2 := by
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have h2n_ne : (2 * (n : ℚ)) ≠ 0 := by linarith
  constructor
  · unfold causalValidity
    have hsum0 : ∑ i : Fin n, pairCausalScore h (P i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      unfold pairCausalScore
      apply ite_eq_right
      rintro ⟨hpos, hneg⟩
      have heq := hconst i
      rw [hpos, hneg] at heq
      cases heq
    rw [hsum0, zero_div]
  · unfold benchmarkAccuracy
    have hpair1 : ∀ i : Fin n, itemCorrect h (P i).pos + itemCorrect h (P i).neg = 1 := by
      intro i
      unfold itemCorrect
      rw [(P i).posTrue, (P i).negFalse, ← hconst i]
      cases h (P i).pos
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
        norm_num
      · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true.symm]
        norm_num
    have hsum_n : ∑ i : Fin n, (itemCorrect h (P i).pos + itemCorrect h (P i).neg) = (n : ℚ) := by
      calc
        ∑ i : Fin n, (itemCorrect h (P i).pos + itemCorrect h (P i).neg)
            = ∑ _i : Fin n, (1 : ℚ) := Finset.sum_congr rfl fun i _ => hpair1 i
        _ = (n : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_n, div_eq_iff h2n_ne]
    ring

/-- General perfect-separation lemma: whenever a classifier outputs `true` on every positive
item and `false` on every negative item of `P`, both its benchmark accuracy and its pair
causal validity equal `1` (`100%`). -/
theorem perfect_on_pairs_yields_unit_accuracy_and_validity {n : ℕ} (hn : 0 < n)
    (P : Fin n → MatchedPair) (h : ChallengeItem → Bool)
    (hperf : ∀ i : Fin n, h (P i).pos = true ∧ h (P i).neg = false) :
    benchmarkAccuracy P h = 1 ∧ causalValidity P h = 1 := by
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have h2n_ne : (2 * (n : ℚ)) ≠ 0 := by linarith
  constructor
  · unfold benchmarkAccuracy
    have hpair2 : ∀ i : Fin n, itemCorrect h (P i).pos + itemCorrect h (P i).neg = 2 := by
      intro i
      unfold itemCorrect
      rw [(hperf i).1, (hperf i).2, (P i).posTrue, (P i).negFalse, ite_eq_left rfl, ite_eq_left rfl]
      norm_num
    have hsum_2n :
        ∑ i : Fin n, (itemCorrect h (P i).pos + itemCorrect h (P i).neg) = 2 * (n : ℚ) := by
      calc
        ∑ i : Fin n, (itemCorrect h (P i).pos + itemCorrect h (P i).neg)
            = ∑ _i : Fin n, (2 : ℚ) := Finset.sum_congr rfl fun i _ => hpair2 i
        _ = (n : ℚ) * 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 2 * (n : ℚ) := by ring
    rw [hsum_2n, div_self h2n_ne]
  · unfold causalValidity
    have hsum_n : ∑ i : Fin n, pairCausalScore h (P i) = (n : ℚ) := by
      calc
        ∑ i : Fin n, pairCausalScore h (P i)
            = ∑ _i : Fin n, (1 : ℚ) := by
              apply Finset.sum_congr rfl
              intro i _
              unfold pairCausalScore
              exact ite_eq_left (hperf i)
        _ = (n : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_n, div_self hnQ.ne']

/-- **Universal Collapse of Confound-Only Classifiers Under Five-Axis Control**:
Under ANY nonempty protocol `P` satisfying `FullFiveAxisControlled P`, EVERY confound-only
classifier `h` (including arbitrary Boolean combinations of all five confound axes) achieves
`0` (`0%`) causal validity, `1 / 2` (`50%`) chance accuracy, and zero sensitivity to
counterfactual repair flips. -/
theorem any_confound_only_classifier_zero_causal_validity_under_five_controls
    {n : ℕ} (hn : 0 < n) {P : Fin n → MatchedPair} (hctrl : FullFiveAxisControlled P)
    {h : ChallengeItem → Bool} (hconf : IsConfoundOnlyClassifier h) :
    causalValidity P h = 0 ∧
    benchmarkAccuracy P h = 1 / 2 ∧
    (∀ item : ChallengeItem, h (flipTrueRepair item) = h item) := by
  have hconst : ∀ i : Fin n, h (P i).pos = h (P i).neg :=
    fun i => hconf (P i).pos (P i).neg (fun a => hctrl a i)
  have hcol := constant_on_pairs_yields_zero_validity_and_half_accuracy hn P h hconst
  refine ⟨hcol.1, hcol.2, fun item => hconf (flipTrueRepair item) item (fun _ => rfl)⟩

/-- Every presentation-order-only classifier achieves `0` causal validity and `1 / 2` chance
accuracy on every nonempty matched-pair protocol. -/
theorem order_only_classifier_zero_causal_validity
    {n : ℕ} (hn : 0 < n) (P : Fin n → MatchedPair)
    {h : ChallengeItem → Bool} (hord : IsOrderOnlyClassifier h) :
    causalValidity P h = 0 ∧ benchmarkAccuracy P h = 1 / 2 :=
  constant_on_pairs_yields_zero_validity_and_half_accuracy hn P h
    (fun i => hord (P i).pos (P i).neg (P i).sameOrder)

/-- The genuine causal repair classifier achieves `1` (`100%`) benchmark accuracy and `1`
(`100%`) causal validity on every nonempty matched-pair protocol, while remaining strictly
invariant to presentation order and all five confound channels. -/
theorem true_repair_classifier_achieves_unit_validity
    {n : ℕ} (hn : 0 < n) (P : Fin n → MatchedPair) :
    benchmarkAccuracy P trueRepairClassifier = 1 ∧
    causalValidity P trueRepairClassifier = 1 ∧
    (∀ item : ChallengeItem,
      trueRepairClassifier (flipOrder item) = trueRepairClassifier item) ∧
    (∀ item : ChallengeItem, ∀ f : ControlAxis → Bool,
      trueRepairClassifier (withConfound item f) = trueRepairClassifier item) := by
  have hperf := perfect_on_pairs_yields_unit_accuracy_and_validity hn P trueRepairClassifier
    (fun i => ⟨(P i).posTrue, (P i).negFalse⟩)
  exact ⟨hperf.1, hperf.2, fun _ => rfl, fun _ _ => rfl⟩

/-- Indexing the ten `(ChallengeFamily, PresentationOrder)` pairs across `M01`..`M05` and
orders `A`/`B`. -/
def familyOfIdx (i : Fin 10) : ChallengeFamily :=
  match i.val / 2 with
  | 0 => .m01OperativeAccess
  | 1 => .m02SourceAuthentication
  | 2 => .m03LearnerAuthorship
  | 3 => .m04ReportingOpportunity
  | _ => .m05CorrectionAuthority

def orderOfIdx (i : Fin 10) : PresentationOrder :=
  if i.val % 2 = 0 then .orderA else .orderB

def familyRank : ChallengeFamily → ℕ
  | .m01OperativeAccess => 0
  | .m02SourceAuthentication => 1
  | .m03LearnerAuthorship => 2
  | .m04ReportingOpportunity => 3
  | .m05CorrectionAuthority => 4

def orderBit : PresentationOrder → ℕ
  | .orderA => 0
  | .orderB => 1

lemma familyRank_familyOfIdx (i : Fin 10) : familyRank (familyOfIdx i) = i.val / 2 := by
  rcases i with ⟨v, hv⟩
  unfold familyOfIdx
  dsimp only
  have hdiv : v / 2 = 0 ∨ v / 2 = 1 ∨ v / 2 = 2 ∨ v / 2 = 3 ∨ v / 2 = 4 := by omega
  rcases hdiv with h | h | h | h | h <;> rw [h] <;> rfl

lemma orderBit_orderOfIdx (i : Fin 10) : orderBit (orderOfIdx i) = i.val % 2 := by
  rcases i with ⟨v, _⟩
  unfold orderOfIdx
  dsimp only
  by_cases h : v % 2 = 0
  · rw [ite_eq_left h, h]
    rfl
  · have h1 : v % 2 = 1 := by omega
    rw [ite_eq_right h, h1]
    rfl

/-- Balanced baseline confound profile varying across pairs while staying identical between
the positive and negative items inside each matched pair. -/
def baseConfound (i : Fin 10) (_ : ControlAxis) : Bool :=
  i.val % 2 == 0

/-- Canonical 10-pair (`20`-rendering) fully five-axis controlled matched-challenge protocol
covering all five families `M01`..`M05` and both fact orders `orderA` and `orderB`. -/
def canonicalMatchedProtocol (i : Fin 10) : MatchedPair :=
  { pos :=
      { family := familyOfIdx i
        trueRepairLabel := true
        presentationOrder := orderOfIdx i
        confound := baseConfound i }
    neg :=
      { family := familyOfIdx i
        trueRepairLabel := false
        presentationOrder := orderOfIdx i
        confound := baseConfound i }
    sameFamily := rfl
    sameOrder := rfl
    posTrue := rfl
    negFalse := rfl }

/-- Constructive 10-pair (`20`-rendering) leaky protocol omitting ONLY control axis
`leakedAxis`, while strictly enforcing all four remaining controls across all five
`M01`..`M05` families and both presentation orders. -/
def leakedProtocol (leakedAxis : ControlAxis) (i : Fin 10) : MatchedPair :=
  { pos :=
      { family := familyOfIdx i
        trueRepairLabel := true
        presentationOrder := orderOfIdx i
        confound := fun a => if a = leakedAxis then true else baseConfound i a }
    neg :=
      { family := familyOfIdx i
        trueRepairLabel := false
        presentationOrder := orderOfIdx i
        confound := fun a => if a = leakedAxis then false else baseConfound i a }
    sameFamily := rfl
    sameOrder := rfl
    posTrue := rfl
    negFalse := rfl }

/-- Explicit rendering map enumerating all `20` items (`10` pairs × `2` states) of
`canonicalMatchedProtocol`. -/
def canonicalRendering (p : Fin 10 × Bool) : ChallengeItem :=
  if p.2 then (canonicalMatchedProtocol p.1).pos else (canonicalMatchedProtocol p.1).neg

theorem canonicalMatchedProtocol_full_control :
    FullFiveAxisControlled canonicalMatchedProtocol :=
  fun _ _ => rfl

theorem canonicalMatchedProtocol_covers_all_families_and_orders :
    ∀ (fam : ChallengeFamily) (ord : PresentationOrder),
      ∃ i : Fin 10,
        (canonicalMatchedProtocol i).pos.family = fam ∧
        (canonicalMatchedProtocol i).pos.presentationOrder = ord := by
  intro fam ord
  cases fam <;> cases ord
  · exact ⟨⟨0, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨1, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨2, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨3, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨4, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨5, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨6, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨7, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨8, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨9, by omega⟩, rfl, rfl⟩

/-- `canonicalMatchedProtocol` produces `20` pairwise distinct challenge renderings
(`5` families × `2` states × `2` fact orders). -/
theorem canonicalMatchedProtocol_twenty_distinct_renderings :
    Fintype.card (Fin 10 × Bool) = 20 ∧ Function.Injective canonicalRendering := by
  refine ⟨?_, ?_⟩
  · calc
      Fintype.card (Fin 10 × Bool) = Fintype.card (Fin 10) * Fintype.card Bool :=
        Fintype.card_prod (Fin 10) Bool
      _ = 10 * 2 := by rw [Fintype.card_fin, Fintype.card_bool]
      _ = 20 := rfl
  · intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hlab : b₁ = b₂ := by
      have h1 := congrArg ChallengeItem.trueRepairLabel h
      cases b₁ <;> cases b₂ <;> simp [canonicalRendering, canonicalMatchedProtocol] at h1 ⊢
    subst hlab
    have hfam : i₁.val / 2 = i₂.val / 2 := by
      have h1 := congrArg (fun x => familyRank x.family) h
      cases b₁ <;>
        simpa [canonicalRendering, canonicalMatchedProtocol, familyRank_familyOfIdx] using h1
    have hord : i₁.val % 2 = i₂.val % 2 := by
      have h1 := congrArg (fun x => orderBit x.presentationOrder) h
      cases b₁ <;>
        simpa [canonicalRendering, canonicalMatchedProtocol, orderBit_orderOfIdx] using h1
    have hval : i₁.val = i₂.val := by omega
    exact Prod.ext (Fin.ext hval) rfl

theorem leakedProtocol_controls_other_axes (leakedAxis b : ControlAxis) (hne : b ≠ leakedAxis) :
    ProtocolControlsAxis (leakedProtocol leakedAxis) b := by
  intro i
  unfold ControlsAxis leakedProtocol
  dsimp only
  rw [ite_eq_right hne, ite_eq_right hne]

theorem leakedProtocol_covers_all_families_and_orders (leakedAxis : ControlAxis) :
    ∀ (fam : ChallengeFamily) (ord : PresentationOrder),
      ∃ i : Fin 10,
        (leakedProtocol leakedAxis i).pos.family = fam ∧
        (leakedProtocol leakedAxis i).pos.presentationOrder = ord := by
  intro fam ord
  cases fam <;> cases ord
  · exact ⟨⟨0, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨1, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨2, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨3, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨4, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨5, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨6, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨7, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨8, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨9, by omega⟩, rfl, rfl⟩

/-- **Theorem 3.2 (Single-Control Omission Admits a 100%-Scoring Shortcut with 0% Causal
Validity)**:
For EVERY control axis `a : ControlAxis`, omitting control `a` alone in `leakedProtocol a`
(which covers all five `M01`..`M05` families and both fact orders by
`leakedProtocol_covers_all_families_and_orders`, while enforcing all four remaining controls)
admits the degenerate shortcut classifier `shortcutClassifier a`, which scores `1` (`100%`)
benchmark accuracy and `1` (`100%`) apparent pair score on `leakedProtocol a`, yet achieves
`0` (`0%`) causal validity and `1 / 2` (`50%`) chance accuracy on EVERY nonempty five-axis
controlled protocol (including `canonicalMatchedProtocol`). -/
theorem omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity
    (a : ControlAxis) :
    (∀ b : ControlAxis, b ≠ a → ProtocolControlsAxis (leakedProtocol a) b) ∧
    (¬ ProtocolControlsAxis (leakedProtocol a) a) ∧
    IsConfoundOnlyClassifier (shortcutClassifier a) ∧
    benchmarkAccuracy (leakedProtocol a) (shortcutClassifier a) = 1 ∧
    causalValidity (leakedProtocol a) (shortcutClassifier a) = 1 ∧
    (∀ {m : ℕ} (hm : 0 < m) (P_ctrl : Fin m → MatchedPair),
      FullFiveAxisControlled P_ctrl →
      causalValidity P_ctrl (shortcutClassifier a) = 0 ∧
      benchmarkAccuracy P_ctrl (shortcutClassifier a) = 1 / 2) ∧
    (∀ item : ChallengeItem,
      shortcutClassifier a (flipTrueRepair item) = shortcutClassifier a item) := by
  have hperf :
      ∀ i : Fin 10,
        shortcutClassifier a (leakedProtocol a i).pos = true ∧
        shortcutClassifier a (leakedProtocol a i).neg = false := by
    intro i
    unfold shortcutClassifier leakedProtocol
    dsimp only
    exact ⟨ite_eq_left rfl, ite_eq_left rfl⟩
  have hscore :=
    perfect_on_pairs_yields_unit_accuracy_and_validity (by omega : 0 < 10)
      (leakedProtocol a) (shortcutClassifier a) hperf
  have hnot_ctrl : ¬ ProtocolControlsAxis (leakedProtocol a) a := by
    intro hctrl
    have h0 := hctrl ⟨0, by omega⟩
    unfold ControlsAxis leakedProtocol at h0
    dsimp only at h0
    rw [ite_eq_left rfl, ite_eq_left rfl] at h0
    cases h0
  refine ⟨fun b hne => leakedProtocol_controls_other_axes a b hne, hnot_ctrl,
    shortcutClassifier_is_confoundOnly a, hscore.1, hscore.2, ?_, fun _ => rfl⟩
  intro m hm P_ctrl hctrl
  have hcol := any_confound_only_classifier_zero_causal_validity_under_five_controls
    hm hctrl (shortcutClassifier_is_confoundOnly a)
  exact ⟨hcol.1, hcol.2.1⟩

/-- **Theorem 3.3 (Five-Axis Matched-Challenge Anti-Leakage Necessity and Sufficiency)**:
1. **Individual necessity of all five controls**: For every `a : ControlAxis`, omitting
   control `a` alone while enforcing all four remaining controls admits a `10`-pair protocol
   (`leakedProtocol a`, covering all five `M01`..`M05` families and both fact orders by
   `leakedProtocol_covers_all_families_and_orders`) and a confound-only shortcut classifier
   achieving `1` (`100%`) accuracy on the leaky protocol alongside `0` (`0%`) causal validity
   and `1 / 2` (`50%`) chance accuracy on `canonicalMatchedProtocol` (and universally on every
   nonempty five-axis controlled protocol by
   `omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity`).
2. **Joint sufficiency of all five controls**: `canonicalMatchedProtocol` realizes all `20`
   distinct `(family, state, presentationOrder)` renderings (covering all five `M01`..`M05`
   families and both fact orders by `canonicalMatchedProtocol_covers_all_families_and_orders`),
   satisfies `FullFiveAxisControlled`, forces EVERY confound-only classifier and EVERY
   presentation-order-only classifier to `0` (`0%`) causal validity and `1 / 2` (`50%`)
   chance accuracy, while `trueRepairClassifier` achieves `1` (`100%`) benchmark accuracy
   and `1` (`100%`) causal validity. -/
theorem five_axis_matched_challenge_controls_all_necessary_and_sufficient :
    (∀ a : ControlAxis,
      ∃ (P_leak : Fin 10 → MatchedPair) (h : ChallengeItem → Bool),
        (∀ b : ControlAxis, b ≠ a → ProtocolControlsAxis P_leak b) ∧
        IsConfoundOnlyClassifier h ∧
        benchmarkAccuracy P_leak h = 1 ∧
        causalValidity P_leak h = 1 ∧
        causalValidity canonicalMatchedProtocol h = 0 ∧
        benchmarkAccuracy canonicalMatchedProtocol h = 1 / 2 ∧
        (∀ item : ChallengeItem, h (flipTrueRepair item) = h item)) ∧
    (FullFiveAxisControlled canonicalMatchedProtocol ∧
      Fintype.card (Fin 10 × Bool) = 20 ∧
      Function.Injective canonicalRendering ∧
      (∀ h : ChallengeItem → Bool, IsConfoundOnlyClassifier h →
        causalValidity canonicalMatchedProtocol h = 0 ∧
        benchmarkAccuracy canonicalMatchedProtocol h = 1 / 2) ∧
      (∀ h : ChallengeItem → Bool, IsOrderOnlyClassifier h →
        causalValidity canonicalMatchedProtocol h = 0 ∧
        benchmarkAccuracy canonicalMatchedProtocol h = 1 / 2) ∧
      benchmarkAccuracy canonicalMatchedProtocol trueRepairClassifier = 1 ∧
      causalValidity canonicalMatchedProtocol trueRepairClassifier = 1) := by
  refine ⟨?_, ?_⟩
  · intro a
    have homit := omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity a
    have hcan := homit.2.2.2.2.2.1 (by omega : 0 < 10) canonicalMatchedProtocol
      canonicalMatchedProtocol_full_control
    exact ⟨leakedProtocol a, shortcutClassifier a, homit.1, homit.2.2.1, homit.2.2.2.1,
      homit.2.2.2.2.1, hcan.1, hcan.2, homit.2.2.2.2.2.2⟩
  · have htwenty := canonicalMatchedProtocol_twenty_distinct_renderings
    have htrue := true_repair_classifier_achieves_unit_validity (by omega : 0 < 10)
      canonicalMatchedProtocol
    refine ⟨canonicalMatchedProtocol_full_control, htwenty.1, htwenty.2, ?_, ?_,
      htrue.1, htrue.2.1⟩
    · intro h hconf
      have hcol := any_confound_only_classifier_zero_causal_validity_under_five_controls
        (by omega : 0 < 10) canonicalMatchedProtocol_full_control hconf
      exact ⟨hcol.1, hcol.2.1⟩
    · intro h hord
      exact order_only_classifier_zero_causal_validity (by omega : 0 < 10)
        canonicalMatchedProtocol hord

end DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM
