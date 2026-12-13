import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import DDF.Foundations.DiscreteAffineDynamics

/-!
# Topological Segregation Amplification and Iterated-Learning Bottleneck Separation

Standalone mathematical formalization of two coupled transmission mechanisms:

## Part I: Pure Topological Segregation Amplification at Fixed Individual Sharing Kernel

Models a symmetric two-community regular stochastic block network with fixed
total degree `d > 0`, within-group degree `d_in = d * (1 + h) / 2`, cross-group
degree `d_out = d * (1 - h) / 2`, and segregation index `h ∈ [-1, 1]`. Every
individual node applies an identically fixed conditional forwarding kernel:
forward a congenial message with probability `q_plus` and an uncongenial
message with probability `q_minus` (`0 ≤ q_minus < q_plus ≤ 1`).

The exact `2 × 2` next-generation exposure matrix for a message congenial to
Group 1 is:
`exposureMatrix d h q_plus q_minus = !![d_in * q_plus, d_out * q_minus; d_out * q_plus, d_in * q_minus]`.

Core results proved in Part I:
1. **Exact Spectral Characterization (`perronEigenvector_spec`,
   `abs_eigenvalue_le_dominantEigenvalue`)**: The closed-form root
   `dominantEigenvalue d h q_plus q_minus = (tr(M) + √(tr(M)² - 4 det(M))) / 2`
   is realized by an explicit nonzero nonnegative Perron-Frobenius eigenvector
   and upper-bounds `|lam|` for every real eigenvalue `lam` of `M(h)`.
2. **Pure Topological Amplification (`segregation_strictly_increases_in_group_branching_and_spectral_radius`)**:
   Holding `(d, q_plus, q_minus)` strictly constant, raising segregation `h`
   preserves total degree `d_in + d_out = d` identically while strictly
   increasing within-group branching `d_in * q_plus`, exact matrix trace
   `tr(M(h))`, exact Perron-Frobenius spectral radius `dominantEigenvalue`, and
   (throughout the nonnegative-segregation regime `0 ≤ h₁ + h₂`) the exact
   2-hop in-group exposure `e₁ᵀ M(h)² e₁`.
3. **Topology-Only Epidemic Threshold Crossing (`criticalSegregation_phase_transition`,
   `topology_alone_crosses_epidemic_threshold`)**: Computes the exact critical
   segregation threshold `h_crit ∈ (0, 1)` separating subcritical decay
   (`dominantEigenvalue < 1`) from supercritical growth (`1 < dominantEigenvalue`),
   and exhibits explicit fixed individual parameters (`d = 2`, `q_plus = 3 / 4`,
   `q_minus = 1 / 8`, `h_crit = 1 / 4`) where the exact same individual
   forwarding kernel dies out exponentially at integration (`h = 0`) yet grows
   geometrically at rate `d * q_plus = 3 / 2 > 1` at segregation (`h = 1`).
4. **Exposure-vs-Uptake Decoupling (`exposure_reduction_does_not_entail_belief_shift`,
   `desegregation_without_uptake_yields_zero_belief_shift`,
   `belief_shifts_when_exposure_breaks_lockin`)**: Pairs exposure dynamics with
   both a dead-zone prior-lock-in uptake kernel (`gatedUptakeBelief`) and a
   precision-weighted Bayesian uptake kernel (`precisionUptakeBelief`), proving
   that reducing exposure (including via desegregation) yields identically zero
   belief shift whenever prior lock-in weight dominates uptake, and arbitrarily
   small shift in the smooth precision-weighted model as prior weight grows,
   while strictly shifting belief once exposure crosses the lock-in barrier.

## Part II: Iterated-Learning Bottleneck Degeneracy, Anti-Homonymy Compositional Emergence, and Canonical Anchor Stability

Models finite structured meaning and signal spaces `Fin a × Fin b`
(`a ≥ 2, b ≥ 2`), codes `L : Fin a × Fin b → Fin a × Fin b`, finite bottleneck
observation sets `K : Finset (Fin a × Fin b)`, and discrete-time iterated
transmission chains over `ℝ`.

Core results proved in Part II:
1. **Unconstrained Bottleneck Degenerate Collapse
   (`constant_code_reconstructible_from_single_sample_zero_expressivity`)**:
   The constant homonymous code class is uniquely reconstructible from a single
   observation (`K.card = 1`, exact threshold `K.Nonempty`) while collapsing all
   `a * b` distinct meanings to expressivity `1` and failing injectivity.
2. **Anti-Homonymy Eliminates Degenerate Collapse
   (`injectivity_rules_out_constant_collapse`)**: Imposing `Function.Injective L`
   strictly excludes every constant code while retaining all compositional
   product codes `L(i, j) = (f i, g j)` with full expressivity `a * b`.
3. **Linear vs. Multiplicative Bottleneck Separation
   (`compositional_linear_bottleneck_vs_holistic_quadratic`,
   `compositional_strictly_beats_holistic_for_all_ge_two`)**: An explicit
   cross-shaped bottleneck `crossBottleneck` of cardinality `a + b - 1` uniquely
   reconstructs every compositional product code (and every factorized product
   code), whereas holistic bijections `Fin a × Fin b ≃ Fin a × Fin b` are
   uniquely reconstructible from `K` if and only if `a * b - 1 ≤ K.card`
   (failing for every `K` with `K.card ≤ a * b - 2` by swapping two unobserved
   meanings via `Equiv.swap`). For all `a ≥ 2, b ≥ 2`, `a + b - 1 < a * b - 1`
   holds iff `1 < (a - 1) * (b - 1)`, and along symmetric grids `a = b = n`,
   holistic bottleneck size eventually exceeds any constant multiple `C` of the
   compositional bottleneck size.
4. **Unanchored Prior Drift vs. Canonical Anchor Retention
   (`unanchored_chain_converges_to_prior_anchor_preserves_signal`)**: In the
   unanchored linear iterated chain `p_{t+1} = (1 - α) * p_t + α * p_prior`
   (`α ∈ (0, 1)`), initial deposit `p₀` decays exponentially as `(1 - α)^t` and
   every trajectory converges to `p_prior` regardless of `p₀`. Adding canonical
   anchor weight `β > 0` toward fixed `p₀` yields a stationary fixed point
   retaining permanent strictly positive weight `β / (α + β)` on `p₀`, keeping
   distinct initial deposits permanently separated and bounding every finite
   generation's signal retention fraction above the permanent retention floor
   `β / (α + β)`.

## Explicit Modeling Boundaries

- **Two-community regular block symmetry**: Part I assumes symmetric expected
  degree `d` across two equal-sized communities and homogeneous per-class
  forwarding probabilities `(q_plus, q_minus)`. Asymmetric community sizes,
  heavy-tailed degree heterogeneity, and finite-population depletion require
  higher-dimensional next-generation operators.
- **Exact deterministic bottleneck observability**: Part II models noiseless
  finite sample reconstruction on `Fin a × Fin b` and linear mean-field
  iterated-learning chains in `ℝ`. Stochastic sampling noise and nonlinear
  hypothesis-space Bayesian posteriors require probabilistic concentration
  extensions.
-/

namespace DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck

open Filter
open DDF.Foundations.DiscreteAffineDynamics
open scoped Matrix Topology

/-! ## Part I: Pure Topological Segregation Amplification at Fixed Individual Sharing Kernel -/

section TopologicalSegregation

noncomputable section

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl
  | _ + 2, hv => omega

/-- Expected within-group degree in a symmetric two-community regular block
network of total degree `d` and segregation index `h ∈ [-1, 1]`. -/
def withinDegree (d h : ℝ) : ℝ :=
  d * (1 + h) / 2

/-- Expected cross-group degree in a symmetric two-community regular block
network of total degree `d` and segregation index `h ∈ [-1, 1]`. -/
def crossDegree (d h : ℝ) : ℝ :=
  d * (1 - h) / 2

/-- Total expected degree is identically invariant across all segregation levels
`h`: rewiring preserves degree `d_in + d_out = d`. -/
theorem withinDegree_add_crossDegree (d h : ℝ) :
    withinDegree d h + crossDegree d h = d := by
  dsimp only [withinDegree, crossDegree]
  ring

/-- Within-group degree is nonnegative whenever `d > 0` and `-1 ≤ h`. -/
theorem withinDegree_nonneg {d h : ℝ} (hd : 0 < d) (hh : -1 ≤ h) :
    0 ≤ withinDegree d h := by
  dsimp only [withinDegree]
  nlinarith

/-- Cross-group degree is nonnegative whenever `d > 0` and `h ≤ 1`. -/
theorem crossDegree_nonneg {d h : ℝ} (hd : 0 < d) (hh : h ≤ 1) :
    0 ≤ crossDegree d h := by
  dsimp only [crossDegree]
  nlinarith

/-- Within-group single-hop branching factor for a congenial message forwarded
with probability `q_plus`. -/
def inGroupBranching (d h q_plus : ℝ) : ℝ :=
  withinDegree d h * q_plus

/-- Exact `2 × 2` next-generation exposure matrix `M(h)` for a message
congenial to Group 1 (index `0`) and uncongenial to Group 2 (index `1`), with
fixed individual forwarding kernel `(q_plus, q_minus)`. -/
def exposureMatrix (d h q_plus q_minus : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![withinDegree d h * q_plus, crossDegree d h * q_minus;
     crossDegree d h * q_plus,  withinDegree d h * q_minus]

@[simp]
theorem exposureMatrix_00 (d h q_plus q_minus : ℝ) :
    exposureMatrix d h q_plus q_minus 0 0 = withinDegree d h * q_plus := rfl

@[simp]
theorem exposureMatrix_01 (d h q_plus q_minus : ℝ) :
    exposureMatrix d h q_plus q_minus 0 1 = crossDegree d h * q_minus := rfl

@[simp]
theorem exposureMatrix_10 (d h q_plus q_minus : ℝ) :
    exposureMatrix d h q_plus q_minus 1 0 = crossDegree d h * q_plus := rfl

@[simp]
theorem exposureMatrix_11 (d h q_plus q_minus : ℝ) :
    exposureMatrix d h q_plus q_minus 1 1 = withinDegree d h * q_minus := rfl

/-- Exact trace of the `2 × 2` next-generation exposure matrix `M(h)`. -/
theorem trace_exposureMatrix (d h q_plus q_minus : ℝ) :
    Matrix.trace (exposureMatrix d h q_plus q_minus) =
      d * ((1 + h) / 2) * (q_plus + q_minus) := by
  dsimp only [exposureMatrix, withinDegree]
  rw [Matrix.trace_fin_two_of]
  ring

/-- Exact determinant of the `2 × 2` next-generation exposure matrix `M(h)`. -/
theorem det_exposureMatrix (d h q_plus q_minus : ℝ) :
    Matrix.det (exposureMatrix d h q_plus q_minus) =
      d ^ 2 * h * q_plus * q_minus := by
  dsimp only [exposureMatrix, withinDegree, crossDegree]
  rw [Matrix.det_fin_two_of]
  ring

/-- Standard first basis vector `e₁ = ![1, 0]` indexing Group 1. -/
def group1Basis : Fin 2 → ℝ := ![1, 0]

/-- Exact 2-hop in-group exposure `(M(h)²)₀₀ = e₁ᵀ M(h)² e₁`. -/
def twoHopInGroupExposure (d h q_plus q_minus : ℝ) : ℝ :=
  (exposureMatrix d h q_plus q_minus * exposureMatrix d h q_plus q_minus) 0 0

/-- `twoHopInGroupExposure` equals the quadratic form `e₁ᵀ M(h)² e₁`. -/
theorem twoHopInGroupExposure_eq_quadForm (d h q_plus q_minus : ℝ) :
    twoHopInGroupExposure d h q_plus q_minus =
      group1Basis ⬝ᵥ
        ((exposureMatrix d h q_plus q_minus * exposureMatrix d h q_plus q_minus) *ᵥ
          group1Basis) := by
  have hb0 : group1Basis 0 = 1 := rfl
  have hb1 : group1Basis 1 = 0 := rfl
  dsimp only [twoHopInGroupExposure]
  rw [Matrix.vec2_dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1]
  ring

/-- Exact closed form of 2-hop in-group exposure `e₁ᵀ M(h)² e₁`. -/
theorem twoHopInGroupExposure_closed_form (d h q_plus q_minus : ℝ) :
    twoHopInGroupExposure d h q_plus q_minus =
      (d ^ 2 / 4) * q_plus * ((1 + h) ^ 2 * q_plus + (1 - h) ^ 2 * q_minus) := by
  dsimp only [twoHopInGroupExposure]
  rw [Matrix.mul_apply, Fin.sum_univ_two,
    exposureMatrix_00, exposureMatrix_01, exposureMatrix_10]
  dsimp only [withinDegree, crossDegree]
  ring

/-- Exact monotonicity characterization of 2-hop in-group exposure for `h₁ < h₂`:
it strictly increases iff `0 < 2 * (q_plus - q_minus) + (h₁ + h₂) * (q_plus + q_minus)`.
In particular, it strictly increases throughout the nonnegative-segregation
regime `0 ≤ h₁ + h₂` (including all `0 ≤ h₁ < h₂ ≤ 1`). -/
theorem twoHopInGroupExposure_strictMono_iff
    {d h₁ h₂ q_plus q_minus : ℝ} (hd : 0 < d) (hqp : 0 < q_plus) (hh : h₁ < h₂) :
    twoHopInGroupExposure d h₁ q_plus q_minus <
        twoHopInGroupExposure d h₂ q_plus q_minus ↔
      0 < 2 * (q_plus - q_minus) + (h₁ + h₂) * (q_plus + q_minus) := by
  rw [twoHopInGroupExposure_closed_form, twoHopInGroupExposure_closed_form]
  have hdiff :
      (d ^ 2 / 4) * q_plus * ((1 + h₂) ^ 2 * q_plus + (1 - h₂) ^ 2 * q_minus) -
        (d ^ 2 / 4) * q_plus * ((1 + h₁) ^ 2 * q_plus + (1 - h₁) ^ 2 * q_minus) =
      (d ^ 2 / 4) * q_plus * (h₂ - h₁) *
        (2 * (q_plus - q_minus) + (h₁ + h₂) * (q_plus + q_minus)) := by
    ring
  have hfac : 0 < (d ^ 2 / 4) * q_plus * (h₂ - h₁) := by
    have hd2 : 0 < d ^ 2 / 4 := div_pos (sq_pos_of_pos hd) (by norm_num)
    exact mul_pos (mul_pos hd2 hqp) (sub_pos.mpr hh)
  constructor
  · intro hlt
    have hpos :
        0 < (d ^ 2 / 4) * q_plus * (h₂ - h₁) *
          (2 * (q_plus - q_minus) + (h₁ + h₂) * (q_plus + q_minus)) := by
      linarith
    exact pos_of_mul_pos_right hpos (le_of_lt hfac)
  · intro hbr
    have hpos :
        0 < (d ^ 2 / 4) * q_plus * (h₂ - h₁) *
          (2 * (q_plus - q_minus) + (h₁ + h₂) * (q_plus + q_minus)) :=
      mul_pos hfac hbr
    linarith

/-- Characteristic polynomial `λ² - tr(M(h)) λ + det(M(h))` of the exposure
matrix `M(h)`. -/
def charPoly (d h q_plus q_minus lam : ℝ) : ℝ :=
  lam ^ 2 - Matrix.trace (exposureMatrix d h q_plus q_minus) * lam +
    Matrix.det (exposureMatrix d h q_plus q_minus)

/-- Spectral discriminant `tr(M(h))² - 4 det(M(h))` of the exposure matrix
`M(h)`. -/
def spectralDisc (d h q_plus q_minus : ℝ) : ℝ :=
  Matrix.trace (exposureMatrix d h q_plus q_minus) ^ 2 -
    4 * Matrix.det (exposureMatrix d h q_plus q_minus)

/-- Exact dominant (Perron-Frobenius) eigenvalue of `M(h)`. -/
def dominantEigenvalue (d h q_plus q_minus : ℝ) : ℝ :=
  (Matrix.trace (exposureMatrix d h q_plus q_minus) +
    Real.sqrt (spectralDisc d h q_plus q_minus)) / 2

/-- Exact secondary eigenvalue of `M(h)`. -/
def minorEigenvalue (d h q_plus q_minus : ℝ) : ℝ :=
  (Matrix.trace (exposureMatrix d h q_plus q_minus) -
    Real.sqrt (spectralDisc d h q_plus q_minus)) / 2

/-- Sum-of-squares form of the spectral discriminant, proving reality of all
eigenvalues for nonnegative forwarding rates. -/
theorem spectralDisc_eq_sum_sq (d h q_plus q_minus : ℝ) :
    spectralDisc d h q_plus q_minus =
      (withinDegree d h * (q_plus - q_minus)) ^ 2 +
        4 * crossDegree d h ^ 2 * q_plus * q_minus := by
  dsimp only [spectralDisc]
  rw [trace_exposureMatrix, det_exposureMatrix]
  dsimp only [withinDegree, crossDegree]
  ring

/-- The spectral discriminant is always nonnegative when forwarding probabilities
are nonnegative. -/
theorem spectralDisc_nonneg (d h q_plus q_minus : ℝ)
    (hqm : 0 ≤ q_minus) (hqp : 0 ≤ q_plus) :
    0 ≤ spectralDisc d h q_plus q_minus := by
  rw [spectralDisc_eq_sum_sq]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hqp) hqm)

/-- Exact factorization of `charPoly` over its two real eigenvalues. -/
theorem charPoly_factor (d h q_plus q_minus lam : ℝ)
    (hqm : 0 ≤ q_minus) (hqp : 0 ≤ q_plus) :
    charPoly d h q_plus q_minus lam =
      (lam - dominantEigenvalue d h q_plus q_minus) *
        (lam - minorEigenvalue d h q_plus q_minus) := by
  have hdisc : 0 ≤ spectralDisc d h q_plus q_minus :=
    spectralDisc_nonneg d h q_plus q_minus hqm hqp
  have hsq : Real.sqrt (spectralDisc d h q_plus q_minus) ^ 2 =
      spectralDisc d h q_plus q_minus :=
    Real.sq_sqrt hdisc
  have hprod :
      (lam - dominantEigenvalue d h q_plus q_minus) *
        (lam - minorEigenvalue d h q_plus q_minus) =
      lam ^ 2 - Matrix.trace (exposureMatrix d h q_plus q_minus) * lam +
        (Matrix.trace (exposureMatrix d h q_plus q_minus) ^ 2 -
          Real.sqrt (spectralDisc d h q_plus q_minus) ^ 2) / 4 := by
    dsimp only [dominantEigenvalue, minorEigenvalue]
    ring
  rw [hprod, hsq]
  dsimp only [charPoly, spectralDisc]
  ring

/-- `dominantEigenvalue` is a root of the characteristic polynomial of `M(h)`. -/
theorem charPoly_dominantEigenvalue (d h q_plus q_minus : ℝ)
    (hqm : 0 ≤ q_minus) (hqp : 0 ≤ q_plus) :
    charPoly d h q_plus q_minus (dominantEigenvalue d h q_plus q_minus) = 0 := by
  rw [charPoly_factor d h q_plus q_minus _ hqm hqp, sub_self, zero_mul]

/-- The minor eigenvalue never exceeds the dominant eigenvalue. -/
theorem minorEigenvalue_le_dominantEigenvalue (d h q_plus q_minus : ℝ) :
    minorEigenvalue d h q_plus q_minus ≤ dominantEigenvalue d h q_plus q_minus := by
  dsimp only [minorEigenvalue, dominantEigenvalue]
  have hsq : 0 ≤ Real.sqrt (spectralDisc d h q_plus q_minus) := Real.sqrt_nonneg _
  linarith

/-- Any point `x` at which the monic characteristic quadratic is strictly
negative lies strictly between the minor and dominant eigenvalues. -/
private theorem charPoly_neg_implies_between
    {d h q_plus q_minus x : ℝ} (hqm : 0 ≤ q_minus) (hqp : 0 ≤ q_plus)
    (hneg : charPoly d h q_plus q_minus x < 0) :
    minorEigenvalue d h q_plus q_minus < x ∧
      x < dominantEigenvalue d h q_plus q_minus := by
  rw [charPoly_factor d h q_plus q_minus x hqm hqp] at hneg
  have hle : minorEigenvalue d h q_plus q_minus ≤
      dominantEigenvalue d h q_plus q_minus :=
    minorEigenvalue_le_dominantEigenvalue d h q_plus q_minus
  constructor
  · by_contra hleMin
    have hxMin : x ≤ minorEigenvalue d h q_plus q_minus := not_lt.mp hleMin
    have h1 : x - dominantEigenvalue d h q_plus q_minus ≤ 0 := by linarith
    have h2 : x - minorEigenvalue d h q_plus q_minus ≤ 0 := by linarith
    have hnn : 0 ≤ (x - dominantEigenvalue d h q_plus q_minus) *
        (x - minorEigenvalue d h q_plus q_minus) :=
      mul_nonneg_of_nonpos_of_nonpos h1 h2
    linarith
  · by_contra hgeMax
    have hxMax : dominantEigenvalue d h q_plus q_minus ≤ x := not_lt.mp hgeMax
    have h1 : 0 ≤ x - dominantEigenvalue d h q_plus q_minus := by linarith
    have h2 : 0 ≤ x - minorEigenvalue d h q_plus q_minus := by linarith
    have hnn : 0 ≤ (x - dominantEigenvalue d h q_plus q_minus) *
        (x - minorEigenvalue d h q_plus q_minus) :=
      mul_nonneg h1 h2
    linarith

/-- Every real eigenvalue of `M(h)` (admitting a nonzero eigenvector `v`) is a
root of `charPoly`. -/
theorem charPoly_eq_zero_of_eigenvector
    {d h q_plus q_minus lam : ℝ} {v : Fin 2 → ℝ}
    (hv : v ≠ 0)
    (heig : exposureMatrix d h q_plus q_minus *ᵥ v = lam • v) :
    charPoly d h q_plus q_minus lam = 0 := by
  have hrow0 :
      withinDegree d h * q_plus * v 0 + crossDegree d h * q_minus * v 1 =
        lam * v 0 := by
    have h0 := congrFun heig 0
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
      exposureMatrix_00, exposureMatrix_01] at h0
    simpa only [Pi.smul_apply, smul_eq_mul] using h0
  have hrow1 :
      crossDegree d h * q_plus * v 0 + withinDegree d h * q_minus * v 1 =
        lam * v 1 := by
    have h1 := congrFun heig 1
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
      exposureMatrix_10, exposureMatrix_11] at h1
    simpa only [Pi.smul_apply, smul_eq_mul] using h1
  have hchar_eq :
      charPoly d h q_plus q_minus lam =
        (withinDegree d h * q_plus - lam) * (withinDegree d h * q_minus - lam) -
          (crossDegree d h * q_minus) * (crossDegree d h * q_plus) := by
    dsimp only [charPoly]
    rw [trace_exposureMatrix, det_exposureMatrix]
    dsimp only [withinDegree, crossDegree]
    ring
  have hmul0 : charPoly d h q_plus q_minus lam * v 0 = 0 := by
    rw [hchar_eq]
    have hcomb :
        ((withinDegree d h * q_plus - lam) * (withinDegree d h * q_minus - lam) -
          (crossDegree d h * q_minus) * (crossDegree d h * q_plus)) * v 0 =
        (withinDegree d h * q_minus - lam) *
          (withinDegree d h * q_plus * v 0 + crossDegree d h * q_minus * v 1 - lam * v 0) -
        (crossDegree d h * q_minus) *
          (crossDegree d h * q_plus * v 0 + withinDegree d h * q_minus * v 1 - lam * v 1) := by
      ring
    rw [hcomb, hrow0, hrow1, sub_self, sub_self]
    ring
  have hmul1 : charPoly d h q_plus q_minus lam * v 1 = 0 := by
    rw [hchar_eq]
    have hcomb :
        ((withinDegree d h * q_plus - lam) * (withinDegree d h * q_minus - lam) -
          (crossDegree d h * q_minus) * (crossDegree d h * q_plus)) * v 1 =
        (withinDegree d h * q_plus - lam) *
          (crossDegree d h * q_plus * v 0 + withinDegree d h * q_minus * v 1 - lam * v 1) -
        (crossDegree d h * q_plus) *
          (withinDegree d h * q_plus * v 0 + crossDegree d h * q_minus * v 1 - lam * v 0) := by
      ring
    rw [hcomb, hrow0, hrow1, sub_self, sub_self]
    ring
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      funext i
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hv0
      · exact hv1
    exact (mul_eq_zero.mp hmul1).resolve_right hv1
  · exact (mul_eq_zero.mp hmul0).resolve_right hv0

/-- Spectral radius upper bound: for every `d > 0`, `-1 ≤ h`, and
`0 ≤ q_minus < q_plus`, every real eigenvalue `lam` of `M(h)` satisfies
`|lam| ≤ dominantEigenvalue d h q_plus q_minus`. -/
theorem abs_eigenvalue_le_dominantEigenvalue
    {d h q_plus q_minus lam : ℝ} {v : Fin 2 → ℝ}
    (hd : 0 < d) (hh : -1 ≤ h) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hv : v ≠ 0) (heig : exposureMatrix d h q_plus q_minus *ᵥ v = lam • v) :
    |lam| ≤ dominantEigenvalue d h q_plus q_minus := by
  have hqp0 : 0 ≤ q_plus := le_of_lt (lt_of_le_of_lt hqm hqp)
  have hroot : charPoly d h q_plus q_minus lam = 0 :=
    charPoly_eq_zero_of_eigenvector hv heig
  rw [charPoly_factor d h q_plus q_minus lam hqm hqp0] at hroot
  have htr : 0 ≤ Matrix.trace (exposureMatrix d h q_plus q_minus) := by
    rw [trace_exposureMatrix]
    have h1 : 0 ≤ (1 + h) / 2 := by linarith
    have h2 : 0 ≤ q_plus + q_minus := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt hd) h1) h2
  have hsq : 0 ≤ Real.sqrt (spectralDisc d h q_plus q_minus) := Real.sqrt_nonneg _
  rcases mul_eq_zero.mp hroot with h1 | h2
  · have hlam : lam = dominantEigenvalue d h q_plus q_minus := sub_eq_zero.mp h1
    rw [hlam]
    dsimp only [dominantEigenvalue]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hlam : lam = minorEigenvalue d h q_plus q_minus := sub_eq_zero.mp h2
    rw [hlam]
    dsimp only [minorEigenvalue, dominantEigenvalue]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit nonnegative Perron-Frobenius eigenvector for `dominantEigenvalue`. -/
def perronEigenvector (d h q_plus q_minus : ℝ) : Fin 2 → ℝ :=
  ![dominantEigenvalue d h q_plus q_minus - withinDegree d h * q_minus,
    crossDegree d h * q_plus]

/-- Exact Perron-Frobenius realization: for all `d > 0`, `h ∈ [-1, 1]`, and
`0 ≤ q_minus < q_plus`, `perronEigenvector` is nonzero, componentwise
nonnegative, and an eigenvector of `M(h)` with eigenvalue
`dominantEigenvalue d h q_plus q_minus`. -/
theorem perronEigenvector_spec
    {d h q_plus q_minus : ℝ} (hd : 0 < d) (hh1 : -1 ≤ h) (hh2 : h ≤ 1)
    (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus) :
    perronEigenvector d h q_plus q_minus ≠ 0 ∧
    (∀ i : Fin 2, 0 ≤ perronEigenvector d h q_plus q_minus i) ∧
    exposureMatrix d h q_plus q_minus *ᵥ perronEigenvector d h q_plus q_minus =
      dominantEigenvalue d h q_plus q_minus • perronEigenvector d h q_plus q_minus := by
  have hqpPos : 0 < q_plus := lt_of_le_of_lt hqm hqp
  have hdin : 0 ≤ withinDegree d h := withinDegree_nonneg hd hh1
  have hdout : 0 ≤ crossDegree d h := crossDegree_nonneg hd hh2
  have hsqNonneg : 0 ≤ Real.sqrt (spectralDisc d h q_plus q_minus) := Real.sqrt_nonneg _
  have hp0 : perronEigenvector d h q_plus q_minus 0 =
      dominantEigenvalue d h q_plus q_minus - withinDegree d h * q_minus := rfl
  have hp1 : perronEigenvector d h q_plus q_minus 1 =
      crossDegree d h * q_plus := rfl
  have hv0_eq :
      perronEigenvector d h q_plus q_minus 0 =
        (withinDegree d h * (q_plus - q_minus) +
          Real.sqrt (spectralDisc d h q_plus q_minus)) / 2 := by
    rw [hp0]
    dsimp only [dominantEigenvalue]
    rw [trace_exposureMatrix]
    dsimp only [withinDegree]
    ring
  have hv0_nonneg : 0 ≤ perronEigenvector d h q_plus q_minus 0 := by
    rw [hv0_eq]
    have hterm : 0 ≤ withinDegree d h * (q_plus - q_minus) :=
      mul_nonneg hdin (sub_nonneg.mpr (le_of_lt hqp))
    linarith
  have hv1_nonneg : 0 ≤ perronEigenvector d h q_plus q_minus 1 := by
    rw [hp1]
    exact mul_nonneg hdout (le_of_lt hqpPos)
  have hne : perronEigenvector d h q_plus q_minus ≠ 0 := by
    by_cases hbot : h = -1
    · intro hzero
      have h1 : crossDegree d h * q_plus = 0 := congrFun hzero 1
      rw [hbot] at h1
      dsimp only [crossDegree] at h1
      have hpos : 0 < d * (1 - (-1 : ℝ)) / 2 * q_plus := by
        have hsimp : d * (1 - (-1 : ℝ)) / 2 * q_plus = d * q_plus := by ring
        rw [hsimp]
        exact mul_pos hd hqpPos
      linarith
    · have hhGt : -1 < h := lt_of_le_of_ne hh1 (Ne.symm hbot)
      have hdinPos : 0 < withinDegree d h := by
        dsimp only [withinDegree]
        have h1ph : 0 < 1 + h := by linarith
        exact div_pos (mul_pos hd h1ph) (by norm_num)
      have hv0Pos : 0 < perronEigenvector d h q_plus q_minus 0 := by
        rw [hv0_eq]
        have hterm : 0 < withinDegree d h * (q_plus - q_minus) :=
          mul_pos hdinPos (sub_pos.mpr hqp)
        linarith
      intro hzero
      have h0 : perronEigenvector d h q_plus q_minus 0 = 0 := congrFun hzero 0
      linarith
  have hnonneg : ∀ i : Fin 2, 0 ≤ perronEigenvector d h q_plus q_minus i := by
    intro i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · exact hv0_nonneg
    · exact hv1_nonneg
  have heig :
      exposureMatrix d h q_plus q_minus *ᵥ perronEigenvector d h q_plus q_minus =
        dominantEigenvalue d h q_plus q_minus • perronEigenvector d h q_plus q_minus := by
    have hroot : charPoly d h q_plus q_minus (dominantEigenvalue d h q_plus q_minus) = 0 :=
      charPoly_dominantEigenvalue d h q_plus q_minus hqm (le_of_lt hqpPos)
    dsimp only [charPoly] at hroot
    rw [trace_exposureMatrix, det_exposureMatrix] at hroot
    funext i
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
        exposureMatrix_00, exposureMatrix_01, Pi.smul_apply, smul_eq_mul, hp0, hp1]
      have halg :
          withinDegree d h * q_plus *
            (dominantEigenvalue d h q_plus q_minus - withinDegree d h * q_minus) +
            crossDegree d h * q_minus * (crossDegree d h * q_plus) -
          dominantEigenvalue d h q_plus q_minus *
            (dominantEigenvalue d h q_plus q_minus - withinDegree d h * q_minus) =
          -(dominantEigenvalue d h q_plus q_minus ^ 2 -
            d * ((1 + h) / 2) * (q_plus + q_minus) *
              dominantEigenvalue d h q_plus q_minus +
            d ^ 2 * h * q_plus * q_minus) := by
        dsimp only [withinDegree, crossDegree]
        ring
      linarith
    · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
        exposureMatrix_10, exposureMatrix_11, Pi.smul_apply, smul_eq_mul, hp0, hp1]
      ring
  exact ⟨hne, hnonneg, heig⟩

/-- Exact closed form of the dominant eigenvalue at full integration (`h = 0`):
the unweighted average `d * (q_plus + q_minus) / 2`. -/
theorem dominantEigenvalue_at_zero {d q_plus q_minus : ℝ}
    (hd : 0 < d) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus) :
    dominantEigenvalue d 0 q_plus q_minus = d * (q_plus + q_minus) / 2 := by
  dsimp only [dominantEigenvalue, spectralDisc]
  rw [trace_exposureMatrix, det_exposureMatrix]
  have htr : 0 ≤ d * ((1 + 0) / 2) * (q_plus + q_minus) := by
    have hsum : 0 ≤ q_plus + q_minus := by linarith
    have hhalf : (0 : ℝ) ≤ (1 + 0) / 2 := by norm_num
    exact mul_nonneg (mul_nonneg (le_of_lt hd) hhalf) hsum
  have hdisc :
      (d * ((1 + 0) / 2) * (q_plus + q_minus)) ^ 2 -
        4 * (d ^ 2 * 0 * q_plus * q_minus) =
      (d * ((1 + 0) / 2) * (q_plus + q_minus)) ^ 2 := by
    ring
  rw [hdisc, Real.sqrt_sq htr]
  ring

/-- Exact closed form of the dominant eigenvalue at full segregation (`h = 1`):
the pure in-group branching factor `d * q_plus`. -/
theorem dominantEigenvalue_at_one {d q_plus q_minus : ℝ}
    (hd : 0 < d) (hqp : q_minus < q_plus) :
    dominantEigenvalue d 1 q_plus q_minus = d * q_plus := by
  dsimp only [dominantEigenvalue]
  rw [trace_exposureMatrix, spectralDisc_eq_sum_sq]
  dsimp only [withinDegree, crossDegree]
  have hnn : 0 ≤ d * (q_plus - q_minus) :=
    mul_nonneg (le_of_lt hd) (sub_nonneg.mpr (le_of_lt hqp))
  have hdisc :
      (d * (1 + 1) / 2 * (q_plus - q_minus)) ^ 2 +
        4 * (d * (1 - 1) / 2) ^ 2 * q_plus * q_minus =
      (d * (q_plus - q_minus)) ^ 2 := by
    ring
  rw [hdisc, Real.sqrt_sq hnn]
  ring

/-- Exact closed form of the dominant eigenvalue when uncongenial forwarding is
zero (`q_minus = 0`). -/
theorem dominantEigenvalue_of_q_minus_zero {d h q_plus : ℝ}
    (hd : 0 < d) (hh : -1 ≤ h) (hqp : 0 < q_plus) :
    dominantEigenvalue d h q_plus 0 = d * ((1 + h) / 2) * q_plus := by
  dsimp only [dominantEigenvalue, spectralDisc]
  rw [trace_exposureMatrix, det_exposureMatrix]
  have htr : 0 ≤ d * ((1 + h) / 2) * (q_plus + 0) := by
    have h1 : 0 ≤ (1 + h) / 2 := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt hd) h1) (by linarith)
  have hdisc :
      (d * ((1 + h) / 2) * (q_plus + 0)) ^ 2 - 4 * (d ^ 2 * h * q_plus * 0) =
        (d * ((1 + h) / 2) * (q_plus + 0)) ^ 2 := by
    ring
  rw [hdisc, Real.sqrt_sq htr]
  ring

/-- Helper lemma (harmonic-mean barrier): whenever `d > 0` and
`0 < q_minus < q_plus`, the harmonic-mean level
`μ = 2 * d * q_plus * q_minus / (q_plus + q_minus)` strictly separates
`minorEigenvalue` and `dominantEigenvalue` at EVERY segregation index `h`. -/
private theorem harmonic_mean_strictly_between_eigenvalues
    {d h q_plus q_minus : ℝ} (hd : 0 < d) (hqm : 0 < q_minus) (hqp : q_minus < q_plus) :
    minorEigenvalue d h q_plus q_minus <
        2 * d * q_plus * q_minus / (q_plus + q_minus) ∧
      2 * d * q_plus * q_minus / (q_plus + q_minus) <
        dominantEigenvalue d h q_plus q_minus := by
  have hS : 0 < q_plus + q_minus := by linarith
  have hqpPos : 0 < q_plus := lt_trans hqm hqp
  have hP : 0 < q_plus * q_minus := mul_pos hqpPos hqm
  have hchar :
      charPoly d h q_plus q_minus (2 * d * q_plus * q_minus / (q_plus + q_minus)) =
      -(d ^ 2 * (q_plus * q_minus) * (q_plus - q_minus) ^ 2 / (q_plus + q_minus) ^ 2) := by
    dsimp only [charPoly]
    rw [trace_exposureMatrix, det_exposureMatrix]
    field_simp [hS.ne']
    ring
  have hpos :
      0 < d ^ 2 * (q_plus * q_minus) * (q_plus - q_minus) ^ 2 / (q_plus + q_minus) ^ 2 :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) hP) (sq_pos_of_pos (sub_pos.mpr hqp)))
      (sq_pos_of_pos hS)
  have hneg :
      charPoly d h q_plus q_minus (2 * d * q_plus * q_minus / (q_plus + q_minus)) < 0 := by
    linarith
  exact charPoly_neg_implies_between (le_of_lt hqm) (le_of_lt hqpPos) hneg

/-- Exact strict monotonicity of the Perron-Frobenius dominant eigenvalue in
segregation `h` across the entire domain `-1 ≤ h₁ < h₂` at fixed individual
forwarding parameters `(d, q_plus, q_minus)`. -/
theorem dominantEigenvalue_strictMono_in_h
    {d h₁ h₂ q_plus q_minus : ℝ} (hd : 0 < d)
    (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hh1 : -1 ≤ h₁) (hh : h₁ < h₂) :
    dominantEigenvalue d h₁ q_plus q_minus <
      dominantEigenvalue d h₂ q_plus q_minus := by
  have hqpPos : 0 < q_plus := lt_of_le_of_lt hqm hqp
  rcases eq_or_lt_of_le hqm with rfl | hqmPos
  · have hh2 : -1 ≤ h₂ := le_of_lt (lt_of_le_of_lt hh1 hh)
    rw [dominantEigenvalue_of_q_minus_zero hd hh1 hqpPos,
        dominantEigenvalue_of_q_minus_zero hd hh2 hqpPos]
    have hdiff :
        d * ((1 + h₂) / 2) * q_plus - d * ((1 + h₁) / 2) * q_plus =
          d * ((h₂ - h₁) / 2) * q_plus := by
      ring
    have hpos : 0 < d * ((h₂ - h₁) / 2) * q_plus :=
      mul_pos (mul_pos hd (div_pos (sub_pos.mpr hh) (by norm_num))) hqpPos
    linarith
  · have hS : 0 < q_plus + q_minus := by linarith
    let μ : ℝ := 2 * d * q_plus * q_minus / (q_plus + q_minus)
    let lam₁ : ℝ := dominantEigenvalue d h₁ q_plus q_minus
    have hmuLt : μ < lam₁ :=
      (harmonic_mean_strictly_between_eigenvalues (h := h₁) hd hqmPos hqp).2
    have hroot₁ : charPoly d h₁ q_plus q_minus lam₁ = 0 :=
      charPoly_dominantEigenvalue d h₁ q_plus q_minus (le_of_lt hqmPos) (le_of_lt hqpPos)
    have hdiff :
        charPoly d h₂ q_plus q_minus lam₁ - charPoly d h₁ q_plus q_minus lam₁ =
          -(d * (h₂ - h₁) * ((q_plus + q_minus) / 2) * (lam₁ - μ)) := by
      dsimp only [charPoly]
      rw [trace_exposureMatrix, trace_exposureMatrix, det_exposureMatrix, det_exposureMatrix]
      dsimp only [μ]
      field_simp [hS.ne']
      ring
    have hpos : 0 < d * (h₂ - h₁) * ((q_plus + q_minus) / 2) * (lam₁ - μ) :=
      mul_pos (mul_pos (mul_pos hd (sub_pos.mpr hh)) (div_pos hS (by norm_num)))
        (sub_pos.mpr hmuLt)
    have hneg₂ : charPoly d h₂ q_plus q_minus lam₁ < 0 := by
      linarith
    exact (charPoly_neg_implies_between (le_of_lt hqmPos) (le_of_lt hqpPos) hneg₂).2

/-- Theorem 1 (Pure Topological Segregation Amplification):
Holding fixed total degree `d > 0` and fixed individual conditional forwarding
kernel `0 ≤ q_minus < q_plus`, strictly raising network segregation from `h₁`
to `h₂` (`-1 ≤ h₁ < h₂ ≤ 1`):
1. Preserves total degree `d_in + d_out = d` identically at both `h₁` and `h₂`
   (with valid nonnegative cross-group degrees; within-group nonnegativity is
   given by `withinDegree_nonneg`).
2. Strictly increases the within-group branching factor `inGroupBranching`.
3. Strictly increases the exact exposure matrix trace `Matrix.trace (M(h))`.
4. Strictly increases the exact Perron-Frobenius dominant eigenvalue
   `dominantEigenvalue` (realized by a nonnegative eigenvector and bounding
   every real eigenvalue in magnitude).
5. Strictly increases exact 2-hop in-group exposure `e₁ᵀ M(h)² e₁` throughout
   the nonnegative-segregation regime `0 ≤ h₁ + h₂` (in particular for all
   `0 ≤ h₁ < h₂ ≤ 1`). -/
theorem segregation_strictly_increases_in_group_branching_and_spectral_radius
    {d h₁ h₂ q_plus q_minus : ℝ}
    (hd : 0 < d) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hh1 : -1 ≤ h₁) (hh : h₁ < h₂) (hh2 : h₂ ≤ 1) :
    (withinDegree d h₁ + crossDegree d h₁ = d ∧
      withinDegree d h₂ + crossDegree d h₂ = d ∧
      0 ≤ crossDegree d h₁ ∧ 0 ≤ crossDegree d h₂) ∧
    inGroupBranching d h₁ q_plus < inGroupBranching d h₂ q_plus ∧
    Matrix.trace (exposureMatrix d h₁ q_plus q_minus) <
      Matrix.trace (exposureMatrix d h₂ q_plus q_minus) ∧
    dominantEigenvalue d h₁ q_plus q_minus <
      dominantEigenvalue d h₂ q_plus q_minus ∧
    (0 ≤ h₁ + h₂ →
      twoHopInGroupExposure d h₁ q_plus q_minus <
        twoHopInGroupExposure d h₂ q_plus q_minus) := by
  have hqpPos : 0 < q_plus := lt_of_le_of_lt hqm hqp
  have hsumPos : 0 < q_plus + q_minus := by linarith
  have hh1Le : h₁ ≤ 1 := le_trans (le_of_lt hh) hh2
  refine ⟨⟨withinDegree_add_crossDegree d h₁, withinDegree_add_crossDegree d h₂,
    crossDegree_nonneg hd hh1Le, crossDegree_nonneg hd hh2⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [inGroupBranching, withinDegree]
    have hdiff :
        d * (1 + h₂) / 2 * q_plus - d * (1 + h₁) / 2 * q_plus =
          d * ((h₂ - h₁) / 2) * q_plus := by
      ring
    have hpos : 0 < d * ((h₂ - h₁) / 2) * q_plus :=
      mul_pos (mul_pos hd (div_pos (sub_pos.mpr hh) (by norm_num))) hqpPos
    linarith
  · rw [trace_exposureMatrix, trace_exposureMatrix]
    have hdiff :
        d * ((1 + h₂) / 2) * (q_plus + q_minus) -
          d * ((1 + h₁) / 2) * (q_plus + q_minus) =
        d * ((h₂ - h₁) / 2) * (q_plus + q_minus) := by
      ring
    have hpos : 0 < d * ((h₂ - h₁) / 2) * (q_plus + q_minus) :=
      mul_pos (mul_pos hd (div_pos (sub_pos.mpr hh) (by norm_num))) hsumPos
    linarith
  · exact dominantEigenvalue_strictMono_in_h hd hqm hqp hh1 hh
  · intro hsumH
    rw [twoHopInGroupExposure_strictMono_iff hd hqpPos hh]
    have h1 : 0 < 2 * (q_plus - q_minus) := by linarith
    have h2 : 0 ≤ (h₁ + h₂) * (q_plus + q_minus) :=
      mul_nonneg hsumH (le_of_lt hsumPos)
    linarith

/-- Exact critical segregation index `h_crit` at which the Perron-Frobenius
spectral radius `dominantEigenvalue d h q_plus q_minus` crosses unity. -/
def criticalSegregation (d q_plus q_minus : ℝ) : ℝ :=
  (1 - d * (q_plus + q_minus) / 2) /
    (d * (q_plus + q_minus) / 2 - d ^ 2 * q_plus * q_minus)

/-- Exact parametric phase-transition theorem: whenever fixed individual
parameters `(d, q_plus, q_minus)` are subcritical at full integration
(`d * (q_plus + q_minus) / 2 < 1`) and supercritical at full segregation
(`1 < d * q_plus`), there is a unique critical segregation threshold
`h_crit ∈ (0, 1)` where `dominantEigenvalue = 1`, strictly separating the
subcritical regime (`h < h_crit`) from the supercritical regime
(`h_crit < h`). -/
theorem criticalSegregation_phase_transition
    {d q_plus q_minus : ℝ} (hd : 0 < d) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hsub : d * (q_plus + q_minus) / 2 < 1) (hsup : 1 < d * q_plus) :
    0 < criticalSegregation d q_plus q_minus ∧
    criticalSegregation d q_plus q_minus < 1 ∧
    dominantEigenvalue d (criticalSegregation d q_plus q_minus) q_plus q_minus = 1 ∧
    (∀ h : ℝ, -1 ≤ h → h < criticalSegregation d q_plus q_minus →
      dominantEigenvalue d h q_plus q_minus < 1) ∧
    (∀ h : ℝ, criticalSegregation d q_plus q_minus < h →
      1 < dominantEigenvalue d h q_plus q_minus) := by
  have hqpPos : 0 < q_plus := lt_of_le_of_lt hqm hqp
  have hnum : 0 < 1 - d * (q_plus + q_minus) / 2 := sub_pos.mpr hsub
  have hdqmLt : d * q_minus < 1 := by
    have h1 : d * q_minus < d * (q_plus + q_minus) / 2 := by
      have hdiff : d * (q_plus + q_minus) / 2 - d * q_minus = d * (q_plus - q_minus) / 2 := by
        ring
      have hpos : 0 < d * (q_plus - q_minus) / 2 :=
        div_pos (mul_pos hd (sub_pos.mpr hqp)) (by norm_num)
      linarith
    linarith
  have hgap :
      (d * (q_plus + q_minus) / 2 - d ^ 2 * q_plus * q_minus) -
        (1 - d * (q_plus + q_minus) / 2) =
      (d * q_plus - 1) * (1 - d * q_minus) := by
    ring
  have hgapPos : 0 < (d * q_plus - 1) * (1 - d * q_minus) :=
    mul_pos (sub_pos.mpr hsup) (sub_pos.mpr hdqmLt)
  have hden : 0 < d * (q_plus + q_minus) / 2 - d ^ 2 * q_plus * q_minus := by
    linarith
  have hcritPos : 0 < criticalSegregation d q_plus q_minus :=
    div_pos hnum hden
  have hcritLt : criticalSegregation d q_plus q_minus < 1 := by
    dsimp only [criticalSegregation]
    rw [div_lt_one hden]
    linarith
  have hroot :
      charPoly d (criticalSegregation d q_plus q_minus) q_plus q_minus 1 = 0 := by
    let hc : ℝ := criticalSegregation d q_plus q_minus
    have hcmul :
        hc * (d * (q_plus + q_minus) / 2 - d ^ 2 * q_plus * q_minus) =
          1 - d * (q_plus + q_minus) / 2 :=
      div_mul_cancel₀ _ hden.ne'
    change charPoly d hc q_plus q_minus 1 = 0
    dsimp only [charPoly]
    rw [trace_exposureMatrix, det_exposureMatrix]
    have halg :
        (1 : ℝ) ^ 2 - d * ((1 + hc) / 2) * (q_plus + q_minus) * 1 +
          d ^ 2 * hc * q_plus * q_minus =
        (1 - d * (q_plus + q_minus) / 2) -
          hc * (d * (q_plus + q_minus) / 2 - d ^ 2 * q_plus * q_minus) := by
      ring
    rw [halg, hcmul, sub_self]
  rw [charPoly_factor d (criticalSegregation d q_plus q_minus) q_plus q_minus 1
    hqm (le_of_lt hqpPos)] at hroot
  have hminLt : minorEigenvalue d (criticalSegregation d q_plus q_minus) q_plus q_minus < 1 := by
    rcases eq_or_lt_of_le hqm with rfl | hqmPos
    · dsimp only [minorEigenvalue, spectralDisc]
      rw [trace_exposureMatrix, det_exposureMatrix]
      have htr :
          0 ≤ d * ((1 + criticalSegregation d q_plus 0) / 2) * (q_plus + 0) := by
        have h1 : 0 ≤ (1 + criticalSegregation d q_plus 0) / 2 := by linarith
        exact mul_nonneg (mul_nonneg (le_of_lt hd) h1) (by linarith)
      have hdisc :
          (d * ((1 + criticalSegregation d q_plus 0) / 2) * (q_plus + 0)) ^ 2 -
            4 * (d ^ 2 * criticalSegregation d q_plus 0 * q_plus * 0) =
          (d * ((1 + criticalSegregation d q_plus 0) / 2) * (q_plus + 0)) ^ 2 := by
        ring
      rw [hdisc, Real.sqrt_sq htr]
      linarith
    · have hS : 0 < q_plus + q_minus := by linarith
      have hltMu :
          minorEigenvalue d (criticalSegregation d q_plus q_minus) q_plus q_minus <
            2 * d * q_plus * q_minus / (q_plus + q_minus) :=
        (harmonic_mean_strictly_between_eigenvalues
          (h := criticalSegregation d q_plus q_minus) hd hqmPos hqp).1
      have hmuLeAm :
          2 * d * q_plus * q_minus / (q_plus + q_minus) < d * (q_plus + q_minus) / 2 := by
        have hdiff :
            d * (q_plus + q_minus) / 2 - 2 * d * q_plus * q_minus / (q_plus + q_minus) =
              d * (q_plus - q_minus) ^ 2 / (2 * (q_plus + q_minus)) := by
          field_simp [hS.ne']
          ring
        have hpos : 0 < d * (q_plus - q_minus) ^ 2 / (2 * (q_plus + q_minus)) :=
          div_pos (mul_pos hd (sq_pos_of_pos (sub_pos.mpr hqp))) (by linarith)
        linarith
      linarith
  have hdomEq :
      dominantEigenvalue d (criticalSegregation d q_plus q_minus) q_plus q_minus = 1 := by
    rcases mul_eq_zero.mp hroot with h1 | h2
    · linarith
    · linarith
  refine ⟨hcritPos, hcritLt, hdomEq, ?_, ?_⟩
  · intro h hh1 hhLt
    rw [← hdomEq]
    exact dominantEigenvalue_strictMono_in_h hd hqm hqp hh1 hhLt
  · intro h hhGt
    rw [← hdomEq]
    exact dominantEigenvalue_strictMono_in_h hd hqm hqp (by linarith) hhGt

/-- Rank-1 exact squaring law of the exposure matrix at integration (`h = 0`). -/
theorem exposureMatrix_zero_sq (d q_plus q_minus : ℝ) :
    exposureMatrix d 0 q_plus q_minus * exposureMatrix d 0 q_plus q_minus =
      (d * (q_plus + q_minus) / 2) • exposureMatrix d 0 q_plus q_minus := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [exposureMatrix_00, exposureMatrix_01, exposureMatrix_10]
    dsimp only [withinDegree, crossDegree]
    ring
  · rw [exposureMatrix_00, exposureMatrix_01, exposureMatrix_11]
    dsimp only [withinDegree, crossDegree]
    ring
  · rw [exposureMatrix_10, exposureMatrix_00, exposureMatrix_11]
    dsimp only [withinDegree, crossDegree]
    ring
  · rw [exposureMatrix_10, exposureMatrix_01, exposureMatrix_11]
    dsimp only [withinDegree, crossDegree]
    ring

/-- Exact multi-generation exposure power at integration (`h = 0`): decays
geometrically at rate `d * (q_plus + q_minus) / 2`. -/
theorem exposureMatrix_zero_pow (d q_plus q_minus : ℝ) (n : ℕ) :
    exposureMatrix d 0 q_plus q_minus ^ (n + 1) =
      (d * (q_plus + q_minus) / 2) ^ n • exposureMatrix d 0 q_plus q_minus := by
  induction n with
  | zero =>
    rw [Nat.zero_add, pow_one, pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ (exposureMatrix d 0 q_plus q_minus) (k + 1), ih, Matrix.smul_mul,
      exposureMatrix_zero_sq, smul_smul, pow_succ (d * (q_plus + q_minus) / 2) k]

/-- Exact multi-generation exposure power at full segregation (`h = 1`): pure
diagonal geometric growth `(d * q_plus)^n` inside Group 1. -/
theorem exposureMatrix_one_pow (d q_plus q_minus : ℝ) (n : ℕ) :
    exposureMatrix d 1 q_plus q_minus ^ n =
      !![(d * q_plus) ^ n, 0; 0, (d * q_minus) ^ n] := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ (exposureMatrix d 1 q_plus q_minus) k, ih]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [exposureMatrix_00, exposureMatrix_10, pow_succ (d * q_plus) k]
      change (d * q_plus) ^ k * (withinDegree d 1 * q_plus) + 0 * (crossDegree d 1 * q_plus) =
        (d * q_plus) ^ k * (d * q_plus)
      dsimp only [withinDegree, crossDegree]
      ring
    · rw [exposureMatrix_01, exposureMatrix_11]
      change (d * q_plus) ^ k * (crossDegree d 1 * q_minus) + 0 * (withinDegree d 1 * q_minus) = 0
      dsimp only [withinDegree, crossDegree]
      ring
    · rw [exposureMatrix_00, exposureMatrix_10]
      change 0 * (withinDegree d 1 * q_plus) + (d * q_minus) ^ k * (crossDegree d 1 * q_plus) = 0
      dsimp only [withinDegree, crossDegree]
      ring
    · rw [exposureMatrix_01, exposureMatrix_11, pow_succ (d * q_minus) k]
      change 0 * (crossDegree d 1 * q_minus) + (d * q_minus) ^ k * (withinDegree d 1 * q_minus) =
        (d * q_minus) ^ k * (d * q_minus)
      dsimp only [withinDegree, crossDegree]
      ring

/-- Theorem 2 (Supercritical Phase Crossing Purely via Topology):
There exist fixed, valid individual sharing parameters `(d, q_plus, q_minus)`
(`d = 2`, `q_plus = 3 / 4`, `q_minus = 1 / 8`) such that, without altering any
individual's sharing propensity:
1. At integration (`h = 0`), the congenial message is strictly subcritical
   (`inGroupBranching < 1`, `dominantEigenvalue < 1`), and multi-hop Group-1
   exposure decays exponentially to `0`.
2. At full segregation (`h = 1`), the exact same individual kernel is strictly
   supercritical (`1 < inGroupBranching`, `1 < dominantEigenvalue`), and
   multi-hop Group-1 exposure grows geometrically as `(3 / 2)^n`.
3. The exact critical segregation threshold is `h_crit = 1 / 4 ∈ (0, 1)`. -/
theorem topology_alone_crosses_epidemic_threshold :
    ∃ (d q_plus q_minus : ℝ),
      0 < d ∧ 0 ≤ q_minus ∧ q_minus < q_plus ∧ q_plus ≤ 1 ∧
      inGroupBranching d 0 q_plus < 1 ∧
      dominantEigenvalue d 0 q_plus q_minus < 1 ∧
      Tendsto (fun n : ℕ => ((exposureMatrix d 0 q_plus q_minus) ^ (n + 1)) 0 0)
        atTop (𝓝 0) ∧
      1 < inGroupBranching d 1 q_plus ∧
      1 < dominantEigenvalue d 1 q_plus q_minus ∧
      (∀ n : ℕ, ((exposureMatrix d 1 q_plus q_minus) ^ n) 0 0 = (d * q_plus) ^ n) ∧
      criticalSegregation d q_plus q_minus = 1 / 4 ∧
      dominantEigenvalue d (1 / 4) q_plus q_minus = 1 := by
  refine ⟨2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [inGroupBranching, withinDegree]
    norm_num
  · rw [dominantEigenvalue_at_zero (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have hfun :
        (fun n : ℕ => ((exposureMatrix 2 0 (3 / 4) (1 / 8)) ^ (n + 1)) 0 0) =
          fun n : ℕ => ((7 / 8 : ℝ) ^ n) * (3 / 4 : ℝ) := by
      funext n
      rw [exposureMatrix_zero_pow, Matrix.smul_apply, smul_eq_mul, exposureMatrix_00]
      dsimp only [withinDegree]
      have hbase : (2 : ℝ) * (3 / 4 + 1 / 8) / 2 = 7 / 8 := by norm_num
      have hentry : (2 : ℝ) * (1 + 0) / 2 * (3 / 4) = 3 / 4 := by norm_num
      rw [hbase, hentry]
    rw [hfun]
    have hpow : Tendsto (fun n : ℕ => (7 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow.mul_const (3 / 4 : ℝ)
  · dsimp only [inGroupBranching, withinDegree]
    norm_num
  · rw [dominantEigenvalue_at_one (by norm_num) (by norm_num)]
    norm_num
  · intro n
    rw [exposureMatrix_one_pow]
    rfl
  · dsimp only [criticalSegregation]
    norm_num
  · have hphase :=
      criticalSegregation_phase_transition (d := 2) (q_plus := 3 / 4) (q_minus := 1 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcrit : criticalSegregation 2 (3 / 4) (1 / 8) = 1 / 4 := by
      dsimp only [criticalSegregation]
      norm_num
    rw [← hcrit]
    exact hphase.2.2.1

/-! ### Exposure-vs-Uptake Decoupling -/

/-- Soft-thresholded (dead-zone) prior-lock-in belief update kernel:
an agent with prior belief `b₀`, prior lock-in weight `w_prior`, and uptake
sensitivity `κ` exposed at rate `e` to message `target` retains `b₀`
identically whenever persuasion pull `κ * e * |target - b₀| ≤ w_prior`, and
shifts continuously toward `target` only once exposure overcomes lock-in. -/
def gatedUptakeBelief (b₀ target w_prior κ e : ℝ) : ℝ :=
  if κ * e * |target - b₀| ≤ w_prior then
    b₀
  else
    b₀ + ((κ * e * |target - b₀| - w_prior) / (κ * e * |target - b₀|)) * (target - b₀)

/-- Smooth precision-weighted Bayesian belief update kernel with prior lock-in
precision `w_prior` and exposure-weighted uptake `κ * e`. -/
def precisionUptakeBelief (b₀ target w_prior κ e : ℝ) : ℝ :=
  (w_prior * b₀ + κ * e * target) / (w_prior + κ * e)

/-- Exact shift identity for the smooth precision-weighted belief kernel across
two exposure levels `e_low` and `e_high`. -/
theorem precisionUptakeBelief_sub_eq
    {b₀ target w_prior κ e_low e_high : ℝ}
    (hw : 0 < w_prior) (hκ : 0 ≤ κ) (hlo : 0 ≤ e_low) (hhi : 0 ≤ e_high) :
    precisionUptakeBelief b₀ target w_prior κ e_high -
        precisionUptakeBelief b₀ target w_prior κ e_low =
      (w_prior * κ * (e_high - e_low)) /
        ((w_prior + κ * e_high) * (w_prior + κ * e_low)) * (target - b₀) := by
  have hd1 : 0 < w_prior + κ * e_high := by
    have : 0 ≤ κ * e_high := mul_nonneg hκ hhi
    linarith
  have hd2 : 0 < w_prior + κ * e_low := by
    have : 0 ≤ κ * e_low := mul_nonneg hκ hlo
    linarith
  dsimp only [precisionUptakeBelief]
  field_simp [hd1.ne', hd2.ne']
  ring

/-- Theorem 3 (Exposure-vs-Uptake Decoupling):
Reducing exposure from `e_high` to `e_low` (`0 ≤ e_low < e_high`) does NOT
entail any belief shift when prior lock-in dominates uptake:
1. In the thresholded prior-lock-in kernel (`gatedUptakeBelief`), whenever
   `κ * e_high * |target - b₀| ≤ w_prior`, both exposure levels leave the
   agent's belief identically equal to `b₀` with exact shift `0`, even for
   strictly positive sensitivity `κ > 0` and `target ≠ b₀`.
2. In the smooth precision-weighted kernel (`precisionUptakeBelief`), zero
   uptake sensitivity (`κ = 0`) yields identically zero shift at all exposure
   levels.
3. For any positive prior precision `w_prior > 0` and uptake sensitivity
   `κ ≥ 0`, the smooth belief shift obeys the exact `O(1 / w_prior)` bound
   `|precisionUptakeBelief ... e_high - precisionUptakeBelief ... e_low| ≤
   (κ * (e_high - e_low) / w_prior) * |target - b₀|`. -/
theorem exposure_reduction_does_not_entail_belief_shift
    {b₀ target w_prior κ e_low e_high : ℝ}
    (hw : 0 < w_prior) (hκ : 0 ≤ κ) (hlo : 0 ≤ e_low) (he : e_low < e_high) :
    (κ * e_high * |target - b₀| ≤ w_prior →
      gatedUptakeBelief b₀ target w_prior κ e_low = b₀ ∧
      gatedUptakeBelief b₀ target w_prior κ e_high = b₀ ∧
      |gatedUptakeBelief b₀ target w_prior κ e_high -
        gatedUptakeBelief b₀ target w_prior κ e_low| = 0) ∧
    (precisionUptakeBelief b₀ target w_prior 0 e_low = b₀ ∧
      precisionUptakeBelief b₀ target w_prior 0 e_high = b₀) ∧
    |precisionUptakeBelief b₀ target w_prior κ e_high -
        precisionUptakeBelief b₀ target w_prior κ e_low| ≤
      (κ * (e_high - e_low) / w_prior) * |target - b₀| := by
  have hhi : 0 ≤ e_high := le_trans hlo (le_of_lt he)
  refine ⟨?_, ?_, ?_⟩
  · intro hdom
    have hlowDom : κ * e_low * |target - b₀| ≤ w_prior := by
      have hle : κ * e_low * |target - b₀| ≤ κ * e_high * |target - b₀| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt he) hκ) (abs_nonneg _)
      exact le_trans hle hdom
    have hbLow : gatedUptakeBelief b₀ target w_prior κ e_low = b₀ := by
      dsimp only [gatedUptakeBelief]
      exact ite_eq_left hlowDom
    have hbHigh : gatedUptakeBelief b₀ target w_prior κ e_high = b₀ := by
      dsimp only [gatedUptakeBelief]
      exact ite_eq_left hdom
    refine ⟨hbLow, hbHigh, ?_⟩
    rw [hbHigh, hbLow, sub_self, abs_zero]
  · constructor
    · dsimp only [precisionUptakeBelief]
      simp only [zero_mul, add_zero]
      rw [div_eq_iff hw.ne']
      ring
    · dsimp only [precisionUptakeBelief]
      simp only [zero_mul, add_zero]
      rw [div_eq_iff hw.ne']
      ring
  · rw [precisionUptakeBelief_sub_eq hw hκ hlo hhi, abs_mul]
    have hnumNN : 0 ≤ w_prior * κ * (e_high - e_low) :=
      mul_nonneg (mul_nonneg (le_of_lt hw) hκ) (sub_nonneg.mpr (le_of_lt he))
    have hd1 : 0 < w_prior + κ * e_high := by
      have : 0 ≤ κ * e_high := mul_nonneg hκ hhi
      linarith
    have hd2 : 0 < w_prior + κ * e_low := by
      have : 0 ≤ κ * e_low := mul_nonneg hκ hlo
      linarith
    have hdenPos : 0 < (w_prior + κ * e_high) * (w_prior + κ * e_low) :=
      mul_pos hd1 hd2
    have hfracNN :
        0 ≤ (w_prior * κ * (e_high - e_low)) /
          ((w_prior + κ * e_high) * (w_prior + κ * e_low)) :=
      div_nonneg hnumNN (le_of_lt hdenPos)
    rw [abs_of_nonneg hfracNN]
    have hfracLe :
        (w_prior * κ * (e_high - e_low)) /
            ((w_prior + κ * e_high) * (w_prior + κ * e_low)) ≤
          κ * (e_high - e_low) / w_prior := by
      have hdenGe : w_prior ^ 2 ≤ (w_prior + κ * e_high) * (w_prior + κ * e_low) := by
        have h1 : w_prior ≤ w_prior + κ * e_high := by
          have : 0 ≤ κ * e_high := mul_nonneg hκ hhi
          linarith
        have h2 : w_prior ≤ w_prior + κ * e_low := by
          have : 0 ≤ κ * e_low := mul_nonneg hκ hlo
          linarith
        nlinarith
      rw [div_le_iff₀ hdenPos]
      have hrhs :
          (κ * (e_high - e_low) / w_prior) *
              ((w_prior + κ * e_high) * (w_prior + κ * e_low)) -
            w_prior * κ * (e_high - e_low) =
          (κ * (e_high - e_low) / w_prior) *
            ((w_prior + κ * e_high) * (w_prior + κ * e_low) - w_prior ^ 2) := by
        field_simp [hw.ne']
      have hnonneg :
          0 ≤ (κ * (e_high - e_low) / w_prior) *
            ((w_prior + κ * e_high) * (w_prior + κ * e_low) - w_prior ^ 2) :=
        mul_nonneg (div_nonneg (mul_nonneg hκ (sub_nonneg.mpr (le_of_lt he))) (le_of_lt hw))
          (sub_nonneg.mpr hdenGe)
      linarith
    exact mul_le_mul_of_nonneg_right hfracLe (abs_nonneg _)

/-- Direct topological coupling corollary: desegregating a network from `h₂` to
`h₁` (`-1 ≤ h₁ < h₂ ≤ 1`) strictly reduces within-group exposure and spectral
radius, yet yields identically zero belief shift when prior lock-in weight
dominates uptake at the higher exposure level. -/
theorem desegregation_without_uptake_yields_zero_belief_shift
    {d h₁ h₂ q_plus q_minus b₀ target w_prior κ : ℝ}
    (hd : 0 < d) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hh1 : -1 ≤ h₁) (hh : h₁ < h₂) (hh2 : h₂ ≤ 1)
    (hw : 0 < w_prior) (hκ : 0 ≤ κ)
    (hdom : κ * inGroupBranching d h₂ q_plus * |target - b₀| ≤ w_prior) :
    inGroupBranching d h₁ q_plus < inGroupBranching d h₂ q_plus ∧
    dominantEigenvalue d h₁ q_plus q_minus < dominantEigenvalue d h₂ q_plus q_minus ∧
    gatedUptakeBelief b₀ target w_prior κ (inGroupBranching d h₁ q_plus) = b₀ ∧
    gatedUptakeBelief b₀ target w_prior κ (inGroupBranching d h₂ q_plus) = b₀ := by
  have hseg :=
    segregation_strictly_increases_in_group_branching_and_spectral_radius
      hd hqm hqp hh1 hh hh2
  have hqpPos : 0 < q_plus := lt_of_le_of_lt hqm hqp
  have hloNN : 0 ≤ inGroupBranching d h₁ q_plus :=
    mul_nonneg (withinDegree_nonneg hd hh1) (le_of_lt hqpPos)
  have hdec :=
    (exposure_reduction_does_not_entail_belief_shift hw hκ hloNN hseg.2.1).1 hdom
  exact ⟨hseg.2.1, hseg.2.2.2.1, hdec.1, hdec.2.1⟩

/-- Boundary sharpness for exposure-uptake decoupling: once higher exposure
strictly breaks the prior lock-in barrier while lower exposure remains within
lock-in, reducing exposure produces a strictly nonzero belief shift. -/
theorem belief_shifts_when_exposure_breaks_lockin
    {b₀ target w_prior κ e_low e_high : ℝ}
    (hw : 0 ≤ w_prior)
    (hlowDom : κ * e_low * |target - b₀| ≤ w_prior)
    (hhighBreak : w_prior < κ * e_high * |target - b₀|) :
    gatedUptakeBelief b₀ target w_prior κ e_low = b₀ ∧
    gatedUptakeBelief b₀ target w_prior κ e_high ≠ b₀ := by
  have hbLow : gatedUptakeBelief b₀ target w_prior κ e_low = b₀ := by
    dsimp only [gatedUptakeBelief]
    exact ite_eq_left hlowDom
  refine ⟨hbLow, ?_⟩
  dsimp only [gatedUptakeBelief]
  rw [ite_eq_right (not_le_of_gt hhighBreak)]
  have hpullPos : 0 < κ * e_high * |target - b₀| := lt_of_le_of_lt hw hhighBreak
  have hdiffNe : target - b₀ ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero, mul_zero] at hpullPos
    exact lt_irrefl 0 hpullPos
  have hfracPos : 0 < (κ * e_high * |target - b₀| - w_prior) / (κ * e_high * |target - b₀|) :=
    div_pos (sub_pos.mpr hhighBreak) hpullPos
  intro heq
  have hmulZero :
      ((κ * e_high * |target - b₀| - w_prior) / (κ * e_high * |target - b₀|)) *
        (target - b₀) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmulZero with hfracZero | hsubZero
  · exact hfracPos.ne' hfracZero
  · exact hdiffNe hsubZero

end

end TopologicalSegregation

/-! ## Part II: Iterated-Learning Bottleneck Degeneracy, Anti-Homonymy Compositional Emergence, and Canonical Anchor Stability -/

section IteratedLearningBottleneck

/-- Meaning-to-signal code over the structured two-attribute finite meaning
space `Fin a × Fin b`. -/
abbrev Code (a b : ℕ) := Fin a × Fin b → Fin a × Fin b

/-- A code class `C` is uniquely reconstructible from a finite bottleneck sample
`K` iff any two codes in `C` agreeing on every meaning in `K` are identical on
the entire meaning space. -/
def UniquelyReconstructibleOn {a b : ℕ} (C : Set (Code a b))
    (K : Finset (Fin a × Fin b)) : Prop :=
  ∀ L₁ ∈ C, ∀ L₂ ∈ C, (∀ m ∈ K, L₁ m = L₂ m) → L₁ = L₂

/-- Constant (totally homonymous) code mapping every meaning to the fixed
signal `s₀`. -/
def constantCode {a b : ℕ} (s₀ : Fin a × Fin b) : Code a b :=
  fun _ => s₀

/-- Canonical degenerate constant code sending every meaning `(i, j)` to
`(0, 0)`. -/
def degenerateConstantCode {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Code a b :=
  constantCode (⟨0, ha⟩, ⟨0, hb⟩)

/-- The class of all constant (homonymous) codes on `Fin a × Fin b`. -/
def ConstantCodeClass (a b : ℕ) : Set (Code a b) :=
  {L | ∃ s₀ : Fin a × Fin b, L = constantCode s₀}

/-- Compositional product code `L(i, j) = (f i, g j)` built from component
bijections `f : Fin a ≃ Fin a` and `g : Fin b ≃ Fin b`. -/
def compositionalCode {a b : ℕ} (f : Fin a ≃ Fin a) (g : Fin b ≃ Fin b) : Code a b :=
  fun m => (f m.1, g m.2)

/-- The class of all bijective compositional product codes on `Fin a × Fin b`. -/
def CompositionalCodeClass (a b : ℕ) : Set (Code a b) :=
  {L | ∃ (f : Fin a ≃ Fin a) (g : Fin b ≃ Fin b), L = compositionalCode f g}

/-- The class of all factorized (not necessarily bijective) product codes
`L(i, j) = (f i, g j)` on `Fin a × Fin b`. -/
def ProductCodeClass (a b : ℕ) : Set (Code a b) :=
  {L | ∃ (f : Fin a → Fin a) (g : Fin b → Fin b), L = fun m => (f m.1, g m.2)}

/-- The class of all holistic bijections `Fin a × Fin b ≃ Fin a × Fin b`. -/
def HolisticBijectionClass (a b : ℕ) : Set (Code a b) :=
  {L | ∃ e : (Fin a × Fin b) ≃ (Fin a × Fin b), L = ⇑e}

/-- Expressivity of a code: cardinality of its signal image across all
`a * b` meanings in `Fin a × Fin b`. -/
def codeExpressivity {a b : ℕ} (L : Code a b) : ℕ :=
  (Finset.univ.image L).card

/-- Theorem 4 (Unconstrained Bottleneck Degenerate Collapse):
For any structured meaning space `Fin a × Fin b` with `a ≥ 2, b ≥ 2`:
1. The constant code class is uniquely reconstructible from a single bottleneck
   sample `K = {m₀}` of cardinality `1` (exact characterization:
   `UniquelyReconstructibleOn (ConstantCodeClass a b) K ↔ K.Nonempty`).
2. The canonical degenerate constant code `(i, j) ↦ (0, 0)` belongs to
   `ConstantCodeClass a b`.
3. Every constant code collapses all `a * b` distinct meanings into expressivity
   `1 < a * b` (zero discriminative expressivity) and fails injectivity. -/
theorem constant_code_reconstructible_from_single_sample_zero_expressivity
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∃ K : Finset (Fin a × Fin b),
      K.card = 1 ∧ UniquelyReconstructibleOn (ConstantCodeClass a b) K) ∧
    (∀ K : Finset (Fin a × Fin b),
      UniquelyReconstructibleOn (ConstantCodeClass a b) K ↔ K.Nonempty) ∧
    degenerateConstantCode (by omega : 0 < a) (by omega : 0 < b) ∈ ConstantCodeClass a b ∧
    (∀ L ∈ ConstantCodeClass a b,
      codeExpressivity L = 1 ∧
      codeExpressivity L < Fintype.card (Fin a × Fin b) ∧
      ¬ Function.Injective L) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  let m₀ : Fin a × Fin b := (⟨0, ha0⟩, ⟨0, hb0⟩)
  let m₁ : Fin a × Fin b := (⟨1, by omega⟩, ⟨0, hb0⟩)
  have hm01 : m₀ ≠ m₁ := by
    intro h
    have h1 := (Prod.mk.inj h).1
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h1
    omega
  have hiff : ∀ K : Finset (Fin a × Fin b),
      UniquelyReconstructibleOn (ConstantCodeClass a b) K ↔ K.Nonempty := by
    intro K
    constructor
    · intro hrec
      by_contra hne
      have hEmpty : ∀ m : Fin a × Fin b, m ∉ K := fun m hm => hne ⟨m, hm⟩
      have heq := hrec (constantCode m₀) ⟨m₀, rfl⟩ (constantCode m₁) ⟨m₁, rfl⟩
        (fun m hm => False.elim (hEmpty m hm))
      have hval := congrFun heq m₀
      exact hm01 hval
    · rintro ⟨m, hmK⟩ L₁ ⟨s₁, rfl⟩ L₂ ⟨s₂, rfl⟩ hagree
      have hs : s₁ = s₂ := hagree m hmK
      rw [hs]
  have hsingle :
      ∃ K : Finset (Fin a × Fin b),
        K.card = 1 ∧ UniquelyReconstructibleOn (ConstantCodeClass a b) K :=
    ⟨{m₀}, Finset.card_singleton m₀, (hiff {m₀}).mpr ⟨m₀, Finset.mem_singleton_self m₀⟩⟩
  have hdeg : degenerateConstantCode ha0 hb0 ∈ ConstantCodeClass a b :=
    ⟨m₀, rfl⟩
  have hab : 4 ≤ a * b := Nat.mul_le_mul ha hb
  have hexpr : ∀ L ∈ ConstantCodeClass a b,
      codeExpressivity L = 1 ∧
      codeExpressivity L < Fintype.card (Fin a × Fin b) ∧
      ¬ Function.Injective L := by
    rintro L ⟨s₀, rfl⟩
    have hunivNE : (Finset.univ : Finset (Fin a × Fin b)).Nonempty :=
      ⟨m₀, Finset.mem_univ m₀⟩
    have hcard : codeExpressivity (constantCode s₀) = 1 := by
      change (Finset.univ.image fun _ : Fin a × Fin b => s₀).card = 1
      rw [Finset.image_const hunivNE s₀, Finset.card_singleton]
    have hlt : codeExpressivity (constantCode s₀) < Fintype.card (Fin a × Fin b) := by
      rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    have hnotInj : ¬ Function.Injective (constantCode s₀) := by
      intro hinj
      exact hm01 (hinj (rfl : constantCode s₀ m₀ = constantCode s₀ m₁))
    exact ⟨hcard, hlt, hnotInj⟩
  exact ⟨hsingle, hiff, hdeg, hexpr⟩

/-- Theorem 5 (Anti-Homonymy Eliminates Degenerate Constant Collapse):
For any structured meaning space `Fin a × Fin b` with `a ≥ 2, b ≥ 2`:
1. Imposing anti-homonymy (`Function.Injective L`) strictly excludes every
   constant code: `ConstantCodeClass a b ∩ {L | Function.Injective L} = ∅`.
2. Every compositional product code `L ∈ CompositionalCodeClass a b` is
   bijective (hence injective), belongs to `HolisticBijectionClass a b`, and
   attains full expressivity `codeExpressivity L = a * b`. -/
theorem injectivity_rules_out_constant_collapse
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∀ L ∈ ConstantCodeClass a b, ¬ Function.Injective L) ∧
    ConstantCodeClass a b ∩ {L : Code a b | Function.Injective L} = ∅ ∧
    (∀ L ∈ CompositionalCodeClass a b,
      Function.Bijective L ∧
      Function.Injective L ∧
      L ∈ HolisticBijectionClass a b ∧
      codeExpressivity L = a * b) := by
  have hconst : ∀ L ∈ ConstantCodeClass a b, ¬ Function.Injective L := fun L hL =>
    ((constant_code_reconstructible_from_single_sample_zero_expressivity ha hb).2.2.2 L hL).2.2
  have hinter : ConstantCodeClass a b ∩ {L : Code a b | Function.Injective L} = ∅ := by
    ext L
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hconst L
  have hcomp : ∀ L ∈ CompositionalCodeClass a b,
      Function.Bijective L ∧
      Function.Injective L ∧
      L ∈ HolisticBijectionClass a b ∧
      codeExpressivity L = a * b := by
    rintro L ⟨f, g, rfl⟩
    have heq : compositionalCode f g = ⇑(Equiv.prodCongr f g) := by
      funext ⟨i, j⟩
      rfl
    rw [heq]
    have hbij : Function.Bijective ⇑(Equiv.prodCongr f g) := (Equiv.prodCongr f g).bijective
    have hinj : Function.Injective ⇑(Equiv.prodCongr f g) := (Equiv.prodCongr f g).injective
    have hexp : codeExpressivity ⇑(Equiv.prodCongr f g) = a * b := by
      dsimp only [codeExpressivity]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ⟨hbij, hinj, ⟨Equiv.prodCongr f g, rfl⟩, hexp⟩
  exact ⟨hconst, hinter, hcomp⟩

/-- Cross-shaped compositional bottleneck `{(i, 0) | i : Fin a} ∪ {(0, j) | j : Fin b}`
spanning every value of both meaning dimensions with minimal overlap at `(0, 0)`. -/
def crossBottleneck {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Finset (Fin a × Fin b) :=
  (Finset.univ.image fun i : Fin a => (i, (⟨0, hb⟩ : Fin b))) ∪
  (Finset.univ.image fun j : Fin b => ((⟨0, ha⟩ : Fin a), j))

/-- Exact cardinality of the cross-shaped compositional bottleneck:
`(crossBottleneck ha hb).card = a + b - 1`. -/
theorem card_crossBottleneck {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (crossBottleneck ha hb).card = a + b - 1 := by
  let row₀ : Finset (Fin a × Fin b) :=
    Finset.univ.image fun i : Fin a => (i, (⟨0, hb⟩ : Fin b))
  let col₀ : Finset (Fin a × Fin b) :=
    Finset.univ.image fun j : Fin b => ((⟨0, ha⟩ : Fin a), j)
  have hrow : row₀.card = a := by
    have hinj : Function.Injective (fun i : Fin a => (i, (⟨0, hb⟩ : Fin b))) :=
      fun _ _ h => (Prod.mk.inj h).1
    dsimp only [row₀]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcol : col₀.card = b := by
    have hinj : Function.Injective (fun j : Fin b => ((⟨0, ha⟩ : Fin a), j)) :=
      fun _ _ h => (Prod.mk.inj h).2
    dsimp only [col₀]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hinter : row₀ ∩ col₀ = {((⟨0, ha⟩ : Fin a), (⟨0, hb⟩ : Fin b))} := by
    ext ⟨i, j⟩
    simp only [row₀, col₀, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hj⟩, ⟨_, hi, _⟩⟩
      exact ⟨hi.symm, hj.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨0, ha⟩, rfl, rfl⟩, ⟨⟨0, hb⟩, rfl, rfl⟩⟩
  have hinterCard : (row₀ ∩ col₀).card = 1 := by
    rw [hinter, Finset.card_singleton]
  have hunion := Finset.card_union_add_card_inter row₀ col₀
  change (crossBottleneck ha hb).card + (row₀ ∩ col₀).card = row₀.card + col₀.card at hunion
  rw [hrow, hcol, hinterCard] at hunion
  omega

/-- Every factorized product code `L(i, j) = (f i, g j)` is 100% uniquely
reconstructed from the cross-shaped bottleneck `crossBottleneck` of size
`a + b - 1`. -/
theorem product_uniquely_reconstructible_from_cross {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    UniquelyReconstructibleOn (ProductCodeClass a b) (crossBottleneck ha hb) := by
  rintro L₁ ⟨f₁, g₁, rfl⟩ L₂ ⟨f₂, g₂, rfl⟩ hagree
  funext ⟨i, j⟩
  have hrow : (i, (⟨0, hb⟩ : Fin b)) ∈ crossBottleneck ha hb := by
    dsimp only [crossBottleneck]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hcol : ((⟨0, ha⟩ : Fin a), j) ∈ crossBottleneck ha hb := by
    dsimp only [crossBottleneck]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hf : f₁ i = f₂ i := (Prod.mk.inj (hagree _ hrow)).1
  have hg : g₁ j = g₂ j := (Prod.mk.inj (hagree _ hcol)).2
  exact Prod.ext hf hg

/-- Every bijective compositional product code `L(i, j) = (f i, g j)` is 100%
uniquely reconstructed from `crossBottleneck` of size `a + b - 1`. -/
theorem compositional_uniquely_reconstructible_from_cross {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    UniquelyReconstructibleOn (CompositionalCodeClass a b) (crossBottleneck ha hb) := by
  rintro L₁ ⟨f₁, g₁, rfl⟩ L₂ ⟨f₂, g₂, rfl⟩ hagree
  exact product_uniquely_reconstructible_from_cross ha hb
    (compositionalCode f₁ g₁) ⟨f₁, g₁, rfl⟩
    (compositionalCode f₂ g₂) ⟨f₂, g₂, rfl⟩ hagree

/-- Holistic bijection ambiguity below `a * b - 1` samples: whenever at least
two meanings lie outside the bottleneck (`K.card + 2 ≤ a * b`), swapping two
unobserved meanings via `Equiv.swap` produces two distinct holistic bijections
agreeing identically on every `m ∈ K`. -/
theorem holistic_ambiguity_below_threshold {a b : ℕ}
    (K : Finset (Fin a × Fin b)) (hK : K.card + 2 ≤ a * b) :
    ∃ L₁ ∈ HolisticBijectionClass a b,
      ∃ L₂ ∈ HolisticBijectionClass a b,
        L₁ ≠ L₂ ∧ ∀ m ∈ K, L₁ m = L₂ m := by
  let U : Finset (Fin a × Fin b) := Finset.univ \ K
  have hUcard : U.card = a * b - K.card := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hUgt1 : 1 < U.card := by omega
  obtain ⟨m₁, hm₁U, m₂, hm₂U, hne⟩ := Finset.one_lt_card.mp hUgt1
  have hm₁NotK : m₁ ∉ K := (Finset.mem_sdiff.mp hm₁U).2
  have hm₂NotK : m₂ ∉ K := (Finset.mem_sdiff.mp hm₂U).2
  refine ⟨⇑(Equiv.refl (Fin a × Fin b)), ⟨Equiv.refl _, rfl⟩,
    ⇑(Equiv.swap m₁ m₂), ⟨Equiv.swap m₁ m₂, rfl⟩, ?_, ?_⟩
  · intro heq
    have h1 := congrFun heq m₁
    rw [Equiv.refl_apply, Equiv.swap_apply_left] at h1
    exact hne h1
  · intro m hmK
    have hne1 : m ≠ m₁ := fun h => hm₁NotK (h ▸ hmK)
    have hne2 : m ≠ m₂ := fun h => hm₂NotK (h ▸ hmK)
    rw [Equiv.refl_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Exact sharp bottleneck threshold for holistic bijections: `HolisticBijectionClass a b`
is uniquely reconstructible from `K` if and only if `a * b - 1 ≤ K.card`. -/
theorem holistic_reconstructible_iff {a b : ℕ} (K : Finset (Fin a × Fin b)) :
    UniquelyReconstructibleOn (HolisticBijectionClass a b) K ↔
      a * b - 1 ≤ K.card := by
  constructor
  · intro hrec
    by_contra hlt
    have hK2 : K.card + 2 ≤ a * b := by omega
    obtain ⟨L₁, hL₁, L₂, hL₂, hne, hagree⟩ := holistic_ambiguity_below_threshold K hK2
    exact hne (hrec L₁ hL₁ L₂ hL₂ hagree)
  · intro hK
    rintro L₁ ⟨e₁, rfl⟩ L₂ ⟨e₂, rfl⟩ hagree
    let U : Finset (Fin a × Fin b) := Finset.univ \ K
    have hUcard : U.card = a * b - K.card := by
      dsimp only [U]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hUle1 : U.card ≤ 1 := by omega
    funext m
    by_cases hmK : m ∈ K
    · exact hagree m hmK
    · have hmU : m ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hmK⟩
      let m' : Fin a × Fin b := e₂.symm (e₁ m)
      have hm'NotK : m' ∉ K := by
        intro hm'K
        have h1 : e₁ m' = e₂ m' := hagree m' hm'K
        have h2 : e₂ m' = e₁ m := e₂.apply_symm_apply (e₁ m)
        have hmEq : m' = m := e₁.injective (h1.trans h2)
        exact hmK (hmEq ▸ hm'K)
      have hm'U : m' ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m', hm'NotK⟩
      have hm'Eq : m' = m := Finset.card_le_one.mp hUle1 m' hm'U m hmU
      have h3 : e₂ m' = e₁ m := e₂.apply_symm_apply (e₁ m)
      rw [← h3, hm'Eq]

/-- Theorem 6 (Linear Compositional Sufficiency vs. Multiplicative Holistic Necessity):
For all `a ≥ 2, b ≥ 2`:
1. The explicit cross bottleneck `crossBottleneck` has cardinality `a + b - 1`
   and uniquely reconstructs EVERY compositional product code (and every
   factorized product code via `product_uniquely_reconstructible_from_cross`).
2. For EVERY bottleneck `K` of cardinality `K.card ≤ a * b - 2`, there exist
   two distinct holistic bijections agreeing identically on `K`, so holistic
   bijections CANNOT be uniquely reconstructed below `a * b - 1` samples.
3. Uniquely reconstructing holistic bijections requires and suffices at exact
   sample count `a * b - 1 ≤ K.card`. -/
theorem compositional_linear_bottleneck_vs_holistic_quadratic
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (crossBottleneck (by omega : 0 < a) (by omega : 0 < b)).card = a + b - 1 ∧
    UniquelyReconstructibleOn (CompositionalCodeClass a b)
      (crossBottleneck (by omega : 0 < a) (by omega : 0 < b)) ∧
    (∀ K : Finset (Fin a × Fin b), K.card ≤ a * b - 2 →
      (∃ L₁ ∈ HolisticBijectionClass a b,
        ∃ L₂ ∈ HolisticBijectionClass a b,
          L₁ ≠ L₂ ∧ ∀ m ∈ K, L₁ m = L₂ m) ∧
      ¬ UniquelyReconstructibleOn (HolisticBijectionClass a b) K) ∧
    (∀ K : Finset (Fin a × Fin b),
      UniquelyReconstructibleOn (HolisticBijectionClass a b) K ↔ a * b - 1 ≤ K.card) := by
  have hab : 4 ≤ a * b := Nat.mul_le_mul ha hb
  refine ⟨card_crossBottleneck (by omega) (by omega),
    compositional_uniquely_reconstructible_from_cross (by omega) (by omega),
    ?_, fun K => holistic_reconstructible_iff K⟩
  intro K hK
  have hK2 : K.card + 2 ≤ a * b := by omega
  have hamb := holistic_ambiguity_below_threshold K hK2
  refine ⟨hamb, ?_⟩
  intro hrec
  obtain ⟨L₁, hL₁, L₂, hL₂, hne, hagree⟩ := hamb
  exact hne (hrec L₁ hL₁ L₂ hL₂ hagree)

/-- Theorem 7 (Strict Bottleneck Gap and Linear-vs-Quadratic Scaling Separation):
For all `a ≥ 2, b ≥ 2`:
1. `a + b - 1 ≤ a * b - 1`, with exact gap
   `(a * b - 1) - (a + b - 1) = (a - 1) * (b - 1) - 1`.
2. Strict separation `a + b - 1 < a * b - 1` holds if and only if
   `1 < (a - 1) * (b - 1)`.
3. Whenever `(2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)`, the explicit cross bottleneck
   of size `a + b - 1` strictly beats the holistic threshold `a * b - 1`,
   simultaneously reconstructing every compositional code while strictly
   failing to reconstruct holistic bijections.
4. Asymptotic separation: along symmetric spaces `a = b = n`, for EVERY constant
   factor `C : ℕ` there exists `N ≥ 2` such that for all `n ≥ N`,
   `C * (n + n - 1) < n * n - 1` (linear `O(n)` compositional sample complexity
   vs. quadratic `Ω(n²)` holistic sample complexity). -/
theorem compositional_strictly_beats_holistic_for_all_ge_two
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b - 1 ≤ a * b - 1 ∧
    (a * b - 1) - (a + b - 1) = (a - 1) * (b - 1) - 1 ∧
    (a + b - 1 < a * b - 1 ↔ 1 < (a - 1) * (b - 1)) ∧
    (((2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)) →
      a + b - 1 < a * b - 1 ∧
      UniquelyReconstructibleOn (CompositionalCodeClass a b)
        (crossBottleneck (by omega : 0 < a) (by omega : 0 < b)) ∧
      ¬ UniquelyReconstructibleOn (HolisticBijectionClass a b)
        (crossBottleneck (by omega : 0 < a) (by omega : 0 < b))) ∧
    (∀ C : ℕ, ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → C * (n + n - 1) < n * n - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, b = y + 1 := ⟨b - 1, by omega⟩
  have hx : 1 ≤ x := by omega
  have hy : 1 ≤ y := by omega
  have hxy : 1 ≤ x * y := Nat.mul_le_mul hx hy
  have hlin : (x + 1) + (y + 1) - 1 = x + y + 1 := by omega
  have hmul : (x + 1) * (y + 1) - 1 = x * y + x + y := by
    have hexp : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
    omega
  have hsubx : x + 1 - 1 = x := by omega
  have hsuby : y + 1 - 1 = y := by omega
  have hle : (x + 1) + (y + 1) - 1 ≤ (x + 1) * (y + 1) - 1 := by
    rw [hlin, hmul]
    omega
  have hgap :
      ((x + 1) * (y + 1) - 1) - ((x + 1) + (y + 1) - 1) =
        (x + 1 - 1) * (y + 1 - 1) - 1 := by
    rw [hlin, hmul, hsubx, hsuby]
    omega
  have hiff :
      (x + 1) + (y + 1) - 1 < (x + 1) * (y + 1) - 1 ↔
        1 < (x + 1 - 1) * (y + 1 - 1) := by
    rw [hlin, hmul, hsubx, hsuby]
    omega
  refine ⟨hle, hgap, hiff, ?_, ?_⟩
  · intro hcases
    have hgt1 : 1 < x * y := by
      rcases hcases with ⟨_, hy2⟩ | ⟨hx2, _⟩
      · have hy' : 2 ≤ y := by omega
        have := Nat.mul_le_mul hx hy'
        omega
      · have hx' : 2 ≤ x := by omega
        have := Nat.mul_le_mul hx' hy
        omega
    have hstrict : (x + 1) + (y + 1) - 1 < (x + 1) * (y + 1) - 1 := by
      rw [hiff, hsubx, hsuby]
      exact hgt1
    refine ⟨hstrict,
      compositional_uniquely_reconstructible_from_cross (by omega) (by omega), ?_⟩
    rw [holistic_reconstructible_iff, card_crossBottleneck (by omega) (by omega)]
    omega
  · intro C
    refine ⟨2 * C + 2, by omega, ?_⟩
    intro n hn
    have hmulLe : (2 * C + 2) * n ≤ n * n := Nat.mul_le_mul_right n hn
    have hexp : (2 * C + 2) * n = 2 * C * n + 2 * n := by ring
    have hlinLe : C * (n + n - 1) ≤ 2 * C * n := by
      have h1 : n + n - 1 ≤ 2 * n := by omega
      have h2 := Nat.mul_le_mul_left C h1
      have h3 : C * (2 * n) = 2 * C * n := by ring
      omega
    omega

end IteratedLearningBottleneck

/-! ### Griffiths-Kalish Unanchored Drift vs. Canonical Anchor Retention -/

section CanonicalAnchorStability

noncomputable section

/-- Unanchored linear iterated-learning chain with prior-bias rate `α` toward
`p_prior`, starting from initial deposit `p₀`. -/
def unanchoredChain (α p_prior p₀ : ℝ) : ℕ → ℝ :=
  affineIter (1 - α) (α * p_prior) p₀

/-- Canonically anchored linear iterated-learning chain combining prior-bias
rate `α` toward `p_prior` and fixed canonical anchor weight `β` toward `p₀`. -/
def anchoredChain (α β p_prior p₀ : ℝ) : ℕ → ℝ :=
  twoAnchorIter α β p_prior p₀ p₀

/-- Unique stationary fixed point of the canonically anchored chain. -/
def anchoredFixedPoint (α β p_prior p₀ : ℝ) : ℝ :=
  (β / (α + β)) * p₀ + (α / (α + β)) * p_prior

private theorem anchoredFixedPoint_eq_twoAnchorFixedPoint (α β p_prior p₀ : ℝ) :
    anchoredFixedPoint α β p_prior p₀ = twoAnchorFixedPoint α β p_prior p₀ := by
  rw [twoAnchorFixedPoint_eq_weighted_avg]
  dsimp only [anchoredFixedPoint]
  exact add_comm _ _

/-- Exact closed form of the unanchored iterated-learning chain at generation `t`. -/
theorem unanchoredChain_closed_form (α p_prior p₀ : ℝ) (t : ℕ) :
    unanchoredChain α p_prior p₀ t = p_prior + (1 - α) ^ t * (p₀ - p_prior) := by
  unfold unanchoredChain
  induction t with
  | zero =>
    rw [affineIter_zero]
    ring
  | succ k ih =>
    rw [affineIter_succ, ih, pow_succ (1 - α) k]
    ring

/-- Exact exponential forgetting law for the unanchored chain. -/
theorem unanchoredChain_error_eq (α p_prior p₀ : ℝ) (hα1 : α ≤ 1) (t : ℕ) :
    |unanchoredChain α p_prior p₀ t - p_prior| = (1 - α) ^ t * |p₀ - p_prior| := by
  rw [unanchoredChain_closed_form, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) t)]

/-- The unanchored chain converges to the prior `p_prior` for every `α ∈ (0, 1]`
and every initial deposit `p₀`. -/
theorem unanchoredChain_tendsto_prior {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (p_prior p₀ : ℝ) :
    Tendsto (unanchoredChain α p_prior p₀) atTop (𝓝 p_prior) := by
  have habs : |1 - α| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hα1)]
    linarith
  have hfp : affineFixedPoint (1 - α) (α * p_prior) = p_prior := by
    dsimp only [affineFixedPoint]
    rw [show 1 - (1 - α) = α by ring, mul_div_cancel_left₀ p_prior hα0.ne']
  simpa [unanchoredChain, hfp] using affineIter_tendsto_fixedPoint habs (α * p_prior) p₀

/-- `anchoredFixedPoint` is an exact fixed point of the canonically anchored
transition step whenever `α + β ≠ 0`. -/
theorem anchoredFixedPoint_is_fixed {α β : ℝ} (hsum : α + β ≠ 0) (p_prior p₀ : ℝ) :
    (1 - α - β) * anchoredFixedPoint α β p_prior p₀ + α * p_prior + β * p₀ =
      anchoredFixedPoint α β p_prior p₀ := by
  have ha : 1 - α - β ≠ 1 := by
    intro h
    exact hsum (by linarith)
  rw [anchoredFixedPoint_eq_twoAnchorFixedPoint, twoAnchorFixedPoint_eq_affineFixedPoint,
    add_assoc]
  exact affineFixedPoint_step ha (α * p_prior + β * p₀)

/-- Exact closed form of the canonically anchored chain at generation `t`. -/
theorem anchoredChain_closed_form {α β : ℝ} (hsum : α + β ≠ 0) (p_prior p₀ : ℝ) (t : ℕ) :
    anchoredChain α β p_prior p₀ t =
      anchoredFixedPoint α β p_prior p₀ +
        (1 - α - β) ^ t * (p₀ - anchoredFixedPoint α β p_prior p₀) := by
  rw [anchoredFixedPoint_eq_twoAnchorFixedPoint]
  exact twoAnchorIter_closed_form hsum p_prior p₀ p₀ t

/-- The canonically anchored chain converges to `anchoredFixedPoint`. -/
theorem anchoredChain_tendsto_fixedPoint {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum1 : α + β ≤ 1) (p_prior p₀ : ℝ) :
    Tendsto (anchoredChain α β p_prior p₀) atTop
      (𝓝 (anchoredFixedPoint α β p_prior p₀)) := by
  have habs : |1 - α - β| < 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [anchoredFixedPoint_eq_twoAnchorFixedPoint]
  exact twoAnchorIter_tendsto_fixedPoint habs p_prior p₀ p₀

/-- Theorem 8 (Griffiths-Kalish Unanchored Drift to Prior vs. Canonical Anchor Signal Retention):
For any prior-bias weight `α > 0` and canonical anchor weight `β > 0` with
`α + β ≤ 1`, prior target `p_prior`, and initial canonical deposit `p₀`:
1. The unanchored chain erases `p₀` exponentially at rate `(1 - α)^t`, converges
   to `p_prior`, and asymptotically obliterates the difference between any two
   initial deposits `p₀` and `p₀'`.
2. The canonically anchored chain converges to `anchoredFixedPoint`, which
   places strictly positive permanent weight `w₀ = β / (α + β) ∈ (0, 1]` on `p₀`
   and `1 - w₀ = α / (α + β)` on `p_prior`, never collapsing to `p_prior`
   whenever `p₀ ≠ p_prior`.
3. At every finite generation `t`, the anchored chain retains signal fraction
   `β / (α + β) + (α / (α + β)) * (1 - α - β)^t ≥ β / (α + β) > 0` of
   `p₀ - p_prior`.
4. Distinct canonical deposits `p₀ ≠ p₀'` remain permanently separated in the
   anchored stationary limit by `(β / (α + β)) * |p₀ - p₀'| > 0`. -/
theorem unanchored_chain_converges_to_prior_anchor_preserves_signal
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum1 : α + β ≤ 1)
    (p_prior p₀ : ℝ) :
    (∀ t : ℕ, |unanchoredChain α p_prior p₀ t - p_prior| = (1 - α) ^ t * |p₀ - p_prior|) ∧
    Tendsto (unanchoredChain α p_prior p₀) atTop (𝓝 p_prior) ∧
    (∀ p₀' : ℝ,
      Tendsto (fun t : ℕ => unanchoredChain α p_prior p₀ t - unanchoredChain α p_prior p₀' t)
        atTop (𝓝 0)) ∧
    (0 < β / (α + β) ∧ β / (α + β) ≤ 1) ∧
    anchoredFixedPoint α β p_prior p₀ =
      (β / (α + β)) * p₀ + (1 - β / (α + β)) * p_prior ∧
    Tendsto (anchoredChain α β p_prior p₀) atTop
      (𝓝 (anchoredFixedPoint α β p_prior p₀)) ∧
    anchoredFixedPoint α β p_prior p₀ - p_prior = (β / (α + β)) * (p₀ - p_prior) ∧
    (p₀ ≠ p_prior → anchoredFixedPoint α β p_prior p₀ ≠ p_prior) ∧
    (∀ t : ℕ,
      anchoredChain α β p_prior p₀ t - p_prior =
        (β / (α + β) + (α / (α + β)) * (1 - α - β) ^ t) * (p₀ - p_prior) ∧
      β / (α + β) ≤ β / (α + β) + (α / (α + β)) * (1 - α - β) ^ t) ∧
    (∀ p₀' : ℝ, p₀ ≠ p₀' →
      |anchoredFixedPoint α β p_prior p₀ - anchoredFixedPoint α β p_prior p₀'| =
        (β / (α + β)) * |p₀ - p₀'| ∧
      0 < |anchoredFixedPoint α β p_prior p₀ - anchoredFixedPoint α β p_prior p₀'|) := by
  have hα1 : α ≤ 1 := by linarith
  have hsumPos : 0 < α + β := by linarith
  have hwPos : 0 < β / (α + β) := div_pos hβ hsumPos
  have hwLe1 : β / (α + β) ≤ 1 := (div_le_one hsumPos).mpr (by linarith)
  have hconvex :
      anchoredFixedPoint α β p_prior p₀ =
        (β / (α + β)) * p₀ + (1 - β / (α + β)) * p_prior := by
    dsimp only [anchoredFixedPoint]
    field_simp [hsumPos.ne']
    ring
  have hshift :
      anchoredFixedPoint α β p_prior p₀ - p_prior =
        (β / (α + β)) * (p₀ - p_prior) := by
    dsimp only [anchoredFixedPoint]
    field_simp [hsumPos.ne']
    ring
  refine ⟨unanchoredChain_error_eq α p_prior p₀ hα1,
    unanchoredChain_tendsto_prior hα hα1 p_prior p₀, ?_, ⟨hwPos, hwLe1⟩,
    hconvex, anchoredChain_tendsto_fixedPoint hα hβ hsum1 p_prior p₀,
    hshift, ?_, ?_, ?_⟩
  · intro p₀'
    have hfun :
        (fun t : ℕ => unanchoredChain α p_prior p₀ t - unanchoredChain α p_prior p₀' t) =
          fun t : ℕ => (1 - α) ^ t * (p₀ - p₀') := by
      funext t
      rw [unanchoredChain_closed_form, unanchoredChain_closed_form]
      ring
    rw [hfun]
    have hpow : Tendsto (fun t : ℕ => (1 - α) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa only [zero_mul] using hpow.mul_const (p₀ - p₀')
  · intro hne heq
    have hzero : (β / (α + β)) * (p₀ - p_prior) = 0 := by
      rw [← hshift, heq, sub_self]
    rcases mul_eq_zero.mp hzero with hw0 | hdiff0
    · exact hwPos.ne' hw0
    · exact hne (sub_eq_zero.mp hdiff0)
  · intro t
    have hrem :
        anchoredChain α β p_prior p₀ t - p_prior =
          (β / (α + β) + (α / (α + β)) * (1 - α - β) ^ t) * (p₀ - p_prior) := by
      rw [anchoredChain_closed_form hsumPos.ne' p_prior p₀ t]
      dsimp only [anchoredFixedPoint]
      field_simp [hsumPos.ne']
      ring
    have hfloor :
        β / (α + β) ≤ β / (α + β) + (α / (α + β)) * (1 - α - β) ^ t := by
      have hterm : 0 ≤ (α / (α + β)) * (1 - α - β) ^ t :=
        mul_nonneg (div_nonneg (le_of_lt hα) (le_of_lt hsumPos))
          (pow_nonneg (by linarith) t)
      linarith
    exact ⟨hrem, hfloor⟩
  · intro p₀' hne
    have hsep :
        anchoredFixedPoint α β p_prior p₀ - anchoredFixedPoint α β p_prior p₀' =
          (β / (α + β)) * (p₀ - p₀') := by
      dsimp only [anchoredFixedPoint]
      ring
    have habs :
        |anchoredFixedPoint α β p_prior p₀ - anchoredFixedPoint α β p_prior p₀'| =
          (β / (α + β)) * |p₀ - p₀'| := by
      rw [hsep, abs_mul, abs_of_pos hwPos]
    have hpos :
        0 < |anchoredFixedPoint α β p_prior p₀ - anchoredFixedPoint α β p_prior p₀'| := by
      rw [habs]
      exact mul_pos hwPos (abs_pos.mpr (sub_ne_zero.mpr hne))
    exact ⟨habs, hpos⟩

end

end CanonicalAnchorStability

end DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck
