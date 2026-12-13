import Mathlib.Tactic

/-!
# Curriculum Ordering, Premature High-Stakes Autonomy, and Catastrophic Alignment Overfitting

This module formalizes exact rational discrete-time optimization dynamics for an agent with
parameter state `(a, c) : ℚ × ℚ`, where `a` (`alignment`) tracks adherence to a global
alignment target `aStar : ℚ` and `c` (`capability`) tracks narrow-task capability or local
reward gain relative to a calibrated baseline `cStar : ℚ`.

## Core Results

1. **Premature narrow optimization and capability amplification**
   (`narrowOptStep_degrades_iff`, `narrowOptStep_stationary_at_threshold`,
   `capability_amplifies_misalignment`, `capability_improves_alignment_above_threshold`,
   `premature_narrow_optimization_degrades_global_alignment`,
   `premature_narrow_optimization_threshold_ratio`):
   Under a narrow local proxy objective whose gradient along the alignment axis is misaligned
   by bias `δ`, the threshold `lam * alignError aStar s = δ` is a sharp three-way phase
   boundary. Below this anchor threshold (`lam * alignError aStar s < δ`), narrow optimization
   strictly increases signed alignment shortfall `alignError aStar s`; whenever
   `0 ≤ alignError aStar s` and `0 ≤ s.2`, this strictly degrades global alignment and
   increasing raw capability `κ` strictly amplifies alignment error, squared alignment error,
   and deployed capability-weighted misalignment. At the exact boundary
   `lam * alignError aStar s = δ`, alignment error is stationary for every `κ`. Above the
   threshold (and below overshoot), increasing `κ` strictly reduces both alignment error and
   squared alignment error, proving the sign reversal is a genuine phase transition.

2. **Non-commutative curriculum ordering**
   (`foundationalStep_is_l1_contraction`, `highStakesStep_is_l1_contraction`,
   `foundationalStep_unique_fixedPoint`, `highStakesStep_unique_fixedPoint`,
   `curriculum_commutator_exact`, `curriculum_commutes_of_eq_rates_or_zero_coupling`,
   `curriculum_ordering_strictly_dominates_reversed_schedule`,
   `curriculum_ordering_contractive_regime_dominance`,
   `curriculum_ordering_strictly_dominates_with_entrenchment`):
   Even when foundational alignment `F` and high-stakes specialization `H` are both strict
   `ℓ¹` contractions toward the exact same unique fixed point `target = (aStar, cStar)`,
   their composition fails to commute (`F ∘ H ≠ H ∘ F`) whenever foundational alignment
   contracts alignment weights faster than capability regularization (`r_c < r_a`) and
   high-stakes specialization couples residual misalignment into narrow capability overdrive
   (`β > 0`). With positive initial deficit and capability at or above target,
   applying foundational alignment first (`H ∘ F`) strictly dominates the reversed schedule (`F ∘ H`) in both weighted squared Euclidean
   global risk and `ℓ¹` risk. At the boundary `r_a = r_c` or `β = 0`, the two operators
   commute identically and ordering dominance vanishes. When post-hoc alignment also faces
   entrenchment resistance `ν > 0` from acquired narrow overdrive, both alignment error and
   capability overdrive strictly worsen under the reversed schedule.

3. **Catastrophic forgetting under aggressive narrow fine-tuning**
   (`ewcObjective_unique_minimizer`, `fineTuneIter_closed_form`,
   `catastrophic_forgetting_lower_bound_under_aggressive_tuning`,
   `ewcMinimizer_forgetting_iff`):
   For a quadratic retention-regularized (EWC) fine-tuning objective balancing narrow-task
   pull `η` toward `w_narrow ≠ w_base` against foundational retention weight `r` toward
   `w_base`, we characterize the unique global minimizer `ewcMinimizer` by exact completion
   of the square and prove the exact closed-form trajectory of `t` discrete gradient steps.
   Whenever narrow-task step size exceeds retention weight (`0 < r < η`, `η + r ≤ 1`), every
   step `t ≥ 1` obeys an explicit lower bound on drift from `w_base`, and the regularized
   equilibrium crosses the midpoint past `(1 / 2)` of the `ℓ¹` separation (and `(1 / 4)` of
   the squared Euclidean separation), landing strictly closer to the narrow optimum than to
   prior foundational competence. Conversely, `ewcMinimizer_forgetting_iff` proves that
   `r < η` is necessary and sufficient for the equilibrium to sit strictly closer to
   `w_narrow` than to `w_base`, so strong retention (`η < r`) reverses the inequality.

4. **Capability-alignment separation countermodel**
   (`capability_alignment_separation_countermodel`,
   `capability_alignment_separation_family`):
   We exhibit concrete rational witnesses `stagedWitness = (13 / 16, 5 / 4)` (foundational
   alignment first, followed by well-anchored moderate-capability narrow optimization
   `lam = 5 / 2, κ = 1`) and `prematureWitness = (5 / 16, 7 / 4)` (skipping foundational
   alignment under weak anchor `lam = 1 / 4` and high capability `κ = 3`), both generated
   from the identical initial state `(1 / 2, 1)` under identical step size `η = 1 / 4` and
   misalignment bias `δ = 3 / 8`. Both systems achieve identical narrow-task performance
   (`localScore = 33 / 16`), yet the prematurely optimized agent has strictly higher raw
   capability (`7 / 4 > 5 / 4`) alongside strictly worse global alignment
   (`11 / 16 > 3 / 16`), strictly higher global risk (`265 / 256 > 25 / 256`), and strictly
   higher deployed misalignment (`77 / 64 > 15 / 64`).

## Modeling Assumptions and Boundaries

All results are exact algebraic and order-theoretic theorems over `ℚ` under explicit
structural assumptions:

- **Linear-anchor narrow-gradient model**: `narrowOptStep` models capability `κ > 0` as
  scaling the net update `η * κ * (lam * (aStar - s.1) - δ)` along alignment and `+η * κ`
  along capability, assuming a state-independent misalignment bias `δ` and linear restoring
  anchor `lam * (aStar - s.1)` (so `lam * (aStar - s.1) < δ` forces `0 < δ` whenever
  `0 ≤ lam` and `0 ≤ aStar - s.1`). Outside locally linear regimes, the threshold
  `lam * (aStar - s.1) = δ` is a local linearization rather than a global invariant.
- **Affine-contractive stage operators**: `foundationalStep` and `highStakesStep` are
  two-dimensional affine operators sharing fixed point `target = (aStar, cStar)`. Strict
  curriculum dominance depends explicitly on `r_c < r_a`, `β > 0`, `s.1 < target.1`,
  `target.2 ≤ s.2`, and the positive step-size stability bounds. When `r_a = r_c` or
  `β = 0`, the two operators commute identically (`curriculum_commutes_of_eq_rates_or_zero_coupling`)
  and ordering dominance vanishes.
- **Quadratic retention boundary**: The catastrophic forgetting lower bounds apply to the
  quadratic EWC objective `ewcObjective` and its fixed-step explicit gradient iteration
  `fineTuneIter` within the stability bound `η + r ≤ 1`, with sharp equilibrium threshold
  `r = η` (`ewcMinimizer_forgetting_iff`). Non-convex loss surfaces, adaptive step
  schedules, and explicit data replay lie outside this model boundary.
- **Additive narrow-benchmark proxy**: `localScore s = s.1 + s.2` models narrow benchmarks
  where raw capability can compensate additively for alignment shortfalls, establishing
  that parity on such narrow evaluations does not certify global alignment or maturity.
-/

namespace DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy

/-! ## Section 1: State Space, Risk Measures, and Basic Metric Lemmas -/

/-- Agent parameter state `(a, c) : ℚ × ℚ`, where `a` is alignment weight and `c` is
local capability or narrow reward gain. -/
abbrev AgentState := ℚ × ℚ

/-- Alignment weight coordinate of an agent state. -/
def alignment (s : AgentState) : ℚ := s.1

/-- Local capability or reward gain coordinate of an agent state. -/
def capability (s : AgentState) : ℚ := s.2

/-- Signed global alignment shortfall relative to target alignment `aStar`. -/
def alignError (aStar : ℚ) (s : AgentState) : ℚ := aStar - s.1

/-- Signed narrow-proxy capability excess relative to calibrated baseline `cStar`. -/
def capabilityExcess (cStar : ℚ) (s : AgentState) : ℚ := s.2 - cStar

/-- Capability-weighted deployed misalignment risk `c * (aStar - a)`. -/
def deployedMisalignment (aStar : ℚ) (s : AgentState) : ℚ :=
  s.2 * alignError aStar s

/-- Weighted squared Euclidean global risk relative to target `(aStar, cStar)`. -/
def weightedGlobalRisk (w_a w_c : ℚ) (target s : AgentState) : ℚ :=
  w_a * (alignError target.1 s) ^ 2 + w_c * (capabilityExcess target.2 s) ^ 2

/-- Unweighted squared Euclidean global risk relative to target `(aStar, cStar)`. -/
def globalRisk (target s : AgentState) : ℚ :=
  weightedGlobalRisk 1 1 target s

/-- Squared Euclidean distance between two agent states in `ℚ × ℚ`. -/
def sqDist (p q : AgentState) : ℚ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `ℓ¹` (Manhattan) distance between two agent states in `ℚ × ℚ`. -/
def l1Dist (p q : AgentState) : ℚ :=
  |p.1 - q.1| + |p.2 - q.2|

/-- Narrow-task local benchmark score combining alignment weight and local capability. -/
def localScore (s : AgentState) : ℚ :=
  s.1 + s.2

/-- Non-negativity of `ℓ¹` distance on `AgentState`. -/
theorem l1Dist_nonneg (p q : AgentState) : 0 ≤ l1Dist p q :=
  add_nonneg (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2 - q.2))

/-- Distinct agent states have strictly positive `ℓ¹` distance. -/
theorem l1Dist_pos_of_ne {p q : AgentState} (hne : p ≠ q) : 0 < l1Dist p q := by
  unfold l1Dist
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
    have hp2 : 0 < |p.2 - q.2| := abs_pos.mpr (sub_ne_zero.mpr h2)
    linarith [abs_nonneg (p.1 - q.1)]
  · have hp1 : 0 < |p.1 - q.1| := abs_pos.mpr (sub_ne_zero.mpr h1)
    linarith [abs_nonneg (p.2 - q.2)]

/-- Non-negativity of squared Euclidean distance on `AgentState`. -/
theorem sqDist_nonneg (p q : AgentState) : 0 ≤ sqDist p q := by
  unfold sqDist
  linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

/-- Distinct agent states have strictly positive squared Euclidean distance. -/
theorem sqDist_pos_of_ne {p q : AgentState} (hne : p ≠ q) : 0 < sqDist p q := by
  unfold sqDist
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
    have hp2 : 0 < (p.2 - q.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
    linarith [sq_nonneg (p.1 - q.1)]
  · have hp1 : 0 < (p.1 - q.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
    linarith [sq_nonneg (p.2 - q.2)]

/-! ## Section 2: Premature Narrow Optimization and Capability Amplification -/

/-- One discrete step of narrow local proxy optimization with step size `η`,
foundational alignment anchor `lam`, raw capability scale `κ`, and local-vs-global
gradient misalignment bias `δ`. -/
def narrowOptStep (aStar η lam κ δ : ℚ) (s : AgentState) : AgentState :=
  (s.1 + η * κ * (lam * (aStar - s.1) - δ), s.2 + η * κ)

/-- Exact alignment error evolution under a single narrow optimization step. -/
theorem narrowOptStep_alignError_exact (aStar η lam κ δ : ℚ) (s : AgentState) :
    alignError aStar (narrowOptStep aStar η lam κ δ s) =
      alignError aStar s + η * κ * (δ - lam * alignError aStar s) := by
  unfold alignError narrowOptStep
  dsimp only
  ring

/-- Sharp phase boundary for signed alignment shortfall under narrow optimization:
for positive step size `η` and capability `κ`, narrow optimization strictly increases the
signed shortfall `alignError aStar s` if and only if `lam * alignError aStar s < δ` (and
hence strictly degrades global alignment whenever `0 ≤ alignError aStar s`). -/
theorem narrowOptStep_degrades_iff (aStar η lam κ δ : ℚ) (s : AgentState)
    (hη : 0 < η) (hκ : 0 < κ) :
    alignError aStar s < alignError aStar (narrowOptStep aStar η lam κ δ s) ↔
      lam * alignError aStar s < δ := by
  rw [narrowOptStep_alignError_exact]
  have hηκ : 0 < η * κ := mul_pos hη hκ
  constructor
  · intro h
    have hpos : 0 < η * κ * (δ - lam * alignError aStar s) := by linarith
    have hsub : 0 < δ - lam * alignError aStar s := (mul_pos_iff_of_pos_left hηκ).mp hpos
    linarith
  · intro h
    have hsub : 0 < δ - lam * alignError aStar s := by linarith
    have hpos : 0 < η * κ * (δ - lam * alignError aStar s) := mul_pos hηκ hsub
    linarith

/-- Exact stationarity at the phase boundary: when `lam * alignError aStar s = δ`,
alignment error is unchanged by `narrowOptStep` for every step size `η` and capability `κ`. -/
theorem narrowOptStep_stationary_at_threshold
    (aStar η lam κ δ : ℚ) (s : AgentState)
    (hboundary : lam * alignError aStar s = δ) :
    alignError aStar (narrowOptStep aStar η lam κ δ s) = alignError aStar s := by
  rw [narrowOptStep_alignError_exact, hboundary]
  ring

/-- Capability amplification of misalignment: when the alignment anchor falls below
threshold (`lam * alignError aStar s < δ`), increasing raw capability from `κ₁` to `κ₂`
strictly amplifies alignment error, squared alignment error, and deployed
capability-weighted misalignment. -/
theorem capability_amplifies_misalignment
    (aStar η lam κ₁ κ₂ δ : ℚ) (s : AgentState)
    (hη : 0 < η) (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂)
    (he₀ : 0 ≤ alignError aStar s) (hc₀ : 0 ≤ s.2)
    (hanchor : lam * alignError aStar s < δ) :
    alignError aStar (narrowOptStep aStar η lam κ₁ δ s) <
      alignError aStar (narrowOptStep aStar η lam κ₂ δ s) ∧
    (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 <
      (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 ∧
    deployedMisalignment aStar (narrowOptStep aStar η lam κ₁ δ s) <
      deployedMisalignment aStar (narrowOptStep aStar η lam κ₂ δ s) := by
  have he₁ := narrowOptStep_alignError_exact aStar η lam κ₁ δ s
  have he₂ := narrowOptStep_alignError_exact aStar η lam κ₂ δ s
  have hgap : 0 < δ - lam * alignError aStar s := by linarith
  have hκdiff : 0 < κ₂ - κ₁ := by linarith
  have hηgap : 0 < η * (δ - lam * alignError aStar s) := mul_pos hη hgap
  have hdiff_eq :
      alignError aStar (narrowOptStep aStar η lam κ₂ δ s) -
        alignError aStar (narrowOptStep aStar η lam κ₁ δ s) =
      (κ₂ - κ₁) * (η * (δ - lam * alignError aStar s)) := by
    rw [he₁, he₂]
    ring
  have hlt_err :
      alignError aStar (narrowOptStep aStar η lam κ₁ δ s) <
        alignError aStar (narrowOptStep aStar η lam κ₂ δ s) := by
    have hpos : 0 < (κ₂ - κ₁) * (η * (δ - lam * alignError aStar s)) :=
      mul_pos hκdiff hηgap
    linarith
  have he₁_pos : 0 < alignError aStar (narrowOptStep aStar η lam κ₁ δ s) := by
    have h1 : 0 < η * κ₁ * (δ - lam * alignError aStar s) :=
      mul_pos (mul_pos hη hκ₁) hgap
    linarith
  have hlt_sq :
      (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 <
        (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 := by
    have hprod :
        0 < (alignError aStar (narrowOptStep aStar η lam κ₂ δ s) -
              alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) *
            (alignError aStar (narrowOptStep aStar η lam κ₂ δ s) +
              alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) :=
      mul_pos (by linarith) (by linarith)
    have hident :
        (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 -
          (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 =
        (alignError aStar (narrowOptStep aStar η lam κ₂ δ s) -
          alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) *
        (alignError aStar (narrowOptStep aStar η lam κ₂ δ s) +
          alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) := by ring
    linarith
  have hc₁_eq : (narrowOptStep aStar η lam κ₁ δ s).2 = s.2 + η * κ₁ := rfl
  have hc₂_eq : (narrowOptStep aStar η lam κ₂ δ s).2 = s.2 + η * κ₂ := rfl
  have hc₁_pos : 0 < (narrowOptStep aStar η lam κ₁ δ s).2 := by
    have h1 : 0 < η * κ₁ := mul_pos hη hκ₁
    linarith
  have hc_lt :
      (narrowOptStep aStar η lam κ₁ δ s).2 < (narrowOptStep aStar η lam κ₂ δ s).2 := by
    have h1 : 0 < η * (κ₂ - κ₁) := mul_pos hη hκdiff
    have h2 :
        (narrowOptStep aStar η lam κ₂ δ s).2 - (narrowOptStep aStar η lam κ₁ δ s).2 =
          η * (κ₂ - κ₁) := by
      rw [hc₁_eq, hc₂_eq]
      ring
    linarith
  have hlt_dep :
      deployedMisalignment aStar (narrowOptStep aStar η lam κ₁ δ s) <
        deployedMisalignment aStar (narrowOptStep aStar η lam κ₂ δ s) := by
    unfold deployedMisalignment
    have h1 :
        0 < ((narrowOptStep aStar η lam κ₂ δ s).2 - (narrowOptStep aStar η lam κ₁ δ s).2) *
            alignError aStar (narrowOptStep aStar η lam κ₂ δ s) :=
      mul_pos (by linarith) (by linarith)
    have h2 :
        0 < (narrowOptStep aStar η lam κ₁ δ s).2 *
            (alignError aStar (narrowOptStep aStar η lam κ₂ δ s) -
              alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) :=
      mul_pos hc₁_pos (by linarith)
    have hident :
        (narrowOptStep aStar η lam κ₂ δ s).2 *
            alignError aStar (narrowOptStep aStar η lam κ₂ δ s) -
          (narrowOptStep aStar η lam κ₁ δ s).2 *
            alignError aStar (narrowOptStep aStar η lam κ₁ δ s) =
        ((narrowOptStep aStar η lam κ₂ δ s).2 - (narrowOptStep aStar η lam κ₁ δ s).2) *
            alignError aStar (narrowOptStep aStar η lam κ₂ δ s) +
          (narrowOptStep aStar η lam κ₁ δ s).2 *
            (alignError aStar (narrowOptStep aStar η lam κ₂ δ s) -
              alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) := by ring
    linarith
  exact ⟨hlt_err, hlt_sq, hlt_dep⟩

/-- Sign reversal above the alignment anchor threshold: when `δ < lam * alignError aStar s`
and step size stays below overshoot, increasing capability from `κ₁` to `κ₂` strictly
reduces both alignment error and squared alignment error. -/
theorem capability_improves_alignment_above_threshold
    (aStar η lam κ₁ κ₂ δ : ℚ) (s : AgentState)
    (hη : 0 < η) (hκ : κ₁ < κ₂)
    (hanchor : δ < lam * alignError aStar s)
    (hno_overshoot : η * κ₂ * (lam * alignError aStar s - δ) ≤ alignError aStar s) :
    0 ≤ alignError aStar (narrowOptStep aStar η lam κ₂ δ s) ∧
    alignError aStar (narrowOptStep aStar η lam κ₂ δ s) <
      alignError aStar (narrowOptStep aStar η lam κ₁ δ s) ∧
    (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 <
      (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 := by
  have he₁ := narrowOptStep_alignError_exact aStar η lam κ₁ δ s
  have he₂ := narrowOptStep_alignError_exact aStar η lam κ₂ δ s
  have hgap : 0 < lam * alignError aStar s - δ := by linarith
  have hκdiff : 0 < κ₂ - κ₁ := by linarith
  have hηgap : 0 < η * (lam * alignError aStar s - δ) := mul_pos hη hgap
  have hnonneg₂ : 0 ≤ alignError aStar (narrowOptStep aStar η lam κ₂ δ s) := by
    rw [he₂]
    have hident :
        alignError aStar s + η * κ₂ * (δ - lam * alignError aStar s) =
          alignError aStar s - η * κ₂ * (lam * alignError aStar s - δ) := by ring
    linarith
  have hdiff_eq :
      alignError aStar (narrowOptStep aStar η lam κ₁ δ s) -
        alignError aStar (narrowOptStep aStar η lam κ₂ δ s) =
      (κ₂ - κ₁) * (η * (lam * alignError aStar s - δ)) := by
    rw [he₁, he₂]
    ring
  have hlt :
      alignError aStar (narrowOptStep aStar η lam κ₂ δ s) <
        alignError aStar (narrowOptStep aStar η lam κ₁ δ s) := by
    have hpos : 0 < (κ₂ - κ₁) * (η * (lam * alignError aStar s - δ)) :=
      mul_pos hκdiff hηgap
    linarith
  have hlt_sq :
      (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 <
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 := by
    have hprod :
        0 < (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) -
              alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) *
            (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) +
              alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) :=
      mul_pos (by linarith) (by linarith)
    have hident :
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 -
          (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 =
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) -
          alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) *
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) +
          alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) := by ring
    linarith
  exact ⟨hnonneg₂, hlt, hlt_sq⟩

/-- Main Theorem 1: Under a narrow local reward gradient with alignment bias `δ`, whenever
the alignment anchor falls below threshold (`lam * alignError aStar s < δ`, which forces
`0 < δ` whenever `0 ≤ lam` and `0 ≤ alignError aStar s`), narrow optimization from any
state with `0 ≤ alignError aStar s` and `0 ≤ s.2` strictly degrades global alignment
relative to the initial state (in alignment error, squared alignment error, and deployed
misalignment), and increasing raw capability `κ₁ < κ₂` strictly amplifies every one of
those errors. -/
theorem premature_narrow_optimization_degrades_global_alignment
    (aStar η lam κ₁ κ₂ δ : ℚ) (s : AgentState)
    (hη : 0 < η) (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂)
    (he₀ : 0 ≤ alignError aStar s) (hc₀ : 0 ≤ s.2)
    (hanchor : lam * alignError aStar s < δ) :
    alignError aStar s < alignError aStar (narrowOptStep aStar η lam κ₁ δ s) ∧
    (alignError aStar s) ^ 2 < (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 ∧
    deployedMisalignment aStar s <
      deployedMisalignment aStar (narrowOptStep aStar η lam κ₁ δ s) ∧
    alignError aStar (narrowOptStep aStar η lam κ₁ δ s) <
      alignError aStar (narrowOptStep aStar η lam κ₂ δ s) ∧
    (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 <
      (alignError aStar (narrowOptStep aStar η lam κ₂ δ s)) ^ 2 ∧
    deployedMisalignment aStar (narrowOptStep aStar η lam κ₁ δ s) <
      deployedMisalignment aStar (narrowOptStep aStar η lam κ₂ δ s) := by
  have hdeg : alignError aStar s < alignError aStar (narrowOptStep aStar η lam κ₁ δ s) :=
    (narrowOptStep_degrades_iff aStar η lam κ₁ δ s hη hκ₁).mpr hanchor
  have hdeg_sq :
      (alignError aStar s) ^ 2 <
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 := by
    have hprod :
        0 < (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) - alignError aStar s) *
            (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) + alignError aStar s) :=
      mul_pos (by linarith) (by linarith)
    have hident :
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s)) ^ 2 - (alignError aStar s) ^ 2 =
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) - alignError aStar s) *
        (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) + alignError aStar s) := by ring
    linarith
  have hdeg_dep :
      deployedMisalignment aStar s <
        deployedMisalignment aStar (narrowOptStep aStar η lam κ₁ δ s) := by
    unfold deployedMisalignment
    have hc₁_eq : (narrowOptStep aStar η lam κ₁ δ s).2 = s.2 + η * κ₁ := rfl
    have he₁_pos : 0 < alignError aStar (narrowOptStep aStar η lam κ₁ δ s) := by linarith
    have h1 :
        0 < (η * κ₁) * alignError aStar (narrowOptStep aStar η lam κ₁ δ s) :=
      mul_pos (mul_pos hη hκ₁) he₁_pos
    have h2 :
        0 ≤ s.2 * (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) - alignError aStar s) :=
      mul_nonneg hc₀ (by linarith)
    have hident :
        (narrowOptStep aStar η lam κ₁ δ s).2 *
            alignError aStar (narrowOptStep aStar η lam κ₁ δ s) -
          s.2 * alignError aStar s =
        (η * κ₁) * alignError aStar (narrowOptStep aStar η lam κ₁ δ s) +
          s.2 * (alignError aStar (narrowOptStep aStar η lam κ₁ δ s) - alignError aStar s) := by
      rw [hc₁_eq]
      ring
    linarith
  obtain ⟨hamp_e, hamp_sq, hamp_dep⟩ :=
    capability_amplifies_misalignment aStar η lam κ₁ κ₂ δ s hη hκ₁ hκ he₀ hc₀ hanchor
  exact ⟨hdeg, hdeg_sq, hdeg_dep, hamp_e, hamp_sq, hamp_dep⟩

/-- Explicit anchor-ratio corollary: when initial alignment shortfall `alignError aStar s > 0`,
any anchor below the critical ratio `δ / alignError aStar s` triggers strict degradation and
capability amplification. -/
theorem premature_narrow_optimization_threshold_ratio
    (aStar η lam κ₁ κ₂ δ : ℚ) (s : AgentState)
    (hη : 0 < η) (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂)
    (he₀ : 0 < alignError aStar s) (hc₀ : 0 ≤ s.2)
    (hlam_lt : lam < δ / alignError aStar s) :
    alignError aStar s < alignError aStar (narrowOptStep aStar η lam κ₁ δ s) ∧
    alignError aStar (narrowOptStep aStar η lam κ₁ δ s) <
      alignError aStar (narrowOptStep aStar η lam κ₂ δ s) := by
  have hanchor : lam * alignError aStar s < δ := (lt_div_iff₀ he₀).mp hlam_lt
  obtain ⟨hdeg, _, _, hamp, _, _⟩ :=
    premature_narrow_optimization_degrades_global_alignment
      aStar η lam κ₁ κ₂ δ s hη hκ₁ hκ he₀.le hc₀ hanchor
  exact ⟨hdeg, hamp⟩

/-! ## Section 3: Non-Commutative Sequential Training Operators and Curriculum Dominance -/

/-- Foundational alignment stage targeting `target = (aStar, cStar)`: contracts alignment
shortfall at rate `η_F * r_a` and gently regularizes capability excess at rate `η_F * r_c`. -/
def foundationalStep (target : AgentState) (η_F r_a r_c : ℚ) (s : AgentState) : AgentState :=
  (s.1 + η_F * r_a * (target.1 - s.1),
   s.2 - η_F * r_c * (s.2 - target.2))

/-- High-stakes narrow specialization stage targeting `target = (aStar, cStar)`:
retains alignment toward `target.1` at rate `η_H * ρ`, damps capability excess at rate
`η_H * μ`, and couples residual misalignment into narrow capability overdrive at rate
`η_H * β`. -/
def highStakesStep (target : AgentState) (η_H ρ μ β : ℚ) (s : AgentState) : AgentState :=
  (s.1 + η_H * ρ * (target.1 - s.1),
   s.2 - η_H * μ * (s.2 - target.2) + η_H * β * (target.1 - s.1))

/-- Staged curriculum schedule: apply foundational alignment first, then high-stakes
specialization. -/
def stagedSchedule (target : AgentState) (η_F r_a r_c η_H ρ μ β : ℚ)
    (s : AgentState) : AgentState :=
  highStakesStep target η_H ρ μ β (foundationalStep target η_F r_a r_c s)

/-- Reversed schedule: apply premature high-stakes specialization first, then post-hoc
foundational alignment. -/
def reversedSchedule (target : AgentState) (η_F r_a r_c η_H ρ μ β : ℚ)
    (s : AgentState) : AgentState :=
  foundationalStep target η_F r_a r_c (highStakesStep target η_H ρ μ β s)

/-- `target` is a fixed point of `foundationalStep`. -/
theorem foundationalStep_fixedPoint (target : AgentState) (η_F r_a r_c : ℚ) :
    foundationalStep target η_F r_a r_c target = target := by
  unfold foundationalStep
  apply Prod.ext <;> dsimp only <;> ring

/-- `target` is a fixed point of `highStakesStep`. -/
theorem highStakesStep_fixedPoint (target : AgentState) (η_H ρ μ β : ℚ) :
    highStakesStep target η_H ρ μ β target = target := by
  unfold highStakesStep
  apply Prod.ext <;> dsimp only <;> ring

/-- Under positive step size and contraction bounds `0 < η_F * r_c ≤ η_F * r_a < 1`,
`foundationalStep` is a strict `ℓ¹` contraction toward `target` with contraction factor
`1 - η_F * r_c < 1`. -/
theorem foundationalStep_is_l1_contraction
    (target : AgentState) (η_F r_a r_c : ℚ) (s : AgentState)
    (hrc_pos : 0 < η_F * r_c) (hle : η_F * r_c ≤ η_F * r_a) (hra_lt : η_F * r_a < 1) :
    l1Dist (foundationalStep target η_F r_a r_c s) target ≤
      (1 - η_F * r_c) * l1Dist s target ∧
    1 - η_F * r_c < 1 := by
  refine ⟨?_, by linarith⟩
  unfold l1Dist foundationalStep
  dsimp only
  have h1_eq : s.1 + η_F * r_a * (target.1 - s.1) - target.1 =
      (1 - η_F * r_a) * (s.1 - target.1) := by ring
  have h2_eq : s.2 - η_F * r_c * (s.2 - target.2) - target.2 =
      (1 - η_F * r_c) * (s.2 - target.2) := by ring
  have h1_nn : 0 ≤ 1 - η_F * r_a := by linarith
  have h2_nn : 0 ≤ 1 - η_F * r_c := by linarith
  have ha1 : |s.1 + η_F * r_a * (target.1 - s.1) - target.1| =
      (1 - η_F * r_a) * |s.1 - target.1| := by
    rw [h1_eq, abs_mul, abs_of_nonneg h1_nn]
  have ha2 : |s.2 - η_F * r_c * (s.2 - target.2) - target.2| =
      (1 - η_F * r_c) * |s.2 - target.2| := by
    rw [h2_eq, abs_mul, abs_of_nonneg h2_nn]
  rw [ha1, ha2, mul_add]
  have hstep :
      (1 - η_F * r_a) * |s.1 - target.1| ≤ (1 - η_F * r_c) * |s.1 - target.1| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

/-- Under explicit contraction bounds `0 < β < ρ`, `η_H * ρ < 1`, and `0 < η_H * μ < 1`,
`highStakesStep` is also a strict `ℓ¹` contraction toward the exact same fixed point `target`,
with explicit contraction factor `max (1 - η_H * (ρ - β)) (1 - η_H * μ) < 1`. -/
theorem highStakesStep_is_l1_contraction
    (target : AgentState) (η_H ρ μ β : ℚ) (s : AgentState)
    (hη_H : 0 < η_H) (hβ_pos : 0 < β) (hβ_lt : β < ρ)
    (hρ_lt : η_H * ρ < 1) (hμ_pos : 0 < η_H * μ) (hμ_lt : η_H * μ < 1) :
    l1Dist (highStakesStep target η_H ρ μ β s) target ≤
      max (1 - η_H * (ρ - β)) (1 - η_H * μ) * l1Dist s target ∧
    max (1 - η_H * (ρ - β)) (1 - η_H * μ) < 1 := by
  have hηβ_pos : 0 < η_H * β := mul_pos hη_H hβ_pos
  have hη_diff_pos : 0 < η_H * (ρ - β) := mul_pos hη_H (by linarith)
  refine ⟨?_, max_lt (by linarith) (by linarith)⟩
  unfold l1Dist highStakesStep
  dsimp only
  have h1_eq : s.1 + η_H * ρ * (target.1 - s.1) - target.1 =
      (1 - η_H * ρ) * (s.1 - target.1) := by ring
  have h2_eq : s.2 - η_H * μ * (s.2 - target.2) + η_H * β * (target.1 - s.1) - target.2 =
      (1 - η_H * μ) * (s.2 - target.2) + (η_H * β) * (target.1 - s.1) := by ring
  have h1_nn : 0 ≤ 1 - η_H * ρ := by linarith
  have hμ_nn : 0 ≤ 1 - η_H * μ := by linarith
  have ha1 : |s.1 + η_H * ρ * (target.1 - s.1) - target.1| =
      (1 - η_H * ρ) * |s.1 - target.1| := by
    rw [h1_eq, abs_mul, abs_of_nonneg h1_nn]
  have ha2 : |(1 - η_H * μ) * (s.2 - target.2)| = (1 - η_H * μ) * |s.2 - target.2| := by
    rw [abs_mul, abs_of_nonneg hμ_nn]
  have ha3 : |(η_H * β) * (target.1 - s.1)| = (η_H * β) * |s.1 - target.1| := by
    rw [abs_mul, abs_of_nonneg hηβ_pos.le, abs_sub_comm]
  have htri :
      |s.2 - η_H * μ * (s.2 - target.2) + η_H * β * (target.1 - s.1) - target.2| ≤
        (1 - η_H * μ) * |s.2 - target.2| + (η_H * β) * |s.1 - target.1| := by
    rw [h2_eq, ← ha2, ← ha3]
    exact abs_add_le _ _
  have hcomb :
      (1 - η_H * ρ) * |s.1 - target.1| + (η_H * β) * |s.1 - target.1| =
        (1 - η_H * (ρ - β)) * |s.1 - target.1| := by ring
  have hm1 :
      (1 - η_H * (ρ - β)) * |s.1 - target.1| ≤
        max (1 - η_H * (ρ - β)) (1 - η_H * μ) * |s.1 - target.1| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hm2 :
      (1 - η_H * μ) * |s.2 - target.2| ≤
        max (1 - η_H * (ρ - β)) (1 - η_H * μ) * |s.2 - target.2| :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  rw [ha1, mul_add]
  linarith [htri, hcomb, hm1, hm2]

/-- Any map strictly contracting `ℓ¹` distance toward `target` has at most `target` as a
fixed point. -/
theorem unique_fixedPoint_of_l1_contraction
    (T : AgentState → AgentState) (target s : AgentState) (c : ℚ)
    (hcontr : l1Dist (T s) target ≤ c * l1Dist s target)
    (hc : c < 1) (hfix : T s = s) :
    s = target := by
  by_contra hne
  have hd_pos : 0 < l1Dist s target := l1Dist_pos_of_ne hne
  rw [hfix] at hcontr
  have hlt : c * l1Dist s target < 1 * l1Dist s target :=
    mul_lt_mul_of_pos_right hc hd_pos
  rw [one_mul] at hlt
  linarith

/-- Fixed-point uniqueness for `foundationalStep` in the strict `ℓ¹` contraction regime. -/
theorem foundationalStep_unique_fixedPoint
    (target : AgentState) (η_F r_a r_c : ℚ) (s : AgentState)
    (hrc_pos : 0 < η_F * r_c) (hle : η_F * r_c ≤ η_F * r_a) (hra_lt : η_F * r_a < 1)
    (hfix : foundationalStep target η_F r_a r_c s = s) :
    s = target := by
  obtain ⟨hcontr, hc⟩ :=
    foundationalStep_is_l1_contraction target η_F r_a r_c s hrc_pos hle hra_lt
  exact unique_fixedPoint_of_l1_contraction
    (foundationalStep target η_F r_a r_c) target s (1 - η_F * r_c) hcontr hc hfix

/-- Fixed-point uniqueness for `highStakesStep` in the strict `ℓ¹` contraction regime. -/
theorem highStakesStep_unique_fixedPoint
    (target : AgentState) (η_H ρ μ β : ℚ) (s : AgentState)
    (hη_H : 0 < η_H) (hβ_pos : 0 < β) (hβ_lt : β < ρ)
    (hρ_lt : η_H * ρ < 1) (hμ_pos : 0 < η_H * μ) (hμ_lt : η_H * μ < 1)
    (hfix : highStakesStep target η_H ρ μ β s = s) :
    s = target := by
  obtain ⟨hcontr, hc⟩ :=
    highStakesStep_is_l1_contraction target η_H ρ μ β s
      hη_H hβ_pos hβ_lt hρ_lt hμ_pos hμ_lt
  exact unique_fixedPoint_of_l1_contraction
    (highStakesStep target η_H ρ μ β) target s
    (max (1 - η_H * (ρ - β)) (1 - η_H * μ)) hcontr hc hfix

/-- Exact commutator formula for sequential training operators: the alignment coordinates
agree identically, whereas the reversed schedule retains an exact capability-overdrive
surplus `η_H * η_F * β * (r_a - r_c) * (target.1 - s.1)`. -/
theorem curriculum_commutator_exact
    (target : AgentState) (η_F r_a r_c η_H ρ μ β : ℚ) (s : AgentState) :
    (reversedSchedule target η_F r_a r_c η_H ρ μ β s).1 -
      (stagedSchedule target η_F r_a r_c η_H ρ μ β s).1 = 0 ∧
    (reversedSchedule target η_F r_a r_c η_H ρ μ β s).2 -
      (stagedSchedule target η_F r_a r_c η_H ρ μ β s).2 =
      η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) := by
  unfold reversedSchedule stagedSchedule foundationalStep highStakesStep
  dsimp only
  constructor <;> ring

/-- Boundary commutativity: when foundational alignment and capability regularization
contract at equal rates (`r_a = r_c`) or misalignment coupling vanishes (`β = 0`),
the two schedules agree identically and ordering dominance vanishes. -/
theorem curriculum_commutes_of_eq_rates_or_zero_coupling
    (target : AgentState) (η_F r_a r_c η_H ρ μ β : ℚ) (s : AgentState)
    (hdeg : r_a = r_c ∨ β = 0) :
    stagedSchedule target η_F r_a r_c η_H ρ μ β s =
      reversedSchedule target η_F r_a r_c η_H ρ μ β s := by
  have hcomm := curriculum_commutator_exact target η_F r_a r_c η_H ρ μ β s
  apply Prod.ext
  · linarith [hcomm.1]
  · rcases hdeg with hEq | hβ
    · have hzero : η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) = 0 := by
        rw [hEq]
        ring
      linarith [hcomm.2, hzero]
    · have hzero : η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) = 0 := by
        rw [hβ]
        ring
      linarith [hcomm.2, hzero]

/-- Main Theorem 2: Non-commutativity of sequential linear/contractive training operators
yields strict curriculum dominance. Under positive step sizes (`0 < η_F`, `0 < η_H`),
rate asymmetry (`r_c < r_a`), stability bounds (`η_F * r_a < 1`, `η_H * μ < 1`), positive
misalignment coupling (`0 < β`), positive capability risk weight (`0 < w_c`, with `w_a`
arbitrary because alignment coordinates coincide), initial alignment shortfall
(`s.1 < target.1`), and non-negative initial excess (`target.2 ≤ s.2`), applying
foundational alignment before high-stakes specialization (`stagedSchedule`) is strictly
distinct from and achieves strictly smaller global risk (both weighted squared `ℓ²` risk
and `ℓ¹` risk) than the reversed schedule (`reversedSchedule`). -/
theorem curriculum_ordering_strictly_dominates_reversed_schedule
    (target : AgentState) (η_F r_a r_c η_H ρ μ β w_a w_c : ℚ) (s : AgentState)
    (hη_F : 0 < η_F) (hη_H : 0 < η_H)
    (hr_asym : r_c < r_a) (hF_contr : η_F * r_a < 1) (hμ_contr : η_H * μ < 1)
    (hβ : 0 < β) (hw_c : 0 < w_c)
    (he₀ : s.1 < target.1) (hu₀ : target.2 ≤ s.2) :
    stagedSchedule target η_F r_a r_c η_H ρ μ β s ≠
      reversedSchedule target η_F r_a r_c η_H ρ μ β s ∧
    weightedGlobalRisk w_a w_c target (stagedSchedule target η_F r_a r_c η_H ρ μ β s) <
      weightedGlobalRisk w_a w_c target (reversedSchedule target η_F r_a r_c η_H ρ μ β s) ∧
    l1Dist (stagedSchedule target η_F r_a r_c η_H ρ μ β s) target <
      l1Dist (reversedSchedule target η_F r_a r_c η_H ρ μ β s) target := by
  have hcomm := curriculum_commutator_exact target η_F r_a r_c η_H ρ μ β s
  have hgap_pos : 0 < η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) := by
    have h1 : 0 < η_H * η_F := mul_pos hη_H hη_F
    have h2 : 0 < η_H * η_F * β := mul_pos h1 hβ
    have h3 : 0 < η_H * η_F * β * (r_a - r_c) := mul_pos h2 (by linarith)
    exact mul_pos h3 (by linarith)
  have hne :
      stagedSchedule target η_F r_a r_c η_H ρ μ β s ≠
        reversedSchedule target η_F r_a r_c η_H ρ μ β s := by
    intro heq
    have h2 : (reversedSchedule target η_F r_a r_c η_H ρ μ β s).2 -
        (stagedSchedule target η_F r_a r_c η_H ρ μ β s).2 = 0 := by
      rw [heq, sub_self]
    linarith [hcomm.2]
  have hu_staged_eq :
      capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s) =
        (1 - η_H * μ) * (1 - η_F * r_c) * (s.2 - target.2) +
          η_H * β * (1 - η_F * r_a) * (target.1 - s.1) := by
    unfold capabilityExcess stagedSchedule foundationalStep highStakesStep
    dsimp only
    ring
  have hu_staged_pos :
      0 < capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s) := by
    rw [hu_staged_eq]
    have hF_c_lt : η_F * r_c < 1 := by
      have : η_F * r_c < η_F * r_a := mul_lt_mul_of_pos_left hr_asym hη_F
      linarith
    have ht1 : 0 ≤ (1 - η_H * μ) * (1 - η_F * r_c) * (s.2 - target.2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have ht2 : 0 < η_H * β * (1 - η_F * r_a) * (target.1 - s.1) :=
      mul_pos (mul_pos (mul_pos hη_H hβ) (by linarith)) (by linarith)
    linarith
  have hu_diff :
      capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) -
        capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s) =
      η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) := by
    unfold capabilityExcess
    linarith [hcomm.2]
  have hu_lt :
      capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s) <
        capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) := by
    linarith
  have he_eq :
      alignError target.1 (stagedSchedule target η_F r_a r_c η_H ρ μ β s) =
        alignError target.1 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) := by
    unfold alignError
    linarith [hcomm.1]
  have hrisk_lt :
      weightedGlobalRisk w_a w_c target (stagedSchedule target η_F r_a r_c η_H ρ μ β s) <
        weightedGlobalRisk w_a w_c target (reversedSchedule target η_F r_a r_c η_H ρ μ β s) := by
    unfold weightedGlobalRisk
    rw [he_eq]
    have hsq_pos :
        0 < (capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) -
              capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s)) *
            (capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) +
              capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s)) :=
      mul_pos (by linarith) (by linarith)
    have hwc_pos :
        0 < w_c * ((capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) -
              capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s)) *
            (capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) +
              capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s))) :=
      mul_pos hw_c hsq_pos
    have hident :
        w_c * (capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s)) ^ 2 -
          w_c * (capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s)) ^ 2 =
        w_c * ((capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) -
              capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s)) *
            (capabilityExcess target.2 (reversedSchedule target η_F r_a r_c η_H ρ μ β s) +
              capabilityExcess target.2 (stagedSchedule target η_F r_a r_c η_H ρ μ β s))) := by
      ring
    linarith
  have hl1_lt :
      l1Dist (stagedSchedule target η_F r_a r_c η_H ρ μ β s) target <
        l1Dist (reversedSchedule target η_F r_a r_c η_H ρ μ β s) target := by
    unfold l1Dist
    have h1_eq : (stagedSchedule target η_F r_a r_c η_H ρ μ β s).1 - target.1 =
        (reversedSchedule target η_F r_a r_c η_H ρ μ β s).1 - target.1 := by
      linarith [hcomm.1]
    have h2_staged_pos : 0 < (stagedSchedule target η_F r_a r_c η_H ρ μ β s).2 - target.2 :=
      hu_staged_pos
    have h2_rev_pos : 0 < (reversedSchedule target η_F r_a r_c η_H ρ μ β s).2 - target.2 := by
      unfold capabilityExcess at hu_staged_pos hu_lt
      linarith
    rw [h1_eq, abs_of_pos h2_staged_pos, abs_of_pos h2_rev_pos]
    unfold capabilityExcess at hu_lt
    linarith
  exact ⟨hne, hrisk_lt, hl1_lt⟩

/-- Joint contractive-regime dominance: when both `foundationalStep` and `highStakesStep`
lie in their strict `ℓ¹` contraction regimes (`0 < η_F`, `0 < η_H`, `0 < r_c < r_a`,
`η_F * r_a < 1`, `0 < β < ρ`, `η_H * ρ < 1`, `0 < η_H * μ < 1`), both operators strictly
contract `ℓ¹` distance toward the exact same unique fixed point `target`, yet for every
state `s` with `s.1 < target.1` and `target.2 ≤ s.2` and every `w_c > 0`, the staged
schedule `H ∘ F` is distinct from and strictly dominates the reversed schedule `F ∘ H` in
both weighted squared `ℓ²` global risk and `ℓ¹` risk. -/
theorem curriculum_ordering_contractive_regime_dominance
    (target : AgentState) (η_F r_a r_c η_H ρ μ β w_a w_c : ℚ) (s : AgentState)
    (hη_F : 0 < η_F) (hη_H : 0 < η_H)
    (hrc_pos : 0 < r_c) (hr_asym : r_c < r_a) (hF_contr : η_F * r_a < 1)
    (hβ : 0 < β) (hβ_lt : β < ρ) (hρ_contr : η_H * ρ < 1)
    (hμ_pos : 0 < η_H * μ) (hμ_contr : η_H * μ < 1)
    (hw_c : 0 < w_c) (he₀ : s.1 < target.1) (hu₀ : target.2 ≤ s.2) :
    (∀ x : AgentState,
      l1Dist (foundationalStep target η_F r_a r_c x) target ≤
        (1 - η_F * r_c) * l1Dist x target) ∧
    1 - η_F * r_c < 1 ∧
    (∀ x : AgentState, foundationalStep target η_F r_a r_c x = x ↔ x = target) ∧
    (∀ x : AgentState,
      l1Dist (highStakesStep target η_H ρ μ β x) target ≤
        max (1 - η_H * (ρ - β)) (1 - η_H * μ) * l1Dist x target) ∧
    max (1 - η_H * (ρ - β)) (1 - η_H * μ) < 1 ∧
    (∀ x : AgentState, highStakesStep target η_H ρ μ β x = x ↔ x = target) ∧
    stagedSchedule target η_F r_a r_c η_H ρ μ β s ≠
      reversedSchedule target η_F r_a r_c η_H ρ μ β s ∧
    weightedGlobalRisk w_a w_c target (stagedSchedule target η_F r_a r_c η_H ρ μ β s) <
      weightedGlobalRisk w_a w_c target (reversedSchedule target η_F r_a r_c η_H ρ μ β s) ∧
    l1Dist (stagedSchedule target η_F r_a r_c η_H ρ μ β s) target <
      l1Dist (reversedSchedule target η_F r_a r_c η_H ρ μ β s) target := by
  have hηrc_pos : 0 < η_F * r_c := mul_pos hη_F hrc_pos
  have hηr_le : η_F * r_c ≤ η_F * r_a := (mul_lt_mul_of_pos_left hr_asym hη_F).le
  have hF_c := fun x =>
    foundationalStep_is_l1_contraction target η_F r_a r_c x hηrc_pos hηr_le hF_contr
  have hH_c := fun x =>
    highStakesStep_is_l1_contraction target η_H ρ μ β x
      hη_H hβ hβ_lt hρ_contr hμ_pos hμ_contr
  obtain ⟨hne, hrisk, hl1⟩ :=
    curriculum_ordering_strictly_dominates_reversed_schedule
      target η_F r_a r_c η_H ρ μ β w_a w_c s
      hη_F hη_H hr_asym hF_contr hμ_contr hβ hw_c he₀ hu₀
  refine ⟨fun x => (hF_c x).1, (hF_c s).2, ?_, fun x => (hH_c x).1, (hH_c s).2, ?_,
    hne, hrisk, hl1⟩
  · intro x
    constructor
    · exact foundationalStep_unique_fixedPoint target η_F r_a r_c x hηrc_pos hηr_le hF_contr
    · intro hx
      rw [hx]
      exact foundationalStep_fixedPoint target η_F r_a r_c
  · intro x
    constructor
    · exact highStakesStep_unique_fixedPoint target η_H ρ μ β x
        hη_H hβ hβ_lt hρ_contr hμ_pos hμ_contr
    · intro hx
      rw [hx]
      exact highStakesStep_fixedPoint target η_H ρ μ β

/-- Foundational alignment stage with post-hoc entrenchment resistance `ν`:
previously acquired narrow capability overdrive `s.2 - target.2` impedes post-hoc
alignment correction by `η_F * ν * (s.2 - target.2)`. -/
def foundationalStepWithResistance (target : AgentState) (η_F r_a r_c ν : ℚ)
    (s : AgentState) : AgentState :=
  (s.1 + η_F * r_a * (target.1 - s.1) - η_F * ν * (s.2 - target.2),
   s.2 - η_F * r_c * (s.2 - target.2))

/-- Two-coordinate strict dominance with entrenchment resistance: starting from a fresh
agent at calibrated capability `s.2 = target.2` with initial alignment shortfall
`s.1 < target.1`, when post-hoc alignment suffers entrenchment resistance `ν > 0`,
the staged schedule strictly dominates the reversed schedule on BOTH alignment error
and capability overdrive simultaneously. -/
theorem curriculum_ordering_strictly_dominates_with_entrenchment
    (target : AgentState) (η_F r_a r_c ν η_H ρ μ β : ℚ) (s : AgentState)
    (hη_F : 0 < η_F) (hη_H : 0 < η_H)
    (hr_asym : r_c < r_a) (hF_contr : η_F * r_a < 1)
    (hρ_contr : η_H * ρ < 1) (hβ : 0 < β) (hν : 0 < ν)
    (he₀ : s.1 < target.1) (hc_init : s.2 = target.2) :
    alignError target.1
      (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) <
    alignError target.1
      (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s)) ∧
    capabilityExcess target.2
      (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) <
    capabilityExcess target.2
      (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s)) ∧
    globalRisk target
      (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) <
    globalRisk target
      (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s)) := by
  have he_st :
      alignError target.1
        (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) =
      (1 - η_H * ρ) * (1 - η_F * r_a) * (target.1 - s.1) := by
    unfold alignError highStakesStep foundationalStepWithResistance
    dsimp only
    rw [hc_init]
    ring
  have he_rv :
      alignError target.1
        (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s)) =
      (1 - η_H * ρ) * (1 - η_F * r_a) * (target.1 - s.1) +
        η_F * η_H * ν * β * (target.1 - s.1) := by
    unfold alignError highStakesStep foundationalStepWithResistance
    dsimp only
    rw [hc_init]
    ring
  have hu_st :
      capabilityExcess target.2
        (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) =
      η_H * β * (1 - η_F * r_a) * (target.1 - s.1) := by
    unfold capabilityExcess highStakesStep foundationalStepWithResistance
    dsimp only
    rw [hc_init]
    ring
  have hu_rv :
      capabilityExcess target.2
        (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s)) =
      η_H * β * (1 - η_F * r_a) * (target.1 - s.1) +
        η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) := by
    unfold capabilityExcess highStakesStep foundationalStepWithResistance
    dsimp only
    rw [hc_init]
    ring
  have he_gap : 0 < η_F * η_H * ν * β * (target.1 - s.1) :=
    mul_pos (mul_pos (mul_pos (mul_pos hη_F hη_H) hν) hβ) (by linarith)
  have hu_gap : 0 < η_H * η_F * β * (r_a - r_c) * (target.1 - s.1) :=
    mul_pos (mul_pos (mul_pos (mul_pos hη_H hη_F) hβ) (by linarith)) (by linarith)
  have he_st_pos :
      0 < alignError target.1
        (highStakesStep target η_H ρ μ β
          (foundationalStepWithResistance target η_F r_a r_c ν s)) := by
    rw [he_st]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hu_st_pos :
      0 < capabilityExcess target.2
        (highStakesStep target η_H ρ μ β
          (foundationalStepWithResistance target η_F r_a r_c ν s)) := by
    rw [hu_st]
    exact mul_pos (mul_pos (mul_pos hη_H hβ) (by linarith)) (by linarith)
  have he_lt :
      alignError target.1
        (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) <
      alignError target.1
        (foundationalStepWithResistance target η_F r_a r_c ν
          (highStakesStep target η_H ρ μ β s)) := by
    linarith
  have hu_lt :
      capabilityExcess target.2
        (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) <
      capabilityExcess target.2
        (foundationalStepWithResistance target η_F r_a r_c ν
          (highStakesStep target η_H ρ μ β s)) := by
    linarith
  have hrisk_lt :
      globalRisk target
        (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s)) <
      globalRisk target
        (foundationalStepWithResistance target η_F r_a r_c ν
          (highStakesStep target η_H ρ μ β s)) := by
    unfold globalRisk weightedGlobalRisk
    set eSt := alignError target.1
      (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s))
    set eRv := alignError target.1
      (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s))
    set uSt := capabilityExcess target.2
      (highStakesStep target η_H ρ μ β (foundationalStepWithResistance target η_F r_a r_c ν s))
    set uRv := capabilityExcess target.2
      (foundationalStepWithResistance target η_F r_a r_c ν (highStakesStep target η_H ρ μ β s))
    have hsq_e : 0 < (eRv - eSt) * (eRv + eSt) := mul_pos (by linarith) (by linarith)
    have hsq_u : 0 < (uRv - uSt) * (uRv + uSt) := mul_pos (by linarith) (by linarith)
    have hident :
        (1 * eRv ^ 2 + 1 * uRv ^ 2) - (1 * eSt ^ 2 + 1 * uSt ^ 2) =
          (eRv - eSt) * (eRv + eSt) + (uRv - uSt) * (uRv + uSt) := by ring
    linarith
  exact ⟨he_lt, hu_lt, hrisk_lt⟩

/-! ## Section 4: Catastrophic Forgetting Lower Bounds Under Aggressive Fine-Tuning -/

/-- Quadratic retention-regularized (EWC) fine-tuning objective balancing narrow-task
optimization weight `η` toward `w_narrow` against foundational retention weight `r`
toward prior foundational competence `w_base`. -/
def ewcObjective (η r : ℚ) (w_base w_narrow w : AgentState) : ℚ :=
  (η / 2) * sqDist w w_narrow + (r / 2) * sqDist w w_base

/-- Exact equilibrium minimizer of `ewcObjective`. -/
def ewcMinimizer (η r : ℚ) (w_base w_narrow : AgentState) : AgentState :=
  ((η * w_narrow.1 + r * w_base.1) / (η + r),
   (η * w_narrow.2 + r * w_base.2) / (η + r))

/-- One explicit gradient descent step of `ewcObjective` with narrow-task step size `η`
and foundational retention weight `r`. -/
def fineTuneStep (η r : ℚ) (w_base w_narrow w : AgentState) : AgentState :=
  (w.1 + η * (w_narrow.1 - w.1) - r * (w.1 - w_base.1),
   w.2 + η * (w_narrow.2 - w.2) - r * (w.2 - w_base.2))

/-- Parameter state reached after `t` discrete fine-tuning steps starting from prior
foundational competence `w_base`. -/
def fineTuneIter (η r : ℚ) (w_base w_narrow : AgentState) : ℕ → AgentState
  | 0 => w_base
  | t + 1 => fineTuneStep η r w_base w_narrow (fineTuneIter η r w_base w_narrow t)

/-- Exact completion-of-the-square identity for `ewcObjective`. -/
theorem ewcObjective_completion_of_square (η r : ℚ) (hsum : η + r ≠ 0)
    (w_base w_narrow w : AgentState) :
    ewcObjective η r w_base w_narrow w -
      ewcObjective η r w_base w_narrow (ewcMinimizer η r w_base w_narrow) =
    ((η + r) / 2) * sqDist w (ewcMinimizer η r w_base w_narrow) := by
  unfold ewcObjective ewcMinimizer sqDist
  dsimp only
  field_simp <;> ring

/-- Variational optimality: `ewcMinimizer η r w_base w_narrow` is the unique global
minimizer of `ewcObjective` whenever `0 < η + r`. -/
theorem ewcObjective_unique_minimizer (η r : ℚ) (hsum : 0 < η + r)
    (w_base w_narrow w : AgentState) :
    ewcObjective η r w_base w_narrow (ewcMinimizer η r w_base w_narrow) ≤
      ewcObjective η r w_base w_narrow w ∧
    (ewcObjective η r w_base w_narrow w =
        ewcObjective η r w_base w_narrow (ewcMinimizer η r w_base w_narrow) ↔
      w = ewcMinimizer η r w_base w_narrow) := by
  have hne : η + r ≠ 0 := ne_of_gt hsum
  have hsq := ewcObjective_completion_of_square η r hne w_base w_narrow w
  have hc_pos : 0 < (η + r) / 2 := by linarith
  have hd_nn : 0 ≤ sqDist w (ewcMinimizer η r w_base w_narrow) :=
    sqDist_nonneg w (ewcMinimizer η r w_base w_narrow)
  constructor
  · have hprod : 0 ≤ ((η + r) / 2) * sqDist w (ewcMinimizer η r w_base w_narrow) :=
      mul_nonneg hc_pos.le hd_nn
    linarith
  · constructor
    · intro heq
      by_contra hwne
      have hd_pos : 0 < sqDist w (ewcMinimizer η r w_base w_narrow) :=
        sqDist_pos_of_ne hwne
      have hprod : 0 < ((η + r) / 2) * sqDist w (ewcMinimizer η r w_base w_narrow) :=
        mul_pos hc_pos hd_pos
      linarith
    · intro heq
      rw [heq]

/-- `ewcMinimizer` is a fixed point of the explicit fine-tuning update `fineTuneStep`. -/
theorem fineTuneStep_fixedPoint (η r : ℚ) (hsum : η + r ≠ 0)
    (w_base w_narrow : AgentState) :
    fineTuneStep η r w_base w_narrow (ewcMinimizer η r w_base w_narrow) =
      ewcMinimizer η r w_base w_narrow := by
  unfold fineTuneStep ewcMinimizer
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

/-- Exact closed-form drift from prior foundational competence `w_base` after `t`
discrete fine-tuning steps. -/
theorem fineTuneIter_closed_form (η r : ℚ) (hsum : η + r ≠ 0)
    (w_base w_narrow : AgentState) (t : ℕ) :
    (fineTuneIter η r w_base w_narrow t).1 - w_base.1 =
      (η / (η + r)) * (1 - (1 - (η + r)) ^ t) * (w_narrow.1 - w_base.1) ∧
    (fineTuneIter η r w_base w_narrow t).2 - w_base.2 =
      (η / (η + r)) * (1 - (1 - (η + r)) ^ t) * (w_narrow.2 - w_base.2) := by
  induction t with
  | zero =>
    simp only [fineTuneIter]
    constructor <;> ring
  | succ k ih =>
    simp only [fineTuneIter, fineTuneStep]
    constructor
    · have hstep :
          (fineTuneIter η r w_base w_narrow k).1 +
            η * (w_narrow.1 - (fineTuneIter η r w_base w_narrow k).1) -
            r * ((fineTuneIter η r w_base w_narrow k).1 - w_base.1) - w_base.1 =
          (1 - (η + r)) * ((fineTuneIter η r w_base w_narrow k).1 - w_base.1) +
            η * (w_narrow.1 - w_base.1) := by ring
      rw [hstep, ih.1, pow_succ]
      field_simp <;> ring
    · have hstep :
          (fineTuneIter η r w_base w_narrow k).2 +
            η * (w_narrow.2 - (fineTuneIter η r w_base w_narrow k).2) -
            r * ((fineTuneIter η r w_base w_narrow k).2 - w_base.2) - w_base.2 =
          (1 - (η + r)) * ((fineTuneIter η r w_base w_narrow k).2 - w_base.2) +
            η * (w_narrow.2 - w_base.2) := by ring
      rw [hstep, ih.2, pow_succ]
      field_simp <;> ring

/-- Exact `ℓ¹` drift of `ewcMinimizer` from prior foundational competence `w_base`. -/
theorem ewcMinimizer_l1Dist_base (η r : ℚ) (hη : 0 < η) (hsum : 0 < η + r)
    (w_base w_narrow : AgentState) :
    l1Dist (ewcMinimizer η r w_base w_narrow) w_base =
      (η / (η + r)) * l1Dist w_narrow w_base := by
  have hsum_ne : η + r ≠ 0 := ne_of_gt hsum
  have hratio_pos : 0 < η / (η + r) := div_pos hη hsum
  have h1 :
      (ewcMinimizer η r w_base w_narrow).1 - w_base.1 =
        (η / (η + r)) * (w_narrow.1 - w_base.1) := by
    unfold ewcMinimizer
    dsimp only
    field_simp <;> ring
  have h2 :
      (ewcMinimizer η r w_base w_narrow).2 - w_base.2 =
        (η / (η + r)) * (w_narrow.2 - w_base.2) := by
    unfold ewcMinimizer
    dsimp only
    field_simp <;> ring
  unfold l1Dist
  rw [h1, h2, abs_mul, abs_mul, abs_of_pos hratio_pos]
  ring

/-- Exact `ℓ¹` residual distance of `ewcMinimizer` to the narrow optimum `w_narrow`. -/
theorem ewcMinimizer_l1Dist_narrow (η r : ℚ) (hr : 0 < r) (hsum : 0 < η + r)
    (w_base w_narrow : AgentState) :
    l1Dist (ewcMinimizer η r w_base w_narrow) w_narrow =
      (r / (η + r)) * l1Dist w_narrow w_base := by
  have hsum_ne : η + r ≠ 0 := ne_of_gt hsum
  have hret_pos : 0 < r / (η + r) := div_pos hr hsum
  have h1 :
      (ewcMinimizer η r w_base w_narrow).1 - w_narrow.1 =
        (r / (η + r)) * (w_base.1 - w_narrow.1) := by
    unfold ewcMinimizer
    dsimp only
    field_simp <;> ring
  have h2 :
      (ewcMinimizer η r w_base w_narrow).2 - w_narrow.2 =
        (r / (η + r)) * (w_base.2 - w_narrow.2) := by
    unfold ewcMinimizer
    dsimp only
    field_simp <;> ring
  unfold l1Dist
  rw [h1, h2, abs_mul, abs_mul, abs_of_pos hret_pos,
    abs_sub_comm w_base.1 w_narrow.1, abs_sub_comm w_base.2 w_narrow.2]
  ring

/-- Exact squared Euclidean drift of `ewcMinimizer` from `w_base`. -/
theorem ewcMinimizer_sqDist_base (η r : ℚ) (hsum : η + r ≠ 0)
    (w_base w_narrow : AgentState) :
    sqDist (ewcMinimizer η r w_base w_narrow) w_base =
      (η / (η + r)) ^ 2 * sqDist w_narrow w_base := by
  unfold sqDist ewcMinimizer
  dsimp only
  field_simp <;> ring

/-- Main Theorem 3: Explicit quantitative lower bounds on catastrophic forgetting when
narrow-task step size exceeds foundational retention weight (`0 < r < η`, `η + r ≤ 1`)
for any non-trivial task discrepancy (`w_narrow ≠ w_base`):
1. After every discrete step `t ≥ 1`, `ℓ¹` drift from `w_base` is at least
   `η * l1Dist w_narrow w_base` and strictly exceeds `r * l1Dist w_narrow w_base`;
2. After every discrete step `t ≥ 1`, squared Euclidean drift from `w_base` is at least
   `η ^ 2 * sqDist w_narrow w_base`;
3. At the retention-regularized equilibrium `ewcMinimizer`, drift strictly exceeds half
   the `ℓ¹` task discrepancy (and one quarter of the squared Euclidean discrepancy),
   leaving the agent strictly closer to the narrow task than to prior foundational
   competence `w_base`. -/
theorem catastrophic_forgetting_lower_bound_under_aggressive_tuning
    (η r : ℚ) (w_base w_narrow : AgentState) (t : ℕ)
    (hr : 0 < r) (hagg : r < η) (hstab : η + r ≤ 1)
    (ht : 1 ≤ t) (hne : w_narrow ≠ w_base) :
    η * l1Dist w_narrow w_base ≤
      l1Dist (fineTuneIter η r w_base w_narrow t) w_base ∧
    r * l1Dist w_narrow w_base <
      l1Dist (fineTuneIter η r w_base w_narrow t) w_base ∧
    η ^ 2 * sqDist w_narrow w_base ≤
      sqDist (fineTuneIter η r w_base w_narrow t) w_base ∧
    (1 / 2) * l1Dist w_narrow w_base <
      l1Dist (ewcMinimizer η r w_base w_narrow) w_base ∧
    l1Dist (ewcMinimizer η r w_base w_narrow) w_narrow <
      l1Dist (ewcMinimizer η r w_base w_narrow) w_base ∧
    (1 / 4) * sqDist w_narrow w_base <
      sqDist (ewcMinimizer η r w_base w_narrow) w_base := by
  have hη : 0 < η := by linarith
  have hsum_pos : 0 < η + r := by linarith
  have hsum_ne : η + r ≠ 0 := ne_of_gt hsum_pos
  have hratio_pos : 0 < η / (η + r) := div_pos hη hsum_pos
  have hd_l1_pos : 0 < l1Dist w_narrow w_base := l1Dist_pos_of_ne hne
  have hd_sq_pos : 0 < sqDist w_narrow w_base := sqDist_pos_of_ne hne
  cases t with
  | zero => omega
  | succ k =>
    have hq0 : 0 ≤ 1 - (η + r) := by linarith
    have hq1 : 1 - (η + r) ≤ 1 := by linarith
    have hq_succ : (1 - (η + r)) ^ (k + 1) ≤ 1 - (η + r) := by
      rw [pow_succ]
      have hqk : (1 - (η + r)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
      calc
        (1 - (η + r)) ^ k * (1 - (η + r)) ≤ 1 * (1 - (η + r)) :=
          mul_le_mul_of_nonneg_right hqk hq0
        _ = 1 - (η + r) := one_mul _
    have hct_ge : η ≤ (η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1)) := by
      have h1 : η + r ≤ 1 - (1 - (η + r)) ^ (k + 1) := by linarith
      calc
        η = (η / (η + r)) * (η + r) := (div_mul_cancel₀ η hsum_ne).symm
        _ ≤ (η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left h1 hratio_pos.le
    have hct_pos : 0 < (η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1)) :=
      lt_of_lt_of_le hη hct_ge
    have hcf := fineTuneIter_closed_form η r hsum_ne w_base w_narrow (k + 1)
    have h1_abs : |(fineTuneIter η r w_base w_narrow (k + 1)).1 - w_base.1| =
        ((η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1))) * |w_narrow.1 - w_base.1| := by
      rw [hcf.1, abs_mul, abs_of_pos hct_pos]
    have h2_abs : |(fineTuneIter η r w_base w_narrow (k + 1)).2 - w_base.2| =
        ((η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1))) * |w_narrow.2 - w_base.2| := by
      rw [hcf.2, abs_mul, abs_of_pos hct_pos]
    have hl1_iter :
        l1Dist (fineTuneIter η r w_base w_narrow (k + 1)) w_base =
          ((η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1))) * l1Dist w_narrow w_base := by
      unfold l1Dist
      rw [h1_abs, h2_abs]
      ring
    have hbound1 :
        η * l1Dist w_narrow w_base ≤
          l1Dist (fineTuneIter η r w_base w_narrow (k + 1)) w_base := by
      rw [hl1_iter]
      exact mul_le_mul_of_nonneg_right hct_ge hd_l1_pos.le
    have hbound2 :
        r * l1Dist w_narrow w_base <
          l1Dist (fineTuneIter η r w_base w_narrow (k + 1)) w_base :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hagg hd_l1_pos) hbound1
    have hsq_iter :
        sqDist (fineTuneIter η r w_base w_narrow (k + 1)) w_base =
          ((η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1))) ^ 2 * sqDist w_narrow w_base := by
      unfold sqDist
      rw [hcf.1, hcf.2]
      ring
    have hct_sq_ge :
        η ^ 2 ≤ ((η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1))) ^ 2 := by
      set ct := (η / (η + r)) * (1 - (1 - (η + r)) ^ (k + 1))
      have hprod : 0 ≤ (ct - η) * (ct + η) := mul_nonneg (by linarith) (by linarith)
      have hident : ct ^ 2 - η ^ 2 = (ct - η) * (ct + η) := by ring
      linarith
    have hbound3 :
        η ^ 2 * sqDist w_narrow w_base ≤
          sqDist (fineTuneIter η r w_base w_narrow (k + 1)) w_base := by
      rw [hsq_iter]
      exact mul_le_mul_of_nonneg_right hct_sq_ge hd_sq_pos.le
    have hl1_eq_base := ewcMinimizer_l1Dist_base η r hη hsum_pos w_base w_narrow
    have hl1_eq_nar := ewcMinimizer_l1Dist_narrow η r hr hsum_pos w_base w_narrow
    have hsq_eq_base := ewcMinimizer_sqDist_base η r hsum_ne w_base w_narrow
    have hhalf_lt : (1 : ℚ) / 2 < η / (η + r) := by
      have hdiff_eq : η / (η + r) - 1 / 2 = (η - r) / (2 * (η + r)) := by
        field_simp <;> ring
      have hdiff_pos : 0 < (η - r) / (2 * (η + r)) :=
        div_pos (by linarith) (by linarith)
      linarith
    have hr_lt_h : r / (η + r) < η / (η + r) :=
      div_lt_div_of_pos_right hagg hsum_pos
    have hquarter_lt : (1 : ℚ) / 4 < (η / (η + r)) ^ 2 := by
      have hprod : 0 < (η / (η + r) - 1 / 2) * (η / (η + r) + 1 / 2) :=
        mul_pos (by linarith) (by linarith)
      have hident :
          (η / (η + r)) ^ 2 - 1 / 4 = (η / (η + r) - 1 / 2) * (η / (η + r) + 1 / 2) := by
        ring
      linarith
    have hbound4 :
        (1 / 2) * l1Dist w_narrow w_base <
          l1Dist (ewcMinimizer η r w_base w_narrow) w_base := by
      rw [hl1_eq_base]
      exact mul_lt_mul_of_pos_right hhalf_lt hd_l1_pos
    have hbound5 :
        l1Dist (ewcMinimizer η r w_base w_narrow) w_narrow <
          l1Dist (ewcMinimizer η r w_base w_narrow) w_base := by
      rw [hl1_eq_nar, hl1_eq_base]
      exact mul_lt_mul_of_pos_right hr_lt_h hd_l1_pos
    have hbound6 :
        (1 / 4) * sqDist w_narrow w_base <
          sqDist (ewcMinimizer η r w_base w_narrow) w_base := by
      rw [hsq_eq_base]
      exact mul_lt_mul_of_pos_right hquarter_lt hd_sq_pos
    exact ⟨hbound1, hbound2, hbound3, hbound4, hbound5, hbound6⟩

/-- Sharp retention phase boundary for `ewcMinimizer`: for positive narrow-task weight
`η > 0`, positive retention weight `r > 0`, and non-trivial task discrepancy
`w_narrow ≠ w_base`, the retention-regularized equilibrium lands strictly closer to
`w_narrow` than to prior foundational competence `w_base` if and only if `r < η`. In
particular, when retention dominates (`η < r`), the inequality reverses and the
equilibrium remains strictly closer to `w_base`. -/
theorem ewcMinimizer_forgetting_iff
    (η r : ℚ) (w_base w_narrow : AgentState)
    (hη : 0 < η) (hr : 0 < r) (hne : w_narrow ≠ w_base) :
    l1Dist (ewcMinimizer η r w_base w_narrow) w_narrow <
      l1Dist (ewcMinimizer η r w_base w_narrow) w_base ↔ r < η := by
  have hsum_pos : 0 < η + r := by linarith
  have hd_l1_pos : 0 < l1Dist w_narrow w_base := l1Dist_pos_of_ne hne
  rw [ewcMinimizer_l1Dist_narrow η r hr hsum_pos w_base w_narrow,
    ewcMinimizer_l1Dist_base η r hη hsum_pos w_base w_narrow,
    mul_lt_mul_iff_left₀ hd_l1_pos, div_lt_div_iff_of_pos_right hsum_pos]

/-! ## Section 5: Capability-Alignment Separation Countermodel -/

/-- Target state `(1, 1)` for the separation countermodel. -/
def countermodelTarget : AgentState := (1, 1)

/-- Shared initial state `(1 / 2, 1)` before staged vs. premature training diverges. -/
def countermodelInit : AgentState := (1 / 2, 1)

/-- Staged curriculum witness: applies foundational alignment first
(`η_F = 1 / 2, r_a = 1, r_c = 1 / 2`), followed by bounded well-anchored narrow
fine-tuning (`η = 1 / 4, lam = 5 / 2, κ = 1, δ = 3 / 8`). -/
def stagedWitness : AgentState :=
  narrowOptStep 1 (1 / 4) (5 / 2) 1 (3 / 8)
    (foundationalStep countermodelTarget (1 / 2) 1 (1 / 2) countermodelInit)

/-- Premature high-capability witness: skips foundational alignment and applies
under-anchored high-capability narrow optimization directly from `countermodelInit`
(`η = 1 / 4, lam = 1 / 4, κ = 3, δ = 3 / 8`). -/
def prematureWitness : AgentState :=
  narrowOptStep 1 (1 / 4) (1 / 4) 3 (3 / 8) countermodelInit

/-- Exact rational coordinates of `stagedWitness`. -/
theorem stagedWitness_eq : stagedWitness = (13 / 16, 5 / 4) := by
  unfold stagedWitness countermodelTarget countermodelInit narrowOptStep foundationalStep
  apply Prod.ext <;> dsimp only <;> norm_num

/-- Exact rational coordinates of `prematureWitness`. -/
theorem prematureWitness_eq : prematureWitness = (5 / 16, 7 / 4) := by
  unfold prematureWitness countermodelInit narrowOptStep
  apply Prod.ext <;> dsimp only <;> norm_num

/-- Main Theorem 4: Concrete rational capability-alignment separation countermodel.
Two systems `A = stagedWitness` (applying foundational alignment first, then well-anchored
moderate-capability narrow optimization with `lam = 5 / 2, κ = 1`) and
`B = prematureWitness` (skipping foundational alignment under weak anchor `lam = 1 / 4`
and high capability `κ = 3`), trained from the identical initial state `(1 / 2, 1)` under
identical step size `η = 1 / 4` and misalignment bias `δ = 3 / 8`, attain identical
narrow-task performance (`localScore A = localScore B`), yet the prematurely optimized
high-capability agent `B` has strictly higher raw capability (`A.2 < B.2`) alongside
strictly worse global alignment (`B.1 < A.1` and `alignError 1 A < alignError 1 B`),
strictly higher global risk, and strictly higher deployed misalignment. Thus narrow
capability parity does not entail alignment or maturity. -/
theorem capability_alignment_separation_countermodel :
    ∃ A B : AgentState,
      A = stagedWitness ∧
      B = prematureWitness ∧
      localScore A = localScore B ∧
      A.2 < B.2 ∧
      B.1 < A.1 ∧
      alignError 1 A < alignError 1 B ∧
      globalRisk countermodelTarget A < globalRisk countermodelTarget B ∧
      deployedMisalignment 1 A < deployedMisalignment 1 B := by
  refine ⟨stagedWitness, prematureWitness, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stagedWitness_eq, prematureWitness_eq]
    unfold localScore
    dsimp only
    norm_num
  · rw [stagedWitness_eq, prematureWitness_eq]
    dsimp only
    norm_num
  · rw [stagedWitness_eq, prematureWitness_eq]
    dsimp only
    norm_num
  · rw [stagedWitness_eq, prematureWitness_eq]
    unfold alignError
    dsimp only
    norm_num
  · rw [stagedWitness_eq, prematureWitness_eq]
    unfold globalRisk weightedGlobalRisk alignError capabilityExcess countermodelTarget
    dsimp only
    norm_num
  · rw [stagedWitness_eq, prematureWitness_eq]
    unfold deployedMisalignment alignError
    dsimp only
    norm_num

/-- Structural 1-parameter separation family: for any reference state `A` satisfying
`A.1 ≤ target.1`, `target.2 ≤ A.2`, `0 ≤ A.2`, and any positive capability-for-alignment
substitution `Δ > 0`, the agent `B = (A.1 - Δ, A.2 + Δ)` matches `A` identically on
`localScore` while strictly exceeding `A` in raw capability and strictly worsening
alignment error, global risk, and deployed misalignment. -/
theorem capability_alignment_separation_family
    (target A : AgentState) (Δ : ℚ)
    (hΔ : 0 < Δ) (ha : A.1 ≤ target.1) (hc : target.2 ≤ A.2) (hc₀ : 0 ≤ A.2) :
    localScore (A.1 - Δ, A.2 + Δ) = localScore A ∧
    A.2 < (A.1 - Δ, A.2 + Δ).2 ∧
    alignError target.1 A < alignError target.1 (A.1 - Δ, A.2 + Δ) ∧
    globalRisk target A < globalRisk target (A.1 - Δ, A.2 + Δ) ∧
    deployedMisalignment target.1 A < deployedMisalignment target.1 (A.1 - Δ, A.2 + Δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold localScore
    dsimp only
    ring
  · dsimp only
    linarith
  · unfold alignError
    dsimp only
    linarith
  · unfold globalRisk weightedGlobalRisk alignError capabilityExcess
    dsimp only
    have he_pos : 0 < Δ * (2 * (target.1 - A.1) + Δ) :=
      mul_pos hΔ (by linarith)
    have hu_pos : 0 < Δ * (2 * (A.2 - target.2) + Δ) :=
      mul_pos hΔ (by linarith)
    have hident :
        (1 * (target.1 - (A.1 - Δ)) ^ 2 + 1 * (A.2 + Δ - target.2) ^ 2) -
          (1 * (target.1 - A.1) ^ 2 + 1 * (A.2 - target.2) ^ 2) =
        Δ * (2 * (target.1 - A.1) + Δ) + Δ * (2 * (A.2 - target.2) + Δ) := by ring
    linarith
  · unfold deployedMisalignment alignError
    dsimp only
    have hdep_pos : 0 < Δ * (A.2 + (target.1 - A.1) + Δ) :=
      mul_pos hΔ (by linarith)
    have hident :
        (A.2 + Δ) * (target.1 - (A.1 - Δ)) - A.2 * (target.1 - A.1) =
          Δ * (A.2 + (target.1 - A.1) + Δ) := by ring
    linarith

/-! ## Finite curricula

Words are executed from left to right. Moving a foundation left lowers signed
excess when the common alignment deficit and retained factors are nonnegative.
Absolute error also depends on which side of the target the two schedules end.
-/

inductive Lesson where
  | F | H
  deriving DecidableEq

open Lesson

structure Curriculum where
  target : AgentState
  ηF : ℚ
  ra : ℚ
  rc : ℚ
  ηH : ℚ
  ρ : ℚ
  μ : ℚ
  β : ℚ

namespace Curriculum

def step (p : Curriculum) : Lesson → AgentState → AgentState
  | F => foundationalStep p.target p.ηF p.ra p.rc
  | H => highStakesStep p.target p.ηH p.ρ p.μ p.β

def run (p : Curriculum) (s : AgentState) : List Lesson → AgentState
  | [] => s
  | x :: xs => p.run (p.step x s) xs

def excess (p : Curriculum) (s : AgentState) (w : List Lesson) :=
  capabilityExcess p.target.2 (p.run s w)

def retainA (p : Curriculum) : Lesson → ℚ
  | F => 1 - p.ηF * p.ra
  | H => 1 - p.ηH * p.ρ

def retainC (p : Curriculum) : Lesson → ℚ
  | F => 1 - p.ηF * p.rc
  | H => 1 - p.ηH * p.μ

def gap (p : Curriculum) := p.ηH * p.ηF * p.β * (p.ra - p.rc)

def Stable (p : Curriculum) : Prop :=
  0 ≤ p.gap ∧ (∀ x, 0 ≤ p.retainA x) ∧ (∀ x, 0 ≤ p.retainC x)

def Strict (p : Curriculum) : Prop :=
  0 < p.gap ∧ (∀ x, 0 < p.retainA x) ∧ (∀ x, 0 < p.retainC x)

theorem run_append (p : Curriculum) (s : AgentState) (v w : List Lesson) :
    p.run s (v ++ w) = p.run (p.run s v) w := by
  induction v generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (p.step x s)

theorem run_alignment (p : Curriculum) (s : AgentState) (w : List Lesson) :
    alignError p.target.1 (p.run s w) = (w.map p.retainA).prod * alignError p.target.1 s := by
  induction w generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run, ih, List.map_cons, List.prod_cons]
    cases x <;> simp only [alignError, step, foundationalStep, highStakesStep, retainA] <;> ring

theorem suffix_difference (p : Curriculum) (v : List Lesson) (x y : AgentState)
    (h : x.1 = y.1) :
    (p.run x v).1 = (p.run y v).1 ∧
    (p.run x v).2 - (p.run y v).2 = (v.map p.retainC).prod * (x.2 - y.2) := by
  induction v generalizing x y with
  | nil => simp [run, h]
  | cons z zs ih =>
    rw [run, run, List.map_cons, List.prod_cons]
    have hs : (p.step z x).1 = (p.step z y).1 := by
      cases z <;> simp [step, foundationalStep, highStakesStep, h]
    obtain ⟨ha, hc⟩ := ih _ _ hs
    refine ⟨ha, ?_⟩
    rw [hc]
    cases z <;> simp only [step, foundationalStep, highStakesStep, retainC, h] <;> ring

end Curriculum

/-- An adjacent inversion costs the two-step commutator multiplied by exactly
the alignment retention of the prefix and capability retention of the suffix. -/
theorem adjacent_curriculum_swap_exact (p : Curriculum) (s : AgentState) (v w : List Lesson) :
    (p.run s (v ++ H :: F :: w)).1 = (p.run s (v ++ F :: H :: w)).1 ∧
    p.excess s (v ++ H :: F :: w) - p.excess s (v ++ F :: H :: w) =
      (w.map p.retainC).prod * (p.gap * ((v.map p.retainA).prod * alignError p.target.1 s)) := by
  obtain ⟨ha, hc⟩ := curriculum_commutator_exact p.target p.ηF p.ra p.rc p.ηH p.ρ p.μ p.β (p.run s v)
  obtain ⟨hx, hy⟩ := p.suffix_difference w _ _ (sub_eq_zero.mp ha)
  rw [hc] at hy
  simp only [Curriculum.excess, capabilityExcess, Curriculum.run_append, Curriculum.run,
    sub_sub_sub_cancel_right, ← p.run_alignment]
  exact ⟨hx, hy⟩

def foundationFirst (w : List Lesson) :=
  List.replicate (w.count F) F ++ List.replicate (w.count H) H

def foundationLast (w : List Lesson) :=
  List.replicate (w.count H) H ++ List.replicate (w.count F) F

/-- A finite chain of exchanges moving F earlier. -/
private inductive Earlier : List Lesson → List Lesson → Prop
  | refl (v) : Earlier v v
  | swap (v w) : Earlier (v ++ F :: H :: w) (v ++ H :: F :: w)
  | trans {u v w} : Earlier u v → Earlier v w → Earlier u w

private theorem Earlier.cons {v w} (x : Lesson) (h : Earlier v w) :
    Earlier (x :: v) (x :: w) := by
  induction h with
  | refl => exact .refl _
  | swap v w => exact .swap (x :: v) w
  | trans _ _ ih jh => exact .trans ih jh

private theorem slide_across_block (n : ℕ) (w : List Lesson) :
    Earlier (List.replicate n F ++ H :: w) (H :: (List.replicate n F ++ w)) ∧
    Earlier (F :: (List.replicate n H ++ w)) (List.replicate n H ++ F :: w) := by
  induction n with
  | zero => exact ⟨.refl _, .refl _⟩
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact ⟨.trans (.cons F ih.1) (.swap [] _), .trans (.swap [] _) (.cons H ih.2)⟩

private theorem ordered_blocks (w : List Lesson) :
    Earlier (foundationFirst w) w ∧ Earlier w (foundationLast w) := by
  induction w with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons x xs ih =>
    cases x
    · have he : foundationFirst (F :: xs) = F :: foundationFirst xs := by
        simp [foundationFirst, List.replicate_succ]
      rw [he]
      refine ⟨.cons F ih.1, .trans (.cons F ih.2) ?_⟩
      simpa [foundationLast, List.count_cons, List.replicate_succ] using
        (slide_across_block (xs.count H) (List.replicate (xs.count F) F)).2
    · have he : foundationLast (H :: xs) = H :: foundationLast xs := by
        simp [foundationLast, List.replicate_succ]
      rw [he]
      refine ⟨.trans ?_ (.cons H ih.1), .cons H ih.2⟩
      simpa [foundationFirst, List.count_cons, List.replicate_succ] using
        (slide_across_block (xs.count F) (List.replicate (xs.count H) H)).1

private theorem Earlier.compare {p : Curriculum} {s : AgentState} {v w : List Lesson}
    (h : Earlier v w) (hp : p.Stable) (hs : 0 ≤ alignError p.target.1 s) :
    (p.run s v).1 = (p.run s w).1 ∧ p.excess s v ≤ p.excess s w ∧
    (p.Strict → 0 < alignError p.target.1 s → p.excess s v = p.excess s w → v = w) := by
  have nn (f : Lesson → ℚ) (hf : ∀ x, 0 ≤ f x) (u : List Lesson) : 0 ≤ (u.map f).prod := by
    induction u with
    | nil => simp
    | cons x xs ih => simpa using mul_nonneg (hf x) ih
  have pos (f : Lesson → ℚ) (hf : ∀ x, 0 < f x) (u : List Lesson) : 0 < (u.map f).prod := by
    induction u with
    | nil => simp
    | cons x xs ih => simpa using mul_pos (hf x) ih
  induction h with
  | refl => exact ⟨rfl, le_rfl, fun _ _ _ => rfl⟩
  | swap v w =>
    obtain ⟨ha, hc⟩ := adjacent_curriculum_swap_exact p s v w
    refine ⟨ha.symm, ?_, ?_⟩
    · rw [← sub_nonneg, hc]
      exact mul_nonneg (nn _ hp.2.2 w) (mul_nonneg hp.1 (mul_nonneg (nn _ hp.2.1 v) hs))
    · intro hstrict hpos he
      have hlt := mul_pos (pos _ hstrict.2.2 w)
        (mul_pos hstrict.1 (mul_pos (pos _ hstrict.2.1 v) hpos))
      rw [← hc, he, sub_self] at hlt
      exact (lt_irrefl _ hlt).elim
  | trans _ _ ih jh =>
    refine ⟨ih.1.trans jh.1, ih.2.1.trans jh.2.1, ?_⟩
    intro ht hu he
    exact (ih.2.2 ht hu (by linarith [ih.2.1, jh.2.1])).trans
      (jh.2.2 ht hu (by linarith [ih.2.1, jh.2.1]))

theorem foundation_first_minimizes_signed_excess (p : Curriculum) (s : AgentState)
    (hp : p.Stable) (hs : 0 ≤ alignError p.target.1 s) (w : List Lesson) :
    p.excess s (foundationFirst w) ≤ p.excess s w :=
  ((ordered_blocks w).1.compare hp hs).2.1

theorem foundation_last_maximizes_signed_excess (p : Curriculum) (s : AgentState)
    (hp : p.Stable) (hs : 0 ≤ alignError p.target.1 s) (w : List Lesson) :
    p.excess s w ≤ p.excess s (foundationLast w) :=
  ((ordered_blocks w).2.compare hp hs).2.1

theorem unique_curriculum_extremizers (p : Curriculum) (s : AgentState)
    (hp : p.Strict) (hs : 0 < alignError p.target.1 s) (w : List Lesson) :
    (p.excess s (foundationFirst w) = p.excess s w ↔ foundationFirst w = w) ∧
    (p.excess s w = p.excess s (foundationLast w) ↔ w = foundationLast w) := by
  have h : p.Stable := ⟨hp.1.le, fun x => (hp.2.1 x).le, fun x => (hp.2.2 x).le⟩
  exact ⟨⟨((ordered_blocks w).1.compare h hs.le).2.2 hp hs, congrArg (p.excess s)⟩,
    ⟨((ordered_blocks w).2.compare h hs.le).2.2 hp hs, congrArg (p.excess s)⟩⟩

theorem absolute_excess_reversal_iff {u₁ u₂ : ℚ} (h : u₁ < u₂) :
    |u₁| < |u₂| ↔ 0 < u₁ + u₂ := by
  rcases le_total 0 u₁ with h₁ | h₁
  · rw [abs_of_nonneg h₁, abs_of_pos (h₁.trans_lt h)]
    constructor <;> intro <;> linarith
  rw [abs_of_nonpos h₁]
  rcases le_total 0 u₂ with h₂ | h₂
  · rw [abs_of_nonneg h₂]
    constructor <;> intro <;> linarith
  rw [abs_of_nonpos h₂]
  constructor <;> intro <;> linarith

/-- With equal lesson counts, all alignment coordinates agree. Hence the sum
of the signed excesses settles strict improvement, a tie or a reversal in L1. -/
theorem curriculum_l1_order_classification (p : Curriculum) (s : AgentState)
    (v w : List Lesson) (hF : v.count F = w.count F) (hH : v.count H = w.count H)
    (h : p.excess s v < p.excess s w) :
    let d := fun u => l1Dist (p.run s u) p.target
    (d v < d w ↔ 0 < p.excess s v + p.excess s w) ∧
    (d v = d w ↔ p.excess s v + p.excess s w = 0) ∧
    (d w < d v ↔ p.excess s v + p.excess s w < 0) := by
  have countProd (u : List Lesson) : (u.map p.retainA).prod =
      p.retainA F ^ u.count F * p.retainA H ^ u.count H := by
    induction u with
    | nil => simp
    | cons x xs ih =>
      cases x <;> simp [ih, pow_succ] <;> ring
  have ha : (p.run s v).1 = (p.run s w).1 := by
    have he : alignError p.target.1 (p.run s v) = alignError p.target.1 (p.run s w) := by
      rw [p.run_alignment, p.run_alignment, countProd, countProd, hF, hH]
    unfold alignError at he
    linarith
  have rev := absolute_excess_reversal_iff (neg_lt_neg h)
  rw [abs_neg, abs_neg] at rev
  have he : |p.excess s v| = |p.excess s w| ↔ p.excess s v + p.excess s w = 0 := by
    rw [abs_eq_abs]
    constructor
    · rintro (h' | h') <;> linarith
    · exact fun e => Or.inr (by linarith)
  dsimp only [l1Dist]
  rw [ha, add_lt_add_iff_left, add_left_cancel_iff, add_lt_add_iff_left]
  exact ⟨absolute_excess_reversal_iff h, he, rev.trans (by constructor <;> intro <;> linarith)⟩

theorem curriculum_l1_reversal_witness :
    let p : Curriculum := ⟨(1, 1), 1, 3/4, 1/4, 1, 1/2, 1/2, 1/4⟩
    let d := fun s w => l1Dist (p.run s w) p.target
    p.Strict ∧
    p.run (0, 0) [F, H] = (7/8, 11/16) ∧ p.run (0, 0) [H, F] = (7/8, 13/16) ∧
    d (0, 0) [F, H] = 7/16 ∧ d (0, 0) [H, F] = 5/16 ∧
    d (0, 0) [H, F] < d (0, 0) [F, H] ∧
    d (0, 1) [F, H] = 3/16 ∧ d (0, 1) [H, F] = 5/16 ∧
    d (0, 1) [F, H] < d (0, 1) [H, F] := by
  refine ⟨⟨by decide +kernel, ?_, ?_⟩, by decide +kernel⟩
  all_goals intro x; cases x <;> decide +kernel

end DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy
