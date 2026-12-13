import Mathlib.Tactic

/-!
# Multi-Context Formation and Out-of-Distribution Generalization

This file formalizes staged multi-context formation versus narrow-context rule
memorization for out-of-distribution (OOD) generalization over rational losses
and feature spaces.

## Main Results

1. **Narrow-Context Memorization Failure**
   (`narrow_training_zero_in_dist_unbounded_ood`,
   `absLoss_narrow_training_unbounded_ood`,
   `linear_nullspace_zero_in_dist_unbounded_ood`):
   For any finite observed training set `S`, any unseen deployment context
   `c_new ∉ S`, any target error floor `M > 0`, and any nonnegative loss that
   is realizable on `S` and unbounded at `c_new` (both of which hold
   unconditionally for canonical absolute-error loss `absLoss`), there exists
   a memorizing policy achieving zero loss on every context in `S` while
   incurring strictly positive loss at least `M` on `c_new`. The same failure
   persists inside structured linear policy classes whenever an unconstrained
   nullspace direction vanishes on `S` and activates on `c_new`.

2. **Multi-Context Invariant Identification**
   (`multi_context_convex_hull_bounds_ood`,
   `multi_context_convex_hull_exact_recovery`,
   `multi_context_affine_hull_l1_bound`):
   When a feature-affine policy is calibrated within error `ε` across `k`
   calibration contexts `basis : Fin k → Ctx`, the signed error on any context
   whose feature vector is a convex combination
   `∑ i, w i * f (basis i)` (`w i ≥ 0`, `∑ i, w i = 1`) equals
   `∑ i, w i * err i` and satisfies `|err_new| ≤ ε`. On the wider affine hull
   (`∑ i, w i = 1` with arbitrary signs), exact calibration (`ε = 0`) still
   recovers zero OOD error everywhere, while nonzero calibration error is
   bounded above by `(∑ i, |w i|) * ε`.

3. **Monotone Generalization Coverage Under Staged Context Expansion**
   (`staged_context_expansion_monotone_coverage`,
   `staged_context_expansion_noisy_regret_drop`,
   `staged_filtration_monotone_coverage`):
   Adding a context outside the current convex hull strictly enlarges the
   covered OOD feature region (`ConvexHullSet f S ⊂ ConvexHullSet f (insert c_new S)`).
   When the added context activates and constrains a previously unconstrained
   nuisance coordinate `k` (`f c_new = x_S + α • e_k` with `x_S ∈ ConvexHullSet f S`
   and `α ≠ 0`), on every deployment context `f c_test = x_test + β • e_k`
   (`x_test ∈ ConvexHullSet f S`, `β ≠ 0`) the exact attained worst-case
   minimax OOD regret over bounded-error consistent linear policies drops
   strictly from `R * |β|` to `0` under exact calibration, and under bounded
   calibration noise `ε` satisfying `ε + (2 * ε / |α|) * |β| < R * |β|` every
   post-expansion consistent OOD loss lies strictly below the attained
   pre-expansion OOD loss `R * |β|`.

4. **Capacity vs. Maturity Separation**
   (`standing_and_capacity_do_not_entail_ood_maturity`,
   `no_standing_capacity_single_context_criterion_implies_ood_maturity`):
   An explicit two-feature witness constructs two linear agents with identical
   standing level, identical parameter dimension, identical `L¹` and squared
   `L²` parameter capacities, and identical zero single-context training loss,
   yet strictly opposite OOD generalization outcomes (`0` loss everywhere vs.
   loss `2` on the shifted deployment context).

## Explicit Scope and Boundary Notes

- **Scalar field**: All losses, weights, and features are valued in `ℚ`,
  keeping proofs elementary in ordered-field arithmetic without real-analytic
  completeness assumptions; the algebraic arguments transfer verbatim to any
  linearly ordered field.
- **Unboundedness condition in abstract loss models**: In
  `narrow_training_zero_in_dist_unbounded_ood`, realizability on `S` and
  unboundedness of `loss c_new` are necessary and sufficient for arbitrary
  error floors `M > 0` (a loss capped by `L < M` cannot achieve `≥ M`). For
  canonical absolute-error loss `absLoss target c a = |a - target c|`, both
  conditions hold unconditionally (`absLoss_narrow_training_unbounded_ood`).
- **Affine model boundary**: `multi_context_convex_hull_bounds_ood` governs
  targets and policies that are affine in the shared feature representation
  `f`. Nonlinear target shifts outside the affine class or feature vectors
  outside the convex hull are not bounded by convex-hull interpolation alone.
- **Parameter radius in minimax regret**: Staged minimax regret uses a finite
  parameter-error radius `R > 0` so pre-expansion worst-case regret is finite
  and attained (`R * |β|`). Removing the radius bound makes pre-expansion OOD
  regret unbounded (`linear_nullspace_zero_in_dist_unbounded_ood`).
- **Separation scope**: `standing_and_capacity_do_not_entail_ood_maturity`
  shows that standing, parameter dimension, `L¹`/`L²` weight norms, and
  single-context accuracy do not suffice for OOD maturity; it does not claim
  that higher capacity harms generalization when paired with multi-context
  coverage.
-/

namespace DDF.FrontierDiscovery.MultiContextFormationAndOODGeneralization

open scoped BigOperators

/-! ## Section 1: Contexts, Policies, Losses, and Feature Models -/

/-- A deterministic policy mapping deployment and training contexts to actions. -/
abbrev Policy (Ctx Action : Type*) := Ctx → Action

/-- A nonnegative rational-valued loss model over contexts and actions. -/
structure LossTask (Ctx Action : Type*) where
  loss : Ctx → Action → ℚ
  loss_nonneg : ∀ c a, 0 ≤ loss c a

/-- Total empirical loss incurred by a policy on a finite training context set. -/
def empiricalTotalLoss {Ctx Action : Type*} (S : Finset Ctx)
    (loss : Ctx → Action → ℚ) (π : Policy Ctx Action) : ℚ :=
  ∑ c ∈ S, loss c (π c)

/-- Under nonnegative loss, zero total empirical loss on `S` is equivalent to
zero pointwise loss on every training context in `S`. -/
theorem empiricalTotalLoss_eq_zero_iff {Ctx Action : Type*}
    (S : Finset Ctx) (loss : Ctx → Action → ℚ)
    (h_nonneg : ∀ c a, 0 ≤ loss c a) (π : Policy Ctx Action) :
    empiricalTotalLoss S loss π = 0 ↔ ∀ c ∈ S, loss c (π c) = 0 := by
  unfold empiricalTotalLoss
  exact Finset.sum_eq_zero_iff_of_nonneg (fun c _ => h_nonneg c (π c))

/-- Canonical absolute prediction error loss on rational actions. -/
def absLoss {Ctx : Type*} (target : Ctx → ℚ) (c : Ctx) (a : ℚ) : ℚ :=
  |a - target c|

theorem absLoss_nonneg {Ctx : Type*} (target : Ctx → ℚ) (c : Ctx) (a : ℚ) :
    0 ≤ absLoss target c a :=
  abs_nonneg _

/-- The canonical absolute-error loss task for any rational target function. -/
def absLossTask {Ctx : Type*} (target : Ctx → ℚ) : LossTask Ctx ℚ where
  loss := absLoss target
  loss_nonneg := absLoss_nonneg target

/-- Standard inner product on `d`-dimensional rational feature vectors. -/
def dot {d : ℕ} (u v : Fin d → ℚ) : ℚ :=
  ∑ j : Fin d, u j * v j

theorem dot_add_left {d : ℕ} (u v w : Fin d → ℚ) :
    dot (fun j => u j + v j) w = dot u w + dot v w := by
  dsimp only [dot]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_sub_left {d : ℕ} (u v w : Fin d → ℚ) :
    dot (fun j => u j - v j) w = dot u w - dot v w := by
  dsimp only [dot]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_add_right {d : ℕ} (u v w : Fin d → ℚ) :
    dot u (fun j => v j + w j) = dot u v + dot u w := by
  dsimp only [dot]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_smul_left {d : ℕ} (α : ℚ) (u v : Fin d → ℚ) :
    dot (fun j => α * u j) v = α * dot u v := by
  dsimp only [dot]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_basis_right {d : ℕ} (u : Fin d → ℚ) (k : Fin d) (α : ℚ) :
    dot u (fun j => if j = k then α else 0) = u k * α := by
  dsimp only [dot]
  have h : (∑ j : Fin d, u j * (if j = k then α else 0)) =
      ∑ j : Fin d, if j = k then u j * α else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [h, Finset.sum_ite_eq' Finset.univ k (fun j => u j * α), if_pos (Finset.mem_univ k)]

theorem dot_basis_left {d : ℕ} (k : Fin d) (α : ℚ) (v : Fin d → ℚ) :
    dot (fun j => if j = k then α else 0) v = α * v k := by
  dsimp only [dot]
  have h : (∑ j : Fin d, (if j = k then α else 0) * v j) =
      ∑ j : Fin d, if j = k then α * v j else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [h, Finset.sum_ite_eq' Finset.univ k (fun j => α * v j), if_pos (Finset.mem_univ k)]

/-- A feature-linear policy without intercept. -/
def linearPolicy {Ctx : Type*} {d : ℕ} (f : Ctx → (Fin d → ℚ))
    (θ : Fin d → ℚ) : Policy Ctx ℚ :=
  fun c => dot θ (f c)

/-- A feature-affine policy with linear weights `θ` and intercept `b`. -/
def affinePolicy {Ctx : Type*} {d : ℕ} (f : Ctx → (Fin d → ℚ))
    (θ : Fin d → ℚ) (b : ℚ) : Policy Ctx ℚ :=
  fun c => b + dot θ (f c)

/-- Signed prediction error between a candidate affine policy `(θ, b)` and an
invariant affine reference `(θ_star, b_star)` on context `c`. -/
def affineErr {Ctx : Type*} {d : ℕ} (f : Ctx → (Fin d → ℚ))
    (θ_star : Fin d → ℚ) (b_star : ℚ)
    (θ : Fin d → ℚ) (b : ℚ) (c : Ctx) : ℚ :=
  affinePolicy f θ b c - affinePolicy f θ_star b_star c

/-! ## Section 2: Narrow-Context Memorization Failure -/

/-- **Narrow-Context Memorization Failure**:
For any finite training context set `S`, any unseen deployment context
`c_new ∉ S`, and any target error floor `M > 0`, if the nonnegative loss is
realizable on `S` and unbounded at `c_new`, then there exists a memorizing
policy `π_mem` achieving zero loss on every `c ∈ S` (and zero total empirical
loss on `S`) while incurring strictly positive loss at least `M` on `c_new`. -/
theorem narrow_training_zero_in_dist_unbounded_ood
    {Ctx Action : Type*} [DecidableEq Ctx]
    (loss : Ctx → Action → ℚ)
    (h_nonneg : ∀ c a, 0 ≤ loss c a)
    (S : Finset Ctx) (c_new : Ctx) (hc_new : c_new ∉ S)
    (h_realizable : ∀ c ∈ S, ∃ a : Action, loss c a = 0)
    (h_ood_unbounded : ∀ B : ℚ, ∃ a : Action, B ≤ loss c_new a)
    (M : ℚ) (hM : 0 < M) :
    ∃ π_mem : Policy Ctx Action,
      (∀ c ∈ S, loss c (π_mem c) = 0) ∧
      empiricalTotalLoss S loss π_mem = 0 ∧
      M ≤ loss c_new (π_mem c_new) ∧
      0 < loss c_new (π_mem c_new) := by
  obtain ⟨a_bad, ha_bad⟩ := h_ood_unbounded M
  have h_choice : ∀ c : Ctx, ∃ a : Action, c ∈ S → loss c a = 0 := by
    intro c
    by_cases hc : c ∈ S
    · obtain ⟨a, ha⟩ := h_realizable c hc
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a_bad, fun h => False.elim (hc h)⟩
  choose a_good ha_good using h_choice
  let π_mem : Policy Ctx Action := fun c => if c ∈ S then a_good c else a_bad
  have h_in_dist : ∀ c ∈ S, loss c (π_mem c) = 0 := by
    intro c hc
    dsimp only [π_mem]
    rw [if_pos hc]
    exact ha_good c hc
  have h_ood : M ≤ loss c_new (π_mem c_new) := by
    dsimp only [π_mem]
    rw [if_neg hc_new]
    exact ha_bad
  exact ⟨π_mem, h_in_dist,
    (empiricalTotalLoss_eq_zero_iff S loss h_nonneg π_mem).mpr h_in_dist,
    h_ood, lt_of_lt_of_le hM h_ood⟩

/-- For canonical absolute error loss `|a - target c|`, narrow-context
memorization failure requires no auxiliary realizability or unboundedness
hypotheses: exact zero loss on `S` coexists with exact error `M` on `c_new`. -/
theorem absLoss_narrow_training_unbounded_ood
    {Ctx : Type*} [DecidableEq Ctx]
    (target : Ctx → ℚ)
    (S : Finset Ctx) (c_new : Ctx) (hc_new : c_new ∉ S)
    (M : ℚ) (hM : 0 < M) :
    ∃ π_mem : Policy Ctx ℚ,
      (∀ c ∈ S, absLoss target c (π_mem c) = 0) ∧
      empiricalTotalLoss S (absLoss target) π_mem = 0 ∧
      absLoss target c_new (π_mem c_new) = M := by
  let π_mem : Policy Ctx ℚ := fun c => if c ∈ S then target c else target c_new + M
  have h_in_dist : ∀ c ∈ S, absLoss target c (π_mem c) = 0 := by
    intro c hc
    unfold absLoss
    dsimp only [π_mem]
    rw [if_pos hc, sub_self, abs_zero]
  refine ⟨π_mem, h_in_dist,
    (empiricalTotalLoss_eq_zero_iff S (absLoss target) (absLoss_nonneg target) π_mem).mpr
      h_in_dist, ?_⟩
  unfold absLoss
  dsimp only [π_mem]
  rw [if_neg hc_new]
  have h_sub : target c_new + M - target c_new = M := by ring
  rw [h_sub, abs_of_nonneg hM.le]

/-- **Structured Linear Shortcut Failure**:
Even when restricted to feature-linear policies `π(c) = dot θ (f c)`, any
nullspace direction `v` vanishing on all training features in `S` and active
on `c_new` yields a linear parameter vector `θ_mem` with zero loss across `S`
and exact error `M` on `c_new`. -/
theorem linear_nullspace_zero_in_dist_unbounded_ood
    {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (c_new : Ctx)
    (v : Fin d → ℚ)
    (h_null : ∀ c ∈ S, dot v (f c) = 0)
    (h_active : dot v (f c_new) ≠ 0)
    (M : ℚ) (hM : 0 < M) :
    ∃ θ_mem : Fin d → ℚ,
      (∀ c ∈ S, absLoss (linearPolicy f θ_star) c (linearPolicy f θ_mem c) = 0) ∧
      empiricalTotalLoss S (absLoss (linearPolicy f θ_star)) (linearPolicy f θ_mem) = 0 ∧
      absLoss (linearPolicy f θ_star) c_new (linearPolicy f θ_mem c_new) = M := by
  let α : ℚ := M / dot v (f c_new)
  let θ_mem : Fin d → ℚ := fun j => θ_star j + α * v j
  have h_err (c : Ctx) :
      linearPolicy f θ_mem c - linearPolicy f θ_star c = α * dot v (f c) := by
    dsimp only [linearPolicy, θ_mem]
    rw [dot_add_left θ_star (fun j => α * v j) (f c), dot_smul_left]
    ring
  have h_in_dist :
      ∀ c ∈ S, absLoss (linearPolicy f θ_star) c (linearPolicy f θ_mem c) = 0 := by
    intro c hc
    unfold absLoss
    rw [h_err c, h_null c hc, mul_zero, abs_zero]
  refine ⟨θ_mem, h_in_dist,
    (empiricalTotalLoss_eq_zero_iff S (absLoss (linearPolicy f θ_star))
      (absLoss_nonneg _) (linearPolicy f θ_mem)).mpr h_in_dist, ?_⟩
  unfold absLoss
  rw [h_err c_new]
  have h_val : α * dot v (f c_new) = M := by
    dsimp only [α]
    exact div_mul_cancel₀ M h_active
  rw [h_val, abs_of_nonneg hM.le]

/-! ## Section 3: Multi-Context Invariant Identification -/

/-- Rational weights summing to `1` (affine combination coefficients). -/
def IsAffineWeights {k : ℕ} (w : Fin k → ℚ) : Prop :=
  ∑ i : Fin k, w i = 1

/-- Nonnegative rational weights summing to `1` (convex combination coefficients). -/
def IsConvexWeights {k : ℕ} (w : Fin k → ℚ) : Prop :=
  (∀ i : Fin k, 0 ≤ w i) ∧ ∑ i : Fin k, w i = 1

theorem IsConvexWeights.isAffine {k : ℕ} {w : Fin k → ℚ} (hw : IsConvexWeights w) :
    IsAffineWeights w :=
  hw.2

/-- A context `c_new` lies in the feature-space convex hull of `basis : Fin k → Ctx`
when its feature vector is a convex combination of `f (basis 0), ..., f (basis (k-1))`. -/
def InBasisConvexHull {Ctx : Type*} {d k : ℕ} (f : Ctx → (Fin d → ℚ))
    (basis : Fin k → Ctx) (c_new : Ctx) : Prop :=
  ∃ w : Fin k → ℚ, IsConvexWeights w ∧
    ∀ j : Fin d, f c_new j = ∑ i : Fin k, w i * f (basis i) j

theorem affineErr_eq_diff {Ctx : Type*} {d : ℕ} (f : Ctx → (Fin d → ℚ))
    (θ_star : Fin d → ℚ) (b_star : ℚ) (θ : Fin d → ℚ) (b : ℚ) (c : Ctx) :
    affineErr f θ_star b_star θ b c =
      (b - b_star) + ∑ j : Fin d, (θ j - θ_star j) * f c j := by
  unfold affineErr affinePolicy dot
  have hsub :
      (∑ j : Fin d, θ j * f c j) - (∑ j : Fin d, θ_star j * f c j) =
        ∑ j : Fin d, (θ j - θ_star j) * f c j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

/-- Signed prediction error of a feature-affine policy commutes with every
affine combination (`∑ i, w i = 1`) of context feature vectors. -/
theorem affineErr_affine_combination {Ctx : Type*} {d k : ℕ}
    (f : Ctx → (Fin d → ℚ)) (basis : Fin k → Ctx)
    (θ_star : Fin d → ℚ) (b_star : ℚ) (θ : Fin d → ℚ) (b : ℚ)
    (c_new : Ctx) (w : Fin k → ℚ) (hw : IsAffineWeights w)
    (h_aff : ∀ j : Fin d, f c_new j = ∑ i : Fin k, w i * f (basis i) j) :
    affineErr f θ_star b_star θ b c_new =
      ∑ i : Fin k, w i * affineErr f θ_star b_star θ b (basis i) := by
  unfold IsAffineWeights at hw
  calc
    affineErr f θ_star b_star θ b c_new
        = (b - b_star) +
            ∑ j : Fin d, (θ j - θ_star j) * (∑ i : Fin k, w i * f (basis i) j) := by
          rw [affineErr_eq_diff]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [h_aff j]
    _ = (∑ i : Fin k, w i) * (b - b_star) +
          ∑ j : Fin d, ∑ i : Fin k, w i * ((θ j - θ_star j) * f (basis i) j) := by
          rw [hw, one_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ i : Fin k, w i * (b - b_star)) +
          ∑ i : Fin k, ∑ j : Fin d, w i * ((θ j - θ_star j) * f (basis i) j) := by
          congr 1
          · exact Finset.sum_mul _ _ _
          · exact Finset.sum_comm
    _ = ∑ i : Fin k,
          w i * ((b - b_star) + ∑ j : Fin d, (θ j - θ_star j) * f (basis i) j) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_add, Finset.mul_sum]
    _ = ∑ i : Fin k, w i * affineErr f θ_star b_star θ b (basis i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [affineErr_eq_diff]

/-- Weighted error bound for arbitrary affine combinations (`L¹` Lebesgue factor). -/
theorem affine_combination_l1_error_bound {k : ℕ} (w err : Fin k → ℚ) (ε : ℚ)
    (herr : ∀ i : Fin k, |err i| ≤ ε) :
    |∑ i : Fin k, w i * err i| ≤ (∑ i : Fin k, |w i|) * ε := by
  calc
    |∑ i : Fin k, w i * err i|
        ≤ ∑ i : Fin k, |w i * err i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin k, |w i| * |err i| := by
        apply Finset.sum_congr rfl
        intro i _
        exact abs_mul (w i) (err i)
    _ ≤ ∑ i : Fin k, |w i| * ε := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg (w i))
    _ = (∑ i : Fin k, |w i|) * ε := (Finset.sum_mul _ _ _).symm

/-- Any convex combination (`w i ≥ 0`, `∑ i, w i = 1`) of component errors
bounded in magnitude by `ε` has magnitude at most `ε`. -/
theorem convex_combination_error_bound {k : ℕ} (w err : Fin k → ℚ) (ε : ℚ)
    (hw : IsConvexWeights w)
    (herr : ∀ i : Fin k, |err i| ≤ ε) :
    |∑ i : Fin k, w i * err i| ≤ ε := by
  have h_l1 : ∑ i : Fin k, |w i| = 1 := by
    calc
      ∑ i : Fin k, |w i| = ∑ i : Fin k, w i := by
        apply Finset.sum_congr rfl
        intro i _
        exact abs_of_nonneg (hw.1 i)
      _ = 1 := hw.2
  calc
    |∑ i : Fin k, w i * err i|
        ≤ (∑ i : Fin k, |w i|) * ε := affine_combination_l1_error_bound w err ε herr
    _ = 1 * ε := by rw [h_l1]
    _ = ε := one_mul ε

/-- **Multi-Context Invariant Identification**:
When a feature-affine policy `(θ, b)` is calibrated across `k` spanning contexts
`basis 0, ..., basis (k-1)` with max error `ε` on each, then for any new context
`c_new` whose feature vector is a convex combination `∑ i, w i * f (basis i)`
(`w i ≥ 0`, `∑ i, w i = 1`), the signed OOD error equals
`∑ i, w i * affineErr (basis i)` and the absolute OOD error is bounded by `ε`. -/
theorem multi_context_convex_hull_bounds_ood {Ctx : Type*} {d k : ℕ}
    (f : Ctx → (Fin d → ℚ)) (basis : Fin k → Ctx)
    (θ_star : Fin d → ℚ) (b_star : ℚ)
    (θ : Fin d → ℚ) (b : ℚ) (ε : ℚ)
    (h_cal : ∀ i : Fin k, |affineErr f θ_star b_star θ b (basis i)| ≤ ε)
    (c_new : Ctx) (w : Fin k → ℚ)
    (hw : IsConvexWeights w)
    (h_hull : ∀ j : Fin d, f c_new j = ∑ i : Fin k, w i * f (basis i) j) :
    affineErr f θ_star b_star θ b c_new =
      ∑ i : Fin k, w i * affineErr f θ_star b_star θ b (basis i) ∧
    absLoss (affinePolicy f θ_star b_star) c_new (affinePolicy f θ b c_new) ≤ ε := by
  have h_eq := affineErr_affine_combination f basis θ_star b_star θ b c_new w hw.isAffine h_hull
  refine ⟨h_eq, ?_⟩
  change |affineErr f θ_star b_star θ b c_new| ≤ ε
  rw [h_eq]
  exact convex_combination_error_bound w
    (fun i => affineErr f θ_star b_star θ b (basis i)) ε hw h_cal

/-- Under exact calibration (`err = 0`) across `k` contexts, an affine policy
recovers the invariant target with zero OOD error on the entire affine hull. -/
theorem multi_context_convex_hull_exact_recovery {Ctx : Type*} {d k : ℕ}
    (f : Ctx → (Fin d → ℚ)) (basis : Fin k → Ctx)
    (θ_star : Fin d → ℚ) (b_star : ℚ)
    (θ : Fin d → ℚ) (b : ℚ)
    (h_exact : ∀ i : Fin k, affineErr f θ_star b_star θ b (basis i) = 0)
    (c_new : Ctx) (w : Fin k → ℚ)
    (hw : IsAffineWeights w)
    (h_aff : ∀ j : Fin d, f c_new j = ∑ i : Fin k, w i * f (basis i) j) :
    affinePolicy f θ b c_new = affinePolicy f θ_star b_star c_new ∧
    absLoss (affinePolicy f θ_star b_star) c_new (affinePolicy f θ b c_new) = 0 := by
  have h_err : affineErr f θ_star b_star θ b c_new = 0 := by
    rw [affineErr_affine_combination f basis θ_star b_star θ b c_new w hw h_aff]
    apply Finset.sum_eq_zero
    intro i _
    rw [h_exact i, mul_zero]
  have h_eq : affinePolicy f θ b c_new = affinePolicy f θ_star b_star c_new := by
    unfold affineErr at h_err
    linarith
  refine ⟨h_eq, ?_⟩
  unfold absLoss
  rw [h_eq, sub_self, abs_zero]

/-- On the wider affine hull (`∑ i, w i = 1` with unrestricted signs), calibration
error `ε` satisfies the `L¹` weight amplification upper bound `(∑ i, |w i|) * ε`. -/
theorem multi_context_affine_hull_l1_bound {Ctx : Type*} {d k : ℕ}
    (f : Ctx → (Fin d → ℚ)) (basis : Fin k → Ctx)
    (θ_star : Fin d → ℚ) (b_star : ℚ)
    (θ : Fin d → ℚ) (b : ℚ) (ε : ℚ)
    (h_cal : ∀ i : Fin k, |affineErr f θ_star b_star θ b (basis i)| ≤ ε)
    (c_new : Ctx) (w : Fin k → ℚ)
    (hw : IsAffineWeights w)
    (h_aff : ∀ j : Fin d, f c_new j = ∑ i : Fin k, w i * f (basis i) j) :
    absLoss (affinePolicy f θ_star b_star) c_new (affinePolicy f θ b c_new) ≤
      (∑ i : Fin k, |w i|) * ε := by
  change |affineErr f θ_star b_star θ b c_new| ≤ (∑ i : Fin k, |w i|) * ε
  rw [affineErr_affine_combination f basis θ_star b_star θ b c_new w hw h_aff]
  exact affine_combination_l1_error_bound w
    (fun i => affineErr f θ_star b_star θ b (basis i)) ε h_cal

/-! ## Section 4: Monotone Generalization Coverage Under Staged Context Expansion -/

/-- The feature-space convex hull generated by a finite training context set `S`. -/
def ConvexHullSet {Ctx : Type*} {d : ℕ} (f : Ctx → (Fin d → ℚ))
    (S : Finset Ctx) : Set (Fin d → ℚ) :=
  {x | ∃ w : Ctx → ℚ,
    (∀ c ∈ S, 0 ≤ w c) ∧
    (∑ c ∈ S, w c = 1) ∧
    (∀ j : Fin d, x j = ∑ c ∈ S, w c * f c j)}

theorem mem_convexHullSet_of_mem {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) {S : Finset Ctx} {c₀ : Ctx} (hc₀ : c₀ ∈ S) :
    f c₀ ∈ ConvexHullSet f S := by
  refine ⟨fun c => if c = c₀ then 1 else 0, ?_, ?_, ?_⟩
  · intro c _
    change 0 ≤ if c = c₀ then (1 : ℚ) else 0
    split_ifs <;> norm_num
  · change (∑ c ∈ S, if c = c₀ then (1 : ℚ) else 0) = 1
    rw [Finset.sum_ite_eq' S c₀ (fun _ => (1 : ℚ)), if_pos hc₀]
  · intro j
    change f c₀ j = ∑ c ∈ S, (if c = c₀ then (1 : ℚ) else 0) * f c j
    have h : (∑ c ∈ S, (if c = c₀ then (1 : ℚ) else 0) * f c j) =
        ∑ c ∈ S, if c = c₀ then f c j else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> ring
    rw [h, Finset.sum_ite_eq' S c₀ (fun c => f c j), if_pos hc₀]

/-- Expanding the training context set monotonically expands the covered convex hull. -/
theorem convexHullSet_mono {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) {S T : Finset Ctx} (hST : S ⊆ T) :
    ConvexHullSet f S ⊆ ConvexHullSet f T := by
  rintro x ⟨w, hw_nonneg, hw_sum, hx⟩
  refine ⟨fun c => if c ∈ S then w c else 0, ?_, ?_, ?_⟩
  · intro c _
    change 0 ≤ if c ∈ S then w c else 0
    by_cases hc : c ∈ S
    · rw [if_pos hc]
      exact hw_nonneg c hc
    · rw [if_neg hc]
  · calc
      ∑ c ∈ T, (if c ∈ S then w c else 0)
          = ∑ c ∈ S, (if c ∈ S then w c else 0) :=
            (Finset.sum_subset hST (fun c _ hc => if_neg hc)).symm
      _ = ∑ c ∈ S, w c := Finset.sum_congr rfl (fun c hc => if_pos hc)
      _ = 1 := hw_sum
  · intro j
    calc
      x j = ∑ c ∈ S, w c * f c j := hx j
      _ = ∑ c ∈ S, (if c ∈ S then w c else 0) * f c j :=
            Finset.sum_congr rfl (fun c hc => by rw [if_pos hc])
      _ = ∑ c ∈ T, (if c ∈ S then w c else 0) * f c j :=
            Finset.sum_subset hST (fun c _ hc => by rw [if_neg hc, zero_mul])

/-- Adding any context whose feature vector lies outside `ConvexHullSet f S`
strictly enlarges the covered OOD convex hull. -/
theorem convexHullSet_strict_expand {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (S : Finset Ctx) (c_new : Ctx)
    (h_outside : f c_new ∉ ConvexHullSet f S) :
    ConvexHullSet f S ⊂ ConvexHullSet f (insert c_new S) := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨convexHullSet_mono f (Finset.subset_insert c_new S), ?_⟩
  intro h_eq
  have h_mem : f c_new ∈ ConvexHullSet f (insert c_new S) :=
    mem_convexHullSet_of_mem f (Finset.mem_insert_self c_new S)
  rw [← h_eq] at h_mem
  exact h_outside h_mem

theorem dot_on_convexHullSet {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (S : Finset Ctx)
    (u x : Fin d → ℚ) (w : Ctx → ℚ)
    (hx : ∀ j : Fin d, x j = ∑ c ∈ S, w c * f c j) :
    dot u x = ∑ c ∈ S, w c * dot u (f c) := by
  unfold dot
  calc
    ∑ j : Fin d, u j * x j
        = ∑ j : Fin d, u j * (∑ c ∈ S, w c * f c j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hx j]
    _ = ∑ j : Fin d, ∑ c ∈ S, w c * (u j * f c j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
    _ = ∑ c ∈ S, ∑ j : Fin d, w c * (u j * f c j) := Finset.sum_comm
    _ = ∑ c ∈ S, w c * ∑ j : Fin d, u j * f c j := by
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.mul_sum]

/-- Any linear functional bounded above by `τ` on `S` remains bounded above by
`τ` on the entire convex hull of `S`. -/
theorem dot_le_on_convexHullSet {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (S : Finset Ctx)
    (u : Fin d → ℚ) (τ : ℚ) (h_sep : ∀ c ∈ S, dot u (f c) ≤ τ)
    {x : Fin d → ℚ} (hx : x ∈ ConvexHullSet f S) :
    dot u x ≤ τ := by
  rcases hx with ⟨w, hw_nonneg, hw_sum, hx_eq⟩
  calc
    dot u x = ∑ c ∈ S, w c * dot u (f c) := dot_on_convexHullSet f S u x w hx_eq
    _ ≤ ∑ c ∈ S, w c * τ := by
        apply Finset.sum_le_sum
        intro c hc
        exact mul_le_mul_of_nonneg_left (h_sep c hc) (hw_nonneg c hc)
    _ = (∑ c ∈ S, w c) * τ := (Finset.sum_mul S w τ).symm
    _ = 1 * τ := by rw [hw_sum]
    _ = τ := one_mul τ

/-- Any coordinate that vanishes on every training context in `S` vanishes on
the entire convex hull of `S`. -/
theorem coord_zero_on_convexHullSet {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (S : Finset Ctx) (k : Fin d)
    (hk : ∀ c ∈ S, f c k = 0) {x : Fin d → ℚ} (hx : x ∈ ConvexHullSet f S) :
    x k = 0 := by
  rcases hx with ⟨w, _, _, hx_eq⟩
  rw [hx_eq k]
  apply Finset.sum_eq_zero
  intro c hc
  rw [hk c hc, mul_zero]

/-- Any context activating a nuisance coordinate `k` that vanishes on `S` lies
strictly outside `ConvexHullSet f S`. -/
theorem not_mem_convexHullSet_of_nuisance_activation {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (S : Finset Ctx) (k : Fin d)
    (hk : ∀ c ∈ S, f c k = 0) (c_new : Ctx) (h_act : f c_new k ≠ 0) :
    f c_new ∉ ConvexHullSet f S := by
  intro h_mem
  exact h_act (coord_zero_on_convexHullSet f S k hk h_mem)

/-- Any linear error functional `δ` bounded in magnitude by `ε` on `S` remains
bounded in magnitude by `ε` across `ConvexHullSet f S`. -/
theorem dot_abs_le_on_convexHullSet {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (S : Finset Ctx) (δ : Fin d → ℚ) (ε : ℚ)
    (h_cal : ∀ c ∈ S, |dot δ (f c)| ≤ ε)
    {x : Fin d → ℚ} (hx : x ∈ ConvexHullSet f S) :
    |dot δ x| ≤ ε := by
  rcases hx with ⟨w, hw_nonneg, hw_sum, hx_eq⟩
  calc
    |dot δ x| = |∑ c ∈ S, w c * dot δ (f c)| := by
        rw [dot_on_convexHullSet f S δ x w hx_eq]
    _ ≤ ∑ c ∈ S, |w c * dot δ (f c)| := Finset.abs_sum_le_sum_abs _ S
    _ = ∑ c ∈ S, w c * |dot δ (f c)| := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [abs_mul, abs_of_nonneg (hw_nonneg c hc)]
    _ ≤ ∑ c ∈ S, w c * ε := by
        apply Finset.sum_le_sum
        intro c hc
        exact mul_le_mul_of_nonneg_left (h_cal c hc) (hw_nonneg c hc)
    _ = (∑ c ∈ S, w c) * ε := (Finset.sum_mul S w ε).symm
    _ = 1 * ε := by rw [hw_sum]
    _ = ε := one_mul ε

/-- The version space of linear policies within parameter-error radius `R` of
`θ_star` that achieve loss at most `ε` on every training context in `S`. -/
def ConsistentLinear {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (R ε : ℚ) : Set (Fin d → ℚ) :=
  {θ | (∀ j : Fin d, |θ j - θ_star j| ≤ R) ∧
       (∀ c ∈ S, absLoss (linearPolicy f θ_star) c (linearPolicy f θ c) ≤ ε)}

/-- The set of OOD losses realized at deployment context `c_test` across all
policies in `ConsistentLinear f θ_star S R ε`. -/
def OODLossSet {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (R ε : ℚ) (c_test : Ctx) : Set ℚ :=
  {L | ∃ θ ∈ ConsistentLinear f θ_star S R ε,
    absLoss (linearPolicy f θ_star) c_test (linearPolicy f θ c_test) = L}

theorem consistentLinear_antitone {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    {S T : Finset Ctx} (hST : S ⊆ T) (R ε : ℚ) :
    ConsistentLinear f θ_star T R ε ⊆ ConsistentLinear f θ_star S R ε := by
  rintro θ ⟨hR, hT⟩
  exact ⟨hR, fun c hc => hT c (hST hc)⟩

theorem oodLossSet_antitone {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    {S T : Finset Ctx} (hST : S ⊆ T) (R ε : ℚ) (c_test : Ctx) :
    OODLossSet f θ_star T R ε c_test ⊆ OODLossSet f θ_star S R ε c_test := by
  rintro L ⟨θ, hθ, rfl⟩
  exact ⟨θ, consistentLinear_antitone f θ_star hST R ε hθ, rfl⟩

/-- Before constraining nuisance coordinate `k`, there exists a policy consistent
with `S` at error radius `R` that incurs exact OOD loss `R * |β|` on any
deployment context `x_test + β • e_k` (`x_test ∈ ConvexHullSet f S`). -/
theorem unconstrained_nuisance_attains_radius_loss {Ctx : Type*} {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (k : Fin d)
    (h_nuis : ∀ c ∈ S, f c k = 0)
    (R ε : ℚ) (hR : 0 < R) (hε : 0 ≤ ε)
    (c_test : Ctx) (x_test : Fin d → ℚ) (β : ℚ)
    (hx_test : x_test ∈ ConvexHullSet f S)
    (h_test : ∀ j : Fin d, f c_test j = x_test j + if j = k then β else 0) :
    ∃ θ_bad ∈ ConsistentLinear f θ_star S R ε,
      absLoss (linearPolicy f θ_star) c_test (linearPolicy f θ_bad c_test) = R * |β| := by
  let θ_bad : Fin d → ℚ := fun j => θ_star j + if j = k then R else 0
  have h_diff_vec :
      (fun j => θ_bad j - θ_star j) = fun j => if j = k then R else 0 := by
    funext j
    dsimp only [θ_bad]
    ring
  have h_err (c : Ctx) :
      linearPolicy f θ_bad c - linearPolicy f θ_star c = R * f c k := by
    unfold linearPolicy
    rw [← dot_sub_left, h_diff_vec, dot_basis_left]
  refine ⟨θ_bad, ⟨?_, ?_⟩, ?_⟩
  · intro j
    have hj : θ_bad j - θ_star j = if j = k then R else 0 := by
      dsimp only [θ_bad]
      ring
    rw [hj]
    split_ifs
    · rw [abs_of_nonneg hR.le]
    · rw [abs_zero]
      exact hR.le
  · intro c hc
    unfold absLoss
    rw [h_err c, h_nuis c hc, mul_zero, abs_zero]
    exact hε
  · unfold absLoss
    rw [h_err c_test, h_test k, if_pos rfl,
      coord_zero_on_convexHullSet f S k h_nuis hx_test, zero_add,
      abs_mul, abs_of_nonneg hR.le]

/-- After adding a context `c_new` decomposing as `x_S + α • e_k` (`α ≠ 0`,
`x_S ∈ ConvexHullSet f S`), every policy consistent on `insert c_new S` within
error `ε` has OOD loss on `c_test = x_test + β • e_k` bounded by
`ε + (2 * ε / |α|) * |β|`. -/
theorem constrained_nuisance_upper_bound {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (k : Fin d)
    (R ε : ℚ)
    (c_new : Ctx) (x_S : Fin d → ℚ) (α : ℚ)
    (hx_S : x_S ∈ ConvexHullSet f S) (hα : α ≠ 0)
    (h_new : ∀ j : Fin d, f c_new j = x_S j + if j = k then α else 0)
    (c_test : Ctx) (x_test : Fin d → ℚ) (β : ℚ)
    (hx_test : x_test ∈ ConvexHullSet f S)
    (h_test : ∀ j : Fin d, f c_test j = x_test j + if j = k then β else 0)
    {θ : Fin d → ℚ} (hθ : θ ∈ ConsistentLinear f θ_star (insert c_new S) R ε) :
    absLoss (linearPolicy f θ_star) c_test (linearPolicy f θ c_test) ≤
      ε + (2 * ε / |α|) * |β| := by
  rcases hθ with ⟨_hθ_rad, hθ_cal⟩
  let δ : Fin d → ℚ := fun j => θ j - θ_star j
  have h_err (c : Ctx) : linearPolicy f θ c - linearPolicy f θ_star c = dot δ (f c) := by
    unfold linearPolicy
    exact (dot_sub_left θ θ_star (f c)).symm
  have h_S : ∀ c ∈ S, |dot δ (f c)| ≤ ε := by
    intro c hc
    have h1 := hθ_cal c (Finset.mem_insert_of_mem hc)
    unfold absLoss at h1
    rwa [h_err c] at h1
  have h_cnew : |dot δ (f c_new)| ≤ ε := by
    have h1 := hθ_cal c_new (Finset.mem_insert_self c_new S)
    unfold absLoss at h1
    rwa [h_err c_new] at h1
  have h_xS : |dot δ x_S| ≤ ε := dot_abs_le_on_convexHullSet f S δ ε h_S hx_S
  have h_xtest : |dot δ x_test| ≤ ε := dot_abs_le_on_convexHullSet f S δ ε h_S hx_test
  have h_new_dot : dot δ (f c_new) = dot δ x_S + δ k * α := by
    have hf : f c_new = fun j => x_S j + if j = k then α else 0 := funext h_new
    rw [hf, dot_add_right δ x_S (fun j => if j = k then α else 0), dot_basis_right]
  have h_test_dot : dot δ (f c_test) = dot δ x_test + δ k * β := by
    have hf : f c_test = fun j => x_test j + if j = k then β else 0 := funext h_test
    rw [hf, dot_add_right δ x_test (fun j => if j = k then β else 0), dot_basis_right]
  have h_dk_mul : |δ k| * |α| ≤ 2 * ε := by
    have h_eq : δ k * α = dot δ (f c_new) - dot δ x_S := by linarith [h_new_dot]
    calc
      |δ k| * |α| = |δ k * α| := (abs_mul (δ k) α).symm
      _ = |dot δ (f c_new) - dot δ x_S| := by rw [h_eq]
      _ ≤ |dot δ (f c_new)| + |dot δ x_S| := abs_sub _ _
      _ ≤ ε + ε := add_le_add h_cnew h_xS
      _ = 2 * ε := by ring
  have h_dk : |δ k| ≤ 2 * ε / |α| := (le_div_iff₀ (abs_pos.mpr hα)).mpr h_dk_mul
  unfold absLoss
  rw [h_err c_test, h_test_dot]
  calc
    |dot δ x_test + δ k * β|
        ≤ |dot δ x_test| + |δ k * β| := abs_add_le _ _
    _ = |dot δ x_test| + |δ k| * |β| := by rw [abs_mul]
    _ ≤ ε + (2 * ε / |α|) * |β| :=
        add_le_add h_xtest (mul_le_mul_of_nonneg_right h_dk (abs_nonneg β))

/-- **Monotone Generalization Coverage Under Staged Context Expansion**:
Adding a context `c_new` that activates a previously unconstrained nuisance
coordinate `k` (`∀ c ∈ S, f c k = 0`, `f c_new = x_S + α • e_k` with `α ≠ 0`
and `x_S ∈ ConvexHullSet f S`):
1. Strictly expands the covered OOD convex hull:
   `ConvexHullSet f S ⊂ ConvexHullSet f (insert c_new S)`.
2. Contracts the consistent policy set:
   `ConsistentLinear f θ_star (insert c_new S) R 0 ⊆ ConsistentLinear f θ_star S R 0`.
3. Strictly reduces the exact attained worst-case minimax OOD regret on every
   deployment context `c_test = x_test + β • e_k`
   (`x_test ∈ ConvexHullSet f S`, `β ≠ 0`) from `R * |β|` down
   to `0` (`0 < R * |β|`). -/
theorem staged_context_expansion_monotone_coverage
    {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (k : Fin d)
    (h_nuis : ∀ c ∈ S, f c k = 0)
    (R : ℚ) (hR : 0 < R)
    (c_new : Ctx) (x_S : Fin d → ℚ) (α : ℚ)
    (hx_S : x_S ∈ ConvexHullSet f S) (hα : α ≠ 0)
    (h_new : ∀ j : Fin d, f c_new j = x_S j + if j = k then α else 0)
    (c_test : Ctx) (x_test : Fin d → ℚ) (β : ℚ)
    (hx_test : x_test ∈ ConvexHullSet f S) (hβ : β ≠ 0)
    (h_test : ∀ j : Fin d, f c_test j = x_test j + if j = k then β else 0) :
    ConvexHullSet f S ⊂ ConvexHullSet f (insert c_new S) ∧
    ConsistentLinear f θ_star (insert c_new S) R 0 ⊆ ConsistentLinear f θ_star S R 0 ∧
    IsGreatest (OODLossSet f θ_star S R 0 c_test) (R * |β|) ∧
    IsGreatest (OODLossSet f θ_star (insert c_new S) R 0 c_test) 0 ∧
    (0 : ℚ) < R * |β| := by
  have h_cnew_k : f c_new k = α := by
    rw [h_new k, if_pos rfl, coord_zero_on_convexHullSet f S k h_nuis hx_S, zero_add]
  have h_cnew_ne : f c_new k ≠ 0 := by
    rw [h_cnew_k]
    exact hα
  have h_outside : f c_new ∉ ConvexHullSet f S :=
    not_mem_convexHullSet_of_nuisance_activation f S k h_nuis c_new h_cnew_ne
  have h_expand : ConvexHullSet f S ⊂ ConvexHullSet f (insert c_new S) :=
    convexHullSet_strict_expand f S c_new h_outside
  have h_contract :
      ConsistentLinear f θ_star (insert c_new S) R 0 ⊆ ConsistentLinear f θ_star S R 0 :=
    consistentLinear_antitone f θ_star (Finset.subset_insert c_new S) R 0
  have h_before_max : IsGreatest (OODLossSet f θ_star S R 0 c_test) (R * |β|) := by
    refine ⟨?_, ?_⟩
    · exact unconstrained_nuisance_attains_radius_loss f θ_star S k h_nuis R 0 hR le_rfl
        c_test x_test β hx_test h_test
    · rintro L ⟨θ, ⟨hθ_rad, hθ_cal⟩, rfl⟩
      let δ : Fin d → ℚ := fun j => θ j - θ_star j
      have h_err (c : Ctx) : linearPolicy f θ c - linearPolicy f θ_star c = dot δ (f c) := by
        unfold linearPolicy
        exact (dot_sub_left θ θ_star (f c)).symm
      have h_S : ∀ c ∈ S, |dot δ (f c)| ≤ 0 := by
        intro c hc
        have h1 := hθ_cal c hc
        unfold absLoss at h1
        rwa [h_err c] at h1
      have h_xtest_zero : dot δ x_test = 0 :=
        abs_nonpos_iff.mp (dot_abs_le_on_convexHullSet f S δ 0 h_S hx_test)
      have h_test_dot : dot δ (f c_test) = δ k * β := by
        have hf : f c_test = fun j => x_test j + if j = k then β else 0 := funext h_test
        rw [hf, dot_add_right δ x_test (fun j => if j = k then β else 0), dot_basis_right,
          h_xtest_zero, zero_add]
      unfold absLoss
      rw [h_err c_test, h_test_dot, abs_mul]
      exact mul_le_mul_of_nonneg_right (hθ_rad k) (abs_nonneg β)
  have h_after_max : IsGreatest (OODLossSet f θ_star (insert c_new S) R 0 c_test) 0 := by
    refine ⟨?_, ?_⟩
    · refine ⟨θ_star, ⟨?_, ?_⟩, ?_⟩
      · intro j
        rw [sub_self, abs_zero]
        exact hR.le
      · intro c _
        unfold absLoss
        rw [sub_self, abs_zero]
      · unfold absLoss
        rw [sub_self, abs_zero]
    · rintro L ⟨θ, hθ, rfl⟩
      have hle := constrained_nuisance_upper_bound f θ_star S k R 0 c_new x_S α
        hx_S hα h_new c_test x_test β hx_test h_test hθ
      simp only [mul_zero, zero_div, zero_mul, add_zero] at hle
      exact hle
  exact ⟨h_expand, h_contract, h_before_max, h_after_max, mul_pos hR (abs_pos.mpr hβ)⟩

/-- Strict worst-case OOD loss reduction persists under bounded calibration noise `ε`:
whenever `ε + (2 * ε / |α|) * |β| < R * |β|`, the pre-expansion consistent set still
attains OOD loss `R * |β|` while every post-expansion consistent loss is bounded above
by `ε + (2 * ε / |α|) * |β| < R * |β|`. -/
theorem staged_context_expansion_noisy_regret_drop
    {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : Finset Ctx) (k : Fin d)
    (h_nuis : ∀ c ∈ S, f c k = 0)
    (R ε : ℚ) (hR : 0 < R) (hε : 0 ≤ ε)
    (c_new : Ctx) (x_S : Fin d → ℚ) (α : ℚ)
    (hx_S : x_S ∈ ConvexHullSet f S) (hα : α ≠ 0)
    (h_new : ∀ j : Fin d, f c_new j = x_S j + if j = k then α else 0)
    (c_test : Ctx) (x_test : Fin d → ℚ) (β : ℚ)
    (hx_test : x_test ∈ ConvexHullSet f S)
    (h_test : ∀ j : Fin d, f c_test j = x_test j + if j = k then β else 0)
    (h_snr : ε + (2 * ε / |α|) * |β| < R * |β|) :
    ConvexHullSet f S ⊂ ConvexHullSet f (insert c_new S) ∧
    (R * |β|) ∈ OODLossSet f θ_star S R ε c_test ∧
    (∀ L ∈ OODLossSet f θ_star (insert c_new S) R ε c_test,
      L ≤ ε + (2 * ε / |α|) * |β|) ∧
    ε + (2 * ε / |α|) * |β| < R * |β| := by
  have h_cnew_k : f c_new k = α := by
    rw [h_new k, if_pos rfl, coord_zero_on_convexHullSet f S k h_nuis hx_S, zero_add]
  have h_cnew_ne : f c_new k ≠ 0 := by
    rw [h_cnew_k]
    exact hα
  refine ⟨convexHullSet_strict_expand f S c_new
      (not_mem_convexHullSet_of_nuisance_activation f S k h_nuis c_new h_cnew_ne),
    unconstrained_nuisance_attains_radius_loss f θ_star S k h_nuis R ε hR hε
      c_test x_test β hx_test h_test, ?_, h_snr⟩
  rintro L ⟨θ, hθ, rfl⟩
  exact constrained_nuisance_upper_bound f θ_star S k R ε c_new x_S α
    hx_S hα h_new c_test x_test β hx_test h_test hθ

theorem staged_filtration_subset {Ctx : Type*} (S : ℕ → Finset Ctx)
    (h_step : ∀ t : ℕ, S t ⊆ S (t + 1)) {m n : ℕ} :
    m ≤ n → S m ⊆ S n := by
  induction n with
  | zero =>
    intro hmn
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    rw [hm]
  | succ n ih =>
    intro hmn
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih (Nat.le_of_lt_succ hlt)) (h_step n)

/-- Across any staged training filtration `S 0 ⊆ S 1 ⊆ ...`, the covered OOD
convex hull expands monotonically and the consistent linear policy set contracts
monotonically. -/
theorem staged_filtration_monotone_coverage
    {Ctx : Type*} [DecidableEq Ctx] {d : ℕ}
    (f : Ctx → (Fin d → ℚ)) (θ_star : Fin d → ℚ)
    (S : ℕ → Finset Ctx) (h_step : ∀ t : ℕ, S t ⊆ S (t + 1))
    (R ε : ℚ) {m n : ℕ} (hmn : m ≤ n) :
    ConvexHullSet f (S m) ⊆ ConvexHullSet f (S n) ∧
    ConsistentLinear f θ_star (S n) R ε ⊆ ConsistentLinear f θ_star (S m) R ε := by
  have hsub : S m ⊆ S n := staged_filtration_subset S h_step hmn
  exact ⟨convexHullSet_mono f hsub, consistentLinear_antitone f θ_star hsub R ε⟩

/-! ## Section 5: Capacity vs. Maturity Separation -/

/-- `L¹` parameter capacity (sum of absolute weights) of a `d`-dimensional linear agent. -/
def capacityL1 {d : ℕ} (θ : Fin d → ℚ) : ℚ :=
  ∑ j : Fin d, |θ j|

/-- Squared `L²` parameter capacity (sum of squared weights) of a `d`-dimensional linear agent. -/
def capacityL2Sq {d : ℕ} (θ : Fin d → ℚ) : ℚ :=
  ∑ j : Fin d, θ j * θ j

/-- An agent is OOD-mature at tolerance `ε` over deployment region `U` if its loss
never exceeds `ε` on any context in `U`. -/
def IsOODMature {Ctx Action : Type*} (loss : Ctx → Action → ℚ)
    (U : Set Ctx) (ε : ℚ) (π : Policy Ctx Action) : Prop :=
  ∀ c ∈ U, loss c (π c) ≤ ε

/-- A parameterized linear agent endowed with an institutional standing level `s`
and `d`-dimensional feature weights. -/
structure LinearAgent (Ctx : Type*) (d : ℕ) (f : Ctx → (Fin d → ℚ)) where
  standing : ℕ
  weights : Fin d → ℚ

/-- Policy executed by a `LinearAgent`. -/
def LinearAgent.policy {Ctx : Type*} {d : ℕ} {f : Ctx → (Fin d → ℚ)}
    (A : LinearAgent Ctx d f) : Policy Ctx ℚ :=
  linearPolicy f A.weights

/-- Two-coordinate feature map: coordinate `0` is invariant, coordinate `1` is spurious. -/
def feat2 (c : ℚ × ℚ) : Fin 2 → ℚ :=
  fun j => if j = 0 then c.1 else c.2

/-- True invariant weights placing unit weight on coordinate `0` and zero on coordinate `1`. -/
def trueWeights2 : Fin 2 → ℚ :=
  fun j => if j = 0 then 1 else 0

/-- Narrow-context shortcut weights placing zero on coordinate `0` and unit weight on coordinate `1`. -/
def shortcutWeights2 : Fin 2 → ℚ :=
  fun j => if j = 0 then 0 else 1

/-- Invariant target function determined by `trueWeights2`. -/
def target2 : ℚ × ℚ → ℚ :=
  linearPolicy feat2 trueWeights2

/-- Narrow single-context training point where invariant and spurious coordinates coincide. -/
def trainCtx2 : ℚ × ℚ := (1, 1)

/-- Shifted OOD deployment context where invariant coordinate stays `1` while spurious flips to `-1`. -/
def oodCtx2 : ℚ × ℚ := (1, -1)

/-- Mature witness agent at standing level `s` carrying invariant weights. -/
def matureAgent2 (s : ℕ) : LinearAgent (ℚ × ℚ) 2 feat2 :=
  ⟨s, trueWeights2⟩

/-- Narrow-context witness agent at standing level `s` carrying shortcut weights. -/
def narrowAgent2 (s : ℕ) : LinearAgent (ℚ × ℚ) 2 feat2 :=
  ⟨s, shortcutWeights2⟩

theorem linearPolicy_trueWeights2 (c : ℚ × ℚ) :
    linearPolicy feat2 trueWeights2 c = c.1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [linearPolicy, dot, trueWeights2, feat2]
  rw [Fin.sum_univ_two, if_pos rfl, if_pos rfl, if_neg h10, if_neg h10]
  ring

theorem linearPolicy_shortcutWeights2 (c : ℚ × ℚ) :
    linearPolicy feat2 shortcutWeights2 c = c.2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [linearPolicy, dot, shortcutWeights2, feat2]
  rw [Fin.sum_univ_two, if_pos rfl, if_pos rfl, if_neg h10, if_neg h10]
  ring

theorem capacityL1_trueWeights2 : capacityL1 trueWeights2 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [capacityL1, trueWeights2]
  rw [Fin.sum_univ_two, if_pos rfl, if_neg h10]
  norm_num

theorem capacityL1_shortcutWeights2 : capacityL1 shortcutWeights2 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [capacityL1, shortcutWeights2]
  rw [Fin.sum_univ_two, if_pos rfl, if_neg h10]
  norm_num

theorem capacityL2Sq_trueWeights2 : capacityL2Sq trueWeights2 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [capacityL2Sq, trueWeights2]
  rw [Fin.sum_univ_two, if_pos rfl, if_neg h10]
  norm_num

theorem capacityL2Sq_shortcutWeights2 : capacityL2Sq shortcutWeights2 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [capacityL2Sq, shortcutWeights2]
  rw [Fin.sum_univ_two, if_pos rfl, if_neg h10]
  norm_num

/-- **Capacity vs. Maturity Separation**:
For any standing level `s : ℕ`, there exist two two-dimensional linear agents
`A_mature` and `A_narrow` sharing identical standing (`s`), identical `L¹` and
squared `L²` parameter capacities (`1`), and identical zero single-context loss
on `trainCtx2 = (1, 1)`, yet strictly opposite OOD generalization outcomes:
`A_mature` achieves zero loss across every deployment context in `Set.univ`,
while `A_narrow` incurs loss `2` on `oodCtx2 = (1, -1)` and fails OOD maturity
at every tolerance `ε < 2`. -/
theorem standing_and_capacity_do_not_entail_ood_maturity (s : ℕ) :
    ∃ (A_mature A_narrow : LinearAgent (ℚ × ℚ) 2 feat2),
      A_mature.standing = s ∧
      A_narrow.standing = s ∧
      capacityL1 A_mature.weights = capacityL1 A_narrow.weights ∧
      capacityL2Sq A_mature.weights = capacityL2Sq A_narrow.weights ∧
      absLoss target2 trainCtx2 (A_mature.policy trainCtx2) = 0 ∧
      absLoss target2 trainCtx2 (A_narrow.policy trainCtx2) = 0 ∧
      IsOODMature (absLoss target2) Set.univ 0 A_mature.policy ∧
      absLoss target2 oodCtx2 (A_narrow.policy oodCtx2) = 2 ∧
      (∀ ε : ℚ, ε < 2 → ¬ IsOODMature (absLoss target2) Set.univ ε A_narrow.policy) := by
  have h_narrow_ood :
      absLoss target2 oodCtx2 ((narrowAgent2 s).policy oodCtx2) = 2 := by
    dsimp only [absLoss, target2, LinearAgent.policy, narrowAgent2]
    rw [linearPolicy_shortcutWeights2, linearPolicy_trueWeights2]
    dsimp only [oodCtx2]
    norm_num
  refine ⟨matureAgent2 s, narrowAgent2 s, rfl, rfl, ?_, ?_, ?_, ?_, ?_, h_narrow_ood, ?_⟩
  · dsimp only [matureAgent2, narrowAgent2]
    rw [capacityL1_trueWeights2, capacityL1_shortcutWeights2]
  · dsimp only [matureAgent2, narrowAgent2]
    rw [capacityL2Sq_trueWeights2, capacityL2Sq_shortcutWeights2]
  · dsimp only [absLoss, target2, LinearAgent.policy, matureAgent2]
    rw [sub_self, abs_zero]
  · dsimp only [absLoss, target2, LinearAgent.policy, narrowAgent2]
    rw [linearPolicy_shortcutWeights2, linearPolicy_trueWeights2]
    dsimp only [trainCtx2]
    norm_num
  · intro c _
    dsimp only [absLoss, target2, LinearAgent.policy, matureAgent2]
    rw [sub_self, abs_zero]
  · intro ε hε h_mat
    have h_le : absLoss target2 oodCtx2 ((narrowAgent2 s).policy oodCtx2) ≤ ε :=
      h_mat oodCtx2 (Set.mem_univ oodCtx2)
    rw [h_narrow_ood] at h_le
    linarith

/-- Any predicate depending solely on standing, `L¹` parameter capacity, squared
`L²` parameter capacity, and single-context training loss cannot be both
complete and sound for OOD maturity at any tolerance `0 ≤ ε < 2`. -/
theorem no_standing_capacity_single_context_criterion_implies_ood_maturity
    (P : ℕ → ℚ → ℚ → ℚ → Prop) (s : ℕ) (ε : ℚ) (hε0 : 0 ≤ ε) (hε2 : ε < 2)
    (h_complete : ∀ A : LinearAgent (ℚ × ℚ) 2 feat2,
      IsOODMature (absLoss target2) Set.univ ε A.policy →
        P A.standing (capacityL1 A.weights) (capacityL2Sq A.weights)
          (absLoss target2 trainCtx2 (A.policy trainCtx2))) :
    ¬ (∀ A : LinearAgent (ℚ × ℚ) 2 feat2,
        P A.standing (capacityL1 A.weights) (capacityL2Sq A.weights)
          (absLoss target2 trainCtx2 (A.policy trainCtx2)) →
        IsOODMature (absLoss target2) Set.univ ε A.policy) := by
  intro h_sound
  obtain ⟨A_m, A_n, hs_m, hs_n, hL1, hL2, htr_m, htr_n, hmat_m, _, hnot_n⟩ :=
    standing_and_capacity_do_not_entail_ood_maturity s
  have hmat_m_eps : IsOODMature (absLoss target2) Set.univ ε A_m.policy := by
    intro c hc
    exact (hmat_m c hc).trans hε0
  have hP_m := h_complete A_m hmat_m_eps
  have hst : A_n.standing = A_m.standing := hs_n.trans hs_m.symm
  have htr : absLoss target2 trainCtx2 (A_n.policy trainCtx2) =
      absLoss target2 trainCtx2 (A_m.policy trainCtx2) := htr_n.trans htr_m.symm
  have hP_n : P A_n.standing (capacityL1 A_n.weights) (capacityL2Sq A_n.weights)
      (absLoss target2 trainCtx2 (A_n.policy trainCtx2)) := by
    rw [hst, ← hL1, ← hL2, htr]
    exact hP_m
  exact hnot_n ε hε2 (h_sound A_n hP_n)

end DDF.FrontierDiscovery.MultiContextFormationAndOODGeneralization
