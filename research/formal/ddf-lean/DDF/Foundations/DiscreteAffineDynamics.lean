import DDF.Foundations.CoalitionRigidity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Affine Dynamics, Archimedean Hitting Times, Clamping, and Crossover Trichotomy

Reusable discrete-time dynamical systems primitives polymorphic over ordered fields
(instantiating identically for `ℚ` and `ℝ`) together with real-analytic limit and
crossover specializations:

1. **Polymorphic Power, Bernoulli, and Archimedean Hitting-Time Lemmas**:
   unit-interval power bounds (`pow_le_one_of_mem_Icc`, `pow_lt_one_of_pos_of_lt_one`,
   `pow_lt_self_of_ge_two`, `pow_strictAnti_of_Ioo`), Bernoulli's lower bound
   (`bernoulli_lower`), Archimedean eventual geometric decay and growth
   (`pow_eventually_lt`, `pow_eventually_gt`, `geom_envelope_eventually_lt`), and real
   filter limits (`tendsto_zero_of_geom_bound`, `tendsto_one_of_geom_deficit`).
2. **Canonical 1D Discrete Affine Recurrence and Duhamel Spectral-Radius Trichotomy**:
   constant-input (`affineIter`) and time-varying (`affineTimeVarying`) 1D affine
   recurrences, exact Duhamel variation-of-constants sum (`affineTimeVarying_duhamel`),
   exact fixed-point and closed-form deviation formulas (`affineFixedPoint`,
   `affineIter_fixedPoint`, `affineIter_sub_fixedPoint`, `affineIter_closed_form`,
   `affineIter_step_diff`), spectral-radius contraction, blowup, and period-2 oscillation
   (`affineIter_contraction_hits_ball`, `affineIter_blowup_unbounded`,
   `affineIter_period_two_at_neg_one`), two-anchor weighted recurrences (`twoAnchorIter`,
   `twoAnchorFixedPoint`, `twoAnchorIter_closed_form`), and real convergence for `|a| < 1`
   (`affineIter_tendsto_fixedPoint`).
3. **Clamped-Subtraction Finite Hitting-Time and Linear Drift Crossing**:
   finite-time absorption at zero under strictly positive step drops (`clampedSub_hits_zero`)
   and finite-time crossing of any bound under positive linear drift
   (`linear_drift_exceeds_bound`).
4. **Unit-Interval Clamping and Convex-Combination Preservation**:
   projection onto `[0, 1]` (`clamp01`) and convex combinations (`convexComb`) with
   monotonicity, invariance, and strict interior ordering lemmas.
5. **Monotone Log-Linear Crossover Trichotomy**:
   exact sharp three-way phase boundary around `crossoverPoint` for arbitrary strictly
   monotone transformations `Φ : ℝ → ℝ` (`monotone_crossover_trichotomy`) and its affine
   (`affine_crossover_trichotomy`) and exponential (`exp_crossover_trichotomy`) cases.
-/

namespace DDF.Foundations.DiscreteAffineDynamics

open Filter Set
open scoped BigOperators Topology

/-! ## Section 1: Polymorphic Power, Bernoulli, and Archimedean Hitting-Time Lemmas -/

section PowerAndArchimedean

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every natural power of an element in `[0, 1]` remains at most `1`. -/
theorem pow_le_one_of_mem_Icc {a : K} (ha : a ∈ Icc (0 : K) 1) (n : ℕ) :
    a ^ n ≤ 1 :=
  pow_le_one₀ ha.1 ha.2

/-- Unbundled form of `pow_le_one_of_mem_Icc`. -/
theorem pow_le_one_of_nonneg_of_le_one {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    a ^ n ≤ 1 :=
  pow_le_one₀ ha0 ha1

/-- Natural powers of an element in `[0, 1]` are antitone in the exponent. -/
theorem pow_antitone_of_mem_Icc {a : K} (ha : a ∈ Icc (0 : K) 1) :
    Antitone (fun n : ℕ => a ^ n) :=
  pow_right_anti₀ ha.1 ha.2

/-- Every positive natural power of an element in `(0, 1)` is strictly less than `1`. -/
theorem pow_lt_one_of_pos_of_lt_one {a : K} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) : a ^ n < 1 :=
  pow_lt_one₀ ha0.le ha1 (by omega)

/-- For `0 < a < 1` and `n ≥ 2`, `a ^ n` is strictly smaller than `a`. -/
theorem pow_lt_self_of_ge_two {a : K} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 2 ≤ n) : a ^ n < a :=
  pow_lt_self_of_lt_one₀ ha0 ha1 (by omega)

/-- Natural powers of an element in `(0, 1)` are strictly antitone in the exponent. -/
theorem pow_strictAnti_of_Ioo {a : K} (ha : a ∈ Ioo (0 : K) 1) :
    StrictAnti (fun n : ℕ => a ^ n) :=
  pow_right_strictAnti₀ ha.1 ha.2

/-- Unbundled form of `pow_strictAnti_of_Ioo`. -/
theorem pow_strictAnti_of_pos_of_lt_one {a : K} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictAnti (fun n : ℕ => a ^ n) :=
  pow_right_strictAnti₀ ha0 ha1

/-- Positive natural powers strictly preserve order on nonnegative bases. -/
theorem pow_strictMono_base_of_nonneg {a b : K} (ha0 : 0 ≤ a) (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) : a ^ n < b ^ n :=
  pow_lt_pow_left₀ hab ha0 (by omega)

/-- Elementary Bernoulli lower bound: for `0 ≤ δ` and every `n : ℕ`,
`1 + n * δ ≤ (1 + δ) ^ n`. -/
theorem bernoulli_lower {δ : K} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : K) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1δ : 0 ≤ 1 + δ := add_nonneg zero_le_one hδ
    have hmul : (1 + (n : K) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih h1δ
    have hquad : 0 ≤ (n : K) * δ * δ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hδ) hδ
    calc
      1 + ((n : K) + 1) * δ
          ≤ 1 + ((n : K) + 1) * δ + (n : K) * δ * δ := le_add_of_nonneg_right hquad
      _ = (1 + (n : K) * δ) * (1 + δ) := by ring
      _ ≤ (1 + δ) ^ n * (1 + δ) := hmul

/-- Shifted Bernoulli lower bound: for `1 ≤ b` and every `n : ℕ`,
`1 + n * (b - 1) ≤ b ^ n`. -/
theorem bernoulli_lower_of_one_le {b : K} (hb : 1 ≤ b) (n : ℕ) :
    1 + (n : K) * (b - 1) ≤ b ^ n := by
  have h := bernoulli_lower (sub_nonneg.mpr hb) n
  rwa [show 1 + (b - 1) = b by ring] at h

/-- Archimedean geometric contraction: for `0 ≤ r < 1` and any `ε > 0`, powers `r ^ n`
eventually drop strictly below `ε`. -/
theorem pow_eventually_lt [Archimedean K] {r ε : K}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, r ^ n < ε := by
  rcases hr0.eq_or_lt with rfl | hrpos
  · refine ⟨1, fun n hn => ?_⟩
    rw [zero_pow (by omega)]
    exact hε
  · let δ : K := (1 - r) / r
    have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) hrpos
    have hprod : (1 + δ) * r = 1 := by
      dsimp only [δ]
      calc
        (1 + (1 - r) / r) * r = r + (1 - r) / r * r := by ring
        _ = r + (1 - r) := by rw [div_mul_cancel₀ (1 - r) hrpos.ne']
        _ = 1 := by ring
    have hεd : 0 < ε * δ := mul_pos hε hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * δ))
    refine ⟨N, fun n hn => ?_⟩
    have hNn : (N : K) ≤ (n : K) := Nat.cast_le.mpr hn
    have h1 : 1 / (ε * δ) < (n : K) := lt_of_lt_of_le hN hNn
    have h2 : 1 < (n : K) * (ε * δ) := (div_lt_iff₀ hεd).mp h1
    have h3 : 1 < ε * (1 + (n : K) * δ) := by
      calc
        (1 : K) < (n : K) * (ε * δ) := h2
        _ < ε + (n : K) * (ε * δ) := lt_add_of_pos_left ((n : K) * (ε * δ)) hε
        _ = ε * (1 + (n : K) * δ) := by ring
    have hrn : 0 < r ^ n := pow_pos hrpos n
    have hbern : 1 + (n : K) * δ ≤ (1 + δ) ^ n := bernoulli_lower hδ.le n
    have hupper : (1 + (n : K) * δ) * r ^ n ≤ 1 := by
      calc
        (1 + (n : K) * δ) * r ^ n ≤ (1 + δ) ^ n * r ^ n :=
          mul_le_mul_of_nonneg_right hbern hrn.le
        _ = ((1 + δ) * r) ^ n := (mul_pow (1 + δ) r n).symm
        _ = 1 ^ n := by rw [hprod]
        _ = 1 := one_pow n
    calc
      r ^ n = 1 * r ^ n := (one_mul _).symm
      _ < (ε * (1 + (n : K) * δ)) * r ^ n := mul_lt_mul_of_pos_right h3 hrn
      _ = ε * ((1 + (n : K) * δ) * r ^ n) := mul_assoc _ _ _
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hupper hε.le
      _ = ε := mul_one _

/-- Archimedean geometric divergence: for `1 < r` and any threshold `M`, powers `r ^ n`
eventually exceed `M`. -/
theorem pow_eventually_gt [Archimedean K] {r : K} (hr : 1 < r) (M : K) :
    ∃ N : ℕ, ∀ n ≥ N, M < r ^ n := by
  have hδ : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - 1) / (r - 1))
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : K) ≤ (n : K) := Nat.cast_le.mpr hn
  have h1 : (M - 1) / (r - 1) < (n : K) := lt_of_lt_of_le hN hNn
  have h2 : M - 1 < (n : K) * (r - 1) := (div_lt_iff₀ hδ).mp h1
  have h3 : M < 1 + (n : K) * (r - 1) := by
    calc
      M = 1 + (M - 1) := by ring
      _ < 1 + (n : K) * (r - 1) := add_lt_add_right h2 1
  exact lt_of_lt_of_le h3 (bernoulli_lower_of_one_le hr.le n)

/-- Any sequence bounded above by a contracting geometric envelope `C * r ^ n`
(`0 ≤ r < 1`, `0 ≤ C`) eventually drops strictly below any `ε > 0`. -/
theorem geom_envelope_eventually_lt [Archimedean K]
    {u : ℕ → K} {C r : K} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hbound : ∀ n, u n ≤ C * r ^ n) {ε : K} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, u n < ε := by
  rcases hC.eq_or_lt with rfl | hCpos
  · refine ⟨0, fun n _ => ?_⟩
    calc
      u n ≤ 0 * r ^ n := hbound n
      _ = 0 := zero_mul _
      _ < ε := hε
  · obtain ⟨N, hN⟩ := pow_eventually_lt hr0 hr1 (div_pos hε hCpos)
    refine ⟨N, fun n hn => ?_⟩
    calc
      u n ≤ C * r ^ n := hbound n
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN n hn) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

end PowerAndArchimedean

section RealLimits

/-- Any real sequence that vanishes from some finite index onward converges to `0`. -/
theorem tendsto_zero_of_eventually_zero {f : ℕ → ℝ}
    (h : ∃ N : ℕ, ∀ n ≥ N, f n = 0) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (0 : ℝ)) (h := fun _ => (0 : ℝ))
    tendsto_const_nhds tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).ge⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).le⟩

/-- Any nonnegative real sequence dominated by `C * r ^ n` with `0 ≤ r < 1`
converges to `0`. -/
theorem tendsto_zero_of_geom_bound {f : ℕ → ℝ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hnonneg : ∀ n, 0 ≤ f n)
    (hbound : ∀ n, f n ≤ C * r ^ n) : Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg hbound

/-- Any real sequence bounded above by `1` whose deficit `1 - f n` is dominated by
`C * r ^ n` with `0 ≤ r < 1` converges to `1`. -/
theorem tendsto_one_of_geom_deficit {f : ℕ → ℝ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hle1 : ∀ n, f n ≤ 1)
    (hdef : ∀ n, 1 - f n ≤ C * r ^ n) : Tendsto f atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - C * r ^ n) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => by linarith [hdef n]) hle1

end RealLimits

/-! ## Section 2: Canonical 1D Discrete Affine Recurrence and Duhamel Spectral-Radius Trichotomy -/

section AffineRecurrenceRing

variable {K : Type*} [CommRing K]

/-- Canonical 1D discrete affine recurrence `x_{n+1} = a * x_n + b` with initial state `x₀`. -/
def affineIter (a b x₀ : K) : ℕ → K
  | 0 => x₀
  | n + 1 => a * affineIter a b x₀ n + b

@[simp] theorem affineIter_zero (a b x₀ : K) :
    affineIter a b x₀ 0 = x₀ := rfl

@[simp] theorem affineIter_succ (a b x₀ : K) (n : ℕ) :
    affineIter a b x₀ (n + 1) = a * affineIter a b x₀ n + b := rfl

/-- Time-varying 1D discrete affine recurrence `x_{n+1} = a * x_n + b n` with initial state `x₀`. -/
def affineTimeVarying (a : K) (b : ℕ → K) (x₀ : K) : ℕ → K
  | 0 => x₀
  | n + 1 => a * affineTimeVarying a b x₀ n + b n

@[simp] theorem affineTimeVarying_zero (a : K) (b : ℕ → K) (x₀ : K) :
    affineTimeVarying a b x₀ 0 = x₀ := rfl

@[simp] theorem affineTimeVarying_succ (a : K) (b : ℕ → K) (x₀ : K) (n : ℕ) :
    affineTimeVarying a b x₀ (n + 1) = a * affineTimeVarying a b x₀ n + b n := rfl

/-- Constant-input `affineIter` is the constant-forcing special case of `affineTimeVarying`. -/
theorem affineIter_eq_affineTimeVarying (a b x₀ : K) (t : ℕ) :
    affineIter a b x₀ t = affineTimeVarying a (fun _ => b) x₀ t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [affineIter_succ, affineTimeVarying_succ, ih]

/-- Exact discrete Duhamel variation-of-constants formula for `affineTimeVarying`. -/
theorem affineTimeVarying_duhamel (a : K) (b : ℕ → K) (x₀ : K) (t : ℕ) :
    affineTimeVarying a b x₀ t =
      a ^ t * x₀ + ∑ j ∈ Finset.range t, a ^ (t - 1 - j) * b j := by
  induction t with
  | zero =>
    simp only [affineTimeVarying_zero, pow_zero, one_mul, Finset.range_zero,
      Finset.sum_empty, add_zero]
  | succ k ih =>
    rw [affineTimeVarying_succ, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hsum :
        ∑ j ∈ Finset.range k, a * (a ^ (k - 1 - j) * b j) =
          ∑ j ∈ Finset.range k, a ^ (k + 1 - 1 - j) * b j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hsum, hlast, pow_zero, one_mul, pow_succ]
    ring

/-- Exact geometric propagation of one-step increments along `affineIter`. -/
theorem affineIter_step_diff (a b x₀ : K) (t : ℕ) :
    affineIter a b x₀ (t + 1) - affineIter a b x₀ t =
      a ^ t * (affineIter a b x₀ 1 - x₀) := by
  induction t with
  | zero =>
    simp only [Nat.zero_add, affineIter_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [affineIter_succ a b x₀ (k + 1), affineIter_succ a b x₀ k]
    calc
      a * affineIter a b x₀ (k + 1) + b - (a * affineIter a b x₀ k + b)
          = a * (affineIter a b x₀ (k + 1) - affineIter a b x₀ k) := by ring
      _ = a * (a ^ k * (affineIter a b x₀ 1 - x₀)) := by rw [ih]
      _ = a ^ (k + 1) * (affineIter a b x₀ 1 - x₀) := by rw [pow_succ]; ring

/-- At spectral parameter `a = -1`, every trajectory of `affineIter` is exactly period-2. -/
theorem affineIter_period_two_at_neg_one (b x₀ : K) (t : ℕ) :
    affineIter (-1) b x₀ (t + 2) = affineIter (-1) b x₀ t := by
  rw [show t + 2 = (t + 1) + 1 by omega, affineIter_succ, affineIter_succ]
  ring

/-- Two-anchor linear relaxation recurrence pulling simultaneously toward anchors
`p₁` (weight `α`) and `p₂` (weight `β`). -/
def twoAnchorIter (α β p₁ p₂ x₀ : K) (t : ℕ) : K :=
  affineIter (1 - α - β) (α * p₁ + β * p₂) x₀ t

@[simp] theorem twoAnchorIter_zero (α β p₁ p₂ x₀ : K) :
    twoAnchorIter α β p₁ p₂ x₀ 0 = x₀ := rfl

@[simp] theorem twoAnchorIter_succ (α β p₁ p₂ x₀ : K) (t : ℕ) :
    twoAnchorIter α β p₁ p₂ x₀ (t + 1) =
      (1 - α - β) * twoAnchorIter α β p₁ p₂ x₀ t + α * p₁ + β * p₂ := by
  unfold twoAnchorIter
  rw [affineIter_succ]
  ring

end AffineRecurrenceRing

section AffineRecurrenceField

variable {K : Type*} [Field K]

/-- Unique algebraic fixed point `x* = b / (1 - a)` of `x ↦ a * x + b` when `a ≠ 1`. -/
def affineFixedPoint (a b : K) : K := b / (1 - a)

/-- One-step fixed-point identity for `affineFixedPoint`. -/
theorem affineFixedPoint_step {a : K} (ha : a ≠ 1) (b : K) :
    a * affineFixedPoint a b + b = affineFixedPoint a b := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  dsimp only [affineFixedPoint]
  rw [eq_div_iff h1a]
  calc
    (a * (b / (1 - a)) + b) * (1 - a)
        = a * (b / (1 - a) * (1 - a)) + b * (1 - a) := by ring
    _ = a * b + b * (1 - a) := by rw [div_mul_cancel₀ b h1a]
    _ = b := by ring

/-- Starting `affineIter` at `affineFixedPoint a b` stays fixed at every step. -/
theorem affineIter_fixedPoint {a : K} (ha : a ≠ 1) (b : K) (t : ℕ) :
    affineIter a b (affineFixedPoint a b) t = affineFixedPoint a b := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [affineIter_succ, ih, affineFixedPoint_step ha b]

/-- Exact geometric evolution of the deviation from `affineFixedPoint a b`. -/
theorem affineIter_sub_fixedPoint {a : K} (ha : a ≠ 1) (b x₀ : K) (t : ℕ) :
    affineIter a b x₀ t - affineFixedPoint a b =
      a ^ t * (x₀ - affineFixedPoint a b) := by
  induction t with
  | zero =>
    simp only [affineIter_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [affineIter_succ]
    calc
      a * affineIter a b x₀ k + b - affineFixedPoint a b
          = a * affineIter a b x₀ k + b - (a * affineFixedPoint a b + b) := by
            rw [affineFixedPoint_step ha b]
      _ = a * (affineIter a b x₀ k - affineFixedPoint a b) := by ring
      _ = a * (a ^ k * (x₀ - affineFixedPoint a b)) := by rw [ih]
      _ = a ^ (k + 1) * (x₀ - affineFixedPoint a b) := by rw [pow_succ]; ring

/-- Exact closed form of `affineIter` whenever `a ≠ 1`. -/
theorem affineIter_closed_form {a : K} (ha : a ≠ 1) (b x₀ : K) (t : ℕ) :
    affineIter a b x₀ t =
      affineFixedPoint a b + a ^ t * (x₀ - affineFixedPoint a b) := by
  have h := affineIter_sub_fixedPoint ha b x₀ t
  rw [← h]
  ring

/-- Weighted stationary fixed point `(α * p₁ + β * p₂) / (α + β)` of `twoAnchorIter`. -/
def twoAnchorFixedPoint (α β p₁ p₂ : K) : K :=
  (α * p₁ + β * p₂) / (α + β)

/-- Identification of `twoAnchorFixedPoint` with `affineFixedPoint`. -/
theorem twoAnchorFixedPoint_eq_affineFixedPoint (α β p₁ p₂ : K) :
    twoAnchorFixedPoint α β p₁ p₂ = affineFixedPoint (1 - α - β) (α * p₁ + β * p₂) := by
  unfold twoAnchorFixedPoint affineFixedPoint
  rw [show 1 - (1 - α - β) = α + β by ring]

/-- Weighted-average decomposition of `twoAnchorFixedPoint`. -/
theorem twoAnchorFixedPoint_eq_weighted_avg (α β p₁ p₂ : K) :
    twoAnchorFixedPoint α β p₁ p₂ =
      (α / (α + β)) * p₁ + (β / (α + β)) * p₂ := by
  unfold twoAnchorFixedPoint
  rw [add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- Exact closed form of the two-anchor recurrence whenever `α + β ≠ 0`. -/
theorem twoAnchorIter_closed_form {α β : K} (hsum : α + β ≠ 0)
    (p₁ p₂ x₀ : K) (t : ℕ) :
    twoAnchorIter α β p₁ p₂ x₀ t =
      twoAnchorFixedPoint α β p₁ p₂ +
        (1 - α - β) ^ t * (x₀ - twoAnchorFixedPoint α β p₁ p₂) := by
  have ha : 1 - α - β ≠ 1 := by
    intro h
    apply hsum
    have h0 : α + β = 1 - (1 - α - β) := by ring
    rw [h, sub_self] at h0
    exact h0
  unfold twoAnchorIter
  rw [affineIter_closed_form ha (α * p₁ + β * p₂) x₀ t,
    ← twoAnchorFixedPoint_eq_affineFixedPoint]

end AffineRecurrenceField

section AffineRecurrenceArchimedean

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- Subcritical contraction (`|a| < 1`): trajectories of `affineIter` enter and remain
within any `ε`-ball around `affineFixedPoint a b` in finitely many steps. -/
theorem affineIter_abs_contraction_hits_ball
    {a b x₀ ε : K} (ha : |a| < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |affineIter a b x₀ n - affineFixedPoint a b| < ε := by
  have ha_ne : a ≠ 1 := by
    intro h
    rw [h, abs_one] at ha
    exact lt_irrefl 1 ha
  refine geom_envelope_eventually_lt (abs_nonneg a) ha
    (abs_nonneg (x₀ - affineFixedPoint a b)) ?_ hε
  intro n
  exact le_of_eq (by rw [affineIter_sub_fixedPoint ha_ne b x₀ n, abs_mul, abs_pow, mul_comm])

/-- Nonnegative subcritical contraction (`0 ≤ a < 1`): trajectories enter and remain
within any `ε`-ball around `affineFixedPoint a b` in finitely many steps. -/
theorem affineIter_contraction_hits_ball
    {a b x₀ ε : K} (ha0 : 0 ≤ a) (ha1 : a < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |affineIter a b x₀ n - affineFixedPoint a b| < ε :=
  affineIter_abs_contraction_hits_ball (by rwa [abs_of_nonneg ha0]) hε

/-- Supercritical blowup (`1 < |a|`): any trajectory starting away from `affineFixedPoint a b`
eventually exceeds every finite distance bound `M`. -/
theorem affineIter_abs_blowup_unbounded
    {a b x₀ : K} (ha : 1 < |a|) (hx : x₀ ≠ affineFixedPoint a b) (M : K) :
    ∃ N : ℕ, ∀ n ≥ N, M < |affineIter a b x₀ n - affineFixedPoint a b| := by
  have ha_ne : a ≠ 1 := by
    intro h
    rw [h, abs_one] at ha
    exact lt_irrefl 1 ha
  have hd_pos : 0 < |x₀ - affineFixedPoint a b| := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨N, hN⟩ := pow_eventually_gt ha (M / |x₀ - affineFixedPoint a b|)
  refine ⟨N, fun n hn => ?_⟩
  rw [affineIter_sub_fixedPoint ha_ne b x₀ n, abs_mul, abs_pow]
  exact (div_lt_iff₀ hd_pos).mp (hN n hn)

/-- Positive supercritical blowup (`1 < a`): any trajectory starting away from
`affineFixedPoint a b` eventually exceeds every finite distance bound `M`. -/
theorem affineIter_blowup_unbounded
    {a b x₀ : K} (ha : 1 < a) (hx : x₀ ≠ affineFixedPoint a b) (M : K) :
    ∃ N : ℕ, ∀ n ≥ N, M < |affineIter a b x₀ n - affineFixedPoint a b| :=
  affineIter_abs_blowup_unbounded
    (by rwa [abs_of_nonneg (zero_le_one.trans ha.le)]) hx M

end AffineRecurrenceArchimedean

section AffineRecurrenceReal

/-- Over `ℝ`, every subcritical affine recurrence (`|a| < 1`) converges to
`affineFixedPoint a b` from every initial condition `x₀`. -/
theorem affineIter_tendsto_fixedPoint {a : ℝ} (ha : |a| < 1) (b x₀ : ℝ) :
    Tendsto (affineIter a b x₀) atTop (𝓝 (affineFixedPoint a b)) := by
  have ha_ne : a ≠ 1 := by
    intro h
    rw [h, abs_one] at ha
    exact lt_irrefl 1 ha
  have hpow : Tendsto (fun t : ℕ => a ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr ha
  have hmul :
      Tendsto (fun t : ℕ => a ^ t * (x₀ - affineFixedPoint a b)) atTop
        (𝓝 (0 * (x₀ - affineFixedPoint a b))) :=
    hpow.mul_const (x₀ - affineFixedPoint a b)
  have hadd :
      Tendsto (fun t : ℕ => affineFixedPoint a b + a ^ t * (x₀ - affineFixedPoint a b)) atTop
        (𝓝 (affineFixedPoint a b + 0 * (x₀ - affineFixedPoint a b))) :=
    hmul.const_add (affineFixedPoint a b)
  have hfun :
      affineIter a b x₀ =
        fun t : ℕ => affineFixedPoint a b + a ^ t * (x₀ - affineFixedPoint a b) :=
    funext (affineIter_closed_form ha_ne b x₀)
  rw [hfun]
  simpa only [zero_mul, add_zero] using hadd

/-- Over `ℝ`, every contracting two-anchor recurrence (`|1 - α - β| < 1`) converges to
`twoAnchorFixedPoint α β p₁ p₂`. -/
theorem twoAnchorIter_tendsto_fixedPoint {α β : ℝ} (h : |1 - α - β| < 1)
    (p₁ p₂ x₀ : ℝ) :
    Tendsto (twoAnchorIter α β p₁ p₂ x₀) atTop (𝓝 (twoAnchorFixedPoint α β p₁ p₂)) := by
  rw [twoAnchorFixedPoint_eq_affineFixedPoint]
  exact affineIter_tendsto_fixedPoint h (α * p₁ + β * p₂) x₀

end AffineRecurrenceReal

/-! ## Section 3: Clamped-Subtraction Finite Hitting-Time and Linear Drift Crossing -/

section HittingTimeAndDrift

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- Any sequence satisfying a clamped downward step `u (n + 1) ≤ max 0 (u n - step)`
with strictly positive `step` drops to at most `0` in finitely many steps and remains
nonpositive thereafter. -/
theorem clampedSub_hits_zero {u : ℕ → K} {step : K} (hstep : 0 < step)
    (hdrop : ∀ n, u (n + 1) ≤ max 0 (u n - step)) :
    ∃ N : ℕ, ∀ n ≥ N, u n ≤ 0 := by
  have hbound : ∀ n : ℕ, u n ≤ max 0 (u 0 - (n : K) * step) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact le_max_right 0 (u 0)
    | succ k ih =>
      have hk := hdrop k
      rcases le_total (u 0 - (k : K) * step) 0 with hle | hge
      · rw [max_eq_left hle] at ih
        have hneg : u k - step ≤ 0 := by
          calc
            u k - step ≤ 0 - step := sub_le_sub_right ih step
            _ = -step := zero_sub step
            _ ≤ 0 := neg_nonpos.mpr hstep.le
        rw [max_eq_left hneg] at hk
        exact hk.trans (le_max_left 0 _)
      · rw [max_eq_right hge] at ih
        have hstep_le : u k - step ≤ u 0 - ((k + 1 : ℕ) : K) * step := by
          rw [Nat.cast_succ]
          calc
            u k - step ≤ (u 0 - (k : K) * step) - step := sub_le_sub_right ih step
            _ = u 0 - ((k : K) + 1) * step := by ring
        exact hk.trans (max_le (le_max_left 0 _) (hstep_le.trans (le_max_right 0 _)))
  obtain ⟨N, hN⟩ := exists_nat_gt (u 0 / step)
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : K) ≤ (n : K) := Nat.cast_le.mpr hn
  have hgt : u 0 / step < (n : K) := lt_of_lt_of_le hN hNn
  have hmul : u 0 < (n : K) * step := (div_lt_iff₀ hstep).mp hgt
  have hle0 : u 0 - (n : K) * step ≤ 0 := sub_nonpos.mpr hmul.le
  have hb := hbound n
  rwa [max_eq_left hle0] at hb

/-- Nonnegative specialization of `clampedSub_hits_zero`: a nonnegative sequence under
positive clamped downward steps hits exact `0` in finite time and stays `0`. -/
theorem clampedSub_hits_zero_eq {u : ℕ → K} {step : K} (hstep : 0 < step)
    (hnonneg : ∀ n, 0 ≤ u n)
    (hdrop : ∀ n, u (n + 1) ≤ max 0 (u n - step)) :
    ∃ N : ℕ, ∀ n ≥ N, u n = 0 := by
  obtain ⟨N, hN⟩ := clampedSub_hits_zero hstep hdrop
  exact ⟨N, fun n hn => le_antisymm (hN n hn) (hnonneg n)⟩

/-- Any sequence lower-bounded by a positive linear drift `x₀ + n * step ≤ u n`
eventually exceeds every threshold `M`. -/
theorem linear_drift_exceeds_bound {u : ℕ → K} {x₀ step : K} (hstep : 0 < step)
    (hdrift : ∀ n : ℕ, x₀ + (n : K) * step ≤ u n) (M : K) :
    ∃ N : ℕ, ∀ n ≥ N, M < u n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - x₀) / step)
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : K) ≤ (n : K) := Nat.cast_le.mpr hn
  have hgt : (M - x₀) / step < (n : K) := lt_of_lt_of_le hN hNn
  have hmul : M - x₀ < (n : K) * step := (div_lt_iff₀ hstep).mp hgt
  have hM : M < x₀ + (n : K) * step := by
    calc
      M = x₀ + (M - x₀) := by ring
      _ < x₀ + (n : K) * step := add_lt_add_right hmul x₀
  exact lt_of_lt_of_le hM (hdrift n)

end HittingTimeAndDrift

/-! ## Section 4: Unit-Interval Clamping and Convex-Combination Preservation -/

section UnitClampingAndConvexity

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Projection onto the unit interval `[0, 1]`. -/
def clamp01 (x : K) : K := min 1 (max 0 x)

theorem clamp01_nonneg (x : K) : 0 ≤ clamp01 x :=
  le_min zero_le_one (le_max_left 0 x)

omit [IsStrictOrderedRing K] in
theorem clamp01_le_one (x : K) : clamp01 x ≤ 1 :=
  min_le_left 1 (max 0 x)

theorem clamp01_mem (x : K) : clamp01 x ∈ Icc (0 : K) 1 :=
  ⟨clamp01_nonneg x, clamp01_le_one x⟩

omit [IsStrictOrderedRing K] in
theorem clamp01_eq_self {x : K} (hx : x ∈ Icc (0 : K) 1) : clamp01 x = x := by
  unfold clamp01
  rw [max_eq_right hx.1, min_eq_right hx.2]

theorem clamp01_eq_zero {x : K} (hx : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01
  rw [max_eq_left hx, min_eq_right zero_le_one]

theorem clamp01_eq_one {x : K} (hx : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  rw [max_eq_right (zero_le_one.trans hx), min_eq_left hx]

omit [IsStrictOrderedRing K] in
theorem clamp01_le_of_le {x y : K} (hy : 0 ≤ y) (hxy : x ≤ y) : clamp01 x ≤ y :=
  (min_le_right 1 (max 0 x)).trans (max_le hy hxy)

omit [IsStrictOrderedRing K] in
theorem le_clamp01_of_le {x y : K} (hy : y ≤ 1) (hyx : y ≤ x) : y ≤ clamp01 x :=
  le_min hy (hyx.trans (le_max_right 0 x))

omit [IsStrictOrderedRing K] in
theorem clamp01_mono : Monotone (clamp01 (K := K)) := by
  intro a b hab
  unfold clamp01
  exact le_min (min_le_left 1 (max 0 a))
    ((min_le_right 1 (max 0 a)).trans
      (max_le (le_max_left 0 b) (hab.trans (le_max_right 0 b))))

/-- Equivalence between `min 1 (max 0 x)` and `max 0 (min 1 x)`. -/
theorem clamp01_eq_max_min (x : K) : clamp01 x = max 0 (min 1 x) := by
  rcases le_total x 0 with hx0 | hx0
  · rw [clamp01_eq_zero hx0, min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]
  · unfold clamp01
    rw [max_eq_right hx0, max_eq_right (le_min zero_le_one hx0)]

/-- Convex combination `(1 - w) * x + w * y` placing weight `w` on `y`. -/
def convexComb (w x y : K) : K := (1 - w) * x + w * y

theorem convexComb_mem_Icc {w x y : K} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : x ∈ Icc (0 : K) 1) (hy : y ∈ Icc (0 : K) 1) :
    convexComb w x y ∈ Icc (0 : K) 1 := by
  unfold convexComb
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  constructor
  · exact add_nonneg (mul_nonneg h1w hx.1) (mul_nonneg hw0 hy.1)
  · calc
      (1 - w) * x + w * y ≤ (1 - w) * 1 + w * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 h1w) (mul_le_mul_of_nonneg_left hy.2 hw0)
      _ = 1 := by ring

theorem convexComb_le {w x y m : K} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : x ≤ m) (hy : y ≤ m) :
    convexComb w x y ≤ m := by
  unfold convexComb
  calc
    (1 - w) * x + w * y ≤ (1 - w) * m + w * m :=
      add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw1))
        (mul_le_mul_of_nonneg_left hy hw0)
    _ = m := by ring

theorem le_convexComb {w x y m : K} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : m ≤ x) (hy : m ≤ y) :
    m ≤ convexComb w x y := by
  unfold convexComb
  calc
    m = (1 - w) * m + w * m := by ring
    _ ≤ (1 - w) * x + w * y :=
      add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw1))
        (mul_le_mul_of_nonneg_left hy hw0)

theorem convexComb_lt_right {w x y : K} (hw1 : w < 1) (hxy : x < y) :
    convexComb w x y < y := by
  unfold convexComb
  calc
    (1 - w) * x + w * y < (1 - w) * y + w * y :=
      add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.mpr hw1)) (w * y)
    _ = y := by ring

theorem left_lt_convexComb {w x y : K} (hw0 : 0 < w) (hxy : x < y) :
    x < convexComb w x y := by
  unfold convexComb
  calc
    x = (1 - w) * x + w * x := by ring
    _ < (1 - w) * x + w * y :=
      add_lt_add_right (mul_lt_mul_of_pos_left hxy hw0) ((1 - w) * x)

end UnitClampingAndConvexity

/-! ## Section 5: Monotone Log-Linear Crossover Trichotomy -/

section MonotoneCrossover

/-- Exact crossover threshold `x* = (a₁ - a₂) / (b₂ - b₁)` where two affine arguments
`a₁ + b₁ * x` and `a₂ + b₂ * x` intersect. -/
noncomputable def crossoverPoint (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (a₁ - a₂) / (b₂ - b₁)

/-- Whenever curve 1 starts strictly ahead (`a₂ < a₁`) while curve 2 has strictly
steeper slope (`b₁ < b₂`), the crossover point `x*` is strictly positive. -/
theorem crossoverPoint_pos {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) :
    0 < crossoverPoint a₁ b₁ a₂ b₂ :=
  div_pos (sub_pos.mpr ha) (sub_pos.mpr hb)

/-- Monotone log-linear crossover trichotomy: for any strictly monotone transformation
`Φ : ℝ → ℝ`, whenever `a₂ < a₁` and `b₁ < b₂`, the positive crossover point
`x* = crossoverPoint a₁ b₁ a₂ b₂` partitions `ℝ` sharply into three regimes comparing
`Φ (a₂ + b₂ * x)` against `Φ (a₁ + b₁ * x)`. -/
theorem monotone_crossover_trichotomy {Φ : ℝ → ℝ} (hΦ : StrictMono Φ)
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (x : ℝ) :
    0 < crossoverPoint a₁ b₁ a₂ b₂ ∧
    (x < crossoverPoint a₁ b₁ a₂ b₂ ↔ Φ (a₂ + b₂ * x) < Φ (a₁ + b₁ * x)) ∧
    (x = crossoverPoint a₁ b₁ a₂ b₂ ↔ Φ (a₂ + b₂ * x) = Φ (a₁ + b₁ * x)) ∧
    (crossoverPoint a₁ b₁ a₂ b₂ < x ↔ Φ (a₁ + b₁ * x) < Φ (a₂ + b₂ * x)) := by
  have hΔb : 0 < b₂ - b₁ := sub_pos.mpr hb
  have hlin : x * (b₂ - b₁) = b₂ * x - b₁ * x := by ring
  refine ⟨crossoverPoint_pos ha hb, ?_, ?_, ?_⟩
  · rw [hΦ.lt_iff_lt, crossoverPoint, lt_div_iff₀ hΔb, hlin]
    constructor <;> intro h <;> linarith
  · rw [hΦ.injective.eq_iff, crossoverPoint, eq_div_iff hΔb.ne', hlin]
    constructor <;> intro h <;> linarith
  · rw [hΦ.lt_iff_lt, crossoverPoint, div_lt_iff₀ hΔb, hlin]
    constructor <;> intro h <;> linarith

/-- Affine specialization (`Φ = id`) of `monotone_crossover_trichotomy`. -/
theorem affine_crossover_trichotomy
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (x : ℝ) :
    0 < crossoverPoint a₁ b₁ a₂ b₂ ∧
    (x < crossoverPoint a₁ b₁ a₂ b₂ ↔ a₂ + b₂ * x < a₁ + b₁ * x) ∧
    (x = crossoverPoint a₁ b₁ a₂ b₂ ↔ a₂ + b₂ * x = a₁ + b₁ * x) ∧
    (crossoverPoint a₁ b₁ a₂ b₂ < x ↔ a₁ + b₁ * x < a₂ + b₂ * x) :=
  monotone_crossover_trichotomy strictMono_id ha hb x

/-- Exponential specialization (`Φ = Real.exp`) of `monotone_crossover_trichotomy`. -/
theorem exp_crossover_trichotomy
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ < a₁) (hb : b₁ < b₂) (x : ℝ) :
    0 < crossoverPoint a₁ b₁ a₂ b₂ ∧
    (x < crossoverPoint a₁ b₁ a₂ b₂ ↔ Real.exp (a₂ + b₂ * x) < Real.exp (a₁ + b₁ * x)) ∧
    (x = crossoverPoint a₁ b₁ a₂ b₂ ↔ Real.exp (a₂ + b₂ * x) = Real.exp (a₁ + b₁ * x)) ∧
    (crossoverPoint a₁ b₁ a₂ b₂ < x ↔ Real.exp (a₁ + b₁ * x) < Real.exp (a₂ + b₂ * x)) :=
  monotone_crossover_trichotomy Real.exp_strictMono ha hb x

end MonotoneCrossover

section Switching

variable {K : Type*} [CommRing K]

def switchedAffineIter (a b : Bool → K) (sched : ℕ → Bool) (x₀ : K) : ℕ → K
  | 0 => x₀
  | n + 1 => a (sched n) * switchedAffineIter a b sched x₀ n + b (sched n)

theorem switchedAffineIter_prefix (a b : Bool → K) (s t : ℕ → Bool) (x : K) (n : ℕ)
    (same : ∀ i < n, s i = t i) : switchedAffineIter a b s x n = switchedAffineIter a b t x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [switchedAffineIter, same n (by omega), ih (fun i hi => same i (by omega))]

theorem switchedAffineIter_const (a b : Bool → K) (j : Bool) (x : K) (n : ℕ) :
    switchedAffineIter a b (fun _ => j) x n = affineIter (a j) (b j) x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [switchedAffineIter, ih]

/-- The first map acts on even indices and the second on odd indices. -/
def altAffineIter (a₁ b₁ a₂ b₂ x : K) : ℕ → K :=
  switchedAffineIter (fun j => if j then a₂ else a₁) (fun j => if j then b₂ else b₁)
    (fun n => decide (n % 2 = 1)) x

theorem altAffineIter_pair (a₁ b₁ a₂ b₂ x : K) (n : ℕ) :
    altAffineIter a₁ b₁ a₂ b₂ x (2*n) = affineIter (a₂*a₁) (a₂*b₁+b₂) x n ∧
    altAffineIter a₁ b₁ a₂ b₂ x (2*n+1) = a₁ * affineIter (a₂*a₁) (a₂*b₁+b₂) x n + b₁ := by
  have odd (m : ℕ) : altAffineIter a₁ b₁ a₂ b₂ x (2*m+1) =
      a₁ * altAffineIter a₁ b₁ a₂ b₂ x (2*m) + b₁ := by
    simp [altAffineIter, switchedAffineIter]
  suffices even : altAffineIter a₁ b₁ a₂ b₂ x (2*n) =
      affineIter (a₂*a₁) (a₂*b₁+b₂) x n by exact ⟨even, by rw [odd, even]⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have next : altAffineIter a₁ b₁ a₂ b₂ x (2*n+1+1) =
        a₂ * altAffineIter a₁ b₁ a₂ b₂ x (2*n+1) + b₂ := by
      simp only [altAffineIter, switchedAffineIter, show (2*n+1) % 2 = 1 by omega,
        decide_true, ↓reduceIte]
    rw [show 2*(n+1) = 2*n+1+1 by omega, next, odd, ih, affineIter_succ]
    ring

end Switching

section PeriodTwo

variable {K : Type*} [Field K]

def altEvenFixedPoint (a₁ b₁ a₂ b₂ : K) : K := affineFixedPoint (a₂*a₁) (a₂*b₁+b₂)

/-- Reversing the order interchanges the two points of the periodic orbit. -/
theorem altFixedPoint_commutator_gap (a₁ b₁ a₂ b₂ : K) (h : a₂*a₁ ≠ 1) :
    let e := altEvenFixedPoint a₁ b₁ a₂ b₂
    let o := altEvenFixedPoint a₂ b₂ a₁ b₁
    a₁*e+b₁ = o ∧ a₂*o+b₂ = e ∧
    o - e = ((1-a₂)*b₁ - (1-a₁)*b₂) / (1-a₂*a₁) ∧
    ∀ n, altAffineIter a₁ b₁ a₂ b₂ e (2*n) = e ∧ altAffineIter a₁ b₁ a₂ b₂ e (2*n+1) = o := by
  dsimp only
  have den : 1-a₂*a₁ ≠ 0 := sub_ne_zero.mpr h.symm
  have forward : a₁ * altEvenFixedPoint a₁ b₁ a₂ b₂ + b₁ = altEvenFixedPoint a₂ b₂ a₁ b₁ := by
    unfold altEvenFixedPoint affineFixedPoint
    rw [mul_comm a₁ a₂]
    rw [eq_div_iff den, add_mul, mul_assoc, div_mul_cancel₀ _ den]
    ring
  refine ⟨forward, ?_, ?_, fun n => ?_⟩
  · rw [← forward]
    unfold altEvenFixedPoint
    linear_combination affineFixedPoint_step h (a₂*b₁+b₂)
  · unfold altEvenFixedPoint affineFixedPoint
    rw [mul_comm a₁ a₂]
    field_simp
    ring
  · obtain ⟨even, odd⟩ := altAffineIter_pair a₁ b₁ a₂ b₂ (altEvenFixedPoint a₁ b₁ a₂ b₂) n
    have fixed : affineIter (a₂*a₁) (a₂*b₁+b₂) (altEvenFixedPoint a₁ b₁ a₂ b₂) n =
        altEvenFixedPoint a₁ b₁ a₂ b₂ := affineIter_fixedPoint h _ n
    exact ⟨even.trans fixed, by rw [odd, fixed]; exact forward⟩

end PeriodTwo

/-- An increasing strict affine contraction represented by its slope and intercept. -/
structure AffineContraction (k : Type*) [Field k] [LinearOrder k] [IsStrictOrderedRing k] where
  slope : k
  offset : k
  slope_pos : 0 < slope
  slope_lt_one : slope < 1

namespace AffineContraction

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

def step (T : AffineContraction k) (x : k) := T.slope * x + T.offset
def star (T : AffineContraction k) := affineFixedPoint T.slope T.offset

def comp (T₂ T₁ : AffineContraction k) : AffineContraction k where
  slope := T₂.slope * T₁.slope
  offset := T₂.slope * T₁.offset + T₂.offset
  slope_pos := mul_pos T₂.slope_pos T₁.slope_pos
  slope_lt_one := (mul_lt_of_lt_one_right T₂.slope_pos T₁.slope_lt_one).trans T₂.slope_lt_one

theorem comp_step (T₂ T₁ : AffineContraction k) (x : k) :
    (T₂.comp T₁).step x = T₂.step (T₁.step x) := by simp [step, comp]; ring

theorem iter_eq (T : AffineContraction k) (x : k) (n : ℕ) :
    T.step^[n] x = T.star + T.slope ^ n * (x - T.star) := by
  unfold star
  rw [← affineIter_closed_form T.slope_lt_one.ne T.offset x n]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem comp_two_cycle_strict_bounds (T₁ T₂ : AffineContraction k) (order : T₂.star < T₁.star) :
    let e := (T₂.comp T₁).star
    T₂.star < e ∧ e < T₁.step e ∧ T₁.step e < T₁.star ∧
      T₁.step e - e = (1-T₁.slope)*(1-T₂.slope)*(T₁.star-T₂.star) /
        (1-T₂.slope*T₁.slope) := by
  dsimp only
  have d₁ := sub_pos.mpr T₁.slope_lt_one
  have d₂ := sub_pos.mpr T₂.slope_lt_one
  have d : 0 < 1-T₂.slope*T₁.slope := sub_pos.mpr (T₂.comp T₁).slope_lt_one
  have off (T : AffineContraction k) : T.offset = (1-T.slope)*T.star := by
    unfold star affineFixedPoint
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr T.slope_lt_one).ne']
  have low : (T₂.comp T₁).star - T₂.star =
      T₂.slope*(1-T₁.slope)*(T₁.star-T₂.star)/(1-T₂.slope*T₁.slope) := by
    change (T₂.slope*T₁.offset+T₂.offset)/(1-T₂.slope*T₁.slope) - T₂.star = _
    rw [off T₁, off T₂]
    field_simp
    ring
  have high : T₁.star - (T₂.comp T₁).star =
      (1-T₂.slope)*(T₁.star-T₂.star)/(1-T₂.slope*T₁.slope) := by
    change T₁.star - (T₂.slope*T₁.offset+T₂.offset)/(1-T₂.slope*T₁.slope) = _
    rw [off T₁, off T₂]
    field_simp
    ring
  have hl := div_pos (mul_pos (mul_pos T₂.slope_pos d₁) (sub_pos.mpr order)) d
  have hh := div_pos (mul_pos d₂ (sub_pos.mpr order)) d
  have gap : T₁.step (T₂.comp T₁).star - (T₂.comp T₁).star =
      (1-T₁.slope)*(T₁.star-(T₂.comp T₁).star) := by unfold step; rw [off T₁]; ring
  refine ⟨sub_pos.mp (low ▸ hl), sub_pos.mp (gap ▸ mul_pos d₁ (high ▸ hh)), ?_, ?_⟩
  · have := mul_pos T₁.slope_pos (show 0 < T₁.star-(T₂.comp T₁).star from high ▸ hh)
    unfold step
    rw [off T₁]
    linarith
  · rw [gap, high]
    ring

end AffineContraction

/-- Number of consecutive kept steps immediately preceding the observation time. -/
def streak (kept : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if kept n then streak kept n + 1 else 0

def resetOrbit {S : Type*} (step : S → S) (base : S) (kept : ℕ → Bool) : ℕ → S
  | 0 => base
  | n+1 => if kept n then step (resetOrbit step base kept n) else base

theorem resetOrbit_eq_streak {S : Type*} (step : S → S) (base : S) (kept : ℕ → Bool) (n : ℕ) :
    resetOrbit step base kept n = step^[streak kept n] base := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : kept n <;> simp [resetOrbit, streak, h, ih, Function.iterate_succ_apply']

theorem resetOrbit_recovery_iff {S : Type*} [Preorder S] (step : S → S) (base : S)
    (rising : StrictMono (fun n : ℕ => step^[n] base)) (kept : ℕ → Bool) (d k : ℕ)
    (before : ∀ i < d, kept i = true) (broken : kept d = false)
    (after : ∀ j < k, kept (d+1+j) = true) :
    resetOrbit step base kept d ≤ resetOrbit step base kept (d+1+k) ↔ d ≤ k := by
  have init : streak kept d = d := by
    clear broken after
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [streak, before d (by omega), ↓reduceIte]
      exact congrArg Nat.succ (ih (fun i hi => before i (by omega)))
  have again : streak kept (d+1+k) = k := by
    induction k with
    | zero => simp [streak, broken]
    | succ k ih =>
      rw [← Nat.add_assoc, streak, after k (by omega)]
      simp [ih (fun j hj => after j (by omega))]
  rw [resetOrbit_eq_streak, resetOrbit_eq_streak, init, again]
  exact rising.le_iff_le

theorem resetOrbit_le_of_recurring {S : Type*} [Preorder S] (step : S → S) (base : S)
    (rising : Monotone (fun n : ℕ => step^[n] base)) (kept : ℕ → Bool) (m : ℕ)
    (recurring : ∀ t, ∃ u, t ≤ u ∧ u < t+m ∧ kept u = false) (t : ℕ) :
    resetOrbit step base kept t ≤ step^[m-1] base := by
  have spec (n : ℕ) : streak kept n ≤ n ∧ ∀ u, n-streak kept n ≤ u → u < n → kept u = true := by
    induction n with
    | zero => exact ⟨le_rfl, by omega⟩
    | succ n ih =>
      cases h : kept n <;> simp only [streak, h, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨Nat.zero_le _, by omega⟩
      · refine ⟨by omega, fun u lo hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hu | rfl
        · exact ih.2 _ (by omega) hu
        · exact h
  rw [resetOrbit_eq_streak]
  apply rising
  obtain ⟨len, run⟩ := spec t
  by_contra! long
  obtain ⟨u, lo, hi, broken⟩ := recurring (t-m)
  have held := run u (by omega) (by omega)
  simp [broken] at held

/-- A one-step affine upper barrier on the basin bounds the whole internal trajectory. -/
theorem barrier_duhamel {S U K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : CoalitionRigidity.TrapBasin S U) (v : S → K) (a : K) (ha : 0 ≤ a)
    (b : ℕ → K) (u : ℕ → U) (s : S) (hs : s ∈ B.inBasin) (hu : ∀ n, u n ∈ B.internal)
    (barrier : ∀ n x, x ∈ B.inBasin → v (B.step (u n) x) ≤ a*v x + b n) (n : ℕ) :
    v (B.traj u s n) ≤ a^n * v s + ∑ j ∈ Finset.range n, a^(n-1-j)*b j := by
  rw [← affineTimeVarying_duhamel]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (barrier n _ (B.trapped_forever hs hu n)).trans
      (add_le_add (mul_le_mul_of_nonneg_left ih ha) le_rfl)

end DDF.Foundations.DiscreteAffineDynamics
