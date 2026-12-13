import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.Real.Basic

/-!
# Stochastic dominance and risk-averse welfare

A grid with `n` intervals has `n + 1` possible payoffs. Threshold indicators
recover its CDF, and payoffs capped at grid points recover its integrated CDF.
Two finite summations by parts give the corresponding welfare comparisons.
-/

namespace DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare

open scoped BigOperators

noncomputable section

/-- A grid may be unevenly spaced and may consist of a single payoff. -/
structure PayoffGrid (n : ℕ) where
  x : Fin (n + 1) → ℝ
  ordered : StrictMono x

/-- A lottery may give zero probability to some grid points. -/
structure Lottery (n : ℕ) where
  mass : Fin (n + 1) → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

variable {n : ℕ}

/-- Inclusive prefix sum, also used for signed weights in Abel summation. -/
def prefixSum {m : ℕ} (w : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i, if i ≤ k then w i else 0

private theorem prefixSum_last (w : Fin (n + 1) → ℝ) :
    prefixSum w (Fin.last n) = ∑ i, w i := by
  simp [prefixSum, Fin.le_last]

private theorem prefixSum_castSucc (w : Fin (n + 1) → ℝ) (i : Fin n) :
    prefixSum w i.castSucc = prefixSum (fun j ↦ w j.castSucc) i := by
  unfold prefixSum
  rw [Fin.sum_univ_castSucc]
  simp [not_le.mpr i.castSucc_lt_last]

/-- Discrete Abel identity with the right endpoint term explicit. -/
theorem summation_by_parts (w v : Fin (n + 1) → ℝ) :
    ∑ i, w i * v i = (∑ i, w i) * v (Fin.last n) -
      ∑ j : Fin n, prefixSum w j.castSucc * (v j.succ - v j.castSucc) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc (fun i ↦ w i * v i), Fin.sum_univ_castSucc w,
      Fin.sum_univ_castSucc (fun j ↦ prefixSum w j.castSucc * (v j.succ - v j.castSucc)),
      ih (fun i ↦ w i.castSucc) (fun i ↦ v i.castSucc)]
    simp only [prefixSum_castSucc, prefixSum_last, Fin.succ_last, Fin.castSucc_succ]
    ring

def cdf (p : Lottery n) : Fin (n + 1) → ℝ := prefixSum p.mass

def width (g : PayoffGrid n) (j : Fin n) : ℝ := g.x j.succ - g.x j.castSucc

theorem width_pos (g : PayoffGrid n) (j : Fin n) : 0 < width g j :=
  sub_pos.mpr (g.ordered j.castSucc_lt_succ)

/-- The integral through the right endpoint of interval `k`, inclusive. -/
def integratedCDF (g : PayoffGrid n) (p : Lottery n) : Fin n → ℝ :=
  prefixSum (fun j ↦ cdf p j.castSucc * width g j)

def expectedUtility (g : PayoffGrid n) (p : Lottery n) (u : ℝ → ℝ) : ℝ :=
  ∑ i, p.mass i * u (g.x i)

def mean (g : PayoffGrid n) (p : Lottery n) : ℝ := expectedUtility g p id

def FSD (p q : Lottery n) : Prop := ∀ k, cdf p k ≤ cdf q k

def SSD (g : PayoffGrid n) (p q : Lottery n) : Prop :=
  ∀ k, integratedCDF g p k ≤ integratedCDF g q k

theorem expectedUtility_by_parts (g : PayoffGrid n) (p : Lottery n) (u : ℝ → ℝ) :
    expectedUtility g p u = u (g.x (Fin.last n)) -
      ∑ j : Fin n, cdf p j.castSucc * (u (g.x j.succ) - u (g.x j.castSucc)) := by
  simpa only [expectedUtility, cdf, p.total, one_mul] using
    summation_by_parts p.mass (fun i ↦ u (g.x i))

private def threshold (t y : ℝ) : ℝ := if y ≤ t then 0 else 1

private theorem threshold_mono (t : ℝ) : Monotone (threshold t) := by
  intro a b hab
  by_cases hb : b ≤ t
  · simp [threshold, hb, hab.trans hb]
  · by_cases ha : a ≤ t <;> simp [threshold, ha, hb]

private theorem expectedUtility_threshold (g : PayoffGrid n) (p : Lottery n) (k : Fin (n + 1)) :
    expectedUtility g p (threshold (g.x k)) + cdf p k = 1 := by
  unfold expectedUtility cdf prefixSum
  rw [← Finset.sum_add_distrib, ← p.total]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ k <;> simp [threshold, g.ordered.le_iff_le, hi]

/-- Lower cumulative mass at every payoff is equivalent to unanimous preference
among agents with nondecreasing utility. -/
theorem fsd_iff_all_increasing (g : PayoffGrid n) (p q : Lottery n) :
    FSD p q ↔ ∀ u : ℝ → ℝ, Monotone u → expectedUtility g q u ≤ expectedUtility g p u := by
  constructor
  · intro h u hu
    rw [expectedUtility_by_parts, expectedUtility_by_parts]
    apply sub_le_sub_left
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h j.castSucc)
      (sub_nonneg.mpr (hu (g.ordered j.castSucc_lt_succ).le))
  · intro h k
    linarith only [h _ (threshold_mono (g.x k)), expectedUtility_threshold g p k,
      expectedUtility_threshold g q k]

/-- The expectation of a capped payoff measures the area under the CDF up to its cap. -/
theorem expectedUtility_cap (g : PayoffGrid n) (p : Lottery n) (k : Fin n) :
    expectedUtility g p (fun y ↦ min y (g.x k.succ)) = g.x k.succ - integratedCDF g p k := by
  rw [expectedUtility_by_parts, min_eq_right (g.ordered.monotone (Fin.le_last _))]
  apply congrArg (g.x k.succ - ·)
  unfold integratedCDF prefixSum
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≤ k
  · have h₁ := g.ordered.monotone (Fin.succ_le_succ_iff.mpr h)
    have h₂ := (g.ordered j.castSucc_lt_succ).le.trans h₁
    simp [h, min_eq_left h₁, min_eq_left h₂, width]
  · have h₁ := g.ordered.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge h))
    have h₂ := h₁.trans (g.ordered j.castSucc_lt_succ).le
    simp [h, min_eq_right h₁, min_eq_right h₂]

private def secant (g : PayoffGrid n) (u : ℝ → ℝ) (j : Fin n) : ℝ :=
  (u (g.x j.succ) - u (g.x j.castSucc)) / width g j

private theorem secant_antitone (g : PayoffGrid n) (u : ℝ → ℝ) (hc : ConcaveOn ℝ Set.univ u) :
    Antitone (secant g u) := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact hc.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _)
      (g.ordered i.castSucc.castSucc_lt_succ) (g.ordered i.succ.castSucc_lt_succ)

/-- A second Abel transform orders weighted sums when the multiplier is
nonnegative and decreases and the inclusive prefix sums are ordered. -/
private theorem weighted_sum_le {m : ℕ} (a b v : Fin m → ℝ)
    (h : ∀ k, prefixSum a k ≤ prefixSum b k) (hv : ∀ k, 0 ≤ v k) (hd : Antitone v) :
    ∑ i, a i * v i ≤ ∑ i, b i * v i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [summation_by_parts, summation_by_parts]
    apply sub_le_sub
    · apply mul_le_mul_of_nonneg_right _ (hv _)
      simpa only [prefixSum_last] using h (Fin.last m)
    · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_right (h i.castSucc)
        (sub_nonpos.mpr (hd i.castSucc_lt_succ.le))

private theorem expectedUtility_by_secants (g : PayoffGrid n) (p : Lottery n) (u : ℝ → ℝ) :
    expectedUtility g p u = u (g.x (Fin.last n)) -
      ∑ j : Fin n, (cdf p j.castSucc * width g j) * secant g u j := by
  rw [expectedUtility_by_parts]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold secant
  field_simp [(width_pos g j).ne']

/-- Integrated CDF order is equivalent to unanimous preference among agents
whose utility on payoffs is both nondecreasing and concave. -/
theorem ssd_iff_all_increasing_concave (g : PayoffGrid n) (p q : Lottery n) :
    SSD g p q ↔ ∀ u : ℝ → ℝ, Monotone u → ConcaveOn ℝ Set.univ u →
      expectedUtility g q u ≤ expectedUtility g p u := by
  constructor
  · intro h u hu hc
    rw [expectedUtility_by_secants, expectedUtility_by_secants]
    apply sub_le_sub_left
    exact weighted_sum_le _ _ _ h (fun j ↦ div_nonneg
      (sub_nonneg.mpr (hu (g.ordered j.castSucc_lt_succ).le)) (width_pos g j).le)
      (secant_antitone g u hc)
  · intro h k
    have hc : ConcaveOn ℝ Set.univ (fun y : ℝ ↦ min y (g.x k.succ)) :=
      (concaveOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).inf
        (concaveOn_const _ convex_univ)
    have hh := h _ (fun _ _ hab ↦ min_le_min_right _ hab) hc
    simpa only [expectedUtility_cap, sub_le_sub_iff_left] using hh

/-- The linear test utility recovers the weak mean inequality, including on a singleton grid. -/
theorem mean_le_of_ssd (g : PayoffGrid n) (p q : Lottery n) (h : SSD g p q) :
    mean g q ≤ mean g p :=
  (ssd_iff_all_increasing_concave g p q).mp h id monotone_id (concaveOn_id convex_univ)

/-- On a grid with at least one interval the terminal area is top payoff minus mean. -/
theorem integratedCDF_last (g : PayoffGrid (n + 1)) (p : Lottery (n + 1)) :
    integratedCDF g p (Fin.last n) = g.x (Fin.last (n + 1)) - mean g p := by
  rw [integratedCDF, prefixSum_last, mean, expectedUtility_by_parts]
  simp [width]

/-- An elementary transfer removes a positive, available amount from an interior
atom and sends it to two specified atoms on opposite sides. -/
structure ElementarySpread (p : Lottery n) where
  left : Fin (n + 1)
  center : Fin (n + 1)
  right : Fin (n + 1)
  left_lt : left < center
  right_lt : center < right
  amount : ℝ
  positive : 0 < amount
  available : amount ≤ p.mass center

namespace ElementarySpread

variable {p : Lottery n} (s : ElementarySpread p) (g : PayoffGrid n)

/-- Fraction sent to the lower endpoint. The complementary fraction goes to the upper one. -/
def leftShare : ℝ := (g.x s.right - g.x s.center) / (g.x s.right - g.x s.left)

private theorem span_pos : 0 < g.x s.right - g.x s.left :=
  sub_pos.mpr (g.ordered (s.left_lt.trans s.right_lt))

theorem leftShare_pos : 0 < s.leftShare g :=
  div_pos (sub_pos.mpr (g.ordered s.right_lt)) (s.span_pos g)

theorem rightShare_pos : 0 < 1 - s.leftShare g := by
  apply sub_pos.mpr
  rw [leftShare, div_lt_one (s.span_pos g)]
  linarith only [g.ordered s.left_lt]

theorem barycenter :
    s.leftShare g * g.x s.left + (1 - s.leftShare g) * g.x s.right = g.x s.center := by
  unfold leftShare
  field_simp [(s.span_pos g).ne']
  ring

private def atom (k : Fin (n + 1)) (a : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = k then a else 0

private theorem atom_nonneg (k i : Fin (n + 1)) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ atom k a i := by
  by_cases h : i = k <;> simp [atom, h, ha]

private theorem sum_atom (k : Fin (n + 1)) (a : ℝ) : ∑ i, atom k a i = a := by
  simp [atom]

private theorem sum_atom_mul (k : Fin (n + 1)) (a : ℝ) (v : Fin (n + 1) → ℝ) :
    ∑ i, atom k a i * v i = a * v k := by
  simp [atom, ite_mul]

/-- The redistributed masses form a lottery, even when all central mass is moved. -/
def lottery : Lottery n where
  mass i := p.mass i - atom s.center s.amount i + atom s.left (s.amount * s.leftShare g) i +
    atom s.right (s.amount * (1 - s.leftShare g)) i
  nonneg i := by
    apply add_nonneg _ (atom_nonneg _ _ (mul_nonneg s.positive.le (s.rightShare_pos g).le))
    apply add_nonneg _ (atom_nonneg _ _ (mul_nonneg s.positive.le (s.leftShare_pos g).le))
    by_cases h : i = s.center
    · simpa [atom, h] using sub_nonneg.mpr s.available
    · simpa [atom, h] using p.nonneg i
  total := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_atom, p.total]
    ring

/-- All unaffected masses cancel, leaving the amount moved times a two-point Jensen gap. -/
theorem expectedUtility_lottery (u : ℝ → ℝ) :
    expectedUtility g (s.lottery g) u = expectedUtility g p u + s.amount *
      (s.leftShare g * u (g.x s.left) + (1 - s.leftShare g) * u (g.x s.right) -
        u (g.x s.center)) := by
  simp only [expectedUtility, lottery, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_atom_mul]
  ring

theorem ssd_lottery : SSD g p (s.lottery g) := by
  apply (ssd_iff_all_increasing_concave ..).mpr
  intro u _ hc
  have hj := hc.2 (Set.mem_univ (g.x s.left)) (Set.mem_univ (g.x s.right))
    (s.leftShare_pos g).le (s.rightShare_pos g).le (by ring)
  simp only [smul_eq_mul, s.barycenter g] at hj
  rw [s.expectedUtility_lottery]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos s.positive.le (sub_nonpos.mpr hj))

end ElementarySpread

/-- Rothschild-Stiglitz elementary spread theorem. Linear utility preserves its
expectation, and every strictly concave utility has a strict welfare loss. -/
theorem mean_preserving_spread_strictly_worse_for_risk_averse
    (g : PayoffGrid n) (p : Lottery n) (s : ElementarySpread p) :
    mean g (s.lottery g) = mean g p ∧
      ∀ u : ℝ → ℝ, StrictConcaveOn ℝ Set.univ u →
        expectedUtility g (s.lottery g) u < expectedUtility g p u := by
  constructor
  · simp only [mean, s.expectedUtility_lottery, id_eq, s.barycenter, sub_self, mul_zero, add_zero]
  · intro u hc
    have hj := hc.2 (Set.mem_univ (g.x s.left)) (Set.mem_univ (g.x s.right))
      (g.ordered (s.left_lt.trans s.right_lt)).ne (s.leftShare_pos g) (s.rightShare_pos g)
      (by ring)
    simp only [smul_eq_mul, s.barycenter g] at hj
    rw [s.expectedUtility_lottery]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg s.positive (sub_neg.mpr hj))

end

end DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare
