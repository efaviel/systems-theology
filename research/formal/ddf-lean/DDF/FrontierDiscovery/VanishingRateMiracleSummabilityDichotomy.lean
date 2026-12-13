import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summability dichotomy for vanishing-rate selective prevention

This module generalizes constant-cap sequential likelihood collapse on a `PainPanel`
to arbitrary non-negative per-episode fractional prevention rates `δ : ℕ → ℝ` with
`δ i < 1`, including sequences whose per-episode rate vanishes to zero.

Three main results establish a sharp summability dichotomy and a detectability tradeoff:

1. **Exponential partial-sum bound and divergent-sum collapse:** Under
   `stepRatio design biology (panel.history i) (panel.episode i).event ≤ 1 - δ i`
   on design-supported prefixes and rival support `0 < biology.real (panel.history n)`,
   the joint likelihood ratio after `n` episodes satisfies
   `likelihoodRatio ≤ Real.exp (- ∑ i ∈ Finset.range n, δ i)`. Whenever `¬ Summable δ`
   (including harmonic rare interventions `δ i = 1 / ((i : ℝ) + 2)`, whose rate tends
   to `0`), the joint likelihood ratio collapses to `0`.
2. **Sharp summability equivalence:** Under step-ratio equality
   `stepRatio design biology (panel.history i) (panel.episode i).event = 1 - δ i`
   on supported prefixes, staying bounded away from `0` by a positive floor `L > 0`
   across an unbounded panel is equivalent to `Summable δ`. Any positive floor `L > 0`
   forces a finite cumulative prevention-rate budget `∑' i, δ i ≤ - Real.log L` and
   `Tendsto δ atTop (nhds 0)`.
3. **Reserve-and-detectability squeeze:** For `reservedForecast biology other w`
   with `0 < (w : ℝ) < 1` where `other` satisfies the `1 - δ i` cap, the joint ratio
   is squeezed between `w` and `w + (1 - w) * Real.exp (- ∑ i ∈ Finset.range n, δ i)`,
   converging to `w` when `¬ Summable δ`. Combining this reserve floor directly with
   `DetectionForecast.sighting_and_miss_balance` bounds the sighting Bayes factor of
   every measurable sighting event with `0 < q < 1` (where `q = biology.real sighting.event`)
   between `w` and `1 + ((1 - q) / q) * (1 - w)`, pushing the sighting Bayes factor to
   `1` as `w → 1`.
-/

namespace DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy

open MeasureTheory ProbabilityTheory Set Filter
open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
  (DetectionForecast inducedDetection ratio_split)

noncomputable section

variable {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : ℕ}

/-! ## Elementary exponential bounds for partial products -/

/-- Elementary upper bound `∏_{i < n} (1 - δ i) ≤ exp (- ∑_{i < n} δ i)` via
`1 - x ≤ exp (-x)` (`Real.add_one_le_exp`). -/
theorem prod_one_sub_le_exp_neg_sum (δ : ℕ → ℝ) (hδ : ∀ i, δ i ≤ 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 - δ i) ≤ Real.exp (- ∑ i ∈ Finset.range n, δ i) := by
  calc
    ∏ i ∈ Finset.range n, (1 - δ i)
      ≤ ∏ i ∈ Finset.range n, Real.exp (- δ i) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hδ i)) fun i _ => by
          have h := Real.add_one_le_exp (- δ i)
          linarith
    _ = Real.exp (∑ i ∈ Finset.range n, (- δ i)) :=
        (Real.exp_sum (Finset.range n) (fun i => - δ i)).symm
    _ = Real.exp (- ∑ i ∈ Finset.range n, δ i) := by
        rw [Finset.sum_neg_distrib]

/-- Elementary lower bound `exp (- x / (1 - η)) ≤ 1 - x` on `[0, η]` for any `η < 1`,
derived from `1 + t ≤ exp t` at `t = x / (1 - x)`. -/
theorem exp_neg_div_le_one_sub {x η : ℝ} (hx0 : 0 ≤ x) (hxη : x ≤ η) (hη : η < 1) :
    Real.exp (- (x / (1 - η))) ≤ 1 - x := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have h1x_ge : 1 - η ≤ 1 - x := sub_le_sub_left hxη 1
  have h1x : 0 < 1 - x := h1η.trans_le h1x_ge
  have hexp_inv : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    have hadd : x / (1 - x) + 1 = 1 / (1 - x) := by
      calc
        x / (1 - x) + 1 = x / (1 - x) + (1 - x) / (1 - x) := by rw [div_self h1x.ne']
        _ = (x + (1 - x)) / (1 - x) := (add_div x (1 - x) (1 - x)).symm
        _ = 1 / (1 - x) := by rw [show x + (1 - x) = 1 by ring]
    rw [← hadd]
    exact Real.add_one_le_exp (x / (1 - x))
  have htight : Real.exp (- (x / (1 - x))) ≤ 1 - x := by
    have hmul : 1 ≤ (1 - x) * Real.exp (x / (1 - x)) := by
      have h := mul_le_mul_of_nonneg_left hexp_inv h1x.le
      rwa [mul_one_div_cancel h1x.ne'] at h
    have hstep := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (- (x / (1 - x)))).le
    rw [mul_one] at hstep
    calc
      Real.exp (- (x / (1 - x)))
        ≤ Real.exp (- (x / (1 - x))) * ((1 - x) * Real.exp (x / (1 - x))) := hstep
      _ = (1 - x) * (Real.exp (- (x / (1 - x))) * Real.exp (x / (1 - x))) := by ring
      _ = (1 - x) * Real.exp (- (x / (1 - x)) + x / (1 - x)) := by rw [← Real.exp_add]
      _ = 1 - x := by
        rw [show - (x / (1 - x)) + x / (1 - x) = 0 by ring, Real.exp_zero, mul_one]
  have hfrac : x / (1 - x) ≤ x / (1 - η) := div_le_div_of_nonneg_left hx0 h1η h1x_ge
  exact (Real.exp_le_exp.mpr (neg_le_neg hfrac)).trans htight

/-- Under uniform separation `0 ≤ δ i ≤ η < 1`, the partial product is bounded below by
`exp (- (∑_{i < n} δ i) / (1 - η))`. -/
theorem exp_neg_sum_div_le_prod_one_sub (δ : ℕ → ℝ) {η : ℝ} (hη : η < 1)
    (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ η) (n : ℕ) :
    Real.exp (- ((∑ i ∈ Finset.range n, δ i) / (1 - η))) ≤
      ∏ i ∈ Finset.range n, (1 - δ i) := by
  calc
    Real.exp (- ((∑ i ∈ Finset.range n, δ i) / (1 - η)))
      = Real.exp (∑ i ∈ Finset.range n, (- (δ i / (1 - η)))) := by
          rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    _ = ∏ i ∈ Finset.range n, Real.exp (- (δ i / (1 - η))) :=
          Real.exp_sum (Finset.range n) (fun i => - (δ i / (1 - η)))
    _ ≤ ∏ i ∈ Finset.range n, (1 - δ i) :=
          Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
            (fun i _ => exp_neg_div_le_one_sub (hδ i).1 (hδ i).2 hη)

/-! ## Part 1: Exponential partial-sum bound and divergent-sum collapse -/

/-- Partial-product upper bound for arbitrary non-negative per-episode prevention rates
`δ : ℕ → ℝ` with `δ i < 1`, generalizing constant-cap `PainPanel.selective_prevention_bound`. -/
theorem vanishing_rate_prod_bound
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    {n : ℕ} (rival : 0 < biology.real (panel.history n))
    (cap : ∀ i < n, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ 1 - δ i) :
    likelihoodRatio design biology (panel.history n) rival ≤
      ∏ i ∈ Finset.range n, (1 - δ i) := by
  change design.real _ / biology.real _ ≤ _
  induction n with
  | zero =>
    rw [PainPanel.history, prefixEvent, probReal_univ, probReal_univ, div_one,
      Finset.range_zero, Finset.prod_empty]
  | succ n ih =>
    have prev : 0 < biology.real (panel.history n) :=
      rival.trans_le (measureReal_mono (s₁ := panel.history (n + 1)) inter_subset_left)
    have bound := ih prev (fun i hi => cap i (Nat.lt_succ_of_lt hi))
    have hstep_nonneg : 0 ≤ 1 - δ n := le_of_lt (sub_pos.mpr (hδ n).2)
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range n, (1 - δ i) :=
      Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (hδ i).2)
    rw [show panel.history (n + 1) = panel.history n ∩ (panel.episode n).event from rfl,
      ratio_split design biology (measurable_prefixEvent panel.episode n), Finset.prod_range_succ]
    by_cases live : 0 < design.real (panel.history n)
    · exact mul_le_mul bound (cap n (Nat.lt_succ_self n) live)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hprod_nonneg
    · rw [le_antisymm (le_of_not_gt live) measureReal_nonneg, zero_div, zero_mul]
      exact mul_nonneg hprod_nonneg hstep_nonneg

/-- Exponential partial-sum bound: under `stepRatio ≤ 1 - δ i`, the joint likelihood
ratio after `n` episodes is bounded above by `Real.exp (- ∑ i ∈ Finset.range n, δ i)`. -/
theorem vanishing_rate_exp_bound
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    {n : ℕ} (rival : 0 < biology.real (panel.history n))
    (cap : ∀ i < n, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ 1 - δ i) :
    likelihoodRatio design biology (panel.history n) rival ≤
      Real.exp (- ∑ i ∈ Finset.range n, δ i) :=
  (vanishing_rate_prod_bound panel design biology δ hδ rival cap).trans
    (prod_one_sub_le_exp_neg_sum δ (fun i => (hδ i).2.le) n)

/-- Divergent-sum collapse: whenever the non-negative prevention rates `δ i ∈ [0, 1)`
fail to be summable, the joint likelihood ratios tend to `0`, even when `δ i → 0`. -/
theorem divergent_sum_collapses_to_zero
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    (hdiv : ¬ Summable δ)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ 1 - δ i) :
    Tendsto (fun n => likelihoodRatio design biology (panel.history n) (rival n))
      atTop (nhds 0) := by
  have hsum_top : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, δ i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (hδ i).1)).mp hdiv
  have hexp_zero : Tendsto (fun n : ℕ => Real.exp (- ∑ i ∈ Finset.range n, δ i)) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    (fun n => vanishing_rate_exp_bound panel design biology δ hδ (rival n) (fun i _ => cap i))

/-- The harmonic intervention rate `1 / (i + 2)` lies strictly in `[0, 1)`. -/
theorem harmonic_rate_bounds (i : ℕ) :
    0 ≤ (1 : ℝ) / ((i : ℝ) + 2) ∧ (1 : ℝ) / ((i : ℝ) + 2) < 1 := by
  have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hgt : (1 : ℝ) < (i : ℝ) + 2 := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  exact ⟨div_nonneg zero_le_one hpos.le, (div_lt_one hpos).mpr hgt⟩

/-- The harmonic intervention rate vanishes as the episode index grows. -/
theorem harmonic_rate_tendsto_zero :
    Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2)) atTop (nhds 0) := by
  have h : Tendsto (fun i : ℕ => (1 : ℝ) / ((i + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

/-- The shifted harmonic series `∑ 1 / (i + 2)` diverges. -/
theorem harmonic_rate_not_summable :
    ¬ Summable (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2)) := by
  have h : ¬ Summable (fun i : ℕ => (1 : ℝ) / ((i + 2 : ℕ) : ℝ)) :=
    mt (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 2).mp
      Real.not_summable_one_div_natCast
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

/-- Explicit harmonic corollary: even when per-episode selective prevention rates vanish
at the harmonic rate `1 / (i + 2) → 0`, the joint likelihood ratio still collapses to `0`. -/
theorem harmonic_rare_interventions_collapse_to_zero
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤
        1 - (1 : ℝ) / ((i : ℝ) + 2)) :
    Tendsto (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2)) atTop (nhds 0) ∧
      Tendsto (fun n => likelihoodRatio design biology (panel.history n) (rival n))
        atTop (nhds 0) :=
  ⟨harmonic_rate_tendsto_zero,
    divergent_sum_collapses_to_zero panel design biology
      (fun i => (1 : ℝ) / ((i : ℝ) + 2)) harmonic_rate_bounds harmonic_rate_not_summable
      rival cap⟩

/-! ## Part 2: Sharp summability equivalence and finite total intervention budget -/

/-- Under the `1 - δ i` step-ratio cap alone, any positive floor `L > 0` on the joint
likelihood ratios forces `δ` to be summable, bounds the cumulative fractional
prevention-rate sum by `∑' i, δ i ≤ - Real.log L`, and forces `δ i → 0`. -/
theorem positive_floor_implies_summable_and_budget
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ 1 - δ i)
    {L : ℝ} (hL : 0 < L)
    (hfloor : ∀ n, L ≤ likelihoodRatio design biology (panel.history n) (rival n)) :
    Summable δ ∧ ∑' i, δ i ≤ - Real.log L ∧ Tendsto δ atTop (nhds 0) := by
  have hpartial : ∀ n, ∑ i ∈ Finset.range n, δ i ≤ - Real.log L := by
    intro n
    have hle : L ≤ Real.exp (- ∑ i ∈ Finset.range n, δ i) :=
      (hfloor n).trans (vanishing_rate_exp_bound panel design biology δ hδ (rival n)
        (fun i _ => cap i))
    have hlog : Real.log L ≤ - ∑ i ∈ Finset.range n, δ i := by
      have h := Real.log_le_log hL hle
      rwa [Real.log_exp] at h
    linarith
  have hsum : Summable δ := summable_of_sum_range_le (fun i => (hδ i).1) hpartial
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun i => (hδ i).1) hpartial,
    hsum.tendsto_atTop_zero⟩

/-- Under exact step ratios `stepRatio = 1 - δ i` with `δ i < 1`, every prefix remains
strictly supported under `design` and the joint likelihood ratio equals the exact
partial product `∏ i ∈ Finset.range n, (1 - δ i)`. -/
theorem exact_step_ratio_likelihoodRatio_eq_prod
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) (hδ : ∀ i, δ i < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (hstep : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event = 1 - δ i) :
    ∀ n, 0 < design.real (panel.history n) ∧
      likelihoodRatio design biology (panel.history n) (rival n) =
        ∏ i ∈ Finset.range n, (1 - δ i) := by
  intro n
  induction n with
  | zero =>
    constructor
    · rw [PainPanel.history, prefixEvent, probReal_univ]
      exact zero_lt_one
    · change design.real (panel.history 0) / biology.real (panel.history 0) = _
      rw [PainPanel.history, prefixEvent, probReal_univ, probReal_univ, div_one,
        Finset.range_zero, Finset.prod_empty]
  | succ n ih =>
    obtain ⟨hdn, hratio⟩ := ih
    have hnext_ratio :
        likelihoodRatio design biology (panel.history (n + 1)) (rival (n + 1)) =
          ∏ i ∈ Finset.range (n + 1), (1 - δ i) := by
      change design.real (panel.history (n + 1)) / biology.real (panel.history (n + 1)) = _
      rw [show panel.history (n + 1) = panel.history n ∩ (panel.episode n).event from rfl,
        ratio_split design biology (measurable_prefixEvent panel.episode n), Finset.prod_range_succ]
      change likelihoodRatio design biology (panel.history n) (rival n) *
        stepRatio design biology (panel.history n) (panel.episode n).event = _
      rw [hratio, hstep n hdn]
    have hprod_pos : 0 < ∏ i ∈ Finset.range (n + 1), (1 - δ i) :=
      Finset.prod_pos fun i _ => sub_pos.mpr (hδ i)
    have hd_succ : 0 < design.real (panel.history (n + 1)) := by
      have hdiv : design.real (panel.history (n + 1)) / biology.real (panel.history (n + 1)) =
          ∏ i ∈ Finset.range (n + 1), (1 - δ i) := hnext_ratio
      have hmul : design.real (panel.history (n + 1)) =
          (∏ i ∈ Finset.range (n + 1), (1 - δ i)) * biology.real (panel.history (n + 1)) :=
        (div_eq_iff (rival (n + 1)).ne').mp hdiv
      rw [hmul]
      exact mul_pos hprod_pos (rival (n + 1))
    exact ⟨hd_succ, hnext_ratio⟩

/-- Under exact step ratios `1 - δ i` and uniform separation `0 ≤ δ i ≤ η < 1`,
the joint likelihood ratio is bounded below by `exp (- (∑_{i < n} δ i) / (1 - η))`.
When `Summable δ`, this yields the uniform positive floor `exp (- (∑' i, δ i) / (1 - η))`. -/
theorem uniform_separation_exp_lower_bound
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) {η : ℝ} (hη : η < 1) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ η)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (hstep : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event = 1 - δ i) :
    (∀ n, Real.exp (- ((∑ i ∈ Finset.range n, δ i) / (1 - η))) ≤
      likelihoodRatio design biology (panel.history n) (rival n)) ∧
    (Summable δ → ∀ n, Real.exp (- ((∑' i, δ i) / (1 - η))) ≤
      likelihoodRatio design biology (panel.history n) (rival n)) := by
  have hlt1 : ∀ i, δ i < 1 := fun i => (hδ i).2.trans_lt hη
  have hprod := exact_step_ratio_likelihoodRatio_eq_prod panel design biology δ hlt1 rival hstep
  have hpartial : ∀ n, Real.exp (- ((∑ i ∈ Finset.range n, δ i) / (1 - η))) ≤
      likelihoodRatio design biology (panel.history n) (rival n) := by
    intro n
    rw [(hprod n).2]
    exact exp_neg_sum_div_le_prod_one_sub δ hη hδ n
  refine ⟨hpartial, fun hsum n => ?_⟩
  have hle_tsum : ∑ i ∈ Finset.range n, δ i ≤ ∑' i, δ i :=
    hsum.sum_le_tsum (Finset.range n) (fun i _ => (hδ i).1)
  have hdiv : (∑ i ∈ Finset.range n, δ i) / (1 - η) ≤ (∑' i, δ i) / (1 - η) :=
    div_le_div_of_nonneg_right hle_tsum (sub_pos.mpr hη).le
  exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans (hpartial n)

private theorem exists_upper_lt_one_prefix (δ : ℕ → ℝ) (hδ : ∀ i, δ i < 1) (N : ℕ) :
    ∃ m < (1 : ℝ), ∀ i < N, δ i ≤ m := by
  induction N with
  | zero => exact ⟨0, zero_lt_one, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨m, hm, hle⟩ := ih
    refine ⟨max m (δ n), max_lt hm (hδ n), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (hle i hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Any summable sequence in `[0, 1)` is automatically separated uniformly below `1`. -/
theorem summable_uniform_separation_below_one (δ : ℕ → ℝ)
    (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1) (hsum : Summable δ) :
    ∃ η < (1 : ℝ), ∀ i, δ i ≤ η := by
  have hlt : ∀ᶠ i in atTop, δ i < (1 : ℝ) / 2 :=
    (tendsto_order.1 hsum.tendsto_atTop_zero).2 ((1 : ℝ) / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlt
  obtain ⟨m, hm, hle⟩ := exists_upper_lt_one_prefix δ (fun i => (hδ i).2) N
  refine ⟨max m ((1 : ℝ) / 2), max_lt hm (by norm_num), fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · exact (hle i hi).trans (le_max_left _ _)
  · exact (hN i hi).le.trans (le_max_right _ _)

/-- Sharp summability equivalence: under step-ratio equality `stepRatio = 1 - δ i`
with `δ i ∈ [0, 1)`, staying bounded away from `0` across an unbounded panel is
equivalent to `Summable δ`. -/
theorem positive_floor_iff_summable_interventions
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (hstep : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event = 1 - δ i) :
    (∃ L > 0, ∀ n, L ≤ likelihoodRatio design biology (panel.history n) (rival n)) ↔
      Summable δ := by
  constructor
  · rintro ⟨L, hL, hfloor⟩
    exact (positive_floor_implies_summable_and_budget panel design biology δ hδ rival
      (fun i hi => (hstep i hi).le) hL hfloor).1
  · intro hsum
    obtain ⟨η, hη, hle⟩ := summable_uniform_separation_below_one δ hδ hsum
    have hlow := (uniform_separation_exp_lower_bound panel design biology δ hη
      (fun i => ⟨(hδ i).1, hle i⟩) rival hstep).2 hsum
    exact ⟨Real.exp (- ((∑' i, δ i) / (1 - η))), Real.exp_pos _, hlow⟩

/-! ## Part 3: Reserve-and-detectability squeeze via sighting-and-miss balance -/

private theorem chance_univ_eq_measureReal (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Set Ω) :
    chance μ Set.univ e = μ.real e := by
  rw [chance, ProbabilityTheory.cond_univ, measureReal_def]

private theorem measureReal_compl_eq_one_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    {e : Set Ω} (he : MeasurableSet e) :
    μ.real eᶜ = 1 - μ.real e :=
  probReal_compl_eq_one_sub he

/-- Unconditional observation representing the full sample space. -/
def fullSpaceObs : Observation Ω := ⟨Set.univ, MeasurableSet.univ⟩

theorem inducedDetection_fullSpace_underN (G N : Measure Ω)
    [IsProbabilityMeasure G] [IsProbabilityMeasure N] (sighting : Observation Ω) :
    ((inducedDetection G N fullSpaceObs sighting).underN : ℝ) = N.real sighting.event :=
  chance_univ_eq_measureReal N sighting.event

theorem inducedDetection_fullSpace_underG (G N : Measure Ω)
    [IsProbabilityMeasure G] [IsProbabilityMeasure N] (sighting : Observation Ω) :
    ((inducedDetection G N fullSpaceObs sighting).underG : ℝ) = G.real sighting.event :=
  chance_univ_eq_measureReal G sighting.event

theorem inducedDetection_fullSpace_underN_pos (G N : Measure Ω)
    [IsProbabilityMeasure G] [IsProbabilityMeasure N] (sighting : Observation Ω)
    (hpos : 0 < N.real sighting.event) :
    0 < ((inducedDetection G N fullSpaceObs sighting).underN : ℝ) := by
  rwa [inducedDetection_fullSpace_underN]

theorem inducedDetection_fullSpace_underN_lt_one (G N : Measure Ω)
    [IsProbabilityMeasure G] [IsProbabilityMeasure N] (sighting : Observation Ω)
    (hlt : N.real sighting.event < 1) :
    ((inducedDetection G N fullSpaceObs sighting).underN : ℝ) < 1 := by
  rwa [inducedDetection_fullSpace_underN]

theorem inducedDetection_fullSpace_missBF (G N : Measure Ω)
    [IsProbabilityMeasure G] [IsProbabilityMeasure N] (sighting : Observation Ω)
    (hn : ((inducedDetection G N fullSpaceObs sighting).underN : ℝ) < 1)
    (hcompl : 0 < N.real sighting.eventᶜ) :
    (inducedDetection G N fullSpaceObs sighting).noseeumBF hn =
      likelihoodRatio G N sighting.eventᶜ hcompl := by
  rw [DetectionForecast.factor_eq, inducedDetection_fullSpace_underG,
    inducedDetection_fullSpace_underN,
    ← measureReal_compl_eq_one_sub G sighting.measurable,
    ← measureReal_compl_eq_one_sub N sighting.measurable]
  rfl

theorem inducedDetection_fullSpace_sightingBF (G N : Measure Ω)
    [IsProbabilityMeasure G] [IsProbabilityMeasure N] (sighting : Observation Ω)
    (hp : 0 < ((inducedDetection G N fullSpaceObs sighting).underN : ℝ))
    (hpos : 0 < N.real sighting.event) :
    (inducedDetection G N fullSpaceObs sighting).sightingBF hp =
      likelihoodRatio G N sighting.event hpos := by
  rw [DetectionForecast.sighting_eq, inducedDetection_fullSpace_underG,
    inducedDetection_fullSpace_underN]
  rfl

/-- Solving `DetectionForecast.sighting_and_miss_balance` for the sighting Bayes factor
expresses it as an exact affine function of the miss Bayes factor. -/
theorem sightingBF_eq_of_balance (d : DetectionForecast)
    (hp : 0 < (d.underN : ℝ)) (hn : (d.underN : ℝ) < 1) :
    d.sightingBF hp =
      1 + ((1 - (d.underN : ℝ)) / (d.underN : ℝ)) * (1 - d.noseeumBF hn) := by
  have hbal := d.sighting_and_miss_balance hp hn
  have hne : (d.underN : ℝ) ≠ 0 := hp.ne'
  have hlin : (d.underN : ℝ) * d.sightingBF hp =
      (d.underN : ℝ) + (1 - (d.underN : ℝ)) * (1 - d.noseeumBF hn) := by
    calc
      (d.underN : ℝ) * d.sightingBF hp
        = 1 - (1 - (d.underN : ℝ)) * d.noseeumBF hn := by linarith
      _ = (d.underN : ℝ) + (1 - (d.underN : ℝ)) * (1 - d.noseeumBF hn) := by ring
  calc
    d.sightingBF hp
      = ((d.underN : ℝ) * d.sightingBF hp) / (d.underN : ℝ) := by
          rw [mul_div_cancel_left₀ _ hne]
    _ = ((d.underN : ℝ) + (1 - (d.underN : ℝ)) * (1 - d.noseeumBF hn)) / (d.underN : ℝ) := by
          rw [hlin]
    _ = 1 + ((1 - (d.underN : ℝ)) / (d.underN : ℝ)) * (1 - d.noseeumBF hn) := by
          rw [add_div, div_self hne, mul_div_right_comm]

/-- Any miss-likelihood floor `w ≤ d.noseeumBF hn` caps the sighting Bayes factor
at `1 + ((1 - d.underN) / d.underN) * (1 - w)`. -/
theorem sightingBF_le_of_miss_floor (d : DetectionForecast)
    (hp : 0 < (d.underN : ℝ)) (hn : (d.underN : ℝ) < 1)
    {w : ℝ} (hw : w ≤ d.noseeumBF hn) :
    d.sightingBF hp ≤
      1 + ((1 - (d.underN : ℝ)) / (d.underN : ℝ)) * (1 - w) := by
  rw [sightingBF_eq_of_balance d hp hn]
  have hcoeff : 0 ≤ (1 - (d.underN : ℝ)) / (d.underN : ℝ) :=
    div_nonneg (sub_nonneg.mpr hn.le) hp.le
  have hmul : ((1 - (d.underN : ℝ)) / (d.underN : ℝ)) * (1 - d.noseeumBF hn) ≤
      ((1 - (d.underN : ℝ)) / (d.underN : ℝ)) * (1 - w) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoeff
  linarith

/-- Pure `DetectionForecast` limit via `DetectionForecast.sighting_and_miss_balance`:
for any sequence of selective-care detection forecasts with rival sighting rate bounded
below by `q₀ > 0` and strictly below `1`, flooring the miss Bayes factor by `w k → 1`
(while misses remain non-favorable, `noseeumBF ≤ 1`) squeezes the sighting Bayes factor to `1`. -/
theorem abstract_miss_floor_to_one_pushes_sightingBF_to_one
    (d : ℕ → DetectionForecast) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hlowN : ∀ k, q₀ ≤ ((d k).underN : ℝ))
    (hhiN : ∀ k, ((d k).underN : ℝ) < 1)
    (w : ℕ → ℝ) (hw_lim : Tendsto w atTop (nhds 1))
    (hmiss_floor : ∀ k, w k ≤ (d k).noseeumBF (hhiN k))
    (hmiss_le_one : ∀ k, (d k).noseeumBF (hhiN k) ≤ 1) :
    Tendsto (fun k => (d k).sightingBF (hq₀.trans_le (hlowN k))) atTop (nhds 1) := by
  have h1 : Tendsto (fun k => (1 : ℝ) - w k) atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub hw_lim
  have h2 : Tendsto (fun k => ((1 - q₀) / q₀) * (1 - w k)) atTop
      (nhds (((1 - q₀) / q₀) * (1 - 1))) :=
    h1.const_mul ((1 - q₀) / q₀)
  have h3 : Tendsto (fun k => 1 + ((1 - q₀) / q₀) * (1 - w k)) atTop
      (nhds (1 + ((1 - q₀) / q₀) * (1 - 1))) :=
    h2.const_add 1
  have hupper_lim : Tendsto (fun k => 1 + ((1 - q₀) / q₀) * (1 - w k)) atTop (nhds 1) := by
    simpa only [sub_self, mul_zero, add_zero] using h3
  have hge_one : ∀ k, (1 : ℝ) ≤ (d k).sightingBF (hq₀.trans_le (hlowN k)) := by
    intro k
    rw [sightingBF_eq_of_balance (d k) (hq₀.trans_le (hlowN k)) (hhiN k)]
    have hcoeff : 0 ≤ (1 - ((d k).underN : ℝ)) / ((d k).underN : ℝ) :=
      div_nonneg (sub_nonneg.mpr (hhiN k).le) (hq₀.trans_le (hlowN k)).le
    have hsub : 0 ≤ 1 - (d k).noseeumBF (hhiN k) := sub_nonneg.mpr (hmiss_le_one k)
    have hmul : 0 ≤ ((1 - ((d k).underN : ℝ)) / ((d k).underN : ℝ)) *
        (1 - (d k).noseeumBF (hhiN k)) := mul_nonneg hcoeff hsub
    linarith
  have hle_upper : ∀ k,
      (d k).sightingBF (hq₀.trans_le (hlowN k)) ≤ 1 + ((1 - q₀) / q₀) * (1 - w k) := by
    intro k
    have hstep := sightingBF_le_of_miss_floor (d k) (hq₀.trans_le (hlowN k)) (hhiN k)
      (hmiss_floor k)
    have h1w : 0 ≤ 1 - w k := by linarith [hmiss_floor k, hmiss_le_one k]
    have hq_pos : 0 < ((d k).underN : ℝ) := hq₀.trans_le (hlowN k)
    have hcoeff_le : (1 - ((d k).underN : ℝ)) / ((d k).underN : ℝ) ≤ (1 - q₀) / q₀ := by
      have h1' : 1 - ((d k).underN : ℝ) ≤ 1 - q₀ := by linarith [hlowN k]
      have h2' : (1 - ((d k).underN : ℝ)) / ((d k).underN : ℝ) ≤
          (1 - q₀) / ((d k).underN : ℝ) := div_le_div_of_nonneg_right h1' hq_pos.le
      have hq₀_le_one : q₀ ≤ 1 := (hlowN k).trans (hhiN k).le
      have h3' : (1 - q₀) / ((d k).underN : ℝ) ≤ (1 - q₀) / q₀ :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hq₀_le_one) hq₀ (hlowN k)
      exact h2'.trans h3'
    have hmul : ((1 - ((d k).underN : ℝ)) / ((d k).underN : ℝ)) * (1 - w k) ≤
        ((1 - q₀) / q₀) * (1 - w k) :=
      mul_le_mul_of_nonneg_right hcoeff_le h1w
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim hge_one hle_upper

/-- Reserve-weight exponential squeeze on a `PainPanel`: mixing weight `w` of `biology`
with `1 - w` of an interventionist forecast `other` satisfying the `1 - δ i` cap keeps
the joint likelihood ratio between `w` and `w + (1 - w) * exp (- ∑_{i < n} δ i)`, and
forces convergence to `w` whenever `¬ Summable δ`. -/
theorem reserved_vanishing_rate_squeeze
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (w : unitInterval) (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < other.real (panel.history i) →
      stepRatio other biology (panel.history i) (panel.episode i).event ≤ 1 - δ i) :
    (∀ n,
      (w : ℝ) ≤ likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n) ∧
        likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n) ≤
          (w : ℝ) + (1 - (w : ℝ)) * Real.exp (- ∑ i ∈ Finset.range n, δ i)) ∧
    (¬ Summable δ →
      Tendsto (fun n => likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n)) atTop (nhds (w : ℝ))) := by
  constructor
  · intro n
    refine ⟨reserved_weight_floor biology other w (panel.history n) (rival n), ?_⟩
    rw [reserved_weight_ratio biology other w (panel.history n) (rival n)]
    have hexp := vanishing_rate_exp_bound panel other biology δ hδ (rival n) (fun i _ => cap i)
    have hmul := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr w.property.2)
    linarith
  · intro hdiv
    have hzero := divergent_sum_collapses_to_zero panel other biology δ hδ hdiv rival cap
    have hlim := (hzero.const_mul (1 - (w : ℝ))).const_add (w : ℝ)
    simpa only [reserved_weight_ratio, mul_zero, add_zero] using hlim

/-- Positive reserved weight is incompatible with any divergent-sum prevention cap
`1 - δ i` (generalizing `PainPanel.reserve_refutes_uniform_cap`). -/
theorem reserve_refutes_divergent_cap
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (w : unitInterval) (hw : 0 < (w : ℝ))
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1) (hdiv : ¬ Summable δ)
    (rival : ∀ n, 0 < biology.real (panel.history n)) :
    ¬ ∀ i, 0 < (reservedForecast biology other w).real (panel.history i) →
      stepRatio (reservedForecast biology other w) biology (panel.history i)
        (panel.episode i).event ≤ 1 - δ i :=
  fun cap => panel.reserve_blocks_collapse biology other w hw rival
    (divergent_sum_collapses_to_zero panel _ biology δ hδ hdiv rival cap)

/-- Measure-level sighting-and-miss squeeze for a reserved forecast: for any sighting
event with `0 < biology.real sighting.event < 1`, the reserve floor on misses combines
with `DetectionForecast.sighting_and_miss_balance` to trap the sighting Bayes factor
between `w` and `1 + ((1 - q) / q) * (1 - w)`, where `q = biology.real sighting.event`. -/
theorem reserved_sighting_squeeze_from_balance
    (biology other : Measure Ω) [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (w : unitInterval) (sighting : Observation Ω)
    (hpos : 0 < biology.real sighting.event) (hlt : biology.real sighting.event < 1) :
    let d := inducedDetection (reservedForecast biology other w) biology fullSpaceObs sighting
    let hp := inducedDetection_fullSpace_underN_pos
      (reservedForecast biology other w) biology sighting hpos
    let hn := inducedDetection_fullSpace_underN_lt_one
      (reservedForecast biology other w) biology sighting hlt
    (d.underN : ℝ) * d.sightingBF hp + (1 - (d.underN : ℝ)) * d.noseeumBF hn = 1 ∧
      (w : ℝ) ≤ d.noseeumBF hn ∧
      (w : ℝ) ≤ d.sightingBF hp ∧
      d.sightingBF hp ≤
        1 + ((1 - biology.real sighting.event) / biology.real sighting.event) * (1 - (w : ℝ)) := by
  intro d hp hn
  have hcompl : 0 < biology.real sighting.eventᶜ := by
    rw [measureReal_compl_eq_one_sub biology sighting.measurable]
    linarith
  have hmiss_eq : d.noseeumBF hn =
      likelihoodRatio (reservedForecast biology other w) biology sighting.eventᶜ hcompl :=
    inducedDetection_fullSpace_missBF (reservedForecast biology other w) biology sighting hn hcompl
  have hsight_eq : d.sightingBF hp =
      likelihoodRatio (reservedForecast biology other w) biology sighting.event hpos :=
    inducedDetection_fullSpace_sightingBF (reservedForecast biology other w) biology sighting
      hp hpos
  have hmiss_floor : (w : ℝ) ≤ d.noseeumBF hn := by
    rw [hmiss_eq]
    exact reserved_weight_floor biology other w sighting.eventᶜ hcompl
  have hsight_floor : (w : ℝ) ≤ d.sightingBF hp := by
    rw [hsight_eq]
    exact reserved_weight_floor biology other w sighting.event hpos
  have huN : (d.underN : ℝ) = biology.real sighting.event :=
    inducedDetection_fullSpace_underN (reservedForecast biology other w) biology sighting
  have hsight_upper :
      d.sightingBF hp ≤
        1 + ((1 - biology.real sighting.event) / biology.real sighting.event) * (1 - (w : ℝ)) := by
    have h := sightingBF_le_of_miss_floor d hp hn hmiss_floor
    rwa [huN] at h
  exact ⟨d.sighting_and_miss_balance hp hn, hmiss_floor, hsight_floor, hsight_upper⟩

/-- Driving the reserved weight `ws k → 1` pushes the sighting Bayes factor of any
measurable sighting event (with `0 < biology.real sighting.event < 1`) to `1`. -/
theorem reserve_to_one_pushes_sightingBF_to_one
    (biology other : Measure Ω) [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (sighting : Observation Ω)
    (hpos : 0 < biology.real sighting.event) (hlt : biology.real sighting.event < 1)
    (ws : ℕ → unitInterval) (hws : Tendsto (fun k => (ws k : ℝ)) atTop (nhds 1)) :
    Tendsto
      (fun k =>
        (inducedDetection (reservedForecast biology other (ws k)) biology
          fullSpaceObs sighting).sightingBF
          (inducedDetection_fullSpace_underN_pos
            (reservedForecast biology other (ws k)) biology sighting hpos))
      atTop (nhds 1) := by
  let q := biology.real sighting.event
  have h1 : Tendsto (fun k => (1 : ℝ) - (ws k : ℝ)) atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub hws
  have h2 : Tendsto (fun k => ((1 - q) / q) * (1 - (ws k : ℝ))) atTop
      (nhds (((1 - q) / q) * (1 - 1))) :=
    h1.const_mul ((1 - q) / q)
  have h3 : Tendsto (fun k => 1 + ((1 - q) / q) * (1 - (ws k : ℝ))) atTop
      (nhds (1 + ((1 - q) / q) * (1 - 1))) :=
    h2.const_add 1
  have hupper : Tendsto (fun k => 1 + ((1 - q) / q) * (1 - (ws k : ℝ))) atTop (nhds 1) := by
    simpa only [sub_self, mul_zero, add_zero] using h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hws hupper
    (fun k => (reserved_sighting_squeeze_from_balance biology other (ws k) sighting hpos hlt).2.2.1)
    (fun k => (reserved_sighting_squeeze_from_balance biology other (ws k) sighting hpos hlt).2.2.2)

/-- The avoidance sighting event `(panel.history n)ᶜ` that at least one of the first `n`
panel episodes does not occur (the complement of full `n`-episode incidence). -/
def panelPreventionObs (panel : PainPanel Ω Site firstHuman) (n : ℕ) : Observation Ω :=
  ⟨(panel.history n)ᶜ, (measurable_prefixEvent panel.episode n).compl⟩

theorem panelPreventionObs_pos (panel : PainPanel Ω Site firstHuman) (biology : Measure Ω)
    [IsProbabilityMeasure biology] {n : ℕ} (hlt : biology.real (panel.history n) < 1) :
    0 < biology.real (panelPreventionObs panel n).event := by
  change 0 < biology.real (panel.history n)ᶜ
  rw [measureReal_compl_eq_one_sub biology (measurable_prefixEvent panel.episode n)]
  linarith

theorem panelPreventionObs_lt_one (panel : PainPanel Ω Site firstHuman) (biology : Measure Ω)
    [IsProbabilityMeasure biology] {n : ℕ} (hpos : 0 < biology.real (panel.history n)) :
    biology.real (panelPreventionObs panel n).event < 1 := by
  change biology.real (panel.history n)ᶜ < 1
  rw [measureReal_compl_eq_one_sub biology (measurable_prefixEvent panel.episode n)]
  linarith

/-- Specialization to the panel's own avoidance sighting event `(panel.history n)ᶜ`
(at least one of the first `n` episodes does not occur): its miss Bayes factor is
literally the `PainPanel` likelihood ratio, and combining the exponential reserve
squeeze with `DetectionForecast.sighting_and_miss_balance` yields a two-sided
quantitative sandwich on the sighting Bayes factor. -/
theorem panel_prevention_sighting_tradeoff
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (w : unitInterval) (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    {n : ℕ} (hpos_hist : 0 < biology.real (panel.history n))
    (hlt_hist : biology.real (panel.history n) < 1)
    (cap : ∀ i < n, 0 < other.real (panel.history i) →
      stepRatio other biology (panel.history i) (panel.episode i).event ≤ 1 - δ i) :
    let prevObs := panelPreventionObs panel n
    let d := inducedDetection (reservedForecast biology other w) biology fullSpaceObs prevObs
    let hp := inducedDetection_fullSpace_underN_pos
      (reservedForecast biology other w) biology prevObs
      (panelPreventionObs_pos panel biology hlt_hist)
    let hn := inducedDetection_fullSpace_underN_lt_one
      (reservedForecast biology other w) biology prevObs
      (panelPreventionObs_lt_one panel biology hpos_hist)
    d.noseeumBF hn =
        likelihoodRatio (reservedForecast biology other w) biology (panel.history n) hpos_hist ∧
      1 + (biology.real (panel.history n) / (1 - biology.real (panel.history n))) *
          ((1 - (w : ℝ)) * (1 - Real.exp (- ∑ i ∈ Finset.range n, δ i))) ≤
        d.sightingBF hp ∧
      d.sightingBF hp ≤
        1 + (biology.real (panel.history n) / (1 - biology.real (panel.history n))) *
          (1 - (w : ℝ)) := by
  intro prevObs d hp hn
  have hcompl_eq : prevObs.eventᶜ = panel.history n := compl_compl (panel.history n)
  have hcompl_pos : 0 < biology.real prevObs.eventᶜ := by
    rw [hcompl_eq]
    exact hpos_hist
  have hmiss_eq :
      d.noseeumBF hn =
        likelihoodRatio (reservedForecast biology other w) biology (panel.history n) hpos_hist := by
    have h := inducedDetection_fullSpace_missBF
      (reservedForecast biology other w) biology prevObs hn hcompl_pos
    change d.noseeumBF hn = _ at h
    rw [h]
    change (reservedForecast biology other w).real prevObs.eventᶜ / biology.real prevObs.eventᶜ =
      (reservedForecast biology other w).real (panel.history n) / biology.real (panel.history n)
    rw [hcompl_eq]
  have huN : (d.underN : ℝ) = 1 - biology.real (panel.history n) := by
    have h := inducedDetection_fullSpace_underN
      (reservedForecast biology other w) biology prevObs
    change (d.underN : ℝ) = biology.real (panel.history n)ᶜ at h
    rw [h, measureReal_compl_eq_one_sub biology (measurable_prefixEvent panel.episode n)]
  have hcoeff_eq : (1 - (d.underN : ℝ)) / (d.underN : ℝ) =
      biology.real (panel.history n) / (1 - biology.real (panel.history n)) := by
    rw [huN]
    have hsub : 1 - (1 - biology.real (panel.history n)) = biology.real (panel.history n) := by
      ring
    rw [hsub]
  have hbal_eq :
      d.sightingBF hp =
        1 + (biology.real (panel.history n) / (1 - biology.real (panel.history n))) *
          (1 - likelihoodRatio (reservedForecast biology other w) biology
            (panel.history n) hpos_hist) := by
    have h := sightingBF_eq_of_balance d hp hn
    rwa [hcoeff_eq, hmiss_eq] at h
  have hc : 0 ≤ biology.real (panel.history n) / (1 - biology.real (panel.history n)) :=
    div_nonneg hpos_hist.le (sub_pos.mpr hlt_hist).le
  have hlo : (w : ℝ) ≤
      likelihoodRatio (reservedForecast biology other w) biology (panel.history n) hpos_hist :=
    reserved_weight_floor biology other w (panel.history n) hpos_hist
  have hhi :
      likelihoodRatio (reservedForecast biology other w) biology (panel.history n) hpos_hist ≤
        (w : ℝ) + (1 - (w : ℝ)) * Real.exp (- ∑ i ∈ Finset.range n, δ i) := by
    rw [reserved_weight_ratio biology other w (panel.history n) hpos_hist]
    have hexp := vanishing_rate_exp_bound panel other biology δ hδ hpos_hist cap
    have hmul := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr w.property.2)
    linarith
  have hsub_lo :
      (1 - (w : ℝ)) * (1 - Real.exp (- ∑ i ∈ Finset.range n, δ i)) ≤
        1 - likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) hpos_hist := by
    have hring :
        (1 - (w : ℝ)) * (1 - Real.exp (- ∑ i ∈ Finset.range n, δ i)) =
          1 - ((w : ℝ) + (1 - (w : ℝ)) * Real.exp (- ∑ i ∈ Finset.range n, δ i)) := by ring
    linarith
  have hsub_hi :
      1 - likelihoodRatio (reservedForecast biology other w) biology (panel.history n) hpos_hist ≤
        1 - (w : ℝ) := by linarith
  have hmul_lo := mul_le_mul_of_nonneg_left hsub_lo hc
  have hmul_hi := mul_le_mul_of_nonneg_left hsub_hi hc
  exact ⟨hmiss_eq, by linarith, by linarith⟩

/-- Unified reserve-and-detectability squeeze: for `reservedForecast biology other w`
with `0 < (w : ℝ) < 1` where `other` satisfies the `1 - δ i` cap,
1. the joint panel ratio is squeezed between `w` and
   `w + (1 - w) * Real.exp (- ∑ i ∈ Finset.range n, δ i)` (with strictly positive gap
   `(1 - w) * Real.exp (- ∑ i ∈ Finset.range n, δ i) > 0`),
2. positive reserve weight blocks collapse to `0`, while `¬ Summable δ` drives the joint
   panel ratio to the exact floor `w`,
3. for any selective-care sighting event with `0 < biology.real sighting.event < 1`,
   `DetectionForecast.sighting_and_miss_balance` bounds the sighting Bayes factor between
   `w` and `1 + ((1 - q) / q) * (1 - w)`, and
4. driving the reserve weight `ws k → 1` pushes the sighting Bayes factor to `1`. -/
theorem reserve_exp_squeeze_and_detectability_tradeoff
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (w : unitInterval) (hw0 : 0 < (w : ℝ)) (hw1 : (w : ℝ) < 1)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < other.real (panel.history i) →
      stepRatio other biology (panel.history i) (panel.episode i).event ≤ 1 - δ i)
    (sighting : Observation Ω)
    (hpos : 0 < biology.real sighting.event) (hlt : biology.real sighting.event < 1) :
    let d := inducedDetection (reservedForecast biology other w) biology fullSpaceObs sighting
    let hp := inducedDetection_fullSpace_underN_pos
      (reservedForecast biology other w) biology sighting hpos
    let hn := inducedDetection_fullSpace_underN_lt_one
      (reservedForecast biology other w) biology sighting hlt
    (∀ n,
      (w : ℝ) ≤ likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n) ∧
        likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n) ≤
          (w : ℝ) + (1 - (w : ℝ)) * Real.exp (- ∑ i ∈ Finset.range n, δ i) ∧
        (w : ℝ) < (w : ℝ) + (1 - (w : ℝ)) * Real.exp (- ∑ i ∈ Finset.range n, δ i)) ∧
    (¬ Tendsto (fun n => likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n)) atTop (nhds 0)) ∧
    (¬ Summable δ →
      Tendsto (fun n => likelihoodRatio (reservedForecast biology other w) biology
          (panel.history n) (rival n)) atTop (nhds (w : ℝ))) ∧
    ((d.underN : ℝ) * d.sightingBF hp + (1 - (d.underN : ℝ)) * d.noseeumBF hn = 1 ∧
      (w : ℝ) ≤ d.noseeumBF hn ∧
      (w : ℝ) ≤ d.sightingBF hp ∧
      d.sightingBF hp ≤
        1 + ((1 - biology.real sighting.event) / biology.real sighting.event) * (1 - (w : ℝ))) ∧
    (∀ ws : ℕ → unitInterval, Tendsto (fun k => (ws k : ℝ)) atTop (nhds 1) →
      Tendsto
        (fun k =>
          (inducedDetection (reservedForecast biology other (ws k)) biology
            fullSpaceObs sighting).sightingBF
            (inducedDetection_fullSpace_underN_pos
              (reservedForecast biology other (ws k)) biology sighting hpos))
        atTop (nhds 1)) := by
  intro d hp hn
  obtain ⟨hpanel, hlim⟩ :=
    reserved_vanishing_rate_squeeze panel biology other w δ hδ rival cap
  refine ⟨fun n => ⟨(hpanel n).1, (hpanel n).2, by
      have hgap : 0 < (1 - (w : ℝ)) * Real.exp (- ∑ i ∈ Finset.range n, δ i) :=
        mul_pos (sub_pos.mpr hw1) (Real.exp_pos _)
      linarith⟩,
    panel.reserve_blocks_collapse biology other w hw0 rival,
    hlim,
    reserved_sighting_squeeze_from_balance biology other w sighting hpos hlt,
    fun ws hws => reserve_to_one_pushes_sightingBF_to_one biology other sighting hpos hlt ws hws⟩

end

end DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
