import DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import Mathlib.Probability.Distributions.Binomial
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Sensitivity, label changes and horizon regret

The diagnostic bounds concern population rates conditional on the behavioral stratum.
The sampling statements use binomial counts within each stratum. The triage analysis
holds cell membership fixed when a label changes.
-/

namespace DDF.FrontierDiscovery.UncertaintyRobustClinicalAndLearningBounds

open BodienCovertConsciousnessDiagnosticBounds
open Finset Polynomial

set_option maxRecDepth 8000

/-- Exact probability of at most `k` successes in `n` Bernoulli trials. -/
def binomCDF {R : Type*} [CommRing R] (n k : ℕ) (p : R) : R :=
  ∑ j ∈ range (k + 1), (n.choose j : R) * p ^ j * (1 - p) ^ (n - j)

private noncomputable def cumulativePolynomial (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k + 1), bernsteinPolynomial ℝ n j

private theorem cumulative_eval (n k : ℕ) (p : ℝ) :
    (cumulativePolynomial n k).eval p = binomCDF n k p := by
  simp [cumulativePolynomial, binomCDF, eval_finsetSum, bernsteinPolynomial]

private theorem cumulative_derivative (n k : ℕ) :
    (cumulativePolynomial n k).derivative =
      -(n : ℝ[X]) * bernsteinPolynomial ℝ (n - 1) k := by
  induction k with
  | zero => simp [cumulativePolynomial, bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    have h : cumulativePolynomial n (k + 1) =
        cumulativePolynomial n k + bernsteinPolynomial ℝ n (k + 1) := sum_range_succ ..
    rw [h, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

/-- The derivative telescopes to a single nonpositive Bernstein term. -/
theorem binomCDF_antitone (n k : ℕ) : AntitoneOn (binomCDF n k) (Set.Icc (0 : ℝ) 1) := by
  change AntitoneOn (fun p => binomCDF n k p) _
  simp_rw [← cumulative_eval]
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (cumulativePolynomial n k).continuous.continuousOn
    (cumulativePolynomial n k).differentiable.differentiableOn
  intro x hx
  have hx' := interior_subset hx
  have h₀ : 0 ≤ x := hx'.1
  have h₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx'.2
  rw [((cumulativePolynomial n k).hasDerivAt x).deriv, cumulative_derivative]
  simp only [bernsteinPolynomial, eval_mul, eval_neg, eval_natCast, eval_pow, eval_X,
    eval_sub, eval_one]
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
  positivity

private theorem cast_CDF (n k : ℕ) (p : ℚ) :
    ((binomCDF n k p : ℚ) : ℝ) = binomCDF n k (p : ℝ) := by
  simp [binomCDF]

/-- Scaled natural-number binomial cumulative step returning
`(n.choose j, a ^ j, ∑ i ≤ j, n.choose i * a ^ i * (b - a) ^ (n - i))`
in a single `O(j)` linear pass for fast exact kernel arithmetic. -/
private def binomCDFScaledStep (n a b : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, (b - a) ^ n)
  | j + 1 =>
      let (c, pa, acc) := binomCDFScaledStep n a b j
      let c' := c * (n - j) / (j + 1)
      let pa' := pa * a
      (c', pa', acc + c' * pa' * (b - a) ^ (n - (j + 1)))

private theorem binomCDFScaledStep_spec (n a b j : ℕ) :
    binomCDFScaledStep n a b j =
      (n.choose j, a ^ j, ∑ i ∈ range (j + 1), n.choose i * a ^ i * (b - a) ^ (n - i)) := by
  induction j with
  | zero =>
    simp [binomCDFScaledStep]
  | succ j ih =>
    simp only [binomCDFScaledStep, ih, Finset.sum_range_succ]
    have hc : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    have hpow : a ^ j * a = a ^ (j + 1) := by rw [pow_succ]
    rw [hc, hpow]

private theorem binomCDF_rat_eq_scaledStep (n k a b : ℕ) (hkn : k ≤ n) (hab : a ≤ b)
    (hb : 0 < b) :
    binomCDF n k ((a : ℚ) / b) = ((binomCDFScaledStep n a b k).2.2 : ℚ) / (b : ℚ) ^ n := by
  rw [binomCDFScaledStep_spec]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hbne : (b : ℚ) ≠ 0 := hb'.ne'
  have hsub : (1 : ℚ) - (a : ℚ) / b = ((b - a : ℕ) : ℚ) / b := by
    rw [Nat.cast_sub hab]
    field_simp [hbne]
  unfold binomCDF
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkn
  rw [hsub, div_pow, div_pow]
  have hpow : (b : ℚ) ^ j * (b : ℚ) ^ (n - j) = (b : ℚ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  push_cast
  rw [← hpow]
  ring

private theorem binomCDF_rat_lt_of_nat {n k a b c d : ℕ}
    (hkn : k ≤ n) (hab : a ≤ b) (hb : 0 < b) (hd : 0 < d)
    (h : d * (binomCDFScaledStep n a b k).2.2 < c * b ^ n) :
    binomCDF n k ((a : ℚ) / b) < (c : ℚ) / d := by
  rw [binomCDF_rat_eq_scaledStep n k a b hkn hab hb]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ (pow_pos hb' n) hd']
  have hq : ((d * (binomCDFScaledStep n a b k).2.2 : ℕ) : ℚ) < ((c * b ^ n : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  linarith

private theorem binomCDF_rat_gt_of_nat {n k a b c d : ℕ}
    (hkn : k ≤ n) (hab : a ≤ b) (hb : 0 < b) (hd : 0 < d)
    (h : c * b ^ n < d * (binomCDFScaledStep n a b k).2.2) :
    (c : ℚ) / d < binomCDF n k ((a : ℚ) / b) := by
  rw [binomCDF_rat_eq_scaledStep n k a b hkn hab hb]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hd' (pow_pos hb' n)]
  have hq : ((c * b ^ n : ℕ) : ℚ) < ((d * (binomCDFScaledStep n a b k).2.2 : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  linarith

private theorem one_sub_binomCDF_rat_lt_of_nat {n k a b c d : ℕ}
    (hkn : k ≤ n) (hab : a ≤ b) (hb : 0 < b) (hcd : c ≤ d) (hd : 0 < d)
    (h : (d - c) * b ^ n < d * (binomCDFScaledStep n a b k).2.2) :
    1 - binomCDF n k ((a : ℚ) / b) < (c : ℚ) / d := by
  rw [binomCDF_rat_eq_scaledStep n k a b hkn hab hb]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hfrac :
      ((d - c : ℕ) : ℚ) / d < ((binomCDFScaledStep n a b k).2.2 : ℚ) / (b : ℚ) ^ n := by
    rw [div_lt_div_iff₀ hd' (pow_pos hb' n)]
    have hq :
        (((d - c) * b ^ n : ℕ) : ℚ) < ((d * (binomCDFScaledStep n a b k).2.2 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  have hsub : ((d - c : ℕ) : ℚ) / d = 1 - (c : ℚ) / d := by
    rw [Nat.cast_sub hcd]
    field_simp [hd'.ne']
  rw [hsub] at hfrac
  linarith

private theorem one_sub_binomCDF_rat_gt_of_nat {n k a b c d : ℕ}
    (hkn : k ≤ n) (hab : a ≤ b) (hb : 0 < b) (hcd : c ≤ d) (hd : 0 < d)
    (h : d * (binomCDFScaledStep n a b k).2.2 < (d - c) * b ^ n) :
    (c : ℚ) / d < 1 - binomCDF n k ((a : ℚ) / b) := by
  rw [binomCDF_rat_eq_scaledStep n k a b hkn hab hb]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hfrac :
      ((binomCDFScaledStep n a b k).2.2 : ℚ) / (b : ℚ) ^ n < ((d - c : ℕ) : ℚ) / d := by
    rw [div_lt_div_iff₀ (pow_pos hb' n) hd']
    have hq :
        ((d * (binomCDFScaledStep n a b k).2.2 : ℕ) : ℚ) < (((d - c) * b ^ n : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  have hsub : ((d - c : ℕ) : ℚ) / d = 1 - (c : ℚ) / d := by
    rw [Nat.cast_sub hcd]
    field_simp [hd'.ne']
  rw [hsub] at hfrac
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem sample_endpoints :
    1 - binomCDF 241 59 (19 / 100 : ℚ) < 1 / 40 ∧
    binomCDF 112 43 (49 / 100 : ℚ) < 1 / 40 := by
  unfold binomCDF
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

/-- The two rejection events are at least 60 positives and at most 43 positives,
respectively. Each has size below 1/40 throughout its composite null. -/
theorem bodien_binomial_tests :
    (∀ p ∈ Set.Icc (0 : ℝ) (19 / 100), 1 - binomCDF 241 59 p < 1 / 40) ∧
    (∀ s ∈ Set.Icc (49 / 100 : ℝ) 1, binomCDF 112 43 s < 1 / 40) := by
  obtain ⟨h₁, h₂⟩ := sample_endpoints
  have h₃ : 1 - binomCDF 241 59 (19 / 100 : ℝ) < 1 / 40 := by
    simpa only [Rat.cast_sub, Rat.cast_one, cast_CDF, Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).2 h₁)
  have h₄ : binomCDF 112 43 (49 / 100 : ℝ) < 1 / 40 := by
    simpa only [Rat.cast_one, cast_CDF, Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).2 h₂)
  constructor
  · intro p hp
    have h := binomCDF_antitone 241 59
      (show p ∈ Set.Icc 0 1 from ⟨hp.1, hp.2.trans (by norm_num)⟩)
      (show (19 / 100 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) hp.2
    linarith
  · intro s hs
    exact (binomCDF_antitone 112 43 (show (49 / 100 : ℝ) ∈ Set.Icc 0 1 by
      constructor <;> norm_num) ⟨le_trans (by norm_num) hs.1, hs.2⟩ hs.1).trans_lt h₄

/-- The sensitivity cap can reach one. At that endpoint the posterior floor is zero. -/
theorem capped_channel_floors {p q s f κ sN : ℝ} (hq : 0 ≤ q)
    (hp : p = observedPositivity q s f) (hp₁ : p < 1) (hf : f < κ * sN)
    (hs : s ≤ κ * sN) (hc : κ * sN ≤ 1) :
    prevalenceLowerBound p (κ * sN) f ≤ q ∧
    doubleNegativeLowerBound p (κ * sN) f ≤ doubleNegativePosterior q s p := by
  unfold observedPositivity at hp
  have h : (p - f) / (κ * sN - f) ≤ q := by
    apply (div_le_iff₀ (sub_pos.mpr hf)).2
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hs)]
  refine ⟨h, ?_⟩
  unfold doubleNegativeLowerBound doubleNegativePosterior
  rw [← div_div, div_le_div_iff_of_pos_right (sub_pos.mpr hp₁), mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) hq)

theorem capped_channel_attainment {p f cap : ℝ} (hf : f < cap) (hfp : f ≤ p)
    (hp : p ≤ cap) :
    let q := prevalenceLowerBound p cap f
    q ∈ Set.Icc 0 1 ∧ observedPositivity q cap f = p ∧
      doubleNegativePosterior q cap p = doubleNegativeLowerBound p cap f := by
  dsimp [prevalenceLowerBound, observedPositivity, doubleNegativePosterior, doubleNegativeLowerBound]
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hfp) (sub_nonneg.mpr hf.le),
    (div_le_one (sub_pos.mpr hf)).2 (by linarith)⟩, ?_, ?_⟩
  · field_simp [sub_ne_zero.mpr hf.ne']
    ring
  · rw [← div_div]
    ring

theorem bodien_point_cutoff {κ : ℝ} (hκ : 0 < κ) :
    1 / 2 < doubleNegativeLowerBound (60 / 241) (κ * (43 / 112)) 0 ↔
      κ < 1920 / 1849 := by
  unfold doubleNegativeLowerBound
  simp only [sub_zero]
  rw [lt_div_iff₀ (mul_pos (mul_pos hκ (by norm_num)) (by norm_num))]
  constructor <;> intro h <;> linarith

/-- On the feasible calibration range, the strict posterior guarantee holds
for every compatible latent channel exactly below the critical ratio. -/
theorem bodien_uniform_cutoff {κ : ℝ} (hκ : 0 < κ)
    (hlo : 60/241 ≤ κ*(43/112)) (hhi : κ*(43/112) ≤ 1) :
    (∀ q s : ℝ, q ∈ Set.Icc 0 1 → s ∈ Set.Icc 0 (κ*(43/112)) →
      observedPositivity q s 0 = 60/241 → 1/2 < doubleNegativePosterior q s (60/241)) ↔
      κ < 1920/1849 := by
  have hc : 0 < κ*(43/112) := mul_pos hκ (by norm_num)
  constructor
  · intro h
    obtain ⟨hq, he, hr⟩ := capped_channel_attainment (f := 0) hc (by norm_num) hlo
    apply (bodien_point_cutoff hκ).mp
    rw [← hr]
    exact h _ _ hq ⟨hc.le, le_rfl⟩ he
  · intro h q s hq hs he
    exact ((bodien_point_cutoff hκ).mpr h).trans_le
      (capped_channel_floors (κ := κ) (sN := 43/112) hq.1 he.symm
        (by norm_num) hc hs.2 hhi).2

theorem bodien_boundary_witness :
    (1920/1849 : ℚ) * (43/112) = 120/301 ∧
    observedPositivity (301/482) (120/301) 0 = 60/241 ∧
    doubleNegativePosterior (301/482) (120/301) (60/241) = 1/2 := by
  norm_num [observedPositivity, doubleNegativePosterior]

/-- Propagate the simultaneous one-sided limits at zero false-positive rate
(`f_N = 0` specialization; see `bodien_confidence_floor_with_fpr` for arbitrary `0 ≤ f_N`). -/
theorem bodien_confidence_floor {p q s sN κ : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q)
    (hp : 19 / 100 ≤ p) (hsN : sN ≤ 49 / 100) (hs : s ≤ κ * sN)
    (he : p = observedPositivity q s 0) : 19 / (49 * κ) ≤ q := by
  simp only [observedPositivity, mul_zero, add_zero] at he
  apply (div_le_iff₀ (by positivity)).2
  have h := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hsN hκ.le)) hq
  linarith

theorem bodien_zero_fpr {p q s κ sN : ℝ} (hq : 0 ≤ q) (hκ : 0 < κ) (hN : 0 < sN)
    (hs : s ≤ κ * sN) (hp : p = observedPositivity q s 0) :
    p / (κ * sN) ≤ q := by
  apply (div_le_iff₀ (mul_pos hκ hN)).2
  simpa [hp, observedPositivity] using mul_le_mul_of_nonneg_left hs hq

/-- General Rogan-Gladen de-attenuation with explicit false-positive rate `0 ≤ f_N`:
for any prevalence `π ≥ 0`, sensitivity bound `s_CMD ≤ κ * s_N`, and observed
positivity `p_obs = π * s_CMD + (1 - π) * f_N` with `0 ≤ f_N ≤ p_obs < 1` and
`f_N < κ * s_N ≤ 1`:
1. `0 ≤ (p_obs - f_N) / (κ * s_N - f_N) ≤ π` (exact prevalence lower bound),
2. `((p_obs - f_N) * (1 - κ * s_N)) / ((κ * s_N - f_N) * (1 - p_obs)) ≤ doubleNegativePosterior π s_CMD p_obs`
   (exact double-negative residual consciousness posterior lower bound),
3. setting `f_N = 0` recovers `p_obs / (κ * s_N)` and
   `(p_obs * (1 - κ * s_N)) / ((κ * s_N) * (1 - p_obs))` identically. -/
theorem bodien_deattenuation_with_fpr {p_obs π s_CMD f_N κ s_N : ℝ}
    (hπ : 0 ≤ π) (_hf0 : 0 ≤ f_N) (hfp : f_N ≤ p_obs) (hp1 : p_obs < 1)
    (hfcap : f_N < κ * s_N) (hcap1 : κ * s_N ≤ 1) (hs : s_CMD ≤ κ * s_N)
    (he : p_obs = observedPositivity π s_CMD f_N) :
    0 ≤ (p_obs - f_N) / (κ * s_N - f_N) ∧
    (p_obs - f_N) / (κ * s_N - f_N) ≤ π ∧
    ((p_obs - f_N) * (1 - κ * s_N)) / ((κ * s_N - f_N) * (1 - p_obs)) ≤
      doubleNegativePosterior π s_CMD p_obs ∧
    prevalenceLowerBound p_obs (κ * s_N) 0 = p_obs / (κ * s_N) ∧
    doubleNegativeLowerBound p_obs (κ * s_N) 0 =
      (p_obs * (1 - κ * s_N)) / ((κ * s_N) * (1 - p_obs)) := by
  have hfloors := capped_channel_floors hπ he hp1 hfcap hs hcap1
  have hnonneg : 0 ≤ (p_obs - f_N) / (κ * s_N - f_N) :=
    div_nonneg (sub_nonneg.mpr hfp) (sub_pos.mpr hfcap).le
  exact ⟨hnonneg, hfloors.1, hfloors.2,
    by simp [prevalenceLowerBound],
    by simp [doubleNegativeLowerBound]⟩

/-- Confidence-rectangle Rogan-Gladen prevalence and double-negative posterior
floors with explicit false-positive rate `0 ≤ f_N`:
propagates any confidence rectangle `p_lo ≤ p_obs < 1` and `s_N ≤ s_hi` (with
`0 < κ`, `0 ≤ f_N ≤ p_lo`, and `f_N < κ * s_hi ≤ 1`) to:
1. `(p_lo - f_N) / (κ * s_hi - f_N) ≤ π`,
2. `((p_lo - f_N) * (1 - κ * s_hi)) / ((κ * s_hi - f_N) * (1 - p_lo)) ≤ doubleNegativePosterior π s_CMD p_obs`,
3. exact recovery of `p_lo / (κ * s_hi)` and `(p_lo * (1 - κ * s_hi)) / ((κ * s_hi) * (1 - p_lo))`
   at `f_N = 0`,
4. monotone tightening to any worst-case upper bound `f_N ≤ f_hi` (`f_hi ≤ p_lo`,
   `f_hi < κ * s_hi`, when `π ≤ 1`). -/
theorem bodien_confidence_floor_with_fpr {p_lo p_obs π s_CMD f_N s_N s_hi κ : ℝ}
    (hκ : 0 < κ) (hπ : 0 ≤ π) (hf0 : 0 ≤ f_N) (hfp_lo : f_N ≤ p_lo)
    (hp_lo : p_lo ≤ p_obs) (hp1 : p_obs < 1) (hsN : s_N ≤ s_hi)
    (hfcap : f_N < κ * s_hi) (hcap1 : κ * s_hi ≤ 1) (hs : s_CMD ≤ κ * s_N)
    (he : p_obs = observedPositivity π s_CMD f_N) :
    (p_lo - f_N) / (κ * s_hi - f_N) ≤ π ∧
    ((p_lo - f_N) * (1 - κ * s_hi)) / ((κ * s_hi - f_N) * (1 - p_lo)) ≤
      doubleNegativePosterior π s_CMD p_obs ∧
    prevalenceLowerBound p_lo (κ * s_hi) 0 = p_lo / (κ * s_hi) ∧
    doubleNegativeLowerBound p_lo (κ * s_hi) 0 =
      (p_lo * (1 - κ * s_hi)) / ((κ * s_hi) * (1 - p_lo)) ∧
    (∀ f_hi : ℝ, π ≤ 1 → f_N ≤ f_hi → f_hi ≤ p_lo → f_hi < κ * s_hi →
      (p_lo - f_hi) / (κ * s_hi - f_hi) ≤ π ∧
      ((p_lo - f_hi) * (1 - κ * s_hi)) / ((κ * s_hi - f_hi) * (1 - p_lo)) ≤
        doubleNegativePosterior π s_CMD p_obs) := by
  have hs_hi : s_CMD ≤ κ * s_hi := hs.trans (mul_le_mul_of_nonneg_left hsN hκ.le)
  have hdeatt := bodien_deattenuation_with_fpr hπ hf0 (hfp_lo.trans hp_lo) hp1 hfcap hcap1 hs_hi he
  have hden : 0 < κ * s_hi - f_N := sub_pos.mpr hfcap
  have hq_lo : (p_lo - f_N) / (κ * s_hi - f_N) ≤ π :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hp_lo f_N) hden.le).trans hdeatt.2.1
  have hp_lo1 : 0 < 1 - p_lo := by linarith
  have hp_obs1 : 0 < 1 - p_obs := sub_pos.mpr hp1
  have hr_mono :
      ((p_lo - f_N) * (1 - κ * s_hi)) / ((κ * s_hi - f_N) * (1 - p_lo)) ≤
        ((p_obs - f_N) * (1 - κ * s_hi)) / ((κ * s_hi - f_N) * (1 - p_obs)) := by
    rw [div_le_div_iff₀ (mul_pos hden hp_lo1) (mul_pos hden hp_obs1)]
    have h1f : 0 < 1 - f_N := by linarith
    have h1cap : 0 ≤ 1 - κ * s_hi := sub_nonneg.mpr hcap1
    have hcore : (p_lo - f_N) * (1 - p_obs) ≤ (p_obs - f_N) * (1 - p_lo) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp_lo) h1f.le]
    have hscale : 0 ≤ (κ * s_hi - f_N) * (1 - κ * s_hi) := mul_nonneg hden.le h1cap
    nlinarith
  have hr_lo :
      ((p_lo - f_N) * (1 - κ * s_hi)) / ((κ * s_hi - f_N) * (1 - p_lo)) ≤
        doubleNegativePosterior π s_CMD p_obs :=
    hr_mono.trans hdeatt.2.2.1
  refine ⟨hq_lo, hr_lo, by simp [prevalenceLowerBound], by simp [doubleNegativeLowerBound], ?_⟩
  intro f_hi hπ1 hf_le hfhi_p hfhi_cap
  have hp_obs_le_cap : p_obs ≤ κ * s_hi := by
    rw [he]
    unfold observedPositivity
    nlinarith
  have hp_lo_le_cap : p_lo ≤ κ * s_hi := hp_lo.trans hp_obs_le_cap
  have hden_hi : 0 < κ * s_hi - f_hi := sub_pos.mpr hfhi_cap
  have hq_anti : (p_lo - f_hi) / (κ * s_hi - f_hi) ≤ (p_lo - f_N) / (κ * s_hi - f_N) := by
    rw [div_le_div_iff₀ hden_hi hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf_le) (sub_nonneg.mpr hp_lo_le_cap)]
  refine ⟨hq_anti.trans hq_lo, ?_⟩
  have hr_anti :
      ((p_lo - f_hi) * (1 - κ * s_hi)) / ((κ * s_hi - f_hi) * (1 - p_lo)) ≤
        ((p_lo - f_N) * (1 - κ * s_hi)) / ((κ * s_hi - f_N) * (1 - p_lo)) := by
    have hrew : ∀ f : ℝ,
        ((p_lo - f) * (1 - κ * s_hi)) / ((κ * s_hi - f) * (1 - p_lo)) =
          ((p_lo - f) / (κ * s_hi - f)) * ((1 - κ * s_hi) / (1 - p_lo)) := by
      intro f
      exact mul_div_mul_comm (p_lo - f) (1 - κ * s_hi) (κ * s_hi - f) (1 - p_lo)
    rw [hrew f_hi, hrew f_N]
    exact mul_le_mul_of_nonneg_right hq_anti (div_nonneg (sub_nonneg.mpr hcap1) hp_lo1.le)
  exact hr_anti.trans hr_lo

open MeasureTheory ProbabilityTheory

theorem binomial_measure_cdf (n k : ℕ) (p : unitInterval) :
    (binomial n p).real {j | j ≤ k} = binomCDF n k (p : ℝ) := by
  have he : {j : ℕ | j ≤ k} = (range (k+1) : Set ℕ) := by
    ext j
    simp
  rw [he, ← sum_measureReal_singleton]
  simp only [binomial_real_singleton, binomCDF]

/-- Report the rectangle only when both count thresholds hold, and the whole
parameter square otherwise. The bound is unconditional over repeated samples.
The two marginal binomial laws suffice for this intersection test. -/
theorem bodien_rectangle_coverage (P : Measure (ℕ × ℕ)) [IsProbabilityMeasure P]
    (p s : unitInterval) (hX : HasLaw Prod.fst (binomial 241 p) P)
    (hY : HasLaw Prod.snd (binomial 112 s) P) :
    39/40 ≤ P.real {c | (60 ≤ c.1 ∧ c.2 ≤ 43) → 19/100 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 49/100} := by
  let E : Set (ℕ × ℕ) := {c | 60 ≤ c.1 ∧ c.2 ≤ 43}
  by_cases hgood : 19/100 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 49/100
  · norm_num [hgood]
  have he : {c : ℕ × ℕ | (60 ≤ c.1 ∧ c.2 ≤ 43) → 19/100 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 49/100}
      = Eᶜ := by ext c; simp [E, hgood]
  rw [he, measureReal_compl (.of_discrete : MeasurableSet E), probReal_univ]
  have hb : P.real E < 1/40 := by
    by_cases hp : (p : ℝ) < 19/100
    · have hm : P.real E ≤ P.real {c | 60 ≤ c.1} :=
        measureReal_mono (fun _ hc => hc.1)
      rw [hX.measureReal_eq (p := fun j => 60 ≤ j) .of_discrete] at hm
      have hc : {j : ℕ | 60 ≤ j} = {j : ℕ | j ≤ 59}ᶜ := by
        ext j; change 60 ≤ j ↔ ¬ j ≤ 59; omega
      rw [hc, measureReal_compl .of_discrete, probReal_univ, binomial_measure_cdf] at hm
      exact hm.trans_lt (bodien_binomial_tests.1 p ⟨p.2.1, hp.le⟩)
    · have hs : 49/100 < (s : ℝ) := lt_of_not_ge (fun h => hgood ⟨le_of_not_gt hp, h⟩)
      have hm : P.real E ≤ P.real {c | c.2 ≤ 43} :=
        measureReal_mono (fun _ hc => hc.2)
      rw [hY.measureReal_eq (p := fun j => j ≤ 43) .of_discrete, binomial_measure_cdf] at hm
      exact hm.trans_lt (bodien_binomial_tests.2 s ⟨hs.le, s.2.2⟩)
  linarith

/-- At the reference sensitivity ratio (`κ = 1`) and zero false-positive rate (`f_N = 0`),
the baseline confidence rectangle gives both a prevalence floor and a conditional posterior
floor (see `bodien_confidence_floor_with_fpr` and `bodien_iut_sharpened_floors` for `0 ≤ f_N`
and sharpened one-sided `α = 1 / 40` IUT limits). -/
theorem bodien_confidence_posterior {p q s sN : ℝ} (hq : 0 ≤ q)
    (hp : 19/100 ≤ p) (hp₁ : p < 1) (hsN : sN ≤ 49/100) (hs : s ≤ sN)
    (he : p = observedPositivity q s 0) :
    19/49 ≤ q ∧ 323/1323 ≤ doubleNegativePosterior q s p := by
  have hq' := bodien_confidence_floor (κ := 1) (by norm_num) hq hp hsN (by simpa using hs) he
  rw [mul_one] at hq'
  refine ⟨hq', (le_div_iff₀ (sub_pos.mpr hp₁)).2 ?_⟩
  have hprod := mul_le_mul_of_nonneg_left (sub_le_sub_left (hs.trans hsN) 1) hq
  linarith

private theorem sample_endpoints_sharpened :
    1 - binomCDF 241 59 (195688 / 1000000 : ℚ) < 1 / 40 ∧
    (1 / 40 : ℚ) < 1 - binomCDF 241 59 (195689 / 1000000 : ℚ) ∧
    binomCDF 112 43 (480561 / 1000000 : ℚ) < 1 / 40 ∧
    (1 / 40 : ℚ) < binomCDF 112 43 (480560 / 1000000 : ℚ) := by
  have hp_eq : (195688 / 1000000 : ℚ) = (24461 : ℚ) / 125000 := by norm_num
  have hs_eq : (480560 / 1000000 : ℚ) = (6007 : ℚ) / 12500 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp_eq]
    exact one_sub_binomCDF_rat_lt_of_nat (n := 241) (k := 59) (a := 24461) (b := 125000)
      (c := 1) (d := 40) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
  · exact one_sub_binomCDF_rat_gt_of_nat (n := 241) (k := 59) (a := 195689) (b := 1000000)
      (c := 1) (d := 40) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
  · exact binomCDF_rat_lt_of_nat (n := 112) (k := 43) (a := 480561) (b := 1000000)
      (c := 1) (d := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · rw [hs_eq]
    exact binomCDF_rat_gt_of_nat (n := 112) (k := 43) (a := 6007) (b := 12500)
      (c := 1) (d := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- Sharpened exact one-sided `α = 1 / 40` binomial tests pinned to `10^-6` precision:
`p_lo = 195688 / 1000000` (`60 / 241`) and `s_hi = 480561 / 1000000` (`43 / 112`),
together with exact sharpness witnesses showing that shifting either endpoint by
`1 / 1000000` exceeds `1 / 40`. -/
theorem bodien_iut_sharpened_binomial_tests :
    (∀ p ∈ Set.Icc (0 : ℝ) (195688 / 1000000), 1 - binomCDF 241 59 p < 1 / 40) ∧
    (∀ s ∈ Set.Icc (480561 / 1000000 : ℝ) 1, binomCDF 112 43 s < 1 / 40) ∧
    (1 / 40 : ℝ) < 1 - binomCDF 241 59 (195689 / 1000000) ∧
    (1 / 40 : ℝ) < binomCDF 112 43 (480560 / 1000000) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := sample_endpoints_sharpened
  have h₁' : 1 - binomCDF 241 59 (195688 / 1000000 : ℝ) < 1 / 40 := by
    simpa only [Rat.cast_sub, Rat.cast_one, cast_CDF, Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).2 h₁)
  have h₂' : (1 / 40 : ℝ) < 1 - binomCDF 241 59 (195689 / 1000000 : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_one, cast_CDF, Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).2 h₂)
  have h₃' : binomCDF 112 43 (480561 / 1000000 : ℝ) < 1 / 40 := by
    simpa only [Rat.cast_one, cast_CDF, Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).2 h₃)
  have h₄' : (1 / 40 : ℝ) < binomCDF 112 43 (480560 / 1000000 : ℝ) := by
    simpa only [Rat.cast_one, cast_CDF, Rat.cast_div, Rat.cast_ofNat] using
      ((Rat.cast_lt (K := ℝ)).2 h₄)
  refine ⟨?_, ?_, h₂', h₄'⟩
  · intro p hp
    have h := binomCDF_antitone 241 59
      (show p ∈ Set.Icc 0 1 from ⟨hp.1, hp.2.trans (by norm_num)⟩)
      (show (195688 / 1000000 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) hp.2
    linarith
  · intro s hs
    exact (binomCDF_antitone 112 43 (show (480561 / 1000000 : ℝ) ∈ Set.Icc 0 1 by
      constructor <;> norm_num) ⟨le_trans (by norm_num) hs.1, hs.2⟩ hs.1).trans_lt h₃'

/-- Sharpened unconditional `39 / 40` fixed-trigger IUT confidence rectangle on
Bodien et al. (2024) (`60 / 241` and `43 / 112`) with no Bonferroni halving,
tightening `[19 / 100, 1] x [0, 49 / 100]` to
`[195688 / 1000000, 1] x [0, 480561 / 1000000]`. -/
theorem bodien_iut_sharpened_rectangle_coverage (P : Measure (ℕ × ℕ)) [IsProbabilityMeasure P]
    (p s : unitInterval) (hX : HasLaw Prod.fst (binomial 241 p) P)
    (hY : HasLaw Prod.snd (binomial 112 s) P) :
    39 / 40 ≤ P.real {c | (60 ≤ c.1 ∧ c.2 ≤ 43) →
      195688 / 1000000 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 480561 / 1000000} := by
  let E : Set (ℕ × ℕ) := {c | 60 ≤ c.1 ∧ c.2 ≤ 43}
  by_cases hgood : 195688 / 1000000 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 480561 / 1000000
  · have huniv : {c : ℕ × ℕ | (60 ≤ c.1 ∧ c.2 ≤ 43) →
        195688 / 1000000 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 480561 / 1000000} = Set.univ := by
      ext c; simp [hgood]
    rw [huniv, probReal_univ]
    norm_num
  have he : {c : ℕ × ℕ | (60 ≤ c.1 ∧ c.2 ≤ 43) →
      195688 / 1000000 ≤ (p : ℝ) ∧ (s : ℝ) ≤ 480561 / 1000000} = Eᶜ := by
    ext c; simp [E, hgood]
  rw [he, measureReal_compl (.of_discrete : MeasurableSet E), probReal_univ]
  have hb : P.real E < 1 / 40 := by
    by_cases hp : (p : ℝ) < 195688 / 1000000
    · have hm : P.real E ≤ P.real {c | 60 ≤ c.1} :=
        measureReal_mono (fun _ hc => hc.1)
      rw [hX.measureReal_eq (p := fun j => 60 ≤ j) .of_discrete] at hm
      have hc : {j : ℕ | 60 ≤ j} = {j : ℕ | j ≤ 59}ᶜ := by
        ext j; change 60 ≤ j ↔ ¬ j ≤ 59; omega
      rw [hc, measureReal_compl .of_discrete, probReal_univ, binomial_measure_cdf] at hm
      exact hm.trans_lt (bodien_iut_sharpened_binomial_tests.1 p ⟨p.2.1, hp.le⟩)
    · have hs : 480561 / 1000000 < (s : ℝ) := lt_of_not_ge (fun h => hgood ⟨le_of_not_gt hp, h⟩)
      have hm : P.real E ≤ P.real {c | c.2 ≤ 43} :=
        measureReal_mono (fun _ hc => hc.2)
      rw [hY.measureReal_eq (p := fun j => j ≤ 43) .of_discrete, binomial_measure_cdf] at hm
      exact hm.trans_lt (bodien_iut_sharpened_binomial_tests.2.1 s ⟨hs.le, s.2.2⟩)
  linarith

/-- **Sharpened Fixed-Trigger `39 / 40` IUT Bodien Floors (Zero and Positive FPR):**
Combines the exact one-sided `α = 1 / 40` fixed-trigger IUT rectangle
(`p_obs ≥ 195688 / 1000000`, `s_N ≤ 480561 / 1000000`, pinned to `10^-6`) with
general Rogan-Gladen de-attenuation:
1. At `f_N = 0`, `κ = 1`: exact rational floors `195688 / 480561 ≤ π`
   (`> 407207 / 1000000`) and `12705997379 / 48315122379 ≤ r_00`
   (`> 262981 / 1000000`), sharpening the rounded `19 / 49` (`0.3878`) and
   `323 / 1323` (`0.2441`) bounds to full 6-decimal Clopper-Pearson IUT precision;
2. For general `0 ≤ f_N ≤ 195688 / 1000000` and `0 < κ` (`f_N < κ * (480561 / 1000000) ≤ 1`):
   explicit FPR-adjusted prevalence and double-negative posterior floors;
3. Across `0 ≤ f_N ≤ 1 / 20` (`5%` FPR) at `κ = 1`, `π ≤ 1`:
   `145688 / 430561 ≤ π` (`> 3383 / 10000`) and
   `9459503629 / 43288172379 ≤ r_00` (`> 2185 / 10000`). -/
theorem bodien_iut_sharpened_floors :
    (type_of% bodien_iut_sharpened_binomial_tests) ∧
    (type_of% @bodien_iut_sharpened_rectangle_coverage) ∧
    (∀ p_obs π s_CMD s_N : ℝ,
      0 ≤ π → 195688 / 1000000 ≤ p_obs → p_obs < 1 → s_N ≤ 480561 / 1000000 →
      s_CMD ≤ s_N → p_obs = observedPositivity π s_CMD 0 →
      195688 / 480561 ≤ π ∧
      (407207 / 1000000 : ℝ) < π ∧
      12705997379 / 48315122379 ≤ doubleNegativePosterior π s_CMD p_obs ∧
      (262981 / 1000000 : ℝ) < doubleNegativePosterior π s_CMD p_obs) ∧
    (∀ p_obs π s_CMD f_N s_N κ : ℝ,
      0 < κ → 0 ≤ π → 0 ≤ f_N → f_N ≤ 195688 / 1000000 →
      195688 / 1000000 ≤ p_obs → p_obs < 1 → s_N ≤ 480561 / 1000000 →
      f_N < κ * (480561 / 1000000) → κ * (480561 / 1000000) ≤ 1 →
      s_CMD ≤ κ * s_N → p_obs = observedPositivity π s_CMD f_N →
      (195688 / 1000000 - f_N) / (κ * (480561 / 1000000) - f_N) ≤ π ∧
      ((195688 / 1000000 - f_N) * (1 - κ * (480561 / 1000000))) /
        ((κ * (480561 / 1000000) - f_N) * (1 - 195688 / 1000000)) ≤
        doubleNegativePosterior π s_CMD p_obs) ∧
    (∀ p_obs π s_CMD f_N s_N : ℝ,
      0 ≤ π → π ≤ 1 → 0 ≤ f_N → f_N ≤ 1 / 20 →
      195688 / 1000000 ≤ p_obs → p_obs < 1 → s_N ≤ 480561 / 1000000 →
      s_CMD ≤ s_N → p_obs = observedPositivity π s_CMD f_N →
      145688 / 430561 ≤ π ∧
      (3383 / 10000 : ℝ) < π ∧
      9459503629 / 43288172379 ≤ doubleNegativePosterior π s_CMD p_obs ∧
      (2185 / 10000 : ℝ) < doubleNegativePosterior π s_CMD p_obs) := by
  refine ⟨bodien_iut_sharpened_binomial_tests, @bodien_iut_sharpened_rectangle_coverage, ?_, ?_, ?_⟩
  · intro p_obs π s_CMD s_N hπ hp hp1 hsN hs he
    have hfl := bodien_confidence_floor_with_fpr (p_lo := 195688 / 1000000)
      (s_hi := 480561 / 1000000) (κ := 1) (f_N := 0)
      (by norm_num) hπ le_rfl (by norm_num) hp hp1 hsN (by norm_num) (by norm_num)
      (by simpa using hs) he
    have hq_exact : (195688 / 480561 : ℝ) ≤ π := by
      have hval : (195688 / 1000000 - (0 : ℝ)) / (1 * (480561 / 1000000) - 0) =
          195688 / 480561 := by norm_num
      linarith [hfl.1]
    have hr_exact : (12705997379 / 48315122379 : ℝ) ≤ doubleNegativePosterior π s_CMD p_obs := by
      have hval : ((195688 / 1000000 - (0 : ℝ)) * (1 - 1 * (480561 / 1000000))) /
          ((1 * (480561 / 1000000) - 0) * (1 - 195688 / 1000000)) =
          12705997379 / 48315122379 := by norm_num
      linarith [hfl.2.1]
    exact ⟨hq_exact, (by norm_num : (407207 / 1000000 : ℝ) < 195688 / 480561).trans_le hq_exact,
      hr_exact, (by norm_num : (262981 / 1000000 : ℝ) < 12705997379 / 48315122379).trans_le hr_exact⟩
  · intro p_obs π s_CMD f_N s_N κ hκ hπ hf0 hf_lo hp hp1 hsN hfcap hcap1 hs he
    have hfl := bodien_confidence_floor_with_fpr (p_lo := 195688 / 1000000)
      (s_hi := 480561 / 1000000) hκ hπ hf0 hf_lo hp hp1 hsN hfcap hcap1 hs he
    exact ⟨hfl.1, hfl.2.1⟩
  · intro p_obs π s_CMD f_N s_N hπ hπ1 hf0 hf5 hp hp1 hsN hs he
    have hfl := bodien_confidence_floor_with_fpr (p_lo := 195688 / 1000000)
      (s_hi := 480561 / 1000000) (κ := 1)
      (by norm_num) hπ hf0 (hf5.trans (by norm_num)) hp hp1 hsN
      (by linarith) (by norm_num) (by simpa using hs) he
    have h5 := hfl.2.2.2.2 (1 / 20) hπ1 hf5 (by norm_num) (by norm_num)
    have hq_exact : (145688 / 430561 : ℝ) ≤ π := by
      have hval : (195688 / 1000000 - (1 / 20 : ℝ)) / (1 * (480561 / 1000000) - 1 / 20) =
          145688 / 430561 := by norm_num
      linarith [h5.1]
    have hr_exact : (9459503629 / 43288172379 : ℝ) ≤ doubleNegativePosterior π s_CMD p_obs := by
      have hval : ((195688 / 1000000 - (1 / 20 : ℝ)) * (1 - 1 * (480561 / 1000000))) /
          ((1 * (480561 / 1000000) - 1 / 20) * (1 - 195688 / 1000000)) =
          9459503629 / 43288172379 := by norm_num
      linarith [h5.2]
    exact ⟨hq_exact, (by norm_num : (3383 / 10000 : ℝ) < 145688 / 430561).trans_le hq_exact,
      hr_exact, (by norm_num : (2185 / 10000 : ℝ) < 9459503629 / 43288172379).trans_le hr_exact⟩

theorem bodien_kappa_deattenuation_and_binomial_confidence :
    (type_of% @capped_channel_floors) ∧ (type_of% @capped_channel_attainment) ∧
    (type_of% @bodien_zero_fpr) ∧ (type_of% @bodien_deattenuation_with_fpr) ∧
    (type_of% @bodien_confidence_floor_with_fpr) ∧ (type_of% @bodien_point_cutoff) ∧
    (type_of% @bodien_uniform_cutoff) ∧ (type_of% bodien_boundary_witness) ∧
    (type_of% bodien_binomial_tests) ∧ (type_of% @bodien_confidence_floor) ∧
    (type_of% @bodien_confidence_posterior) ∧ (type_of% @bodien_rectangle_coverage) ∧
    (type_of% bodien_iut_sharpened_floors) :=
  ⟨@capped_channel_floors, @capped_channel_attainment, @bodien_zero_fpr,
    @bodien_deattenuation_with_fpr, @bodien_confidence_floor_with_fpr,
    @bodien_point_cutoff, @bodien_uniform_cutoff, bodien_boundary_witness,
    bodien_binomial_tests, @bodien_confidence_floor,
    @bodien_confidence_posterior, @bodien_rectangle_coverage,
    bodien_iut_sharpened_floors⟩


open DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery

/-- Site order is Hungary, Switzerland, VA Long Beach. The four columns follow
the two flags in lexicographic order. -/
abbrev HeartIndex := Fin 3 × Fin 4

def heartCell (i : HeartIndex) : HeartCell :=
  let c := (![hungary, switzerland, vaLongBeach] : Fin 3 → HeartCohort) i.1
  (![c.neither, c.symptom, c.biomarker, c.both] : Fin 4 → HeartCell) i.2

/-- Signed net changes in positive counts. Fixed cell sizes determine the negatives. -/
abbrev Relabeling := HeartIndex → ℤ

def Feasible (changeCount : Relabeling) : Prop := ∀ i,
  -((heartCell i).positive : ℤ) ≤ changeCount i ∧ changeCount i ≤ ((heartCell i).negative : ℤ)

def flips (changeCount : Relabeling) : ℤ := ∑ i, |changeCount i|

def cellLoss (i : HeartIndex) (d : ℤ) (refer : Bool) : ℤ :=
  if refer then (heartCell i).negative + (heartCell i).positive
  else 10 * ((heartCell i).positive + d)

def triageCost (changeCount : Relabeling) (rule : HeartIndex → Bool) : ℤ :=
  ∑ i, cellLoss i (changeCount i) (rule i)

def stratified (i : HeartIndex) : Bool := decide (i ≠ (0, 1))

def pooled (r : Fin 4 → Bool) (i : HeartIndex) : Bool := r i.2

private theorem baseCosts :
    triageCost 0 stratified = 563 ∧ triageCost 0 (fun _ => true) = 617 ∧
    ∀ r : Fin 4 → Bool, 617 ≤ triageCost 0 (pooled r) := by
  decide +kernel

/-- In a difference of two policies' costs a single relabeling has effect
+10, 0 or -10, according to their two actions on that patient. -/
private theorem costGap (changeCount : Relabeling) (r t : HeartIndex → Bool) :
    triageCost 0 r - triageCost 0 t - 10 * flips changeCount ≤
      triageCost changeCount r - triageCost changeCount t := by
  unfold triageCost flips
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h₁ := le_abs_self (changeCount i)
  have h₂ := neg_le_abs (changeCount i)
  cases r i <;> cases t i <;> simp only [cellLoss, Bool.false_eq_true, ite_false, ite_true,
    Pi.zero_apply, add_zero] <;> omega

def sixHungarianFlips (i : HeartIndex) : ℤ := if i = (0, 1) then 6 else 0

/-- Below six flips the original stratified rule wins even if the pooled rule
is selected after relabeling. With six flips referring everyone is optimal even
among rules allowed to use site identity. -/
theorem uci_heart_site_perturbation_radius_exact :
    (type_of% baseCosts) ∧
    (∀ changeCount : Relabeling, Feasible changeCount → flips changeCount < 6 → ∀ r : Fin 4 → Bool,
      triageCost changeCount stratified < triageCost changeCount (pooled r)) ∧
    Feasible sixHungarianFlips ∧ flips sixHungarianFlips = 6 ∧
    triageCost sixHungarianFlips stratified = 623 ∧
    triageCost sixHungarianFlips (pooled (fun _ => true)) = 617 ∧
    (∀ t : HeartIndex → Bool, 617 ≤ triageCost sixHungarianFlips t) := by
  refine ⟨baseCosts, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro changeCount _ hm r
    have h := costGap changeCount (pooled r) stratified
    have hr := baseCosts.2.2 r
    rw [baseCosts.1] at h
    omega
  · unfold Feasible
    decide +kernel
  · intro t
    have h : ∀ (i : HeartIndex) (b : Bool),
        cellLoss i (sixHungarianFlips i) true ≤ cellLoss i (sixHungarianFlips i) b := by
      decide +kernel
    calc
      617 = triageCost sixHungarianFlips (fun _ => true) := by decide +kernel
      _ ≤ _ := sum_le_sum fun i _ => h i (t i)


/-- Coordinates are the SSSS and STTT weights. The SSST weight is 1 - x - y.
Each regret subtracts the mixture mean from the best pure mean at that horizon. -/
def horizonRegret (a₁ a₂ a₃ b₁ b₂ b₃ x y : ℚ) : ℚ :=
  max (max (max a₁ a₂) a₃ - (x * a₁ + (1 - x - y) * a₂ + y * a₃))
      (max (max b₁ b₂) b₃ - (x * b₁ + (1 - x - y) * b₂ + y * b₃))

def UniqueSSST (a₁ a₂ a₃ b₁ b₂ b₃ : ℚ) : Prop :=
  ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → 0 < x + y →
    horizonRegret a₁ a₂ a₃ b₁ b₂ b₃ 0 0 < horizonRegret a₁ a₂ a₃ b₁ b₂ b₃ x y

def gap (u v : ℚ) := max (max u 0) v

private theorem centered_regret (a₁ a₂ a₃ b₁ b₂ b₃ x y : ℚ) :
    horizonRegret a₁ a₂ a₃ b₁ b₂ b₃ x y =
      max (gap (a₁-a₂) (a₃-a₂) - (x*(a₁-a₂) + y*(a₃-a₂)))
          (gap (b₁-b₂) (b₃-b₂) - (x*(b₁-b₂) + y*(b₃-b₂))) := by
  unfold horizonRegret gap
  have shift (a b c : ℚ) : max (max (a-b) 0) (c-b) = max (max a b) c - b := by
    rw [← max_sub_sub_right, ← max_sub_sub_right, sub_self]
  rw [shift, shift]
  congr 1 <;> ring

/-- Neither outer strategy may weakly dominate SSST. When the improvements
have opposite signs across horizons, the determinant also tests their mixtures. -/
def separatedDirections (u v w z : ℚ) : Prop :=
  (u < 0 ∨ w < 0) ∧ (v < 0 ∨ z < 0) ∧
  (0 ≤ u → 0 ≤ z → u*z < v*w) ∧ (0 ≤ v → 0 ≤ w → v*w < u*z)

private def DescentExcluded (u v w z : ℚ) : Prop :=
  ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → 0 < x+y → x*u+y*v < 0 ∨ x*w+y*z < 0

private theorem negative_sum {x y u v : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x+y) (hu : u < 0) (hv : v < 0) : x*u+y*v < 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    simp only [zero_mul, zero_add] at hxy ⊢
    exact mul_neg_of_pos_of_neg hxy hv
  · linarith [mul_neg_of_pos_of_neg h hu, mul_nonpos_of_nonneg_of_nonpos hy hv.le]

private theorem crossed {x y u v w z : ℚ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hxy : 0 < x+y) (hv : v < 0) (hz : 0 ≤ z) (hdet : u*z < v*w)
    (ha : 0 ≤ x*u+y*v) (hb : 0 ≤ x*w+y*z) : False := by
  have hxp : 0 < x := by
    by_contra! h
    have he : x = 0 := le_antisymm h hx
    subst x
    simp only [zero_add, zero_mul] at ha hxy
    exact (mul_neg_of_pos_of_neg hxy hv).not_ge ha
  nlinarith [mul_nonneg ha hz, mul_nonpos_of_nonneg_of_nonpos hb hv.le,
    mul_pos hxp (sub_pos.mpr hdet)]

private theorem directions_iff (u v w z : ℚ) : DescentExcluded u v w z ↔
    separatedDirections u v w z := by
  constructor
  · intro h
    have h₁ := h 1 0 (by norm_num) (by norm_num) (by norm_num)
    have h₂ := h 0 1 (by norm_num) (by norm_num) (by norm_num)
    simp only [one_mul, zero_mul, zero_add, add_zero] at h₁ h₂
    refine ⟨h₁, h₂, ?_, ?_⟩
    · intro hu hz
      have hv := h₂.resolve_right hz.not_gt
      have hc := h (-v) u (by linarith) hu (by linarith)
      rcases hc with hc | hc <;> nlinarith
    · intro hv hw
      have hu := h₁.resolve_right hw.not_gt
      have hc := h v (-u) hv (by linarith) (by linarith)
      rcases hc with hc | hc <;> nlinarith
  · rintro ⟨h₁, h₂, h₃, h₄⟩ x y hx hy hxy
    by_contra! h
    obtain ⟨ha, hb⟩ := h
    by_cases hu : 0 ≤ u
    · have hw := h₁.resolve_left hu.not_gt
      rcases lt_or_ge z 0 with hz | hz
      · exact (negative_sum hx hy hxy hw hz).not_ge hb
      · exact crossed hx hy hxy (h₂.resolve_right hz.not_gt) hz (h₃ hu hz) ha hb
    · have hu' := lt_of_not_ge hu
      rcases lt_or_ge v 0 with hv | hv
      · exact (negative_sum hx hy hxy hu' hv).not_ge ha
      · have hz := h₂.resolve_left hv.not_gt
        rcases lt_or_ge w 0 with hw | hw
        · exact (negative_sum hx hy hxy hw hz).not_ge hb
        · exact crossed hy hx (by linarith) hu' hw (h₄ hv hw)
            (by linarith : 0 ≤ y*v+x*u) (by linarith : 0 ≤ y*z+x*w)

/-- If just one horizon is active at SSST, move a small rational distance
towards a maximizer of that horizon. The other horizon has slack. -/
private theorem slack_step {A B w : ℚ} (h : B < A) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧ B - t*w < A := by
  let t := min 1 ((A-B) / (|w|+1)) / 2
  have hd : 0 < |w|+1 := by positivity
  have hm : 0 < min 1 ((A-B) / (|w|+1)) := lt_min (by norm_num) (div_pos (sub_pos.mpr h) hd)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := by dsimp [t]; linarith [min_le_left (1 : ℚ) ((A-B)/(|w|+1))]
  have hb := (le_div_iff₀ hd).mp (min_le_right (1 : ℚ) ((A-B)/(|w|+1)))
  refine ⟨t, ht, ht', ?_⟩
  have ht₂ : min 1 ((A-B)/(|w|+1)) = 2*t := by dsimp [t]; ring
  rw [ht₂] at hb
  nlinarith [mul_nonneg ht.le (abs_nonneg w), mul_le_mul_of_nonneg_left (neg_le_abs w) ht.le]

private def CenterUnique (u v w z : ℚ) : Prop :=
  ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → 0 < x+y →
    max (gap u v) (gap w z) <
      max (gap u v - (x*u+y*v)) (gap w z - (x*w+y*z))

private theorem active_gap_le {u v w z : ℚ} (h : CenterUnique u v w z) :
    gap u v ≤ gap w z := by
  by_contra! hgt
  have h₀ : 0 ≤ gap w z := (le_max_right w 0).trans (le_max_left _ _)
  have hpos : 0 < u ∨ 0 < v := by
    by_contra! hn
    have he : gap u v = 0 := by simp [gap, max_eq_right hn.1, max_eq_left hn.2]
    linarith
  rcases hpos with hu | hv
  · obtain ⟨t, ht, ht₁, hs⟩ := slack_step (w := w) hgt
    have hh := h t 0 ht.le le_rfl (by linarith) (by linarith)
    simp only [max_eq_left hgt.le, zero_mul, add_zero, lt_max_iff] at hh
    rcases hh with hh | hh <;> nlinarith [mul_pos ht hu]
  · obtain ⟨t, ht, ht₁, hs⟩ := slack_step (w := z) hgt
    have hh := h 0 t le_rfl ht.le (by linarith) (by linarith)
    simp only [max_eq_left hgt.le, zero_mul, zero_add, lt_max_iff] at hh
    rcases hh with hh | hh <;> nlinarith [mul_pos ht hv]

private theorem center_iff (u v w z : ℚ) : CenterUnique u v w z ↔
    gap u v = gap w z ∧ separatedDirections u v w z := by
  rw [← directions_iff]
  constructor
  · intro h
    have hs : CenterUnique w z u v := by
      intro x y hx hy hs hp
      simpa only [max_comm] using h x y hx hy hs hp
    have he := le_antisymm (active_gap_le h) (active_gap_le hs)
    refine ⟨he, ?_⟩
    intro x y hx hy hp
    let s := x+y
    have hu := h (x/s) (y/s) (div_nonneg hx hp.le) (div_nonneg hy hp.le)
      (by rw [← add_div, div_self hp.ne'])
      (by rw [← add_div, div_self hp.ne']; norm_num)
    rw [he, max_self, lt_max_iff] at hu
    have distribute (a b : ℚ) : x/s*a + y/s*b = (x*a+y*b)/s := by ring
    simp only [distribute] at hu
    rcases hu with hh | hh
    · have ht : (x*u+y*v)/s < 0 := by linarith
      exact Or.inl (by simpa using (div_lt_iff₀ (show 0 < s from hp)).mp ht)
    · have ht : (x*w+y*z)/s < 0 := by linarith
      exact Or.inr (by simpa using (div_lt_iff₀ (show 0 < s from hp)).mp ht)
  · rintro ⟨he, h⟩ x y hx hy _ hp
    rw [he, max_self, lt_max_iff]
    rcases h x y hx hy hp with h | h
    · left; linarith
    · right; linarith

/-- Quantifier-free six-mean characterization, including tied and coincident
scores. The equality of the two regrets is necessary even for local optimality
when an active horizon can be improved. -/
theorem roediger_ssst_unique_minimax_polytope_iff (a₁ a₂ a₃ b₁ b₂ b₃ : ℚ) :
    UniqueSSST a₁ a₂ a₃ b₁ b₂ b₃ ↔
      gap (a₁-a₂) (a₃-a₂) = gap (b₁-b₂) (b₃-b₂) ∧
      separatedDirections (a₁-a₂) (a₃-a₂) (b₁-b₂) (b₃-b₂) := by
  unfold UniqueSSST
  simp only [centered_regret, zero_mul, add_zero, sub_zero]
  exact center_iff ..

theorem roediger_source_center : UniqueSSST (83/100) (78/100) (71/100)
    (40/100) (56/100) (61/100) := by
  rw [roediger_ssst_unique_minimax_polytope_iff]
  norm_num [gap, separatedDirections]

/-- A 1/22 weight on SSSS strictly improves both-horizon worst regret for
the alternative immediate scores 81, 75 and 71 percent. -/
theorem roediger_alternative_scores :
    horizonRegret (81/100) (75/100) (71/100) (40/100) (56/100) (61/100) (1/22) 0 = 63/1100 ∧
    horizonRegret (81/100) (75/100) (71/100) (40/100) (56/100) (61/100) 0 0 = 3/50 ∧
    ¬ UniqueSSST (81/100) (75/100) (71/100) (40/100) (56/100) (61/100) := by
  rw [roediger_ssst_unique_minimax_polytope_iff]
  norm_num [gap, horizonRegret]

/-- Increasing only SSSS immediate recall breaks the equality of the active
regrets inside every positive open ball, even with all six means in [0,1]. -/
theorem roediger_no_positive_radius (ε : ℚ) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ t < ε ∧ 83/100+t ≤ 1 ∧
      ¬ UniqueSSST (83/100+t) (78/100) (71/100) (40/100) (56/100) (61/100) := by
  let t := min (ε/2) (1/100)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · have := min_le_left (ε/2) (1/100); dsimp [t]; linarith
  · have := min_le_right (ε/2) (1/100); dsimp [t]; linarith
  · rw [roediger_ssst_unique_minimax_polytope_iff]
    rintro ⟨he, _⟩
    have hle : 83/100+t-78/100 ≤ gap (83/100+t-78/100) (71/100-78/100) :=
      (le_max_left _ _).trans (le_max_left _ _)
    rw [he] at hle
    norm_num [gap] at hle
    linarith


/-- Throughout this coordinate box the exact uniqueness region is the slice on
which the two horizon regrets agree. Each coordinate may vary by 1/250. -/
theorem roediger_local_slice {a₁ a₂ a₃ b₁ b₂ b₃ : ℚ}
    (ha₁ : |a₁-83/100| ≤ 1/250) (ha₂ : |a₂-78/100| ≤ 1/250)
    (ha₃ : |a₃-71/100| ≤ 1/250) (hb₁ : |b₁-40/100| ≤ 1/250)
    (hb₂ : |b₂-56/100| ≤ 1/250) (hb₃ : |b₃-61/100| ≤ 1/250) :
    UniqueSSST a₁ a₂ a₃ b₁ b₂ b₃ ↔ a₁-a₂ = b₃-b₂ := by
  obtain ⟨_, ha₁'⟩ := abs_le.mp ha₁
  obtain ⟨ha₂', _⟩ := abs_le.mp ha₂
  obtain ⟨_, ha₃'⟩ := abs_le.mp ha₃
  obtain ⟨_, hb₁'⟩ := abs_le.mp hb₁
  obtain ⟨hb₂', _⟩ := abs_le.mp hb₂
  obtain ⟨_, hb₃'⟩ := abs_le.mp hb₃
  have hu : 0 ≤ a₁-a₂ := by linarith [(abs_le.mp ha₁).1, (abs_le.mp ha₂).2]
  have hv : a₃-a₂ < 0 := by linarith
  have hw : b₁-b₂ < 0 := by linarith
  have hz : 0 ≤ b₃-b₂ := by linarith [(abs_le.mp hb₃).1, (abs_le.mp hb₂).2]
  rw [roediger_ssst_unique_minimax_polytope_iff, ← directions_iff]
  simp only [gap, max_eq_left hu, max_eq_left (hv.le.trans hu), max_eq_right hw.le,
    max_eq_right hz]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  intro x y hx hy hxy
  have h := negative_sum hx hy hxy
    (show (a₁-a₂)+(b₁-b₂) < 0 by linarith) (show (a₃-a₂)+(b₃-b₂) < 0 by linarith)
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := hn
  linarith only [h, h₁, h₂]

theorem uncertainty_robust_clinical_and_learning_bounds_master :
    (type_of% bodien_kappa_deattenuation_and_binomial_confidence) ∧
    (type_of% uci_heart_site_perturbation_radius_exact) ∧
    (type_of% roediger_ssst_unique_minimax_polytope_iff) ∧
    (type_of% roediger_source_center) ∧ (type_of% roediger_alternative_scores) ∧
    (type_of% roediger_no_positive_radius) ∧ (type_of% @roediger_local_slice) :=
  ⟨bodien_kappa_deattenuation_and_binomial_confidence, uci_heart_site_perturbation_radius_exact,
    roediger_ssst_unique_minimax_polytope_iff, roediger_source_center, roediger_alternative_scores,
    roediger_no_positive_radius, @roediger_local_slice⟩

end DDF.FrontierDiscovery.UncertaintyRobustClinicalAndLearningBounds

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} depends on {dep}"
  let masterName := ``DDF.FrontierDiscovery.UncertaintyRobustClinicalAndLearningBounds.uncertainty_robust_clinical_and_learning_bounds_master
  let some info := (← getEnv).find? masterName
    | throwError "missing {masterName}"
  unless info.levelParams.isEmpty do
    throwError "{masterName} must have empty levelParams, got {info.levelParams}"
