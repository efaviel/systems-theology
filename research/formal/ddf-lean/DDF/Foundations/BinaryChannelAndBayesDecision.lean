import DDF.Foundations.FiniteProbabilityAndTilting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary channels, odds algebra, de-attenuation, and Bayes decision bounds

This module provides a unified, polymorphic algebraic and decision-theoretic
foundation for binary diagnostic channels over ordered fields (covering both `ℚ`
and `ℝ`) together with finite-alphabet Bayes risk bounds over `ℝ`:

1. **Odds-to-probability Möbius algebra:** `oddsToProb`, `probToOdds`, exact
   inverse laws, ratio conversion identities, difference formulas, and strict
   monotonicity.
2. **Canonical `2 x 2` binary channel engine:** `evidenceMass`, `bayesPosterior`,
   unit-interval bounds, exact two-channel difference identity, strict
   monotonicity in sensitivity and antitonicity in false-positive rate, odds
   factorization of Bayes' rule, and exact threshold criteria.
3. **Affine dilution convexity:** `dilutedRate`, `dilutedPosterior`, endpoint
   reductions, strict antitonicity, exact superlinear decay deficit, and exact
   Jensen-gap strict convexity.
4. **Inverse Rogan-Gladen de-attenuation and double-negative residual floor:**
   `roganGladenPrevalence`, `doubleNegativeFloor`, exact prevalence recovery,
   de-attenuated prevalence lower bound, strictly positive double-negative
   residual posterior floor, exact sharpness attainment, and antitonicity in the
   false-positive rate.
5. **Asymmetric binary Bayes decision cutoff and finite-channel TV minimax risk
   floor:** `asymmetricExpectedLoss`, `asymmetricCutoff`, exact optimality
   threshold equivalence, and over `ℝ` and `[Fintype Y]`, `channelBayesRisk`,
   `optimalChannelBayesRisk`, exact attainment by the deterministic Bayes rule,
   channel-overlap characterization, and the Le Cam / total-variation minimax
   risk floor.
-/

namespace DDF.Foundations.BinaryChannelAndBayesDecision

/-! ## Section 1: Polymorphic Odds-to-Probability Möbius Algebra -/

section OddsAlgebra

variable {K : Type*} [Field K]

/-- Map odds `o = p / (1 - p)` to probability `o / (1 + o)`. -/
def oddsToProb (o : K) : K :=
  o / (1 + o)

/-- Map probability `p` to odds `p / (1 - p)`. -/
def probToOdds (p : K) : K :=
  p / (1 - p)

/-- Complement of `oddsToProb o` whenever `1 + o ≠ 0`. -/
theorem one_sub_oddsToProb_of_ne {o : K} (ho : 1 + o ≠ 0) :
    1 - oddsToProb o = 1 / (1 + o) := by
  dsimp only [oddsToProb]
  rw [eq_div_iff ho]
  calc
    (1 - o / (1 + o)) * (1 + o) = (1 + o) - o / (1 + o) * (1 + o) := by ring
    _ = (1 + o) - o := by rw [div_mul_cancel₀ o ho]
    _ = 1 := by ring

/-- Left inverse: `oddsToProb (probToOdds p) = p` whenever `p ≠ 1`. -/
theorem oddsToProb_probToOdds {p : K} (hp : p ≠ 1) :
    oddsToProb (probToOdds p) = p := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hadd : 1 + p / (1 - p) = 1 / (1 - p) := by
    rw [eq_div_iff h1p]
    calc
      (1 + p / (1 - p)) * (1 - p) = (1 - p) + p / (1 - p) * (1 - p) := by ring
      _ = (1 - p) + p := by rw [div_mul_cancel₀ p h1p]
      _ = 1 := by ring
  have hden : (1 : K) / (1 - p) ≠ 0 := div_ne_zero one_ne_zero h1p
  dsimp only [oddsToProb, probToOdds]
  rw [hadd, div_eq_iff hden]
  apply mul_right_cancel₀ h1p
  calc
    p / (1 - p) * (1 - p) = p := div_mul_cancel₀ p h1p
    _ = p * 1 := by ring
    _ = p * (1 / (1 - p) * (1 - p)) := by rw [div_mul_cancel₀ 1 h1p]
    _ = p * (1 / (1 - p)) * (1 - p) := by ring

/-- Right inverse: `probToOdds (oddsToProb o) = o` whenever `1 + o ≠ 0`. -/
theorem probToOdds_oddsToProb {o : K} (ho : 1 + o ≠ 0) :
    probToOdds (oddsToProb o) = o := by
  have hsub : 1 - oddsToProb o = 1 / (1 + o) := one_sub_oddsToProb_of_ne ho
  have hden : (1 : K) / (1 + o) ≠ 0 := div_ne_zero one_ne_zero ho
  dsimp only [probToOdds]
  rw [hsub, div_eq_iff hden]
  dsimp only [oddsToProb]
  apply mul_right_cancel₀ ho
  calc
    o / (1 + o) * (1 + o) = o := div_mul_cancel₀ o ho
    _ = o * 1 := by ring
    _ = o * (1 / (1 + o) * (1 + o)) := by rw [div_mul_cancel₀ 1 ho]
    _ = o * (1 / (1 + o)) * (1 + o) := by ring

/-- Ratio identity: `a / (a + b) = oddsToProb (a / b)` whenever `b ≠ 0` and `a + b ≠ 0`. -/
theorem probOdds_ratio {a b : K} (hb : b ≠ 0) (hab : a + b ≠ 0) :
    a / (a + b) = oddsToProb (a / b) := by
  have hadd : 1 + a / b = (a + b) / b := by
    rw [eq_div_iff hb]
    calc
      (1 + a / b) * b = b + a / b * b := by ring
      _ = b + a := by rw [div_mul_cancel₀ a hb]
      _ = a + b := by ring
  have hden : (a + b) / b ≠ 0 := div_ne_zero hab hb
  dsimp only [oddsToProb]
  rw [hadd, eq_div_iff hden, eq_div_iff hb]
  calc
    a / (a + b) * ((a + b) / b) * b
        = a / (a + b) * ((a + b) / b * b) := by ring
    _ = a / (a + b) * (a + b) := by rw [div_mul_cancel₀ (a + b) hb]
    _ = a := div_mul_cancel₀ a hab

/-- Odds of a ratio: `probToOdds (a / (a + b)) = a / b` whenever `b ≠ 0` and `a + b ≠ 0`. -/
theorem probToOdds_ratio {a b : K} (hb : b ≠ 0) (hab : a + b ≠ 0) :
    probToOdds (a / (a + b)) = a / b := by
  have hadd : 1 + a / b = (a + b) / b := by
    rw [eq_div_iff hb]
    calc
      (1 + a / b) * b = b + a / b * b := by ring
      _ = b + a := by rw [div_mul_cancel₀ a hb]
      _ = a + b := by ring
  have h1o : 1 + a / b ≠ 0 := by
    rw [hadd]
    exact div_ne_zero hab hb
  rw [probOdds_ratio hb hab, probToOdds_oddsToProb h1o]

/-- Exact difference identity for `oddsToProb`. -/
theorem oddsToProb_sub_exact {o₁ o₂ : K} (h₁ : 1 + o₁ ≠ 0) (h₂ : 1 + o₂ ≠ 0) :
    oddsToProb o₂ - oddsToProb o₁ = (o₂ - o₁) / ((1 + o₁) * (1 + o₂)) := by
  dsimp only [oddsToProb]
  rw [eq_div_iff (mul_ne_zero h₁ h₂)]
  calc
    (o₂ / (1 + o₂) - o₁ / (1 + o₁)) * ((1 + o₁) * (1 + o₂))
        = (o₂ / (1 + o₂) * (1 + o₂)) * (1 + o₁) -
            (o₁ / (1 + o₁) * (1 + o₁)) * (1 + o₂) := by ring
    _ = o₂ * (1 + o₁) - o₁ * (1 + o₂) := by
          rw [div_mul_cancel₀ o₂ h₂, div_mul_cancel₀ o₁ h₁]
    _ = o₂ - o₁ := by ring

/-- Exact difference identity for `probToOdds`. -/
theorem probToOdds_sub_exact {p₁ p₂ : K} (h₁ : p₁ ≠ 1) (h₂ : p₂ ≠ 1) :
    probToOdds p₂ - probToOdds p₁ = (p₂ - p₁) / ((1 - p₁) * (1 - p₂)) := by
  have hd₁ : 1 - p₁ ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hd₂ : 1 - p₂ ≠ 0 := sub_ne_zero.mpr h₂.symm
  dsimp only [probToOdds]
  rw [eq_div_iff (mul_ne_zero hd₁ hd₂)]
  calc
    (p₂ / (1 - p₂) - p₁ / (1 - p₁)) * ((1 - p₁) * (1 - p₂))
        = (p₂ / (1 - p₂) * (1 - p₂)) * (1 - p₁) -
            (p₁ / (1 - p₁) * (1 - p₁)) * (1 - p₂) := by ring
    _ = p₂ * (1 - p₁) - p₁ * (1 - p₂) := by
          rw [div_mul_cancel₀ p₂ hd₂, div_mul_cancel₀ p₁ hd₁]
    _ = p₂ - p₁ := by ring

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Complement of `oddsToProb o` for nonnegative odds `o ≥ 0`. -/
theorem one_sub_oddsToProb {o : K} (ho : 0 ≤ o) :
    1 - oddsToProb o = 1 / (1 + o) :=
  one_sub_oddsToProb_of_ne (add_pos_of_pos_of_nonneg zero_lt_one ho).ne'

/-- Nonnegative odds map to nonnegative probabilities. -/
theorem oddsToProb_nonneg {o : K} (ho : 0 ≤ o) :
    0 ≤ oddsToProb o :=
  div_nonneg ho (add_pos_of_pos_of_nonneg zero_lt_one ho).le

/-- Positive odds map to strictly positive probabilities. -/
theorem oddsToProb_pos {o : K} (ho : 0 < o) :
    0 < oddsToProb o :=
  div_pos ho (add_pos zero_lt_one ho)

/-- Nonnegative odds map strictly below `1`. -/
theorem oddsToProb_lt_one {o : K} (ho : 0 ≤ o) :
    oddsToProb o < 1 := by
  have hd : 0 < 1 + o := add_pos_of_pos_of_nonneg zero_lt_one ho
  dsimp only [oddsToProb]
  rw [div_lt_one hd]
  exact lt_add_of_pos_left o zero_lt_one

/-- For nonnegative odds, `oddsToProb o ≤ o`. -/
theorem oddsToProb_le_self {o : K} (ho : 0 ≤ o) :
    oddsToProb o ≤ o := by
  have hd : 0 < 1 + o := add_pos_of_pos_of_nonneg zero_lt_one ho
  dsimp only [oddsToProb]
  rw [div_le_iff₀ hd, mul_add, mul_one]
  exact le_add_of_nonneg_right (mul_self_nonneg o)

/-- `oddsToProb` is strictly increasing on nonnegative odds. -/
theorem oddsToProb_strictMono_on_nonneg {o₁ o₂ : K} (ho₁ : 0 ≤ o₁) (hlt : o₁ < o₂) :
    oddsToProb o₁ < oddsToProb o₂ := by
  have hd₁ : 0 < 1 + o₁ := add_pos_of_pos_of_nonneg zero_lt_one ho₁
  have hd₂ : 0 < 1 + o₂ := add_pos zero_lt_one (lt_of_le_of_lt ho₁ hlt)
  have hpos : 0 < oddsToProb o₂ - oddsToProb o₁ := by
    rw [oddsToProb_sub_exact hd₁.ne' hd₂.ne']
    exact div_pos (sub_pos.mpr hlt) (mul_pos hd₁ hd₂)
  exact sub_pos.mp hpos

/-- `oddsToProb` is monotone on nonnegative odds. -/
theorem oddsToProb_mono_on_nonneg {o₁ o₂ : K} (ho₁ : 0 ≤ o₁) (hle : o₁ ≤ o₂) :
    oddsToProb o₁ ≤ oddsToProb o₂ := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact (oddsToProb_strictMono_on_nonneg ho₁ hlt).le
  · exact le_rfl

/-- Probabilities in `[0, 1)` have nonnegative odds. -/
theorem probToOdds_nonneg {p : K} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ probToOdds p :=
  div_nonneg hp0 (sub_pos.mpr hp1).le

/-- Probabilities in `(0, 1)` have strictly positive odds. -/
theorem probToOdds_pos {p : K} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < probToOdds p :=
  div_pos hp0 (sub_pos.mpr hp1)

/-- `probToOdds` is strictly increasing below `1`. -/
theorem probToOdds_strictMono {p₁ p₂ : K} (hlt : p₁ < p₂) (hp₂ : p₂ < 1) :
    probToOdds p₁ < probToOdds p₂ := by
  have hp₁ : p₁ < 1 := hlt.trans hp₂
  have hpos : 0 < probToOdds p₂ - probToOdds p₁ := by
    rw [probToOdds_sub_exact hp₁.ne hp₂.ne]
    exact div_pos (sub_pos.mpr hlt) (mul_pos (sub_pos.mpr hp₁) (sub_pos.mpr hp₂))
  exact sub_pos.mp hpos

end Ordered

end OddsAlgebra

/-! ## Section 2: Canonical 2x2 Binary Channel Engine -/

section BinaryChannel

variable {K : Type*} [Field K]

/-- Marginal positive-evidence probability `P(E) = π * s + (1 - π) * f`
for prior `π`, sensitivity `s`, and false-positive rate `f`. -/
def evidenceMass (π s f : K) : K :=
  π * s + (1 - π) * f

/-- Exact Bayesian posterior `P(H | E) = π * s / (π * s + (1 - π) * f)`. -/
def bayesPosterior (π s f : K) : K :=
  π * s / evidenceMass π s f

/-- Marginal evidence mass of equal likelihoods equals the common rate. -/
theorem evidenceMass_self (π r : K) :
    evidenceMass π r r = r := by
  unfold evidenceMass
  ring

/-- Complement of `evidenceMass π s f` equals `evidenceMass π (1 - s) (1 - f)`. -/
theorem one_sub_evidenceMass (π s f : K) :
    1 - evidenceMass π s f = evidenceMass π (1 - s) (1 - f) := by
  unfold evidenceMass
  ring

/-- Equal nonzero likelihoods leave the prior unchanged. -/
theorem bayesPosterior_self {π r : K} (hr : r ≠ 0) :
    bayesPosterior π r r = π := by
  unfold bayesPosterior
  rw [evidenceMass_self, mul_div_cancel_right₀ π hr]

/-- Exact diagnostic gain above the prior `π`. -/
theorem bayesPosterior_sub_prior {π s f : K} (hm : evidenceMass π s f ≠ 0) :
    bayesPosterior π s f - π = π * (1 - π) * (s - f) / evidenceMass π s f := by
  unfold bayesPosterior
  rw [eq_div_iff hm]
  calc
    (π * s / evidenceMass π s f - π) * evidenceMass π s f
        = π * s / evidenceMass π s f * evidenceMass π s f - π * evidenceMass π s f := by ring
    _ = π * s - π * evidenceMass π s f := by rw [div_mul_cancel₀ (π * s) hm]
    _ = π * (1 - π) * (s - f) := by
          unfold evidenceMass
          ring

/-- Complement of `bayesPosterior π s f`. -/
theorem one_sub_bayesPosterior {π s f : K} (hm : evidenceMass π s f ≠ 0) :
    1 - bayesPosterior π s f = (1 - π) * f / evidenceMass π s f := by
  unfold bayesPosterior
  rw [eq_div_iff hm]
  calc
    (1 - π * s / evidenceMass π s f) * evidenceMass π s f
        = evidenceMass π s f - π * s / evidenceMass π s f * evidenceMass π s f := by ring
    _ = evidenceMass π s f - π * s := by rw [div_mul_cancel₀ (π * s) hm]
    _ = (1 - π) * f := by
          unfold evidenceMass
          ring

/-- Exact closed-form difference between two binary-channel posteriors at the same prior. -/
theorem bayesPosterior_sub_exact {π s₁ f₁ s₂ f₂ : K}
    (hm₁ : evidenceMass π s₁ f₁ ≠ 0) (hm₂ : evidenceMass π s₂ f₂ ≠ 0) :
    bayesPosterior π s₁ f₁ - bayesPosterior π s₂ f₂ =
      π * (1 - π) * (s₁ * f₂ - s₂ * f₁) /
        (evidenceMass π s₁ f₁ * evidenceMass π s₂ f₂) := by
  unfold bayesPosterior
  rw [eq_div_iff (mul_ne_zero hm₁ hm₂)]
  calc
    (π * s₁ / evidenceMass π s₁ f₁ - π * s₂ / evidenceMass π s₂ f₂) *
        (evidenceMass π s₁ f₁ * evidenceMass π s₂ f₂)
        = (π * s₁ / evidenceMass π s₁ f₁ * evidenceMass π s₁ f₁) * evidenceMass π s₂ f₂ -
          (π * s₂ / evidenceMass π s₂ f₂ * evidenceMass π s₂ f₂) * evidenceMass π s₁ f₁ := by
          ring
    _ = π * s₁ * evidenceMass π s₂ f₂ - π * s₂ * evidenceMass π s₁ f₁ := by
          rw [div_mul_cancel₀ (π * s₁) hm₁, div_mul_cancel₀ (π * s₂) hm₂]
    _ = π * (1 - π) * (s₁ * f₂ - s₂ * f₁) := by
          unfold evidenceMass
          ring

/-- Exact odds form of Bayes' rule: posterior odds equal prior odds times likelihood ratio `s / f`. -/
theorem bayesPosterior_odds_eq {π s f : K}
    (hπ1 : π ≠ 1) (hf : f ≠ 0) (hm : evidenceMass π s f ≠ 0) :
    probToOdds (bayesPosterior π s f) = probToOdds π * (s / f) := by
  have hb : (1 - π) * f ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hπ1.symm) hf
  have hr : probToOdds (bayesPosterior π s f) = (π * s) / ((1 - π) * f) :=
    probToOdds_ratio (a := π * s) (b := (1 - π) * f) hb hm
  rw [hr]
  unfold probToOdds
  rw [div_mul_div_comm]

/-- Inverse odds form of Bayes' rule: `bayesPosterior π s f = oddsToProb (probToOdds π * (s / f))`. -/
theorem bayesPosterior_eq_oddsToProb {π s f : K}
    (hπ1 : π ≠ 1) (hf : f ≠ 0) (hm : evidenceMass π s f ≠ 0) :
    bayesPosterior π s f = oddsToProb (probToOdds π * (s / f)) := by
  have hb : (1 - π) * f ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hπ1.symm) hf
  have hr : bayesPosterior π s f = oddsToProb ((π * s) / ((1 - π) * f)) :=
    probOdds_ratio (a := π * s) (b := (1 - π) * f) hb hm
  rw [hr]
  unfold probToOdds
  rw [div_mul_div_comm]

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Marginal evidence mass is nonnegative for valid parameters. -/
theorem evidenceMass_nonneg {π s f : K}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f) :
    0 ≤ evidenceMass π s f :=
  add_nonneg (mul_nonneg hπ0 hs0) (mul_nonneg (sub_nonneg.mpr hπ1) hf0)

/-- Marginal evidence mass is strictly positive when `π > 0`, `s > 0`, and `f ≥ 0`. -/
theorem evidenceMass_pos_of_pos_sens {π s f : K}
    (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hs0 : 0 < s) (hf0 : 0 ≤ f) :
    0 < evidenceMass π s f :=
  add_pos_of_pos_of_nonneg (mul_pos hπ0 hs0) (mul_nonneg (sub_nonneg.mpr hπ1) hf0)

/-- Marginal evidence mass is strictly positive when `π < 1`, `s ≥ 0`, and `f > 0`. -/
theorem evidenceMass_pos_of_pos_fpr {π s f : K}
    (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hs0 : 0 ≤ s) (hf0 : 0 < f) :
    0 < evidenceMass π s f :=
  add_pos_of_nonneg_of_pos (mul_nonneg hπ0 hs0) (mul_pos (sub_pos.mpr hπ1) hf0)

/-- Marginal evidence mass is at most `1` when `π ∈ [0, 1]` and `s, f ≤ 1`. -/
theorem evidenceMass_le_one {π s f : K}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hs1 : s ≤ 1) (hf1 : f ≤ 1) :
    evidenceMass π s f ≤ 1 := by
  have hnn : 0 ≤ 1 - evidenceMass π s f := by
    rw [one_sub_evidenceMass]
    exact evidenceMass_nonneg hπ0 hπ1 (sub_nonneg.mpr hs1) (sub_nonneg.mpr hf1)
  exact sub_nonneg.mp hnn

/-- Marginal evidence mass is strictly below `1` when `π < 1`, `s ≤ 1`, and `f < 1`. -/
theorem evidenceMass_lt_one_of_lt_fpr {π s f : K}
    (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hs1 : s ≤ 1) (hf1 : f < 1) :
    evidenceMass π s f < 1 := by
  have hpos : 0 < 1 - evidenceMass π s f := by
    rw [one_sub_evidenceMass]
    exact evidenceMass_pos_of_pos_fpr hπ0 hπ1 (sub_nonneg.mpr hs1) (sub_pos.mpr hf1)
  exact sub_pos.mp hpos

/-- Marginal evidence mass is strictly below `1` when `0 < π`, `s < 1`, and `f ≤ 1`. -/
theorem evidenceMass_lt_one_of_lt_sens {π s f : K}
    (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hs1 : s < 1) (hf1 : f ≤ 1) :
    evidenceMass π s f < 1 := by
  have hpos : 0 < 1 - evidenceMass π s f := by
    rw [one_sub_evidenceMass]
    exact evidenceMass_pos_of_pos_sens hπ0 hπ1 (sub_pos.mpr hs1) (sub_nonneg.mpr hf1)
  exact sub_pos.mp hpos

/-- For valid probabilities `π ∈ [0, 1]` and nonnegative likelihoods `s, f ≥ 0`,
`bayesPosterior π s f` lies in the closed unit interval `[0, 1]`. -/
theorem bayesPosterior_mem_Icc {π s f : K}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f) :
    bayesPosterior π s f ∈ Set.Icc (0 : K) 1 := by
  rcases eq_or_lt_of_le (evidenceMass_nonneg hπ0 hπ1 hs0 hf0) with hzero | hm
  · rw [Set.mem_Icc, bayesPosterior, ← hzero, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [Set.mem_Icc]
    refine ⟨div_nonneg (mul_nonneg hπ0 hs0) hm.le, ?_⟩
    unfold bayesPosterior
    rw [div_le_one hm]
    unfold evidenceMass
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hπ1) hf0)

/-- For an interior prior `0 < π < 1` and positive evidence mass, positive evidence
raises the posterior strictly above the prior if and only if sensitivity strictly
exceeds the false-positive rate (`f < s`). -/
theorem bayesPosterior_gt_prior_iff {π s f : K}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hm : 0 < evidenceMass π s f) :
    π < bayesPosterior π s f ↔ f < s := by
  have hw : 0 < π * (1 - π) := mul_pos hπ0 (sub_pos.mpr hπ1)
  rw [← sub_pos, bayesPosterior_sub_prior hm.ne']
  constructor
  · intro hdiv
    have hmul : 0 < π * (1 - π) * (s - f) := by
      have h1 : 0 < π * (1 - π) * (s - f) / evidenceMass π s f * evidenceMass π s f :=
        mul_pos hdiv hm
      rwa [div_mul_cancel₀ _ hm.ne'] at h1
    exact sub_pos.mp (pos_of_mul_pos_right hmul hw.le)
  · intro hfs
    exact div_pos (mul_pos hw (sub_pos.mpr hfs)) hm

/-- Strictly higher false-positive rate yields a strictly lower posterior
(holding `0 < π < 1` and `0 < s` fixed). -/
theorem bayesPosterior_strictAnti_in_fpr {π s f₁ f₂ : K}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf₁ : 0 ≤ f₁) (hflt : f₁ < f₂) :
    bayesPosterior π s f₂ < bayesPosterior π s f₁ := by
  have hm₁ : 0 < evidenceMass π s f₁ := evidenceMass_pos_of_pos_sens hπ0 hπ1.le hs0 hf₁
  have hm₂ : 0 < evidenceMass π s f₂ :=
    evidenceMass_pos_of_pos_sens hπ0 hπ1.le hs0 (le_trans hf₁ hflt.le)
  have hnum_eq : π * (1 - π) * (s * f₂ - s * f₁) = π * (1 - π) * s * (f₂ - f₁) := by ring
  have hpos : 0 < bayesPosterior π s f₁ - bayesPosterior π s f₂ := by
    rw [bayesPosterior_sub_exact hm₁.ne' hm₂.ne', hnum_eq]
    exact div_pos
      (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) hs0) (sub_pos.mpr hflt))
      (mul_pos hm₁ hm₂)
  exact sub_pos.mp hpos

/-- Strictly higher sensitivity yields a strictly higher posterior
(holding `0 < π < 1` and `0 < f` fixed). -/
theorem bayesPosterior_strictMono_in_sens {π s₁ s₂ f : K}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hf0 : 0 < f)
    (hs₁ : 0 ≤ s₁) (hslt : s₁ < s₂) :
    bayesPosterior π s₁ f < bayesPosterior π s₂ f := by
  have hm₁ : 0 < evidenceMass π s₁ f := evidenceMass_pos_of_pos_fpr hπ0.le hπ1 hs₁ hf0
  have hm₂ : 0 < evidenceMass π s₂ f :=
    evidenceMass_pos_of_pos_fpr hπ0.le hπ1 (le_trans hs₁ hslt.le) hf0
  have hnum_eq : π * (1 - π) * (s₂ * f - s₁ * f) = π * (1 - π) * (s₂ - s₁) * f := by ring
  have hpos : 0 < bayesPosterior π s₂ f - bayesPosterior π s₁ f := by
    rw [bayesPosterior_sub_exact hm₂.ne' hm₁.ne', hnum_eq]
    exact div_pos
      (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hslt)) hf0)
      (mul_pos hm₂ hm₁)
  exact sub_pos.mp hpos

/-- For `0 ≤ s ≤ 1` and positive false-positive rate `f > 0`, the posterior is capped
by the perfect-sensitivity ceiling `bayesPosterior π 1 f`. -/
theorem bayesPosterior_le_sens_one {π s f : K}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hf0 : 0 < f) :
    bayesPosterior π s f ≤ bayesPosterior π 1 f := by
  rcases lt_or_eq_of_le hs1 with hlt | rfl
  · exact (bayesPosterior_strictMono_in_sens hπ0 hπ1 hf0 hs0 hlt).le
  · exact le_rfl

/-- Linear cross-multiplied threshold criterion: for positive evidence mass,
`τ < bayesPosterior π s f ↔ τ * (1 - π) * f < (1 - τ) * π * s`. -/
theorem bayesPosterior_threshold_iff {π s f τ : K}
    (hm : 0 < evidenceMass π s f) :
    τ < bayesPosterior π s f ↔ τ * (1 - π) * f < (1 - τ) * π * s := by
  unfold bayesPosterior
  rw [lt_div_iff₀ hm]
  have hEq :
      π * s - τ * evidenceMass π s f = (1 - τ) * π * s - τ * (1 - π) * f := by
    unfold evidenceMass
    ring
  constructor
  · intro h
    have hpos : 0 < π * s - τ * evidenceMass π s f := sub_pos.mpr h
    rw [hEq] at hpos
    exact sub_pos.mp hpos
  · intro h
    have hpos : 0 < (1 - τ) * π * s - τ * (1 - π) * f := sub_pos.mpr h
    rw [← hEq] at hpos
    exact sub_pos.mp hpos

/-- Odds-form threshold criterion: when `τ < 1`, `π < 1`, `0 < f`, and `evidenceMass π s f > 0`,
`τ < bayesPosterior π s f ↔ probToOdds τ < probToOdds π * (s / f)`. -/
theorem bayesPosterior_threshold_odds_iff {π s f τ : K}
    (hπ1 : π < 1) (hf0 : 0 < f) (hτ1 : τ < 1) (hm : 0 < evidenceMass π s f) :
    τ < bayesPosterior π s f ↔ probToOdds τ < probToOdds π * (s / f) := by
  rw [bayesPosterior_threshold_iff hm]
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have h1πf : 0 < (1 - π) * f := mul_pos (sub_pos.mpr hπ1) hf0
  have hrhs : probToOdds π * (s / f) = (π * s) / ((1 - π) * f) := by
    unfold probToOdds
    rw [div_mul_div_comm]
  rw [hrhs]
  unfold probToOdds
  rw [div_lt_div_iff₀ h1τ h1πf]
  have hL : τ * ((1 - π) * f) = τ * (1 - π) * f := by ring
  have hR : π * s * (1 - τ) = (1 - τ) * π * s := by ring
  rw [hL, hR]

end Ordered

end BinaryChannel

/-! ## Section 3: Affine Coercion / Dilution Convexity -/

section DilutionConvexity

variable {K : Type*} [Field K]

/-- Affine rate dilution toward `1` at mixing intensity `τ`:
`dilutedRate τ r = (1 - τ) * r + τ`. -/
def dilutedRate (τ r : K) : K :=
  (1 - τ) * r + τ

/-- Bayesian posterior after diluting both sensitivity and false-positive rate
toward `1` at intensity `τ`. -/
def dilutedPosterior (π s f τ : K) : K :=
  bayesPosterior π (dilutedRate τ s) (dilutedRate τ f)

/-- At zero dilution (`τ = 0`), `dilutedRate` is the identity. -/
@[simp] theorem dilutedRate_zero (r : K) :
    dilutedRate 0 r = r := by
  unfold dilutedRate
  ring

/-- At full dilution (`τ = 1`), `dilutedRate` collapses identically to `1`. -/
@[simp] theorem dilutedRate_one (r : K) :
    dilutedRate 1 r = 1 := by
  unfold dilutedRate
  ring

/-- Affine dilution contracts rate separation by `(1 - τ)`. -/
theorem dilutedRate_sub (τ s f : K) :
    dilutedRate τ s - dilutedRate τ f = (1 - τ) * (s - f) := by
  unfold dilutedRate
  ring

/-- Marginal evidence mass commutes with affine dilution. -/
theorem evidenceMass_dilutedRate (π s f τ : K) :
    evidenceMass π (dilutedRate τ s) (dilutedRate τ f) =
      dilutedRate τ (evidenceMass π s f) := by
  unfold evidenceMass dilutedRate
  ring

/-- At zero dilution (`τ = 0`), `dilutedPosterior` recovers `bayesPosterior`. -/
@[simp] theorem dilutedPosterior_at_zero (π s f : K) :
    dilutedPosterior π s f 0 = bayesPosterior π s f := by
  unfold dilutedPosterior
  rw [dilutedRate_zero, dilutedRate_zero]

/-- At full dilution (`τ = 1`), `dilutedPosterior` collapses to the prior `π`. -/
@[simp] theorem dilutedPosterior_at_one (π s f : K) :
    dilutedPosterior π s f 1 = π := by
  unfold dilutedPosterior
  rw [dilutedRate_one, dilutedRate_one]
  exact bayesPosterior_self one_ne_zero

/-- Exact diagnostic gain above the prior at dilution intensity `τ`. -/
theorem dilutedPosterior_sub_prior {π s f τ : K}
    (hm : evidenceMass π (dilutedRate τ s) (dilutedRate τ f) ≠ 0) :
    dilutedPosterior π s f τ - π =
      π * (1 - π) * (s - f) * (1 - τ) /
        evidenceMass π (dilutedRate τ s) (dilutedRate τ f) := by
  unfold dilutedPosterior
  rw [bayesPosterior_sub_prior hm, dilutedRate_sub]
  congr 1
  ring

/-- Exact closed-form posterior difference between two dilution intensities `τ₁` and `τ₂`. -/
theorem dilutedPosterior_sub_exact {π s f τ₁ τ₂ : K}
    (hm₁ : evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f) ≠ 0)
    (hm₂ : evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f) ≠ 0) :
    dilutedPosterior π s f τ₁ - dilutedPosterior π s f τ₂ =
      π * (1 - π) * (s - f) * (τ₂ - τ₁) /
        (evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f) *
          evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f)) := by
  unfold dilutedPosterior
  rw [bayesPosterior_sub_exact hm₁ hm₂]
  congr 1
  unfold dilutedRate
  ring

/-- Exact closed-form superlinear deficit comparing linear interpolation of diagnostic gain
against the actual diluted posterior gain at intensity `τ`. -/
theorem dilutedPosterior_superlinear_deficit_exact {π s f τ : K}
    (hm₀ : evidenceMass π s f ≠ 0)
    (hmτ : evidenceMass π (dilutedRate τ s) (dilutedRate τ f) ≠ 0) :
    (1 - τ) * (bayesPosterior π s f - π) - (dilutedPosterior π s f τ - π) =
      π * (1 - π) * (s - f) * τ * (1 - τ) * (1 - evidenceMass π s f) /
        (evidenceMass π s f * evidenceMass π (dilutedRate τ s) (dilutedRate τ f)) := by
  rw [bayesPosterior_sub_prior hm₀, dilutedPosterior_sub_prior hmτ]
  rw [eq_div_iff (mul_ne_zero hm₀ hmτ)]
  calc
    ((1 - τ) * (π * (1 - π) * (s - f) / evidenceMass π s f) -
        π * (1 - π) * (s - f) * (1 - τ) /
          evidenceMass π (dilutedRate τ s) (dilutedRate τ f)) *
        (evidenceMass π s f * evidenceMass π (dilutedRate τ s) (dilutedRate τ f))
        = (1 - τ) * (π * (1 - π) * (s - f) / evidenceMass π s f * evidenceMass π s f) *
            evidenceMass π (dilutedRate τ s) (dilutedRate τ f) -
          (π * (1 - π) * (s - f) * (1 - τ) /
              evidenceMass π (dilutedRate τ s) (dilutedRate τ f) *
              evidenceMass π (dilutedRate τ s) (dilutedRate τ f)) *
            evidenceMass π s f := by ring
    _ = (1 - τ) * (π * (1 - π) * (s - f)) *
            evidenceMass π (dilutedRate τ s) (dilutedRate τ f) -
          (π * (1 - π) * (s - f) * (1 - τ)) * evidenceMass π s f := by
          rw [div_mul_cancel₀ (π * (1 - π) * (s - f)) hm₀,
            div_mul_cancel₀ (π * (1 - π) * (s - f) * (1 - τ)) hmτ]
    _ = π * (1 - π) * (s - f) * τ * (1 - τ) * (1 - evidenceMass π s f) := by
          rw [evidenceMass_dilutedRate]
          unfold dilutedRate
          ring

/-- Exact closed-form Jensen gap for `τ ↦ dilutedPosterior π s f τ`. -/
theorem dilutedPosterior_jensen_gap_exact {π s f τ₁ τ₂ α : K}
    (hm₁ : evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f) ≠ 0)
    (hm₂ : evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f) ≠ 0)
    (hmc : evidenceMass π (dilutedRate ((1 - α) * τ₁ + α * τ₂) s)
        (dilutedRate ((1 - α) * τ₁ + α * τ₂) f) ≠ 0) :
    ((1 - α) * dilutedPosterior π s f τ₁ + α * dilutedPosterior π s f τ₂) -
        dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) =
      π * (1 - π) * (s - f) * α * (1 - α) * (τ₂ - τ₁) ^ 2 * (1 - evidenceMass π s f) /
        (evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f) *
          evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f) *
          evidenceMass π (dilutedRate ((1 - α) * τ₁ + α * τ₂) s)
            (dilutedRate ((1 - α) * τ₁ + α * τ₂) f)) := by
  set m₁ := evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f)
  set m₂ := evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f)
  set mc := evidenceMass π (dilutedRate ((1 - α) * τ₁ + α * τ₂) s)
    (dilutedRate ((1 - α) * τ₁ + α * τ₂) f)
  set C := π * (1 - π) * (s - f)
  have hp₁ : dilutedPosterior π s f τ₁ = π + C * (1 - τ₁) / m₁ := by
    have h : dilutedPosterior π s f τ₁ - π = C * (1 - τ₁) / m₁ :=
      dilutedPosterior_sub_prior hm₁
    have heq : dilutedPosterior π s f τ₁ = π + (dilutedPosterior π s f τ₁ - π) := by ring
    rw [heq, h]
  have hp₂ : dilutedPosterior π s f τ₂ = π + C * (1 - τ₂) / m₂ := by
    have h : dilutedPosterior π s f τ₂ - π = C * (1 - τ₂) / m₂ :=
      dilutedPosterior_sub_prior hm₂
    have heq : dilutedPosterior π s f τ₂ = π + (dilutedPosterior π s f τ₂ - π) := by ring
    rw [heq, h]
  have hpc : dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) =
      π + C * (1 - ((1 - α) * τ₁ + α * τ₂)) / mc := by
    have h : dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) - π =
        C * (1 - ((1 - α) * τ₁ + α * τ₂)) / mc :=
      dilutedPosterior_sub_prior hmc
    have heq : dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) =
        π + (dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) - π) := by ring
    rw [heq, h]
  rw [hp₁, hp₂, hpc, eq_div_iff (mul_ne_zero (mul_ne_zero hm₁ hm₂) hmc)]
  calc
    ((1 - α) * (π + C * (1 - τ₁) / m₁) + α * (π + C * (1 - τ₂) / m₂) -
        (π + C * (1 - ((1 - α) * τ₁ + α * τ₂)) / mc)) * (m₁ * m₂ * mc)
        = (1 - α) * (C * (1 - τ₁) / m₁ * m₁) * (m₂ * mc) +
          α * (C * (1 - τ₂) / m₂ * m₂) * (m₁ * mc) -
          (C * (1 - ((1 - α) * τ₁ + α * τ₂)) / mc * mc) * (m₁ * m₂) := by ring
    _ = (1 - α) * (C * (1 - τ₁)) * (m₂ * mc) +
        α * (C * (1 - τ₂)) * (m₁ * mc) -
        (C * (1 - ((1 - α) * τ₁ + α * τ₂))) * (m₁ * m₂) := by
          rw [div_mul_cancel₀ (C * (1 - τ₁)) hm₁,
            div_mul_cancel₀ (C * (1 - τ₂)) hm₂,
            div_mul_cancel₀ (C * (1 - ((1 - α) * τ₁ + α * τ₂))) hmc]
    _ = C * α * (1 - α) * (τ₂ - τ₁) ^ 2 * (1 - evidenceMass π s f) := by
          dsimp only [m₁, m₂, mc]
          rw [evidenceMass_dilutedRate, evidenceMass_dilutedRate, evidenceMass_dilutedRate]
          unfold dilutedRate
          ring

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Under `0 < π < 1`, `0 ≤ f < s ≤ 1`, and `0 ≤ τ ≤ 1`, the diluted marginal evidence mass
lies in `[evidenceMass π s f, 1]` and is strictly positive. -/
theorem evidenceMass_dilutedRate_bounds {π s f τ : K}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hf0 : 0 ≤ f) (hfs : f < s) (hs1 : s ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 < evidenceMass π (dilutedRate τ s) (dilutedRate τ f) ∧
    evidenceMass π s f ≤ evidenceMass π (dilutedRate τ s) (dilutedRate τ f) ∧
    evidenceMass π (dilutedRate τ s) (dilutedRate τ f) ≤ 1 := by
  have hm₀_pos : 0 < evidenceMass π s f :=
    evidenceMass_pos_of_pos_sens hπ0 hπ1.le (lt_of_le_of_lt hf0 hfs) hf0
  have hm₀_lt : evidenceMass π s f < 1 :=
    evidenceMass_lt_one_of_lt_fpr hπ0.le hπ1 hs1 (lt_of_lt_of_le hfs hs1)
  have h1m : 0 < 1 - evidenceMass π s f := sub_pos.mpr hm₀_lt
  have hlow : evidenceMass π s f ≤ evidenceMass π (dilutedRate τ s) (dilutedRate τ f) := by
    have hdiff :
        evidenceMass π (dilutedRate τ s) (dilutedRate τ f) - evidenceMass π s f =
          τ * (1 - evidenceMass π s f) := by
      rw [evidenceMass_dilutedRate]
      unfold dilutedRate
      ring
    have hnn : 0 ≤ evidenceMass π (dilutedRate τ s) (dilutedRate τ f) - evidenceMass π s f := by
      rw [hdiff]
      exact mul_nonneg hτ0 h1m.le
    exact sub_nonneg.mp hnn
  have hhigh : evidenceMass π (dilutedRate τ s) (dilutedRate τ f) ≤ 1 := by
    have hdiff :
        1 - evidenceMass π (dilutedRate τ s) (dilutedRate τ f) =
          (1 - τ) * (1 - evidenceMass π s f) := by
      rw [evidenceMass_dilutedRate]
      unfold dilutedRate
      ring
    have hnn : 0 ≤ 1 - evidenceMass π (dilutedRate τ s) (dilutedRate τ f) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hτ1) h1m.le
    exact sub_nonneg.mp hnn
  exact ⟨lt_of_lt_of_le hm₀_pos hlow, hlow, hhigh⟩

/-- Higher dilution strictly decreases the posterior whenever `0 < π < 1` and `0 ≤ f < s ≤ 1`. -/
theorem dilutedPosterior_strictAnti {π s f τ₁ τ₂ : K}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hf0 : 0 ≤ f) (hfs : f < s) (hs1 : s ≤ 1)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂1 : τ₂ ≤ 1) :
    dilutedPosterior π s f τ₂ < dilutedPosterior π s f τ₁ := by
  have hm₁ : 0 < evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f) :=
    (evidenceMass_dilutedRate_bounds hπ0 hπ1 hf0 hfs hs1 hτ₁0 (le_trans hτ₁₂.le hτ₂1)).1
  have hm₂ : 0 < evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f) :=
    (evidenceMass_dilutedRate_bounds hπ0 hπ1 hf0 hfs hs1 (le_trans hτ₁0 hτ₁₂.le) hτ₂1).1
  have hpos : 0 < dilutedPosterior π s f τ₁ - dilutedPosterior π s f τ₂ := by
    rw [dilutedPosterior_sub_exact hm₁.ne' hm₂.ne']
    exact div_pos
      (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hfs)) (sub_pos.mpr hτ₁₂))
      (mul_pos hm₁ hm₂)
  exact sub_pos.mp hpos

/-- Strict superlinear diagnostic decay under interior affine dilution:
`dilutedPosterior π s f τ - π < (1 - τ) * (bayesPosterior π s f - π)`. -/
theorem dilutedPosterior_strict_superlinear_decay {π s f τ : K}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hf0 : 0 ≤ f) (hfs : f < s) (hs1 : s ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    dilutedPosterior π s f τ - π < (1 - τ) * (bayesPosterior π s f - π) := by
  have hm₀_pos : 0 < evidenceMass π s f :=
    evidenceMass_pos_of_pos_sens hπ0 hπ1.le (lt_of_le_of_lt hf0 hfs) hf0
  have hm₀_lt : evidenceMass π s f < 1 :=
    evidenceMass_lt_one_of_lt_fpr hπ0.le hπ1 hs1 (lt_of_lt_of_le hfs hs1)
  have hmτ_pos : 0 < evidenceMass π (dilutedRate τ s) (dilutedRate τ f) :=
    (evidenceMass_dilutedRate_bounds hπ0 hπ1 hf0 hfs hs1 hτ0.le hτ1.le).1
  have hpos :
      0 < (1 - τ) * (bayesPosterior π s f - π) - (dilutedPosterior π s f τ - π) := by
    rw [dilutedPosterior_superlinear_deficit_exact hm₀_pos.ne' hmτ_pos.ne']
    exact div_pos
      (mul_pos
        (mul_pos (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hfs)) hτ0)
          (sub_pos.mpr hτ1))
        (sub_pos.mpr hm₀_lt))
      (mul_pos hm₀_pos hmτ_pos)
  exact sub_pos.mp hpos

/-- Strict convexity of `τ ↦ dilutedPosterior π s f τ` on `[0, 1]`. -/
theorem dilutedPosterior_strict_convex {π s f τ₁ τ₂ α : K}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hf0 : 0 ≤ f) (hfs : f < s) (hs1 : s ≤ 1)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂1 : τ₂ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) <
      (1 - α) * dilutedPosterior π s f τ₁ + α * dilutedPosterior π s f τ₂ := by
  have hm₀_lt : evidenceMass π s f < 1 :=
    evidenceMass_lt_one_of_lt_fpr hπ0.le hπ1 hs1 (lt_of_lt_of_le hfs hs1)
  have hτ₁1 : τ₁ ≤ 1 := le_trans hτ₁₂.le hτ₂1
  have hτ₂0 : 0 ≤ τ₂ := le_trans hτ₁0 hτ₁₂.le
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hτc0 : 0 ≤ (1 - α) * τ₁ + α * τ₂ :=
    add_nonneg (mul_nonneg h1mα.le hτ₁0) (mul_nonneg hα0.le hτ₂0)
  have hτc1 : (1 - α) * τ₁ + α * τ₂ ≤ 1 := by
    have hdiff : 1 - ((1 - α) * τ₁ + α * τ₂) = (1 - α) * (1 - τ₁) + α * (1 - τ₂) := by ring
    have hnn : 0 ≤ 1 - ((1 - α) * τ₁ + α * τ₂) := by
      rw [hdiff]
      exact add_nonneg (mul_nonneg h1mα.le (sub_nonneg.mpr hτ₁1))
        (mul_nonneg hα0.le (sub_nonneg.mpr hτ₂1))
    exact sub_nonneg.mp hnn
  have hm₁ : 0 < evidenceMass π (dilutedRate τ₁ s) (dilutedRate τ₁ f) :=
    (evidenceMass_dilutedRate_bounds hπ0 hπ1 hf0 hfs hs1 hτ₁0 hτ₁1).1
  have hm₂ : 0 < evidenceMass π (dilutedRate τ₂ s) (dilutedRate τ₂ f) :=
    (evidenceMass_dilutedRate_bounds hπ0 hπ1 hf0 hfs hs1 hτ₂0 hτ₂1).1
  have hmc :
      0 < evidenceMass π (dilutedRate ((1 - α) * τ₁ + α * τ₂) s)
        (dilutedRate ((1 - α) * τ₁ + α * τ₂) f) :=
    (evidenceMass_dilutedRate_bounds hπ0 hπ1 hf0 hfs hs1 hτc0 hτc1).1
  have hsq : 0 < (τ₂ - τ₁) ^ 2 := by
    rw [sq]
    exact mul_pos (sub_pos.mpr hτ₁₂) (sub_pos.mpr hτ₁₂)
  have hpos :
      0 < ((1 - α) * dilutedPosterior π s f τ₁ + α * dilutedPosterior π s f τ₂) -
        dilutedPosterior π s f ((1 - α) * τ₁ + α * τ₂) := by
    rw [dilutedPosterior_jensen_gap_exact hm₁.ne' hm₂.ne' hmc.ne']
    exact div_pos
      (mul_pos
        (mul_pos
          (mul_pos (mul_pos (mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hfs)) hα0) h1mα)
          hsq)
        (sub_pos.mpr hm₀_lt))
      (mul_pos (mul_pos hm₁ hm₂) hmc)
  exact sub_pos.mp hpos

end Ordered

end DilutionConvexity

/-! ## Section 4: Inverse Rogan-Gladen De-Attenuation and Double-Negative Residual Floor -/

section RoganGladenDeattenuation

variable {K : Type*} [Field K]

/-- Rogan-Gladen de-attenuated prevalence estimator `(p_obs - f) / (s - f)`. -/
def roganGladenPrevalence (p_obs s f : K) : K :=
  (p_obs - f) / (s - f)

/-- Sharp lower-bound formula for the double-negative residual posterior
`P(θ = true | obs = false)` given observed positivity `p_obs`, sensitivity upper
bound `s_max`, and false-positive rate `f`. -/
def doubleNegativeFloor (p_obs s_max f : K) : K :=
  ((p_obs - f) * (1 - s_max)) / ((s_max - f) * (1 - p_obs))

/-- Exact inverse Rogan-Gladen identity whenever `s ≠ f`. -/
theorem roganGladen_exact_of_ne {π p_obs s f : K}
    (hp_obs : p_obs = evidenceMass π s f) (hsf : s ≠ f) :
    roganGladenPrevalence p_obs s f = π := by
  have hden : s - f ≠ 0 := sub_ne_zero.mpr hsf
  unfold roganGladenPrevalence
  rw [hp_obs]
  have hnum : evidenceMass π s f - f = π * (s - f) := by
    unfold evidenceMass
    ring
  rw [hnum, mul_div_cancel_right₀ π hden]

/-- Rewrite the double-negative residual posterior `bayesPosterior π (1 - s) (1 - f)`
in terms of observed marginal positivity `p_obs = evidenceMass π s f`. -/
theorem doubleNegativeResidual_eq {π s f p_obs : K}
    (hp_obs : p_obs = evidenceMass π s f) :
    bayesPosterior π (1 - s) (1 - f) = π * (1 - s) / (1 - p_obs) := by
  unfold bayesPosterior
  rw [hp_obs, one_sub_evidenceMass]

/-- Exact inverse Rogan-Gladen de-attenuation whenever `f < s`. -/
theorem roganGladen_exact [LinearOrder K] {π p_obs s f : K}
    (hp_obs : p_obs = evidenceMass π s f) (hfs : f < s) :
    roganGladenPrevalence p_obs s f = π :=
  roganGladen_exact_of_ne hp_obs hfs.ne'

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- When `0 ≤ π ≤ 1` and observed positivity exceeds the false-positive rate (`f < p_obs`),
true sensitivity strictly exceeds `f` and is at least `p_obs`. -/
theorem sens_bounds_of_evidenceMass {π s f p_obs : K}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hp_obs : p_obs = evidenceMass π s f) (hfp : f < p_obs) :
    f < s ∧ p_obs ≤ s := by
  have hpf : p_obs - f = π * (s - f) := by
    rw [hp_obs]
    unfold evidenceMass
    ring
  have hpf_pos : 0 < π * (s - f) := by
    rw [← hpf]
    exact sub_pos.mpr hfp
  have hsf_pos : 0 < s - f := pos_of_mul_pos_right hpf_pos hπ0
  have hdiff : s - p_obs = (1 - π) * (s - f) := by
    rw [hp_obs]
    unfold evidenceMass
    ring
  have hnn : 0 ≤ s - p_obs := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hπ1) hsf_pos.le
  exact ⟨sub_pos.mp hsf_pos, sub_nonneg.mp hnn⟩

/-- De-attenuated Rogan-Gladen prevalence lower bound: if `0 ≤ π`,
`p_obs = evidenceMass π s f`, `f < p_obs`, and `s ≤ s_max`, then
`(p_obs - f) / (s_max - f) ≤ π`. -/
theorem roganGladen_lower_bound {π s f p_obs s_max : K}
    (hπ0 : 0 ≤ π)
    (hp_obs : p_obs = evidenceMass π s f)
    (hfp : f < p_obs)
    (hdom : s ≤ s_max) :
    roganGladenPrevalence p_obs s_max f ≤ π := by
  have hpf : p_obs - f = π * (s - f) := by
    rw [hp_obs]
    unfold evidenceMass
    ring
  have hpf_pos : 0 < π * (s - f) := by
    rw [← hpf]
    exact sub_pos.mpr hfp
  have hsf_pos : 0 < s - f := pos_of_mul_pos_right hpf_pos hπ0
  have hsmax_pos : 0 < s_max - f := lt_of_lt_of_le hsf_pos (sub_le_sub_right hdom f)
  unfold roganGladenPrevalence
  rw [div_le_iff₀ hsmax_pos, hpf]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hdom f) hπ0

/-- Strictly positive sharp lower bound on the double-negative residual posterior
`bayesPosterior π (1 - s) (1 - f)` under sensitivity upper bound `s ≤ s_max < 1`. -/
theorem doubleNegativeResidual_lower_bound {π s f p_obs s_max : K}
    (hπ0 : 0 ≤ π)
    (hp_obs : p_obs = evidenceMass π s f)
    (hfp : f < p_obs) (hp1 : p_obs < 1)
    (hdom : s ≤ s_max) (hsmax1 : s_max < 1) :
    0 < doubleNegativeFloor p_obs s_max f ∧
    doubleNegativeFloor p_obs s_max f ≤ bayesPosterior π (1 - s) (1 - f) := by
  have hpf : p_obs - f = π * (s - f) := by
    rw [hp_obs]
    unfold evidenceMass
    ring
  have hpf_pos : 0 < π * (s - f) := by
    rw [← hpf]
    exact sub_pos.mpr hfp
  have hsf_pos : 0 < s - f := pos_of_mul_pos_right hpf_pos hπ0
  have hsmax_pos : 0 < s_max - f := lt_of_lt_of_le hsf_pos (sub_le_sub_right hdom f)
  have h1p_pos : 0 < 1 - p_obs := sub_pos.mpr hp1
  have h1smax_pos : 0 < 1 - s_max := sub_pos.mpr hsmax1
  have h1f_pos : 0 < 1 - f := sub_pos.mpr (lt_trans hfp hp1)
  have hfloor_pos : 0 < doubleNegativeFloor p_obs s_max f :=
    div_pos (mul_pos (sub_pos.mpr hfp) h1smax_pos) (mul_pos hsmax_pos h1p_pos)
  refine ⟨hfloor_pos, ?_⟩
  rw [doubleNegativeResidual_eq hp_obs]
  unfold doubleNegativeFloor
  rw [div_le_div_iff₀ (mul_pos hsmax_pos h1p_pos) h1p_pos]
  have hdiff :
      π * (1 - s) * ((s_max - f) * (1 - p_obs)) -
        (p_obs - f) * (1 - s_max) * (1 - p_obs) =
        π * (s_max - s) * (1 - f) * (1 - p_obs) := by
    rw [hpf]
    ring
  have hnn :
      0 ≤ π * (1 - s) * ((s_max - f) * (1 - p_obs)) -
        (p_obs - f) * (1 - s_max) * (1 - p_obs) := by
    rw [hdiff]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hπ0 (sub_nonneg.mpr hdom)) h1f_pos.le)
      h1p_pos.le
  exact sub_nonneg.mp hnn

/-- Sharpness of both the Rogan-Gladen prevalence floor and the double-negative
residual posterior floor: attained with exact equality at `s = s_max` and
`π = roganGladenPrevalence p_obs s_max f`. -/
theorem doubleNegativeResidual_floor_sharp {p_obs s_max f : K}
    (hfp : f < p_obs) (hps : p_obs ≤ s_max) (hsmax1 : s_max < 1) :
    ∃ π : K,
      0 < π ∧ π ≤ 1 ∧
      p_obs = evidenceMass π s_max f ∧
      π = roganGladenPrevalence p_obs s_max f ∧
      0 < doubleNegativeFloor p_obs s_max f ∧
      bayesPosterior π (1 - s_max) (1 - f) = doubleNegativeFloor p_obs s_max f := by
  have hden : 0 < s_max - f := sub_pos.mpr (lt_of_lt_of_le hfp hps)
  have h1p : 0 < 1 - p_obs := sub_pos.mpr (lt_of_le_of_lt hps hsmax1)
  have hfloor_pos : 0 < doubleNegativeFloor p_obs s_max f :=
    div_pos (mul_pos (sub_pos.mpr hfp) (sub_pos.mpr hsmax1)) (mul_pos hden h1p)
  have hp_eq : p_obs = evidenceMass (roganGladenPrevalence p_obs s_max f) s_max f := by
    unfold evidenceMass roganGladenPrevalence
    apply mul_right_cancel₀ hden.ne'
    calc
      p_obs * (s_max - f) = (p_obs - f) * s_max + ((s_max - f) - (p_obs - f)) * f := by ring
      _ = (p_obs - f) / (s_max - f) * (s_max - f) * s_max +
            ((s_max - f) - (p_obs - f) / (s_max - f) * (s_max - f)) * f := by
            rw [div_mul_cancel₀ (p_obs - f) hden.ne']
      _ = ((p_obs - f) / (s_max - f) * s_max +
            (1 - (p_obs - f) / (s_max - f)) * f) * (s_max - f) := by ring
  refine ⟨roganGladenPrevalence p_obs s_max f,
    div_pos (sub_pos.mpr hfp) hden,
    (div_le_one hden).mpr (sub_le_sub_right hps f),
    hp_eq, rfl, hfloor_pos, ?_⟩
  rw [doubleNegativeResidual_eq hp_eq]
  unfold roganGladenPrevalence doubleNegativeFloor
  rw [div_mul_eq_mul_div, div_div]

/-- Both de-attenuated floors are antitone in the assumed false-positive rate `f`. -/
theorem deattenuation_floors_anti_in_fpr {p_obs s_max f₁ f₂ : K}
    (hf : f₁ ≤ f₂) (hfp : f₂ < p_obs) (hps : p_obs ≤ s_max) (hsmax1 : s_max < 1) :
    roganGladenPrevalence p_obs s_max f₂ ≤ roganGladenPrevalence p_obs s_max f₁ ∧
    doubleNegativeFloor p_obs s_max f₂ ≤ doubleNegativeFloor p_obs s_max f₁ := by
  have h1 : 0 < s_max - f₁ := sub_pos.mpr (lt_of_le_of_lt hf (lt_of_lt_of_le hfp hps))
  have h2 : 0 < s_max - f₂ := sub_pos.mpr (lt_of_lt_of_le hfp hps)
  have h1p : 0 < 1 - p_obs := sub_pos.mpr (lt_of_le_of_lt hps hsmax1)
  have h1s : 0 < 1 - s_max := sub_pos.mpr hsmax1
  have hq : roganGladenPrevalence p_obs s_max f₂ ≤ roganGladenPrevalence p_obs s_max f₁ := by
    unfold roganGladenPrevalence
    rw [div_le_div_iff₀ h2 h1]
    have hdiff :
        (p_obs - f₁) * (s_max - f₂) - (p_obs - f₂) * (s_max - f₁) =
          (f₂ - f₁) * (s_max - p_obs) := by ring
    have hnn : 0 ≤ (p_obs - f₁) * (s_max - f₂) - (p_obs - f₂) * (s_max - f₁) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hps)
    exact sub_nonneg.mp hnn
  refine ⟨hq, ?_⟩
  unfold doubleNegativeFloor
  rw [div_le_div_iff₀ (mul_pos h2 h1p) (mul_pos h1 h1p)]
  have hdiff :
      (p_obs - f₁) * (1 - s_max) * ((s_max - f₂) * (1 - p_obs)) -
        (p_obs - f₂) * (1 - s_max) * ((s_max - f₁) * (1 - p_obs)) =
        (f₂ - f₁) * (s_max - p_obs) * (1 - s_max) * (1 - p_obs) := by ring
  have hnn :
      0 ≤ (p_obs - f₁) * (1 - s_max) * ((s_max - f₂) * (1 - p_obs)) -
        (p_obs - f₂) * (1 - s_max) * ((s_max - f₁) * (1 - p_obs)) := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hps)) h1s.le) h1p.le
  exact sub_nonneg.mp hnn

end Ordered

end RoganGladenDeattenuation

/-! ## Section 5: Asymmetric Binary Bayes Decision Cutoff and Finite-Channel TV Minimax Risk Floor -/

section AsymmetricBayesDecision

variable {K : Type*} [Field K]

/-- Posterior expected loss of binary action `act` given posterior probability `r`
of the positive state, false-positive loss `L_FP`, and false-negative loss `L_FN`. -/
def asymmetricExpectedLoss (r L_FP L_FN : K) (act : Bool) : K :=
  if act then (1 - r) * L_FP else r * L_FN

/-- Bayes-optimal posterior probability cutoff `L_FP / (L_FP + L_FN)` above which
acting (`act = true`) strictly minimizes expected loss. -/
def asymmetricCutoff (L_FP L_FN : K) : K :=
  L_FP / (L_FP + L_FN)

@[simp] theorem asymmetricExpectedLoss_true (r L_FP L_FN : K) :
    asymmetricExpectedLoss r L_FP L_FN true = (1 - r) * L_FP := by
  simp [asymmetricExpectedLoss]

@[simp] theorem asymmetricExpectedLoss_false (r L_FP L_FN : K) :
    asymmetricExpectedLoss r L_FP L_FN false = r * L_FN := by
  simp [asymmetricExpectedLoss]

/-- The Bayes cutoff equals the odds-to-probability image of the loss ratio `L_FP / L_FN`. -/
theorem asymmetricCutoff_eq_oddsToProb {L_FP L_FN : K}
    (hFN : L_FN ≠ 0) (hsum : L_FP + L_FN ≠ 0) :
    asymmetricCutoff L_FP L_FN = oddsToProb (L_FP / L_FN) :=
  probOdds_ratio hFN hsum

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- For positive losses `L_FP, L_FN > 0`, the asymmetric Bayes cutoff lies strictly in `(0, 1)`. -/
theorem asymmetricCutoff_mem_Ioo {L_FP L_FN : K} (hFP : 0 < L_FP) (hFN : 0 < L_FN) :
    asymmetricCutoff L_FP L_FN ∈ Set.Ioo (0 : K) 1 := by
  have hsum : 0 < L_FP + L_FN := add_pos hFP hFN
  rw [Set.mem_Ioo]
  refine ⟨div_pos hFP hsum, ?_⟩
  unfold asymmetricCutoff
  rw [div_lt_one hsum]
  exact lt_add_of_pos_right L_FP hFN

/-- Exact Bayes decision threshold when `0 < L_FP + L_FN`. -/
theorem asymmetric_action_optimal_iff_of_sum_pos {r L_FP L_FN : K}
    (hsum : 0 < L_FP + L_FN) :
    asymmetricExpectedLoss r L_FP L_FN true < asymmetricExpectedLoss r L_FP L_FN false ↔
      asymmetricCutoff L_FP L_FN < r := by
  simp only [asymmetricExpectedLoss_true, asymmetricExpectedLoss_false, asymmetricCutoff]
  rw [div_lt_iff₀ hsum]
  have hEq : r * (L_FP + L_FN) - L_FP = r * L_FN - (1 - r) * L_FP := by ring
  constructor
  · intro h
    have hpos : 0 < r * L_FN - (1 - r) * L_FP := sub_pos.mpr h
    rw [← hEq] at hpos
    exact sub_pos.mp hpos
  · intro h
    have hpos : 0 < r * (L_FP + L_FN) - L_FP := sub_pos.mpr h
    rw [hEq] at hpos
    exact sub_pos.mp hpos

/-- For positive asymmetric losses `L_FP, L_FN > 0`, acting (`act = true`) strictly
minimizes expected loss if and only if the posterior exceeds `asymmetricCutoff L_FP L_FN`. -/
theorem asymmetric_action_optimal_iff {r L_FP L_FN : K}
    (hFP : 0 < L_FP) (hFN : 0 < L_FN) :
    asymmetricExpectedLoss r L_FP L_FN true < asymmetricExpectedLoss r L_FP L_FN false ↔
      asymmetricCutoff L_FP L_FN < r :=
  asymmetric_action_optimal_iff_of_sum_pos (add_pos hFP hFN)

/-- Non-strict optimality: acting (`act = true`) achieves expected loss at most that of
abstaining (`act = false`) if and only if `asymmetricCutoff L_FP L_FN ≤ r`. -/
theorem asymmetric_action_le_iff {r L_FP L_FN : K}
    (hFP : 0 < L_FP) (hFN : 0 < L_FN) :
    asymmetricExpectedLoss r L_FP L_FN true ≤ asymmetricExpectedLoss r L_FP L_FN false ↔
      asymmetricCutoff L_FP L_FN ≤ r := by
  have hsum : 0 < L_FP + L_FN := add_pos hFP hFN
  simp only [asymmetricExpectedLoss_true, asymmetricExpectedLoss_false, asymmetricCutoff]
  rw [div_le_iff₀ hsum]
  have hEq : r * (L_FP + L_FN) - L_FP = r * L_FN - (1 - r) * L_FP := by ring
  constructor
  · intro h
    have hnn : 0 ≤ r * L_FN - (1 - r) * L_FP := sub_nonneg.mpr h
    rw [← hEq] at hnn
    exact sub_nonneg.mp hnn
  · intro h
    have hnn : 0 ≤ r * (L_FP + L_FN) - L_FP := sub_nonneg.mpr h
    rw [hEq] at hnn
    exact sub_nonneg.mp hnn

end Ordered

end AsymmetricBayesDecision

noncomputable section

section FiniteChannelBayesRisk

open Finset

/-- Expected asymmetric Bayes risk of a randomized decision rule `δ : Y → ℝ`
acting (`act = true`) with probability `δ y` upon observing `y : Y` through a finite
binary-input channel `W : Bool → Y → ℝ` under prior `π = P(θ = true)` and
asymmetric losses `(L_FP, L_FN)`. -/
def channelBayesRisk {Y : Type*} [Fintype Y] (π L_FP L_FN : ℝ)
    (W : Bool → Y → ℝ) (δ : Y → ℝ) : ℝ :=
  π * L_FN * (∑ y, W true y * (1 - δ y)) + (1 - π) * L_FP * (∑ y, W false y * δ y)

/-- Pointwise Bayes-optimal expected risk across observation alphabet `Y`. -/
def optimalChannelBayesRisk {Y : Type*} [Fintype Y] (π L_FP L_FN : ℝ)
    (W : Bool → Y → ℝ) : ℝ :=
  ∑ y, min (π * L_FN * W true y) ((1 - π) * L_FP * W false y)

/-- Deterministic Bayes-optimal threshold decision rule on observation alphabet `Y`. -/
def bayesOptimalRule {Y : Type*} (π L_FP L_FN : ℝ) (W : Bool → Y → ℝ) (y : Y) : ℝ :=
  if (1 - π) * L_FP * W false y < π * L_FN * W true y then 1 else 0

/-- Rewrite `channelBayesRisk` as a single sum over observations `y : Y`. -/
theorem channelBayesRisk_eq_sum {Y : Type*} [Fintype Y] (π L_FP L_FN : ℝ)
    (W : Bool → Y → ℝ) (δ : Y → ℝ) :
    channelBayesRisk π L_FP L_FN W δ =
      ∑ y, (π * L_FN * W true y * (1 - δ y) + (1 - π) * L_FP * W false y * δ y) := by
  unfold channelBayesRisk
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Every randomized or deterministic decision rule `δ : Y → [0, 1]` incurs Bayes risk
at least `optimalChannelBayesRisk π L_FP L_FN W`. -/
theorem optimalChannelBayesRisk_le {Y : Type*} [Fintype Y]
    (π L_FP L_FN : ℝ) (W : Bool → Y → ℝ) {δ : Y → ℝ}
    (hδ : ∀ y, 0 ≤ δ y ∧ δ y ≤ 1) :
    optimalChannelBayesRisk π L_FP L_FN W ≤ channelBayesRisk π L_FP L_FN W δ := by
  rw [channelBayesRisk_eq_sum]
  unfold optimalChannelBayesRisk
  apply Finset.sum_le_sum
  intro y _
  set a := π * L_FN * W true y
  set b := (1 - π) * L_FP * W false y
  have ha : min a b * (1 - δ y) ≤ a * (1 - δ y) :=
    mul_le_mul_of_nonneg_right (min_le_left a b) (sub_nonneg.mpr (hδ y).2)
  have hb : min a b * δ y ≤ b * δ y :=
    mul_le_mul_of_nonneg_right (min_le_right a b) (hδ y).1
  have hsum : min a b * (1 - δ y) + min a b * δ y = min a b := by ring
  linarith

/-- The deterministic Bayes-optimal rule takes values in `[0, 1]`. -/
theorem bayesOptimalRule_mem_Icc {Y : Type*} (π L_FP L_FN : ℝ)
    (W : Bool → Y → ℝ) (y : Y) :
    0 ≤ bayesOptimalRule π L_FP L_FN W y ∧ bayesOptimalRule π L_FP L_FN W y ≤ 1 := by
  unfold bayesOptimalRule
  by_cases h : (1 - π) * L_FP * W false y < π * L_FN * W true y
  · rw [ite_eq_left h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [ite_eq_right h]
    exact ⟨le_rfl, zero_le_one⟩

/-- Sharp attainment: `bayesOptimalRule` attains `optimalChannelBayesRisk` with equality. -/
theorem channelBayesRisk_bayesOptimalRule {Y : Type*} [Fintype Y]
    (π L_FP L_FN : ℝ) (W : Bool → Y → ℝ) :
    channelBayesRisk π L_FP L_FN W (bayesOptimalRule π L_FP L_FN W) =
      optimalChannelBayesRisk π L_FP L_FN W := by
  rw [channelBayesRisk_eq_sum]
  unfold optimalChannelBayesRisk bayesOptimalRule
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (1 - π) * L_FP * W false y < π * L_FN * W true y
  · simp only [ite_eq_left h, min_eq_right h.le]
    ring
  · simp only [ite_eq_right h, min_eq_left (le_of_not_gt h)]
    ring

/-- Pointwise-minimum overlap identity for any two finite distributions summing to `1`:
`∑ y, min (p₁ y) (p₀ y) = 1 - (1 / 2) * ∑ y, |p₁ y - p₀ y|`. -/
theorem sum_min_eq_one_sub_half_l1 {Y : Type*} [Fintype Y] {p₁ p₀ : Y → ℝ}
    (hp₁ : ∑ y, p₁ y = 1) (hp₀ : ∑ y, p₀ y = 1) :
    ∑ y, min (p₁ y) (p₀ y) = 1 - (1 / 2) * ∑ y, |p₁ y - p₀ y| := by
  have hpoint (y : Y) : min (p₁ y) (p₀ y) = (p₁ y + p₀ y - |p₁ y - p₀ y|) / 2 := by
    rcases le_total (p₁ y) (p₀ y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [hpoint]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp₁, hp₀]
  ring

/-- Channel overlap characterization: two nonnegative normalized rows overlap at some
output symbol if and only if their total variation distance
`(1 / 2) * ∑ y, |W true y - W false y|` is strictly below `1`. -/
theorem channel_overlap_iff_tv_lt_one {Y : Type*} [Fintype Y] {W : Bool → Y → ℝ}
    (hW_nonneg : ∀ θ y, 0 ≤ W θ y) (hW_sum : ∀ θ, ∑ y, W θ y = 1) :
    0 < 1 - (1 / 2) * ∑ y, |W true y - W false y| ↔
      ∃ y : Y, 0 < W true y ∧ 0 < W false y := by
  rw [← sum_min_eq_one_sub_half_l1 (hW_sum true) (hW_sum false)]
  constructor
  · intro h
    by_contra hno
    have hzero : ∀ y ∈ (univ : Finset Y), min (W true y) (W false y) = 0 := by
      intro y _
      have hw1 : 0 ≤ W true y := hW_nonneg true y
      have hw0 : 0 ≤ W false y := hW_nonneg false y
      rcases eq_or_lt_of_le hw1 with h1 | h1
      · rw [← h1, min_eq_left hw0]
      · rcases eq_or_lt_of_le hw0 with h0 | h0
        · rw [← h0, min_eq_right hw1]
        · exact (hno ⟨y, h1, h0⟩).elim
    rw [Finset.sum_eq_zero hzero] at h
    exact lt_irrefl 0 h
  · rintro ⟨y, h1, h0⟩
    have hle :
        min (W true y) (W false y) ≤ ∑ x : Y, min (W true x) (W false x) :=
      Finset.single_le_sum
        (fun x _ => le_min (hW_nonneg true x) (hW_nonneg false x))
        (mem_univ y)
    exact (lt_min h1 h0).trans_le hle

/-- **Le Cam / Total-Variation Minimax Risk Floor:**
For any prior `π ∈ [0, 1]`, nonnegative asymmetric losses `L_FP, L_FN ≥ 0`, and finite
binary-input channel `W : Bool → Y → ℝ`, optimal Bayes risk is bounded below by
`min (π * L_FN) ((1 - π) * L_FP) * (1 - (1 / 2) * ∑ y, |W true y - W false y|)`. -/
theorem tv_minimax_risk_floor {Y : Type*} [Fintype Y]
    {π L_FP L_FN : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hFP : 0 ≤ L_FP) (hFN : 0 ≤ L_FN)
    {W : Bool → Y → ℝ}
    (hW_nonneg : ∀ θ y, 0 ≤ W θ y) (hW_sum : ∀ θ, ∑ y, W θ y = 1) :
    min (π * L_FN) ((1 - π) * L_FP) * (1 - (1 / 2) * ∑ y, |W true y - W false y|) ≤
      optimalChannelBayesRisk π L_FP L_FN W := by
  rw [← sum_min_eq_one_sub_half_l1 (hW_sum true) (hW_sum false), Finset.mul_sum]
  unfold optimalChannelBayesRisk
  apply Finset.sum_le_sum
  intro y _
  have hw1 : 0 ≤ W true y := hW_nonneg true y
  have hw0 : 0 ≤ W false y := hW_nonneg false y
  have hmin_nn : 0 ≤ min (π * L_FN) ((1 - π) * L_FP) :=
    le_min (mul_nonneg hπ0 hFN) (mul_nonneg (sub_nonneg.mpr hπ1) hFP)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left (W true y) (W false y)) hmin_nn).trans
      (mul_le_mul_of_nonneg_right (min_le_left (π * L_FN) ((1 - π) * L_FP)) hw1)
  · exact (mul_le_mul_of_nonneg_left (min_le_right (W true y) (W false y)) hmin_nn).trans
      (mul_le_mul_of_nonneg_right (min_le_right (π * L_FN) ((1 - π) * L_FP)) hw0)

/-- Corollary: every randomized or deterministic rule `δ : Y → [0, 1]` incurs expected
Bayes risk at least the Le Cam / TV minimax floor. -/
theorem tv_minimax_risk_floor_le_channelBayesRisk {Y : Type*} [Fintype Y]
    {π L_FP L_FN : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hFP : 0 ≤ L_FP) (hFN : 0 ≤ L_FN)
    {W : Bool → Y → ℝ}
    (hW_nonneg : ∀ θ y, 0 ≤ W θ y) (hW_sum : ∀ θ, ∑ y, W θ y = 1)
    {δ : Y → ℝ} (hδ : ∀ y, 0 ≤ δ y ∧ δ y ≤ 1) :
    min (π * L_FN) ((1 - π) * L_FP) * (1 - (1 / 2) * ∑ y, |W true y - W false y|) ≤
      channelBayesRisk π L_FP L_FN W δ :=
  (tv_minimax_risk_floor hπ0 hπ1 hFP hFN hW_nonneg hW_sum).trans
    (optimalChannelBayesRisk_le π L_FP L_FN W hδ)

/-- Sharpness of the TV minimax risk floor under balanced weighted stakes
`π * L_FN = (1 - π) * L_FP`. -/
theorem optimalChannelBayesRisk_eq_tv_floor_of_balanced {Y : Type*} [Fintype Y]
    {π L_FP L_FN : ℝ} (hπ0 : 0 ≤ π) (hFN : 0 ≤ L_FN)
    (hbal : π * L_FN = (1 - π) * L_FP)
    {W : Bool → Y → ℝ} (hW_sum : ∀ θ, ∑ y, W θ y = 1) :
    optimalChannelBayesRisk π L_FP L_FN W =
      (π * L_FN) * (1 - (1 / 2) * ∑ y, |W true y - W false y|) := by
  rw [← sum_min_eq_one_sub_half_l1 (hW_sum true) (hW_sum false), Finset.mul_sum]
  unfold optimalChannelBayesRisk
  apply Finset.sum_congr rfl
  intro y _
  rw [← hbal]
  rcases le_total (W true y) (W false y) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (mul_nonneg hπ0 hFN))]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (mul_nonneg hπ0 hFN))]

/-- Canonical `2 x 2` binary diagnostic channel kernel `Bool → Bool → ℝ` with
sensitivity `s` and false-positive rate `f`. -/
def binaryChannelKernel (s f : ℝ) (θ obs : Bool) : ℝ :=
  match θ, obs with
  | true, true => s
  | true, false => 1 - s
  | false, true => f
  | false, false => 1 - f

/-- The `2 x 2` binary diagnostic channel has nonnegative entries for `s, f ∈ [0, 1]`. -/
theorem binaryChannelKernel_nonneg {s f : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (θ obs : Bool) :
    0 ≤ binaryChannelKernel s f θ obs := by
  cases θ <;> cases obs <;> dsimp only [binaryChannelKernel] <;> linarith

/-- Each row of `binaryChannelKernel s f` sums to `1`. -/
theorem binaryChannelKernel_sum (s f : ℝ) (θ : Bool) :
    ∑ obs : Bool, binaryChannelKernel s f θ obs = 1 := by
  cases θ <;> (rw [Fintype.sum_bool]; dsimp only [binaryChannelKernel]; ring)

/-- Exact total variation distance `(1 / 2) * ∑ obs, |W true obs - W false obs|`
of `binaryChannelKernel s f` equals `|s - f|`. -/
theorem half_l1_binaryChannelKernel (s f : ℝ) :
    (1 / 2) * ∑ obs : Bool,
        |binaryChannelKernel s f true obs - binaryChannelKernel s f false obs| = |s - f| := by
  rw [Fintype.sum_bool]
  dsimp only [binaryChannelKernel]
  have h : (1 - s) - (1 - f) = -(s - f) := by ring
  rw [h, abs_neg]
  ring

end FiniteChannelBayesRisk

end

noncomputable section

open FiniteProbabilityAndTilting
open scoped BigOperators

/-- Eligible mimics enter when the offered incentive reaches their cost. Genuine participants
always enter. The two masses allow arbitrary prior odds. -/
structure ThresholdMimicPool (I : Type*) [Fintype I] where
  genuine : ℝ
  potential : ℝ
  genuine_pos : 0 < genuine
  potential_pos : 0 < potential
  law : FiniteLaw ℝ I
  cost : I → ℝ

namespace ThresholdMimicPool

variable {I : Type*} [Fintype I] (P : ThresholdMimicPool I)

def prior : ℝ := P.genuine / (P.genuine + P.potential)
def mimicRate (t : ℝ) : ℝ := eventProb P.law (fun i => P.cost i ≤ t)
def purity (t : ℝ) : ℝ := P.genuine / (P.genuine + P.potential * P.mimicRate t)
def channel (t : ℝ) := binaryChannelKernel 1 (P.mimicRate t)

theorem mimicRate_mem (t : ℝ) : P.mimicRate t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨eventProb_nonneg _ _, eventProb_le_one _ _⟩

theorem mimicRate_mono : Monotone P.mimicRate := by
  intro a b hab
  unfold mimicRate eventProb
  apply Finset.sum_le_sum
  intro i _
  by_cases h : P.cost i ≤ a
  · simp [h, h.trans hab]
  · by_cases k : P.cost i ≤ b <;> simp [h, k, P.law.nonneg i]

end ThresholdMimicPool

theorem thresholdMimicPool_channel_degradation {I : Type*} [Fintype I] (P : ThresholdMimicPool I)
    (a b : ℝ) (incentive : a ≤ b) :
    let tv := fun t => (1/2 : ℝ) * ∑ y, |P.channel t true y - P.channel t false y|
    let floor := fun t => min P.prior (1-P.prior) * (1-tv t)
    (∀ t, P.purity t = bayesPosterior P.prior 1 (P.mimicRate t)) ∧
    P.purity b ≤ P.purity a ∧ tv a - tv b = P.mimicRate b - P.mimicRate a ∧
    tv b ≤ tv a ∧ floor a ≤ floor b ∧ floor b ≤ optimalChannelBayesRisk P.prior 1 1 (P.channel b) ∧
    (P.mimicRate a < P.mimicRate b → tv b < tv a ∧ floor a < floor b) := by
  dsimp only
  have total := add_pos P.genuine_pos P.potential_pos
  have priorPos : 0 < P.prior := div_pos P.genuine_pos total
  have priorLt : P.prior < 1 := (div_lt_one total).mpr (lt_add_of_pos_right _ P.potential_pos)
  have mass (t) := add_pos_of_pos_of_nonneg P.genuine_pos
    (mul_nonneg P.potential_pos.le (P.mimicRate_mem t).1)
  have grow := P.mimicRate_mono incentive
  have tv (t : ℝ) : (1/2 : ℝ) * ∑ y, |P.channel t true y - P.channel t false y| = 1-P.mimicRate t :=
    (half_l1_binaryChannelKernel 1 _).trans (abs_of_nonneg (sub_nonneg.mpr (P.mimicRate_mem t).2))
  simp only [tv, sub_sub_cancel]
  have priorCompl : 1-P.prior = P.potential/(P.genuine+P.potential) := by
    unfold ThresholdMimicPool.prior
    field_simp
    ring
  refine ⟨fun t => ?_, ?_, by ring, by linarith,
    mul_le_mul_of_nonneg_left grow (le_min priorPos.le (sub_nonneg.mpr priorLt.le)), ?_, fun h => ?_⟩
  · unfold ThresholdMimicPool.purity bayesPosterior evidenceMass
    rw [priorCompl, ThresholdMimicPool.prior, mul_one]
    field_simp [total.ne', (mass t).ne']
  · exact div_le_div_of_nonneg_left P.genuine_pos.le (mass a)
      (add_le_add_right (mul_le_mul_of_nonneg_left grow P.potential_pos.le) _)
  · have h := tv_minimax_risk_floor (π := P.prior) (L_FP := 1) (L_FN := 1) priorPos.le priorLt.le
      zero_le_one zero_le_one (binaryChannelKernel_nonneg zero_le_one le_rfl
        (P.mimicRate_mem b).1 (P.mimicRate_mem b).2) (binaryChannelKernel_sum 1 (P.mimicRate b))
    change _ ≤ optimalChannelBayesRisk _ _ _ (P.channel b) at h
    simpa only [mul_one, half_l1_binaryChannelKernel, abs_of_nonneg
      (sub_nonneg.mpr (P.mimicRate_mem b).2), sub_sub_cancel] using h
  · exact ⟨by linarith, mul_lt_mul_of_pos_left h (lt_min priorPos (sub_pos.mpr priorLt))⟩

/-- With equal priors and unit losses, distinguishing a candidate from the Gibbs optimizer
has optimal risk one half exactly at zero variational gap. -/
theorem chance_risk_iff_zero_gibbs_gap {Y : Type*} [Fintype Y] (p q : FiniteLaw ℝ Y)
    (S : Y → ℝ) (β : ℝ) (support : ∀ i, 0 < q.prob i → 0 < p.prob i) :
    let W := fun (b : Bool) => if b then q.prob else (tiltedLaw p S β).prob
    optimalChannelBayesRisk (1/2) 1 1 W = 1/2 ↔
      klNats q.prob p.prob - β * expectation q S + Real.log (partitionZ p S β) = 0 := by
  let W := fun (b : Bool) => if b then q.prob else (tiltedLaw p S β).prob
  have rows (b) : ∑ y, W b y = 1 := by cases b <;> first | exact q.sum_one | exact (tiltedLaw p S β).sum_one
  have risk := optimalChannelBayesRisk_eq_tv_floor_of_balanced (π := (1/2 : ℝ)) (L_FP := 1)
    (L_FN := 1) (by norm_num) zero_le_one (by norm_num) rows
  change optimalChannelBayesRisk _ _ _ W = 1/2 ↔ _
  rw [risk, gibbs_variational_eq_zero_iff p q S β support, ← tvDist_eq_zero_iff]
  change 1/2 * 1 * (1 - tvDist q.prob (tiltedLaw p S β).prob) = 1/2 ↔ _
  constructor <;> intro h <;> linarith

end

end DDF.Foundations.BinaryChannelAndBayesDecision
