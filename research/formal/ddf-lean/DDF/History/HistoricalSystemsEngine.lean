/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.CausalGraphsAndProvenance
import Mathlib.Probability.Independence.Basic

/-!
# Shared historical systems engine

Collects reusable probabilistic and provenance machinery shared across the historical
inference, stratigraphy, demography, and textual-transmission modules of systems theology:

1. Product Bernoulli report laws (`reportLaw`, `reportAffirms`, `reportLaw_spec`) on an
   arbitrary finite index type `ι`.
2. Exponential likelihood-ratio growth (`base_gt_one`), strict overcounting whenever
   documents share sources (`distinct_sources_strict_overcount`), and the strict
   posterior-confidence ladder in the count of distinct independent sources
   (`oddsToConfidence`, `distinct_source_confidence_ladder`).
3. Nested conditioning chain factorization (`nested_step_mass`, `nested_chain_mass`),
   unifying archaeological detection recovery and multi-generational segment survival.
-/

namespace DDF.History.HistoricalSystemsEngine

open MeasureTheory ProbabilityTheory Set
open DDF.Foundations.ProbabilityAndBayesianInference
open scoped ENNReal BigOperators

noncomputable section

/-- An informative fallible witness (`1 / 2 < p < 1`) has single-report Bayes factor
strictly greater than one. -/
theorem base_gt_one {p : ℝ} (better : 1 / 2 < p) (fallible : p < 1) :
    1 < p / (1 - p) :=
  (one_lt_div (sub_pos.mpr fallible)).2 (by linarith)

/-! ## Product Bernoulli report laws -/

/-- Independent Bernoulli report law on an arbitrary finite index type `ι`. -/
def reportLaw (ι : Type*) [Fintype ι] (p : unitInterval) : Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => bernoulliMeasure true false p)

/-- The event that coordinate `i` of a binary report register affirms. -/
def reportAffirms {ι : Type*} (i : ι) : Set (ι → Bool) :=
  {record | record i = true}

theorem measurableSet_reportAffirms {ι : Type*} (i : ι) :
    MeasurableSet (reportAffirms i) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i)

theorem reportLaw_cylinder {ι : Type*} [Fintype ι] (p : unitInterval) (s : Finset ι) :
    reportLaw ι p (⋂ i ∈ s, reportAffirms i) = (unitInterval.toNNReal p : ℝ≥0∞) ^ s.card := by
  have hshape : (⋂ i ∈ s, reportAffirms i) = (s : Set ι).pi (fun _ => {true}) := by
    ext x
    simp [reportAffirms, Set.mem_pi]
  rw [reportLaw, hshape, Measure.pi_pi_finset]
  simp

theorem reportLaw_marginal {ι : Type*} [Fintype ι] (p : unitInterval) (i : ι) :
    reportLaw ι p (reportAffirms i) = (unitInterval.toNNReal p : ℝ≥0∞) := by
  simpa using reportLaw_cylinder p {i}

/-- Complete specification of `reportLaw`: probability normalization, joint independence
and measurability of coordinate affirmations, and common affirmative marginal `p.val`. -/
theorem reportLaw_spec (ι : Type*) [Fintype ι] (p : unitInterval) :
    IsProbabilityMeasure (reportLaw ι p) ∧
    iIndepSet (reportAffirms (ι := ι)) (reportLaw ι p) ∧
    (∀ i : ι, MeasurableSet (reportAffirms i)) ∧
    ∀ i : ι, (reportLaw ι p).real (reportAffirms i) = p.val := by
  refine ⟨by unfold reportLaw; infer_instance, ?_, measurableSet_reportAffirms, ?_⟩
  · apply (iIndepSet_iff_meas_biInter measurableSet_reportAffirms).2
    intro s
    simp [reportLaw_cylinder, reportLaw_marginal]
  · intro i
    rw [measureReal_def, reportLaw_marginal]
    rfl

/-! ## Distinct-source overcounting and confidence ladder -/

/-- Counting documents instead of distinct independent sources strictly overstates
the exponential Bayes factor whenever the source map is not injective on `s`. -/
theorem distinct_sources_strict_overcount {ι Source : Type*} [DecidableEq Source]
    (s : Finset ι) (source : ι → Source) {p : ℝ} (better : 1 / 2 < p) (hp : p < 1)
    (shared : ¬ Set.InjOn source s) :
    (p / (1 - p)) ^ (s.image source).card < (p / (1 - p)) ^ s.card := by
  have hlt : (s.image source).card < s.card :=
    lt_of_le_of_ne Finset.card_image_le (fun h => shared (Finset.card_image_iff.mp h))
  exact pow_right_strictMono₀ (base_gt_one better hp) hlt

/-- Convert prior odds and a multiplicative Bayes factor to posterior confidence. -/
def oddsToConfidence (prior factor : ℝ) : ℝ :=
  (prior * factor) / (1 + prior * factor)

theorem oddsToConfidence_strictMono {prior a b : ℝ} (hp : 0 < prior)
    (ha : 0 ≤ a) (hab : a < b) :
    oddsToConfidence prior a < oddsToConfidence prior b := by
  unfold oddsToConfidence
  have hb : 0 < b := ha.trans_lt hab
  have d1 : 0 < 1 + prior * a := by nlinarith
  have d2 : 0 < 1 + prior * b := by nlinarith
  rw [div_lt_div_iff₀ d1 d2]
  nlinarith

/-- Under any positive prior odds and informative fallible calibration (`1 / 2 < p < 1`),
posterior confidence is strictly increasing in the count of distinct independent sources. -/
theorem distinct_source_confidence_ladder {prior p : ℝ}
    (hprior : 0 < prior) (better : 1 / 2 < p) (hp : p < 1) {m n : ℕ} :
    oddsToConfidence prior ((p / (1 - p)) ^ m) <
      oddsToConfidence prior ((p / (1 - p)) ^ n) ↔ m < n := by
  have hb : 1 < p / (1 - p) := base_gt_one better hp
  have hpos : 0 < p / (1 - p) := zero_lt_one.trans hb
  constructor
  · intro hlt
    by_contra hge
    have hle : n ≤ m := Nat.not_lt.mp hge
    rcases hle.eq_or_lt with rfl | hnm
    · exact lt_irrefl _ hlt
    · have hpow : (p / (1 - p)) ^ n < (p / (1 - p)) ^ m := pow_right_strictMono₀ hb hnm
      exact lt_asymm hlt (oddsToConfidence_strictMono hprior (pow_nonneg hpos.le n) hpow)
  · intro hmn
    exact oddsToConfidence_strictMono hprior (pow_nonneg hpos.le m)
      (pow_right_strictMono₀ hb hmn)

/-! ## Nested conditioning chains -/

/-- Single nested conditioning step: for `inner ⊆ outer` with `outer` measurable,
`μ.real inner = μ.real outer * (μ[inner | outer]).toReal`. -/
theorem nested_step_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {outer inner : Set Ω} (houter : MeasurableSet outer) (within : inner ⊆ outer) :
    μ.real inner = μ.real outer * (μ[inner | outer]).toReal := by
  have h := congrArg ENNReal.toReal (cond_mul_eq_inter houter inner μ)
  rw [inter_eq_right.mpr within, ENNReal.toReal_mul] at h
  change (μ[inner | outer]).toReal * μ.real outer = μ.real inner at h
  rw [mul_comm] at h
  exact h.symm

/-- Exact real mass along a descending nested chain `chain (k + 1) ⊆ chain k`:
the mass at depth `g` equals the initial mass times the product of step-wise
conditional probabilities. -/
theorem nested_chain_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (chain : ℕ → Set Ω) (g : ℕ)
    (meas : ∀ k < g, MeasurableSet (chain k))
    (nested : ∀ k < g, chain (k + 1) ⊆ chain k) :
    μ.real (chain g) =
      μ.real (chain 0) * ∏ k ∈ Finset.range g, (μ[chain (k + 1) | chain k]).toReal := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [nested_step_mass μ (meas g (Nat.lt_succ_self g)) (nested g (Nat.lt_succ_self g)),
      ih (fun k hk => meas k (Nat.lt_succ_of_lt hk))
         (fun k hk => nested k (Nat.lt_succ_of_lt hk)),
      Finset.prod_range_succ, mul_assoc]

end

end DDF.History.HistoricalSystemsEngine
