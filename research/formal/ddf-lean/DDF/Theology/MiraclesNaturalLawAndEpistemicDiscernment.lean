import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.History.HistoricalInferenceAndBayesianTestimony
import Mathlib

/-!
# Miracles, natural law, and epistemic discernment

Let the miracle hypothesis and its ordinary alternative be complements. Past experience
enters through the prior. The two likelihoods describe the same observable record under
those alternatives. A record may be a whole archive, including dependencies among reports.

The balance of testimony compares the two joint masses. Normalization gives the posterior
probability, while their ratio gives its odds. Extended odds retain the value infinity at
certainty. A real Bayes factor is used only when the ordinary likelihood is positive.
-/

namespace DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment

open MeasureTheory ProbabilityTheory Set
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness
open DDF.History.HistoricalInferenceAndBayesianTestimony
open scoped ENNReal

noncomputable section

/-! ## Complementary hypotheses and conditioning -/

/-- Total probability of a record with likelihoods `a` under the miracle and
`b` under its ordinary alternative, at prior miracle probability `p`. -/
def evidenceMass (p a b : unitInterval) : ℝ :=
  p.val * a.val + (1 - p.val) * b.val

/-- The miracle's share of the probability mass of an observable record. -/
def posterior (p a b : unitInterval) (seen : 0 < evidenceMass p a b) : unitInterval :=
  ⟨p.val * a.val / evidenceMass p a b,
    div_nonneg (mul_nonneg p.property.1 a.property.1) seen.le,
    (div_le_one seen).2 (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr p.property.2) b.property.1))⟩

/-- Odds in the extended nonnegative reals, including zero and certainty. -/
def odds (p : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal p.val / ENNReal.ofReal (1 - p.val)

/-- The two posterior shares have the same normalizing mass. -/
theorem posterior_complement (p a b : unitInterval) (seen : 0 < evidenceMass p a b) :
    1 - (posterior p a b seen).val = (1 - p.val) * b.val / evidenceMass p a b := by
  change 1 - _ / _ = _
  rw [sub_div' seen.ne']
  congr 1
  unfold evidenceMass
  ring

/-- The odds form of Hume's balance. Either likelihood can vanish, and a prior can
be an endpoint. Positive evidence mass is the only support condition. -/
theorem hume_balance (p a b : unitInterval) (seen : 0 < evidenceMass p a b) :
    odds (posterior p a b seen) =
      odds p * (ENNReal.ofReal a.val / ENNReal.ofReal b.val) := by
  unfold odds
  rw [posterior_complement]
  change ENNReal.ofReal (p.val * a.val / _) / _ = _
  rw [ENNReal.ofReal_div_of_pos seen, ENNReal.ofReal_div_of_pos seen]
  have nz := (ENNReal.ofReal_pos.mpr seen).ne'
  rw [div_eq_mul_inv (ENNReal.ofReal (p.val * a.val)),
    div_eq_mul_inv (ENNReal.ofReal ((1 - p.val) * b.val)),
    ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr nz),
    ENNReal.ofReal_mul p.property.1, ENNReal.ofReal_mul (sub_nonneg.mpr p.property.2)]
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top)]
  ac_rfl

/-- A majority has odds above one, including when the majority is unanimous. -/
theorem odds_above_one_iff (p : unitInterval) : 1 < odds p ↔ 1 / 2 < p.val := by
  rw [odds, ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.one_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    one_mul, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr p.property.2)]
  constructor <;> intro h <;> linarith

section Events

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measure's probability for an event, as a value in the closed unit interval. -/
def eventProbability (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] (E : Set Ω) : unitInterval :=
  ⟨μ.real E, ENNReal.toReal_nonneg, measureReal_le_one⟩

/-- The scalar update computes the actual conditional probability under any probability
law. Total probability supplies the normalizer even if one hypothesis has prior zero. -/
theorem posterior_from_joint_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M E : Set Ω} (hM : MeasurableSet M) (hE : MeasurableSet E) (observed : μ E ≠ 0) :
    let p := eventProbability μ M
    let a := eventProbability μ[|M] E
    let b := eventProbability μ[|Mᶜ] E
    ∃ seen : 0 < evidenceMass p a b,
      evidenceMass p a b = μ.real E ∧ (posterior p a b seen).val = (μ[M | E]).toReal := by
  dsimp only
  have total := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := E) hM μ)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at total
  simp only [ENNReal.toReal_mul] at total
  have mass : evidenceMass (eventProbability μ M) (eventProbability μ[|M] E)
      (eventProbability μ[|Mᶜ] E) = μ.real E := by
    unfold evidenceMass eventProbability
    rw [← probReal_compl_eq_one_sub hM]
    simpa only [measureReal_def, mul_comm] using total
  have pos := ENNReal.toReal_pos observed (measure_ne_top μ E)
  refine ⟨mass ▸ pos, mass, ?_⟩
  change μ.real M * (μ[E | M]).toReal / _ = _
  rw [mass, cond_eq_inv_mul_cond_mul hE hM, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv, measureReal_def, measureReal_def]
  ac_rfl

/-- A null miracle event stays null after any observable testimony, including a
joint record of any finite length. No independence or likelihood bound is needed. -/
theorem null_prior_barrier (μ : Measure Ω) {M E : Set Ω} (hM : MeasurableSet M)
    (nullPrior : μ M = 0) : μ[M | E] = 0 := by
  rw [cond_apply' hM, measure_mono_null inter_subset_right nullPrior, mul_zero]

end Events

/-! ## The exact evidential burden -/

/-- The sign of the posterior's departure from one half is the sign of the joint
mass difference. This form also covers evidence exclusive to either hypothesis. -/
theorem posterior_margin (p a b : unitInterval) (seen : 0 < evidenceMass p a b) :
    (2 * (posterior p a b seen).val - 1) * evidenceMass p a b =
      p.val * a.val - (1 - p.val) * b.val := by
  change (2 * (_ / _) - 1) * _ = _
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ seen.ne', one_mul]
  unfold evidenceMass
  ring

/-- No infinite evidential hurdle remains at a positive prior. This comparison
also covers an infinite factor when the ordinary alternative excludes the record. -/
theorem hume_positive_prior_threshold (p a b : unitInterval) (hp : 0 < p.val)
    (seen : 0 < evidenceMass p a b) :
    1 < odds (posterior p a b seen) ↔
      ENNReal.ofReal ((1 - p.val) / p.val) < ENNReal.ofReal a.val / ENNReal.ofReal b.val := by
  have cost := div_nonneg (sub_nonneg.mpr p.property.2) hp.le
  rw [odds_above_one_iff, ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul cost,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg cost b.property.1)]
  change 1 / 2 < _ / evidenceMass p a b ↔ _
  rw [lt_div_iff₀ seen, div_mul_eq_mul_div₀ (1 - p.val) b.val p.val, div_lt_iff₀ hp]
  unfold evidenceMass
  constructor <;> intro h <;> linarith only [h]

/-- A positive prior imposes the finite hurdle `(1-p)/p`. Equality gives an
exact tie. A factor below the hurdle leaves a strict posterior minority. -/
theorem discernment_thresholds (p a b : unitInterval) (hp : 0 < p.val)
    (hb : 0 < b.val) (seen : 0 < evidenceMass p a b) :
    (1 < odds (posterior p a b seen) ↔ (1 - p.val) / p.val < factor a b hb) ∧
    ((posterior p a b seen).val = 1 / 2 ↔ factor a b hb = (1 - p.val) / p.val) ∧
    ((posterior p a b seen).val < 1 / 2 ↔ factor a b hb < (1 - p.val) / p.val) := by
  rw [odds_above_one_iff]
  change (1 / 2 < _ / _ ↔ _ < a.val / b.val) ∧
    (_ / _ = 1 / 2 ↔ a.val / b.val = _) ∧ (_ / _ < 1 / 2 ↔ a.val / b.val < _)
  rw [lt_div_iff₀ seen, div_eq_iff seen.ne', div_lt_iff₀ seen,
    div_lt_div_iff₀ hp hb, div_eq_div_iff hb.ne' hp.ne', div_lt_div_iff₀ hb hp]
  unfold evidenceMass
  constructor
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> constructor <;> intro h <;> linarith only [h]

/-- For an interior prior the minority cutoff is literally the reciprocal of the
prior odds. The factor can be greater than one and still fall below that cutoff. -/
theorem below_reciprocal_prior_odds (p a b : unitInterval) (hp : 0 < p.val)
    (interior : p.val < 1) (hb : 0 < b.val)
    (weak : factor a b hb < 1 / (p.val / (1 - p.val))) :
    ∃ seen : 0 < evidenceMass p a b, (posterior p a b seen).val < 1 / 2 := by
  have seen := add_pos_of_nonneg_of_pos (mul_nonneg hp.le a.property.1)
    (mul_pos (sub_pos.mpr interior) hb)
  refine ⟨seen, (discernment_thresholds p a b hp hb seen).2.2.mpr ?_⟩
  simpa only [one_div, inv_div] using weak

/-- For a finite history, each report is assessed conditional on its predecessors.
The product of these factors is below the hurdle exactly when conditioning on the
whole record gives a minority. Both hypotheses support the record in this formula. -/
theorem finite_history_minority_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : Set Ω} (es : List (Set Ω)) (h : SupportedHistory μ M Mᶜ es) :
    (μ[M | jointEvidence es]).toReal < 1 / 2 ↔
      ((sequentialBayesFactors μ es h).map Subtype.val).prod < (1 - μ.real M) / μ.real M := by
  let E := jointEvidence es
  have possible : μ E ≠ 0 := (measure_pos_of_superset inter_subset_right h.right_joint).ne'
  have : IsProbabilityMeasure μ[|E] := cond_isProbabilityMeasure possible
  have rival : 0 < (μ[Mᶜ | E]).toReal := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [cond_apply' h.right_measurable, inter_comm E]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E)) h.right_joint
  have priorPos {S : Set Ω} (joint : μ (S ∩ E) ≠ 0) : 0 < (μ S).toReal :=
    ENNReal.toReal_pos (measure_pos_of_superset inter_subset_left joint).ne' (measure_ne_top μ S)
  have total := probReal_add_probReal_compl (μ := μ[|E]) h.left_measurable
  change (μ[M | E]).toReal + (μ[Mᶜ | E]).toReal = 1 at total
  rw [← probReal_compl_eq_one_sub h.left_measurable]
  calc
    (μ[M | E]).toReal < 1 / 2 ↔ (μ[M | E]).toReal < (μ[Mᶜ | E]).toReal := by
      constructor <;> intro bound <;> linarith only [bound, total]
    _ ↔ (μ[M | E]).toReal / (μ[Mᶜ | E]).toReal < 1 := (div_lt_one rival).symm
    _ ↔ _ := by
      dsimp only [E, measureReal_def]
      rw [← sequentialBayesFactors_eq_conditional_odds μ es h, PosteriorOdds, div_mul_eq_mul_div,
        div_lt_one (priorPos h.right_joint), lt_div_iff₀ (priorPos h.left_joint), mul_comm]

/-- Every positive prior can be overcome by a finite, fallible test. Sensitivity
one half and false-positive probability `p/2` give a factor of `1/p`. Conversely,
the existence of any such majority rules out a zero prior. -/
theorem positive_prior_iff_attainable_majority (p : unitInterval) :
    0 < p.val ↔ ∃ (a b : unitInterval) (hb : 0 < b.val) (seen : 0 < evidenceMass p a b),
      0 < a.val ∧ a.val < 1 ∧ b.val < 1 ∧ factor a b hb = 1 / p.val ∧
        1 < odds (posterior p a b seen) := by
  constructor
  · intro hp
    let a : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let b : unitInterval := ⟨p.val / 2, by constructor <;> linarith [p.property.2]⟩
    have ha : 0 < a.val := by norm_num [a]
    have hb : 0 < b.val := by dsimp [b]; linarith
    have seen : 0 < evidenceMass p a b := add_pos_of_pos_of_nonneg (mul_pos hp ha)
      (mul_nonneg (sub_nonneg.mpr p.property.2) hb.le)
    have weight : factor a b hb = 1 / p.val := by
      change (1 / 2) / (p.val / 2) = _
      field_simp
    refine ⟨a, b, hb, seen, ha, by norm_num [a], ?_, weight,
      (discernment_thresholds p a b hp hb seen).1.mpr ?_⟩
    · dsimp [b]
      linarith [p.property.2]
    · rw [weight, div_lt_div_iff_of_pos_right hp]
      linarith
  · rintro ⟨a, b, _, seen, _, _, _, _, majority⟩
    by_contra! hz
    have zero := le_antisymm hz p.property.1
    have high := (odds_above_one_iff _).mp majority
    norm_num [posterior, zero] at high

/-- Any desired posterior is realized at each interior prior. The two rates
`t(1-p)` and `p(1-t)` make the evidence mass independent of the target `t`. -/
theorem realize_target_posterior (p t : unitInterval) (hp : 0 < p.val) (hq : p.val < 1) :
    ∃ (a b : unitInterval) (seen : 0 < evidenceMass p a b),
      evidenceMass p a b = p.val * (1 - p.val) ∧ posterior p a b seen = t := by
  let a := t * unitInterval.symm p
  let b := p * unitInterval.symm t
  have mass : evidenceMass p a b = p.val * (1 - p.val) := by
    change p.val * (t.val * (1 - p.val)) + (1 - p.val) * (p.val * (1 - t.val)) = _
    ring
  have seen : 0 < evidenceMass p a b := mass ▸ mul_pos hp (sub_pos.mpr hq)
  refine ⟨a, b, seen, mass, Subtype.ext ?_⟩
  change p.val * (t.val * (1 - p.val)) / evidenceMass p a b = t.val
  rw [div_eq_iff seen.ne', mass]
  ring

/-! ## Corroboration and common sources -/

/-- Probability of a unanimous affirmative record in the independent interview law. -/
def interviewRate (s : unitInterval) (n : ℕ) : unitInterval :=
  haveI := (interviewLaw_spec s n).1
  eventProbability (interviewLaw s n) (allAffirm n)

/-- Probability of the same record when all documents faithfully copy one source. -/
def copiedRate (s : unitInterval) (n : ℕ) : unitInterval :=
  haveI : IsProbabilityMeasure (literaryLaw s n) := by unfold literaryLaw; infer_instance
  eventProbability (literaryLaw s n) (allAffirm n)

/-- Every sufficiently large unanimous panel of independent, better-than-chance
interviewees crosses the hurdle for any fixed positive prior. The quantifier ranges
over panel sizes. It is the factor conditional on unanimity that grows. -/
theorem independent_unanimity_eventually_crosses (p s : unitInterval) (hp : 0 < p.val)
    (better : 1 / 2 < s.val) (fallible : s.val < 1) :
    ∀ᶠ n in Filter.atTop, ∃ seen : 0 < evidenceMass p (interviewRate s n)
        (interviewRate (unitInterval.symm s) n),
      1 < odds (posterior p (interviewRate s n) (interviewRate (unitInterval.symm s) n) seen) := by
  have grows := (corroboration_growth s better fallible).2
  filter_upwards [grows.eventually_gt_atTop ((1 - p.val) / p.val)] with n exceeds
  have affirmative : 0 < (interviewRate s n).val := by
    change 0 < (interviewLaw s n).real (allAffirm n)
    rw [interview_likelihood]
    exact pow_pos (by linarith) _
  have ordinary := interview_support s fallible n
  have seen : 0 < evidenceMass p (interviewRate s n) (interviewRate (unitInterval.symm s) n) :=
    add_pos_of_pos_of_nonneg (mul_pos hp affirmative)
      (mul_nonneg (sub_nonneg.mpr p.property.2) ordinary.le)
  exact ⟨seen, (discernment_thresholds _ _ _ hp ordinary seen).1.mpr exceeds⟩

/-- Any nonempty register of faithful copies has the same likelihood as its source
under each hypothesis. Consequently it gives exactly the source posterior. -/
theorem copies_preserve_posterior (p a b : unitInterval) {n : ℕ} (hn : 0 < n)
    (seen : 0 < evidenceMass p a b) :
    ∃ supported : 0 < evidenceMass p (copiedRate a n) (copiedRate b n),
      posterior p (copiedRate a n) (copiedRate b n) supported = posterior p a b seen := by
  have rate (s : unitInterval) : copiedRate s n = s := by
    apply Subtype.ext
    change (literaryLaw s n).real (unanimous Finset.univ affirms) = _
    rw [literary_likelihood, ite_eq_left ⟨⟨0, hn⟩, Finset.mem_univ _⟩]
  simp [rate, seen]

local notation "tenth" => (⟨1 / 10, by norm_num⟩ : unitInterval)
local notation "fifth" => (⟨1 / 5, by norm_num⟩ : unitInterval)
local notation "fourFifths" => (⟨4 / 5, by norm_num⟩ : unitInterval)

/-- At prior one tenth, an affirmative source has factor four. Any number of
faithful copies still gives posterior 4/13. Two independent affirmations with
the same individual rates give 16/25, on the other side of one half. -/
theorem copying_countermodel {n : ℕ} (hn : 0 < n) :
    ∃ (copied : 0 < evidenceMass tenth (copiedRate fourFifths n) (copiedRate fifth n))
      (fresh : 0 < evidenceMass tenth (interviewRate fourFifths 2) (interviewRate fifth 2)),
      (posterior tenth (copiedRate fourFifths n) (copiedRate fifth n) copied).val = 4 / 13 ∧
      (posterior tenth (interviewRate fourFifths 2) (interviewRate fifth 2) fresh).val = 16 / 25 ∧
      (4 / 13 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 16 / 25 := by
  have oneSource : 0 < evidenceMass tenth fourFifths fifth := by norm_num [evidenceMass]
  obtain ⟨copied, same⟩ := copies_preserve_posterior tenth fourFifths fifth hn oneSource
  have rates (s : unitInterval) : (interviewRate s 2).val = s.val ^ 2 := interview_likelihood s 2
  have fresh : 0 < evidenceMass tenth (interviewRate fourFifths 2) (interviewRate fifth 2) := by
    norm_num [evidenceMass, rates]
  refine ⟨copied, fresh, ?_⟩
  rw [same]
  norm_num [posterior, evidenceMass, rates]

/-! ## Incentives to affirm -/

/-- With probability `s` a reporter affirms irrespective of the facts. Otherwise
the reporter transmits the underlying reading. Thus a true affirmative always
survives, while a negative reading can become an affirmative. -/
def pressuredRate (s reading : unitInterval) : unitInterval :=
  (⟨1, s⟩ : Channel).transmit reading

/-- An informative source initially clears the hurdle at a minority prior.
Increasing the probability of unconditional affirmation overturns that verdict
exactly above the displayed cutoff. -/
theorem pressure_minority_iff (p a b s : unitInterval) (minor : p.val < 1 / 2)
    (lead : (1 - p.val) * b.val < p.val * a.val)
    (seen : 0 < evidenceMass p (pressuredRate s a) (pressuredRate s b)) :
    let gain := p.val * a.val - (1 - p.val) * b.val
    (posterior p (pressuredRate s a) (pressuredRate s b) seen).val < 1 / 2 ↔
      gain / (gain + (1 - 2 * p.val)) < s.val := by
  dsimp only
  set gain := p.val * a.val - (1 - p.val) * b.val
  have denom : 0 < gain + (1 - 2 * p.val) :=
    add_pos (sub_pos.mpr lead) (by linarith)
  have balance : p.val * (pressuredRate s a).val - (1 - p.val) * (pressuredRate s b).val =
      gain - s.val * (gain + (1 - 2 * p.val)) := by
    simp only [gain, pressuredRate, Channel.transmit, Set.Icc.coe_convexComb, Set.Icc.coe_one]
    ring
  have margin := posterior_margin p (pressuredRate s a) (pressuredRate s b) seen
  rw [balance] at margin
  rw [div_lt_iff₀ denom, ← sub_pos]
  constructor
  · intro below
    have neg := mul_neg_of_neg_of_pos (show 2 * (posterior p _ _ seen).val - 1 < 0 by linarith) seen
    linarith only [margin, neg]
  · intro above
    have neg := neg_of_mul_neg_left (show
      (2 * (posterior p _ _ seen).val - 1) * evidenceMass p _ _ < 0 by
        linarith only [margin, above]) seen.le
    linarith only [neg]

/-- The same underlying readings can sustain opposite verdicts under different
reporting incentives. The pressured affirmation still increases the prior. -/
theorem self_serving_countermodel :
    let a : unitInterval := ⟨9 / 10, by norm_num⟩
    let s : unitInterval := ⟨1 / 2, by norm_num⟩
    ∃ (baseline : 0 < evidenceMass fifth a tenth)
      (biased : 0 < evidenceMass fifth (pressuredRate s a) (pressuredRate s tenth)),
      (posterior fifth a tenth baseline).val = 9 / 13 ∧
      (posterior fifth (pressuredRate s a) (pressuredRate s tenth) biased).val = 19 / 63 ∧
      (fifth).val < (19 / 63 : ℝ) ∧ (19 / 63 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 9 / 13 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [evidenceMass, posterior, pressuredRate, Channel.transmit, Set.Icc.coe_convexComb]

end

end DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment
