import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Probability.Martingale.Basic

/-!
# Bayesian forecasts on finite experiments

The joint mass of a hypothesis and each signal determines the forecast after that
signal. Integrating the forecast over an observable event recovers its joint mass.
This yields both calibration and the martingale law along a finite filtration.

For binary squared loss, the value of observing a signal is the variance of its
posterior. An agent who accepts favorable revisions and discards unfavorable ones
instead gains half the mean absolute revision in expected reported confidence.
-/

namespace DDF.Interop.StochasticMartingaleEpistemics

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal
open DDF.Foundations.InformationAndCoding (brierLoss brier_excess brierOutcomeLoss)
open DDF.Reality.TruthEncounterAndEpistemicLight (EvidenceAudit EvidenceCounts)

noncomputable section

/-- A binary hypothesis observed through a finite signal. The two joint masses
at signal `e` are `hit e` and `mass e - hit e`. -/
structure Experiment (E : Type*) [Fintype E] where
  mass : E → ℝ
  hit : E → ℝ
  hit_nonneg : ∀ e, 0 ≤ hit e
  hit_le_mass : ∀ e, hit e ≤ mass e
  mass_sum : ∑ e, mass e = 1

namespace Experiment

variable {E : Type*} [Fintype E] (X : Experiment E)

def prior : ℝ := ∑ e, X.hit e

/-- The real quotient assigns zero on null signals. Their value drops out of
every expectation and every strictness criterion below. -/
def posterior (e : E) : ℝ := X.hit e / X.mass e

def mean (f : E → ℝ) : ℝ := ∑ e, X.mass e * f e

theorem mass_nonneg (e : E) : 0 ≤ X.mass e :=
  (X.hit_nonneg e).trans (X.hit_le_mass e)

theorem prior_mem_unit : X.prior ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun e _ ↦ X.hit_nonneg e,
    X.mass_sum ▸ Finset.sum_le_sum (fun e _ ↦ X.hit_le_mass e)⟩

theorem posterior_mem_unit (e : E) : X.posterior e ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (X.hit_nonneg e) (X.mass_nonneg e), ?_⟩
  rcases (X.mass_nonneg e).eq_or_lt with h | h
  · simp [posterior, ← h]
  · exact (div_le_one h).2 (X.hit_le_mass e)

theorem mass_mul_posterior (e : E) : X.mass e * X.posterior e = X.hit e := by
  by_cases h : X.mass e = 0
  · have hz := le_antisymm ((X.hit_le_mass e).trans_eq h) (X.hit_nonneg e)
    simp [h, hz]
  · exact mul_div_cancel₀ _ h

theorem mean_posterior : X.mean X.posterior = X.prior :=
  Finset.sum_congr rfl fun e _ ↦ X.mass_mul_posterior e

/-- Calibration holds inside any collection of signals with the same forecast.
The multiplication form also applies to a forecast value that never occurs. -/
theorem calibrated_bin (bin : Finset E) (q : ℝ)
    (reported : ∀ e ∈ bin, X.posterior e = q) :
    ∑ e ∈ bin, X.hit e = (∑ e ∈ bin, X.mass e) * q := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he ↦ by rw [← reported e he, X.mass_mul_posterior]

/-- On every populated forecast bin, the frequency of the hypothesis equals
the common forecast exactly. -/
theorem calibrated_frequency (bin : Finset E) (q : ℝ)
    (reported : ∀ e ∈ bin, X.posterior e = q) (populated : 0 < ∑ e ∈ bin, X.mass e) :
    (∑ e ∈ bin, X.hit e) / (∑ e ∈ bin, X.mass e) = q := by
  apply (div_eq_iff populated.ne').2
  rw [X.calibrated_bin bin q reported, mul_comm]

end Experiment

section MeasurableObservations

variable {Ω E : Type*} {m : MeasurableSpace Ω} [Fintype E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Set Ω) (cell : E → Set Ω)
    (meas : ∀ e, MeasurableSet (cell e))
    (apart : Pairwise fun i j ↦ Disjoint (cell i) (cell j)) (cover : ⋃ e, cell e = Set.univ)

/-- Read the finite experiment directly from a measurable partition of a
probability space. The underlying world space may be infinite. -/
def partitionExperiment : Experiment E where
  mass e := μ.real (cell e)
  hit e := μ.real (cell e ∩ H)
  hit_nonneg _ := measureReal_nonneg
  hit_le_mass _ := measureReal_mono Set.inter_subset_left
  mass_sum := by
    rw [← measureReal_iUnion_fintype (μ := μ) apart meas, cover]
    simp [measureReal_def]

theorem partition_prior (hH : MeasurableSet H) :
    (partitionExperiment μ H cell meas apart cover).prior = μ.real H := by
  change ∑ e, μ.real (cell e ∩ H) = _
  have hd : Pairwise fun i j ↦ Disjoint (cell i ∩ H) (cell j ∩ H) :=
    fun _ _ hij ↦ (apart hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [← measureReal_iUnion_fintype hd (fun e ↦ (meas e).inter hH),
    ← Set.iUnion_inter, cover, Set.univ_inter]

theorem partition_posterior (e : E) :
    (partitionExperiment μ H cell meas apart cover).posterior e = (μ[H | cell e]).toReal := by
  rw [cond_apply (meas e), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change μ.real (cell e ∩ H) / μ.real (cell e) = (μ.real (cell e))⁻¹ * μ.real (cell e ∩ H)
  rw [div_eq_inv_mul]

include meas apart cover in
/-- Law of total expectation for posterior probabilities. Even if the partition
includes a null cell, its weighted contribution is zero. -/
theorem bayesian_posterior_martingale (hH : MeasurableSet H) :
    ∑ e, μ.real (cell e) * (μ[H | cell e]).toReal = μ.real H := by
  let X := partitionExperiment μ H cell meas apart cover
  calc
    _ = X.mean X.posterior := Finset.sum_congr rfl fun e _ ↦
      congrArg (μ.real (cell e) * ·) (partition_posterior μ H cell meas apart cover e).symm
    _ = X.prior := X.mean_posterior
    _ = _ := partition_prior μ H cell meas apart cover hH

open DDF.Foundations.ProbabilityAndBayesianInference

include meas apart cover in
/-- After a supported history, the ratio of the two mean forecasts across the
next observation agrees with the accumulated product of the earlier Bayes factors. -/
theorem history_odds_from_next_forecasts {K : Set Ω} (es : List (Set Ω))
    (h : SupportedHistory μ H K es) :
    let ν := μ[|jointEvidence es]
    (∑ e, ν.real (cell e) * (ν[H | cell e]).toReal) /
      (∑ e, ν.real (cell e) * (ν[K | cell e]).toReal) =
      PosteriorOdds (μ.real H / μ.real K) ((sequentialBayesFactors μ es h).map Subtype.val) := by
  let ν := μ[|jointEvidence es]
  have : IsProbabilityMeasure ν :=
    cond_isProbabilityMeasure (measure_pos_of_superset Set.inter_subset_right h.right_joint).ne'
  dsimp only
  rw [bayesian_posterior_martingale ν H cell meas apart cover h.left_measurable,
    bayesian_posterior_martingale ν K cell meas apart cover h.right_measurable]
  exact (sequentialBayesFactors_eq_conditional_odds μ es h).symm

end MeasurableObservations

section FiniteHorizon

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration (Fin (n + 1)) m) (H : Set Ω)

/-- The posterior at time `i` is the conditional expectation of the truth indicator. -/
def beliefProcess (i : Fin (n + 1)) : Ω → ℝ := μ[H.indicator (1 : Ω → ℝ) | ℱ i]

/-- Along any finite filtration the Bayesian beliefs are a martingale. At every
time their unconditional expectation is the original probability of the event. -/
theorem finite_horizon_beliefs (hH : MeasurableSet H) :
    Martingale (beliefProcess μ ℱ H) ℱ μ ∧
      ∀ i, ∫ ω, beliefProcess μ ℱ H i ω ∂μ = μ.real H := by
  refine ⟨martingale_condExp _ ℱ μ, fun i ↦ ?_⟩
  rw [beliefProcess, integral_condExp (ℱ.le i), integral_indicator_one hH]

/-- On any event recognizable at the earlier time, the integrated later
forecast equals the actual joint probability of that event and the hypothesis. -/
theorem finite_horizon_calibration (hH : MeasurableSet H) {i j : Fin (n + 1)}
    (hij : i ≤ j) {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    ∫ ω in s, beliefProcess μ ℱ H j ω ∂μ = μ.real (H ∩ s) := by
  have hi : Integrable (H.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hH
  rw [← ((finite_horizon_beliefs μ ℱ H hH).1.setIntegral_eq hij hs), beliefProcess,
    setIntegral_condExp (ℱ.le i) hi hs,
    integral_indicator_one hH, measureReal_restrict_apply hH]

end FiniteHorizon

/-- Scalar strict propriety, including its full equality condition. -/
theorem brier_strict_propriety (p : unitInterval) (q : ℝ) :
    brierLoss p q - brierLoss p p = (q - p) ^ 2 ∧
    brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p) := by
  have h := brier_excess p q
  refine ⟨h, by linarith [sq_nonneg (q - (p : ℝ))], ?_⟩
  rw [← sub_eq_zero, h, sq_eq_zero_iff, sub_eq_zero]

namespace Experiment

variable {E : Type*} [Fintype E] (X : Experiment E)

/-- Score a reporting rule against the outcomes in the joint law. -/
def risk (report : E → ℝ) : ℝ :=
  ∑ e, (X.hit e * brierOutcomeLoss (report e) true +
    (X.mass e - X.hit e) * brierOutcomeLoss (report e) false)

theorem risk_eq_conditional_loss (report : E → ℝ) :
    X.risk report = X.mean (fun e ↦ brierLoss (X.posterior e) (report e)) := by
  apply Finset.sum_congr rfl
  intro e _
  simp only [brierOutcomeLoss, brierLoss, Bool.false_eq_true, ite_false, ite_true]
  rw [← X.mass_mul_posterior e]
  ring

/-- The joint law scores a constant report using just the marginal truth rate. -/
theorem risk_constant (q : ℝ) : X.risk (fun _ ↦ q) = brierLoss X.prior q := by
  simp only [risk, brierOutcomeLoss, brierLoss, Bool.false_eq_true, ite_false, ite_true,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, X.mass_sum, prior]

/-- Conditional strict propriety gives a weighted sum of squared reporting errors. -/
theorem risk_regret (report : E → ℝ) :
    X.risk report - X.risk X.posterior = X.mean (fun e ↦ (report e - X.posterior e) ^ 2) := by
  rw [X.risk_eq_conditional_loss, X.risk_eq_conditional_loss]
  unfold mean
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [← mul_sub, brier_excess]

/-- A nonnegative observable has positive expectation precisely when it is
positive at some signal of positive mass. -/
theorem mean_pos_iff {f : E → ℝ} (hf : ∀ e, 0 ≤ f e) :
    0 < X.mean f ↔ ∃ e, 0 < X.mass e ∧ 0 < f e := by
  rw [mean, Finset.sum_pos_iff_of_nonneg fun e _ ↦ mul_nonneg (X.mass_nonneg e) (hf e)]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun e ↦ ⟨fun h ↦ ⟨pos_of_mul_pos_left h (hf e),
    pos_of_mul_pos_right h (X.mass_nonneg e)⟩, fun ⟨hw, hv⟩ ↦ mul_pos hw hv⟩

theorem posterior_strictly_better_iff (report : E → ℝ) :
    X.risk X.posterior < X.risk report ↔
      ∃ e, 0 < X.mass e ∧ report e ≠ X.posterior e := by
  rw [← sub_pos, X.risk_regret, X.mean_pos_iff fun _ ↦ sq_nonneg _]
  simp only [sq_pos_iff, sub_ne_zero]

/-- Resolution is the exact improvement over the optimal report before observation. -/
theorem value_of_information :
    brierLoss X.prior X.prior - X.risk X.posterior =
      X.mean (fun e ↦ (X.posterior e - X.prior) ^ 2) := by
  rw [← X.risk_constant, X.risk_regret]
  exact Finset.sum_congr rfl fun e _ ↦ congrArg (X.mass e * ·) (sub_sq_comm _ _)

theorem information_never_increases_loss : X.risk X.posterior ≤ brierLoss X.prior X.prior := by
  rw [← sub_nonneg, X.value_of_information]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (X.mass_nonneg e) (sq_nonneg _)

/-- A signal is informative for this hypothesis when some supported observation
changes its posterior. -/
def Informative : Prop := ∃ e, 0 < X.mass e ∧ X.posterior e ≠ X.prior

theorem positive_value_of_information :
    X.risk X.posterior < brierLoss X.prior X.prior ↔ X.Informative := by
  rw [← sub_pos, X.value_of_information, X.mean_pos_iff fun _ ↦ sq_nonneg _]
  simp only [Informative, sq_pos_iff, sub_ne_zero]

/-- Equivalently, information is present exactly when the truth and the signal
fail to factor into their marginals at some cell of the joint table. -/
theorem informative_iff_dependence :
    X.Informative ↔ ∃ e, X.hit e ≠ X.mass e * X.prior := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, by rwa [← X.mass_mul_posterior e, ne_eq, mul_right_inj' he.ne']⟩
  · rintro ⟨e, h⟩
    rw [← X.mass_mul_posterior e] at h
    exact ⟨e, lt_of_le_of_ne (X.mass_nonneg e) (fun hz ↦ h (by rw [← hz, zero_mul, zero_mul])),
      fun eq ↦ h (by rw [eq])⟩

/-- The filter keeps the old confidence whenever the observation would lower it. -/
def selectiveReport (e : E) : ℝ := max X.prior (X.posterior e)

/-- For an honest experiment the signed revisions cancel. Keeping only their
positive parts therefore creates exactly half their mean absolute size as drift. -/
theorem selective_drift :
    X.mean X.selectiveReport - X.prior =
      X.mean (fun e ↦ |X.posterior e - X.prior|) / 2 := by
  have point (e : E) :
      X.mass e * X.selectiveReport e * 2 = X.mass e * X.prior +
        X.mass e * X.posterior e + X.mass e * |X.posterior e - X.prior| := by
    rcases le_total X.prior (X.posterior e) with h | h
    · rw [selectiveReport, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [selectiveReport, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ ↦ point e)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, X.mass_sum, one_mul] at total
  change X.mean X.selectiveReport * 2 =
    X.prior + X.mean X.posterior + X.mean (fun e ↦ |X.posterior e - X.prior|) at total
  rw [X.mean_posterior] at total
  linarith

/-- Every informative experiment breaks mean preservation under this filter. -/
theorem selective_drift_pos_iff :
    X.prior < X.mean X.selectiveReport ↔ X.Informative := by
  rw [← sub_pos, X.selective_drift, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    X.mean_pos_iff fun _ ↦ abs_nonneg _]
  simp only [Informative, abs_pos, sub_ne_zero]

/-- Expected report conditional on the hypothesis being false. The denominator
is the total mass of false outcomes. -/
def meanGivenFalse (report : E → ℝ) : ℝ :=
  (∑ e, (X.mass e - X.hit e) * report e) / (1 - X.prior)

/-- When false cases exist, expected reported confidence among them rises above
the prior exactly if some favorable observation also occurs in a false case. -/
theorem selective_false_drift_iff (hp : X.prior < 1) :
    X.prior < X.meanGivenFalse X.selectiveReport ↔
      ∃ e, X.hit e < X.mass e ∧ X.prior < X.posterior e := by
  have gap : ∑ e, (X.mass e - X.hit e) * (X.selectiveReport e - X.prior) =
      (∑ e, (X.mass e - X.hit e) * X.selectiveReport e) - (1 - X.prior) * X.prior := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, X.mass_sum, prior]
  have hterm (e : E) := sub_nonneg.mpr (X.hit_le_mass e)
  have hmove (e : E) : 0 ≤ X.selectiveReport e - X.prior := sub_nonneg.mpr (le_max_left ..)
  rw [meanGivenFalse, lt_div_iff₀ (sub_pos.mpr hp), ← sub_pos, mul_comm X.prior, ← gap,
    Finset.sum_pos_iff_of_nonneg fun e _ ↦ mul_nonneg (hterm e) (hmove e)]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun e ↦ ?_
  have hm : 0 < X.selectiveReport e - X.prior ↔ X.prior < X.posterior e := by
    simp [selectiveReport, sub_pos]
  exact ⟨fun h ↦ ⟨sub_pos.mp (pos_of_mul_pos_left h (hmove e)),
    hm.mp (pos_of_mul_pos_right h (hterm e))⟩, fun ⟨hw, hv⟩ ↦ mul_pos (sub_pos.mpr hw) (hm.mpr hv)⟩

end Experiment

section Audit

/-- A two-stratum audit supplies a finite joint law directly from outcome counts. -/
def auditExperiment (a : EvidenceAudit) : Experiment Bool where
  mass e := if e then a.markedShare else 1 - a.markedShare
  hit e := if e then a.markedShare * a.marked.rate else (1 - a.markedShare) * a.unmarked.rate
  hit_nonneg e := by
    cases e
    · exact mul_nonneg (sub_nonneg.mpr a.share_interior.2.le) a.unmarked.rate_mem_unit.1
    · exact mul_nonneg a.share_interior.1.le a.marked.rate_mem_unit.1
  hit_le_mass e := by
    cases e
    · exact mul_le_of_le_one_right (sub_nonneg.mpr a.share_interior.2.le) a.unmarked.rate_mem_unit.2
    · exact mul_le_of_le_one_right a.share_interior.1.le a.marked.rate_mem_unit.2
  mass_sum := by simp

/-- Conditioning recovers each stratum's empirical rate. Scoring before
conditioning uses the pooled empirical rate. -/
theorem audit_forecasts (a : EvidenceAudit) :
    (auditExperiment a).prior = a.pooledRate ∧
    (auditExperiment a).posterior true = a.marked.rate ∧
    (auditExperiment a).posterior false = a.unmarked.rate := by
  simp [Experiment.prior, Experiment.posterior, EvidenceAudit.pooledRate, auditExperiment,
    a.share_interior.1.ne', (sub_pos.mpr a.share_interior.2).ne']

/-- Eight equiprobable cases. The favorable signal occurs in three true cases
and one false case. The unfavorable signal reverses those counts. -/
def noisyAudit : EvidenceAudit := ⟨⟨3, 1, by decide⟩, ⟨1, 3, by decide⟩⟩

/-- The honest and selective forecasts see the same observations. Even among
false cases, keeping only favorable revisions raises the expected report above
the prior, while the honest posterior moves down on average. -/
theorem false_hypothesis_drift :
    let X := auditExperiment noisyAudit
    X.prior = 1 / 2 ∧ X.mean X.posterior = 1 / 2 ∧ X.mean X.selectiveReport = 5 / 8 ∧
    X.meanGivenFalse X.posterior = 3 / 8 ∧ X.meanGivenFalse X.selectiveReport = 9 / 16 ∧
    X.meanGivenFalse X.posterior < X.prior ∧ X.prior < X.meanGivenFalse X.selectiveReport := by
  norm_num [Experiment.meanGivenFalse, Experiment.mean, Experiment.selectiveReport,
    Experiment.posterior, Experiment.prior, Fintype.sum_bool, auditExperiment, noisyAudit,
    EvidenceAudit.markedShare, EvidenceCounts.rate, EvidenceCounts.total, max_def]

/-- The same experiment strictly rewards information and strictly penalizes
selective use of it, with all three risks evaluated on the full population. -/
theorem noisy_experiment_risks :
    let X := auditExperiment noisyAudit
    X.Informative ∧ brierLoss X.prior X.prior = 1 / 4 ∧
    X.risk X.posterior = 3 / 16 ∧ X.risk X.selectiveReport = 7 / 32 := by
  dsimp only
  refine ⟨⟨true, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Experiment.risk, Experiment.selectiveReport, Experiment.posterior,
      Experiment.prior, brierLoss, brierOutcomeLoss, Fintype.sum_bool, auditExperiment,
      noisyAudit, EvidenceAudit.markedShare, EvidenceCounts.rate, EvidenceCounts.total, max_def]

/-- A perfectly revealing signal gives zero posterior risk. On false cases the
filter always retains the prior, even though its overall mean rises. -/
theorem decisive_signal_boundary :
    let a : EvidenceAudit := ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩⟩
    let X := auditExperiment a
    X.risk X.posterior = 0 ∧ X.prior < X.mean X.selectiveReport ∧
      X.meanGivenFalse X.selectiveReport = X.prior := by
  norm_num [Experiment.risk, Experiment.meanGivenFalse, Experiment.mean, Experiment.selectiveReport,
    Experiment.posterior, Experiment.prior, brierOutcomeLoss, Fintype.sum_bool, auditExperiment,
    EvidenceAudit.markedShare, EvidenceCounts.rate, EvidenceCounts.total, max_def]

end Audit

end

end DDF.Interop.StochasticMartingaleEpistemics
