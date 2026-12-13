import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.StatisticalPowerAndEvidence
import Mathlib.Tactic.NormNum

/-!
# Burdens of proof under asymmetric loss

There are two possible states. Acting in the absence of the condition incurs
a false-positive loss. Waiting in its presence incurs a false-negative loss.
The other two state and decision pairs have zero loss. The posterior is shared
by the decision makers, while each decision has its own consequences.

The four named standards below specify illustrative cost ratios. Their numerical
cutoffs follow from those ratios. The single-report model specifies a prior and
two conditional report probabilities so that credibility has a quantitative meaning.
-/

namespace DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards

noncomputable section

inductive Action where
  | act
  | wait
  deriving DecidableEq

/-- Losses measured in the same units for one particular decision. -/
structure Costs where
  fp : ℝ
  fn : ℝ
  fp_pos : 0 < fp
  fn_pos : 0 < fn

namespace Costs

def threshold (c : Costs) : ℝ := c.fp / (c.fp + c.fn)

/-- At posterior probability `p`, each loss is weighted by the probability of its error. -/
def expectedLoss (c : Costs) (p : ℝ) : Action → ℝ
  | .act => (1 - p) * c.fp
  | .wait => p * c.fn

def Optimal (c : Costs) (p : ℝ) (a : Action) : Prop :=
  ∀ b, c.expectedLoss p a ≤ c.expectedLoss p b

theorem total_pos (c : Costs) : 0 < c.fp + c.fn := add_pos c.fp_pos c.fn_pos

theorem threshold_mem (c : Costs) : c.threshold ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos c.fp_pos c.total_pos, (div_lt_one c.total_pos).2 (lt_add_of_pos_right _ c.fn_pos)⟩

/-- Signed excess loss from waiting. Its slope is the sum of the error costs. -/
theorem loss_gap (c : Costs) (p : ℝ) :
    c.expectedLoss p .wait - c.expectedLoss p .act = (p - c.threshold) * (c.fp + c.fn) := by
  change p * c.fn - (1 - p) * c.fp = _
  rw [sub_mul p c.threshold, threshold, div_mul_cancel₀ _ c.total_pos.ne']
  ring

/-- Optimal Bayesian action threshold, including the case of equal expected losses. -/
theorem optimal_action_threshold (c : Costs) (p : ℝ) :
    c.Optimal p .act ↔ c.threshold ≤ p := by
  constructor
  · intro h
    have gap := sub_nonneg.mpr (h .wait)
    rw [c.loss_gap] at gap
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right c.total_pos).mp gap)
  · intro h b
    cases b with
    | act => exact le_rfl
    | wait =>
      apply sub_nonneg.mp
      rw [c.loss_gap]
      exact mul_nonneg (sub_nonneg.mpr h) c.total_pos.le

theorem optimal_wait_threshold (c : Costs) (p : ℝ) :
    c.Optimal p .wait ↔ p ≤ c.threshold := by
  have compare : c.expectedLoss p .wait ≤ c.expectedLoss p .act ↔ p ≤ c.threshold := by
    rw [← sub_nonpos, c.loss_gap]
    simpa only [zero_mul, sub_nonpos] using
      (mul_le_mul_iff_of_pos_right c.total_pos :
        (p - c.threshold) * (c.fp + c.fn) ≤ 0 * (c.fp + c.fn) ↔ p - c.threshold ≤ 0)
  constructor
  · exact fun h => compare.mp (h .act)
  · intro h b
    cases b with
    | act => exact compare.mpr h
    | wait => exact le_rfl

theorem both_optimal_iff (c : Costs) (p : ℝ) :
    c.Optimal p .act ∧ c.Optimal p .wait ↔ p = c.threshold := by
  rw [c.optimal_action_threshold, c.optimal_wait_threshold]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- Randomizing with probability `q` of action interpolates between the pure losses. -/
def mixedLoss (c : Costs) (p q : ℝ) : ℝ :=
  q * c.expectedLoss p .act + (1 - q) * c.expectedLoss p .wait

theorem optimal_against_mixtures (c : Costs) (p : ℝ) :
    (∀ q ∈ Set.Icc (0 : ℝ) 1, c.expectedLoss p .act ≤ c.mixedLoss p q) ↔
      c.threshold ≤ p := by
  rw [← c.optimal_action_threshold]
  constructor
  · intro h b
    cases b with
    | act => exact le_rfl
    | wait => simpa [mixedLoss] using h 0 ⟨le_rfl, zero_le_one⟩
  · intro h q hq
    have gap := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr (h .wait))
    unfold mixedLoss
    linarith only [gap]

/-- Threshold ordering depends exactly on relative error costs, even across different units. -/
theorem threshold_lt_iff (c d : Costs) :
    c.threshold < d.threshold ↔ c.fp * d.fn < d.fp * c.fn := by
  unfold threshold
  rw [div_lt_div_iff₀ c.total_pos d.total_pos]
  constructor <;> intro h <;> linarith only [h]

/-- A threshold of `k / (k + 1)` requires exactly a `k` to one error-cost ratio. -/
theorem threshold_eq_ratio_iff (c : Costs) {k : ℝ} (hk : 0 < k) :
    c.threshold = k / (k + 1) ↔ c.fp = k * c.fn := by
  unfold threshold
  rw [div_eq_div_iff c.total_pos.ne' (add_pos hk zero_lt_one).ne']
  constructor <;> intro h <;> linarith only [h]

/-- A required minimum cutoff is equivalent to a minimum relative cost of false action. -/
theorem ratio_le_threshold_iff (c : Costs) {k : ℝ} (hk : 0 < k) :
    k / (k + 1) ≤ c.threshold ↔ k * c.fn ≤ c.fp := by
  unfold threshold
  rw [div_le_div_iff₀ (add_pos hk zero_lt_one) c.total_pos]
  constructor <;> intro h <;> linarith only [h]

/-- A three-to-two asymmetry places the cutoff strictly between one half and two thirds. -/
theorem mild_asymmetry_witness :
    ∃ c : Costs, c.fn < c.fp ∧ 1 / 2 < c.threshold ∧ c.threshold < 2 / 3 := by
  refine ⟨⟨3, 2, by norm_num, by norm_num⟩, ?_⟩
  norm_num [threshold]

/-- The strict gap between two cost thresholds always contains a feasible posterior. -/
theorem exists_opposed_optima (c d : Costs) (h : c.threshold < d.threshold) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      (c.Optimal p .act ∧ ¬ c.Optimal p .wait) ∧
      (d.Optimal p .wait ∧ ¬ d.Optimal p .act) := by
  obtain ⟨p, hc, hd⟩ := exists_between h
  exact ⟨p, ⟨c.threshold_mem.1.trans hc, hd.trans d.threshold_mem.2⟩,
    ⟨(c.optimal_action_threshold p).2 hc.le, fun hw => hc.not_ge ((c.optimal_wait_threshold p).1 hw)⟩,
    ⟨(d.optimal_wait_threshold p).2 hd.le, fun ha => hd.not_ge ((d.optimal_action_threshold p).1 ha)⟩⟩

end Costs

inductive Tier where
  | ImmediateProtection
  | Preponderance
  | ClearAndConvincing
  | BeyondReasonableDoubt
  deriving DecidableEq

namespace Tier

/-- Each pair is ordered as false-positive cost, false-negative cost. -/
def costs : Tier → Costs
  | .ImmediateProtection => ⟨1, 10, by norm_num, by norm_num⟩
  | .Preponderance => ⟨1, 1, by norm_num, by norm_num⟩
  | .ClearAndConvincing => ⟨3, 1, by norm_num, by norm_num⟩
  | .BeyondReasonableDoubt => ⟨10, 1, by norm_num, by norm_num⟩

def cutoff (t : Tier) : ℝ := t.costs.threshold

/-- A policy that acts at equality as well as above its cutoff. -/
def decision (t : Tier) (p : ℝ) : Action := if t.cutoff ≤ p then .act else .wait

theorem decision_optimal (t : Tier) (p : ℝ) : t.costs.Optimal p (t.decision p) := by
  unfold decision
  split_ifs with h
  · exact (t.costs.optimal_action_threshold p).2 h
  · exact (t.costs.optimal_wait_threshold p).2 (le_of_not_ge h)

theorem cutoffs :
    ImmediateProtection.cutoff = 1 / 11 ∧ Preponderance.cutoff = 1 / 2 ∧
    ClearAndConvincing.cutoff = 3 / 4 ∧ BeyondReasonableDoubt.cutoff = 10 / 11 := by
  norm_num [cutoff, costs, Costs.threshold]

theorem strict_hierarchy :
    ImmediateProtection.cutoff < Preponderance.cutoff ∧
    Preponderance.cutoff < ClearAndConvincing.cutoff ∧
    ClearAndConvincing.cutoff < BeyondReasonableDoubt.cutoff := by
  obtain ⟨hp, he, hc, hb⟩ := cutoffs
  norm_num [hp, he, hc, hb]

/-- The precise set of posteriors where the two tie-breaking policies disagree. -/
theorem decisions_separate_iff (lower upper : Tier) (p : ℝ) :
    lower.decision p = .act ∧ upper.decision p = .wait ↔
      p ∈ Set.Ico lower.cutoff upper.cutoff := by
  by_cases hl : lower.cutoff ≤ p <;> by_cases hu : upper.cutoff ≤ p <;>
    simp [decision, Set.mem_Ico, lt_of_not_ge, *]

end Tier

open Tier

/-- Applying the conviction rule to the protection decision in the open gap incurs
an excess of exactly `11p - 1` protection-loss units. The lower endpoint is a tie. -/
theorem protection_loss_of_delay {p : ℝ}
    (h₁ : ImmediateProtection.cutoff < p) (h₂ : p < BeyondReasonableDoubt.cutoff) :
    let c := ImmediateProtection.costs
    let excess := c.expectedLoss p (BeyondReasonableDoubt.decision p) -
      c.expectedLoss p (ImmediateProtection.decision p)
    excess = 11 * p - 1 ∧ 0 < excess := by
  obtain ⟨act, wait⟩ := (decisions_separate_iff ImmediateProtection BeyondReasonableDoubt p).2
    ⟨h₁.le, h₂⟩
  dsimp only
  rw [act, wait, Costs.loss_gap]
  change (p - ImmediateProtection.cutoff) * (1 + 10) = 11 * p - 1 ∧ _
  constructor
  · rw [cutoffs.1]
    ring
  · exact mul_pos (sub_pos.mpr h₁) ImmediateProtection.costs.total_pos

/-- A concrete posterior where the conviction rule incurs ninety times the protection loss. -/
theorem ninetyfold_delay_witness :
    let p : ℝ := 9 / 10
    let c := ImmediateProtection.costs
    ImmediateProtection.decision p = .act ∧ BeyondReasonableDoubt.decision p = .wait ∧
      c.expectedLoss p .act = 1 / 10 ∧ c.expectedLoss p .wait = 90 * c.expectedLoss p .act := by
  norm_num [decision, cutoff, costs, Costs.threshold, Costs.expectedLoss]

/-- With the false-positive cost fixed at one, the excess protection loss at a
fixed posterior can exceed any specified bound as the cost of a missed danger rises. -/
theorem delay_excess_unbounded (bound : ℝ) (hb : 0 ≤ bound) :
    ∃ c : Costs, c.fp = 1 ∧ c.threshold < ImmediateProtection.cutoff ∧
      c.Optimal (1 / 2) .act ∧
      bound < c.expectedLoss (1 / 2) (BeyondReasonableDoubt.decision (1 / 2)) -
        c.expectedLoss (1 / 2) .act := by
  let c : Costs := ⟨1, 2 * bound + 11, by norm_num, by linarith⟩
  have hlt : c.threshold < ImmediateProtection.cutoff := by
    apply (c.threshold_lt_iff ImmediateProtection.costs).2
    change 1 * 10 < 1 * (2 * bound + 11)
    linarith
  refine ⟨c, rfl, hlt, (c.optimal_action_threshold _).2 ?_, ?_⟩
  · rw [cutoffs.1] at hlt
    linarith
  · have hw : BeyondReasonableDoubt.decision (1 / 2) = .wait := by
      norm_num [decision, cutoffs.2.2.2]
    rw [hw]
    change bound < 1 / 2 * (2 * bound + 11) - (1 - 1 / 2) * 1
    linarith

/-- A binary model for observing one report. Sensitivity is the chance of a
report given danger. The false-alarm probability conditions on the absence of danger. -/
structure ReportModel where
  prior : unitInterval
  sensitivity : unitInterval
  falseAlarm : unitInterval
  observable : 0 < prior.val * sensitivity.val + (1 - prior.val) * falseAlarm.val

namespace ReportModel

/-- Conditional probability of danger after observing the report. -/
def posterior (m : ReportModel) : unitInterval :=
  ⟨m.prior.val * m.sensitivity.val /
      (m.prior.val * m.sensitivity.val + (1 - m.prior.val) * m.falseAlarm.val),
    div_nonneg (mul_nonneg m.prior.property.1 m.sensitivity.property.1) m.observable.le,
    (div_le_one m.observable).2 (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr m.prior.property.2) m.falseAlarm.property.1))⟩

/-- A report raises an interior prior precisely when it is more likely given danger. -/
theorem raises_prior_iff (m : ReportModel) (h₀ : 0 < m.prior.val) (h₁ : m.prior.val < 1) :
    m.prior.val < m.posterior.val ↔ m.falseAlarm.val < m.sensitivity.val :=
  DDF.Foundations.ProbabilityAndBayesianInference.viability_evidence_favors_iff
    m.prior m.sensitivity m.falseAlarm h₀ h₁ m.observable

/-- A single report warrants action exactly when the two loss-weighted joint
probabilities compare in this direction. This also covers a zero false-alarm rate. -/
theorem single_report_action_iff (m : ReportModel) (c : Costs) :
    c.Optimal m.posterior.val .act ↔
      c.fp * ((1 - m.prior.val) * m.falseAlarm.val) ≤
        c.fn * (m.prior.val * m.sensitivity.val) := by
  rw [c.optimal_action_threshold]
  change c.fp / (c.fp + c.fn) ≤ _ / _ ↔ _
  rw [div_le_div_iff₀ c.total_pos m.observable]
  constructor <;> intro h <;> linarith only [h]

open DDF.Foundations.StatisticalPowerAndEvidence

private def frequency (k n : ℕ) (hk : k ≤ n) (hn : 0 < n) : unitInterval :=
  ⟨countRate k n, countRate_mem_unitInterval hk hn⟩

/-- In a cohort of 100, five face danger. Four of those five report, as do
nineteen of the remaining ninety-five. A single report selects the reporting group. -/
def cohortReport : ReportModel where
  prior := frequency 5 100 (by decide) (by decide)
  sensitivity := frequency 4 5 (by decide) (by decide)
  falseAlarm := frequency 19 95 (by decide) (by decide)
  observable := by norm_num [frequency, countRate]

/-- A single informative report crosses the protective threshold from below
while its posterior remains strictly below preponderance. -/
theorem single_report_triggers_protection :
    cohortReport.falseAlarm.val < cohortReport.sensitivity.val ∧
    cohortReport.prior.val < ImmediateProtection.cutoff ∧
    cohortReport.posterior.val = 4 / 23 ∧
    ImmediateProtection.cutoff < cohortReport.posterior.val ∧
    cohortReport.posterior.val < Preponderance.cutoff := by
  norm_num [cohortReport, frequency, countRate, posterior, cutoffs.1, cutoffs.2.1]

/-- The same two reporting probabilities at prevalence one percent. -/
def rareConditionReport : ReportModel where
  prior := frequency 1 100 (by decide) (by decide)
  sensitivity := cohortReport.sensitivity
  falseAlarm := cohortReport.falseAlarm
  observable := by norm_num [cohortReport, frequency, countRate]

/-- With the same informative report but a lower prior, the posterior rises
to four in 103 and remains below the protective threshold. -/
theorem informative_report_below_cutoff :
    rareConditionReport.prior.val < rareConditionReport.posterior.val ∧
    rareConditionReport.posterior.val = 4 / 103 ∧
    ¬ ImmediateProtection.costs.Optimal rareConditionReport.posterior.val .act := by
  rw [Costs.optimal_action_threshold]
  change _ ∧ _ ∧ ¬ ImmediateProtection.cutoff ≤ _
  norm_num [rareConditionReport, cohortReport, frequency, countRate, posterior, cutoffs.1]

end ReportModel

end

end DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards
