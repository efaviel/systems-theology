import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cognitive debunking of religious belief

Fix a proposition and its negation. The observation can be an endorsement, a specified
level of conviction, or the discovery of a particular causal history. Each observation
has its own likelihoods. The model separates incentives to endorse from discrimination
between the two hypotheses. The finite experiments exhibit possible effects of learning
a causal history. Their likelihoods are parameters of the experiments.
-/

namespace DDF.Rivals.CognitiveDebunkingOfReligion

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Probabilities of the same observed event in the two hypothesis worlds. -/
structure Channel where
  hit : unitInterval
  falseAlarm : unitInterval

def Channel.TruthInsensitive (c : Channel) : Prop := c.hit.val = c.falseAlarm.val

/-- Positive alternative likelihood gives a finite, interpretable real factor. -/
def Channel.Supported (c : Channel) : Prop := 0 < c.falseAlarm.val

def Channel.factor (c : Channel) (_ : c.Supported) : ℝ := c.hit.val / c.falseAlarm.val

/-- States a numerical factor together with evidence that its denominator is positive. -/
def Channel.HasFactor (c : Channel) (k : ℝ) : Prop := ∃ hs : c.Supported, c.factor hs = k

theorem hasFactor_iff (c : Channel) (k : ℝ) :
    c.HasFactor k ↔ 0 < c.falseAlarm.val ∧ c.hit.val = k * c.falseAlarm.val := by
  constructor
  · rintro ⟨hs, hk⟩
    exact ⟨hs, (div_eq_iff hs.ne').1 hk⟩
  · rintro ⟨hs, hk⟩
    exact ⟨hs, (div_eq_iff hs.ne').2 hk⟩

/-- Algebraic neutrality criterion for one specified, supported observation. -/
theorem genuine_debunking (c : Channel) (hs : c.Supported) :
    c.factor hs = 1 ↔ c.TruthInsensitive := by
  change c.hit.val / c.falseAlarm.val = 1 ↔ c.hit.val = c.falseAlarm.val
  rw [div_eq_iff hs.ne', one_mul]

/-- A zero factor characterizes zero target likelihood for this event. -/
theorem refutation_iff (c : Channel) (hs : c.Supported) :
    c.factor hs = 0 ↔ c.hit.val = 0 := by
  simp [Channel.factor, div_eq_zero_iff, hs.ne']

theorem adverse_evidence_iff (c : Channel) (hs : c.Supported) :
    c.factor hs < 1 ↔ c.hit.val < c.falseAlarm.val := by
  rw [Channel.factor, div_lt_iff₀ hs, one_mul]

theorem genetic_fallacy_boundary (c : Channel) (hs : c.Supported) (h : c.TruthInsensitive) :
    c.factor hs = 1 ∧ c.factor hs ≠ 0 := by
  have neutral := (genuine_debunking c hs).2 h
  exact ⟨neutral, neutral ▸ one_ne_zero⟩

/-- The size of a departure from neutrality depends on the base false-alarm rate. -/
theorem factor_deviation (c : Channel) (hs : c.Supported) :
    |c.factor hs - 1| = |c.hit.val - c.falseAlarm.val| / c.falseAlarm.val := by
  rw [Channel.factor, div_sub_one hs.ne', abs_div, abs_of_pos hs]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Read a measurable observation under two normalized hypothesis laws. -/
def eventChannel (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f]
    (event : Set Ω) (_ : MeasurableSet event := by first | exact .of_discrete | measurability) : Channel :=
  ⟨⟨t.real event, measureReal_nonneg, measureReal_le_one⟩,
   ⟨f.real event, measureReal_nonneg, measureReal_le_one⟩⟩

/-- A positive-probability context supplies a normalized conditional law. -/
def conditionedLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω}
    (_ : MeasurableSet E) (h : 0 < μ.real E) : ProbabilityMeasure Ω :=
  ⟨μ[|E], cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top μ E)).mp h.ne')⟩

/-- An incremental comparison uses a context with positive mass in each world. -/
def conditionalChannel (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f]
    {E : Set Ω} (hE : MeasurableSet E) (ht : 0 < t.real E) (hf : 0 < f.real E)
    (B : Set Ω) (hB : MeasurableSet B := by first | exact .of_discrete | measurability) : Channel :=
  eventChannel (conditionedLaw t hE ht) (conditionedLaw f hE hf) B hB

theorem certain_observation_neutral (t f : Measure Ω)
    [IsProbabilityMeasure t] [IsProbabilityMeasure f] :
    (eventChannel t f univ).HasFactor 1 := by
  simp [hasFactor_iff, eventChannel]

/-- Conditioning the false point mass on true fails the normalization requirement. -/
example : ¬ IsProbabilityMeasure ((Measure.dirac false)[|{true}]) := by
  intro h
  have mass := h.measure_univ
  simp [cond_apply (measurableSet_singleton true)] at mass

/-- The trivial sigma algebra on two points excludes a singleton observation. -/
example : ¬ MeasurableSet[⊥] ({true} : Set Bool) := by
  rw [MeasurableSpace.measurableSet_bot_iff]
  rintro (empty | all)
  · exact Set.singleton_ne_empty _ empty
  · have h : false ∈ ({true} : Set Bool) := all ▸ mem_univ false
    simp at h

/-- The endpoint has factor zero against a point mass there. It belongs to the
uniform target's support, and every positive-width interval from it has positive mass. -/
theorem uniform_singleton_zero_factor :
    (eventChannel (volume : Measure unitInterval) (Measure.dirac 0) {0}).HasFactor 0 ∧
      (0 : unitInterval) ∈ (volume : Measure unitInterval).support ∧
      ∀ r : unitInterval, 0 < r.val → 0 < (volume : Measure unitInterval).real (Icc 0 r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hasFactor_iff, eventChannel, measureReal_def]
  · apply (Measure.mem_support_iff_forall _).2
    intro U hU
    obtain ⟨r, hr, sub⟩ := exists_Ico_subset_of_mem_nhds hU
      (show (Ioi (0 : unitInterval)).Nonempty from ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩)
    apply lt_of_lt_of_le _ (measure_mono sub)
    simpa [unitInterval.volume_Ico] using (show 0 < r.val from hr)
  · intro r hr
    simpa [measureReal_def, ENNReal.toReal_ofReal hr.le] using hr

/-- Equality of the full conviction-score laws neutralizes every supported measurable
score range, including extreme tails and combinations of reported features. -/
theorem conviction_from_equal_laws {Score : Type*} [MeasurableSpace Score]
    (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f]
    {score : Ω → Score} (hm : Measurable score) (same : t.map score = f.map score)
    {range : Set Score} (hr : MeasurableSet range) (hs : 0 < f.real (score ⁻¹' range)) :
    (eventChannel t f (score ⁻¹' range) (hm hr)).HasFactor 1 := by
  have mass := congrArg (fun law : Measure Score => law range) same
  simp only [Measure.map_apply hm hr] at mass
  exact ⟨hs, (genuine_debunking (eventChannel t f (score ⁻¹' range) (hm hr)) hs).2
    (congrArg ENNReal.toReal mass)⟩

/-- Applied to the law of a whole record, neutrality of every supported measurable
report characterizes equality of the laws. Complements also determine the null events. -/
theorem full_record_neutral_iff (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f] :
    t = f ↔ ∀ (R : Set Ω) (hR : MeasurableSet R), 0 < f.real R →
      (eventChannel t f R hR).HasFactor 1 := by
  constructor
  · rintro rfl R hR hs
    exact ⟨hs, (genuine_debunking (eventChannel t t R hR) hs).2 rfl⟩
  · intro neutral
    ext R hR
    apply (measureReal_eq_measureReal_iff ..).mp
    have equal {S : Set Ω} (hS : MeasurableSet S) (hs : 0 < f.real S) : t.real S = f.real S := by
      obtain ⟨h, hk⟩ := neutral S hS hs
      exact (genuine_debunking _ h).1 hk
    by_cases hr : 0 < f.real R
    · exact equal hR hr
    · have zero : f.real R = 0 := le_antisymm (le_of_not_gt hr) measureReal_nonneg
      have pos : 0 < f.real Rᶜ := by simp [probReal_compl_eq_one_sub hR, zero]
      have compl := equal hR.compl pos
      rw [probReal_compl_eq_one_sub hR, probReal_compl_eq_one_sub hR] at compl
      linarith

/-- At a positive common output rate the actual conditional posterior equals the prior. -/
theorem posterior_eq_prior (μ : Measure Ω) [IsProbabilityMeasure μ] {H B : Set Ω}
    (hH : MeasurableSet H) (hB : MeasurableSet B)
    (ht : 0 < μ.real H) (hf : 0 < μ.real Hᶜ)
    (hs : (eventChannel (conditionedLaw μ hH ht) (conditionedLaw μ hH.compl hf) B hB).Supported)
    (blind : (eventChannel (conditionedLaw μ hH ht) (conditionedLaw μ hH.compl hf) B hB).TruthInsensitive) :
    μ[|B].real H = μ.real H := by
  change 0 < μ[|Hᶜ].real B at hs
  change μ[|H].real B = μ[|Hᶜ].real B at blind
  have total := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := B) hH μ)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at total
  simp only [ENNReal.toReal_mul, ← measureReal_def] at total
  rw [blind, probReal_compl_eq_one_sub hH] at total
  have mass : μ.real B = μ[|Hᶜ].real B := by linarith
  have bayes := congrArg ENNReal.toReal (cond_eq_inv_mul_cond_mul hB hH μ)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def] at bayes
  rw [bayes, mass, blind, inv_mul_cancel₀ hs.ne', one_mul]

private theorem real_cond_mul (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω}
    (hE : MeasurableSet E) (B : Set Ω) :
    μ[|E].real B * μ.real E = μ.real (E ∩ B) := by
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (cond_mul_eq_inter hE B μ)

/-- Chain rule for a joint observation. The second factor conditions on the first. -/
theorem joint_factor (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f]
    {E B : Set Ω} (hE : MeasurableSet E) (hB : MeasurableSet B)
    (ht : 0 < t.real E) (he : (eventChannel t f E hE).Supported)
    (hb : (conditionalChannel t f hE ht he B hB).Supported) :
    ∃ hj : (eventChannel t f (E ∩ B) (hE.inter hB)).Supported,
      (eventChannel t f (E ∩ B) (hE.inter hB)).factor hj =
        (eventChannel t f E hE).factor he * (conditionalChannel t f hE ht he B hB).factor hb := by
  have hj : 0 < f.real (E ∩ B) := (real_cond_mul f hE B) ▸ mul_pos hb he
  refine ⟨hj, ?_⟩
  change t.real (E ∩ B) / f.real (E ∩ B) = _ * _
  rw [← real_cond_mul t hE B, ← real_cond_mul f hE B, mul_div_mul_comm, mul_comm]
  rfl

/-- Recover the incremental factor from the first and joint observations. The
positive first factor and the supported joint record supply all conditioning guards. -/
theorem incremental_factor_of_joint (t f : Measure Ω) [IsProbabilityMeasure t] [IsProbabilityMeasure f]
    {E B : Set Ω} (hE : MeasurableSet E) (hB : MeasurableSet B) {a j : ℝ} (ha : 0 < a)
    (first : (eventChannel t f E hE).HasFactor a)
    (joint : (eventChannel t f (E ∩ B) (hE.inter hB)).HasFactor j) :
    ∃ (ht : 0 < t.real E) (hf : 0 < f.real E), (conditionalChannel t f hE ht hf B hB).HasFactor (j / a) := by
  obtain ⟨hf, mass⟩ := (hasFactor_iff _ _).1 first
  change 0 < f.real E at hf
  change t.real E = a * f.real E at mass
  have ht : 0 < t.real E := mass.symm ▸ mul_pos ha hf
  obtain ⟨he, hfirst⟩ := first
  obtain ⟨hj, hjoint⟩ := joint
  have hb : (conditionalChannel t f hE ht hf B hB).Supported := by
    change 0 < f[|E].real B
    apply (mul_pos_iff_of_pos_right hf).1
    rw [real_cond_mul f hE B]
    exact hj
  obtain ⟨_, chain⟩ := joint_factor t f hE hB ht he hb
  refine ⟨ht, hf, hb, (eq_div_iff ha.ne').2 ?_⟩
  rw [mul_comm, ← hfirst, ← chain, hjoint]

/-- For external data with positive mass on both sides, preservation is equivalent to equal
report rates after those data. Conditional independence is a sufficient special case. -/
theorem external_factor_preserved_iff (t f : Measure Ω)
    [IsProbabilityMeasure t] [IsProbabilityMeasure f] {E : Set Ω} (hE : MeasurableSet E)
    {B : Set Ω} (hB : MeasurableSet B) (ht : 0 < t.real E) (he : (eventChannel t f E hE).Supported)
    (hb : (conditionalChannel t f hE ht he B hB).Supported) :
    ∃ hj : (eventChannel t f (E ∩ B) (hE.inter hB)).Supported,
      ((eventChannel t f (E ∩ B) (hE.inter hB)).factor hj = (eventChannel t f E hE).factor he ↔
        (conditionalChannel t f hE ht he B hB).TruthInsensitive) := by
  obtain ⟨hj, chain⟩ := joint_factor t f hE hB ht he hb
  refine ⟨hj, ?_⟩
  rw [chain, ← genuine_debunking _ hb]
  have pos : 0 < (eventChannel t f E hE).factor he := div_pos ht he
  constructor
  · intro h
    apply mul_left_cancel₀ pos.ne'
    simpa only [mul_one] using h
  · intro h
    rw [h, mul_one]

/-- Within-hypothesis independence preserves the external factor, including zero. -/
theorem independent_external_evidence (t f : Measure Ω)
    [IsProbabilityMeasure t] [IsProbabilityMeasure f] {E B : Set Ω}
    (hE : MeasurableSet E) (hB : MeasurableSet B)
    (it : IndepSet E B t) (if_ : IndepSet E B f)
    (he : (eventChannel t f E hE).Supported) (hb : (eventChannel t f B hB).Supported)
    (blind : (eventChannel t f B hB).TruthInsensitive) :
    ∃ hj : (eventChannel t f (E ∩ B) (hE.inter hB)).Supported,
      (eventChannel t f (E ∩ B) (hE.inter hB)).factor hj = (eventChannel t f E hE).factor he := by
  have product (μ : Measure Ω) (hi : IndepSet E B μ) :
      μ.real (E ∩ B) = μ.real E * μ.real B := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal hi.measure_inter_eq_mul
  change t.real B = f.real B at blind
  change 0 < f.real B at hb
  have hj : 0 < f.real (E ∩ B) := (product f if_).symm ▸ mul_pos he hb
  refine ⟨hj, ?_⟩
  change t.real (E ∩ B) / f.real (E ∩ B) = t.real E / f.real E
  rw [product t it, product f if_, blind, mul_div_mul_right _ _ hb.ne']

/-! ## Why a frequent endorsement can be adaptive -/

/-- Costs on a common scale. The cue concerns apparent local agency. The proposition
being assessed may concern a religious interpretation of that experience. -/
structure CognitiveContext where
  apparentAgency : unitInterval
  missedAgentCost : ℝ≥0
  falseAlarmCost : ℝ≥0
  predictionError : Bool → ℝ≥0
  mortalityDistress : Bool → ℝ≥0
  coordinationLoss : Bool → ℝ≥0

/-- The two acts are endorsement and withholding. The expected local loss combines
asymmetric detection costs, predictive error, mortality distress and social coordination. -/
def CognitiveContext.loss (c : CognitiveContext) (endorse : Bool) : ℝ :=
  (if endorse then (1 - c.apparentAgency.val) * c.falseAlarmCost
   else c.apparentAgency.val * c.missedAgentCost) +
    c.predictionError endorse + c.mortalityDistress endorse + c.coordinationLoss endorse

/-- Exact decision threshold for this loss model. Ties are left with withholding. -/
theorem endorsement_threshold (c : CognitiveContext) :
    c.loss true < c.loss false ↔
      (1 - c.apparentAgency.val) * c.falseAlarmCost - c.apparentAgency.val * c.missedAgentCost <
        ((c.predictionError false : ℝ) - c.predictionError true) +
        ((c.mortalityDistress false : ℝ) - c.mortalityDistress true) +
        ((c.coordinationLoss false : ℝ) - c.coordinationLoss true) := by
  simp [CognitiveContext.loss]
  constructor <;> intro h <;> linarith

/-- One prediction step adds a gain-weighted sensory error to the prior estimate
of local agency. The gain represents the weight assigned to the new signal. -/
def updatePrediction (prior gain sensory : unitInterval) : unitInterval :=
  ⟨prior.val + gain.val * (sensory.val - prior.val), by
    nlinarith [mul_nonneg (sub_nonneg.mpr gain.2.2) prior.2.1, mul_nonneg gain.2.1 sensory.2.1],
    by nlinarith [mul_nonneg (sub_nonneg.mpr gain.2.2) (sub_nonneg.mpr prior.2.2),
      mul_nonneg gain.2.1 (sub_nonneg.mpr sensory.2.2)]⟩

private def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Each action predicts presence or absence of agency. Its expected binary
prediction error is the updated probability of the opposite outcome. -/
def predictiveContext (gain : unitInterval) (salient : Bool) : CognitiveContext :=
  let prior : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let belief := updatePrediction prior gain (if salient then 1 else 0)
  { apparentAgency := belief
    missedAgentCost := 4
    falseAlarmCost := 1
    predictionError := fun endorse =>
      if endorse then unitInterval.toNNReal (unitInterval.symm belief) else unitInterval.toNNReal belief
    mortalityDistress := fun endorse => if endorse then 0 else 1 / 5
    coordinationLoss := fun endorse => if endorse then 0 else 1 / 5 }

def cueContext := predictiveContext half

def endorses : Set Bool := {x | (cueContext x).loss true < (cueContext x).loss false}

theorem cue_policy_strictly_selects :
    (cueContext true).loss true < (cueContext true).loss false ∧
    (cueContext false).loss false < (cueContext false).loss true := by
  norm_num [cueContext, CognitiveContext.loss, predictiveContext, updatePrediction, half,
    unitInterval.coe_symm_eq]

/-- The same optimizing policy is used in both worlds. The cue laws may differ. -/
def policyChannel (p q : unitInterval) : Channel :=
  eventChannel Ber(true, false, p) Ber(true, false, q) endorses

theorem policy_rates (p q : unitInterval) :
    (policyChannel p q).hit.val = p.val ∧ (policyChannel p q).falseAlarm.val = q.val := by
  have hy : true ∈ endorses := cue_policy_strictly_selects.1
  have hn : false ∉ endorses := not_lt_of_gt cue_policy_strictly_selects.2
  exact ⟨bernoulliMeasure_real_apply_of_mem_of_notMem p .of_discrete hy hn,
    bernoulliMeasure_real_apply_of_mem_of_notMem q .of_discrete hy hn⟩

/-- For the same cue law, increasing the sensory gain from zero to one half
changes the endorsement rate from zero to the prevalence of salient cues. -/
theorem sensory_gain_changes_report_rate (p : unitInterval) :
    let reports (g : unitInterval) := {s | (predictiveContext g s).loss true <
      (predictiveContext g s).loss false}
    Ber(true, false, p).real (reports 0) = 0 ∧ Ber(true, false, p).real (reports half) = p.val := by
  refine ⟨bernoulliMeasure_real_apply_of_notMem_of_notMem p .of_discrete ?_ ?_,
    (policy_rates p p).1⟩ <;>
    norm_num [Set.mem_ofPred_eq, predictiveContext, CognitiveContext.loss, updatePrediction,
      unitInterval.coe_symm_eq]

private def frequent : unitInterval := ⟨19 / 20, by norm_num, by norm_num⟩
private def high : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
private def low : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- Frequency after one round of faithful transmission with positive expected numbers
of descendants. A coordination advantage may affect these numbers in either world. -/
def descendantShare (p : Set.Ioo (0 : ℝ) 1) (endorse withhold : {w : ℝ // 0 < w}) : ℝ :=
  p.val * endorse.val / (p.val * endorse.val + (1 - p.val) * withhold.val)

/-- Selection amplifies the disposition precisely when it has a transmission advantage. -/
theorem selection_increases_iff (p : Set.Ioo (0 : ℝ) 1) (a b : {w : ℝ // 0 < w}) :
    p.val < descendantShare p a b ↔ b.val < a.val := by
  have rest := sub_pos.mpr p.property.2
  have total := add_pos (mul_pos p.property.1 a.property) (mul_pos rest b.property)
  have gain : p.val * a.val - p.val * (p.val * a.val + (1 - p.val) * b.val) =
      (p.val * (1 - p.val)) * (a.val - b.val) := by ring
  rw [descendantShare, lt_div_iff₀ total, ← sub_pos, gain,
    mul_pos_iff_of_pos_left (mul_pos p.property.1 rest), sub_pos]

private def mixtureLaw (p : unitInterval) (a b : Measure Ω)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] : ProbabilityMeasure Ω :=
  ⟨unitInterval.toNNReal p • a + unitInterval.toNNReal (unitInterval.symm p) • b, by infer_instance⟩

private theorem mixture_rate (p : unitInterval) (a b : Measure Ω)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (S : Set Ω) :
    (mixtureLaw p a b : Measure Ω).real S = p.val * a.real S + (1 - p.val) * b.real S := by
  change (_ + _ : Measure Ω).real S = _
  rw [measureReal_add_apply]
  simp [unitInterval.coe_symm_eq]

/-- Sample the inherited disposition at descendant frequency p. Carriers and
noncarriers generate a salient cue with probabilities u and v respectively. -/
def inheritedCueLaw (p u v : unitInterval) : ProbabilityMeasure Bool :=
  mixtureLaw p Ber(true, false, u) Ber(true, false, v)

theorem inherited_report_rate (p u v : unitInterval) :
    (inheritedCueLaw p u v : Measure Bool).real endorses = p.val * u.val + (1 - p.val) * v.val := by
  rw [inheritedCueLaw, mixture_rate]
  exact congrArg₂ (fun x y : ℝ => p.val * x + (1 - p.val) * y)
    (policy_rates u u).1 (policy_rates v v).1

/-- Perfect expression of the inherited disposition gives the Bernoulli cue law
used by the decision policy. -/
theorem faithful_cue_law (p : unitInterval) :
    (inheritedCueLaw p 1 0 : Measure Bool) = Ber(true, false, p) := by
  simp only [inheritedCueLaw, bernoulliMeasure_one, bernoulliMeasure_zero]
  rfl

/-- A common 19-to-1 transmission advantage takes equal starting shares to the
cue mix in which the loss-minimizing endorsement occurs in 95 percent of both worlds. -/
theorem frequent_blind_endorsement :
    ∃ p : unitInterval,
      descendantShare ⟨1 / 2, by norm_num, by norm_num⟩ ⟨19, by norm_num⟩ ⟨1, by norm_num⟩ =
        p.val ∧ (inheritedCueLaw p 1 0 : Measure Bool) = Ber(true, false, p) ∧
      (policyChannel p p).hit.val = 19 / 20 ∧
      (policyChannel p p).falseAlarm.val = 19 / 20 ∧ (policyChannel p p).HasFactor 1 := by
  obtain ⟨ht, hf⟩ := policy_rates frequent frequent
  refine ⟨frequent, ?_, faithful_cue_law frequent, ht, hf, (hasFactor_iff _ _).2 ?_⟩
  · norm_num [descendantShare, frequent]
  · rw [ht, hf]
    norm_num [frequent]

/-- Shared causal implementation alone leaves the cue distribution unconstrained. -/
theorem same_policy_can_track_truth :
    ∃ p q : unitInterval, (policyChannel p q).HasFactor 3 := by
  obtain ⟨ht, hf⟩ := policy_rates high low
  refine ⟨high, low, (hasFactor_iff _ _).2 ?_⟩
  rw [ht, hf]
  norm_num [high, low]

/-- Varying only the two cue laws realizes any finite nonnegative factor under
the same prediction update and decision policy. -/
theorem policy_realizes_factor (k : ℝ) (hk : 0 ≤ k) :
    ∃ p q : unitInterval, (policyChannel p q).HasFactor k := by
  have h : 0 < 1 + k := by linarith
  let p : unitInterval := ⟨k / (1 + k), div_nonneg hk h.le, (div_le_one h).2 (by linarith)⟩
  let q : unitInterval := ⟨1 / (1 + k), (one_div_pos.mpr h).le, (div_le_one h).2 (by linarith)⟩
  obtain ⟨ht, hf⟩ := policy_rates p q
  refine ⟨p, q, (hasFactor_iff _ _).2 ?_⟩
  rw [ht, hf]
  exact ⟨one_div_pos.mpr h, by change k / (1 + k) = k * (1 / (1 + k)); ring⟩

/-! ## Two experiments with external evidence -/

/-- A product experiment couples a diagnostic external observation to the frequent
blind endorsement above. The external factor survives in the joint observation. -/
theorem independent_record_witness :
    ∃ (t f : ProbabilityMeasure (Bool × Bool)) (E B : Set (Bool × Bool)),
      (eventChannel t f B).HasFactor 1 ∧ (eventChannel t f E).HasFactor 3 ∧
      (eventChannel t f (E ∩ B)).HasFactor 3 := by
  let law (p : unitInterval) : ProbabilityMeasure (Bool × Bool) :=
    ⟨Ber(true, false, p).prod Ber(true, false, frequent), by infer_instance⟩
  let E : Set (Bool × Bool) := {true} ×ˢ univ
  let B : Set (Bool × Bool) := univ ×ˢ endorses
  have joint : E ∩ B = {true} ×ˢ endorses := by ext x; simp [E, B]
  have observed (p : unitInterval) : Ber(true, false, p).real {true} = p.val :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p .of_discrete (by simp) (by simp)
  have endorsed : Ber(true, false, frequent).real endorses = frequent.val :=
    (policy_rates frequent frequent).1
  refine ⟨law high, law low, E, B, ?_⟩
  simp only [hasFactor_iff, eventChannel, law, ProbabilityMeasure.coe_mk, joint, E, B,
    measureReal_prod_prod, probReal_univ, observed, endorsed, one_mul, mul_one]
  norm_num [high, low, frequent]

private def recordLaw (a b : Fin 4) : ProbabilityMeasure (Fin 4) :=
  ⟨Ber(a, b, low), by infer_instance⟩

/-- Two Bernoulli laws on four records. A neutral marginal report can interact with
external evidence so strongly that the conjunction has zero target likelihood. -/
theorem dependent_record_countermodel :
    ∃ (t f : ProbabilityMeasure (Fin 4)) (E B : Set (Fin 4)),
      (eventChannel t f B).HasFactor 1 ∧ (eventChannel t f E).HasFactor 3 ∧
      (eventChannel t f (E ∩ B)).HasFactor 0 := by
  classical
  let E : Set (Fin 4) := {1, 2}
  let B : Set (Fin 4) := {0, 2}
  refine ⟨recordLaw 0 1, recordLaw 2 3, E, B, ?_⟩
  simp only [hasFactor_iff, eventChannel, recordLaw, ProbabilityMeasure.coe_mk,
    bernoulliMeasure_real_apply low MeasurableSet.of_discrete, E, B, mem_inter_iff,
    mem_insert_iff, mem_singleton_iff]
  norm_num [low, unitInterval.coe_symm_eq]

/-- Endorsement has factor four. In the identified origin context everyone endorses.
Learning that origin after endorsement multiplies the updated odds by one quarter. -/
theorem learning_origin_undercuts_witness :
    ∃ (t f : ProbabilityMeasure (Fin 4)) (M B : Set (Fin 4)),
      (eventChannel t f B).HasFactor 4 ∧ (eventChannel t f M).HasFactor 1 ∧
      M ⊆ B ∧ (eventChannel t f (M ∩ B)).HasFactor 1 ∧
      ∃ (ht : 0 < t.toMeasure.real B) (hf : 0 < f.toMeasure.real B),
        (conditionalChannel t f (.of_discrete : MeasurableSet B) ht hf M).HasFactor (1 / 4) := by
  classical
  let M : Set (Fin 4) := {0, 2}
  let B : Set (Fin 4) := insert 1 M
  have subset : M ⊆ B := subset_insert _ _
  let t := recordLaw 0 1
  let f := recordLaw 2 3
  have rates : (eventChannel t f B).HasFactor 4 ∧ (eventChannel t f M).HasFactor 1 := by
    simp only [hasFactor_iff, eventChannel, t, f, recordLaw, ProbabilityMeasure.coe_mk,
      bernoulliMeasure_real_apply low MeasurableSet.of_discrete, B, M, mem_insert_iff, mem_singleton_iff]
    norm_num [low]
  have joint : (eventChannel t f (B ∩ M)).HasFactor 1 := by
    simpa only [inter_eq_right.mpr subset] using rates.2
  exact ⟨t, f, M, B, rates.1, rates.2, subset, by simpa only [inter_comm M B] using joint,
    incremental_factor_of_joint t f (E := B) (B := M) .of_discrete .of_discrete
      (a := 4) (j := 1) (by norm_num) rates.1 joint⟩

/-- The origin can also undercut only part of an evidential gain. It is marginally
neutral. Conditional on endorsement it halves the odds, leaving a joint factor of two. -/
theorem learning_origin_partly_undercuts_witness :
    ∃ (t f : ProbabilityMeasure (Fin 4)) (M B : Set (Fin 4)),
      (eventChannel t f B).HasFactor 4 ∧ (eventChannel t f M).HasFactor 1 ∧
      (eventChannel t f (B ∩ M)).HasFactor 2 ∧
      ∃ (ht : 0 < t.toMeasure.real B) (hf : 0 < f.toMeasure.real B),
        (conditionalChannel t f (.of_discrete : MeasurableSet B) ht hf M).HasFactor (1 / 2) := by
  classical
  let t : ProbabilityMeasure (Fin 4) := ⟨Ber(0, 1, half), by infer_instance⟩
  let f := mixtureLaw half Ber((0 : Fin 4), 2, half) (Measure.dirac 3)
  let M : Set (Fin 4) := {0, 2}
  let B : Set (Fin 4) := {0, 1}
  have rates : (eventChannel t f B).HasFactor 4 ∧ (eventChannel t f M).HasFactor 1 ∧
      (eventChannel t f (B ∩ M)).HasFactor 2 := by
    simp only [hasFactor_iff, eventChannel, t, ProbabilityMeasure.coe_mk, f, mixture_rate,
      bernoulliMeasure_real_apply half MeasurableSet.of_discrete, B, M, mem_insert_iff,
      mem_singleton_iff, mem_inter_iff]
    norm_num [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete, half,
      unitInterval.coe_symm_eq, Set.indicator]
  refine ⟨t, f, M, B, rates.1, rates.2.1, rates.2.2, ?_⟩
  simpa only [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
    incremental_factor_of_joint t f (E := B) (B := M) .of_discrete .of_discrete
      (a := 4) (j := 2) (by norm_num) rates.1 rates.2.2

/-- Both bits are fair in both worlds. They always agree in the target world and
are independent in the alternative. Observing two positive bits doubles the odds. -/
theorem neutral_marginals_informative_pair :
    let A : Set (Bool × Bool) := {true} ×ˢ univ
    let B : Set (Bool × Bool) := univ ×ˢ {true}
    ∃ t f : ProbabilityMeasure (Bool × Bool), (eventChannel t f A).HasFactor 1 ∧
      (eventChannel t f B).HasFactor 1 ∧ (eventChannel t f (A ∩ B)).HasFactor 2 := by
  classical
  dsimp only
  let t : ProbabilityMeasure (Bool × Bool) := ⟨Ber((true, true), (false, false), half), by infer_instance⟩
  let coin := Ber(true, false, half)
  let f : ProbabilityMeasure (Bool × Bool) := ⟨coin.prod coin, by dsimp [coin]; infer_instance⟩
  have both : ({true} ×ˢ (univ : Set Bool)) ∩ (univ ×ˢ {true}) = {true} ×ˢ {true} := by
    ext ⟨x, y⟩
    simp
  refine ⟨t, f, ?_⟩
  simp only [hasFactor_iff, eventChannel, t, f, coin, ProbabilityMeasure.coe_mk, both,
    measureReal_prod_prod, bernoulliMeasure_real_apply half MeasurableSet.of_discrete,
    mem_prod, mem_univ, mem_singleton_iff]
  norm_num [half]

/-! ## Scope of a debunking principle -/

inductive Inquiry where
  | religious | scientific | philosophical | debunkingThesis
  deriving DecidableEq

/-- Accuracy when truth and falsity receive equal testing weight. -/
def Channel.balancedAccuracy (c : Channel) : ℝ := (c.hit.val + (1 - c.falseAlarm.val)) / 2

theorem chance_accuracy_iff (c : Channel) :
    c.balancedAccuracy = 1 / 2 ↔ c.TruthInsensitive := by
  unfold Channel.balancedAccuracy Channel.TruthInsensitive
  constructor <;> intro h <;> linarith

/-- The premise specifies one binary report per inquiry. Each designated report
has chance balanced accuracy and its supported endorsement has neutral factor. -/
theorem global_debunking_symmetry (c : Inquiry → Channel)
    (global : ∀ d, (c d).TruthInsensitive) (d : Inquiry) :
    (c d).balancedAccuracy = 1 / 2 ∧ (∀ hs : (c d).Supported, (c d).factor hs = 1) := by
  exact ⟨(chance_accuracy_iff _).2 (global d), fun hs => (genuine_debunking _ hs).2 (global d)⟩

/-- The designated endorsement of the debunking thesis supplies no positive update
under the neutrality premise about that report. -/
theorem global_debunking_self_undercuts (c : Inquiry → Channel)
    (global : ∀ d, (c d).TruthInsensitive) :
    ¬ ∃ hs : (c .debunkingThesis).Supported, 1 < (c .debunkingThesis).factor hs := by
  rintro ⟨hs, gain⟩
  rw [(global_debunking_symmetry c global .debunkingThesis).2 hs] at gain
  exact lt_irrefl _ gain

/-- Cue laws may realize any assignment of finite nonnegative factors to inquiries
while the sensory update and decision rule are shared. -/
theorem inquiry_factor_assignment (k : Inquiry → ℝ≥0) :
    ∃ p q : Inquiry → unitInterval, ∀ d, (policyChannel (p d) (q d)).HasFactor (k d) := by
  choose p q h using fun d => policy_realizes_factor (k d) (k d).property
  exact ⟨p, q, h⟩

/-- Reversing the selective assignment is also consistent with the common policy. -/
example : ∃ p q : Inquiry → unitInterval, ∀ d,
    (policyChannel (p d) (q d)).HasFactor (if d = .religious then 3 else 1) := by
  simpa only [apply_ite ((↑) : ℝ≥0 → ℝ), NNReal.coe_ofNat, NNReal.coe_one] using
    inquiry_factor_assignment (fun d => if d = .religious then 3 else 1)

/-- The local thesis is consistent with truth-tracking science, philosophy and
reasoning about debunking, even with a common cognitive decision policy. -/
theorem selective_debunking_consistent :
    ∃ c : Inquiry → Channel, (c .religious).HasFactor 1 ∧
      ∀ d, d ≠ .religious → (c d).HasFactor 3 ∧ (c d).balancedAccuracy = 3 / 4 := by
  let c (d : Inquiry) := if d = .religious then policyChannel frequent frequent
    else policyChannel high low
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨ht, hf⟩ := policy_rates frequent frequent
    simp only [c, ite_true, hasFactor_iff, ht, hf, one_mul, and_true]
    norm_num [frequent]
  · intro d hd
    obtain ⟨ht, hf⟩ := policy_rates high low
    simp only [c, ite_eq_right hd, hasFactor_iff, Channel.balancedAccuracy, ht, hf]
    norm_num [high, low]

end

end DDF.Rivals.CognitiveDebunkingOfReligion
