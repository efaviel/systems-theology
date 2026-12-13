import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Self versus non-self recognition

An activation event has two probabilities, one among pathogen encounters and
one among healthy self encounters. The same observable score and decision rule
apply to both classes. An activation on healthy self models a false alarm.

Raising a score cutoff removes precisely a half-open band of observations.
Requiring a second signal removes the primary activations lacking confirmation.
Both rules are instances of nested measurable decision events. Rate and loss
calculations require a proof that activation is measurable. Lean can infer
this proof from a measurable score or from the component signal events.
-/

namespace DDF.Biology.ImmunologySelfVsNonSelfRecognition

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Laws of the observable signals within the two encounter classes. -/
structure ClassLaws (Ω : Type*) [MeasurableSpace Ω] where
  pathogen : Measure Ω
  healthy : Measure Ω
  pathogen_prob : IsProbabilityMeasure pathogen
  healthy_prob : IsProbabilityMeasure healthy

attribute [instance] ClassLaws.pathogen_prob ClassLaws.healthy_prob

/-- Sensitivity, the fraction of pathogen encounters triggering activation. -/
def TPR (m : ClassLaws Ω) (A : Set Ω) (_hA : MeasurableSet A := by measurability) : ℝ :=
  m.pathogen.real A

/-- Autoimmune false-alarm probability conditional on healthy self. -/
def FPR (m : ClassLaws Ω) (A : Set Ω) (_hA : MeasurableSet A := by measurability) : ℝ :=
  m.healthy.real A

/-- Probability of a missed response conditional on a pathogen encounter. -/
def FNR (m : ClassLaws Ω) (A : Set Ω) (hA : MeasurableSet A := by measurability) : ℝ :=
  1 - TPR m A hA

/-- Probability of sparing healthy self. -/
def specificity (m : ClassLaws Ω) (A : Set Ω) (hA : MeasurableSet A := by measurability) : ℝ :=
  1 - FPR m A hA

/-- The two complementary rates are the class probabilities of silence. -/
theorem silence_probabilities (m : ClassLaws Ω) {A : Set Ω} (hA : MeasurableSet A) :
    m.pathogen.real Aᶜ = FNR m A ∧ m.healthy.real Aᶜ = specificity m A :=
  ⟨probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA⟩

section Decisions

/-- When confirmation retains a subset of the primary activations, the false
alarms avoided and additional misses are the healthy and pathogen masses of
the same discarded event. -/
theorem triage_adjudication_balance (m : ClassLaws Ω) {triage adjudicate : Set Ω}
    (nested : adjudicate ⊆ triage) (hm : MeasurableSet adjudicate)
    (ht : MeasurableSet triage := by measurability) :
    FPR m triage - FPR m adjudicate = m.healthy.real (triage \ adjudicate) ∧
    FNR m adjudicate - FNR m triage = m.pathogen.real (triage \ adjudicate) := by
  constructor
  · exact (measureReal_sdiff (μ := m.healthy) nested hm).symm
  · rw [measureReal_sdiff nested hm]
    unfold FNR TPR
    ring

/-- Activation includes a signal exactly at the cutoff. -/
def activation (score : Ω → ℝ) (cutoff : ℝ) : Set Ω := score ⁻¹' Ici cutoff

/-- Every cutoff of an observable score defines a measurable decision. -/
@[measurability] theorem measurableSet_activation {score : Ω → ℝ} (hs : Measurable score)
    (cutoff : ℝ) : MeasurableSet (activation score cutoff) :=
  hs measurableSet_Ici

/-- The two changes in error rates equal the class masses in the discarded
score band. The lower endpoint is included and the upper endpoint is retained. -/
theorem threshold_band_balance (m : ClassLaws Ω) {score : Ω → ℝ} (hs : Measurable score)
    {lo hi : ℝ} (h : lo ≤ hi) :
    FPR m (activation score lo) - FPR m (activation score hi) =
        m.healthy.real (score ⁻¹' Ico lo hi) ∧
    FNR m (activation score hi) - FNR m (activation score lo) =
        m.pathogen.real (score ⁻¹' Ico lo hi) := by
  have nested : activation score hi ⊆ activation score lo := fun _ hx ↦ h.trans hx
  have band : activation score lo \ activation score hi = score ⁻¹' Ico lo hi := by
    rw [← Ici_sdiff_Ici]
    rfl
  simpa only [band] using triage_adjudication_balance m nested (measurableSet_activation hs hi)

/-- The ROC coordinates fall together as the cutoff rises. Specificity and
the missed-pathogen rate both rise, with weak inequalities allowing atoms and gaps. -/
theorem sensitivity_specificity_tradeoff (m : ClassLaws Ω) (score : Ω → ℝ)
    (hs : Measurable score := by measurability) :
    Antitone (fun t ↦ TPR m (activation score t)) ∧
    Antitone (fun t ↦ FPR m (activation score t)) ∧
    Monotone (fun t ↦ specificity m (activation score t)) ∧
    Monotone (fun t ↦ FNR m (activation score t)) := by
  have nested {lo hi : ℝ} (h : lo ≤ hi) : activation score hi ⊆ activation score lo :=
    fun _ hx ↦ h.trans hx
  have ht : Antitone (fun t ↦ TPR m (activation score t)) :=
    fun _ _ h ↦ measureReal_mono (nested h)
  have hf : Antitone (fun t ↦ FPR m (activation score t)) :=
    fun _ _ h ↦ measureReal_mono (nested h)
  exact ⟨ht, hf, fun _ _ h ↦ sub_le_sub_left (hf h) 1, fun _ _ h ↦ sub_le_sub_left (ht h) 1⟩

/-- A strict change in either error occurs exactly when the corresponding
class puts positive mass in the discarded band. -/
theorem threshold_strict_iff (m : ClassLaws Ω) {score : Ω → ℝ} (hs : Measurable score)
    {lo hi : ℝ} (h : lo ≤ hi) :
    (FPR m (activation score hi) < FPR m (activation score lo) ↔
      0 < m.healthy.real (score ⁻¹' Ico lo hi)) ∧
    (FNR m (activation score lo) < FNR m (activation score hi) ↔
      0 < m.pathogen.real (score ⁻¹' Ico lo hi)) := by
  obtain ⟨hf, hm⟩ := threshold_band_balance m hs h
  rw [← hf, ← hm, sub_pos, sub_pos]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Population loss with class prevalence π and costs for an autoimmune
activation and a missed pathogen encounter, respectively. -/
def expectedLoss (m : ClassLaws Ω) (π : unitInterval) (alarmCost missCost : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet A := by measurability) : ℝ :=
  (1 - π.val) * alarmCost * FPR m A hA + π.val * missCost * FNR m A hA

/-- Raising the cutoff improves expected loss precisely when the healthy
mass spared outweighs the pathogen mass missed after prevalence and cost weighting. -/
theorem higher_cutoff_reduces_loss_iff (m : ClassLaws Ω) (π : unitInterval)
    (alarmCost missCost : ℝ≥0) {score : Ω → ℝ} (hs : Measurable score)
    {lo hi : ℝ} (h : lo ≤ hi) :
    expectedLoss m π alarmCost missCost (activation score hi) <
        expectedLoss m π alarmCost missCost (activation score lo) ↔
      π.val * missCost * m.pathogen.real (score ⁻¹' Ico lo hi) <
        (1 - π.val) * alarmCost * m.healthy.real (score ⁻¹' Ico lo hi) := by
  obtain ⟨hf, hm⟩ := threshold_band_balance m hs h
  rw [← hf, ← hm]
  unfold expectedLoss
  constructor <;> intro hlt <;> linarith only [hlt]

end Decisions

section Population

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {P A : Set Ω}

/-- The healthy class has the complementary share of the population. -/
theorem healthy_prevalence_eq_one_sub (hP : MeasurableSet P) : μ.real Pᶜ = 1 - μ.real P :=
  probReal_compl_eq_one_sub hP

/-- Conditioning on a measurable pathogen event and its complement yields the
two class laws when both classes have positive mass. -/
def conditionedLaws (P : Set Ω) (hp : μ P ≠ 0) (hq : μ Pᶜ ≠ 0)
    (_hP : MeasurableSet P := by measurability) : ClassLaws Ω where
  pathogen := μ[|P]
  healthy := μ[|Pᶜ]
  pathogen_prob := cond_isProbabilityMeasure hp
  healthy_prob := cond_isProbabilityMeasure hq

/-- The probability that an activated encounter is a pathogen encounter.
Posterior interpretations below require a positive probability of activation. -/
def positivePredictiveValue (P A : Set Ω) (_hP : MeasurableSet P := by measurability)
    (_hA : MeasurableSet A := by measurability) : ℝ := (μ[P | A]).toReal

/-- The population activation rate is a mixture of the two class rates with
mixing weight π equal to the pathogen prevalence. -/
theorem activation_probability (hP : MeasurableSet P) (hp : μ P ≠ 0) (hq : μ Pᶜ ≠ 0)
    (A : Set Ω) (hA : MeasurableSet A := by measurability) :
    let m := conditionedLaws μ P hp hq
    let π := μ.real P
    μ.real A = π * TPR m A + (1 - π) * FPR m A := by
  dsimp only
  rw [← healthy_prevalence_eq_one_sub μ hP]
  have h := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := A) hP μ)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simpa only [TPR, FPR, conditionedLaws, measureReal_def, ENNReal.toReal_mul,
    mul_comm] using h.symm

/-- Bayes' theorem for the actual conditional probability given activation. -/
theorem positivePredictiveValue_eq_bayes (hP : MeasurableSet P) (hA : MeasurableSet A)
    (hp : μ P ≠ 0) (hq : μ Pᶜ ≠ 0) (ha : 0 < μ.real A) :
    let m := conditionedLaws μ P hp hq
    let π := μ.real P
    positivePredictiveValue μ P A = π * TPR m A / (π * TPR m A + (1 - π) * FPR m A) := by
  dsimp only
  rw [← activation_probability μ hP hp hq A, eq_div_iff ha.ne']
  have joint := cond_mul_eq_inter hA P μ
  rw [inter_comm A P, ← cond_mul_eq_inter hP A μ] at joint
  simpa only [positivePredictiveValue, TPR, conditionedLaws, measureReal_def,
    ENNReal.toReal_mul, mul_comm] using congrArg ENNReal.toReal joint

/-- An activation raises the posterior above the base rate precisely when it
is more frequent among pathogen encounters than among healthy encounters. -/
theorem posterior_exceeds_prevalence_iff (hP : MeasurableSet P) (hA : MeasurableSet A)
    (hp : μ P ≠ 0) (hq : μ Pᶜ ≠ 0) (ha : 0 < μ.real A) :
    let m := conditionedLaws μ P hp hq
    μ.real P < positivePredictiveValue μ P A ↔ FPR m A < TPR m A := by
  let m := conditionedLaws μ P hp hq
  let π : unitInterval := ⟨μ.real P, measureReal_nonneg, measureReal_le_one⟩
  let a : unitInterval := ⟨TPR m A, measureReal_nonneg, measureReal_le_one⟩
  let b : unitInterval := ⟨FPR m A, measureReal_nonneg, measureReal_le_one⟩
  have hπ : 0 < π.val := ENNReal.toReal_pos hp (measure_ne_top μ P)
  have hself : 0 < μ.real Pᶜ := ENNReal.toReal_pos hq (measure_ne_top μ Pᶜ)
  rw [probReal_compl_eq_one_sub hP] at hself
  have hmix : 0 < π.val * a.val + (1 - π.val) * b.val :=
    (activation_probability μ hP hp hq A) ▸ ha
  dsimp only
  rw [positivePredictiveValue_eq_bayes μ hP hA hp hq ha]
  exact DDF.Foundations.ProbabilityAndBayesianInference.viability_evidence_favors_iff
    π a b hπ (sub_pos.mp hself) hmix

end Population

section Confirmation

/-- Independent signal events have multiplicative joint probability under the
specified class law. Independence in the pooled population is a different hypothesis. -/
private theorem joint_probability {ν : Measure Ω} {A B : Set Ω} (hind : IndepSet A B ν) :
    ν.real (A ∩ B) = ν.real A * ν.real B := by
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal hind.measure_inter_eq_mul

/-- Co-stimulation strictly reduces autoimmune false alarms when the first
signal has positive healthy probability and the independent confirmation can fail. -/
theorem two_signal_costimulation_gain (m : ClassLaws Ω) {primary danger : Set Ω}
    (hind : IndepSet primary danger m.healthy)
    (hprimary : 0 < m.healthy.real primary) (hdanger : m.healthy.real danger < 1)
    (hp : MeasurableSet primary := by measurability)
    (hd : MeasurableSet danger := by measurability) :
    FPR m (primary ∩ danger) = FPR m primary * FPR m danger ∧
    FPR m (primary ∩ danger) < FPR m primary := by
  have product := joint_probability hind
  refine ⟨product, ?_⟩
  rw [show FPR m (primary ∩ danger) = _ from product]
  exact mul_lt_of_lt_one_right hprimary hdanger

/-- Under pathogen-class independence, the added miss probability equals the
primary sensitivity times the chance that danger confirmation is absent. -/
theorem costimulation_miss_increment (m : ClassLaws Ω) {primary danger : Set Ω}
    (hind : IndepSet primary danger m.pathogen)
    (hp : MeasurableSet primary := by measurability)
    (hd : MeasurableSet danger := by measurability) :
    FNR m (primary ∩ danger) - FNR m primary = TPR m primary * (1 - TPR m danger) := by
  have product : TPR m (primary ∩ danger) = TPR m primary * TPR m danger :=
    joint_probability hind
  rw [FNR, FNR, product]
  ring

/-- Without independence, the exact test for strict gain is positive healthy
mass passing the first signal alone. -/
theorem corroboration_gain_iff (m : ClassLaws Ω) {primary danger : Set Ω}
    (hp : MeasurableSet primary) (hd : MeasurableSet danger) :
    FPR m (primary ∩ danger) < FPR m primary ↔ 0 < m.healthy.real (primary \ danger) := by
  have removed : primary \ (primary ∩ danger) = primary \ danger := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have balance := (triage_adjudication_balance m inter_subset_left (hp.inter hd)).1
  rw [removed] at balance
  rw [← balance, sub_pos]

end Confirmation

section Witnesses

private def binaryLaws (p q : unitInterval) : ClassLaws Bool where
  pathogen := bernoulliMeasure true false p
  healthy := bernoulliMeasure true false q
  pathogen_prob := inferInstance
  healthy_prob := inferInstance

/-- A binary score realizes arbitrary class rates at the high cutoff. Moving
from zero to one realizes both strict changes for interior rates. Moving from
one half to one gives a plateau even with informative signals. -/
theorem binary_threshold_witness (p q : unitInterval) :
    ∃ (m : ClassLaws Bool) (score : Bool → ℝ), Measurable score ∧
      FPR m (activation score 0) = 1 ∧ FNR m (activation score 0) = 0 ∧
      FPR m (activation score 1) = q.val ∧ FNR m (activation score 1) = 1 - p.val ∧
      activation score (1 / 2) = activation score 1 := by
  let score : Bool → ℝ := fun b ↦ if b then 1 else 0
  have allActive : activation score 0 = univ := by
    ext b
    cases b <;> norm_num [activation, score]
  have high : activation score 1 = {true} := by
    ext b
    cases b <;> norm_num [activation, score]
  have plateau : activation score (1 / 2) = activation score 1 := by
    ext b
    cases b <;> norm_num [activation, score]
  have mass (w : unitInterval) : (bernoulliMeasure true false w).real {true} = w.val :=
    bernoulliMeasure_real_apply_of_mem_of_notMem w (measurableSet_singleton _) rfl (by decide)
  refine ⟨binaryLaws p q, score, measurable_of_finite _, ?_, ?_, ?_, ?_, plateau⟩
  all_goals simp [allActive, high, FNR, FPR, TPR, binaryLaws, mass]

/-- Two coordinate signals on a product of binary experiments realize every
pair of confirmation marginals, including interior rates with strict gain. -/
theorem independent_confirmation_witness (a b : unitInterval) :
    ∃ (ν : Measure (Bool × Bool)) (A B : Set (Bool × Bool)),
      IsProbabilityMeasure ν ∧ MeasurableSet A ∧ MeasurableSet B ∧ IndepSet A B ν ∧
      ν.real A = a.val ∧ ν.real B = b.val ∧ ν.real (A ∩ B) = a.val * b.val := by
  let law (w : unitInterval) := bernoulliMeasure true false w
  let flag : Set Bool := {true}
  let A := flag ×ˢ (univ : Set Bool)
  let B := (univ : Set Bool) ×ˢ flag
  let ν := (law a).prod (law b)
  have hm : MeasurableSet flag := measurableSet_singleton _
  have hA : MeasurableSet A := hm.prod MeasurableSet.univ
  have hB : MeasurableSet B := MeasurableSet.univ.prod hm
  have inter : A ∩ B = flag ×ˢ flag := by
    simp only [A, B, prod_inter_prod, inter_univ, univ_inter]
  have hind : IndepSet A B ν := by
    apply (indepSet_iff_measure_inter_eq_mul hA hB ν).mpr
    rw [inter]
    simp only [ν, A, B, Measure.prod_prod, measure_univ, one_mul, mul_one]
  have mass (w : unitInterval) : (law w).real flag = w.val :=
    bernoulliMeasure_real_apply_of_mem_of_notMem w hm rfl (by decide)
  have left : ν.real A = a.val := by
    simp only [ν, A, measureReal_prod_prod, mass, probReal_univ, mul_one]
  have right : ν.real B = b.val := by
    simp only [ν, B, measureReal_prod_prod, mass, probReal_univ, one_mul]
  exact ⟨ν, A, B, inferInstance, hA, hB, hind, left, right, by
    rw [joint_probability hind, left, right]⟩

/-- A population with prevalence one tenth, perfect sensitivity and a
one-half false-alarm rate has posterior two elevenths after activation.
The primary event here is the union of a pathogen event and a noise flag. -/
theorem low_prevalence_witness :
    ∃ (μ : Measure (Bool × Bool)) (P A : Set (Bool × Bool)),
      IsProbabilityMeasure μ ∧ MeasurableSet P ∧ MeasurableSet A ∧
      μ.real P = 1 / 10 ∧ (μ[A | P]).toReal = 1 ∧ (μ[A | Pᶜ]).toReal = 1 / 2 ∧
      positivePredictiveValue μ P A = 2 / 11 := by
  let prior : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
  let noise : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨μ, P, B, hμ, hP, hB, _, hp, hb, hj⟩ := independent_confirmation_witness prior noise
  let A := P ∪ B
  have hA : MeasurableSet A := hP.union hB
  change μ.real P = 1 / 10 at hp
  change μ.real B = 1 / 2 at hb
  change μ.real (P ∩ B) = (1 / 10) * (1 / 2) at hj
  have ha : μ.real A = 11 / 20 := by
    have balance := measureReal_union_add_inter (μ := μ) (s := P) hB
    change μ.real (P ∪ B) = _
    linarith only [balance, hp, hb, hj]
  have pathogenPos : μ P ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hp
  have healthyPos : μ Pᶜ ≠ 0 := by
    intro hz
    have hc := probReal_compl_eq_one_sub (μ := μ) hP
    rw [hp, measureReal_def, hz] at hc
    norm_num at hc
  let m := conditionedLaws μ P pathogenPos healthyPos
  have sensitivityOne : TPR m A = 1 := by
    change (μ[A | P]).toReal = 1
    rw [cond_apply hP, inter_eq_left.mpr (show P ⊆ A from subset_union_left),
      ENNReal.inv_mul_cancel pathogenPos (measure_ne_top μ P), ENNReal.toReal_one]
  have falseAlarm : FPR m A = 1 / 2 := by
    have mix := activation_probability μ hP pathogenPos healthyPos A
    change μ.real A = μ.real P * TPR m A + (1 - μ.real P) * FPR m A at mix
    rw [ha, hp, sensitivityOne] at mix
    linarith only [mix]
  refine ⟨μ, P, A, hμ, hP, hA, hp, sensitivityOne, falseAlarm, ?_⟩
  have posterior := positivePredictiveValue_eq_bayes μ hP hA pathogenPos healthyPos
    (show 0 < μ.real A by rw [ha]; norm_num)
  change positivePredictiveValue μ P A =
    μ.real P * TPR m A / (μ.real P * TPR m A + (1 - μ.real P) * FPR m A) at posterior
  norm_num [hp, sensitivityOne, falseAlarm] at posterior ⊢
  exact posterior

/-- Duplicating a nondegenerate binary signal gives the same false-alarm
probability twice and no reduction. Its joint probability contradicts the
independent product at every interior marginal. -/
theorem duplicate_signal_countermodel (q : unitInterval) (hq : 0 < q.val) (hq' : q.val < 1) :
    ∃ (m : ClassLaws Bool) (A : Set Bool), MeasurableSet A ∧
      FPR m A = q.val ∧ FPR m (A ∩ A) = q.val ∧
      FPR m A * FPR m A < FPR m (A ∩ A) ∧ ¬ IndepSet A A m.healthy := by
  let m := binaryLaws q q
  let A : Set Bool := {true}
  have mass : FPR m A = q.val :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton _) rfl (by decide)
  have gap : q.val * q.val < q.val := mul_lt_of_lt_one_right hq hq'
  refine ⟨m, A, measurableSet_singleton _, mass, ?_, ?_, ?_⟩
  · simpa only [inter_self] using mass
  · simpa only [inter_self, mass] using gap
  · intro hind
    have prod : FPR m (A ∩ A) = FPR m A * FPR m A := joint_probability hind
    exact gap.ne (by simpa only [inter_self, mass] using prod.symm)

end Witnesses

end

end DDF.Biology.ImmunologySelfVsNonSelfRecognition
