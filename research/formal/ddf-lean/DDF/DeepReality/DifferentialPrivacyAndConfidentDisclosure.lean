import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Differential privacy for safeguarding registries

A neighboring registry changes the record of one person. Observers can test events
in a public transcript. Their distinguishing power is bounded in both directions
because the neighboring relation is symmetric.

The event interface handles arbitrary deterministic reanalysis by taking preimages.
For independent releases we construct the joint probability law and prove its bound
for every measurable transcript event. Integrating a bounded test over its threshold
events and clipping a section probability keep the two additive allowances separate.
-/

namespace DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- An absent record and a filed report occupy the same person's slot. -/
abbrev Registry (Person Report : Type*) := Person → Option Report

/-- Insertion, withdrawal, or replacement can change exactly one person's record. -/
def Adjacent {Person Report : Type*} (D₁ D₂ : Registry Person Report) : Prop :=
  ∃ i, D₁ i ≠ D₂ i ∧ ∀ j, j ≠ i → D₁ j = D₂ j

theorem adjacent_symm {Person Report : Type*} {D₁ D₂ : Registry Person Report}
    (h : Adjacent D₁ D₂) : Adjacent D₂ D₁ := by
  obtain ⟨i, changed, same⟩ := h
  exact ⟨i, changed.symm, fun j hj ↦ (same j hj).symm⟩

theorem adjacent_update {Person Report : Type*} [DecidableEq Person]
    (D : Registry Person Report) (i : Person) (record : Option Report) (h : D i ≠ record) :
    Adjacent D (Function.update D i record) := by
  exact ⟨i, by simpa using h, fun j hj ↦ (Function.update_of_ne hj ..).symm⟩

/-- An event interface returns the probability of an observable event at a given database. -/
abbrev Mechanism (DB Event : Type*) := DB → Event → ℝ

/-- The event inequality is parameterized by the chosen neighboring relation. -/
def DifferentiallyPrivate {DB Event : Type*} (neighbors : DB → DB → Prop)
    (M : Mechanism DB Event) (ε δ : ℝ) : Prop :=
  ∀ D₁ D₂ S, neighbors D₁ D₂ → M D₁ S ≤ Real.exp ε * M D₂ S + δ

/-- The public event is tested on the old transcript by taking its preimage. -/
def postProcess {DB α β : Type*} (M : Mechanism DB (Set α)) (f : α → β) :
    Mechanism DB (Set β) :=
  fun D S ↦ M D (f ⁻¹' S)

/-- On a full event space every output function preserves the same privacy parameters. -/
theorem postProcessingImmunity {DB α β : Type*} {N : DB → DB → Prop}
    {M : Mechanism DB (Set α)} {ε δ : ℝ} (h : DifferentiallyPrivate N M ε δ) (f : α → β) :
    DifferentiallyPrivate N (postProcess M f) ε δ :=
  fun D₁ D₂ S hn ↦ h D₁ D₂ (f ⁻¹' S) hn

/-- Releasing a derived transcript and analyzing it again is one post-processing step. -/
theorem postProcess_comp {DB α β γ : Type*} (M : Mechanism DB (Set α))
    (f : α → β) (g : β → γ) :
    postProcess (postProcess M f) g = postProcess M (g ∘ f) := rfl

/-- An observer with a left inverse can recover every original event. -/
theorem postProcess_iff_of_leftInverse {DB α β : Type*} {N : DB → DB → Prop}
    {M : Mechanism DB (Set α)} {ε δ : ℝ} {f : α → β} {g : β → α}
    (inverse : Function.LeftInverse g f) :
    DifferentiallyPrivate N (postProcess M f) ε δ ↔ DifferentiallyPrivate N M ε δ := by
  constructor
  · intro h D₁ D₂ S hn
    have pre : f ⁻¹' (g ⁻¹' S) = S := by ext x; simp [inverse x]
    simpa only [postProcess, pre] using h D₁ D₂ (g ⁻¹' S) hn
  · exact fun h ↦ postProcessingImmunity h f

/-- Measurable events also cover continuous transcripts. -/
abbrev Event (α : Type*) [MeasurableSpace α] := {S : Set α // MeasurableSet S}

/-- A law assigns a normalized probability measure to each database. -/
abbrev Release (DB α : Type*) [MeasurableSpace α] := DB → ProbabilityMeasure α

/-- The real-valued event interface of a probability law. -/
def eventProbability {DB α : Type*} [MeasurableSpace α] (M : Release DB α) :
    Mechanism DB (Event α) :=
  fun D S ↦ (M D : Measure α).real S.val

/-- On discrete output spaces, every subset defines an observable event. -/
theorem discrete_privacy_iff {DB α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {N : DB → DB → Prop} {M : Release DB α} {ε δ : ℝ} :
    DifferentiallyPrivate N (eventProbability M) ε δ ↔
      DifferentiallyPrivate N (fun D (S : Set α) ↦ (M D : Measure α).real S) ε δ :=
  ⟨fun h D E S hn ↦ h D E ⟨S, .of_discrete⟩ hn,
   fun h D E S hn ↦ h D E S.val hn⟩

/-- Pushforward of probability laws realizes preimage post-processing on observable events. -/
theorem postProcessing_map {DB α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : DB → DB → Prop} {M : Release DB α} {ε δ : ℝ}
    (h : DifferentiallyPrivate N (eventProbability M) ε δ) {f : α → β} (hf : Measurable f) :
    DifferentiallyPrivate N (eventProbability (fun D ↦ (M D).map f)) ε δ := by
  intro D₁ D₂ S hn
  simpa only [eventProbability, measureReal_def, ProbabilityMeasure.map_apply' _ hf.aemeasurable S.2]
    using h D₁ D₂ ⟨f ⁻¹' S.val, hf S.2⟩ hn

/-- For any downstream function, the induced event space consists precisely of sets
whose preimages can be tested on the original transcript. -/
theorem postProcessing_induced {DB α β : Type*} [m : MeasurableSpace α]
    {N : DB → DB → Prop} {M : Release DB α} {ε δ : ℝ}
    (h : DifferentiallyPrivate N (eventProbability M) ε δ) (f : α → β) :
    letI := m.map f
    DifferentiallyPrivate N (eventProbability (fun D ↦ (M D).map f)) ε δ := by
  let _ := m.map f
  exact postProcessing_map h (fun _ hs ↦ hs)

section BoundedTests

variable {α : Type*} [MeasurableSpace α]

private theorem unitTest_integrable (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (bound : ∀ x, f x ∈ Icc 0 1) : Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact .of_forall fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (bound x).1] using (bound x).2

private theorem tail_integrable (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    IntegrableOn (fun t : ℝ ↦ μ.real {x | t ≤ f x}) (Ioc 0 1) := by
  have decreasing : Antitone (fun t : ℝ ↦ μ.real {x | t ≤ f x}) :=
    fun _ _ hab ↦ measureReal_mono (fun _ hx ↦ hab.trans hx)
  apply IntegrableOn.of_bound measure_Ioc_lt_top decreasing.measurable.aestronglyMeasurable 1
  exact .of_forall fun _ ↦ by simp [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]

/-- Every measurable score in the unit interval obeys the same event privacy bound.
Threshold tests contribute the additive allowance over an interval of length one. -/
theorem boundedTest_privacy (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε δ : ℝ} (events : ∀ S : Event α, μ.real S.val ≤ Real.exp ε * ν.real S.val + δ)
    {f : α → ℝ} (hf : Measurable f) (bound : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂μ) ≤ Real.exp ε * (∫ x, f x ∂ν) + δ := by
  rw [(unitTest_integrable μ hf bound).integral_eq_integral_Ioc_meas_le
      (.of_forall fun x ↦ (bound x).1) (.of_forall fun x ↦ (bound x).2),
    (unitTest_integrable ν hf bound).integral_eq_integral_Ioc_meas_le
      (.of_forall fun x ↦ (bound x).1) (.of_forall fun x ↦ (bound x).2)]
  have hi := (tail_integrable ν f).const_mul (Real.exp ε)
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (Real.exp ε * ν.real {x | t ≤ f x} + δ) :=
      integral_mono (tail_integrable μ f) (hi.add (integrable_const δ))
        fun t ↦ events ⟨_, measurableSet_le measurable_const hf⟩
    _ = _ := by rw [integral_add hi (integrable_const δ), integral_const_mul]; simp

end BoundedTests

section Composition

variable {DB α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The two draws use independent randomness conditional on the same database. -/
def independentPair (M : Release DB α) (K : Release DB β) : Release DB (α × β) :=
  fun D ↦ ((M D : Measure α).prod (K D : Measure β)).toProbabilityMeasure

/-- The chance of a joint event conditional on the first transcript value. -/
private def sectionProbability (ν : Measure β) (S : Event (α × β)) (x : α) : ℝ :=
  ν.real (Prod.mk x ⁻¹' S.val)

private theorem section_measurable (ν : Measure β) [IsProbabilityMeasure ν] (S : Event (α × β)) :
    Measurable (sectionProbability ν S) :=
  (measurable_measure_prodMk_left S.2).ennreal_toReal

private theorem section_bound (ν : Measure β) [IsProbabilityMeasure ν] (S : Event (α × β))
    (x : α) : sectionProbability ν S x ∈ Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem product_event_integral (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    (S : Event (α × β)) :
    (μ.prod ν).real S.val = ∫ x, sectionProbability ν S x ∂μ := by
  rw [measureReal_def, Measure.prod_apply S.2]
  exact (integral_toReal (measurable_measure_prodMk_left S.2).aemeasurable
    (.of_forall fun _ ↦ measure_lt_top ν _)).symm

/-- Basic sequential composition for independent queries and arbitrary measurable joint events.
Both budgets add, even when the observer chooses a different test for each first output. -/
theorem basicSequentialComposition {N : DB → DB → Prop} {M : Release DB α} {K : Release DB β}
    {ε₁ δ₁ ε₂ δ₂ : ℝ} (first : DifferentiallyPrivate N (eventProbability M) ε₁ δ₁)
    (second : DifferentiallyPrivate N (eventProbability K) ε₂ δ₂) :
    DifferentiallyPrivate N (eventProbability (independentPair M K)) (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro D E S hn
  let μ : Measure α := M D
  let ν : Measure α := M E
  let u := sectionProbability (K D : Measure β) S
  let v := sectionProbability (K E : Measure β) S
  have hu := section_bound (K D : Measure β) S
  have hv := section_bound (K E : Measure β) S
  have allowance : 0 ≤ δ₂ := by
    simpa [eventProbability] using second D E ⟨∅, MeasurableSet.empty⟩ hn
  have sections (x : α) : u x ≤ Real.exp ε₂ * v x + δ₂ :=
    second D E ⟨Prod.mk x ⁻¹' S.val, measurable_prodMk_left S.2⟩ hn
  -- Remove the second allowance before transferring a test across the first release.
  let w (x : α) := max (u x - δ₂) 0
  have hw : Measurable w := ((section_measurable _ S).sub measurable_const).max measurable_const
  have bw (x : α) : w x ∈ Icc 0 1 :=
    ⟨le_max_right _ _, max_le ((sub_le_self _ allowance).trans (hu x).2) zero_le_one⟩
  have hwv (x : α) : w x ≤ Real.exp ε₂ * v x :=
    max_le (by linarith [sections x]) (mul_nonneg (Real.exp_nonneg _) (hv x).1)
  have transfer := boundedTest_privacy μ ν (fun T ↦ first D E T hn) hw bw
  have iw := unitTest_integrable μ hw bw
  have iv := unitTest_integrable ν (section_measurable _ S) hv
  have le₁ : (∫ x, u x ∂μ) ≤ (∫ x, w x ∂μ) + δ₂ := by
    calc
      _ ≤ ∫ x, (w x + δ₂) ∂μ :=
        integral_mono (unitTest_integrable μ (section_measurable _ S) hu)
          (iw.add (integrable_const δ₂)) fun x ↦ by linarith [le_max_left (u x - δ₂) 0]
      _ = _ := by rw [integral_add iw (integrable_const δ₂)]; simp
  have le₂ : (∫ x, w x ∂ν) ≤ Real.exp ε₂ * ∫ x, v x ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono (unitTest_integrable ν hw bw) (iv.const_mul _) hwv
  change (μ.prod (K D : Measure β)).real S.val ≤
    Real.exp (ε₁ + ε₂) * (ν.prod (K E : Measure β)).real S.val + (δ₁ + δ₂)
  rw [product_event_integral, product_event_integral, Real.exp_add]
  calc
    (∫ x, u x ∂μ) ≤ Real.exp ε₁ * (∫ x, w x ∂ν) + δ₁ + δ₂ := by linarith
    _ ≤ Real.exp ε₁ * (Real.exp ε₂ * ∫ x, v x ∂ν) + δ₁ + δ₂ := by
      gcongr
    _ = _ := by ring

end Composition

section RegistryExamples

variable {Person Report DB : Type*}

/-- A Boolean participation query asks whether the person's slot contains a report. -/
def filed (i : Person) (D : Registry Person Report) : Bool := (D i).isSome

/-- Filing a first report supplies actual neighboring inputs with opposite query answers. -/
theorem filing_witness [DecidableEq Person] (i : Person) (r : Report) :
    ∃ D E : Registry Person Report, Adjacent D E ∧ filed i D = true ∧ filed i E = false := by
  let E : Registry Person Report := fun _ ↦ none
  let D := Function.update E i (some r)
  exact ⟨D, E, adjacent_symm (adjacent_update E i (some r) (by simp [E])),
    by simp [D, filed], rfl⟩

/-- With probability three quarters, publish the true bit. Otherwise publish its complement. -/
def randomizedResponse (q : DB → Bool) : Release DB Bool :=
  fun D ↦ (bernoulliMeasure (q D) (!(q D)) ⟨3 / 4, by constructor <;> norm_num⟩).toProbabilityMeasure

theorem randomizedResponse_private (N : DB → DB → Prop) (q : DB → Bool) :
    DifferentiallyPrivate N (eventProbability (randomizedResponse q)) (Real.log 3) 0 := by
  classical
  intro D E S _
  cases hd : q D <;> cases he : q E <;>
    by_cases ht : true ∈ S.val <;> by_cases hf : false ∈ S.val <;>
    norm_num [eventProbability, randomizedResponse, bernoulliMeasure_real_apply _ S.2,
      hd, he, ht, hf, unitInterval.coe_symm_eq, Real.exp_log]

/-- Exact probability for the observer who regards a positive answer as evidence of filing. -/
theorem randomizedResponse_positive (q : DB → Bool) (D : DB) :
    (randomizedResponse q D : Measure Bool).real {true} = if q D then 3 / 4 else 1 / 4 := by
  classical
  cases h : q D <;>
    norm_num [randomizedResponse, bernoulliMeasure_real_apply _ (measurableSet_singleton true),
      h, unitInterval.coe_symm_eq]

/-- For a participation-changing pair of neighbors, two independent positive answers
have likelihood ratio nine. This event attains the composed pure privacy budget. -/
theorem twoResponses_pure_iff {N : DB → DB → Prop} (q : DB → Bool) {D E : DB}
    (hn : N D E) (hd : q D = true) (he : q E = false) (ε : ℝ) :
    DifferentiallyPrivate N
      (eventProbability (independentPair (randomizedResponse q) (randomizedResponse q))) ε 0 ↔
        Real.log 3 + Real.log 3 ≤ ε := by
  let M := randomizedResponse q
  constructor
  · intro privatePair
    let yes : Set Bool := {true}
    have hy : MeasurableSet yes := measurableSet_singleton _
    have both := privatePair D E ⟨yes ×ˢ yes, hy.prod hy⟩ hn
    change ((M D : Measure Bool).prod (M D : Measure Bool)).real (yes ×ˢ yes) ≤
      Real.exp ε * ((M E : Measure Bool).prod (M E : Measure Bool)).real (yes ×ˢ yes) + 0 at both
    simp only [measureReal_prod_prod, M, yes, randomizedResponse_positive, hd, he] at both
    apply Real.exp_le_exp.mp
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num at both ⊢
    linarith
  · intro budget D₁ D₂ S adj
    have h := basicSequentialComposition (randomizedResponse_private N q)
      (randomizedResponse_private N q) D₁ D₂ S adj
    simp only [add_zero] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr budget) measureReal_nonneg)

inductive Disclosure where
  | visible (bit : Bool)
  | redacted
  deriving DecidableEq

instance : MeasurableSpace Disclosure := ⊤

instance : DiscreteMeasurableSpace Disclosure := ⟨fun _ ↦ trivial⟩

/-- A release with an explicit failure allowance. A visible bit is authentic, and
the remaining probability is assigned to a common redacted output. -/
def occasionalDisclosure (q : DB → Bool) (p : unitInterval) : Release DB Disclosure :=
  fun D ↦ (bernoulliMeasure (.visible (q D)) .redacted p).toProbabilityMeasure

open scoped Classical in
private theorem disclosure_event (q : DB → Bool) (p : unitInterval) (D : DB)
    (S : Event Disclosure) :
    eventProbability (occasionalDisclosure q p) D S =
      (if Disclosure.visible (q D) ∈ S.val then (p : ℝ) else 0) +
      (if Disclosure.redacted ∈ S.val then 1 - (p : ℝ) else 0) := by
  classical
  by_cases shown : Disclosure.visible (q D) ∈ S.val <;>
    by_cases hidden : Disclosure.redacted ∈ S.val <;>
    simp [eventProbability, occasionalDisclosure, bernoulliMeasure_real_apply p S.2,
      shown, hidden, unitInterval.coe_symm_eq]

theorem occasionalDisclosure_private (N : DB → DB → Prop) (q : DB → Bool) (p : unitInterval) :
    DifferentiallyPrivate N (eventProbability (occasionalDisclosure q p)) 0 p := by
  classical
  intro D E S _
  rw [disclosure_event, disclosure_event, Real.exp_zero, one_mul]
  by_cases hd : Disclosure.visible (q D) ∈ S.val <;>
    by_cases he : Disclosure.visible (q E) ∈ S.val <;>
    simp only [hd, he, ite_true, ite_false] <;> linarith [p.2.1]

/-- Increasing the multiplicative budget cannot compensate for this disclosure.
The visible positive bit has zero probability on the neighboring database. -/
theorem occasionalDisclosure_delta_lower_bound {N : DB → DB → Prop} (q : DB → Bool)
    (p : unitInterval) {D E : DB} (hn : N D E) (hd : q D = true) (he : q E = false)
    {ε δ : ℝ} (privacy : DifferentiallyPrivate N (eventProbability (occasionalDisclosure q p)) ε δ) :
    (p : ℝ) ≤ δ := by
  let visible : Event Disclosure := ⟨{.visible true}, .of_discrete⟩
  have h := privacy D E visible hn
  simpa [disclosure_event, visible, hd, he] using h

/-- Even a deterministic release of the raw participation bit is covered by the countermodel. -/
theorem rawFiling_not_private [DecidableEq Person] (i : Person) (r : Report) (ε : ℝ)
    {δ : ℝ} (small : δ < 1) :
    ¬ DifferentiallyPrivate Adjacent
      (eventProbability (occasionalDisclosure (filed (Report := Report) i) 1)) ε δ := by
  obtain ⟨D, E, hn, hd, he⟩ := filing_witness i r
  intro h
  exact small.not_ge (occasionalDisclosure_delta_lower_bound _ 1 hn hd he h)

end RegistryExamples

section SharedRandomness

/-- One fair bit selects one of two transcripts. Their parity encodes the query answer. -/
def sharedCoin {DB : Type*} (q : DB → Bool) : Release DB (Bool × Bool) :=
  fun D ↦ (bernoulliMeasure (false, q D) (true, !(q D))
    ⟨1 / 2, by constructor <;> norm_num⟩).toProbabilityMeasure

private theorem sharedCoin_marginal_events {DB : Type*} (q : DB → Bool) (D : DB)
    (S : Event Bool) :
    let fair := bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩
    eventProbability (fun E ↦ (sharedCoin q E).map Prod.fst) D S = fair.real S.val ∧
      eventProbability (fun E ↦ (sharedCoin q E).map Prod.snd) D S = fair.real S.val := by
  classical
  simp only [eventProbability, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply measurable_fst S.2, map_measureReal_apply measurable_snd S.2]
  cases hd : q D <;> by_cases hf : false ∈ S.val <;> by_cases ht : true ∈ S.val <;>
    norm_num [sharedCoin, bernoulliMeasure_real_apply _ (measurable_fst S.2),
      bernoulliMeasure_real_apply _ (measurable_snd S.2), bernoulliMeasure_real_apply _ S.2,
      Set.mem_preimage, hd, hf, ht, unitInterval.coe_symm_eq]

/-- Either coordinate alone is a fair coin under every database. -/
theorem sharedCoin_marginals_private {DB : Type*} (N : DB → DB → Prop) (q : DB → Bool) :
    DifferentiallyPrivate N (eventProbability (fun D ↦ (sharedCoin q D).map Prod.fst)) 0 0 ∧
      DifferentiallyPrivate N (eventProbability (fun D ↦ (sharedCoin q D).map Prod.snd)) 0 0 := by
  constructor
  · intro D E S _
    rw [(sharedCoin_marginal_events q D S).1, (sharedCoin_marginal_events q E S).1]
    simp
  · intro D E S _
    rw [(sharedCoin_marginal_events q D S).2, (sharedCoin_marginal_events q E S).2]
    simp

/-- A joint observer can test disagreement with certainty. Marginal privacy alone
therefore cannot justify the composition rule for releases that share a coin. -/
theorem sharedCoin_joint_not_private {DB : Type*} {N : DB → DB → Prop} (q : DB → Bool)
    {D E : DB} (hn : N D E) (hd : q D = true) (he : q E = false) (ε : ℝ)
    {δ : ℝ} (small : δ < 1) :
    ¬ DifferentiallyPrivate N (eventProbability (sharedCoin q)) ε δ := by
  classical
  let unequal : Set (Bool × Bool) := {z | z.1 ≠ z.2}
  have observable : MeasurableSet unequal := .of_discrete
  intro h
  have test := h D E ⟨unequal, observable⟩ hn
  apply small.not_ge
  simpa [eventProbability, sharedCoin, bernoulliMeasure_real_apply _ observable,
    unequal, hd, he] using test

end SharedRandomness

end

end DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure
