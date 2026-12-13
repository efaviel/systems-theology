import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.ModalAndOntology
import Mathlib.Data.Finset.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parameter measures and observer selection

A parameter window has a probability relative to a specified prior. A sampling
rule weights ordinary and fluctuation observers by their expected contributions
to the observed record. Finite cutoffs specify which observers enter the count.
For repeated trials, the observed event specifies whether a particular trial
was inspected or the entire history was searched.
-/

namespace DDF.Extensions.FineTuningAndMeasureProblems

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval
open DDF.Foundations.ProbabilityAndBayesianInference

noncomputable section

section ParameterSpaces

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Replace a fraction `ε` of the reference prior by an alternative law. -/
def contaminatedPrior (ε : unitInterval) (μ ν : Measure Θ) : Measure Θ :=
  unitInterval.toNNReal ε • ν + unitInterval.toNNReal (unitInterval.symm ε) • μ

instance (ε : unitInterval) (μ ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (contaminatedPrior ε μ ν) := by
  unfold contaminatedPrior
  infer_instance

theorem contaminatedPrior_real (ε : unitInterval) (μ ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set Θ) :
    (contaminatedPrior ε μ ν).real s = (1 - ε.val) * μ.real s + ε.val * ν.real s := by
  rw [contaminatedPrior, measureReal_add_apply]
  simp [add_comm]

/-- Exact sensitivity interval, including zero contamination and both extremal laws. -/
theorem attainable_window_mass_iff (μ : Measure Θ) [IsProbabilityMeasure μ]
    (ε : unitInterval) {s : Set Θ} (hs : MeasurableSet s)
    (hin : s.Nonempty) (hout : sᶜ.Nonempty) (r : ℝ) :
    (∃ ν : Measure Θ, IsProbabilityMeasure ν ∧ (contaminatedPrior ε μ ν).real s = r) ↔
      r ∈ Icc ((1 - ε.val) * μ.real s) ((1 - ε.val) * μ.real s + ε.val) := by
  let lo := (1 - ε.val) * μ.real s
  change _ ↔ lo ≤ r ∧ r ≤ lo + ε.val
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rw [contaminatedPrior_real]
    exact ⟨le_add_of_nonneg_right (mul_nonneg ε.property.1 measureReal_nonneg),
      add_le_add_right (mul_le_of_le_one_right ε.property.1 measureReal_le_one) _⟩
  · rintro ⟨hl, hu⟩
    by_cases he : ε.val = 0
    · refine ⟨μ, inferInstance, ?_⟩
      rw [contaminatedPrior_real, he, zero_mul, add_zero]
      simpa [lo, he] using (le_antisymm (by simpa [he] using hu) hl).symm
    have hpos : 0 < ε.val := lt_of_le_of_ne ε.property.1 (Ne.symm he)
    let t := (r - lo) / ε.val
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hpos.le
    have ht' : t ≤ 1 := (div_le_one hpos).2 (by linarith)
    obtain ⟨x, hx⟩ := hin
    obtain ⟨y, hy⟩ := hout
    obtain ⟨ν, hν, hmass⟩ := exists_probability_apply_eq hs hx hy
      (p := ENNReal.ofReal t) (by simpa using ht')
    refine ⟨ν, hν, ?_⟩
    rw [contaminatedPrior_real, measureReal_def ν, hmass, ENNReal.toReal_ofReal ht]
    change lo + ε.val * ((r - lo) / ε.val) = r
    field_simp
    ring

/-- A uniform real parameter has window probability equal to its width. -/
def uniformParameter : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniformParameter :=
  ⟨by simp [uniformParameter, Real.volume_Ioc]⟩

theorem uniform_window_mass (t : unitInterval) :
    uniformParameter.real (Ioc 0 t.val) = t.val := by
  rw [uniformParameter, measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc le_rfl t.property.2),
    Real.volume_real_Ioc_of_le t.property.1, sub_zero]

/-- Even a geometrically narrow window realizes the entire sharp contamination interval. -/
theorem attainable_uniform_window (ε t : unitInterval) (ht : 0 < t.val) (r : ℝ) :
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (contaminatedPrior ε uniformParameter ν).real (Ioc 0 t.val) = r) ↔
      r ∈ Icc ((1 - ε.val) * t.val) ((1 - ε.val) * t.val + ε.val) := by
  simpa only [uniform_window_mass] using attainable_window_mass_iff uniformParameter ε
    measurableSet_Ioc ⟨t.val, ht, le_rfl⟩ ⟨0, fun h ↦ lt_irrefl _ h.1⟩ r

/-- A coordinate change preserves the sensitivity calculation when both priors travel with it. -/
theorem transport_contaminated_window {Ψ : Type*} [MeasurableSpace Ψ] (e : Θ ≃ᵐ Ψ)
    (ε : unitInterval) (μ ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Θ} (hs : MeasurableSet s) :
    (contaminatedPrior ε (μ.map e) (ν.map e)).real (e '' s) =
      (contaminatedPrior ε μ ν).real s := by
  rw [contaminatedPrior_real, contaminatedPrior_real]
  simp only [measureReal_def, reparameterized_likelihood _ e s hs]

/-- Squaring is a bijection on the unit interval. Transporting its uniform law
gives the squared window mass `t`. Choosing a fresh uniform law gives `t²`. -/
theorem square_coordinate_window (t : unitInterval) :
    (uniformParameter.map (fun x : ℝ ↦ x ^ 2)).real (Ioc 0 (t.val ^ 2)) = t.val ∧
      uniformParameter.real (Ioc 0 (t.val ^ 2)) = t.val ^ 2 := by
  have hsq : t.val ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ t.property.1 zero_le_one).2 t.property.2
  refine ⟨?_, uniform_window_mass ⟨t.val ^ 2, sq_nonneg _, hsq⟩⟩
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioc, uniformParameter,
    measureReal_restrict_apply' measurableSet_Ioc]
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Ioc 0 (t.val ^ 2) ∩ Ioc 0 1 = Ioc 0 t.val := by
    ext x
    constructor
    · rintro ⟨⟨_, ht⟩, hx, _⟩
      exact ⟨hx, (sq_le_sq₀ hx.le t.property.1).1 ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨⟨pow_pos hx _, (sq_le_sq₀ hx.le t.property.1).2 ht⟩, hx, ht.trans t.property.2⟩
  rw [hpre, Real.volume_real_Ioc_of_le t.property.1, sub_zero]

/-- The empty and universal windows prevent arbitrary probabilities even under
complete replacement of the prior. Every other measurable window allows them. -/
theorem unrestricted_window_iff (μ : Measure Θ) [IsProbabilityMeasure μ] {s : Set Θ}
    (hs : MeasurableSet s) :
    (∀ r : unitInterval, ∃ ν : Measure Θ, IsProbabilityMeasure ν ∧
      (contaminatedPrior 1 μ ν).real s = r.val) ↔ s.Nonempty ∧ sᶜ.Nonempty := by
  constructor
  · intro h
    obtain ⟨ν, hν, hone⟩ := h 1
    obtain ⟨ξ, hξ, hzero⟩ := h 0
    constructor
    · by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn] at hone
      simp at hone
    · by_contra hn
      have hall : s = univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hn)
      simp [hall] at hzero
  · rintro ⟨hin, hout⟩ r
    apply (attainable_window_mass_iff μ 1 hs hin hout r.val).2
    simp

end ParameterSpaces

section Observers

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Normalize the expected number of sampled records across parameter values. -/
def observerLaw (intensity : Measure Θ) : Measure Θ :=
  (intensity univ)⁻¹ • intensity

/-- Both obstructions to normalization are sharp, including infinite observer mass. -/
theorem observerLaw_probability_iff (M : Measure Θ) :
    IsProbabilityMeasure (observerLaw M) ↔ M univ ≠ 0 ∧ M univ ≠ ∞ := by
  constructor
  · intro h
    have htotal : observerLaw M univ = 1 := h.measure_univ
    constructor <;> intro hbad <;> simp [observerLaw, hbad] at htotal
  · rintro ⟨hz, hf⟩
    exact ⟨ENNReal.inv_mul_cancel hz hf⟩

/-- Counting all natural numbers and sampling the empty population exhibit the
two normalization failures. A single positive finite atom normalizes. -/
theorem normalization_examples :
    ¬ IsProbabilityMeasure (observerLaw (Measure.count : Measure ℕ)) ∧
    ¬ IsProbabilityMeasure (observerLaw (0 : Measure ℕ)) ∧
    IsProbabilityMeasure (observerLaw (Measure.dirac (0 : ℕ))) := by
  simp [observerLaw_probability_iff, Measure.count_apply_infinite Set.infinite_univ]

/-- A measurable selection density can concentrate all sampled probability on
a target precisely when the original finite measure gives the target positive mass. -/
theorem selectable_with_certainty_iff (μ : Measure Θ) [IsFiniteMeasure μ] {s : Set Θ}
    (hs : MeasurableSet s) :
    (∃ w : Θ → ℝ≥0∞, Measurable w ∧ IsProbabilityMeasure (observerLaw (μ.withDensity w)) ∧
      observerLaw (μ.withDensity w) s = 1) ↔ μ s ≠ 0 := by
  constructor
  · rintro ⟨w, _, _, hone⟩ hz
    have hnull := withDensity_absolutelyContinuous μ w hz
    simp [observerLaw, hnull] at hone
  · intro hp
    refine ⟨s.indicator 1, measurable_one.indicator hs, ?_⟩
    rw [withDensity_indicator_one hs]
    have hnorm := ENNReal.inv_mul_cancel hp (measure_ne_top μ s)
    refine ⟨(observerLaw_probability_iff _).2 ⟨by simpa using hp, measure_ne_top _ _⟩, ?_⟩
    simpa [observerLaw, Measure.restrict_apply hs] using hnorm

/-- The first class's fraction of a two-class mass. Lean's quotient is total at zero.
Use `observerLaw_probability_iff` when interpreting the value as a probability. -/
def massShare (first second : ℝ) : ℝ := first / (first + second)

/-- Integrating the two sides of a measurable partition gives the sampled fraction. -/
theorem observerLaw_real (M : Measure Θ) [IsFiniteMeasure M] {s : Set Θ}
    (hs : MeasurableSet s) :
    (observerLaw M).real s = massShare (M.real s) (M.real sᶜ) := by
  rw [massShare, measureReal_add_measureReal_compl hs]
  simp [observerLaw, measureReal_def, div_eq_inv_mul]

/-- Expected records under two constant sampling rates, inside and outside the target. -/
def stratumIntensity (μ : Measure Θ) (s : Set Θ) (a b : ℝ≥0) : Measure Θ :=
  a • μ.restrict s + b • μ.restrict sᶜ

instance (μ : Measure Θ) [IsFiniteMeasure μ] (s : Set Θ) (a b : ℝ≥0) :
    IsFiniteMeasure (stratumIntensity μ s a b) := by
  unfold stratumIntensity
  infer_instance

theorem selected_window_mass (μ : Measure Θ) [IsProbabilityMeasure μ] {s : Set Θ}
    (hs : MeasurableSet s) (a b : ℝ≥0) :
    (observerLaw (stratumIntensity μ s a b)).real s =
      massShare (a * μ.real s) (b * (1 - μ.real s)) := by
  rw [observerLaw_real _ hs]
  unfold stratumIntensity
  rw [measureReal_add_apply, measureReal_add_apply]
  simp [hs, hs.compl, probReal_compl_eq_one_sub hs]

/-- A strict selection boost requires prior support on both sides and the larger rate inside. -/
theorem selection_boost_iff (μ : Measure Θ) [IsProbabilityMeasure μ] {s : Set Θ}
    (hs : MeasurableSet s) (a b : ℝ≥0) :
    μ.real s < (observerLaw (stratumIntensity μ s a b)).real s ↔
      0 < μ.real s ∧ μ.real s < 1 ∧ b < a := by
  rw [selected_window_mass μ hs, massShare]
  let p := μ.real s
  change p < (a : ℝ) * p / (a * p + b * (1 - p)) ↔ 0 < p ∧ p < 1 ∧ b < a
  have hp : 0 ≤ p := measureReal_nonneg
  have hq : p ≤ 1 := measureReal_le_one
  rcases hp.eq_or_lt with h | hp'
  · simp [← h]
  rcases hq.eq_or_lt with h | hq'
  · by_cases ha : a = 0 <;> simp [h, ha]
  have hpq : 0 < p * (1 - p) := mul_pos hp' (sub_pos.mpr hq')
  by_cases ha : a = 0
  · simp [ha, hp.not_gt]
  have ha' : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have hdpos : 0 < (a : ℝ) * p + (b : ℝ) * (1 - p) :=
    add_pos_of_pos_of_nonneg (mul_pos ha' hp') (mul_nonneg b.property (sub_nonneg.mpr hq))
  rw [lt_div_iff₀ hdpos, and_iff_right hp', and_iff_right hq']
  change _ ↔ (b : ℝ) < a
  constructor
  · contrapose!
    intro h
    nlinarith [mul_nonneg hpq.le (sub_nonneg.mpr h)]
  · intro h
    nlinarith [mul_pos hpq (sub_pos.mpr h)]

/-- Every selected fraction can be realized from any interior prior, with positive
total intensity even at the two endpoints of the selected range. -/
theorem realize_selected_window (μ : Measure Θ) [IsProbabilityMeasure μ] {s : Set Θ}
    (hs : MeasurableSet s) (hp : 0 < μ.real s) (hq : μ.real s < 1) (t : unitInterval) :
    ∃ a b : ℝ≥0, IsProbabilityMeasure (observerLaw (stratumIntensity μ s a b)) ∧
      (observerLaw (stratumIntensity μ s a b)).real s = t.val := by
  let p := μ.real s
  let a : ℝ≥0 := ⟨t.val * (1 - p), mul_nonneg t.property.1 (sub_nonneg.mpr hq.le)⟩
  let b : ℝ≥0 := ⟨(1 - t.val) * p, mul_nonneg (sub_nonneg.mpr t.property.2) hp.le⟩
  have hZ : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hq)
  have total : (a : ℝ) * p + b * (1 - p) = p * (1 - p) := by
    change t.val * (1 - p) * p + ((1 - t.val) * p) * (1 - p) = _
    ring
  refine ⟨a, b, (observerLaw_probability_iff _).2 ⟨?_, measure_ne_top _ _⟩, ?_⟩
  · have hreal : (stratumIntensity μ s a b).real univ = p * (1 - p) := by
      rw [stratumIntensity, measureReal_add_apply]
      simpa [probReal_compl_eq_one_sub hs, p] using total
    intro hzero
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at hreal
    exact hZ.ne' hreal.symm
  · rw [selected_window_mass μ hs, massShare]
    change (a : ℝ) * p / ((a : ℝ) * p + b * (1 - p)) = t.val
    rw [total, div_eq_iff hZ.ne']
    change t.val * (1 - p) * p = _
    ring

/-- A one-percent parameter window produces ninety-nine percent of sampled
records with strictly positive yields both inside and outside. -/
theorem rare_window_selection :
    let s : Set ℝ := Ioc 0 (1 / 100)
    uniformParameter.real s = 1 / 100 ∧
      IsProbabilityMeasure (observerLaw (stratumIntensity uniformParameter s 9801 1)) ∧
      (observerLaw (stratumIntensity uniformParameter s 9801 1)).real s = 99 / 100 := by
  intro s
  have hp := uniform_window_mass (⟨1 / 100, by norm_num⟩ : unitInterval)
  change uniformParameter.real s = 1 / 100 at hp
  have hs : MeasurableSet s := measurableSet_Ioc
  have hmass : (observerLaw (stratumIntensity uniformParameter s 9801 1)).real s = 99 / 100 := by
    rw [selected_window_mass _ hs, hp]
    norm_num [massShare]
  refine ⟨hp, (observerLaw_probability_iff _).2 ⟨?_, measure_ne_top _ _⟩, hmass⟩
  intro hz
  have hempty := Measure.measure_univ_eq_zero.mp hz
  norm_num [hempty, observerLaw] at hmass

end Observers

section BoltzmannBrains

/-- For nonnegative masses, comparison with any probability threshold can be
made without division. The strict comparison also handles an empty sample. -/
theorem share_above_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : unitInterval) :
    q.val < massShare x y ↔ q.val * y < (1 - q.val) * x := by
  by_cases h : x + y = 0
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [massShare, hx', hy', q.property.1.not_gt]
  · rw [massShare, lt_div_iff₀ (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h))]
    constructor <;> intro hlt <;> linarith

/-- Expected Boltzmann and ordinary counts are thinned by their respective
likelihoods of producing the specified record. -/
def boltzmannShare (brains ordinary : ℝ≥0) (brainFit ordinaryFit : unitInterval) : ℝ :=
  massShare ((brains : ℝ) * brainFit.val) ((ordinary : ℝ) * ordinaryFit.val)

/-- Joint expected counts on origin and record match. The first bit marks a
fluctuation observer. The second marks the record under consideration. -/
def originRecordIntensity (b o : ℝ≥0) (u v : unitInterval) : Measure (Bool × Bool) :=
  b • bernoulliMeasure (true, true) (true, false) u +
  o • bernoulliMeasure (false, true) (false, false) v

/-- Conditioning the joint count measure on a match derives the brain fraction
and identifies precisely when there is a sampled probability law. -/
theorem sampled_origin_law (b o : ℝ≥0) (u v : unitInterval) :
    let M := (originRecordIntensity b o u v).restrict {z | z.2 = true}
    (IsProbabilityMeasure (observerLaw M) ↔ 0 < (b : ℝ) * u.val + (o : ℝ) * v.val) ∧
      (observerLaw M).real {z | z.1 = true} = boltzmannShare b o u v := by
  classical
  let S : Set (Bool × Bool) := {z | z.2 = true}
  let B : Set (Bool × Bool) := {z | z.1 = true}
  let μ := originRecordIntensity b o u v
  have : IsFiniteMeasure μ := by dsimp [μ, originRecordIntensity]; infer_instance
  have eval (s : Set (Bool × Bool)) : μ.real s =
      (b : ℝ) * (bernoulliMeasure (true, true) (true, false) u).real s +
      (o : ℝ) * (bernoulliMeasure (false, true) (false, false) v).real s := by
    dsimp only [μ, originRecordIntensity]
    rw [measureReal_add_apply]
    simp
  have total : (μ.restrict S).real univ = (b : ℝ) * u.val + (o : ℝ) * v.val := by
    rw [measureReal_restrict_apply_univ, eval]
    simp [S, bernoulliMeasure_real_apply _ MeasurableSet.of_discrete]
  change (IsProbabilityMeasure (observerLaw (μ.restrict S)) ↔ _) ∧
    (observerLaw (μ.restrict S)).real B = _
  constructor
  · rw [observerLaw_probability_iff, and_iff_left (measure_ne_top _ _),
      ← measureReal_ne_zero_iff, ← total]
    exact ⟨fun h ↦ lt_of_le_of_ne measureReal_nonneg h.symm, fun h ↦ h.ne'⟩
  · rw [observerLaw_real _ MeasurableSet.of_discrete, measureReal_restrict_apply MeasurableSet.of_discrete,
      measureReal_restrict_apply MeasurableSet.of_discrete, eval, eval]
    simp [B, S, boltzmannShare, bernoulliMeasure_real_apply _ MeasurableSet.of_discrete]

theorem boltzmann_majority_iff (brains ordinary : ℝ≥0) (u v : unitInterval) :
    1 / 2 < boltzmannShare brains ordinary u v ↔
      (ordinary : ℝ) * v.val < (brains : ℝ) * u.val := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  apply (share_above_iff (x := (brains : ℝ) * u.val) (y := (ordinary : ℝ) * v.val)
    (mul_nonneg brains.property u.property.1) (mul_nonneg ordinary.property v.property.1) half).trans
  change (1 / 2 : ℝ) * _ < (1 - 1 / 2 : ℝ) * _ ↔ _
  constructor <;> intro hlt <;> linarith

/-- Identical positive counts yield opposite majority verdicts under two record models. -/
theorem record_fit_reverses_majority :
    let rare : unitInterval := ⟨1 / 1000, by norm_num⟩
    boltzmannShare 100 1 1 1 = 100 / 101 ∧ boltzmannShare 100 1 rare 1 = 1 / 11 := by
  norm_num [boltzmannShare, massShare]

/-- A limiting brain fraction of one requires eventually positive brain mass and
ordinary mass tending to zero relative to brain mass. Both conditions suffice. -/
theorem boltzmann_limit_iff (b o : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ massShare (b n) (o n)) atTop (𝓝 1) ↔
      (∀ᶠ n in atTop, 0 < b n) ∧ Tendsto (fun n ↦ (o n : ℝ) / b n) atTop (𝓝 0) := by
  constructor
  · intro h
    have hb : ∀ᶠ n in atTop, 0 < b n := by
      filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with n hn
      apply pos_iff_ne_zero.mpr
      intro hz
      simp [massShare, hz] at hn
    refine ⟨hb, ?_⟩
    have hlim := (h.inv₀ one_ne_zero).sub_const 1
    simp only [inv_one, sub_self] at hlim
    apply hlim.congr'
    filter_upwards [hb] with n hn
    rw [massShare, inv_div, div_sub_one (NNReal.coe_pos.mpr hn).ne', add_sub_cancel_left]
  · rintro ⟨hb, h⟩
    have hlim := ((h.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0))
    simp only [add_zero, inv_one] at hlim
    apply hlim.congr'
    filter_upwards [hb] with n hn
    rw [massShare, one_add_div (NNReal.coe_pos.mpr hn).ne', inv_div]

/-- Quadratic brain counts dominate even when ordinary counts grow without bound.
A zero brain count shows why the ratio test needs eventual positivity. -/
theorem dominance_limit_examples :
    Tendsto (fun n : ℕ ↦ massShare ((n : ℝ) + 1) 1) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ massShare (((n + 1) ^ 2 : ℝ≥0)) (n + 1 : ℝ≥0)) atTop (𝓝 1) ∧
    (Tendsto (fun _ : ℕ ↦ (1 : ℝ) / 0) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℕ ↦ massShare 0 1) atTop (𝓝 1)) := by
  constructor
  · apply (boltzmann_limit_iff (fun n ↦ n + 1) (fun _ ↦ 1)).2
    exact ⟨Eventually.of_forall (by intro n; positivity), by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))⟩
  constructor
  · have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n + 1) ^ 2) atTop (𝓝 0) := by
      apply (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
      intro n
      field_simp
    exact (boltzmann_limit_iff (fun n ↦ (n + 1) ^ 2) (fun n ↦ n + 1)).2
      ⟨Eventually.of_forall (by intro n; positivity), by simpa using hratio⟩
  · simp [massShare]

/-- The left copy of the natural numbers indexes fluctuation observers, the
right copy ordinary observers. Each cutoff takes a finite prefix of each. -/
def linearCutoff (brains ordinary stage : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.range (brains * (stage + 1))).disjSum (Finset.range (ordinary * (stage + 1)))

def Exhausts {α : Type*} (C : ℕ → Finset α) : Prop :=
  Monotone C ∧ ∀ x, ∃ n, x ∈ C n

/-- The two sampling speeds must each be positive to exhaust the common population. -/
theorem linearCutoff_exhausts_iff (b o : ℕ) :
    Exhausts (linearCutoff b o) ↔ 0 < b ∧ 0 < o := by
  constructor
  · rintro ⟨_, all⟩
    obtain ⟨n, hn⟩ := all (.inl 0)
    obtain ⟨m, hm⟩ := all (.inr 0)
    simpa [linearCutoff] using And.intro hn hm
  · rintro ⟨hb, ho⟩
    constructor
    · intro i j hij
      exact Finset.disjSum_mono (Finset.range_mono (by gcongr)) (Finset.range_mono (by gcongr))
    · rintro (x | x)
      · exact ⟨x, by simpa [linearCutoff] using
          (Nat.lt_succ_self x).trans_le (Nat.le_mul_of_pos_left _ hb)⟩
      · exact ⟨x, by simpa [linearCutoff] using
          (Nat.lt_succ_self x).trans_le (Nat.le_mul_of_pos_left _ ho)⟩

/-- The empirical fluctuation fraction of a finite observer census. -/
def cutoffShare (C : Finset (ℕ ⊕ ℕ)) : ℝ := massShare C.toLeft.card C.toRight.card

/-- Every positive pair of speeds realizes its own rational fraction at every stage. -/
theorem linearCutoff_share (b o n : ℕ) :
    cutoffShare (linearCutoff b o n) = (b : ℝ) / (b + o) := by
  simp [cutoffShare, linearCutoff, massShare, ← add_mul]
  exact mul_div_mul_right _ _ (by positivity)

/-- Two exhaustive counts on the same infinite populations give opposite majorities. -/
theorem exhaustive_majority_reversal :
    Exhausts (linearCutoff 3 1) ∧ Exhausts (linearCutoff 1 3) ∧
      ∀ n, cutoffShare (linearCutoff 3 1 n) = 3 / 4 ∧
        cutoffShare (linearCutoff 1 3 n) = 1 / 4 := by
  refine ⟨(linearCutoff_exhausts_iff ..).2 (by decide),
    (linearCutoff_exhausts_iff ..).2 (by decide), fun n ↦ ?_⟩
  norm_num [linearCutoff_share]

/-- A readout on the observed record classifies every observer's origin correctly. -/
def OriginIdentifiable {B O R : Type*} (brain : B → R) (ordinary : O → R) : Prop :=
    ∃ f : range (Sum.elim brain ordinary) → Bool, ∀ z,
      f (rangeFactorization (Sum.elim brain ordinary) z) =
        Sum.elim (fun _ : B ↦ true) (fun _ : O ↦ false) z

/-- Origin can be recovered from the observed record exactly when the two
classes of observers have disjoint sets of possible records. -/
theorem origin_readout_iff {B O R : Type*} (brain : B → R) (ordinary : O → R) :
    OriginIdentifiable brain ordinary ↔ Disjoint (range brain) (range ordinary) := by
  rw [OriginIdentifiable, DDF.Foundations.ModalAndOntology.readout_exists_iff, Set.disjoint_left]
  constructor
  · rintro h _ ⟨b, rfl⟩ ⟨o, he⟩
    exact Bool.noConfusion (h (.inl b) (.inr o) he.symm)
  · intro h x y he
    cases x with
    | inl b =>
      cases y with
      | inl => rfl
      | inr o => exact (h ⟨b, rfl⟩ ⟨o, he.symm⟩).elim
    | inr o =>
      cases y with
      | inl b => exact (h ⟨b, he.symm⟩ ⟨o, rfl⟩).elim
      | inr => rfl

theorem origin_readout_examples :
    OriginIdentifiable (fun _ : Unit ↦ true) (fun _ : Unit ↦ false) ∧
    ¬ OriginIdentifiable (fun _ : Unit ↦ true) (fun _ : Unit ↦ true) := by
  simp [origin_readout_iff]

end BoltzmannBrains

section TrialReports

/-- Independent Bernoulli trials on a finite history. -/
def trialLaw (n : ℕ) (p : unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false p

instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (trialLaw n p) := by
  unfold trialLaw
  infer_instance

def designatedHit {n : ℕ} (i : Fin n) : Set (Fin n → Bool) := {x | x i = true}

def anyHit (n : ℕ) : Set (Fin n → Bool) := {x | ∃ i, x i = true}

theorem designated_hit_mass {n : ℕ} (i : Fin n) (p : unitInterval) :
    (trialLaw n p).real (designatedHit i) = p.val := by
  change (trialLaw n p).real (Function.eval i ⁻¹' ({true} : Set Bool)) = _
  unfold trialLaw
  rw [(measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false p) i).measureReal_preimage
    (measurableSet_singleton true).nullMeasurableSet]
  simp

theorem any_hit_mass (n : ℕ) (p : unitInterval) :
    (trialLaw n p).real (anyHit n) = 1 - (1 - p.val) ^ n := by
  have he : anyHit n = ({fun _ ↦ false} : Set (Fin n → Bool))ᶜ := by
    ext x
    simp [anyHit, funext_iff]
  rw [he, probReal_compl_eq_one_sub (measurableSet_singleton _)]
  congr 1
  simp [trialLaw, measureReal_def, unitInterval.coe_symm_eq]

/-- Exact horizon comparison including impossible successes, certain successes,
and a search over zero trials. -/
theorem search_likelihood_lt_iff (p : unitInterval) (m n : ℕ) :
    (trialLaw m p).real (anyHit m) < (trialLaw n p).real (anyHit n) ↔
      m < n ∧ 0 < p.val ∧ (p.val < 1 ∨ m = 0) := by
  rw [any_hit_mass, any_hit_mass, sub_lt_sub_iff_left]
  rcases p.property.1.eq_or_lt with h | hp
  · simp [← h]
  rcases p.property.2.eq_or_lt with h | hq
  · cases m <;> cases n <;> simp [h]
  rw [pow_lt_pow_iff_right_of_lt_one₀ (sub_pos.mpr hq) (by linarith)]
  simp [hp, hq]

theorem search_report_possible_iff (p : unitInterval) (m : ℕ) :
    0 < (trialLaw m p).real (anyHit m) ↔ 0 < m ∧ 0 < p.val := by
  have hempty : (trialLaw 0 p).real (anyHit 0) = 0 := by simp [any_hit_mass]
  simpa only [hempty, or_true, and_true] using search_likelihood_lt_iff p 0 m

/-- A designated success leaves the positive prior odds on trial counts unchanged
exactly when the designated hit rates agree under the two hypotheses. -/
theorem designated_odds_neutral_iff {m n : ℕ} (i : Fin n) (j : Fin m)
    (prior : PositiveOdds) (p q : unitInterval) (hq : 0 < q.val) :
    PosteriorOdds prior.val [(trialLaw n p).real (designatedHit i) /
      (trialLaw m q).real (designatedHit j)] = prior.val ↔ p = q := by
  simp only [designated_hit_mass, PosteriorOdds, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_eq_left₀ prior.property.ne', div_eq_one_iff_eq hq.ne', Subtype.ext_iff]

/-- Given a positive denominator likelihood, searching supports the numerator
history precisely when it has more opportunities and a single hit is uncertain. -/
theorem searched_odds_increase_iff (prior : PositiveOdds) (p : unitInterval)
    {m n : ℕ} (hs : 0 < (trialLaw m p).real (anyHit m)) :
    prior.val < PosteriorOdds prior.val [(trialLaw n p).real (anyHit n) /
      (trialLaw m p).real (anyHit m)] ↔ m < n ∧ p.val < 1 := by
  obtain ⟨hm, hp⟩ := (search_report_possible_iff p m).1 hs
  let ratio := (trialLaw n p).real (anyHit n) / (trialLaw m p).real (anyHit m)
  calc
    _ ↔ 1 < ratio := by simpa [PosteriorOdds, ratio] using
      (mul_lt_mul_iff_right₀ prior.property (b := 1) (c := ratio))
    _ ↔ _ := by simp [ratio, one_lt_div hs, search_likelihood_lt_iff, hp, hm.ne']

/-- Every trial copies a single Bernoulli draw. Correct one-trial marginals
coexist with zero increase from searching arbitrarily many positive-length histories. -/
theorem copied_trials_countermodel {n : ℕ} (i : Fin n) (p : unitInterval) :
    ∃ μ : Measure (Fin n → Bool), IsProbabilityMeasure μ ∧
      (∀ j, μ.real (designatedHit j) = p.val) ∧ μ.real (anyHit n) = p.val := by
  refine ⟨bernoulliMeasure (fun _ : Fin n ↦ true) (fun _ ↦ false) p, inferInstance, ?_, ?_⟩
  · intro j
    have hm : MeasurableSet (designatedHit j) :=
      (measurable_pi_apply j : Measurable (fun x : Fin n → Bool ↦ x j)) (measurableSet_singleton true)
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p hm rfl Bool.noConfusion
  · have hset : anyHit n = ⋃ j : Fin n, designatedHit j := by ext x; simp [anyHit, designatedHit]
    apply bernoulliMeasure_real_apply_of_mem_of_notMem p
    · rw [hset]
      exact MeasurableSet.iUnion fun j ↦
        (measurable_pi_apply j : Measurable (fun x : Fin n → Bool ↦ x j)) (measurableSet_singleton true)
    · exact ⟨i, rfl⟩
    · simp [anyHit]

/-- With fair trials and equal prior odds on two trials versus one, a designated
success leaves odds at one. A reported success anywhere raises them to three halves. -/
theorem inverse_gambler_protocol_example :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    PosteriorOdds 1 [(trialLaw 2 p).real (designatedHit 0) /
      (trialLaw 1 p).real (designatedHit 0)] = 1 ∧
    PosteriorOdds 1 [(trialLaw 2 p).real (anyHit 2) / (trialLaw 1 p).real (anyHit 1)] = 3 / 2 := by
  norm_num [PosteriorOdds, designated_hit_mass, any_hit_mass]

end TrialReports

end

end DDF.Extensions.FineTuningAndMeasureProblems
