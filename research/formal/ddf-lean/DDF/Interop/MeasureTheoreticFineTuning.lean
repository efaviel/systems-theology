import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.WorldviewComparisonEngine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Parameter windows on the positive real axis

Lebesgue measure gives a geometric width to each window. A probability law
requires a choice of density. Observer sampling makes a further choice of
relative production rates. All three quantities are computed on the same
measurable parameter space below.
-/

namespace DDF.Interop.MeasureTheoreticFineTuning

open MeasureTheory Set
open scoped ENNReal NNReal
open DDF.Foundations.ProbabilityAndBayesianInference (normalized_selection)

noncomputable section

/-- The parameter takes strictly positive real values. -/
abbrev Parameter : Type := Ioi (0 : ℝ)

/-- Lebesgue measure in the positive parameter coordinate. -/
def rayVolume : Measure Parameter := Measure.comap Subtype.val volume

/-- Both endpoints of a parameter window are excluded. -/
def window (a b : ℝ) : Set Parameter := Subtype.val ⁻¹' Ioo a b

theorem measurableSet_window (a b : ℝ) : MeasurableSet (window a b) :=
  measurable_subtype_coe measurableSet_Ioo

/-- A left endpoint of zero still gives the full open-interval width. -/
theorem rayVolume_window {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    rayVolume (window a b) = ENNReal.ofReal (b - a) := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  rw [rayVolume, comap_subtype_coe_apply measurableSet_Ioi, window,
    image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.mpr hsub, Real.volume_Ioo]

section ImproperPriors

/-- Noncompactness forces infinite total mass for a putative invariant probability. -/
theorem no_translationInvariant_probability_real (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ Measure.IsAddLeftInvariant μ := by
  intro h
  have htop := measure_univ_of_isAddLeftInvariant μ
  exact measure_ne_top μ univ htop

/-- Multiplication by any extended nonnegative constant, including zero and infinity,
cannot normalize a measure of infinite total mass. -/
private theorem no_scalar_probability {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ univ = ∞) (c : ℝ≥0∞) : ¬ IsProbabilityMeasure (c • μ) := by
  intro h
  have hmass := h.measure_univ
  rw [smul_apply, smul_eq_mul, hμ] at hmass
  by_cases hc : c = 0 <;> simp [hc, ENNReal.mul_top] at hmass

/-- On either unbounded domain a constant Lebesgue density has mass zero or infinity. -/
theorem no_lebesgue_proportional_probability (c : ℝ≥0∞) :
    (¬ IsProbabilityMeasure (c • (volume : Measure ℝ))) ∧
      ¬ IsProbabilityMeasure (c • rayVolume) := by
  refine ⟨no_scalar_probability Real.volume_univ c, no_scalar_probability ?_ c⟩
  rw [rayVolume, comap_subtype_coe_apply measurableSet_Ioi, image_univ,
    Subtype.range_coe, Real.volume_Ioi]

/-- Add a nonnegative translation distance in the positive parameter coordinate. -/
def shift (t : ℝ≥0) (x : Parameter) : Parameter :=
  ⟨x.val + t, add_pos_of_pos_of_nonneg (show 0 < x.val from x.property) t.property⟩

/-- A translated ray contains exactly the parameters above the translation distance. -/
theorem range_shift (t : ℝ≥0) : range (shift t) = Subtype.val ⁻¹' Ioi (t : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact lt_add_of_pos_left (t : ℝ) y.property
  · intro hx
    change (t : ℝ) < x.val at hx
    refine ⟨⟨x.val - t, sub_pos.mpr hx⟩, Subtype.ext ?_⟩
    simp [shift]

/-- Even preserving the mass of the translated whole space at integer shifts
would force a finite measure to vanish. The translated rays decrease to the empty set. -/
theorem finite_eq_zero_of_shifted_ray_mass (μ : Measure Parameter) [IsFiniteMeasure μ]
    (h : ∀ n : ℕ, μ (range (shift n)) = μ univ) : μ = 0 := by
  let tails (n : ℕ) : Set Parameter := Subtype.val ⁻¹' Ioi (n : ℝ)
  have hrange (n : ℕ) : range (shift n) = tails n := by
    simpa only [NNReal.coe_natCast] using range_shift n
  have hanti : Antitone tails := by
    intro n m hnm x hx
    exact (Nat.cast_le.mpr hnm : (n : ℝ) ≤ m).trans_lt (show (m : ℝ) < x.val from hx)
  have hempty : (⋂ n, tails n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x.val
    exact hn.asymm (mem_iInter.mp hx n)
  have hmass := hanti.measure_iInter (μ := μ)
    (fun n ↦ (measurable_subtype_coe (measurableSet_Ioi (a := (n : ℝ)))).nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩
  rw [hempty, measure_empty] at hmass
  simp only [← hrange, h, iInf_const] at hmass
  exact Measure.measure_univ_eq_zero.mp hmass.symm

/-- Image invariance is meaningful on the ray even though negative translations
do not preserve its domain. Forward translations alone preclude a probability. -/
theorem no_translationInvariant_probability_ray (μ : Measure Parameter) [IsProbabilityMeasure μ] :
    ¬ ∀ (t : ℝ≥0) (s : Set Parameter), MeasurableSet s → μ (shift t '' s) = μ s := by
  intro hinv
  have hz := finite_eq_zero_of_shifted_ray_mass μ fun n ↦ by
    simpa only [image_univ] using hinv n univ MeasurableSet.univ
  exact (NeZero.ne μ) hz

/-- A probability on the ray cannot even be stationary under the unit forward shift.
Its pushforward would give each successive tail the mass of the preceding tail. -/
theorem no_unit_shift_stationary_probability (μ : Measure Parameter) [IsProbabilityMeasure μ] :
    μ.map (shift 1) ≠ μ := by
  intro hmap
  apply NeZero.ne μ
  apply finite_eq_zero_of_shifted_ray_mass
  have hm : Measurable (shift 1) := (measurable_subtype_coe.add_const (1 : ℝ)).subtype_mk
  intro n
  induction n with
  | zero =>
    have hfull : range (shift 0) = univ := by
      rw [range_shift]
      exact eq_univ_of_forall fun x ↦ x.property
    simp only [Nat.cast_zero, hfull]
  | succ n ih =>
    have hpre : shift 1 ⁻¹' range (shift (n + 1 : ℕ)) = range (shift n) := by
      rw [range_shift, range_shift]
      ext x
      simp [shift]
    have hs : MeasurableSet (range (shift (n + 1 : ℕ))) := by
      rw [range_shift]
      exact measurable_subtype_coe measurableSet_Ioi
    calc
      μ _ = μ.map (shift 1) _ := by rw [hmap]
      _ = μ _ := Measure.map_apply hm hs
      _ = μ univ := by rw [hpre, ih]

end ImproperPriors

section WindowPriors

/-- The constant reciprocal-width density on an open interval, extended by zero. -/
def uniformDensity (a b : ℝ) : Parameter → ℝ≥0∞ :=
  (window a b).indicator (fun _ ↦ (ENNReal.ofReal (b - a))⁻¹)

theorem measurable_uniformDensity (a b : ℝ) : Measurable (uniformDensity a b) :=
  measurable_const.indicator (measurableSet_window a b)

/-- Uniform interval law, normalized when the interval has finite positive width. -/
def uniformPrior (a b : ℝ) : Measure Parameter := rayVolume.withDensity (uniformDensity a b)

theorem uniformPrior_eq_smul_restrict (a b : ℝ) :
    uniformPrior a b = (ENNReal.ofReal (b - a))⁻¹ • rayVolume.restrict (window a b) := by
  rw [uniformPrior, uniformDensity, withDensity_indicator (measurableSet_window a b),
    withDensity_const]

theorem uniformPrior_probability {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsProbabilityMeasure (uniformPrior a b) := by
  constructor
  rw [uniformPrior_eq_smul_restrict, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    rayVolume_window ha, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      ENNReal.ofReal_ne_top]

/-- The probability of a nested window is its width divided by the support width. -/
theorem uniformPrior_window {l u a b : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hla : l ≤ a) (hbu : b ≤ u) :
    uniformPrior l u (window a b) = ENNReal.ofReal ((b - a) / (u - l)) := by
  have hsub : window a b ⊆ window l u := preimage_mono (Ioo_subset_Ioo hla hbu)
  rw [uniformPrior_eq_smul_restrict, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_window a b), inter_eq_left.mpr hsub,
    rayVolume_window (hl.trans hla), ENNReal.ofReal_div_of_pos (sub_pos.mpr hlu),
    ENNReal.div_eq_inv_mul]

/-- The neighboring interval begins at the upper endpoint and gives the window zero mass. -/
private theorem adjacent_uniformPrior_window (a b : ℝ) :
    uniformPrior b (b + 1) (window a b) = 0 := by
  have hempty : window a b ∩ window b (b + 1) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx ↦ (lt_asymm hx.1.2 hx.2.1)
  simp [uniformPrior_eq_smul_restrict, Measure.restrict_apply (measurableSet_window a b), hempty]

/-- An explicit two-piece density. The exterior interval has unit width for every target. -/
def priorDensity (a b p : ℝ) : Parameter → ℝ≥0∞ :=
  ENNReal.ofReal p • uniformDensity a b + ENNReal.ofReal (1 - p) • uniformDensity b (b + 1)

theorem measurable_priorDensity (a b p : ℝ) : Measurable (priorDensity a b p) :=
  ((measurable_uniformDensity a b).const_smul _).add
    ((measurable_uniformDensity b (b + 1)).const_smul _)

/-- Split the prior explicitly into its interior and exterior uniform components. -/
theorem priorDensity_measure (a b p : ℝ) :
    rayVolume.withDensity (priorDensity a b p) =
      ENNReal.ofReal p • uniformPrior a b + ENNReal.ofReal (1 - p) • uniformPrior b (b + 1) := by
  rw [priorDensity, withDensity_add_left ((measurable_uniformDensity a b).const_smul _),
    withDensity_smul _ (measurable_uniformDensity a b),
    withDensity_smul _ (measurable_uniformDensity b (b + 1)), uniformPrior, uniformPrior]

/-- Every probability in the closed unit interval occurs with a Lebesgue density.
The same two component laws work for all mixture coefficients. -/
theorem priorDensity_exact {a b p : ℝ} (ha : 0 ≤ a) (hab : a < b) (hp : p ∈ Icc 0 1) :
    IsProbabilityMeasure (rayVolume.withDensity (priorDensity a b p)) ∧
      (rayVolume.withDensity (priorDensity a b p)).real (window a b) = p := by
  have := uniformPrior_probability ha hab
  have := uniformPrior_probability (ha.trans hab.le) (lt_add_one b)
  have hinside : uniformPrior a b (window a b) = 1 := by
    rw [uniformPrior_window ha hab le_rfl le_rfl, div_self (sub_pos.mpr hab).ne',
      ENNReal.ofReal_one]
  rw [priorDensity_measure]
  constructor
  · constructor
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]
  · simp [measureReal_def, hinside, adjacent_uniformPrior_window, ENNReal.toReal_ofReal hp.1]

/-- Strict witnesses with overlapping support. Each density gives positive mass to both
component intervals, even when the requested tolerance is arbitrarily small. -/
theorem opposite_window_probabilities {a b ε : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hε : ε ∈ Ioo 0 1) :
    ∃ f g : Parameter → ℝ≥0∞, Measurable f ∧ Measurable g ∧
      IsProbabilityMeasure (rayVolume.withDensity f) ∧
      IsProbabilityMeasure (rayVolume.withDensity g) ∧
      (rayVolume.withDensity f).real (window a b) < ε ∧
      1 - ε < (rayVolume.withDensity g).real (window a b) := by
  obtain ⟨hpos, hlt⟩ := hε
  obtain ⟨hlo, hloMass⟩ := priorDensity_exact ha hab (p := ε / 2) (by constructor <;> linarith)
  obtain ⟨hhi, hhiMass⟩ := priorDensity_exact ha hab (p := 1 - ε / 2) (by constructor <;> linarith)
  exact ⟨_, _, measurable_priorDensity .., measurable_priorDensity .., hlo, hhi,
    hloMass.trans_lt (by linarith), lt_of_lt_of_eq (by linarith) hhiMass.symm⟩

end WindowPriors

section RegisteredLikelihoods

open DDF.Reality.WorldviewComparisonEngine

/-- Rival forecasts for one observed record can be realized on precisely the same
continuous parameter window. Their measured likelihood ratio recovers the register entry. -/
theorem realize_registered_window_ratio {D S O C T : Type*} {R : EvidenceRegister D S O}
    (A B : WorldviewAccount C T R) (e : S) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ μ ν : Measure Parameter, μ ≪ rayVolume ∧ ν ≪ rayVolume ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ.real (window a b) = (A.likelihood e).val ∧ ν.real (window a b) = (B.likelihood e).val ∧
      μ.real (window a b) / ν.real (window a b) = likelihoodRatio A B e := by
  have law (p : Likelihood) := priorDensity_exact ha hab (p := p.val)
    ⟨p.property.1.le, p.property.2⟩
  obtain ⟨hA, hmA⟩ := law (A.likelihood e)
  obtain ⟨hB, hmB⟩ := law (B.likelihood e)
  exact ⟨_, _, withDensity_absolutelyContinuous .., withDensity_absolutelyContinuous ..,
    hA, hB, hmA, hmB, by rw [hmA, hmB]; rfl⟩

end RegisteredLikelihoods

section ObserverSampling

variable {α : Type*} [MeasurableSpace α]

/-- Sampling records proportionally to their yield reweights the parameter prior. -/
def observerPosterior (μ : Measure α) (w : α → ℝ≥0∞) : Measure α :=
  (∫⁻ x, w x ∂μ)⁻¹ • μ.withDensity w

/-- A finite, nonzero total production rate is necessary and sufficient for normalization. -/
theorem observerPosterior_probability_iff (μ : Measure α) (w : α → ℝ≥0∞) :
    IsProbabilityMeasure (observerPosterior μ w) ↔
      (∫⁻ x, w x ∂μ) ≠ 0 ∧ (∫⁻ x, w x ∂μ) ≠ ∞ := by
  constructor
  · intro h
    have hmass := h.measure_univ
    rw [observerPosterior, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hmass
    constructor <;> intro hbad <;> simp [hbad] at hmass
  · rintro ⟨hpos, hfin⟩
    exact (normalized_selection μ w hpos hfin univ MeasurableSet.univ).1

open scoped Classical in
/-- Expected observer output per draw, with a constant rate on each side of the event. -/
def productionRate (s : Set α) (inside outside : ℝ≥0) : α → ℝ≥0∞ :=
  s.piecewise (fun _ ↦ inside) (fun _ ↦ outside)

theorem measurable_productionRate {s : Set α} (hs : MeasurableSet s) (u v : ℝ≥0) :
    Measurable (productionRate s u v) := by
  classical
  exact measurable_const.piecewise hs measurable_const

/-- The integral on a measurable event is its prior mass times its production rate. -/
private theorem productionRate_on (μ : Measure α) {s : Set α} (hs : MeasurableSet s)
    (u v : ℝ≥0) : ∫⁻ x in s, productionRate s u v x ∂μ = u * μ s := by
  classical
  calc
    _ = ∫⁻ _ in s, (u : ℝ≥0∞) ∂μ := setLIntegral_congr_fun hs
      (fun x hx ↦ by simp [productionRate, hx])
    _ = _ := setLIntegral_const ..

/-- The marginal rate is the prior-weighted average of the two regional yields. -/
theorem productionRate_total (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α}
    (hs : MeasurableSet s) (u v : ℝ≥0) :
    ∫⁻ x, productionRate s u v x ∂μ =
      ENNReal.ofReal (u * μ.real s + v * (1 - μ.real s)) := by
  classical
  rw [productionRate, lintegral_piecewise hs.nullMeasurableSet, setLIntegral_const,
    setLIntegral_const, ← probReal_compl_eq_one_sub (μ := μ) hs]
  simp (disch := positivity) [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ofReal_measureReal (measure_ne_top μ s), ofReal_measureReal (measure_ne_top μ sᶜ)]

/-- Exact posterior for any probability prior, including yields that vanish on one region. -/
theorem observerPosterior_event (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α}
    (hs : MeasurableSet s) (u v : ℝ≥0) (hZ : 0 < u * μ.real s + v * (1 - μ.real s)) :
    IsProbabilityMeasure (observerPosterior μ (productionRate s u v)) ∧
      (observerPosterior μ (productionRate s u v)).real s =
        u * μ.real s / (u * μ.real s + v * (1 - μ.real s)) := by
  have htotal := productionRate_total μ hs u v
  have hspec := normalized_selection μ (productionRate s u v)
    (htotal.trans_ne (ENNReal.ofReal_pos.mpr hZ).ne') (htotal.trans_ne ENNReal.ofReal_ne_top) s hs
  refine ⟨hspec.1, ?_⟩
  change ((observerPosterior μ (productionRate s u v)) s).toReal = _
  rw [show (observerPosterior μ (productionRate s u v)) s = _ from hspec.2,
    htotal, productionRate_on μ hs, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal hZ.le]
  rfl

/-- Fractional tolerance of an open interval relative to a specified physical scale. -/
def sensitivity (a b scale : ℝ) : ℝ := (b - a) / scale

/-- Sensitivity is a dimensionless ratio and is invariant under a positive change of units. -/
theorem sensitivity_rescale (a b scale : ℝ) {k : ℝ} (hk : 0 < k) :
    sensitivity (k * a) (k * b) (k * scale) = sensitivity a b scale := by
  rw [sensitivity, sensitivity, ← mul_sub, mul_div_mul_left _ _ hk.ne']

/-- A uniform prior truncated at the physical scale gives sensitivity its probability meaning. -/
theorem uniformPrior_real_sensitivity {a b L : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ L) :
    (uniformPrior 0 L).real (window a b) = sensitivity a b L := by
  rw [measureReal_def, uniformPrior_window le_rfl hL ha hb, sub_zero,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) hL.le), sensitivity]

/-- With a truncated uniform parameter prior, the selection formula depends on the geometric
fraction and both production rates. The positive denominator is the expected yield. -/
theorem uniform_observer_window {a b L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ L) (u v : ℝ≥0) (hZ : 0 < u * sensitivity a b L + v * (1 - sensitivity a b L)) :
    IsProbabilityMeasure (observerPosterior (uniformPrior 0 L) (productionRate (window a b) u v)) ∧
      (observerPosterior (uniformPrior 0 L) (productionRate (window a b) u v)).real (window a b) =
        u * sensitivity a b L / (u * sensitivity a b L + v * (1 - sensitivity a b L)) := by
  have := uniformPrior_probability le_rfl hL
  have hp := uniformPrior_real_sensitivity hL ha hab hb
  simpa only [hp] using observerPosterior_event (uniformPrior 0 L) (measurableSet_window a b)
    u v (by rwa [hp])

/-- For an interior window the production-weighted fraction equals its geometric
sensitivity exactly when the interior and exterior yields agree. -/
theorem posterior_eq_sensitivity_iff {a b L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L) (hwidth : b - a < L) (u v : ℝ≥0)
    (hZ : 0 < u * sensitivity a b L + v * (1 - sensitivity a b L)) :
    (observerPosterior (uniformPrior 0 L) (productionRate (window a b) u v)).real (window a b) =
      sensitivity a b L ↔ u = v := by
  let p := sensitivity a b L
  have hp : 0 < p := div_pos (sub_pos.mpr hab) hL
  have hq : 0 < 1 - p := sub_pos.mpr ((div_lt_one hL).mpr hwidth)
  rw [(uniform_observer_window hL ha hab.le hb u v hZ).2, div_eq_iff hZ.ne']
  change (u : ℝ) * p = p * (u * p + v * (1 - p)) ↔ u = v
  constructor
  · intro he
    have hdiff : ((u : ℝ) - v) * (p * (1 - p)) = 0 := by linarith only [he]
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_pos hp hq).ne'))
  · rintro rfl
    ring

/-- At fixed width, uniform prior and physical scale, weighting expected records by a factor
of 99 inside the interval changes a one-percent prior into a one-half posterior. -/
theorem one_percent_countermodel :
    sensitivity 1 2 100 = 1 / 100 ∧
      (uniformPrior 0 100).real (window 1 2) = 1 / 100 ∧
      IsProbabilityMeasure
        (observerPosterior (uniformPrior 0 100) (productionRate (window 1 2) 99 1)) ∧
      (observerPosterior (uniformPrior 0 100) (productionRate (window 1 2) 99 1)).real
        (window 1 2) = 1 / 2 := by
  have hprior := uniformPrior_real_sensitivity (a := 1) (b := 2) (L := 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hobs := uniform_observer_window (a := 1) (b := 2) (L := 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 99 1 (by norm_num [sensitivity])
  exact ⟨by norm_num [sensitivity], by norm_num [sensitivity] at hprior ⊢; exact hprior, hobs.1,
    by norm_num [sensitivity] at hobs ⊢; exact hobs.2⟩

end ObserverSampling

section DecliningProduction

/-- An idealized production rate for a positive parameter with a suppression scale.
The rate declines linearly to zero at the cutoff and stays zero beyond it. -/
def decliningYield (L : ℝ) (x : Parameter) : ℝ≥0∞ := ENNReal.ofReal (L - x.val)

/-- Integrating the declining yield gives the area of a trapezoid on each window. -/
theorem decliningYield_window_integral {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ∫⁻ x in window a b, decliningYield L x ∂rayVolume =
      ENNReal.ofReal ((b - a) * (2 * L - a - b) / 2) := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  have hcont : Continuous (fun t : ℝ ↦ L - t) := continuous_const.sub continuous_id
  have hint : IntegrableOn (fun t : ℝ ↦ L - t) (Ioo a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun t : ℝ ↦ L - t) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ sub_nonneg.mpr (ht.2.le.trans hb)
  simp only [decliningYield, rayVolume]
  rw [setLIntegral_subtype measurableSet_Ioi (window a b)
      (fun t : ℝ ↦ ENNReal.ofReal (L - t)), window, image_preimage_eq_inter_range,
    Subtype.range_coe, inter_eq_left.mpr hsub, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  congr 1
  have hsplit : (∫ t in a..b, L - t) = (∫ _ in a..b, L) - ∫ t in a..b, t :=
    intervalIntegral.integral_sub (f := fun _ : ℝ ↦ L) (g := fun t : ℝ ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable a b)
  rw [hsplit, intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The observer probability is the geometric width fraction times a location-dependent
factor. The same prior and yield are used for every window, including the whole support. -/
theorem decliningYield_posterior {a b L : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ L) :
    IsProbabilityMeasure (observerPosterior (uniformPrior 0 L) (decliningYield L)) ∧
      (observerPosterior (uniformPrior 0 L) (decliningYield L)).real (window a b) =
        sensitivity a b L * ((2 * L - a - b) / L) := by
  let c := (ENNReal.ofReal L)⁻¹
  have hprior : uniformPrior 0 L = c • rayVolume.restrict (window 0 L) := by
    simpa only [sub_zero] using uniformPrior_eq_smul_restrict 0 L
  have hbase := decliningYield_window_integral (a := 0) (b := L) le_rfl hL.le le_rfl
  have hnormal : (∫⁻ x, decliningYield L x ∂uniformPrior 0 L) = ENNReal.ofReal (L / 2) := by
    rw [hprior, lintegral_smul_measure, smul_eq_mul, hbase]
    change (ENNReal.ofReal L)⁻¹ * _ = _
    rw [← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos hL]
    congr 1
    field_simp
    ring
  have hprob := normalized_selection (uniformPrior 0 L) (decliningYield L)
    (hnormal.trans_ne (ENNReal.ofReal_pos.mpr (half_pos hL)).ne') (hnormal.trans_ne ENNReal.ofReal_ne_top)
    (window a b) (measurableSet_window a b)
  refine ⟨hprob.1, ?_⟩
  have hsub : window a b ⊆ window 0 L := preimage_mono (Ioo_subset_Ioo ha hb)
  have harea : 0 ≤ (b - a) * (2 * L - a - b) / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) (by norm_num)
  change ((observerPosterior (uniformPrior 0 L) (decliningYield L)) (window a b)).toReal = _
  rw [show observerPosterior (uniformPrior 0 L) (decliningYield L) (window a b) = _ from hprob.2,
    hnormal, hprior, setLIntegral_smul_measure, smul_eq_mul,
    Measure.restrict_restrict (measurableSet_window a b), inter_eq_left.mpr hsub,
    decliningYield_window_integral ha hab hb, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal harea, ENNReal.toReal_ofReal (half_pos hL).le]
  simp only [c, ENNReal.toReal_inv, ENNReal.toReal_ofReal hL.le, sensitivity]
  ring

/-- Two windows of equal width under one fixed production model. On a unit-scale
parameter, the lower half accounts for three quarters of the sampled records. -/
theorem equal_width_unequal_observer_mass :
    let ν := observerPosterior (uniformPrior 0 1) (decliningYield 1)
    sensitivity 0 (1 / 2) 1 = sensitivity (1 / 2) 1 1 ∧
      IsProbabilityMeasure ν ∧ ν.real (window 0 (1 / 2)) = 3 / 4 ∧
      ν.real (window (1 / 2) 1) = 1 / 4 := by
  have hlo := decliningYield_posterior (a := 0) (b := 1 / 2) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhi := decliningYield_posterior (a := 1 / 2) (b := 1) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num [sensitivity], hlo.1, ?_, ?_⟩
  · rw [hlo.2]
    norm_num [sensitivity]
  · rw [hhi.2]
    norm_num [sensitivity]

end DecliningProduction

end

end DDF.Interop.MeasureTheoreticFineTuning
