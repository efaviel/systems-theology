import DDF.Foundations.InformationAndCoding
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite relative entropy and Markov kernels

A normalized real mass function determines a discrete probability measure.
On a positive reference atom its Radon-Nikodym derivative is the ratio of
the two masses. Integrating its logarithm gives the finite KL sum in nats.
Passing to extended nonnegative reals preserves the singular case as well.

The output law of a stochastic matrix is the second marginal of its joint
table. Its discrete measure agrees with kernel composition, so the measure
theoretic data processing inequality descends to the finite sum in bits.
-/

namespace DDF.Interop.MathlibKLDataProcessing

open DDF.Foundations.InformationAndCoding
open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

noncomputable section

variable {α β : Type*}

/-! ## Atomic probability measures -/

section Atoms

variable [Fintype α] [MeasurableSpace α] {p q : α → ℝ}

/-- The discrete probability measure with the prescribed masses. -/
def discreteMeasure (_hp : IsProbabilityOn univ p) : Measure α :=
  Measure.sum fun x ↦ ENNReal.ofReal (p x) • Measure.dirac x

instance (hp : IsProbabilityOn univ p) : IsProbabilityMeasure (discreteMeasure hp) where
  measure_univ := by
    simp [discreteMeasure, ← ENNReal.ofReal_sum_of_nonneg hp.1, hp.2]

variable [MeasurableSingletonClass α]

@[simp] theorem discreteMeasure_singleton (hp : IsProbabilityOn univ p) (x : α) :
    discreteMeasure hp {x} = ENNReal.ofReal (p x) := by
  classical
  simp [discreteMeasure, Set.indicator_apply]

@[simp] theorem discreteMeasure_real_singleton (hp : IsProbabilityOn univ p) (x : α) :
    (discreteMeasure hp).real {x} = p x := by
  simp [measureReal_def, ENNReal.toReal_ofReal (hp.1 x (mem_univ _))]

/-- The real singleton masses of a discrete probability measure are normalized. -/
theorem singletonMass_isProbabilityOn (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityOn univ (fun x ↦ μ.real {x}) := by
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [sum_measureReal_singleton]
  simp [measureReal_def]

/-- Reading the masses and rebuilding the measure recovers every event probability. -/
theorem discreteMeasure_singletonMass (μ : Measure α) [IsProbabilityMeasure μ] :
    discreteMeasure (singletonMass_isProbabilityOn μ) = μ := by
  apply Measure.ext_of_singleton
  intro x
  rw [discreteMeasure_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Absolute continuity of the atomic laws is exactly inclusion of finite supports. -/
theorem discreteMeasure_ac_iff (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    discreteMeasure hp ≪ discreteMeasure hq ↔ SupportIncluded univ p q := by
  constructor
  · intro hac x _ hpx
    by_contra! hqx
    have hnull : discreteMeasure hq {x} = 0 := by simp [ENNReal.ofReal_eq_zero, hqx]
    have hpos : 0 < discreteMeasure hp {x} := by simpa using ENNReal.ofReal_pos.mpr hpx
    exact hpos.ne' (hac hnull)
  · intro hs s hnull
    apply (measure_null_iff_singleton (Set.to_countable s)).2
    intro x hx
    have hqx := (measure_null_iff_singleton (Set.to_countable s)).1 hnull x hx
    rw [discreteMeasure_singleton, ENNReal.ofReal_eq_zero] at hqx ⊢
    exact le_of_not_gt fun hpx ↦ (hs x (mem_univ _) hpx).not_ge hqx

/-- A positive reference atom fixes the value of the Radon-Nikodym derivative there. -/
theorem rnDeriv_toReal_at (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) {x : α} (hqx : 0 < q x) :
    ((discreteMeasure hp).rnDeriv (discreteMeasure hq) x).toReal = p x / q x := by
  have hac := (discreteMeasure_ac_iff hp hq).2 hs
  have h := Measure.setIntegral_toReal_rnDeriv hac ({x} : Set α)
  rw [integral_singleton, discreteMeasure_real_singleton, discreteMeasure_real_singleton,
    smul_eq_mul] at h
  apply (eq_div_iff hqx.ne').2
  simpa only [mul_comm (q x)] using h

/-- Zero input atoms contribute zero even when the reference atom also vanishes. -/
theorem integral_llr_eq_sum (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) :
    ∫ x, llr (discreteMeasure hp) (discreteMeasure hq) x ∂discreteMeasure hp =
      ∑ x, p x * Real.log (p x / q x) := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [discreteMeasure_real_singleton, smul_eq_mul]
  rcases (hp.1 x (mem_univ _)).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [llr, rnDeriv_toReal_at hp hq hs (hs x (mem_univ _) hx)]

/-- Supported probabilities have no total-mass correction in the KL integral. -/
theorem klDiv_eq_ofReal_sum (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) :
    klDiv (discreteMeasure hp) (discreteMeasure hq) =
      ENNReal.ofReal (∑ x, p x * Real.log (p x / q x)) := by
  rw [klDiv_of_ac_of_integrable ((discreteMeasure_ac_iff hp hq).2 hs) Integrable.of_finite,
    integral_llr_eq_sum hp hq hs]
  simp [measureReal_def]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem scale_ne_zero : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr log_two_pos).ne'

/-- Exact change of logarithm base, including infinite divergence. -/
theorem klDiv_eq_log_two_mul_extendedKL (hp : IsProbabilityOn univ p)
    (hq : IsProbabilityOn univ q) :
    klDiv (discreteMeasure hp) (discreteMeasure hq) =
      ENNReal.ofReal (Real.log 2) * extendedKL hp hq := by
  classical
  by_cases hs : SupportIncluded univ p q
  · rw [klDiv_eq_ofReal_sum hp hq hs, extendedKL_of_supported hp hq hs,
      ← ENNReal.ofReal_coe_nnreal, coe_finiteKL, ← ENNReal.ofReal_mul log_two_pos.le,
      klDivergence]
    congr 1
    field_simp [log_two_pos.ne']
  · rw [klDiv_of_not_ac (fun hac ↦ hs ((discreteMeasure_ac_iff hp hq).1 hac)),
      extendedKL, dite_eq_right hs, ENNReal.mul_top scale_ne_zero]

/-- A missing reference atom is the only way finite probability laws have infinite KL. -/
theorem klDiv_eq_top_iff_missing_atom (hp : IsProbabilityOn univ p)
    (hq : IsProbabilityOn univ q) :
    klDiv (discreteMeasure hp) (discreteMeasure hq) = ⊤ ↔ ∃ x, 0 < p x ∧ q x = 0 := by
  rw [klDiv_eq_log_two_mul_extendedKL, ENNReal.mul_eq_top]
  simp [log_two_pos, extendedKL_eq_top_iff]

end Atoms

/-! ## Laws specified on a finite subset -/

section FiniteSubset

variable {s : Finset α} {p q : α → ℝ}

/-- Restrict weights to their stated alphabet, discarding all values outside it. -/
theorem subtype_isProbabilityOn (hp : IsProbabilityOn s p) :
    IsProbabilityOn univ (fun x : s ↦ p x) :=
  ⟨fun x _ ↦ hp.1 x x.property, (s.sum_coe_sort p).trans hp.2⟩

/-- Restriction to the subtype preserves both branches of extended KL. -/
theorem extendedKL_subtype (hp : IsProbabilityOn s p) (hq : IsProbabilityOn s q) :
    extendedKL (subtype_isProbabilityOn hp) (subtype_isProbabilityOn hq) = extendedKL hp hq := by
  classical
  have hsupport : SupportIncluded univ (fun x : s ↦ p x) (fun x : s ↦ q x) ↔
      SupportIncluded s p q :=
    ⟨fun h x hx ↦ h ⟨x, hx⟩ (mem_univ _), fun h x _ ↦ h x x.property⟩
  by_cases hs : SupportIncluded s p q
  · rw [extendedKL_of_supported _ _ (hsupport.2 hs), extendedKL_of_supported _ _ hs,
      ENNReal.coe_inj]
    apply Subtype.ext
    change (∑ x : s, p x * Real.log (p x / q x)) / Real.log 2 = _
    rw [s.sum_coe_sort (fun x ↦ p x * Real.log (p x / q x))]
    rfl
  · simp only [extendedKL, dite_eq_right hs, dite_eq_right (hs ∘ hsupport.1)]

/-- The conversion theorem for any finite subset, even in an infinite ambient type. -/
theorem klDiv_subtype_eq_log_two_mul_extendedKL [MeasurableSpace ↥s] [MeasurableSingletonClass ↥s]
    (hp : IsProbabilityOn s p) (hq : IsProbabilityOn s q) :
    klDiv (discreteMeasure (subtype_isProbabilityOn hp))
        (discreteMeasure (subtype_isProbabilityOn hq)) =
      ENNReal.ofReal (Real.log 2) * extendedKL hp hq := by
  rw [klDiv_eq_log_two_mul_extendedKL, extendedKL_subtype]

end FiniteSubset

/-! ## Stochastic matrices and kernel composition -/

section Channels

variable [Fintype α] [Fintype β] {p q : α → ℝ} {rows : α → β → ℝ}

/-- Matrix multiplication of an input law by a row-stochastic channel. -/
def outputMass (p : α → ℝ) (rows : α → β → ℝ) : β → ℝ :=
  secondMarginal (channelJoint p rows)

theorem outputMass_isProbabilityOn (hp : IsProbabilityOn univ p)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) :
    IsProbabilityOn univ (outputMass p rows) :=
  secondMarginal_isProbabilityOn (channelJoint_isProbabilityOn hp hr)

section Measurable

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Each stochastic row gives one transition probability measure. -/
def rowKernel (hr : ∀ x, IsProbabilityOn univ (rows x)) : Kernel α β where
  toFun x := discreteMeasure (hr x)
  measurable' := measurable_of_countable _

instance (hr : ∀ x, IsProbabilityOn univ (rows x)) : IsMarkovKernel (rowKernel hr) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (discreteMeasure (hr x)))

/-- Every finite discrete Markov kernel is represented by its matrix of atomic masses. -/
theorem rowKernel_singletonMass (κ : Kernel α β) [IsMarkovKernel κ] :
    rowKernel (fun x ↦ singletonMass_isProbabilityOn (κ x)) = κ :=
  Kernel.ext fun x ↦ discreteMeasure_singletonMass (κ x)

/-- Applying the stochastic matrix and composing measures agree on every event. -/
theorem rowKernel_comp_discreteMeasure (hp : IsProbabilityOn univ p)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) :
    rowKernel hr ∘ₘ discreteMeasure hp = discreteMeasure (outputMass_isProbabilityOn hp hr) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.bind_apply (measurableSet_singleton y) (rowKernel hr).measurable.aemeasurable,
    lintegral_fintype, discreteMeasure_singleton]
  change ∑ x, discreteMeasure (hr x) {y} * discreteMeasure hp {x} =
    ENNReal.ofReal (∑ x, p x * rows x y)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg (hp.1 x (mem_univ _))
    ((hr x).1 y (mem_univ _)))]
  exact sum_congr rfl fun x _ ↦ by
    rw [discreteMeasure_singleton, discreteMeasure_singleton,
      ENNReal.ofReal_mul (hp.1 x (mem_univ _)), mul_comm]

/-- Data processing in nats, with both outputs expressed as discrete laws. -/
theorem klDiv_outputMass_le (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) :
    klDiv (discreteMeasure (outputMass_isProbabilityOn hp hr))
        (discreteMeasure (outputMass_isProbabilityOn hq hr)) ≤
      klDiv (discreteMeasure hp) (discreteMeasure hq) := by
  simpa only [rowKernel_comp_discreteMeasure] using
    klDiv_comp_right_le (discreteMeasure hp) (discreteMeasure hq) (rowKernel hr)

end Measurable

/-- Data processing in bits for all stochastic matrices, allowing singular input laws. -/
theorem extendedKL_outputMass_le (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) :
    extendedKL (outputMass_isProbabilityOn hp hr) (outputMass_isProbabilityOn hq hr) ≤
      extendedKL hp hq := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have h := klDiv_outputMass_le hp hq hr
  rw [klDiv_eq_log_two_mul_extendedKL, klDiv_eq_log_two_mul_extendedKL] at h
  exact (ENNReal.mul_le_mul_iff_right scale_ne_zero ENNReal.ofReal_ne_top).1 h

/-- Support inclusion survives applying a common stochastic matrix. -/
theorem outputMass_supportIncluded (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) (hs : SupportIncluded univ p q) :
    SupportIncluded univ (outputMass p rows) (outputMass q rows) := by
  have h := extendedKL_outputMass_le hp hq hr
  rw [extendedKL_of_supported hp hq hs] at h
  have hfinite := ne_top_of_le_ne_top ENNReal.coe_ne_top h
  by_contra hfail
  exact hfinite (dite_eq_right hfail)

/-- The ordinary real sum obeys data processing when the input supports are compatible. -/
theorem klDivergence_outputMass_le (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) (hs : SupportIncluded univ p q) :
    klDivergence univ (outputMass p rows) (outputMass q rows) ≤ klDivergence univ p q := by
  have h := extendedKL_outputMass_le hp hq hr
  rw [extendedKL_of_supported _ _ (outputMass_supportIncluded hp hq hr hs),
    extendedKL_of_supported hp hq hs] at h
  exact ENNReal.coe_le_coe.mp h

/-! ## Recovery and erasure -/

private theorem extendedKL_congr {p' q' : α → ℝ} {hp : IsProbabilityOn univ p}
    {hq : IsProbabilityOn univ q} {hp' : IsProbabilityOn univ p'} {hq' : IsProbabilityOn univ q'}
    (ep : p' = p) (eq' : q' = q) : extendedKL hp' hq' = extendedKL hp hq := by
  subst p' q'
  rfl

/-- If a second stochastic matrix recovers both input laws, the first preserves their KL. -/
theorem extendedKL_eq_of_recovery (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hr : ∀ x, IsProbabilityOn univ (rows x)) {back : β → α → ℝ}
    (hb : ∀ y, IsProbabilityOn univ (back y))
    (hbp : outputMass (outputMass p rows) back = p)
    (hbq : outputMass (outputMass q rows) back = q) :
    extendedKL (outputMass_isProbabilityOn hp hr) (outputMass_isProbabilityOn hq hr) =
      extendedKL hp hq := by
  apply le_antisymm (extendedKL_outputMass_le hp hq hr)
  exact (extendedKL_congr hbp hbq).symm.le.trans
    (extendedKL_outputMass_le (outputMass_isProbabilityOn hp hr)
      (outputMass_isProbabilityOn hq hr) hb)

/-- Transition probabilities of a deterministic encoding. -/
def deterministicRows [DecidableEq β] (f : α → β) (x : α) (y : β) : ℝ :=
  if y = f x then 1 else 0

omit [Fintype α] in
theorem deterministicRows_isProbabilityOn [DecidableEq β] (f : α → β) (x : α) :
    IsProbabilityOn univ (deterministicRows f x) :=
  (pointMass_isProbabilityOn_iff univ (f x)).2 (mem_univ _)

omit [Fintype β] in
/-- For a bijection, each output receives mass from its unique preimage. -/
theorem outputMass_equiv [DecidableEq β] (e : α ≃ β) (p : α → ℝ) :
    outputMass p (deterministicRows e) = p ∘ e.symm := by
  classical
  funext y
  change (∑ x, p x * (if y = e x then 1 else 0)) = p (e.symm y)
  simp [← e.symm_apply_eq, mul_ite]

/-- Inverting a bijective recoding recovers every input, including singular pairs. -/
theorem extendedKL_bijective_recoding [DecidableEq β] (e : α ≃ β)
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    extendedKL (outputMass_isProbabilityOn hp (deterministicRows_isProbabilityOn e))
        (outputMass_isProbabilityOn hq (deterministicRows_isProbabilityOn e)) =
      extendedKL hp hq := by
  classical
  apply extendedKL_eq_of_recovery hp hq (deterministicRows_isProbabilityOn e)
    (deterministicRows_isProbabilityOn e.symm)
  all_goals simp [outputMass_equiv, Function.comp_def]

omit [Fintype β] in
/-- A channel with constant rows sends every input probability law to the common row. -/
theorem outputMass_const (hp : IsProbabilityOn univ p) (r : β → ℝ) :
    outputMass p (fun _ ↦ r) = r := by
  funext y
  change (∑ x, p x * r y) = r y
  rw [← Finset.sum_mul, hp.2, one_mul]

/-- Constant stochastic rows erase the entire divergence, even for singular inputs. -/
theorem extendedKL_const_rows (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    {r : β → ℝ} (hr : IsProbabilityOn univ r) :
    extendedKL (outputMass_isProbabilityOn hp (fun _ ↦ hr))
      (outputMass_isProbabilityOn hq (fun _ ↦ hr)) = 0 := by
  have hs : SupportIncluded univ r r := fun _ _ h ↦ h
  calc
    _ = extendedKL hr hr := extendedKL_congr (outputMass_const hp r) (outputMass_const hq r)
    _ = 0 := by
      rw [extendedKL_of_supported hr hr hs, ENNReal.coe_eq_zero, finiteKL_eq_zero_iff]
      simp

end Channels

section BinaryErasure

/-- A source concentrated at the true bit. -/
def trueBit : Bool → ℝ := deterministicRows id true

theorem trueBit_isProbabilityOn : IsProbabilityOn univ trueBit :=
  deterministicRows_isProbabilityOn id true

/-- The input pair has one bit of divergence in this direction. -/
theorem extendedKL_trueBit_fairBit : extendedKL trueBit_isProbabilityOn fairBit_isProbabilityOn = 1 := by
  have hs : SupportIncluded univ trueBit fairBit := fun _ _ _ ↦ by norm_num [fairBit]
  rw [extendedKL_of_supported _ _ hs]
  norm_cast
  apply Subtype.ext
  change klDivergence univ trueBit fairBit = 1
  simp [klDivergence, trueBit, deterministicRows, fairBit, log_two_pos.ne']

/-- Reversing the same two inputs gives the fair law a missing reference atom. -/
theorem extendedKL_fairBit_trueBit : extendedKL fairBit_isProbabilityOn trueBit_isProbabilityOn = ⊤ :=
  (extendedKL_eq_top_iff _ _).2 ⟨false, mem_univ _, by norm_num [fairBit], rfl⟩

/-- Erasing a point source and the fair source gives a strict drop from one bit to zero. -/
theorem erasure_strictly_contracts :
    extendedKL (outputMass_isProbabilityOn trueBit_isProbabilityOn (fun _ ↦ trueBit_isProbabilityOn))
        (outputMass_isProbabilityOn fairBit_isProbabilityOn (fun _ ↦ trueBit_isProbabilityOn)) <
      extendedKL trueBit_isProbabilityOn fairBit_isProbabilityOn := by
  rw [extendedKL_const_rows trueBit_isProbabilityOn fairBit_isProbabilityOn trueBit_isProbabilityOn,
    extendedKL_trueBit_fairBit]
  exact zero_lt_one

/-- Complementing both bits preserves the full bit lost under erasure. -/
theorem bitFlip_preserves_one_bit :
    extendedKL (outputMass_isProbabilityOn trueBit_isProbabilityOn
        (deterministicRows_isProbabilityOn Equiv.boolNot))
      (outputMass_isProbabilityOn fairBit_isProbabilityOn
        (deterministicRows_isProbabilityOn Equiv.boolNot)) = 1 :=
  (extendedKL_bijective_recoding Equiv.boolNot trueBit_isProbabilityOn fairBit_isProbabilityOn).trans
    extendedKL_trueBit_fairBit

end BinaryErasure

end

end DDF.Interop.MathlibKLDataProcessing
