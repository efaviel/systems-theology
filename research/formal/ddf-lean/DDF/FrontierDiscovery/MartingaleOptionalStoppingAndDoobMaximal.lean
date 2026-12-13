import DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

/-!
# Optional stopping, running maxima, and sequential likelihood ratios

A bounded stopping time preserves the mean of a martingale. Stopping a
submartingale at its first crossing gives a bound on its running maximum.
For two probability laws, the density on the currently observable events
is a likelihood ratio. Under the null law its crossing probability is
controlled even when monitoring continues indefinitely.
-/

namespace DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal

open MeasureTheory Filter
open DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
variable {μ : Measure Ω} {M : ℕ → Ω → ℝ}

/-- Exact mean preservation for a stopping time bounded by a deterministic horizon. -/
theorem bounded_optional_stopping [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {N : ℕ} (hb : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue M τ ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have hzero := isStoppingTime_const ℱ (0 : ℕ)
  have hle : (fun _ : Ω ↦ ((0 : ℕ) : WithTop ℕ)) ≤ τ := fun _ ↦ bot_le
  have lower := hM.submartingale.expected_stoppedValue_mono hzero hτ hle hb
  have upper := hM.neg.submartingale.expected_stoppedValue_mono hzero hτ hle hb
  rw [stoppedValue_const] at lower upper
  refine le_antisymm ?_ lower
  simpa only [stoppedValue_neg, Pi.neg_apply, integral_neg, neg_le_neg_iff] using upper

/-- On finitely many worlds an everywhere finite stopping rule has a common bound. -/
theorem finite_optional_stopping [Finite Ω] [IsFiniteMeasure μ] (hM : Martingale M ℱ μ)
    (τ : Ω → ℕ) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ))) :
    ∫ ω, M (τ ω) ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  obtain ⟨N, hN⟩ := Finite.bddAbove_range τ
  exact bounded_optional_stopping hM hτ (N := N)
    (fun ω ↦ WithTop.coe_le_coe.mpr (hN ⟨ω, rfl⟩))

/-- The largest observation from time zero through time `N`, inclusive. -/
def runningMax (M : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ M k ω)

theorem le_runningMax_iff {c : ℝ} {N : ℕ} {ω : Ω} :
    c ≤ runningMax M N ω ↔ ∃ k ≤ N, c ≤ M k ω := by
  simp [runningMax, Finset.le_sup'_iff]

/-- Doob's inequality for a submartingale whose terminal value is almost surely
nonnegative. The threshold may be attained exactly, including at time zero. -/
theorem doob_maximal_inequality [IsFiniteMeasure μ] (hM : Submartingale M ℱ μ)
    (N : ℕ) (hN : 0 ≤ᵐ[μ] M N) (c : ℝ) :
    c * μ.real {ω | c ≤ runningMax M N ω} ≤ ∫ ω, M N ω ∂μ := by
  classical
  let A := {ω | c ≤ runningMax M N ω}
  let τ (ω : Ω) : WithTop ℕ := (hittingBtwn M (Set.Ici c) 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ := hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn
    measurableSet_Ici
  have hb (ω : Ω) : τ ω ≤ N := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_range_sup'' fun k _ ↦ (hM.stronglyMeasurable k).measurable.le (ℱ.le k))
  have hit (ω : Ω) : ω ∈ A ↔ ∃ k ∈ Set.Icc 0 N, M k ω ∈ Set.Ici c := by
    simp only [A, Set.mem_ofPred_eq, le_runningMax_iff, Set.mem_Icc, Nat.zero_le,
      true_and, Set.mem_Ici]
  have dominates : A.indicator (fun _ ↦ c) ≤ᵐ[μ] stoppedValue M τ := by
    filter_upwards [hN] with ω hω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      exact stoppedValue_hittingBtwn_mem ((hit ω).mp h)
    · rw [Set.indicator_of_notMem h]
      have miss := mt (hit ω).mpr h
      change 0 ≤ M (hittingBtwn M (Set.Ici c) 0 N ω) ω
      simpa only [hittingBtwn, ite_eq_right miss, Pi.zero_apply] using hω
  calc
    c * μ.real A = ∫ ω, A.indicator (fun _ ↦ c) ω ∂μ := by
      rw [integral_indicator_const c hA, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, stoppedValue M τ ω ∂μ :=
      integral_mono_ae ((integrable_const c).indicator hA) (hM.integrable_stoppedValue hτ hb)
        dominates
    _ ≤ ∫ ω, M N ω ∂μ :=
      hM.expected_stoppedValue_mono hτ (isStoppingTime_const ℱ N) hb (fun _ ↦ le_rfl)

/-- The alternative-to-null density after restricting both laws to the evidence at time `k`. -/
def likelihoodRatio (P₀ P₁ : Measure Ω) (ℱ : Filtration ℕ m) (k : ℕ) (ω : Ω) : ℝ :=
  ((P₁.trim (ℱ.le k)).rnDeriv (P₀.trim (ℱ.le k)) ω).toReal

variable {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

private theorem likelihoodRatio_eq_forecast (hac : P₁ ≪ P₀) (k : ℕ) :
    likelihoodRatio P₀ P₁ ℱ k =ᵐ[P₀]
      forecast P₀ ℱ (fun ω ↦ (P₁.rnDeriv P₀ ω).toReal) k :=
  ae_of_ae_trim (ℱ.le k) (toReal_rnDeriv_trim (ℱ.le k) hac)

/-- Densities on successive evidence sigma algebras form a martingale under the null. -/
theorem likelihoodRatio_martingale (hac : P₁ ≪ P₀) :
    Martingale (likelihoodRatio P₀ P₁ ℱ) ℱ P₀ := by
  have h := (doob_rational_belief_martingale P₀ ℱ
    (Measure.integrable_toReal_rnDeriv (μ := P₁) (ν := P₀))).1
  exact h.congr (fun k ↦ (Measure.measurable_rnDeriv (P₁.trim (ℱ.le k))
    (P₀.trim (ℱ.le k))).ennreal_toReal.stronglyMeasurable)
    (fun k ↦ (likelihoodRatio_eq_forecast hac k).symm)

/-- Integrating the Bayes factor on an observable event recovers its alternative probability. -/
theorem setIntegral_likelihoodRatio (hac : P₁ ≪ P₀) (k : ℕ) {s : Set Ω}
    (hs : MeasurableSet[ℱ k] s) :
    ∫ ω in s, likelihoodRatio P₀ P₁ ℱ k ω ∂P₀ = P₁.real s := by
  calc
    _ = ∫ ω in s, forecast P₀ ℱ (fun x ↦ (P₁.rnDeriv P₀ x).toReal) k ω ∂P₀ :=
      integral_congr_ae (ae_restrict_of_ae (likelihoodRatio_eq_forecast hac k))
    _ = ∫ ω in s, (P₁.rnDeriv P₀ ω).toReal ∂P₀ :=
      setIntegral_condExp (ℱ.le k) Measure.integrable_toReal_rnDeriv hs
    _ = _ := Measure.setIntegral_toReal_rnDeriv hac s

/-- Ville's bound through a fixed horizon, for any positive significance level. -/
theorem ville_bayesFactor_finite (hac : P₁ ≪ P₀) {α : ℝ} (hα : 0 < α) (N : ℕ) :
    P₀.real {ω | 1 / α ≤ runningMax (likelihoodRatio P₀ P₁ ℱ) N ω} ≤ α := by
  have mean : ∫ ω, likelihoodRatio P₀ P₁ ℱ N ω ∂P₀ = 1 := by
    simpa using setIntegral_likelihoodRatio (ℱ := ℱ) hac N MeasurableSet.univ
  have bound := doob_maximal_inequality (likelihoodRatio_martingale (ℱ := ℱ) hac).submartingale
    N (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (1 / α)
  simpa only [mean, one_div, inv_mul_le_iff₀ hα, mul_one] using bound

/-- Ville's bound for ever reaching the threshold, with no monitoring deadline. -/
theorem ville_bayesFactor_anytime (hac : P₁ ≪ P₀) {α : ℝ} (hα : 0 < α) :
    P₀.real {ω | ∃ k, 1 / α ≤ likelihoodRatio P₀ P₁ ℱ k ω} ≤ α := by
  let A (N : ℕ) := {ω | 1 / α ≤ runningMax (likelihoodRatio P₀ P₁ ℱ) N ω}
  have inc : Monotone A := by
    intro i j hij ω hω
    obtain ⟨k, hk, hit⟩ := le_runningMax_iff.mp hω
    exact le_runningMax_iff.mpr ⟨k, hk.trans hij, hit⟩
  have union : {ω | ∃ k, 1 / α ≤ likelihoodRatio P₀ P₁ ℱ k ω} = ⋃ N, A N := by
    ext ω
    constructor
    · rintro ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, le_runningMax_iff.mpr ⟨k, le_rfl, hk⟩⟩
    · intro hω
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hω
      obtain ⟨k, _, hk⟩ := le_runningMax_iff.mp hN
      exact ⟨k, hk⟩
  apply ENNReal.toReal_le_of_le_ofReal hα.le
  rw [union, inc.measure_iUnion]
  exact iSup_le fun N ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P₀ (A N)) hα.le).mpr
    (ville_bayesFactor_finite (ℱ := ℱ) hac hα N)

end

end DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal
