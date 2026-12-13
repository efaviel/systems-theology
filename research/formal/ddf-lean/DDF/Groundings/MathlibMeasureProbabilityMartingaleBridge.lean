import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Average
import DDF.Interop.StochasticMartingaleEpistemics

/-!
# Rational belief along a filtration

An integrable payoff determines a forecast at each evidence time by conditional
expectation. Its unconditional mean always equals the mean of the payoff.
Locally, integrating a later forecast over any event observable earlier gives
the integral of the payoff on that event. This local identity also characterizes
the forecast among integrable, adapted processes, up to almost sure equality.

For a binary hypothesis the payoff is its truth indicator. The resulting
martingale recovers both the finite horizon belief process and the posterior
table of a finite experiment. On each observable cell the table entry is the
average of every later forecast. When a signal generates the entire evidence
at a time, the forecast itself equals the Bayesian posterior on supported fibers.
-/

namespace DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

noncomputable section

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ι m)

/-- The forecast of a real payoff given all evidence available at time `i`. -/
def forecast (X : Ω → ℝ) (i : ι) : Ω → ℝ := μ[X | ℱ i]

/-- Doob's martingale for a terminal payoff, with global and local conservation.
The index may be infinite and need only be preordered. In particular, the
payoff need not be observable at any particular time in the filtration. -/
theorem doob_rational_belief_martingale {X : Ω → ℝ} (hX : Integrable X μ) :
    Martingale (forecast μ ℱ X) ℱ μ ∧
    (∀ i, ∫ ω, forecast μ ℱ X i ω ∂μ = ∫ ω, X ω ∂μ) ∧
    ∀ {i j : ι}, i ≤ j → ∀ {s : Set Ω}, MeasurableSet[ℱ i] s →
      ∫ ω in s, forecast μ ℱ X j ω ∂μ = ∫ ω in s, X ω ∂μ := by
  have hM : Martingale (forecast μ ℱ X) ℱ μ := martingale_condExp X ℱ μ
  refine ⟨hM, fun i ↦ integral_condExp (ℱ.le i), ?_⟩
  intro i j hij s hs
  calc
    _ = ∫ ω in s, forecast μ ℱ X i ω ∂μ := (hM.setIntegral_eq hij hs).symm
    _ = ∫ ω in s, X ω ∂μ := setIntegral_condExp (ℱ.le i) hX hs

/-- Even after conditioning on the earlier evidence, the signed revision
from `i` to `j` has zero mean. -/
theorem condExp_forecast_revision {X : Ω → ℝ} (hX : Integrable X μ) {i j : ι}
    (hij : i ≤ j) :
    μ[forecast μ ℱ X j - forecast μ ℱ X i | ℱ i] =ᵐ[μ] 0 := by
  have hM := (doob_rational_belief_martingale μ ℱ hX).1
  calc
    _ =ᵐ[μ] μ[forecast μ ℱ X j | ℱ i] - μ[forecast μ ℱ X i | ℱ i] :=
      condExp_sub (hM.integrable j) (hM.integrable i) _
    _ =ᵐ[μ] forecast μ ℱ X i - forecast μ ℱ X i :=
      (hM.condExp_ae_eq hij).sub (hM.condExp_ae_eq (le_refl i))
    _ = 0 := sub_self _

/-- Local calibration suffices to identify a reported process and to certify it
as a martingale. Each time has its own exceptional null set. -/
theorem martingale_of_calibrated_reports {X : Ω → ℝ} (hX : Integrable X μ)
    {R : ι → Ω → ℝ} (adapted : StronglyAdapted ℱ R)
    (integrable : ∀ i, Integrable (R i) μ)
    (calibrated : ∀ i (s : Set Ω), MeasurableSet[ℱ i] s →
      ∫ ω in s, R i ω ∂μ = ∫ ω in s, X ω ∂μ) :
    Martingale R ℱ μ ∧ ∀ i, R i =ᵐ[μ] forecast μ ℱ X i := by
  have identifies (i : ι) : R i =ᵐ[μ] forecast μ ℱ X i :=
    ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) hX
      (fun _ _ _ ↦ (integrable i).integrableOn)
      (fun s hs _ ↦ calibrated i s hs) (adapted i).aestronglyMeasurable
  exact ⟨(martingale_condExp X ℱ μ).congr adapted (fun i ↦ (identifies i).symm),
    identifies⟩

section Hypothesis

/-- The forecast of the indicator of a hypothesis is its posterior belief. -/
abbrev eventBelief (H : Set Ω) := forecast μ ℱ (H.indicator (1 : Ω → ℝ))

variable {H : Set Ω}

/-- Event beliefs are an official martingale with mean equal to the prior.
Their integral on earlier evidence is the joint probability with that evidence. -/
theorem event_belief_martingale (hH : MeasurableSet H) :
    Martingale (eventBelief μ ℱ H) ℱ μ ∧
    (∀ i, ∫ ω, eventBelief μ ℱ H i ω ∂μ = μ.real H) ∧
    ∀ {i j : ι}, i ≤ j → ∀ {s : Set Ω}, MeasurableSet[ℱ i] s →
      ∫ ω in s, eventBelief μ ℱ H j ω ∂μ = μ.real (H ∩ s) := by
  have hX : Integrable (H.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hH
  obtain ⟨hM, hmean, hlocal⟩ := doob_rational_belief_martingale μ ℱ hX
  refine ⟨hM, fun i ↦ (hmean i).trans (integral_indicator_one hH), ?_⟩
  intro i j hij s hs
  refine (hlocal hij hs).trans ?_
  rw [integral_indicator_one hH, measureReal_restrict_apply hH]

/-- At each time the posterior is almost surely a probability. -/
theorem event_belief_mem_unit (hH : MeasurableSet H) (i : ι) :
    ∀ᵐ ω ∂μ, eventBelief μ ℱ H i ω ∈ Set.Icc (0 : ℝ) 1 := by
  let X := H.indicator (1 : Ω → ℝ)
  have hX : Integrable X μ := (integrable_const (1 : ℝ)).indicator hH
  have bounds (ω : Ω) : X ω ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : ω ∈ H <;> simp [X, h]
  have lower : 0 ≤ᵐ[μ] μ[X | ℱ i] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ (bounds ω).1)
  have upper : μ[X | ℱ i] ≤ᵐ[μ] μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ i] :=
    condExp_mono hX (integrable_const 1) (Eventually.of_forall fun ω ↦ (bounds ω).2)
  rw [condExp_const (ℱ.le i)] at upper
  filter_upwards [lower, upper] with ω hl hu using ⟨hl, hu⟩

/-- Once evidence reveals the hypothesis, all later forecasts equal its
indicator. Strong measurability gives equality for the chosen version. -/
theorem event_belief_of_revealed {i j : ι} (hij : i ≤ j) (hH : MeasurableSet[ℱ i] H) :
    eventBelief μ ℱ H j = H.indicator (1 : Ω → ℝ) := by
  have hHj := ℱ.mono hij H hH
  exact condExp_of_stronglyMeasurable (ℱ.le j) (stronglyMeasurable_const.indicator hHj)
    ((integrable_const (1 : ℝ)).indicator (ℱ.le j H hHj))

/-- Evidence independent of a sigma algebra containing the hypothesis leaves
the posterior equal almost surely to its prior. -/
theorem event_belief_of_independent {mH : MeasurableSpace Ω} (hmH : mH ≤ m)
    (hH : MeasurableSet[mH] H) (i : ι) (hind : Indep mH (ℱ i) μ) :
    eventBelief μ ℱ H i =ᵐ[μ] fun _ ↦ μ.real H := by
  have hmeas : StronglyMeasurable[mH] (H.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hH
  have h := condExp_indep_eq hmH (ℱ.le i) hmeas hind
  simpa only [eventBelief, forecast, integral_indicator_one (hmH H hH)] using h

/-- Averaging the later posterior over established evidence recovers ordinary
conditional probability. Both sides are defined to be zero on a null cell. -/
theorem cellAverage_eq_conditionalProbability (hH : MeasurableSet H) {i j : ι}
    (hij : i ≤ j) {s : Set Ω} (hs : MeasurableSet[ℱ i] s) :
    ⨍ ω in s, eventBelief μ ℱ H j ω ∂μ = (μ[H | s]).toReal := by
  rw [setAverage_eq, (event_belief_martingale μ ℱ hH).2.2 hij hs,
    cond_apply (ℱ.le i s hs), ENNReal.toReal_mul, ENNReal.toReal_inv,
    smul_eq_mul, Set.inter_comm H s]
  rfl

/-- If the observed signal generates the evidence, the posterior is constant
on each signal fiber. On a supported fiber its value at every world is the
conditional probability obtained by restricting to that fiber. -/
theorem event_belief_on_signal_fiber {E : Type*} [mE : MeasurableSpace E]
    [MeasurableSingletonClass E] (signal : Ω → E) (i : ι)
    (hinfo : ℱ i = mE.comap signal) (hH : MeasurableSet H) (ω : Ω)
    (supported : μ (signal ⁻¹' {signal ω}) ≠ 0) :
    eventBelief μ ℱ H i ω = (μ[H | signal ⁻¹' {signal ω}]).toReal := by
  let s := signal ⁻¹' {signal ω}
  let B := eventBelief μ ℱ H i
  have hs : MeasurableSet[ℱ i] s := by
    rw [hinfo]
    exact (comap_measurable signal) (measurableSet_singleton _)
  have hB : StronglyMeasurable[mE.comap signal] B := by
    rw [← hinfo]
    exact (event_belief_martingale μ ℱ hH).1.stronglyMeasurable i
  calc
    B ω = ⨍ _ in s, B ω ∂μ := (setAverage_const supported (measure_ne_top μ s) _).symm
    _ = ⨍ x in s, B x ∂μ := setAverage_congr_fun (ℱ.le i s hs)
      (Eventually.of_forall fun x hx ↦ (hB.factorsThrough (show signal x = signal ω from hx)).symm)
    _ = _ := cellAverage_eq_conditionalProbability μ ℱ hH (le_refl i) hs

end Hypothesis

section FiniteExperiments

open DDF.Interop.StochasticMartingaleEpistemics

/-- The existing finite horizon process inherits the characterization by local
calibration: its later revisions have zero conditional mean, and any integrable
adapted report with the same joint probabilities agrees with it almost surely. -/
theorem finite_horizon_revision_and_uniqueness {n : ℕ}
    (ℱn : Filtration (Fin (n + 1)) m) {H : Set Ω} (hH : MeasurableSet H)
    {R : Fin (n + 1) → Ω → ℝ} (had : StronglyAdapted ℱn R)
    (hint : ∀ i, Integrable (R i) μ)
    (hcal : ∀ i (s : Set Ω), MeasurableSet[ℱn i] s →
      ∫ ω in s, R i ω ∂μ = μ.real (H ∩ s)) :
    (∀ {i j : Fin (n + 1)}, i ≤ j →
      μ[beliefProcess μ ℱn H j - beliefProcess μ ℱn H i | ℱn i] =ᵐ[μ] 0) ∧
    ∀ i, R i =ᵐ[μ] beliefProcess μ ℱn H i := by
  have hX : Integrable (H.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hH
  refine ⟨fun hij ↦ condExp_forecast_revision μ ℱn hX hij, ?_⟩
  apply (martingale_of_calibrated_reports μ ℱn hX had hint ?_).2
  intro i s hs
  rw [hcal i s hs, integral_indicator_one hH, measureReal_restrict_apply hH]

variable {E : Type*} [Fintype E] {H : Set Ω} {i j : ι}
variable (cell : E → Set Ω) (observed : ∀ e, MeasurableSet[ℱ i] (cell e))
    (apart : Pairwise fun e f ↦ Disjoint (cell e) (cell f)) (cover : ⋃ e, cell e = Set.univ)

/-- The finite posterior table is obtained by averaging the later
measure-theoretic forecast separately on each observed cell. -/
theorem partition_posterior_eq_cellAverage (hH : MeasurableSet H) (hij : i ≤ j) (e : E) :
    (partitionExperiment μ H cell (fun a ↦ ℱ.le i _ (observed a)) apart cover).posterior e =
      ⨍ ω in cell e, eventBelief μ ℱ H j ω ∂μ := by
  rw [partition_posterior]
  exact (cellAverage_eq_conditionalProbability μ ℱ hH hij (observed e)).symm

/-- Summing the cell averages with the experiment's weights recovers both its
prior and the integral of the official forecast. Null signals contribute zero. -/
theorem partition_mean_eq_forecast_integral (hH : MeasurableSet H) (hij : i ≤ j) :
    let T := partitionExperiment μ H cell (fun a ↦ ℱ.le i _ (observed a)) apart cover
    T.mean (fun e ↦ ⨍ ω in cell e, eventBelief μ ℱ H j ω ∂μ) = T.prior ∧
    T.prior = ∫ ω, eventBelief μ ℱ H j ω ∂μ := by
  intro T
  have htable : (fun e ↦ ⨍ ω in cell e, eventBelief μ ℱ H j ω ∂μ) = T.posterior :=
    funext fun e ↦ (partition_posterior_eq_cellAverage μ ℱ cell observed apart cover hH hij e).symm
  refine ⟨htable ▸ T.mean_posterior, ?_⟩
  exact (partition_prior μ H cell _ apart cover hH).trans
    ((event_belief_martingale μ ℱ hH).2.1 j).symm

open DDF.Foundations.InformationAndCoding (brierLoss)

/-- The Brier gain from recording the partition is the weighted squared
deviation of the cell averages of any later belief from the original prior.
Thus the finite experiment can be scored directly from the martingale. -/
theorem partition_brier_gain (hH : MeasurableSet H) (hij : i ≤ j) :
    let T := partitionExperiment μ H cell (fun a ↦ ℱ.le i _ (observed a)) apart cover
    brierLoss (μ.real H) (μ.real H) - T.risk T.posterior =
      T.mean (fun e ↦ ((⨍ ω in cell e, eventBelief μ ℱ H j ω ∂μ) - μ.real H) ^ 2) := by
  intro T
  have hprior : T.prior = μ.real H := partition_prior μ H cell _ apart cover hH
  rw [← hprior, T.value_of_information]
  apply congrArg T.mean
  funext e
  rw [← partition_posterior_eq_cellAverage μ ℱ cell observed apart cover hH hij e]

/-- The improvement is strict precisely when some positive-mass cell has a
later mean forecast different from the prior. A difference confined to a null
cell is immaterial to the score. -/
theorem partition_risk_lt_prior_iff (hH : MeasurableSet H) (hij : i ≤ j) :
    let T := partitionExperiment μ H cell (fun a ↦ ℱ.le i _ (observed a)) apart cover
    T.risk T.posterior < brierLoss (μ.real H) (μ.real H) ↔
      ∃ e, 0 < μ.real (cell e) ∧ (⨍ ω in cell e, eventBelief μ ℱ H j ω ∂μ) ≠ μ.real H := by
  intro T
  have hprior : T.prior = μ.real H := partition_prior μ H cell _ apart cover hH
  rw [← hprior, T.positive_value_of_information]
  change (∃ e, 0 < T.mass e ∧ T.posterior e ≠ T.prior) ↔ _
  apply exists_congr
  intro e
  rw [← partition_posterior_eq_cellAverage μ ℱ cell observed apart cover hH hij e]
  rfl

end FiniteExperiments

end

end DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge
