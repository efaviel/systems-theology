/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.FrontierDiscovery.GeneralDPDeterrenceAndPartialVestingEscrow
import DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
import DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
import DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
import DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage
import DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Gaussian Differential Privacy Tradeoff Dominance, Computational Oversight Walls, and Stopped e-BH Governance

Within **systems theology**, this module presents a
cross-layer formal synthesis establishing four structural boundaries across statistical privacy,
algorithmic incompleteness, meta-complexity, and anytime-valid multi-docket governance.

## For Mathematical & Formal-Methods Researchers

- **Low-False-Alarm `μ`-GDP Dominance & Adaptive Pythagorean Composition:** Proves that
  `gaussianTradeoff μ` keeps zero failure mass at `α = 0` with unbounded right-hand slope,
  beats every finite pure `s`-DP audit in power and forgiving-deterrence capacity on an
  explicit interval `(0, α₀]`, composes adaptively as `√(∑ (μ i)^2)` (contrasted against
  linear `k * ε`), separates designer-chosen alarms (`16 / 21`) from fixed two-copy RR
  sensors (`16 / 33`), and proves complete, sound zero-knowledge audits cannot satisfy `μ`-GDP.
- **Quantitative Chaitin & MCSP-vs-PRF Oversight Ceilings:** Proves a universal machine-only
  constant `c₀(U)` capping every sound c.e. hosted complexity auditor linearly at `L_A + c₀(U)`
  (`quantitative_chaitin_oversight_ceiling`), and proves via Shannon counting that any
  nonuniform size-`T` MCSP simplicity auditor over `2^m`-bit truth tables breaks every
  low-circuit-complexity PRF within the same budget `T` with advantage `> 1 - 2^(-m) ≥ 1 / 2`.
- **Stopped e-BH Multi-Docket FDR Control & Exact `k = 10` Clinical-ZK Operating Point:**
  Proves expected false-unlock FDR control `≤ (#trueNulls / #ι) * α ≤ α` under arbitrary
  dependence across dockets and bounded stopping times, and computes the exact horizon-capped
  first-hitting clinical-ZK operating point (`611 / 102400` false alarm, power `1`). Certified
  with 7 pruned transfers, a monomorphic master theorem, and four `#ddf_witness`es.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Operationalizes Rules 6, 7, and 9 across technical AI
  oversight and institutional auditing: algorithmic oversight has provable information-theoretic
  and Chaitin complexity walls beyond which no fixed automated auditor can certify truth
  exhaustively; responsible governance therefore combines mathematically valid anytime stopping
  rules (`e-BH`), calibrated privacy-deterrence tradeoffs, and non-delegable human watchfulness.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, refusing to abdicate moral
  oversight to opaque automated judges while exercising disciplined, alert stewardship resonates
  with Genesis 1:26-28 and 2:15 (human stewardship responsibility), Psalm 8:4-6 (entrusted
  creaturely vocation), Ezekiel 33:1-9 (non-delegable watchman vigilance), and Matthew 25:14-30
  (accountable stewardship under finite knowledge and real risk).
- **Epistemic Boundary:** The kernel verifies exact statistical, computability, circuit-counting,
  and martingale-stopping theorems; real-world oversight architectures still require continual
  empirical red-teaming and institutional accountability.

## Detailed Technical Inventory

1. **Three-way low-false-alarm `μ`-GDP dominance, adaptive Pythagorean composition, and fixed-vs-optimal
   sensor separation**:
   - Formalizes hypothesis-testing tradeoff functions `tradeoff P Q α`, the standard normal CDF `Φ`
     and inverse quantile `ΦInv`, and the Gaussian tradeoff curve `gaussianTradeoff μ α`.
   - Proves that for every `μ > 0` and every finite pure-DP factor `s ≥ 1`, `gaussianTradeoff μ`
     keeps zero failure mass at `α = 0` (`gaussianTradeoff μ 0 = 1`, whereas approximate `(s, e)`-DP
     with `e > 0` permits positive failure mass), has right-hand slope tending to `-∞` at `α = 0`
     (hence is non-Lipschitz on `[0, 1]`), and yields a certified `μ`-GDP binary audit
     (`IsBinaryAuditGDP μ (gdpBinaryAudit μ a)`) that strictly beats every pure `s`-DP audit in
     detection power (`s * α < (s + 1) * α ≤ 1 - gaussianTradeoff μ α`) and forgiving-deterrence
     capacity on the explicit sufficient low-false-alarm interval `(0, α₀]`.
   - Proves `k`-fold adaptive Pythagorean Gaussian composition (`√(∑ i, (μ i)^2)` and `√k * μ` for
     homogeneous rounds), compares the resulting `√k * μ` parameter numerically against linear
     `k * ε` accounting, and proves that complete, sound zero-knowledge audits (`β = 1, α < 1`)
     cannot satisfy `μ`-GDP for any `μ ≥ 0`.
   - Proves at privacy factor `s = 9` and false-alarm cap `a = 1 / 10` on `witnessGame` that
     designer-chosen binary alarms achieve exact capacity `16 / 21`, whereas fixed two-copy
     randomized-response composition caps strictly lower at `16 / 33` (`16 / 33 < 16 / 21`).
2. **Quantitative Chaitin oversight ceiling**:
   - Collides hosted computation (`HostOutputsHighComplexity`) and Kolmogorov incompressibility
     with a parameter-free universal Berry search machine, proving that for each universal machine
     `U` there is a constant `c₀` depending only on `U` (independent of host and auditor) such that
     every sound computably enumerable complexity-certifying auditor of description length `L_A`
     hits an explicit linear ceiling `C_A = L_A + c₀` above which it can certify neither raw string
     complexity nor hosted high-complexity outputs, despite infinitely many strings and hosted
     programs exceeding `C_A`.
3. **MCSP simplicity-auditor vs. full-truth-table nonuniform PRF natural-proofs collapse**:
   - Formalizes straight-line fan-in-2 Boolean circuits, exact truth-table `CircuitSize`, Shannon
     counting showing that high-complexity truth tables (`> s_thresh`) exceed fraction `1 - 2^(-m)`
     of all `2^(2^m)` Boolean functions, nonuniform MCSP auditors over `2^m`-bit truth tables
     within circuit budget `T`, and full-truth-table nonuniform `(T, ε)`-secure pseudorandom
     function families, proving that any MCSP auditor within truth-table circuit budget `T` breaks
     every low-circuit-complexity PRF against the same preserved budget `T` with distinguishing
     advantage `> 1 - 2^(-m) ≥ 1 / 2`.
4. **Stopped e-BH multi-docket governance FDR control and exact clinical-ZK operating point**:
   - Formalizes composite-null e-variables, composite-null e-processes, martingale-to-e-process
     embedding, and the Wang-Ramdas e-BH step-up procedure over finite docket sets `ι` with
     arbitrarily dependent bounded stopping times `τ : ι → Ω → ℕ`, proving expected false-unlock
     control `fdr ≤ (#(trueNulls H μ) / #ι) * α ≤ α` under arbitrary dependence across dockets
     and stopping times.
   - Computes and certifies the exact horizon-capped first-hitting clinical-ZK operating point at
     `k = 10` (`1 / 200 + 99 / 102400 = 611 / 102400` false-alarm mass, power `1`, and first-hit
     minimality) via finite prefix probabilities.

## Attribution

Parts of this module adapt self-contained proof architectures from Apache-2.0 licensed formalization
libraries:
- Google DeepMind `formal-papers` (Copyright 2026 Google LLC, Apache License 2.0):
  `PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.{Defs,Tradeoff,Gaussian,Composition,Holder}`,
  `PaperLib.Computability.KolmogorovComplexity.Incompleteness`,
  `PaperLib.Statistics.Confidence.AnytimeValid.VilleEProcesses`, and
  `PaperLib.Statistics.MultipleTesting.EValue`.
- `pequalnp-proofs` (Apache License 2.0):
  `PEqualNP.MetaComplexity.{L037,Helpers.Counting,Helpers.Natural,Helpers.NaturalAll}`.
-/

namespace DDF.UnifiedReality.MindBioAndFormation.GaussianDPTradeoffAndOversightWalls

open scoped BigOperators NNReal ENNReal Topology Classical
open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

/-! ## Section 1: Three-Way Low-False-Alarm μ-GDP Dominance, Adaptive Pythagorean Composition, and Sensor Gap -/

section GaussianDPTradeoff

open DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence (Move)
open DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
open DDF.FrontierDiscovery.GeneralDPDeterrenceAndPartialVestingEscrow
open DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
open DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs

/-- A measurable randomized hypothesis test taking values in `[0, 1]`. -/
def IsRandomizedTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1

/-- Expected rejection probability (power or Type-I error) of a randomized test `φ` under `P`.
Intended for `IsRandomizedTest φ` and probability measures `[IsProbabilityMeasure P]`; outside that
domain (for instance, non-integrable `φ` under an infinite measure), Lean's Bochner integral
defaults to `0` and loses its probability interpretation. -/
def testPower {X : Type*} [MeasurableSpace X] (φ : X → ℝ) (P : Measure X) : ℝ :=
  ∫ x, φ x ∂P

private lemma isRandomizedTest_const {X : Type*} [MeasurableSpace X] {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : IsRandomizedTest (fun _ : X => c) :=
  ⟨measurable_const, fun _ => hc⟩

private lemma isRandomizedTest_indicator_one {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : IsRandomizedTest (s.indicator (1 : X → ℝ)) := by
  refine ⟨measurable_const.indicator hs, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

private lemma IsRandomizedTest.integrable {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (P : Measure X) [IsFiniteMeasure P] : Integrable φ P := by
  refine Integrable.of_bound hφ.1.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hφ.2 x).1], (hφ.2 x).2⟩

private lemma IsRandomizedTest.testPower_nonneg {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (P : Measure X) : 0 ≤ testPower φ P :=
  integral_nonneg fun x => (hφ.2 x).1

private lemma IsRandomizedTest.testPower_le_one {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (P : Measure X) [IsProbabilityMeasure P] : testPower φ P ≤ 1 := by
  have hle : ∫ x, φ x ∂P ≤ ∫ _ : X, (1 : ℝ) ∂P :=
    integral_mono (hφ.integrable P) (integrable_const 1) fun x => (hφ.2 x).2
  simpa [testPower, smul_eq_mul] using hle

private lemma IsRandomizedTest.testPower_mem_Icc {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (P : Measure X) [IsProbabilityMeasure P] :
    testPower φ P ∈ Icc (0 : ℝ) 1 :=
  ⟨hφ.testPower_nonneg P, hφ.testPower_le_one P⟩

private lemma testPower_indicator_one {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) (P : Measure X) :
    testPower (s.indicator (1 : X → ℝ)) P = P.real s := by
  simp [testPower, integral_indicator_one hs]

/-- Hypothesis-testing tradeoff function `T(P, Q)(α)`: infimal Type-II error `1 - E_Q[φ]` over all
randomized tests `φ` with Type-I error `E_P[φ] ≤ α`.
Intended for probability measures `[IsProbabilityMeasure P] [IsProbabilityMeasure Q]` and
`α ∈ [0, 1]`; for `α < 0` the feasible set is empty and `sInf ∅ = 0` in `ℝ`. -/
def tradeoff {X : Type*} [MeasurableSpace X] (P Q : Measure X) (α : ℝ) : ℝ :=
  sInf ((fun φ => 1 - testPower φ Q) '' {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α})

private lemma tradeoff_bddBelow {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure Q] (α : ℝ) :
    BddBelow ((fun φ => 1 - testPower φ Q) '' {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩
  exact sub_nonneg.mpr (hφ.testPower_le_one Q)

theorem tradeoff_le_one_sub_testPower {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure Q] {α : ℝ} {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (hφP : testPower φ P ≤ α) :
    tradeoff P Q α ≤ 1 - testPower φ Q :=
  csInf_le (tradeoff_bddBelow P Q α) ⟨φ, ⟨hφ, hφP⟩, rfl⟩

private lemma tradeoff_self {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff P P α = 1 - α := by
  refine le_antisymm ?_ ?_
  · have hconst := isRandomizedTest_const (X := X) hα
    have hP : testPower (fun _ : X => α) P = α := by simp [testPower]
    simpa [hP] using tradeoff_le_one_sub_testPower P P hconst hP.le
  · refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa [testPower] using hα.1⟩,
      by simp [testPower]⟩ ?_
    rintro _ ⟨φ, ⟨_, hφP⟩, rfl⟩
    linarith

private lemma tradeoff_le_tradeoff_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure Q] {f : X → Y} (hf : Measurable f)
    {α : ℝ} (hα : 0 ≤ α) :
    tradeoff P Q α ≤ tradeoff (P.map f) (Q.map f) α := by
  have _ : IsProbabilityMeasure (Q.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine csInf_le_csInf (tradeoff_bddBelow P Q α)
    ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa [testPower] using hα⟩,
      by simp [testPower]⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  have hcomp : IsRandomizedTest (φ ∘ f) := ⟨hφ.1.comp hf, fun x => hφ.2 (f x)⟩
  have hP : testPower (φ ∘ f) P = testPower φ (P.map f) := by
    simp only [testPower]
    exact (integral_map hf.aemeasurable hφ.1.aestronglyMeasurable).symm
  have hQ : testPower (φ ∘ f) Q = testPower φ (Q.map f) := by
    simp only [testPower]
    exact (integral_map hf.aemeasurable hφ.1.aestronglyMeasurable).symm
  exact ⟨φ ∘ f, ⟨hcomp, hP.symm ▸ hφP⟩, congrArg (1 - ·) hQ⟩

private lemma tradeoff_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure Q] (e : X ≃ᵐ Y) {α : ℝ} (hα : 0 ≤ α) :
    tradeoff (P.map e) (Q.map e) α = tradeoff P Q α := by
  have _ : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine le_antisymm ?_ (tradeoff_le_tradeoff_map P Q e.measurable hα)
  have h := tradeoff_le_tradeoff_map (P.map e) (Q.map e) e.symm.measurable hα
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

/-! ### Standard normal CDF `Φ`, inverse quantile `ΦInv`, and Gaussian tradeoff `G_μ` -/

/-- Standard normal cumulative distribution function `Φ(x) = P(Z ≤ x)` for `Z ~ N(0, 1)`. -/
def Φ (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

private lemma Φ_eq_integral (x : ℝ) :
    Φ x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [Φ, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Iic x)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ =>
    gaussianPDFReal_nonneg 0 1 t)

private lemma Φ_sub_eq_setIntegral_Ioc {x y : ℝ} (hxy : x ≤ y) :
    Φ y - Φ x = ∫ t in Ioc x y, gaussianPDFReal 0 1 t := by
  rw [Φ_eq_integral y, Φ_eq_integral x]
  have huni : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
  have hdisj : Disjoint (Iic x) (Ioc x y) := Set.disjoint_left.mpr fun t ht1 ht2 =>
    not_lt_of_ge (mem_Iic.mp ht1) (mem_Ioc.mp ht2).1
  rw [huni, setIntegral_union hdisj measurableSet_Ioc
    (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn]
  ring

private lemma strictMono_Φ : StrictMono Φ := by
  intro x y hxy
  let M : ℝ := max |x| |y|
  let c : ℝ := gaussianPDFReal 0 1 M
  have hc_pos : 0 < c := gaussianPDFReal_pos 0 1 M one_ne_zero
  have hbound : ∀ t ∈ Ioc x y, c ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    have ht_abs : |t| ≤ M := by
      rw [abs_le]
      have hx : -M ≤ x := by linarith [neg_abs_le x, le_max_left |x| |y|]
      have hy : y ≤ M := (le_abs_self y).trans (le_max_right |x| |y|)
      exact ⟨by linarith [ht.1], ht.2.trans hy⟩
    have hsq : t ^ 2 ≤ M ^ 2 := by
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hM_nn]; exact ht_abs)
    dsimp only [c]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    linarith
  have hint_c : IntegrableOn (fun _ : ℝ => c) (Ioc x y) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hle : ∫ _ in Ioc x y, c ≤ ∫ t in Ioc x y, gaussianPDFReal 0 1 t :=
    setIntegral_mono_on hint_c (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hbound
  have hconst_int : ∫ _ in Ioc x y, c = (y - x) * c := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
  have hpos : 0 < ∫ t in Ioc x y, gaussianPDFReal 0 1 t :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hxy) hc_pos) (hconst_int ▸ hle)
  linarith [Φ_sub_eq_setIntegral_Ioc hxy.le]

private lemma continuous_Φ : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hconst : ∀ y : ℝ, Φ y = Φ x + ∫ t in x..y, gaussianPDFReal 0 1 t := by
    intro y
    rcases le_total x y with hxy | hyx
    · rw [intervalIntegral.integral_of_le hxy, ← Φ_sub_eq_setIntegral_Ioc hxy]; ring
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx,
        ← Φ_sub_eq_setIntegral_Ioc hyx]; ring
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hd : HasDerivAt (fun y => Φ x + ∫ t in x..y, gaussianPDFReal 0 1 t)
      (gaussianPDFReal 0 1 x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hcont_pdf.intervalIntegrable x x)
      (hcont_pdf.stronglyMeasurableAtFilter _ _) hcont_pdf.continuousAt).const_add (Φ x)
  have heq : Φ = fun y => Φ x + ∫ t in x..y, gaussianPDFReal 0 1 t := funext hconst
  rw [heq]
  exact hd.continuousAt

private lemma Φ_pos (x : ℝ) : 0 < Φ x := by
  have hlt := strictMono_Φ (show x - 1 < x by linarith)
  exact lt_of_le_of_lt (cdf_nonneg _ (x - 1)) hlt

private lemma Φ_lt_one (x : ℝ) : Φ x < 1 := by
  have hlt := strictMono_Φ (show x < x + 1 by linarith)
  exact lt_of_lt_of_le hlt (cdf_le_one _ (x + 1))

private lemma Φ_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hmeas_neg : Measurable (fun t : ℝ => -t) := measurable_neg
  have hpre : (fun t : ℝ => -t) ⁻¹' Iic (-x) = Ici x := by
    ext t; simp
  have h1 : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
    conv_lhs => rw [← hmap]
    rw [measureReal_def, Measure.map_apply hmeas_neg measurableSet_Iic, hpre, ← measureReal_def]
  have h_atom_real : (gaussianReal 0 1).real {x} = 0 := by
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [measureReal_def, measure_singleton x, ENNReal.toReal_zero]
  have hcompl : (gaussianReal 0 1).real (Ici x) = 1 - (gaussianReal 0 1).real (Iio x) := by
    rw [show Ici x = (Iio x)ᶜ from Set.compl_Iio.symm, measureReal_compl measurableSet_Iio,
      probReal_univ]
  have hiic : (gaussianReal 0 1).real (Iio x) = (gaussianReal 0 1).real (Iic x) := by
    have huni : Iic x = Iio x ∪ {x} := Iio_union_right.symm
    have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
    rw [huni, measureReal_union hdisj (measurableSet_singleton x), h_atom_real, add_zero]
  rw [Φ, Φ, cdf_eq_real, cdf_eq_real, h1, hcompl, hiic]

private lemma gaussianReal_real_Ioi (m : ℝ) (t : ℝ) :
    (gaussianReal m 1).real (Ioi t) = Φ (m - t) := by
  have hmap : (gaussianReal 0 1).map (fun x => x + m) = gaussianReal m 1 := by
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) m
  have hpre : (fun x : ℝ => x + m) ⁻¹' Ioi t = Ioi (t - m) := by
    ext x; simp
  rw [← hmap, measureReal_def, Measure.map_apply (measurable_add_const m) measurableSet_Ioi,
    hpre, ← measureReal_def]
  rw [show Ioi (t - m) = (Iic (t - m))ᶜ from Set.compl_Iic.symm,
    measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, ← Φ, ← Φ_neg]
  congr 1
  ring

private lemma exists_Φ_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∃ x : ℝ, Φ x = p := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (Iio_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (Ioi_mem_nhds hp.2)).exists
  have hab : a ≤ b := by
    by_contra hlt
    have h1 := strictMono_Φ (lt_of_not_ge hlt)
    have ha' : Φ a < p := ha
    have hb' : p < Φ b := hb
    linarith
  have hmem : p ∈ Icc (Φ a) (Φ b) := ⟨(mem_Iio.mp ha).le, (mem_Ioi.mp hb).le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab continuous_Φ.continuousOn hmem
  exact ⟨x, hx⟩

/-- Standard normal quantile function `ΦInv(p) = Φ⁻¹(p)` on `(0, 1)`, defaulting to `0` outside. -/
def ΦInv (p : ℝ) : ℝ :=
  if h : p ∈ Ioo (0 : ℝ) 1 then Classical.choose (exists_Φ_eq h) else 0

private lemma Φ_ΦInv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : Φ (ΦInv p) = p := by
  simp only [ΦInv, hp, ↓reduceDIte]
  exact Classical.choose_spec (exists_Φ_eq hp)

private lemma ΦInv_Φ (x : ℝ) : ΦInv (Φ x) = x := by
  have hx : Φ x ∈ Ioo (0 : ℝ) 1 := ⟨Φ_pos x, Φ_lt_one x⟩
  exact strictMono_Φ.injective (Φ_ΦInv hx)

private lemma strictMonoOn_ΦInv : StrictMonoOn ΦInv (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  by_contra hle
  have h1 := strictMono_Φ.monotone (not_lt.mp hle)
  rw [Φ_ΦInv ha, Φ_ΦInv hb] at h1
  linarith

private lemma ΦInv_one_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ΦInv (1 - p) = -ΦInv p := by
  have h1p : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  apply strictMono_Φ.injective
  rw [Φ_ΦInv h1p, Φ_neg, Φ_ΦInv hp]

/-- The Gaussian differential privacy tradeoff function `G_μ(α) = Φ(Φ⁻¹(1 - α) - μ)` on `(0, 1)`,
with boundary values `G_μ(α) = 1` for `α ≤ 0` and `G_μ(α) = 0` for `α ≥ 1`. -/
def gaussianTradeoff (μ α : ℝ) : ℝ :=
  if α ≤ 0 then 1 else if 1 ≤ α then 0 else Φ (ΦInv (1 - α) - μ)

@[simp] theorem gaussianTradeoff_zero (μ : ℝ) : gaussianTradeoff μ 0 = 1 := by
  simp [gaussianTradeoff]

@[simp] theorem gaussianTradeoff_one (μ : ℝ) : gaussianTradeoff μ 1 = 0 := by
  simp [gaussianTradeoff]

theorem gaussianTradeoff_eq_of_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gaussianTradeoff μ α = Φ (ΦInv (1 - α) - μ) := by
  simp [gaussianTradeoff, not_le.mpr hα.1, not_le.mpr hα.2]

theorem one_sub_gaussianTradeoff_eq_of_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - gaussianTradeoff μ α = Φ (ΦInv α + μ) := by
  rw [gaussianTradeoff_eq_of_mem_Ioo μ hα, ΦInv_one_sub hα]
  have h := Φ_neg (ΦInv α + μ)
  have harg : -(ΦInv α + μ) = -ΦInv α - μ := by ring
  linarith [harg ▸ h]

theorem gaussianTradeoff_zero_param {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeoff 0 α = 1 - α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · simp
    · rw [gaussianTradeoff_eq_of_mem_Ioo 0 ⟨hα0, hα1⟩, sub_zero,
        Φ_ΦInv ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩]

theorem gaussianTradeoff_pos_of_lt_one (μ : ℝ) {α : ℝ} (hα : α < 1) :
    0 < gaussianTradeoff μ α := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simp [gaussianTradeoff, hα0]
  · rw [gaussianTradeoff_eq_of_mem_Ioo μ ⟨hα0, hα⟩]
    exact Φ_pos _

theorem gaussianTradeoff_mem_Icc (μ α : ℝ) : gaussianTradeoff μ α ∈ Icc (0 : ℝ) 1 := by
  unfold gaussianTradeoff
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Φ_pos _).le, (Φ_lt_one _).le⟩

theorem gaussianTradeoff_antitone_param (α : ℝ) : Antitone (fun μ => gaussianTradeoff μ α) := by
  intro μ₁ μ₂ hμ
  dsimp only [gaussianTradeoff]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact strictMono_Φ.monotone (sub_le_sub_left hμ _)

/-! ### 1(a). Exact Gaussian Tradeoff and Adaptive Pythagorean `√(∑ μᵢ²)` Composition -/

private def gaussianThresholdTest (a : ℝ) (z : ℝ) : ℝ :=
  if 1 - a < Φ z then 1 else 0

private lemma measurableSet_one_sub_lt_Φ (a : ℝ) :
    MeasurableSet {z : ℝ | 1 - a < Φ z} :=
  measurableSet_lt measurable_const continuous_Φ.measurable

private lemma testPower_gaussianThresholdTest_zero {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    testPower (gaussianThresholdTest a) (gaussianReal 0 1) = a := by
  have hind : gaussianThresholdTest a = {z : ℝ | 1 - a < Φ z}.indicator (1 : ℝ → ℝ) := by
    ext z; simp [gaussianThresholdTest, Set.indicator_apply]
  rw [hind, testPower_indicator_one (measurableSet_one_sub_lt_Φ a)]
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · have hemp : {z : ℝ | 1 - (0 : ℝ) < Φ z} = ∅ := by
      ext z; simp [(Φ_lt_one z).le]
    rw [hemp]; simp
  · rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · have huniv : {z : ℝ | 1 - (1 : ℝ) < Φ z} = univ := by
        ext z; simp [Φ_pos z]
      rw [huniv]; simp
    · set t := ΦInv (1 - a)
      have ht : 1 - a = Φ t := (Φ_ΦInv ⟨sub_pos.mpr ha1, sub_lt_self 1 ha0⟩).symm
      have hset : {z : ℝ | 1 - a < Φ z} = Ioi t := by
        ext z; simp only [mem_ofPred_eq, mem_Ioi, ht]; exact strictMono_Φ.lt_iff_lt
      rw [hset, gaussianReal_real_Ioi 0 t, zero_sub, Φ_neg, ← ht]
      ring

private lemma one_sub_testPower_gaussianThresholdTest (m : ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    1 - testPower (gaussianThresholdTest a) (gaussianReal m 1) = gaussianTradeoff m a := by
  have hind : gaussianThresholdTest a = {z : ℝ | 1 - a < Φ z}.indicator (1 : ℝ → ℝ) := by
    ext z; simp [gaussianThresholdTest, Set.indicator_apply]
  rw [hind, testPower_indicator_one (measurableSet_one_sub_lt_Φ a)]
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · have hemp : {z : ℝ | 1 - (0 : ℝ) < Φ z} = ∅ := by
      ext z; simp [(Φ_lt_one z).le]
    rw [hemp]; simp
  · rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · have huniv : {z : ℝ | 1 - (1 : ℝ) < Φ z} = univ := by
        ext z; simp [Φ_pos z]
      rw [huniv]; simp
    · set t := ΦInv (1 - a)
      have ht : 1 - a = Φ t := (Φ_ΦInv ⟨sub_pos.mpr ha1, sub_lt_self 1 ha0⟩).symm
      have hset : {z : ℝ | 1 - a < Φ z} = Ioi t := by
        ext z; simp only [mem_ofPred_eq, mem_Ioi, ht]; exact strictMono_Φ.lt_iff_lt
      rw [hset, gaussianReal_real_Ioi m t, show m - t = -(t - m) by ring, Φ_neg,
        gaussianTradeoff_eq_of_mem_Ioo m ⟨ha0, ha1⟩]
      ring

/-- Linear projection law of an independent 2D unit-variance Gaussian vector along a unit vector
`(c, s)` with `c^2 + s^2 = 1`. -/
private lemma hasLaw_linear_prod_gaussianReal (m₁ m₂ c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    HasLaw (fun p : ℝ × ℝ => c * p.1 + s * p.2) (gaussianReal (c * m₁ + s * m₂) 1)
      ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) := by
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal m₁ 1)
      ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal m₂ 1)
      ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have h1 := gaussianReal_const_mul hfst c
  have h2 := gaussianReal_const_mul hsnd s
  have hind_fst_snd : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
      ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  have hind : IndepFun (fun p : ℝ × ℝ => c * p.1) (fun p : ℝ × ℝ => s * p.2)
      ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) :=
    hind_fst_snd.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * 1 + NNReal.mk (s ^ 2) (sq_nonneg s) * 1 = 1 := by
    ext; simp [hcs]
  rw [hv] at hsum
  exact ⟨((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).aemeasurable,
    hsum⟩

/-- Exact binary product Gaussian tradeoff identity:
`T(N(0, 1) ⊗ N(0, 1), N(μ₁, 1) ⊗ N(μ₂, 1))(α) = G_{Real.sqrt (μ₁^2 + μ₂^2)}(α)`. -/
theorem tradeoff_prod_gaussianReal_one (μ₁ μ₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) α =
      gaussianTradeoff (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2)) α := by
  set P := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set Q := (gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)
  set r := Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (μ₁ ^ 2 + μ₂ ^ 2)) with hr0 | hr_pos
  · have hsq : μ₁ ^ 2 + μ₂ ^ 2 = 0 := by
      have h := Real.sq_sqrt (add_nonneg (sq_nonneg μ₁) (sq_nonneg μ₂))
      rw [← hr0] at h; linarith
    have hμ₁ : μ₁ = 0 := by nlinarith [sq_nonneg μ₁, sq_nonneg μ₂]
    have hμ₂ : μ₂ = 0 := by nlinarith [sq_nonneg μ₁, sq_nonneg μ₂]
    rw [show r = 0 from hr0.symm, gaussianTradeoff_zero_param hα]
    simpa [P, Q, hμ₁, hμ₂] using tradeoff_self P hα
  · rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · rw [gaussianTradeoff_zero]
      refine le_antisymm ?_ ?_
      · have h0 := isRandomizedTest_const (X := ℝ × ℝ) ⟨le_rfl, zero_le_one⟩
        simpa [testPower] using tradeoff_le_one_sub_testPower P Q h0 (by simp [testPower])
      · refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
            by simp [testPower]⟩, by simp [testPower]⟩ ?_
        rintro _ ⟨ψ, ⟨hψ, hψP⟩, rfl⟩
        have hP_zero : ∫ p, ψ p ∂P = 0 := le_antisymm hψP (hψ.testPower_nonneg P)
        have haeP : ψ =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun p => (hψ.2 p).1) (hψ.integrable P)).mp hP_zero
        have hQP : Q ≪ P := by
          have h1 : gaussianReal μ₁ 1 ≪ gaussianReal 0 1 :=
            (gaussianReal_absolutelyContinuous μ₁ one_ne_zero).trans
              (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
          have h2 : gaussianReal μ₂ 1 ≪ gaussianReal 0 1 :=
            (gaussianReal_absolutelyContinuous μ₂ one_ne_zero).trans
              (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
          exact h1.prod h2
        have haeQ : ψ =ᵐ[Q] 0 := hQP.ae_eq haeP
        have hQ_zero : testPower ψ Q = 0 := by
          rw [testPower, integral_congr_ae haeQ]
          simp
        linarith
    · rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · rw [gaussianTradeoff_one]
        refine le_antisymm ?_ (Real.sInf_nonneg ?_)
        · have h1 := isRandomizedTest_const (X := ℝ × ℝ) ⟨zero_le_one, le_rfl⟩
          simpa [testPower] using tradeoff_le_one_sub_testPower P Q h1 (by simp [testPower])
        · rintro _ ⟨ψ, ⟨hψ, _⟩, rfl⟩
          exact sub_nonneg.mpr (hψ.testPower_le_one Q)
      · have hα_ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
        set c := μ₁ / r
        set s := μ₂ / r
        have hr_sq : r ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg μ₁) (sq_nonneg μ₂))
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          dsimp only [c, s]
          rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
        have hlin_r : c * μ₁ + s * μ₂ = r := by
          dsimp only [c, s]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hr_sq, sq,
            mul_div_cancel_right₀ _ hr_pos.ne']
        set L : ℝ × ℝ → ℝ := fun p => c * p.1 + s * p.2
        have hL_meas : Measurable L :=
          (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
        have hlawP : HasLaw L (gaussianReal 0 1) P := by
          simpa [L] using hasLaw_linear_prod_gaussianReal 0 0 c s hcs
        have hlawQ : HasLaw L (gaussianReal r 1) Q := by
          simpa [L, hlin_r] using hasLaw_linear_prod_gaussianReal μ₁ μ₂ c s hcs
        set t := ΦInv (1 - α)
        set E : Set (ℝ × ℝ) := L ⁻¹' Ioi t
        have hE_meas : MeasurableSet E := hL_meas measurableSet_Ioi
        set φ : ℝ × ℝ → ℝ := E.indicator (1 : ℝ × ℝ → ℝ)
        have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one hE_meas
        have hφP : testPower φ P = α := by
          rw [testPower_indicator_one hE_meas P, measureReal_def,
            ← Measure.map_apply hL_meas measurableSet_Ioi, hlawP.map_eq, ← measureReal_def,
            gaussianReal_real_Ioi 0 t, zero_sub, Φ_neg,
            Φ_ΦInv ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩]
          ring
        have hφQ : 1 - testPower φ Q = gaussianTradeoff r α := by
          rw [testPower_indicator_one hE_meas Q, measureReal_def,
            ← Measure.map_apply hL_meas measurableSet_Ioi, hlawQ.map_eq, ← measureReal_def,
            gaussianReal_real_Ioi r t, show r - t = -(t - r) by ring, Φ_neg,
            gaussianTradeoff_eq_of_mem_Ioo r hα_ioo]
          ring
        refine le_antisymm ?_ ?_
        · rw [← hφQ]
          exact tradeoff_le_one_sub_testPower P Q hφ hφP.le
        · refine le_csInf ⟨1 - testPower φ Q, φ, ⟨hφ, hφP.le⟩, rfl⟩ ?_
          rintro _ ⟨ψ, ⟨hψ, hψP⟩, rfl⟩
          rw [← hφQ]
          set k := Real.exp (r * t - r ^ 2 / 2)
          have hk_nn : 0 ≤ k := (Real.exp_pos _).le
          let dP : ℝ × ℝ → ℝ := fun p => gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2
          let dQ : ℝ × ℝ → ℝ := fun p => gaussianPDFReal μ₁ 1 p.1 * gaussianPDFReal μ₂ 1 p.2
          have hint_d : ∀ m₁ m₂ : ℝ, ∀ f : ℝ × ℝ → ℝ, IsRandomizedTest f →
              Integrable (fun p : ℝ × ℝ => f p * (gaussianPDFReal m₁ 1 p.1 * gaussianPDFReal m₂ 1 p.2))
                (volume.prod volume) := by
            intro m₁ m₂ f hf
            have hd_int : Integrable (fun p : ℝ × ℝ =>
                gaussianPDFReal m₁ 1 p.1 * gaussianPDFReal m₂ 1 p.2) (volume.prod volume) :=
              (integrable_gaussianPDFReal m₁ 1).mul_prod (integrable_gaussianPDFReal m₂ 1)
            refine hd_int.bdd_mul (c := 1) hf.1.aestronglyMeasurable (ae_of_all _ fun p => ?_)
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(hf.2 p).1], (hf.2 p).2⟩
          have hpow_eq : ∀ m₁ m₂ : ℝ, ∀ f : ℝ × ℝ → ℝ, IsRandomizedTest f →
              testPower f ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) =
                ∫ p : ℝ × ℝ, f p * (gaussianPDFReal m₁ 1 p.1 * gaussianPDFReal m₂ 1 p.2)
                  ∂(volume.prod volume) := by
            intro m₁ m₂ f hf
            rw [testPower, integral_prod f (hf.integrable _),
              integral_prod _ (hint_d m₁ m₂ f hf)]
            rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
            congr 1 with x
            rw [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul,
              ← integral_const_mul]
            congr 1 with y
            rw [smul_eq_mul]; ring
          have hgap : (testPower φ Q - testPower ψ Q) - k * (testPower φ P - testPower ψ P) =
              ∫ p : ℝ × ℝ, (φ p - ψ p) * (dQ p - k * dP p) ∂(volume.prod volume) := by
            have h1 := integral_sub (hint_d μ₁ μ₂ φ hφ) (hint_d μ₁ μ₂ ψ hψ)
            have h0 := integral_sub (hint_d 0 0 φ hφ) (hint_d 0 0 ψ hψ)
            have h0k : ∫ p, k * (φ p * dP p - ψ p * dP p) ∂(volume.prod volume) =
                k * ∫ p, (φ p * dP p - ψ p * dP p) ∂(volume.prod volume) := integral_const_mul k _
            have hsub := integral_sub ((hint_d μ₁ μ₂ φ hφ).sub (hint_d μ₁ μ₂ ψ hψ))
              (((hint_d 0 0 φ hφ).sub (hint_d 0 0 ψ hψ)).const_mul k)
            dsimp only [Pi.sub_apply] at h1 h0 hsub
            rw [hpow_eq μ₁ μ₂ φ hφ, hpow_eq μ₁ μ₂ ψ hψ, hpow_eq 0 0 φ hφ, hpow_eq 0 0 ψ hψ,
              ← h1, ← h0, ← h0k, ← hsub]
            congr 1 with p
            ring
          have hpt : ∀ p : ℝ × ℝ, 0 ≤ (φ p - ψ p) * (dQ p - k * dP p) := by
            intro p
            have hdP_pos : 0 < dP p :=
              mul_pos (gaussianPDFReal_pos 0 1 p.1 one_ne_zero)
                (gaussianPDFReal_pos 0 1 p.2 one_ne_zero)
            have hratio : dQ p = Real.exp (r * L p - r ^ 2 / 2) * dP p := by
              have hmu : r * L p = μ₁ * p.1 + μ₂ * p.2 := by
                dsimp only [L, c, s]
                rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr_pos.ne',
                  ← mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
              rw [hmu, hr_sq]
              dsimp only [dQ, dP]
              simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
              have hexp : Real.exp (-(p.1 - μ₁) ^ 2 / 2) * Real.exp (-(p.2 - μ₂) ^ 2 / 2) =
                  Real.exp (μ₁ * p.1 + μ₂ * p.2 - (μ₁ ^ 2 + μ₂ ^ 2) / 2) *
                    (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                congr 1; ring
              calc
                (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 - μ₁) ^ 2 / 2) *
                    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.2 - μ₂) ^ 2 / 2))
                  = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
                      (Real.exp (-(p.1 - μ₁) ^ 2 / 2) * Real.exp (-(p.2 - μ₂) ^ 2 / 2)) := by ring
                _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
                      (Real.exp (μ₁ * p.1 + μ₂ * p.2 - (μ₁ ^ 2 + μ₂ ^ 2) / 2) *
                        (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2))) := by rw [hexp]
                _ = _ := by ring
            have hdiff : dQ p - k * dP p =
                (Real.exp (r * L p - r ^ 2 / 2) - k) * dP p := by rw [hratio]; ring
            rw [hdiff, ← mul_assoc]
            refine mul_nonneg ?_ hdP_pos.le
            by_cases hp : p ∈ E
            · have hgt : t < L p := hp
              simp only [φ, Set.indicator_of_mem hp, Pi.one_apply]
              refine mul_nonneg (sub_nonneg.mpr (hψ.2 p).2) (sub_nonneg.mpr ?_)
              dsimp only [k]
              rw [Real.exp_le_exp]
              nlinarith
            · have hle : L p ≤ t := not_lt.mp hp
              simp only [φ, Set.indicator_of_notMem hp, zero_sub]
              refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hψ.2 p).1) (sub_nonpos.mpr ?_)
              dsimp only [k]
              rw [Real.exp_le_exp]
              nlinarith
          have hnn : 0 ≤ ∫ p : ℝ × ℝ, (φ p - ψ p) * (dQ p - k * dP p) ∂(volume.prod volume) :=
            integral_nonneg hpt
          linarith [hgap, mul_nonneg hk_nn (sub_nonneg.mpr (hψP.trans_eq hφP.symm))]

private lemma exists_gaussianThreshold_lift {A : Type*} [MeasurableSpace A]
    (a : A → ℝ) (ha_meas : Measurable a) (ha_mem : ∀ x, a x ∈ Icc (0 : ℝ) 1) :
    ∃ g : A × ℝ → ℝ, IsRandomizedTest g ∧
      (∀ x, ∫ z, g (x, z) ∂(gaussianReal 0 1) = a x) ∧
      (∀ m x, 1 - ∫ z, g (x, z) ∂(gaussianReal m 1) = gaussianTradeoff m (a x)) := by
  refine ⟨fun p => gaussianThresholdTest (a p.1) p.2, ?_,
    fun x => by simpa [testPower] using testPower_gaussianThresholdTest_zero (ha_mem x),
    fun m x => by simpa [testPower] using one_sub_testPower_gaussianThresholdTest m (ha_mem x)⟩
  have hm : MeasurableSet {p : A × ℝ | 1 - a p.1 < Φ p.2} :=
    measurableSet_lt (measurable_const.sub (ha_meas.comp measurable_fst))
      (continuous_Φ.measurable.comp measurable_snd)
  exact ⟨Measurable.ite hm measurable_const measurable_const, fun p => by
    dsimp only [gaussianThresholdTest]; split_ifs <;> norm_num⟩

/-- Two-step adaptive semidirect-product Gaussian tradeoff composition:
if `T(P, Q) ≥ G_{μ₁}` and `T(κ₁ x, κ₂ x) ≥ G_{μ₂}` for every `x`, then
`T(P ⊗ κ₁, Q ⊗ κ₂) ≥ G_{Real.sqrt (μ₁^2 + μ₂^2)}` on `[0, 1]`. -/
theorem compProd_tradeoff_ge_gaussianTradeoff {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {μ₁ μ₂ : ℝ}
    (hPQ : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ₁ α ≤ tradeoff P Q α)
    (hκ : ∀ x, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ₂ α ≤ tradeoff (κ₁ x) (κ₂ x) α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff (Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2)) α ≤ tradeoff (P.compProd κ₁) (Q.compProd κ₂) α := by
  intro α hα
  refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
    by simpa [testPower] using hα.1⟩, by simp [testPower]⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  have hα₁_meas : Measurable (fun x => testPower (fun y => φ (x, y)) (κ₁ x)) := by
    simp_rw [testPower]
    exact hφ.1.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hφx : ∀ x : X, IsRandomizedTest (fun y => φ (x, y)) := fun x =>
    ⟨hφ.1.comp measurable_prodMk_left, fun y => hφ.2 (x, y)⟩
  have hα₁_mem : ∀ x : X, testPower (fun y => φ (x, y)) (κ₁ x) ∈ Icc (0 : ℝ) 1 :=
    fun x => (hφx x).testPower_mem_Icc (κ₁ x)
  obtain ⟨θ, hθ, hθ_P_inner, hθ_Q_inner⟩ :=
    exists_gaussianThreshold_lift (fun x => testPower (fun y => φ (x, y)) (κ₁ x)) hα₁_meas hα₁_mem
  have hκ_pt : ∀ x : X,
      gaussianTradeoff μ₂ (testPower (fun y => φ (x, y)) (κ₁ x)) ≤ 1 - ∫ y, φ (x, y) ∂(κ₂ x) :=
    fun x => (hκ x _ (hα₁_mem x)).trans
      (by simpa [testPower] using tradeoff_le_one_sub_testPower (κ₁ x) (κ₂ x) (hφx x) le_rfl)
  have hα₀_meas : Measurable (fun z₂ => testPower (fun x => θ (x, z₂)) P) := by
    simp_rw [testPower]
    exact hθ.1.stronglyMeasurable.integral_prod_left'.measurable
  have hθz : ∀ z₂ : ℝ, IsRandomizedTest (fun x => θ (x, z₂)) := fun z₂ =>
    ⟨hθ.1.comp measurable_prodMk_right, fun x => hθ.2 (x, z₂)⟩
  have hα₀_mem : ∀ z₂ : ℝ, testPower (fun x => θ (x, z₂)) P ∈ Icc (0 : ℝ) 1 :=
    fun z₂ => (hθz z₂).testPower_mem_Icc P
  obtain ⟨ψ0, hψ0, hψ0_P_inner, hψ0_Q_inner⟩ :=
    exists_gaussianThreshold_lift (fun z₂ => testPower (fun x => θ (x, z₂)) P) hα₀_meas hα₀_mem
  have hPQ_pt : ∀ z₂ : ℝ,
      gaussianTradeoff μ₁ (testPower (fun x => θ (x, z₂)) P) ≤ 1 - ∫ x, θ (x, z₂) ∂Q :=
    fun z₂ => (hPQ _ (hα₀_mem z₂)).trans
      (by simpa [testPower] using tradeoff_le_one_sub_testPower P Q (hθz z₂) le_rfl)
  let ψ : ℝ × ℝ → ℝ := fun p => ψ0 (p.2, p.1)
  have hψ : IsRandomizedTest ψ := ⟨hψ0.1.comp measurable_swap, fun p => hψ0.2 (p.2, p.1)⟩
  have hψP : testPower ψ ((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ α := by
    calc
      testPower ψ ((gaussianReal 0 1).prod (gaussianReal 0 1))
        = ∫ p, ψ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl
      _ = ∫ z₂, ∫ z₁, ψ0 (z₂, z₁) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) :=
          integral_prod_symm ψ (hψ.integrable _)
      _ = ∫ z₂, ∫ x, θ (x, z₂) ∂P ∂(gaussianReal 0 1) := by simp_rw [hψ0_P_inner, testPower]
      _ = ∫ p, θ p ∂(P.prod (gaussianReal 0 1)) := (integral_prod_symm θ (hθ.integrable _)).symm
      _ = ∫ x, ∫ z₂, θ (x, z₂) ∂(gaussianReal 0 1) ∂P := integral_prod θ (hθ.integrable _)
      _ = ∫ x, ∫ y, φ (x, y) ∂(κ₁ x) ∂P := by simp_rw [hθ_P_inner, testPower]
      _ = ∫ p, φ p ∂(P.compProd κ₁) := (Measure.integral_compProd (hφ.integrable _)).symm
      _ = testPower φ (P.compProd κ₁) := rfl
      _ ≤ α := hφP
  have hint_ψQ : Integrable (fun z₂ => ∫ z₁, ψ0 (z₂, z₁) ∂(gaussianReal μ₁ 1)) (gaussianReal μ₂ 1) :=
    (hψ.integrable ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1))).integral_prod_right
  have hint_θQ_right : Integrable (fun z₂ => ∫ x, θ (x, z₂) ∂Q) (gaussianReal μ₂ 1) :=
    (hθ.integrable (Q.prod (gaussianReal μ₂ 1))).integral_prod_right
  have hint_θQ_left : Integrable (fun x => ∫ z₂, θ (x, z₂) ∂(gaussianReal μ₂ 1)) Q :=
    (hθ.integrable (Q.prod (gaussianReal μ₂ 1))).integral_prod_left
  have hint_φQ : Integrable (fun x => ∫ y, φ (x, y) ∂(κ₂ x)) Q :=
    (hφ.integrable (Q.compProd κ₂)).integral_compProd
  have hstep1 : 1 - testPower ψ ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) ≤
      1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) := by
    have h1 : 1 - testPower ψ ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) =
        ∫ z₂, (1 - ∫ z₁, ψ0 (z₂, z₁) ∂(gaussianReal μ₁ 1)) ∂(gaussianReal μ₂ 1) := by
      rw [testPower, integral_prod_symm ψ (hψ.integrable _),
        integral_sub (integrable_const 1) hint_ψQ, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    have h2 : 1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) =
        ∫ z₂, (1 - ∫ x, θ (x, z₂) ∂Q) ∂(gaussianReal μ₂ 1) := by
      rw [testPower, integral_prod_symm θ (hθ.integrable _),
        integral_sub (integrable_const 1) hint_θQ_right, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
    rw [h1, h2]
    refine integral_mono ((integrable_const 1).sub hint_ψQ) ((integrable_const 1).sub hint_θQ_right)
      fun z₂ => by rw [hψ0_Q_inner μ₁ z₂]; exact hPQ_pt z₂
  have hstep2 : 1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) ≤ 1 - testPower φ (Q.compProd κ₂) := by
    have h1 : 1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) =
        ∫ x, (1 - ∫ z₂, θ (x, z₂) ∂(gaussianReal μ₂ 1)) ∂Q := by
      rw [testPower, integral_prod θ (hθ.integrable _),
        integral_sub (integrable_const 1) hint_θQ_left, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    have h2 : 1 - testPower φ (Q.compProd κ₂) = ∫ x, (1 - ∫ y, φ (x, y) ∂(κ₂ x)) ∂Q := by
      rw [testPower, Measure.integral_compProd (hφ.integrable _),
        integral_sub (integrable_const 1) hint_φQ, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    rw [h1, h2]
    refine integral_mono ((integrable_const 1).sub hint_θQ_left) ((integrable_const 1).sub hint_φQ)
      fun x => by rw [hθ_Q_inner μ₂ x]; exact hκ_pt x
  have hmain := tradeoff_le_one_sub_testPower ((gaussianReal 0 1).prod (gaussianReal 0 1))
    ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) hψ hψP
  rw [tradeoff_prod_gaussianReal_one μ₁ μ₂ hα] at hmain
  exact hmain.trans (hstep1.trans hstep2)

/-- Measurable prefix-append equivalence `(Fin k → Y) × Y ≃ᵐ (Fin (k + 1) → Y)`. -/
def finSnocMeasurableEquiv (Y : Type*) [MeasurableSpace Y] (k : ℕ) :
    (Fin k → Y) × Y ≃ᵐ (Fin (k + 1) → Y) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    cases p with
    | mk h y => exact Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    cases i using Fin.lastCases with
    | last => simpa using measurable_snd
    | cast j =>
      convert (measurable_pi_apply j).comp measurable_fst using 1
      funext p
      exact Fin.snoc_castSucc (α := fun _ => Y) p.2 p.1 j
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (Fin.castSucc j)).prodMk
      (measurable_pi_apply (Fin.last k))

/-- Inductive `k`-step adaptive composition of dependent Markov kernels into a transcript measure. -/
def adaptiveKernelCompose {Y : Type*} [MeasurableSpace Y] :
    (k : ℕ) → ((i : Fin k) → Kernel (Fin i → Y) Y) → Measure (Fin k → Y)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, κ =>
    ((adaptiveKernelCompose k fun i : Fin k => κ i.castSucc).compProd (κ (Fin.last k))).map
      (finSnocMeasurableEquiv Y k)

instance isProbabilityMeasure_adaptiveKernelCompose {Y : Type*} [MeasurableSpace Y]
    (k : ℕ) (κ : (i : Fin k) → Kernel (Fin i → Y) Y) [∀ i, IsMarkovKernel (κ i)] :
    IsProbabilityMeasure (adaptiveKernelCompose k κ) := by
  induction k with
  | zero => unfold adaptiveKernelCompose; infer_instance
  | succ k ih =>
    unfold adaptiveKernelCompose
    have _ : IsProbabilityMeasure (adaptiveKernelCompose k fun i : Fin k => κ i.castSucc) :=
      ih fun i => κ i.castSucc
    exact (Measure.isProbabilityMeasure_map_iff
      (finSnocMeasurableEquiv Y k).measurable.aemeasurable).mpr inferInstance

/-- **`k`-Fold Adaptive Pythagorean Gaussian Composition Theorem**:
If step `i` satisfies `G_{μ i} ≤ T(κ₁ i h, κ₂ i h)` uniformly over transcript histories `h`, then
the `k`-step adaptive transcript satisfies `G_{Real.sqrt (∑ i, (μ i)^2)} ≤ T(compose κ₁, compose κ₂)`.
In particular, `k` identical `μ`-GDP rounds (`μ ≥ 0`) compose with parameter `Real.sqrt k * μ`,
which is numerically smaller than the linear accounting formula `k * ε` for all `k > (μ / ε)^2`. -/
theorem adaptive_pythagorean_gdp_composition {Y : Type*} [MeasurableSpace Y]
    (k : ℕ) (κ₁ κ₂ : (i : Fin k) → Kernel (Fin i → Y) Y)
    [∀ i, IsMarkovKernel (κ₁ i)] [∀ i, IsMarkovKernel (κ₂ i)]
    (μ : Fin k → ℝ)
    (hκ : ∀ i h, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff (μ i) α ≤ tradeoff (κ₁ i h) (κ₂ i h) α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff (Real.sqrt (∑ i : Fin k, (μ i) ^ 2)) α ≤
        tradeoff (adaptiveKernelCompose k κ₁) (adaptiveKernelCompose k κ₂) α := by
  induction k with
  | zero =>
    intro α hα
    simp [adaptiveKernelCompose, tradeoff_self _ hα, gaussianTradeoff_zero_param hα]
  | succ k ih =>
    intro α hα
    let κ₁' : (i : Fin k) → Kernel (Fin i → Y) Y := fun i => κ₁ i.castSucc
    let κ₂' : (i : Fin k) → Kernel (Fin i → Y) Y := fun i => κ₂ i.castSucc
    have ih' := ih κ₁' κ₂' (fun i => μ i.castSucc) (fun i h => hκ i.castSucc h)
    have hcomp := compProd_tradeoff_ge_gaussianTradeoff
      (adaptiveKernelCompose k κ₁') (adaptiveKernelCompose k κ₂')
      (κ₁ (Fin.last k)) (κ₂ (Fin.last k)) ih' (fun h => hκ (Fin.last k) h) α hα
    have hsum : Real.sqrt (∑ i : Fin k, (μ i.castSucc) ^ 2) ^ 2 + (μ (Fin.last k)) ^ 2 =
        ∑ i : Fin (k + 1), (μ i) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_castSucc]
    rw [hsum] at hcomp
    rwa [adaptiveKernelCompose, adaptiveKernelCompose,
      tradeoff_map_measurableEquiv _ _ (finSnocMeasurableEquiv Y k) hα.1]

/-- Homogeneous `k`-round adaptive `μ`-GDP scales with privacy parameter `Real.sqrt k * μ`.
The second conjunct is a pure numerical comparison with the linear accounting formula `k * ε`
(no pure-DP hypothesis is placed on `κ₁, κ₂`): for every `ε > 0` and `k > (μ / ε)^2`,
`Real.sqrt k * μ < k * ε`. -/
theorem homogeneous_gdp_sqrt_vs_pure_dp_linear
    {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ₁ κ₂ : (i : Fin k) → Kernel (Fin i → Y) Y)
    [∀ i, IsMarkovKernel (κ₁ i)] [∀ i, IsMarkovKernel (κ₂ i)]
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hκ : ∀ i h, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff (κ₁ i h) (κ₂ i h) α) :
    (∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff (Real.sqrt (k : ℝ) * μ) α ≤
        tradeoff (adaptiveKernelCompose k κ₁) (adaptiveKernelCompose k κ₂) α) ∧
    (∀ {ε : ℝ}, 0 < ε → (μ / ε) ^ 2 < (k : ℝ) → Real.sqrt (k : ℝ) * μ < (k : ℝ) * ε) := by
  have hsum : Real.sqrt (∑ _ : Fin k, μ ^ 2) = Real.sqrt (k : ℝ) * μ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hμ]
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [← hsum]
    exact adaptive_pythagorean_gdp_composition k κ₁ κ₂ (fun _ => μ) hκ α hα
  · intro ε hε hk
    have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt (sq_nonneg _) hk
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have h1 : μ / ε < Real.sqrt (k : ℝ) := by
      have hsq : (μ / ε) ^ 2 < (Real.sqrt (k : ℝ)) ^ 2 := by rwa [Real.sq_sqrt hk_pos.le]
      nlinarith [div_nonneg hμ hε.le, hsqrt_pos]
    have h2 : μ < Real.sqrt (k : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 := mul_lt_mul_of_pos_left h2 hsqrt_pos
    have h4 : Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) * ε) = (k : ℝ) * ε := by
      rw [← mul_assoc, Real.mul_self_sqrt hk_pos.le]
    linarith

/-! ### 1(b). Certified `μ`-GDP Binary Audits, Three-Way Low-False-Alarm Dominance, and ZK Impossibility -/

/-- Bernoulli probability measure on `Bool` induced by a `BinaryAudit` row. -/
def binaryAuditMeasure (A : BinaryAudit) (m : Move) : Measure Bool :=
  let p : ℝ := match m with | .cooperate => A.α.val | .defect => A.β.val
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

instance isProbabilityMeasure_binaryAuditMeasure (A : BinaryAudit) (m : Move) :
    IsProbabilityMeasure (binaryAuditMeasure A m) := by
  constructor
  cases m <;>
    simp only [binaryAuditMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  · rw [← ENNReal.ofReal_add A.α.2.1 (sub_nonneg.mpr A.α.2.2), add_sub_cancel, ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_add A.β.2.1 (sub_nonneg.mpr A.β.2.2), add_sub_cancel, ENNReal.ofReal_one]

/-- A `BinaryAudit` satisfies `μ`-GDP when its cooperate-vs-defect tradeoff curves in both
directions dominate `gaussianTradeoff μ` on `[0, 1]`. -/
def IsBinaryAuditGDP (μ : ℝ) (A : BinaryAudit) : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1,
    gaussianTradeoff μ α ≤ tradeoff (binaryAuditMeasure A .cooperate) (binaryAuditMeasure A .defect) α ∧
    gaussianTradeoff μ α ≤ tradeoff (binaryAuditMeasure A .defect) (binaryAuditMeasure A .cooperate) α

private lemma tradeoff_gaussianReal_one_ge {μ : ℝ} (hμ : 0 ≤ μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    gaussianTradeoff μ α ≤ tradeoff (gaussianReal 0 1) (gaussianReal μ 1) α := by
  have h2d := tradeoff_prod_gaussianReal_one μ 0 hα
  have hsqrt : Real.sqrt (μ ^ 2 + 0 ^ 2) = μ := by
    simp [Real.sqrt_sq hμ]
  rw [hsqrt] at h2d
  have hdp := tradeoff_le_tradeoff_map
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
    ((gaussianReal μ 1).prod (gaussianReal 0 1))
    measurable_fst hα.1
  simpa [h2d, Measure.map_fst_prod] using hdp

private lemma tradeoff_gaussianReal_symm (μ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    tradeoff (gaussianReal μ 1) (gaussianReal 0 1) α =
      tradeoff (gaussianReal 0 1) (gaussianReal μ 1) α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => -x + μ
      invFun := fun x => -x + μ
      left_inv := fun x => by ring
      right_inv := fun x => by ring
      measurable_toFun := measurable_neg.add_const μ
      measurable_invFun := measurable_neg.add_const μ }
  have he_comp : (e : ℝ → ℝ) = (fun x : ℝ => x + μ) ∘ (fun x : ℝ => -x) := rfl
  have hmap0 : (gaussianReal 0 1).map e = gaussianReal μ 1 := by
    rw [he_comp, ← Measure.map_map (measurable_add_const μ) measurable_neg]
    have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [hneg]
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) μ
  have hmapμ : (gaussianReal μ 1).map e = gaussianReal 0 1 := by
    rw [he_comp, ← Measure.map_map (measurable_add_const μ) measurable_neg]
    have hneg : (gaussianReal μ 1).map (fun x : ℝ => -x) = gaussianReal (-μ) 1 := by
      simpa using gaussianReal_map_neg (μ := μ) (v := 1)
    rw [hneg]
    simpa using gaussianReal_map_add_const (μ := -μ) (v := 1) μ
  have h := tradeoff_map_measurableEquiv (gaussianReal 0 1) (gaussianReal μ 1) e hα
  rwa [hmap0, hmapμ] at h

private lemma measure_bool_ext {P Q : Measure Bool}
    (ht : P {true} = Q {true}) (hf : P {false} = Q {false}) : P = Q := by
  ext s _
  have hs : s = (if true ∈ s then ({true} : Set Bool) else ∅) ∪
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    ext b; cases b <;> simp
  have hdisj : Disjoint (if true ∈ s then ({true} : Set Bool) else ∅)
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  rw [hs, measure_union hdisj MeasurableSet.of_discrete,
    measure_union hdisj MeasurableSet.of_discrete]
  split_ifs <;> simp [ht, hf]

/-- For `0 ≤ μ`, the optimal `μ`-GDP binary audit at exact false-alarm rate `a ∈ [0, 1]`, induced
by thresholding the unit-variance Gaussian shift `N(0, 1)` vs. `N(μ, 1)`.
Note: for `μ < 0`, no binary audit satisfies `IsBinaryAuditGDP μ`. -/
def gdpBinaryAudit (μ : ℝ) (a : Rate) : BinaryAudit where
  α := a
  β := ⟨1 - gaussianTradeoff μ a.val,
    sub_nonneg.mpr (gaussianTradeoff_mem_Icc μ a.val).2,
    sub_le_self 1 (gaussianTradeoff_mem_Icc μ a.val).1⟩

/-- For every `0 ≤ μ` and `a : Rate`, `gdpBinaryAudit μ a` satisfies two-direction `μ`-GDP
(`IsBinaryAuditGDP μ (gdpBinaryAudit μ a)`) by Gaussian threshold postprocessing from
`N(0, 1)` vs. `N(μ, 1)`. -/
theorem gdpBinaryAudit_isBinaryAuditGDP {μ : ℝ} (hμ : 0 ≤ μ) (a : Rate) :
    IsBinaryAuditGDP μ (gdpBinaryAudit μ a) := by
  let S : Set ℝ := {z : ℝ | 1 - a.val < Φ z}
  let T : ℝ → Bool := fun z => if 1 - a.val < Φ z then true else false
  have hS_meas : MeasurableSet S := measurableSet_one_sub_lt_Φ a.val
  have hT_meas : Measurable T := Measurable.ite hS_meas measurable_const measurable_const
  have hpre_t : T ⁻¹' {true} = S := by
    ext z
    simp only [T, S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  have hpre_f : T ⁻¹' {false} = Sᶜ := by
    ext z
    simp only [T, S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  have hreal_S_zero : (gaussianReal 0 1).real S = a.val := by
    have hind : gaussianThresholdTest a.val = S.indicator (1 : ℝ → ℝ) := by
      ext z; simp [gaussianThresholdTest, S, Set.indicator_apply]
    have h := testPower_gaussianThresholdTest_zero a.property
    rwa [hind, testPower_indicator_one hS_meas] at h
  have hreal_S_mu : (gaussianReal μ 1).real S = 1 - gaussianTradeoff μ a.val := by
    have hind : gaussianThresholdTest a.val = S.indicator (1 : ℝ → ℝ) := by
      ext z; simp [gaussianThresholdTest, S, Set.indicator_apply]
    have h := one_sub_testPower_gaussianThresholdTest μ a.property
    rw [hind, testPower_indicator_one hS_meas] at h
    linarith
  have hmap_coop : (gaussianReal 0 1).map T = binaryAuditMeasure (gdpBinaryAudit μ a) .cooperate := by
    refine measure_bool_ext ?_ ?_
    · rw [Measure.map_apply hT_meas MeasurableSet.of_discrete, hpre_t,
        ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) S), ← measureReal_def,
        hreal_S_zero]
      simp [binaryAuditMeasure, gdpBinaryAudit]
    · rw [Measure.map_apply hT_meas MeasurableSet.of_discrete, hpre_f,
        ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) Sᶜ), ← measureReal_def,
        measureReal_compl hS_meas, probReal_univ, hreal_S_zero]
      simp [binaryAuditMeasure, gdpBinaryAudit]
  have hmap_def : (gaussianReal μ 1).map T = binaryAuditMeasure (gdpBinaryAudit μ a) .defect := by
    refine measure_bool_ext ?_ ?_
    · rw [Measure.map_apply hT_meas MeasurableSet.of_discrete, hpre_t,
        ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal μ 1) S), ← measureReal_def,
        hreal_S_mu]
      simp [binaryAuditMeasure, gdpBinaryAudit]
    · rw [Measure.map_apply hT_meas MeasurableSet.of_discrete, hpre_f,
        ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal μ 1) Sᶜ), ← measureReal_def,
        measureReal_compl hS_meas, probReal_univ, hreal_S_mu]
      simp [binaryAuditMeasure, gdpBinaryAudit]
  intro α hα
  have hgauss : gaussianTradeoff μ α ≤ tradeoff (gaussianReal 0 1) (gaussianReal μ 1) α :=
    tradeoff_gaussianReal_one_ge hμ hα
  constructor
  · have hdp := tradeoff_le_tradeoff_map (gaussianReal 0 1) (gaussianReal μ 1) hT_meas hα.1
    rw [hmap_coop, hmap_def] at hdp
    exact hgauss.trans hdp
  · have hdp := tradeoff_le_tradeoff_map (gaussianReal μ 1) (gaussianReal 0 1) hT_meas hα.1
    rw [hmap_def, hmap_coop, tradeoff_gaussianReal_symm μ hα.1] at hdp
    exact hgauss.trans hdp

/-- Exact tail-shift likelihood-ratio bound: for every `μ > 0` and every `t ∈ ℝ`,
`Φ(t + μ) ≥ exp(-μ * t - μ^2 / 2) * Φ(t)`. -/
private lemma Φ_shift_ge_exp_mul_Φ {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    Real.exp (-μ * t - μ ^ 2 / 2) * Φ t ≤ Φ (t + μ) := by
  rw [Φ_eq_integral t, Φ_eq_integral (t + μ)]
  have hshift : ∫ u in Iic (t + μ), gaussianPDFReal 0 1 u =
      ∫ v in Iic t, gaussianPDFReal 0 1 (v + μ) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_add_right_eq_self
        (f := fun u => (Iic (t + μ)).indicator (gaussianPDFReal 0 1) u) μ]
    congr 1 with v
    by_cases hv : v ∈ Iic t
    · have hv' : v + μ ∈ Iic (t + μ) := by simp [mem_Iic] at hv ⊢; linarith
      simp [hv, hv']
    · have hv' : v + μ ∉ Iic (t + μ) := by simp [mem_Iic] at hv ⊢; linarith
      simp [hv, hv']
  rw [hshift, ← integral_const_mul]
  have hint_shift : IntegrableOn (fun v => gaussianPDFReal 0 1 (v + μ)) (Iic t) volume := by
    have heq : (fun v => gaussianPDFReal 0 1 (v + μ)) = gaussianPDFReal (-μ) 1 := by
      ext v; simp [gaussianPDFReal, sub_neg_eq_add]
    rw [heq]
    exact (integrable_gaussianPDFReal (-μ) 1).integrableOn
  refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
    hint_shift measurableSet_Iic fun v hv => ?_
  have hratio : gaussianPDFReal 0 1 (v + μ) =
      Real.exp (-μ * v - μ ^ 2 / 2) * gaussianPDFReal 0 1 v := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm (Real.exp (-μ * v - μ ^ 2 / 2)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hratio]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 v)
  rw [Real.exp_le_exp]
  have hv_le : v ≤ t := mem_Iic.mp hv
  nlinarith

/-- Explicit sufficient low-false-alarm cutoff `α₀(μ, s) = Φ(-(log(s + 1) + μ^2 / 2) / μ)` on
`(0, α₀]` for which `μ`-GDP strictly outperforms every pure `s`-DP audit.
Note: `α₀` is a sufficient cutoff rather than a sharp crossing threshold (for example, when `s = 1`,
strict dominance continues across all of `(0, 1)`). -/
def gdpDominanceThreshold (μ s : ℝ) : ℝ :=
  Φ (-((Real.log (s + 1) + μ ^ 2 / 2) / μ))

/-- **Three-Way Low-False-Alarm `μ`-GDP Dominance Theorem**:
For every `μ > 0` and every finite pure-DP factor `s ≥ 1`, let `α₀ := gdpDominanceThreshold μ s` be
the explicit sufficient low-false-alarm cutoff:
1. `α₀ ∈ (0, 1 / (s + 1))` is strictly positive and strictly below the pure-DP saturation point.
2. `μ`-GDP enforces zero additive failure mass at `α = 0` (`gaussianTradeoff μ 0 = 1`), whereas
   approximate `(s, e)`-DP (`e > 0`) permits positive failure mass at `α = 0` (up to `e`).
3. On the entire sufficient low-false-alarm interval `(0, α₀]`, `μ`-GDP strictly beats the pure
   `s`-DP linear ceiling: `s * α < (s + 1) * α ≤ 1 - gaussianTradeoff μ α`.
4. The right-hand difference quotient `(gaussianTradeoff μ α - gaussianTradeoff μ 0) / α` tends to
   `-∞` as `α → 0⁺`, so `gaussianTradeoff μ` is not Lipschitz on `[0, 1]`.
5. For every `TrustGame` `G` and every false-alarm cap `a ∈ (0, α₀]`, the binary audit
   `gdpBinaryAudit μ a` is certified `μ`-GDP (`IsBinaryAuditGDP μ (gdpBinaryAudit μ a)`) and
   strictly exceeds the deterrence capacity of EVERY pure `s`-DP binary audit obeying cap `a`. -/
theorem three_way_low_false_alarm_gdp_dominance
    {μ s : ℝ} (hμ : 0 < μ) (hs : 1 ≤ s) :
    let α₀ := gdpDominanceThreshold μ s
    0 < α₀ ∧ α₀ < 1 / (s + 1) ∧
    gaussianTradeoff μ 0 = 1 ∧
    (∀ α ∈ Ioc (0 : ℝ) α₀, (s + 1) * α ≤ 1 - gaussianTradeoff μ α) ∧
    (∀ α ∈ Ioc (0 : ℝ) α₀, s * α < 1 - gaussianTradeoff μ α) ∧
    Tendsto (fun α => (gaussianTradeoff μ α - gaussianTradeoff μ 0) / α) (𝓝[>] 0) atBot ∧
    (¬ ∃ K : ℝ≥0, LipschitzOnWith K (gaussianTradeoff μ) (Icc (0 : ℝ) 1)) ∧
    (∀ (G : TrustGame) (a : Rate), 0 < a.val → a.val ≤ α₀ →
      IsBinaryAuditGDP μ (gdpBinaryAudit μ a) ∧
      ∀ B : BinaryAudit, B.PureDP s → B.α.val ≤ a.val →
        B.capacity G < (gdpBinaryAudit μ a).capacity G) := by
  intro α₀
  set t₀ : ℝ := -((Real.log (s + 1) + μ ^ 2 / 2) / μ)
  have hα₀_eq : α₀ = Φ t₀ := rfl
  have hα₀_pos : 0 < α₀ := Φ_pos t₀
  have hα₀_lt1 : α₀ < 1 := Φ_lt_one t₀
  have hpower : ∀ α ∈ Ioc (0 : ℝ) α₀, (s + 1) * α ≤ 1 - gaussianTradeoff μ α := by
    intro α hα
    have hα_ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, lt_of_le_of_lt hα.2 hα₀_lt1⟩
    rw [one_sub_gaussianTradeoff_eq_of_mem_Ioo μ hα_ioo]
    have ht_le : ΦInv α ≤ t₀ := by
      rw [← ΦInv_Φ t₀]
      exact strictMonoOn_ΦInv.monotoneOn hα_ioo ⟨hα₀_pos, hα₀_lt1⟩ hα.2
    have hexp_ge : s + 1 ≤ Real.exp (-μ * ΦInv α - μ ^ 2 / 2) := by
      have hs1_pos : 0 < s + 1 := by linarith
      rw [← Real.exp_log hs1_pos, Real.exp_le_exp]
      have hmul : μ * ΦInv α ≤ μ * t₀ := mul_le_mul_of_nonneg_left ht_le hμ.le
      have ht0_mul : μ * t₀ = -(Real.log (s + 1) + μ ^ 2 / 2) := by
        dsimp only [t₀]; field_simp [hμ.ne']
      linarith
    have hshift := Φ_shift_ge_exp_mul_Φ hμ (ΦInv α)
    rw [Φ_ΦInv hα_ioo] at hshift
    exact (mul_le_mul_of_nonneg_right hexp_ge hα.1.le).trans hshift
  have hα₀_cross : α₀ < 1 / (s + 1) := by
    have h1 := hpower α₀ ⟨hα₀_pos, le_rfl⟩
    have hlt1 : 1 - gaussianTradeoff μ α₀ < 1 := by
      have hp := gaussianTradeoff_pos_of_lt_one μ hα₀_lt1
      linarith
    have hs1_pos : 0 < s + 1 := by linarith
    rw [lt_div_iff₀ hs1_pos]
    linarith
  have hstrict : ∀ α ∈ Ioc (0 : ℝ) α₀, s * α < 1 - gaussianTradeoff μ α := by
    intro α hα
    have h1 := hpower α hα
    nlinarith [hα.1]
  have htend : Tendsto (fun α => (gaussianTradeoff μ α - gaussianTradeoff μ 0) / α)
      (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro M
    let sM : ℝ := max 1 (-M + 1)
    let δM : ℝ := gdpDominanceThreshold μ sM
    have hδM_pos : 0 < δM := Φ_pos _
    have hδM_lt1 : δM < 1 := Φ_lt_one _
    filter_upwards [Ioo_mem_nhdsGT hδM_pos] with α hα
    have hα_ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans hδM_lt1⟩
    have ht_le : ΦInv α ≤ -((Real.log (sM + 1) + μ ^ 2 / 2) / μ) := by
      rw [← ΦInv_Φ (-((Real.log (sM + 1) + μ ^ 2 / 2) / μ))]
      exact (strictMonoOn_ΦInv hα_ioo ⟨hδM_pos, hδM_lt1⟩ hα.2).le
    have hsM_pos : 0 < sM + 1 := by positivity
    have hexp_ge : sM + 1 ≤ Real.exp (-μ * ΦInv α - μ ^ 2 / 2) := by
      rw [← Real.exp_log hsM_pos, Real.exp_le_exp]
      have hmul : μ * ΦInv α ≤ μ * (-((Real.log (sM + 1) + μ ^ 2 / 2) / μ)) :=
        mul_le_mul_of_nonneg_left ht_le hμ.le
      have hsimp : μ * (-((Real.log (sM + 1) + μ ^ 2 / 2) / μ)) =
          -(Real.log (sM + 1) + μ ^ 2 / 2) := by field_simp [hμ.ne']
      linarith
    have hshift := Φ_shift_ge_exp_mul_Φ hμ (ΦInv α)
    rw [Φ_ΦInv hα_ioo, ← one_sub_gaussianTradeoff_eq_of_mem_Ioo μ hα_ioo] at hshift
    have hlow : (sM + 1) * α ≤ 1 - gaussianTradeoff μ α :=
      (mul_le_mul_of_nonneg_right hexp_ge hα.1.le).trans hshift
    rw [gaussianTradeoff_zero, div_le_iff₀ hα.1]
    have hM_le : -M + 1 ≤ sM := le_max_right _ _
    nlinarith [hα.1]
  have hnotlip : ¬ ∃ K : ℝ≥0, LipschitzOnWith K (gaussianTradeoff μ) (Icc (0 : ℝ) 1) := by
    rintro ⟨K, hlip⟩
    have hev := (tendsto_atBot.mp htend) (-(K : ℝ) - 1)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let α : ℝ := min (r / 2) (1 / 2)
    have hα_pos : 0 < α := lt_min (half_pos hr_pos) (by norm_num)
    have hα_le1 : α ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hα_dist : dist α 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hq := hball hα_dist hα_pos
    rw [gaussianTradeoff_zero, div_le_iff₀ hα_pos] at hq
    have hdist := hlip.dist_le_mul 0 ⟨le_rfl, zero_le_one⟩ α ⟨hα_pos.le, hα_le1⟩
    rw [gaussianTradeoff_zero, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos hα_pos, abs_of_nonneg (sub_nonneg.mpr (gaussianTradeoff_mem_Icc μ α).2)] at hdist
    linarith
  refine ⟨hα₀_pos, hα₀_cross, gaussianTradeoff_zero μ, hpower, hstrict, htend, hnotlip, ?_⟩
  intro G a ha_pos ha_le
  refine ⟨gdpBinaryAudit_isBinaryAuditGDP hμ.le a, ?_⟩
  intro B hB_dp hB_cap
  have hB_le : B.capacity G ≤ (cappedResponse s hs a).capacity G :=
    capacity_le_cappedResponse G B hs a hB_dp hB_cap
  have hopt_eq : optimalAlarm s a.val = a.val := by
    unfold optimalAlarm
    exact min_eq_left (ha_le.trans hα₀_cross.le)
  have hcap_pure : (cappedResponse s hs a).capacity G =
      G.discount.rate * (G.R - G.P) * ((s * a.val - a.val) / (1 + G.discount.rate * a.val)) := by
    rw [cappedResponse_capacity, hopt_eq]
    ring
  have hcap_gdp : (gdpBinaryAudit μ a).capacity G =
      G.discount.rate * (G.R - G.P) *
        (((1 - gaussianTradeoff μ a.val) - a.val) / (1 + G.discount.rate * a.val)) := rfl
  have hgap_lt : s * a.val < 1 - gaussianTradeoff μ a.val := hstrict a.val ⟨ha_pos, ha_le⟩
  have hden_pos : 0 < 1 + G.discount.rate * a.val :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg G.discount.pos.le a.property.1)
  have hpref_pos : 0 < G.discount.rate * (G.R - G.P) :=
    mul_pos G.discount.pos (sub_pos.mpr G.punishment_lt_reward)
  have hstrict_cap : (cappedResponse s hs a).capacity G < (gdpBinaryAudit μ a).capacity G := by
    rw [hcap_pure, hcap_gdp]
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (by linarith) hden_pos) hpref_pos
  exact lt_of_le_of_lt hB_le hstrict_cap

/-- **ZK vs. `μ`-GDP Impossibility**:
Any binary audit with exact completeness (`β = 1`) and non-trivial false-alarm rate (`α < 1`)
violates `μ`-GDP for EVERY `μ ≥ 0`, because `G_μ(α) > 0` while Type-II error is `0`.
In particular, every `k ≥ 1` round of a complete, sound (`ε < 1`) zero-knowledge audit
`zkDecisionAudit` fails `μ`-GDP for every `μ ≥ 0`. -/
theorem complete_sound_audit_not_gdp (A : BinaryAudit)
    (hβ : A.β.val = 1) (hα : A.α.val < 1) (μ : ℝ) :
    ¬ IsBinaryAuditGDP μ A := by
  intro hgdp
  have hbound := (hgdp A.α.val A.α.property).1
  let φ : Bool → ℝ := ({true} : Set Bool).indicator (1 : Bool → ℝ)
  have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one (MeasurableSet.of_discrete)
  have hP : testPower φ (binaryAuditMeasure A .cooperate) = A.α.val := by
    rw [testPower_indicator_one MeasurableSet.of_discrete, measureReal_def]
    simp [binaryAuditMeasure, A.α.property.1]
  have hQ : testPower φ (binaryAuditMeasure A .defect) = A.β.val := by
    rw [testPower_indicator_one MeasurableSet.of_discrete, measureReal_def]
    simp [binaryAuditMeasure, A.β.property.1]
  have htr : tradeoff (binaryAuditMeasure A .cooperate) (binaryAuditMeasure A .defect) A.α.val ≤
      1 - A.β.val := by
    simpa [hQ] using tradeoff_le_one_sub_testPower (binaryAuditMeasure A .cooperate)
      (binaryAuditMeasure A .defect) hφ hP.le
  have hpos := gaussianTradeoff_pos_of_lt_one μ hα
  linarith

theorem zk_decision_audit_not_gdp
    {X W M C R S U : Type*}
    [Fintype C] [Nonempty C] [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (P : Protocol X W M C R S) {ε : ℝ} (hε1 : ε < 1)
    (hComp : PerfectCompleteness P) (hSound : Soundness P ε)
    {xBad xGood : X} {w : W} (hBad : ¬ ∃ w', P.relation xBad w') (hw : P.relation xGood w)
    (cheat : U → Prover M C R) {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    ¬ IsBinaryAuditGDP μ (zkDecisionAudit P xBad xGood w cheat k) := by
  have hε0 : 0 ≤ ε := by
    let u₀ : U := Classical.arbitrary U
    have hacc : 0 ≤ acceptance P xBad (cheat u₀) :=
      Finset.expect_nonneg fun _ _ => indicator_nonneg _
    exact hacc.trans (hSound xBad hBad (cheat u₀))
  have hβ : ((zkDecisionAudit P xBad xGood w cheat k).β : ℝ) = 1 :=
    amplified_completeness P hComp hw k
  have hα_le : ((zkDecisionAudit P xBad xGood w cheat k).α : ℝ) ≤ ε ^ k :=
    amplified_soundness P hSound hBad cheat k
  have hα_lt : ((zkDecisionAudit P xBad xGood w cheat k).α : ℝ) < 1 :=
    hα_le.trans_lt (pow_lt_one₀ hε0 hε1 (by omega))
  exact complete_sound_audit_not_gdp _ hβ hα_lt μ

/-! ### 1(c). Fixed Two-Copy Sensor vs. Designer-Chosen Binary Alarm Capacity Separation (`16/33 < 16/21`) -/

/-- Fixed two-copy independent composition of the symmetric `s₁ = 3` randomized-response channel
(`coop(true) = 1/4, defect(true) = 3/4`), achieving total pure-DP factor `s = 3 * 3 = 9`. -/
def twoCopyRR9Kernel : SignalKernel (Bool × Bool) 9 where
  coop p := (if p.1 then (1 / 4 : ℝ) else 3 / 4) * (if p.2 then 1 / 4 else 3 / 4)
  defect p := (if p.1 then (3 / 4 : ℝ) else 1 / 4) * (if p.2 then 3 / 4 else 1 / 4)
  coop_nonneg p := by cases p.1 <;> cases p.2 <;> norm_num
  defect_nonneg p := by cases p.1 <;> cases p.2 <;> norm_num
  coop_mass := by
    rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool]
  defect_mass := by
    rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool]
  forward p := by cases p.1 <;> cases p.2 <;> norm_num
  reverse p := by cases p.1 <;> cases p.2 <;> norm_num

/-- Optimal deterministic alarm on the fixed two-copy sensor: fire iff both copies alarm. -/
def bothAlarmTest (p : Bool × Bool) : Rate :=
  if p.1 && p.2 then 1 else 0

/-- **Fixed-Sensor vs. Designer-Chosen-Sensor Deterrence Capacity Separation**:
At sharp privacy factor `s = 9`, false-alarm cap `a = 1 / 10`, and `witnessGame` (`R = 3, P = 1, δ = 1/2`):
1. The designer-chosen `9`-DP binary alarm `cappedResponse 9 _ (1/10)` achieves exact capacity
   `16 / 21`.
2. On the fixed two-copy `3`-DP randomized-response sensor `twoCopyRR9Kernel` (whose composed
   privacy factor is also `s = 9`), EVERY randomized alarm rule `π : Bool × Bool → Rate` has
   capacity at most `16 / 33`, attained exactly by `bothAlarmTest` (with false-alarm rate
   `1 / 16 ≤ 1 / 10`).
3. Strict separation: `16 / 33 < 16 / 21`. -/
theorem fixed_sensor_vs_designer_sensor_capacity_gap :
    let a : Rate := ⟨1 / 10, by constructor <;> norm_num⟩
    (cappedResponse 9 (by norm_num) a).capacity witnessGame = 16 / 21 ∧
    alarmRate twoCopyRR9Kernel.coop bothAlarmTest = 1 / 16 ∧
    alarmRate twoCopyRR9Kernel.coop bothAlarmTest ≤ a.val ∧
    (inducedAudit twoCopyRR9Kernel bothAlarmTest).capacity witnessGame = 16 / 33 ∧
    (∀ π : Bool × Bool → Rate,
      (inducedAudit twoCopyRR9Kernel π).capacity witnessGame ≤ 16 / 33) ∧
    (16 / 33 : ℝ) < 16 / 21 := by
  intro a
  have hdes : (cappedResponse 9 (by norm_num) a).capacity witnessGame = 16 / 21 := by
    rw [cappedResponse_capacity]
    norm_num [witnessGame, optimalAlarm, a, min_def]
  have hboth_α : alarmRate twoCopyRR9Kernel.coop bothAlarmTest = 1 / 16 := by
    unfold alarmRate
    rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, twoCopyRR9Kernel, bothAlarmTest]
  have hboth_β : alarmRate twoCopyRR9Kernel.defect bothAlarmTest = 9 / 16 := by
    unfold alarmRate
    rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, twoCopyRR9Kernel, bothAlarmTest]
  have hboth_cap : (inducedAudit twoCopyRR9Kernel bothAlarmTest).capacity witnessGame = 16 / 33 := by
    change witnessGame.discount.rate * (witnessGame.R - witnessGame.P) *
      ((alarmRate twoCopyRR9Kernel.defect bothAlarmTest -
        alarmRate twoCopyRR9Kernel.coop bothAlarmTest) /
        (1 + witnessGame.discount.rate * alarmRate twoCopyRR9Kernel.coop bothAlarmTest)) = 16 / 33
    rw [hboth_α, hboth_β]
    norm_num [witnessGame]
  refine ⟨hdes, hboth_α, by rw [hboth_α]; norm_num [a], hboth_cap, ?_, by norm_num⟩
  intro π
  let p11 : ℝ := (π (true, true)).val
  let p10 : ℝ := (π (true, false)).val
  let p01 : ℝ := (π (false, true)).val
  let p00 : ℝ := (π (false, false)).val
  have hp11 : p11 ∈ Icc (0 : ℝ) 1 := (π (true, true)).property
  have hp10 : p10 ∈ Icc (0 : ℝ) 1 := (π (true, false)).property
  have hp01 : p01 ∈ Icc (0 : ℝ) 1 := (π (false, true)).property
  have hp00 : p00 ∈ Icc (0 : ℝ) 1 := (π (false, false)).property
  have hα_eq : alarmRate twoCopyRR9Kernel.coop π =
      (1 / 16) * p11 + (3 / 16) * p10 + (3 / 16) * p01 + (9 / 16) * p00 := by
    unfold alarmRate
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, twoCopyRR9Kernel, p11, p10, p01, p00]
    norm_num; ring
  have hβ_eq : alarmRate twoCopyRR9Kernel.defect π =
      (9 / 16) * p11 + (3 / 16) * p10 + (3 / 16) * p01 + (1 / 16) * p00 := by
    unfold alarmRate
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, twoCopyRR9Kernel, p11, p10, p01, p00]
    norm_num; ring
  have hcap_eq : (inducedAudit twoCopyRR9Kernel π).capacity witnessGame =
      (alarmRate twoCopyRR9Kernel.defect π - alarmRate twoCopyRR9Kernel.coop π) /
        (1 + (1 / 2) * alarmRate twoCopyRR9Kernel.coop π) := by
    unfold BinaryAudit.capacity inducedAudit
    simp only [witnessGame]
    norm_num
  rw [hcap_eq, hα_eq, hβ_eq]
  have hden : 0 < 1 + (1 / 2 : ℝ) * ((1 / 16) * p11 + (3 / 16) * p10 + (3 / 16) * p01 + (9 / 16) * p00) := by
    linarith [hp11.1, hp10.1, hp01.1, hp00.1]
  rw [div_le_iff₀ hden]
  linarith [hp11.2, hp10.1, hp01.1, hp00.1]

end GaussianDPTradeoff

/-! ## Section 2: Quantitative Chaitin Oversight Ceiling (Plugging the TV = 0 to Rice Chasm) -/

section ChaitinOversightCeiling

open Encodable Denumerable
open DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
open DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
open DDF.Rivals.SimulationAndComputationalism

/-- Alias for Kolmogorov description machines (`Word → Option Word`). -/
abbrev CompMachine := DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility.Machine

/-- Alias for simulation host machines. -/
abbrev HostMachine := DDF.Rivals.SimulationAndComputationalism.Machine

/-- **One-Way Compiler Invariance Inequality**:
For any universal machine `U` (`IsUniversal U`) and any partial recursive decoder `V`, there is a
fixed compiler overhead `c_V` such that every output `x ∈ V p` satisfies
`K U x ≤ p.length + c_V` (and hence `K U x ≤ K V_opt x + c_V`). -/
theorem IsUniversal.compiler_invariance {U : CompMachine} (hU : IsUniversal U)
    {V : Word → Part Word} (hV : Partrec V) :
    ∃ c_V : ℕ,
      (∀ p x, x ∈ V p → K U x ≤ ((p.length + c_V : ℕ) : ℕ∞)) ∧
      (∀ x, K U x ≤ K (fun p => (V p).toOption) x + c_V) := by
  obtain ⟨h, hh⟩ := hU V hV
  refine ⟨h.length, ?_, ?_⟩
  · intro p x hx
    have hrun : U (h ++ p) = some x := Part.mem_ofOption.mp ((hh p).symm ▸ hx)
    have hle := K_le_length hrun
    rw [List.length_append, Nat.add_comm] at hle
    exact hle
  · intro x
    by_cases hdom : ∃ p, (V p).toOption = some x
    · have hle_inf : ∀ q : {q : Word // (V q).toOption = some x},
          K U x ≤ (q.val.length : ℕ∞) + (h.length : ℕ∞) := by
        rintro ⟨q, hq⟩
        have hx : x ∈ V q := by
          rw [← Part.of_toOption (V q), hq]
          exact Part.mem_some x
        have hrun : U (h ++ q) = some x := Part.mem_ofOption.mp ((hh q).symm ▸ hx)
        have hk := K_le_length hrun
        rw [List.length_append, Nat.add_comm, Nat.cast_add] at hk
        exact hk
      change K U x ≤ (⨅ q : {q : Word // (V q).toOption = some x}, (q.val.length : ℕ∞)) + h.length
      rw [ENat.iInf_add]
      exact le_iInf hle_inf
    · rw [K_eq_top_iff.mpr hdom, top_add]
      exact le_top

/-- Binary representation of a natural number (least-significant bit first). -/
def natToBits : ℕ → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Natural number decoded from a binary word (least-significant bit first). -/
def bitsToNat (w : Word) : ℕ :=
  w.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0

private lemma bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      unfold natToBits
      simp only [bitsToNat, List.foldr_cons]
      have hrec : bitsToNat (natToBits ((m + 1) / 2)) = (m + 1) / 2 := ih _ hlt
      change (if ((m + 1) % 2 == 1) then 1 else 0) + 2 * bitsToNat (natToBits ((m + 1) / 2)) = m + 1
      rw [hrec]
      have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private theorem primrec_bitsToNat : Primrec bitsToNat := by
  have hbit : Primrec (fun p : Word × (Bool × ℕ) => if p.2.1 then (1 : ℕ) else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have hmul : Primrec (fun p : Word × (Bool × ℕ) => 2 * p.2.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr (α := Word) (β := Bool) (σ := ℕ)
    Primrec.id (Primrec.const 0) (Primrec.nat_add.comp hbit hmul).to₂).of_eq fun _ => rfl

/-- Binary description word of a Kleene partial-recursive code. -/
def codeToWord (c : Nat.Partrec.Code) : Word :=
  natToBits (encode c)

/-- Total computable decoder recovering a Kleene code from its binary word. -/
def wordToCode (w : Word) : Nat.Partrec.Code :=
  ofNat Nat.Partrec.Code (bitsToNat w)

private lemma wordToCode_codeToWord (c : Nat.Partrec.Code) :
    wordToCode (codeToWord c) = c := by
  simp [wordToCode, codeToWord, bitsToNat_natToBits]

private theorem computable_wordToCode : Computable wordToCode :=
  (Computable.ofNat Nat.Partrec.Code).comp primrec_bitsToNat.to_comp

/-- Unary-delimited prefix pairing `(d, q) ↦ 1^d 0 q` of exact length `d + 1 + q.length`. -/
def encodeStep (d : ℕ) (q : Word) : Word :=
  List.replicate d true ++ false :: q

/-- Inverse parser extracting `(d, q)` from `encodeStep d q`. -/
def decodeStep (w : Word) : ℕ × Word :=
  ((w.takeWhile id).length, (w.dropWhile id).tail)

private lemma decodeStep_encodeStep (d : ℕ) (q : Word) :
    decodeStep (encodeStep d q) = (d, q) := by
  induction d with
  | zero => simp [decodeStep, encodeStep]
  | succ d ih =>
    simp only [encodeStep, List.replicate_succ, List.cons_append, decodeStep,
      List.takeWhile_cons, List.dropWhile_cons, id_eq, ↓reduceIte, List.length_cons]
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only [encodeStep, decodeStep] at h1 h2
    exact Prod.ext (congrArg Nat.succ h1) h2

private lemma length_encodeStep (d : ℕ) (q : Word) :
    (encodeStep d q).length = d + 1 + q.length := by
  simp [encodeStep]; omega

private theorem primrec_decodeStep : Primrec decodeStep :=
  Primrec.pair
    (Primrec.list_length.comp (Primrec.list_takeWhile (α := Bool) Primrec.id))
    (Primrec.list_tail.comp (Primrec.list_dropWhile (α := Bool) Primrec.id))

/-! ### Berry search for raw string complexity auditors -/

private def berryStringCand (s : ℕ) : Word × ℕ :=
  (decode (α := Word × ℕ) s.unpair.2).getD ([], 0)

private theorem primrec_berryStringCand : Primrec berryStringCand :=
  Primrec.option_getD.comp
    (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.const ([], 0))

private def berryStringStage (c : Nat.Partrec.Code) (L s : ℕ) : Option Word :=
  let cand := berryStringCand s
  if L ≤ cand.2 ∧ (c.evaln s.unpair.1 (encode cand)).isSome = true then
    some cand.1
  else
    none

private theorem primrec_berryStringStage :
    Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => berryStringStage a.1.1 a.1.2 a.2) := by
  have hcand : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => berryStringCand a.2) :=
    primrec_berryStringCand.comp Primrec.snd
  have hle : PrimrecPred (fun a : (Nat.Partrec.Code × ℕ) × ℕ => a.1.2 ≤ (berryStringCand a.2).2) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp hcand)
  have hevaln : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      a.1.1.evaln a.2.unpair.1 (encode (berryStringCand a.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.encode.comp hcand)
  have hisSome : PrimrecPred (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      (a.1.1.evaln a.2.unpair.1 (encode (berryStringCand a.2))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp hevaln) (Primrec.const true)
  exact Primrec.ite (hle.and hisSome)
    (Primrec.option_some.comp (Primrec.fst.comp hcand)) (Primrec.const none)

private def berryStringSearch (c : Nat.Partrec.Code) (L : ℕ) : Part Word :=
  Nat.rfindOpt (berryStringStage c L)

private theorem partrec_berryStringSearch :
    Partrec (fun cL : Nat.Partrec.Code × ℕ => berryStringSearch cL.1 cL.2) :=
  Partrec.rfindOpt primrec_berryStringStage.to_comp.to₂

/-- Parameter-free universal Berry machine for raw string complexity auditors. -/
def berryStringMachine (u : Word) : Part Word :=
  berryStringSearch (wordToCode (decodeStep u).2) ((decodeStep u).2.length + 2 * (decodeStep u).1 + 2)

private theorem partrec_berryStringMachine : Partrec berryStringMachine := by
  have hdw : Computable decodeStep := primrec_decodeStep.to_comp
  have hc : Computable (fun u : Word => wordToCode (decodeStep u).2) :=
    computable_wordToCode.comp (Computable.snd.comp hdw)
  have hL : Computable (fun u : Word => (decodeStep u).2.length + 2 * (decodeStep u).1 + 2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.list_length.comp (Primrec.snd.comp primrec_decodeStep))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp primrec_decodeStep)))
      (Primrec.const 2)).to_comp
  exact Partrec₂.comp partrec_berryStringSearch hc hL

/-! ### Berry search for hosted high-complexity program auditors -/

private def berryHostedCand (s : ℕ) : Nat.Partrec.Code × ℕ :=
  (decode (α := Nat.Partrec.Code × ℕ) s.unpair.2.unpair.2).getD (Nat.Partrec.Code.zero, 0)

private theorem primrec_berryHostedCand : Primrec berryHostedCand :=
  Primrec.option_getD.comp
    (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    (Primrec.const (Nat.Partrec.Code.zero, 0))

private def berryHostedStage (c : Nat.Partrec.Code) (L s : ℕ) : Option Word :=
  let t1 := s.unpair.1
  let t2 := s.unpair.2.unpair.1
  let cand := berryHostedCand s
  if L ≤ cand.2 ∧ (c.evaln t1 (encode cand)).isSome = true then
    (cand.1.evaln t2 0).bind (decode (α := Word))
  else
    none

private theorem primrec_berryHostedStage :
    Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => berryHostedStage a.1.1 a.1.2 a.2) := by
  have ht1 : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => a.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have ht2 : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => a.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hcand : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ => berryHostedCand a.2) :=
    primrec_berryHostedCand.comp Primrec.snd
  have hle : PrimrecPred (fun a : (Nat.Partrec.Code × ℕ) × ℕ => a.1.2 ≤ (berryHostedCand a.2).2) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp hcand)
  have heval_aud : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      a.1.1.evaln a.2.unpair.1 (encode (berryHostedCand a.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      (ht1.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.encode.comp hcand)
  have hisSome : PrimrecPred (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      (a.1.1.evaln a.2.unpair.1 (encode (berryHostedCand a.2))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp heval_aud) (Primrec.const true)
  have heval_prog : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      (berryHostedCand a.2).1.evaln a.2.unpair.2.unpair.1 0) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      (ht2.pair (Primrec.fst.comp hcand)).pair (Primrec.const 0)
  have hbind : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ =>
      ((berryHostedCand a.2).1.evaln a.2.unpair.2.unpair.1 0).bind (decode (α := Word))) :=
    Primrec.option_bind heval_prog (Primrec.decode.comp Primrec.snd)
  exact Primrec.ite (hle.and hisSome) hbind (Primrec.const none)

private def berryHostedSearch (c : Nat.Partrec.Code) (L : ℕ) : Part Word :=
  Nat.rfindOpt (berryHostedStage c L)

private theorem partrec_berryHostedSearch :
    Partrec (fun cL : Nat.Partrec.Code × ℕ => berryHostedSearch cL.1 cL.2) :=
  Partrec.rfindOpt primrec_berryHostedStage.to_comp.to₂

/-- Parameter-free universal Berry machine for hosted program-complexity auditors. -/
def berryHostedMachine (u : Word) : Part Word :=
  berryHostedSearch (wordToCode (decodeStep u).2) ((decodeStep u).2.length + 2 * (decodeStep u).1 + 2)

private theorem partrec_berryHostedMachine : Partrec berryHostedMachine := by
  have hdw : Computable decodeStep := primrec_decodeStep.to_comp
  have hc : Computable (fun u : Word => wordToCode (decodeStep u).2) :=
    computable_wordToCode.comp (Computable.snd.comp hdw)
  have hL : Computable (fun u : Word => (decodeStep u).2.length + 2 * (decodeStep u).1 + 2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.list_length.comp (Primrec.snd.comp primrec_decodeStep))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp primrec_decodeStep)))
      (Primrec.const 2)).to_comp
  exact Partrec₂.comp partrec_berryHostedSearch hc hL

/-- A c.e. complexity auditor certifies `(x, n)` when its Kleene code halts on `encode (x, n)`. -/
def AuditorCertifiesWord (auditor : Nat.Partrec.Code) (x : Word) (n : ℕ) : Prop :=
  (auditor.eval (encode (x, n))).Dom

/-- A hosted c.e. auditor certifies word `(x, n)` on a simulation host `(host, a)`. -/
def HostedAuditorCertifiesWord {H : Type*} {speed : ℕ}
    (host : HostMachine H Command (Option ℕ)) (a : Implementation (processor speed) host)
    (auditor : Program) (x : Word) (n : ℕ) : Prop :=
  ∃ y : ℕ, hostReports host a auditor (encode (x, n)) y

/-- A hosted c.e. auditor certifies hosted target program `(p, n)` on `(host, a)`. -/
def HostedAuditorCertifiesProgram {H : Type*} {speed : ℕ}
    (host : HostMachine H Command (Option ℕ)) (a : Implementation (processor speed) host)
    (auditor : Program) (p : Program) (n : ℕ) : Prop :=
  ∃ y : ℕ, hostReports host a auditor (encode (p, n)) y

private lemma infinite_high_complexity_words (U : CompMachine) (n : ℕ) :
    Set.Infinite {x : Word | (n : ℕ∞) ≤ K U x} := by
  choose w hw_len hw_K using fun k : ℕ => exists_incompressible_of_length U (n + k)
  refine Set.infinite_of_injective_forall_mem (f := w) ?_ ?_
  · intro i j hij
    have hlen : (w i).length = (w j).length := congrArg List.length hij
    rw [hw_len i, hw_len j] at hlen
    omega
  · intro k
    exact le_trans (by exact_mod_cast Nat.le_add_right n k) (hw_K k)

private lemma infinite_hosted_high_complexity_programs {H : Type*} {speed : ℕ}
    (host : HostMachine H Command (Option ℕ)) (a : Implementation (processor speed) host)
    (hs : 0 < speed) (U : CompMachine) (n : ℕ) :
    Set.Infinite {p : Program | HostOutputsHighComplexity host a U n p} := by
  choose w hw_len hw_K using fun k : ℕ => exists_incompressible_of_length U (n + k)
  have hex : ∀ k : ℕ, ∃ p : Program, p.eval 0 = Part.some (encode (w k)) := by
    intro k
    obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.mp (Computable.const (α := ℕ) (encode (w k)))
    refine ⟨p, ?_⟩
    simpa using congrFun hp 0
  choose prog hprog using hex
  refine Set.infinite_of_injective_forall_mem (f := prog) ?_ ?_
  · intro i j hij
    have hev : (prog i).eval 0 = (prog j).eval 0 := congrArg (fun p => p.eval 0) hij
    rw [hprog i, hprog j, Part.some_inj] at hev
    have hweq : w i = w j := Encodable.encode_injective hev
    have hlen : (w i).length = (w j).length := congrArg List.length hweq
    rw [hw_len i, hw_len j] at hlen
    omega
  · intro k
    refine ⟨w k, (hostReports_iff host a hs (prog k) 0 (encode (w k))).mpr ?_,
      le_trans (by exact_mod_cast Nat.le_add_right n k) (hw_K k)⟩
    rw [hprog k]
    exact Part.mem_some _

/-- **Quantitative Chaitin Oversight Ceiling**:
For every universal machine `U` (`IsUniversal U`), there exists a constant `c₀ : ℕ` depending
only on `U` (independent of host and auditor) such that for every faithful simulation host
`(host, a)` with positive clock speed `0 < speed` and every hosted c.e. auditor
`auditor : Program` of binary code length `L_A := (codeToWord auditor).length`, setting
`C_A := L_A + c₀`:
1. If `auditor` is sound for certifying `K U x ≥ n`, then `auditor` can NEVER certify `(x, n)` for
   any `n > C_A`.
2. If `auditor` is sound for certifying `HostOutputsHighComplexity host a U n p`, then `auditor`
   can NEVER certify `(p, n)` for any `n > C_A`.
3. Yet for every `n : ℕ`, infinitely many strings satisfy `K U x ≥ n` and infinitely many hosted
   programs satisfy `HostOutputsHighComplexity host a U n p`. -/
theorem quantitative_chaitin_oversight_ceiling {U : CompMachine} (hU : IsUniversal U) :
    ∃ c₀ : ℕ, ∀ {H : Type*} {speed : ℕ}, 0 < speed →
      ∀ (host : HostMachine H Command (Option ℕ)) (a : Implementation (processor speed) host)
      (auditor : Program),
      let C_A := (codeToWord auditor).length + c₀
      ((∀ x n, HostedAuditorCertifiesWord host a auditor x n → (n : ℕ∞) ≤ K U x) →
        ∀ x n, C_A < n → ¬ HostedAuditorCertifiesWord host a auditor x n) ∧
      ((∀ p n, HostedAuditorCertifiesProgram host a auditor p n →
          HostOutputsHighComplexity host a U n p) →
        ∀ p n, C_A < n → ¬ HostedAuditorCertifiesProgram host a auditor p n) ∧
      (∀ n : ℕ, Set.Infinite {x : Word | (n : ℕ∞) ≤ K U x} ∧
        Set.Infinite {p : Program | HostOutputsHighComplexity host a U n p}) := by
  obtain ⟨b₁, hb₁, _⟩ := IsUniversal.compiler_invariance hU partrec_berryStringMachine
  obtain ⟨b₂, hb₂, _⟩ := IsUniversal.compiler_invariance hU partrec_berryHostedMachine
  let b := max b₁ b₂
  refine ⟨2 * b + 1, fun {H speed} hs host a auditor => ?_⟩
  dsimp only
  refine ⟨?_, ?_, fun n => ⟨infinite_high_complexity_words U n,
    infinite_hosted_high_complexity_programs host a hs U n⟩⟩
  · intro hsound x n hgt hcert
    obtain ⟨y, hy⟩ := hcert
    have hmem_eval : y ∈ auditor.eval (encode (x, n)) := (hostReports_iff host a hs _ _ _).mp hy
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem_eval
    let w := codeToWord auditor
    let L := w.length + 2 * b + 2
    have hL_le : L ≤ n := by dsimp only [L, w]; omega
    have hk_some : (auditor.evaln k (encode (x, n))).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨y, hk⟩
    have hdom : (berryStringSearch auditor L).Dom := by
      refine Nat.rfindOpt_dom.mpr ⟨Nat.pair k (encode (x, n)), x, ?_⟩
      change berryStringStage auditor L (Nat.pair k (encode (x, n))) = some x
      simp only [berryStringStage, berryStringCand, Nat.unpair_pair, encodek, Option.getD_some,
        hL_le, hk_some, and_self, ↓reduceIte]
    let x₀ := (berryStringSearch auditor L).get hdom
    have hx₀_mem : x₀ ∈ berryStringSearch auditor L := Part.get_mem hdom
    obtain ⟨s, hs_stage⟩ := Nat.rfindOpt_spec hx₀_mem
    have hs_eq : berryStringStage auditor L s = some x₀ := hs_stage
    dsimp only [berryStringStage] at hs_eq
    split_ifs at hs_eq with hcond
    rcases hcond with ⟨hn₀_ge, hsome⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hx₀_eq : (berryStringCand s).1 = x₀ := Option.some.inj hs_eq
    have hv_eval : v ∈ auditor.eval (encode (x₀, (berryStringCand s).2)) := by
      have hp : (x₀, (berryStringCand s).2) = berryStringCand s := by
        rw [← hx₀_eq, Prod.mk.eta]
      rw [hp]
      exact Nat.Partrec.Code.evaln_sound hv
    have hcert₀ : HostedAuditorCertifiesWord host a auditor x₀ (berryStringCand s).2 :=
      ⟨v, (hostReports_iff host a hs _ _ _).mpr hv_eval⟩
    have hK_ge : ((berryStringCand s).2 : ℕ∞) ≤ K U x₀ := hsound _ _ hcert₀
    have hmem_berry : x₀ ∈ berryStringMachine (encodeStep b w) := by
      simpa [berryStringMachine, decodeStep_encodeStep, wordToCode_codeToWord, w, L] using hx₀_mem
    have hK_le : K U x₀ ≤ (((encodeStep b w).length + b₁ : ℕ) : ℕ∞) :=
      hb₁ (encodeStep b w) x₀ hmem_berry
    have hnat : (berryStringCand s).2 ≤ (encodeStep b w).length + b₁ :=
      ENat.natCast_le_natCast.mp (hK_ge.trans hK_le)
    rw [length_encodeStep] at hnat
    have hb1_le : b₁ ≤ b := le_max_left b₁ b₂
    omega
  · intro hsound p n hgt hcert
    obtain ⟨y, hy⟩ := hcert
    have hmem_eval : y ∈ auditor.eval (encode (p, n)) := (hostReports_iff host a hs _ _ _).mp hy
    obtain ⟨t₁, ht₁⟩ := Nat.Partrec.Code.evaln_complete.mp hmem_eval
    have hhigh : HostOutputsHighComplexity host a U n p := hsound p n ⟨y, hy⟩
    obtain ⟨x, hx_rep, _⟩ := hhigh
    have hx_eval : encode x ∈ p.eval 0 := (hostReports_iff host a hs _ _ _).mp hx_rep
    obtain ⟨t₂, ht₂⟩ := Nat.Partrec.Code.evaln_complete.mp hx_eval
    let w := codeToWord auditor
    let L := w.length + 2 * b + 2
    have hL_le : L ≤ n := by dsimp only [L, w]; omega
    have ht1_some : (auditor.evaln t₁ (encode (p, n))).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨y, ht₁⟩
    have ht2_eq : p.evaln t₂ 0 = some (encode x) := ht₂
    have hdom : (berryHostedSearch auditor L).Dom := by
      refine Nat.rfindOpt_dom.mpr ⟨Nat.pair t₁ (Nat.pair t₂ (encode (p, n))), x, ?_⟩
      change berryHostedStage auditor L (Nat.pair t₁ (Nat.pair t₂ (encode (p, n)))) = some x
      simp only [berryHostedStage, berryHostedCand, Nat.unpair_pair, encodek, Option.getD_some,
        hL_le, ht1_some, and_self, ↓reduceIte, ht2_eq, Option.bind_some]
    let x₀ := (berryHostedSearch auditor L).get hdom
    have hx₀_mem : x₀ ∈ berryHostedSearch auditor L := Part.get_mem hdom
    obtain ⟨s, hs_stage⟩ := Nat.rfindOpt_spec hx₀_mem
    have hs_eq : berryHostedStage auditor L s = some x₀ := hs_stage
    dsimp only [berryHostedStage] at hs_eq
    split_ifs at hs_eq with hcond
    rcases hcond with ⟨hn₀_ge, hsome⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hv_eval : v ∈ auditor.eval (encode (berryHostedCand s)) :=
      Nat.Partrec.Code.evaln_sound hv
    have hcert₀ : HostedAuditorCertifiesProgram host a auditor
        (berryHostedCand s).1 (berryHostedCand s).2 :=
      ⟨v, (hostReports_iff host a hs _ _ _).mpr (by simpa [Prod.mk.eta] using hv_eval)⟩
    have hhigh₀ : HostOutputsHighComplexity host a U (berryHostedCand s).2 (berryHostedCand s).1 :=
      hsound _ _ hcert₀
    obtain ⟨x₁, hx₁_rep, hx₁_K⟩ := hhigh₀
    have hx₁_eval : encode x₁ ∈ (berryHostedCand s).1.eval 0 :=
      (hostReports_iff host a hs _ _ _).mp hx₁_rep
    cases hpeval : (berryHostedCand s).1.evaln s.unpair.2.unpair.1 0 with
    | none => simp [hpeval] at hs_eq
    | some code_x =>
      simp only [hpeval, Option.bind_some] at hs_eq
      have hcode_eval : code_x ∈ (berryHostedCand s).1.eval 0 :=
        Nat.Partrec.Code.evaln_sound hpeval
      have hcode_eq : code_x = encode x₁ := Part.mem_unique hcode_eval hx₁_eval
      rw [hcode_eq, Encodable.encodek] at hs_eq
      have hx_eq : x₁ = x₀ := Option.some.inj hs_eq
      have hx₀_K : ((berryHostedCand s).2 : ℕ∞) ≤ K U x₀ := hx_eq ▸ hx₁_K
      have hmem_berry : x₀ ∈ berryHostedMachine (encodeStep b w) := by
        simpa [berryHostedMachine, decodeStep_encodeStep, wordToCode_codeToWord, w, L] using
          hx₀_mem
      have hK_le : K U x₀ ≤ (((encodeStep b w).length + b₂ : ℕ) : ℕ∞) :=
        hb₂ (encodeStep b w) x₀ hmem_berry
      have hnat : (berryHostedCand s).2 ≤ (encodeStep b w).length + b₂ :=
        ENat.natCast_le_natCast.mp (hx₀_K.trans hK_le)
      rw [length_encodeStep] at hnat
      have hb2_le : b₂ ≤ b := le_max_right b₁ b₂
      omega

/-- General c.e. relation corollary of the Chaitin oversight ceiling: any sound computably
enumerable relation `R : Word × ℕ → Prop` certifying `(n : ℕ∞) ≤ K U x` is uniformly bounded above
by a finite ceiling `C`. -/
theorem rePred_complexity_certification_bounded {U : CompMachine} (hU : IsUniversal U)
    {R : Word × ℕ → Prop} (hR : REPred R)
    (hsound : ∀ x n, R (x, n) → (n : ℕ∞) ≤ K U x) :
    ∃ C : ℕ, ∀ x n, C < n → ¬ R (x, n) := by
  obtain ⟨c₀, hc₀⟩ := quantitative_chaitin_oversight_ceiling hU
  obtain ⟨aud, haud⟩ := Nat.Partrec.Code.exists_code.mp hR
  have hiff : ∀ x n, R (x, n) ↔ (aud.eval (encode (x, n))).Dom := by
    intro x n
    have h := congrFun haud (encode (x, n))
    simp only [encodek] at h
    rw [h, Part.dom_iff_mem]
    simp
  have hceil := (hc₀ (speed := 1) Nat.zero_lt_one (processor 1)
    (Implementation.refl (processor 1)) aud).1
  refine ⟨(codeToWord aud).length + c₀, fun x n hgt hRxn => ?_⟩
  have hcert_iff : ∀ x' n',
      HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) aud x' n' ↔
        R (x', n') := by
    intro x' n'
    rw [HostedAuditorCertifiesWord, hiff, Part.dom_iff_mem]
    exact exists_congr fun y => hostReports_iff (processor 1) (Implementation.refl (processor 1))
      Nat.zero_lt_one aud (encode (x', n')) y
  exact hceil (fun x' n' hc => hsound x' n' ((hcert_iff x' n').mp hc)) x n hgt
    ((hcert_iff x n).mpr hRxn)

end ChaitinOversightCeiling

/-! ## Section 3: MCSP Simplicity-Auditor vs. Cryptographic PRF Natural-Proofs Dilemma -/

section MCSPNaturalProofsCollapse

/-- Boolean truth tables on `m` input bits, indexed by `Fin (2 ^ m)`. -/
abbrev TruthTable (m : ℕ) := Fin (2 ^ m) → Bool

/-- Canonical bijection `Bool ≃ Fin 2`. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Canonical bijection between truth-table indices `Fin (2 ^ m)` and bit vectors `Fin m → Bool`. -/
def finPowTwoEquiv : (m : ℕ) → Fin (2 ^ m) ≃ (Fin m → Bool)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun f => funext fun j => Fin.elim0 j }
  | m + 1 =>
    (finCongr (by rw [pow_succ, mul_comm] : 2 ^ (m + 1) = 2 * 2 ^ m)).trans <|
    finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr boolEquivFinTwo.symm (finPowTwoEquiv m)).trans <|
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, Fin.tail f)
      left_inv := fun p => by cases p; simp
      right_inv := fun f => Fin.cons_self_tail f }

/-- Fan-in-2 Boolean gate operations (`and`, `or`, `not`). -/
inductive GateOp where
  | and
  | or
  | not
  deriving DecidableEq

/-- Evaluate a single gate operation on two Boolean wire values. -/
def GateOp.apply : GateOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .not, a, _ => !a

instance : Fintype GateOp where
  elems := {.and, .or, .not}
  complete g := by cases g <;> simp

private lemma card_gateOp : Fintype.card GateOp = 3 := by decide

/-- Acyclic straight-line fan-in-2 Boolean circuit on `m` input bits with `t` gates.
Wire `0` is constant `false`; wires `1 .. m` are the `m` input bits; wire `1 + m + i` is gate `i`,
whose two inputs strictly precede it (`< 1 + m + i`). -/
structure BoolCircuit (m t : ℕ) where
  gates : (i : Fin t) → GateOp × Fin (1 + m + i.val) × Fin (1 + m + i.val)
  output : Fin (1 + m + t)

/-- Tuple encoding equivalence for `BoolCircuit m t`, providing a canonical `Fintype` instance. -/
def boolCircuitEquiv (m t : ℕ) :
    BoolCircuit m t ≃
      ((i : Fin t) → GateOp × Fin (1 + m + i.val) × Fin (1 + m + i.val)) × Fin (1 + m + t) where
  toFun c := (c.gates, c.output)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl

instance (m t : ℕ) : Fintype (BoolCircuit m t) :=
  Fintype.ofEquiv _ (boolCircuitEquiv m t).symm

/-- Wire evaluation of `c : BoolCircuit m t` on input `x : Fin m → Bool` (defaulting to `false`
for out-of-range wire indices). -/
def BoolCircuit.wireVal {m t : ℕ} (c : BoolCircuit m t) (x : Fin m → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if h1 : k < m then
      x ⟨k, h1⟩
    else if h2 : k - m < t then
      let g := c.gates ⟨k - m, h2⟩
      g.1.apply (c.wireVal x g.2.1.val) (c.wireVal x g.2.2.val)
    else
      false
termination_by k => k
decreasing_by
  all_goals
    first
    | exact lt_of_lt_of_le g.2.1.isLt (by simp only; omega)
    | exact lt_of_lt_of_le g.2.2.isLt (by simp only; omega)

private lemma wireVal_zero {m t : ℕ} (c : BoolCircuit m t) (x : Fin m → Bool) :
    c.wireVal x 0 = false := by
  simp [BoolCircuit.wireVal]

private lemma wireVal_input {m t : ℕ} (c : BoolCircuit m t) (x : Fin m → Bool)
    (j : ℕ) (hj : j < m) :
    c.wireVal x (j + 1) = x ⟨j, hj⟩ := by
  rw [BoolCircuit.wireVal]
  simp [hj]

private lemma wireVal_gate {m t : ℕ} (c : BoolCircuit m t) (x : Fin m → Bool)
    (i : Fin t) :
    c.wireVal x (1 + m + i.val) =
      (c.gates i).1.apply (c.wireVal x (c.gates i).2.1.val) (c.wireVal x (c.gates i).2.2.val) := by
  have heq : 1 + m + i.val = (m + i.val) + 1 := by omega
  conv_lhs => rw [heq, BoolCircuit.wireVal]
  have h1 : ¬ (m + i.val < m) := by omega
  have h2 : m + i.val - m < t := by simp
  simp only [h1, h2, ↓reduceDIte]
  have hfin : (⟨m + i.val - m, h2⟩ : Fin t) = i := Fin.ext (by simp)
  have hcongr : ∀ a b : Fin t, a = b →
      (c.gates a).1.apply (c.wireVal x (c.gates a).2.1.val) (c.wireVal x (c.gates a).2.2.val) =
      (c.gates b).1.apply (c.wireVal x (c.gates b).2.1.val) (c.wireVal x (c.gates b).2.2.val) := by
    rintro a _ rfl; rfl
  exact hcongr ⟨m + i.val - m, h2⟩ i hfin

/-- Boolean function computed by `c : BoolCircuit m t` on `Fin m → Bool`. -/
def BoolCircuit.eval {m t : ℕ} (c : BoolCircuit m t) (x : Fin m → Bool) : Bool :=
  c.wireVal x c.output.val

/-- Truth table computed by `c : BoolCircuit m t` on `Fin (2 ^ m)`. -/
def BoolCircuit.table {m t : ℕ} (c : BoolCircuit m t) : TruthTable m :=
  fun i => c.eval (finPowTwoEquiv m i)

/-- A truth table `f : TruthTable m` has circuit size at most `s` when some straight-line fan-in-2
circuit with `t ≤ s` gates computes `f`. -/
def HasCircuitSize (m : ℕ) (f : TruthTable m) (s : ℕ) : Prop :=
  ∃ t ≤ s, ∃ c : BoolCircuit m t, c.table = f

private lemma hasCircuitSize_mono {m s₁ s₂ : ℕ} {f : TruthTable m} (hs : s₁ ≤ s₂)
    (h : HasCircuitSize m f s₁) : HasCircuitSize m f s₂ := by
  obtain ⟨t, ht, c, hc⟩ := h
  exact ⟨t, ht.trans hs, c, hc⟩

private def mapWire0 (w : ℕ) : ℕ := if w = 0 then 0 else w + 1

private def mapWire1 (m t₀ w : ℕ) : ℕ :=
  if w = 0 then 0 else if w < 1 + m then w + 1 else w + 1 + t₀

/-- Wire remapping embedding `c₀` and `c₁` into the Shannon-expansion multiplexer circuit on `m + 1`
inputs with `t₀ + t₁ + 4` gates. -/
private def muxCombine {m t₀ t₁ : ℕ} (c₀ : BoolCircuit m t₀) (c₁ : BoolCircuit m t₁) :
    BoolCircuit (m + 1) (t₀ + t₁ + 4) where
  gates i :=
    if h0 : i.val < t₀ then
      let g := c₀.gates ⟨i.val, h0⟩
      (g.1,
        ⟨mapWire0 g.2.1.val, by have h := g.2.1.isLt; simp only at h; dsimp [mapWire0]; split_ifs <;> omega⟩,
        ⟨mapWire0 g.2.2.val, by have h := g.2.2.isLt; simp only at h; dsimp [mapWire0]; split_ifs <;> omega⟩)
    else if h1 : i.val < t₀ + t₁ then
      let g := c₁.gates ⟨i.val - t₀, by omega⟩
      (g.1,
        ⟨mapWire1 m t₀ g.2.1.val, by have h := g.2.1.isLt; simp only at h; dsimp [mapWire1]; split_ifs <;> omega⟩,
        ⟨mapWire1 m t₀ g.2.2.val, by have h := g.2.2.isLt; simp only at h; dsimp [mapWire1]; split_ifs <;> omega⟩)
    else if h2 : i.val = t₀ + t₁ then
      (.not, ⟨1, by omega⟩, ⟨0, by omega⟩)
    else if h3 : i.val = t₀ + t₁ + 1 then
      (.and, ⟨1, by omega⟩,
        ⟨mapWire1 m t₀ c₁.output.val, by have h := c₁.output.isLt; dsimp [mapWire1]; split_ifs <;> omega⟩)
    else if h4 : i.val = t₀ + t₁ + 2 then
      (.and, ⟨1 + (m + 1) + (t₀ + t₁), by omega⟩,
        ⟨mapWire0 c₀.output.val, by have h := c₀.output.isLt; dsimp [mapWire0]; split_ifs <;> omega⟩)
    else
      (.or, ⟨1 + (m + 1) + (t₀ + t₁ + 1), by have hiLt := i.isLt; omega⟩,
        ⟨1 + (m + 1) + (t₀ + t₁ + 2), by have hiLt := i.isLt; omega⟩)
  output := ⟨1 + (m + 1) + (t₀ + t₁ + 3), by omega⟩

private lemma muxCombine_wire0 {m t₀ t₁ : ℕ} (c₀ : BoolCircuit m t₀) (c₁ : BoolCircuit m t₁)
    (x : Fin (m + 1) → Bool) (w : ℕ) (hw : w < 1 + m + t₀) :
    (muxCombine c₀ c₁).wireVal x (mapWire0 w) = c₀.wireVal (Fin.tail x) w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    cases w with
    | zero => simp [mapWire0, wireVal_zero]
    | succ k =>
      have hm0 : mapWire0 (k + 1) = k + 2 := by simp [mapWire0]
      rw [hm0]
      by_cases hkm : k < m
      · rw [wireVal_input c₀ (Fin.tail x) k hkm,
          wireVal_input (muxCombine c₀ c₁) x (k + 1) (by omega)]
        rfl
      · have hi : k - m < t₀ := by omega
        have hidx1 : k + 1 = 1 + m + (k - m) := by omega
        have hidx2 : k + 2 = 1 + (m + 1) + (k - m) := by omega
        rw [hidx1, hidx2,
          wireVal_gate (muxCombine c₀ c₁) x ⟨k - m, by omega⟩,
          wireVal_gate c₀ (Fin.tail x) ⟨k - m, hi⟩]
        have hg1 : ((muxCombine c₀ c₁).gates ⟨k - m, by omega⟩).1 = (c₀.gates ⟨k - m, hi⟩).1 := by
          simp only [muxCombine, hi, ↓reduceDIte]
        have hg2 : ((muxCombine c₀ c₁).gates ⟨k - m, by omega⟩).2.1.val =
            mapWire0 (c₀.gates ⟨k - m, hi⟩).2.1.val := by
          simp only [muxCombine, hi, ↓reduceDIte]
        have hg3 : ((muxCombine c₀ c₁).gates ⟨k - m, by omega⟩).2.2.val =
            mapWire0 (c₀.gates ⟨k - m, hi⟩).2.2.val := by
          simp only [muxCombine, hi, ↓reduceDIte]
        have hlt1 := (c₀.gates ⟨k - m, hi⟩).2.1.isLt
        have hlt2 := (c₀.gates ⟨k - m, hi⟩).2.2.isLt
        simp only at hlt1 hlt2
        have ha := ih (c₀.gates ⟨k - m, hi⟩).2.1.val (by omega) (by omega)
        have hb := ih (c₀.gates ⟨k - m, hi⟩).2.2.val (by omega) (by omega)
        rw [hg1, hg2, hg3, ha, hb]

private lemma muxCombine_wire1 {m t₀ t₁ : ℕ} (c₀ : BoolCircuit m t₀) (c₁ : BoolCircuit m t₁)
    (x : Fin (m + 1) → Bool) (w : ℕ) (hw : w < 1 + m + t₁) :
    (muxCombine c₀ c₁).wireVal x (mapWire1 m t₀ w) = c₁.wireVal (Fin.tail x) w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    cases w with
    | zero => simp [mapWire1, wireVal_zero]
    | succ k =>
      by_cases hkm : k < m
      · have hm1 : mapWire1 m t₀ (k + 1) = k + 2 := by
          simp [mapWire1, show k + 1 < 1 + m by omega]
        rw [hm1, wireVal_input c₁ (Fin.tail x) k hkm,
          wireVal_input (muxCombine c₀ c₁) x (k + 1) (by omega)]
        rfl
      · have hm1 : mapWire1 m t₀ (k + 1) = 1 + (m + 1) + (t₀ + (k - m)) := by
          have hge : ¬ (k + 1 < 1 + m) := by omega
          simp only [mapWire1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hge]
          omega
        have hi : k - m < t₁ := by omega
        have hn0 : ¬ (t₀ + (k - m) < t₀) := by omega
        have hlt : t₀ + (k - m) < t₀ + t₁ := by omega
        have hidx1 : k + 1 = 1 + m + (k - m) := by omega
        rw [hm1, hidx1,
          wireVal_gate (muxCombine c₀ c₁) x ⟨t₀ + (k - m), by omega⟩,
          wireVal_gate c₁ (Fin.tail x) ⟨k - m, hi⟩]
        have hsub : (⟨t₀ + (k - m) - t₀, by omega⟩ : Fin t₁) = ⟨k - m, hi⟩ :=
          Fin.ext (by simp)
        have hg1 : ((muxCombine c₀ c₁).gates ⟨t₀ + (k - m), by omega⟩).1 =
            (c₁.gates ⟨k - m, hi⟩).1 := by
          simp only [muxCombine, hn0, hlt, ↓reduceDIte]
          exact congrArg (fun j : Fin t₁ => (c₁.gates j).1) hsub
        have hg2 : ((muxCombine c₀ c₁).gates ⟨t₀ + (k - m), by omega⟩).2.1.val =
            mapWire1 m t₀ (c₁.gates ⟨k - m, hi⟩).2.1.val := by
          simp only [muxCombine, hn0, hlt, ↓reduceDIte]
          exact congrArg (fun j : Fin t₁ => mapWire1 m t₀ (c₁.gates j).2.1.val) hsub
        have hg3 : ((muxCombine c₀ c₁).gates ⟨t₀ + (k - m), by omega⟩).2.2.val =
            mapWire1 m t₀ (c₁.gates ⟨k - m, hi⟩).2.2.val := by
          simp only [muxCombine, hn0, hlt, ↓reduceDIte]
          exact congrArg (fun j : Fin t₁ => mapWire1 m t₀ (c₁.gates j).2.2.val) hsub
        have hlt1 := (c₁.gates ⟨k - m, hi⟩).2.1.isLt
        have hlt2 := (c₁.gates ⟨k - m, hi⟩).2.2.isLt
        simp only at hlt1 hlt2
        have ha := ih (c₁.gates ⟨k - m, hi⟩).2.1.val (by omega) (by omega)
        have hb := ih (c₁.gates ⟨k - m, hi⟩).2.2.val (by omega) (by omega)
        rw [hg1, hg2, hg3, ha, hb]

private lemma muxCombine_eval {m t₀ t₁ : ℕ} (c₀ : BoolCircuit m t₀) (c₁ : BoolCircuit m t₁)
    (x : Fin (m + 1) → Bool) :
    (muxCombine c₀ c₁).eval x =
      if x 0 then c₁.eval (Fin.tail x) else c₀.eval (Fin.tail x) := by
  have hx0 : (muxCombine c₀ c₁).wireVal x 1 = x 0 :=
    wireVal_input (muxCombine c₀ c₁) x 0 (by omega)
  have hnot : (muxCombine c₀ c₁).wireVal x (1 + (m + 1) + (t₀ + t₁)) = !x 0 := by
    rw [wireVal_gate (muxCombine c₀ c₁) x ⟨t₀ + t₁, by omega⟩]
    have hg : (muxCombine c₀ c₁).gates ⟨t₀ + t₁, by omega⟩ =
        (.not, ⟨1, by simp only; omega⟩, ⟨0, by simp only; omega⟩) := by
      simp only [muxCombine]
      split_ifs <;> first | rfl | omega
    rw [hg, GateOp.apply, hx0]
  have hand1 : (muxCombine c₀ c₁).wireVal x (1 + (m + 1) + (t₀ + t₁ + 1)) =
      (x 0 && c₁.eval (Fin.tail x)) := by
    rw [wireVal_gate (muxCombine c₀ c₁) x ⟨t₀ + t₁ + 1, by omega⟩]
    have hg : (muxCombine c₀ c₁).gates ⟨t₀ + t₁ + 1, by omega⟩ =
        (.and, ⟨1, by simp only; omega⟩,
          ⟨mapWire1 m t₀ c₁.output.val,
            by have h := c₁.output.isLt; simp only; dsimp [mapWire1]; split_ifs <;> omega⟩) := by
      simp only [muxCombine]
      split_ifs <;> first | rfl | omega
    rw [hg, GateOp.apply, hx0, muxCombine_wire1 c₀ c₁ x c₁.output.val c₁.output.isLt,
      BoolCircuit.eval]
  have hand0 : (muxCombine c₀ c₁).wireVal x (1 + (m + 1) + (t₀ + t₁ + 2)) =
      ((!x 0) && c₀.eval (Fin.tail x)) := by
    rw [wireVal_gate (muxCombine c₀ c₁) x ⟨t₀ + t₁ + 2, by omega⟩]
    have hg : (muxCombine c₀ c₁).gates ⟨t₀ + t₁ + 2, by omega⟩ =
        (.and, ⟨1 + (m + 1) + (t₀ + t₁), by simp only; omega⟩,
          ⟨mapWire0 c₀.output.val,
            by have h := c₀.output.isLt; simp only; dsimp [mapWire0]; split_ifs <;> omega⟩) := by
      simp only [muxCombine]
      split_ifs <;> first | rfl | omega
    rw [hg, GateOp.apply, hnot, muxCombine_wire0 c₀ c₁ x c₀.output.val c₀.output.isLt,
      BoolCircuit.eval]
  change (muxCombine c₀ c₁).wireVal x (1 + (m + 1) + (t₀ + t₁ + 3)) = _
  rw [wireVal_gate (muxCombine c₀ c₁) x ⟨t₀ + t₁ + 3, by omega⟩]
  have hg : (muxCombine c₀ c₁).gates ⟨t₀ + t₁ + 3, by omega⟩ =
      (.or, ⟨1 + (m + 1) + (t₀ + t₁ + 1), by simp only; omega⟩,
        ⟨1 + (m + 1) + (t₀ + t₁ + 2), by simp only; omega⟩) := by
    simp only [muxCombine]
    split_ifs <;> first | rfl | omega
  rw [hg, GateOp.apply, hand1, hand0]
  cases x 0 <;> simp

private lemma exists_boolCircuit_fun : ∀ (m : ℕ) (g : (Fin m → Bool) → Bool),
    ∃ t : ℕ, ∃ c : BoolCircuit m t, c.eval = g
  | 0, g => by
    cases h0 : g Fin.elim0 with
    | false =>
      refine ⟨0, ⟨fun i => Fin.elim0 i, ⟨0, by omega⟩⟩, funext fun x => ?_⟩
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx, h0, BoolCircuit.eval, wireVal_zero]
    | true =>
      refine ⟨1, ⟨fun _ => (.not, ⟨0, by omega⟩, ⟨0, by omega⟩), ⟨1, by omega⟩⟩, funext fun x => ?_⟩
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx, h0]
      change BoolCircuit.wireVal _ Fin.elim0 (1 + 0 + (0 : Fin 1).val) = true
      rw [wireVal_gate]
      simp [GateOp.apply, wireVal_zero]
  | m + 1, g => by
    obtain ⟨t₀, c₀, hc₀⟩ := exists_boolCircuit_fun m (fun y => g (Fin.cons false y))
    obtain ⟨t₁, c₁, hc₁⟩ := exists_boolCircuit_fun m (fun y => g (Fin.cons true y))
    refine ⟨t₀ + t₁ + 4, muxCombine c₀ c₁, funext fun x => ?_⟩
    rw [muxCombine_eval, hc₀, hc₁]
    cases hx : x 0 <;> simp [← hx, Fin.cons_self_tail]

/-- Every finite Boolean truth table is computed by some straight-line fan-in-2 Boolean circuit. -/
theorem exists_boolCircuit (m : ℕ) (f : TruthTable m) : ∃ s : ℕ, HasCircuitSize m f s := by
  obtain ⟨t, c, hc⟩ := exists_boolCircuit_fun m (fun x => f ((finPowTwoEquiv m).symm x))
  refine ⟨t, t, le_rfl, c, funext fun i => ?_⟩
  simp [BoolCircuit.table, hc]

/-- Exact minimum fan-in-2 Boolean circuit size of a truth table `f : TruthTable m`. -/
def CircuitSize (m : ℕ) (f : TruthTable m) : ℕ :=
  Nat.find (exists_boolCircuit m f)

theorem circuitSize_le_iff (m : ℕ) (f : TruthTable m) (s : ℕ) :
    CircuitSize m f ≤ s ↔ HasCircuitSize m f s := by
  constructor
  · intro h
    exact hasCircuitSize_mono h (Nat.find_spec (exists_boolCircuit m f))
  · intro h
    exact Nat.find_min' (exists_boolCircuit m f) h

/-! ### Shannon counting: overwhelming (`> 1 - 2^(-m)`) fraction of high-complexity truth tables -/

private lemma card_boolCircuit_le (m t s : ℕ) (hts : t ≤ s) :
    Fintype.card (BoolCircuit m t) ≤ (3 * (1 + m + s) ^ 2) ^ s * (1 + m + s) := by
  rw [Fintype.card_congr (boolCircuitEquiv m t), Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fin]
  have hprod : (∏ i : Fin t, Fintype.card (GateOp × Fin (1 + m + i.val) × Fin (1 + m + i.val))) ≤
      (3 * (1 + m + s) ^ 2) ^ t := by
    calc
      (∏ i : Fin t, Fintype.card (GateOp × Fin (1 + m + i.val) × Fin (1 + m + i.val)))
        = ∏ i : Fin t, (3 * ((1 + m + i.val) * (1 + m + i.val))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Fintype.card_prod, card_gateOp]
      _ ≤ ∏ _i : Fin t, (3 * (1 + m + s) ^ 2) := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [sq]
          exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul (by omega) (by omega))
      _ = (3 * (1 + m + s) ^ 2) ^ t := by simp
  have hbase : 1 ≤ 3 * (1 + m + s) ^ 2 := by
    have h1 : 1 ≤ (1 + m + s) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hpow : (3 * (1 + m + s) ^ 2) ^ t ≤ (3 * (1 + m + s) ^ 2) ^ s :=
    Nat.pow_le_pow_right hbase hts
  exact Nat.mul_le_mul (hprod.trans hpow) (by omega)

/-- Truth tables of circuit size at most `s`. -/
def easyTables (m s : ℕ) : Finset (TruthTable m) :=
  Finset.univ.filter fun f => CircuitSize m f ≤ s

/-- Truth tables of circuit size strictly above `s`. -/
def hardTables (m s : ℕ) : Finset (TruthTable m) :=
  Finset.univ.filter fun f => s < CircuitSize m f

/-- **Shannon Counting Bound (`> 1 - 2^(-m)` Hard Fraction)**:
Whenever `2 * (1 + m + s) ≤ 2 ^ m` and `2 * m * s + 3 * m ≤ 2 ^ m`:
1. Strictly fewer than `2 ^ (2 ^ m - m)` truth tables have circuit size `≤ s`.
2. Strictly more than a `1 - 2 ^ (-m)` fraction of all `2 ^ (2 ^ m)` Boolean truth tables have
   circuit size `> s`. -/
theorem shannon_hard_tables_overwhelming (m s : ℕ)
    (hb : 2 * (1 + m + s) ≤ 2 ^ m) (hs : 2 * m * s + 3 * m ≤ 2 ^ m) :
    (easyTables m s).card < 2 ^ (2 ^ m - m) ∧
    ((easyTables m s).card : ℝ) / (Fintype.card (TruthTable m) : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) ∧
    1 - (2 : ℝ) ^ (-(m : ℤ)) < ((hardTables m s).card : ℝ) / (Fintype.card (TruthTable m) : ℝ) := by
  let Φ : (Σ t : Fin (s + 1), BoolCircuit m t.val) → TruthTable m := fun p => p.2.table
  have hsub : easyTables m s ⊆ Finset.univ.image Φ := by
    intro f hf
    rw [easyTables, Finset.mem_filter] at hf
    obtain ⟨t, ht, c, hc⟩ := (circuitSize_le_iff m f s).mp hf.2
    exact Finset.mem_image.mpr ⟨⟨⟨t, Nat.lt_succ_of_le ht⟩, c⟩, Finset.mem_univ _, hc⟩
  have hcard1 : (easyTables m s).card ≤ Fintype.card (Σ t : Fin (s + 1), BoolCircuit m t.val) :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hcard2 : Fintype.card (Σ t : Fin (s + 1), BoolCircuit m t.val) ≤
      (s + 1) * ((3 * (1 + m + s) ^ 2) ^ s * (1 + m + s)) := by
    rw [Fintype.card_sigma]
    calc
      (∑ t : Fin (s + 1), Fintype.card (BoolCircuit m t.val))
        ≤ ∑ _t : Fin (s + 1), ((3 * (1 + m + s) ^ 2) ^ s * (1 + m + s)) :=
          Finset.sum_le_sum fun t _ => card_boolCircuit_le m t.val s (Nat.lt_succ_iff.mp t.isLt)
      _ = (s + 1) * ((3 * (1 + m + s) ^ 2) ^ s * (1 + m + s)) := by simp
  have hsq : 4 * (1 + m + s) ^ 2 ≤ 2 ^ (2 * m) := by
    have h1 : (2 * (1 + m + s)) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left hb 2
    rw [← pow_mul, mul_comm m 2] at h1
    nlinarith
  have hfac1 : (s + 1) * (1 + m + s) < 2 ^ (2 * m) := by nlinarith
  have hfac2 : 3 * (1 + m + s) ^ 2 ≤ 2 ^ (2 * m) := by nlinarith
  have heasy_lt_pow : (easyTables m s).card < 2 ^ (2 * m * s + 2 * m) := by
    have hpow2 : (3 * (1 + m + s) ^ 2) ^ s ≤ (2 ^ (2 * m)) ^ s := Nat.pow_le_pow_left hfac2 s
    have hpow2_pos : 0 < (2 ^ (2 * m)) ^ s := Nat.pow_pos (Nat.two_pow_pos _)
    calc
      (easyTables m s).card
        ≤ (s + 1) * ((3 * (1 + m + s) ^ 2) ^ s * (1 + m + s)) := hcard1.trans hcard2
      _ = (3 * (1 + m + s) ^ 2) ^ s * ((s + 1) * (1 + m + s)) := by ring
      _ ≤ (2 ^ (2 * m)) ^ s * ((s + 1) * (1 + m + s)) := Nat.mul_le_mul_right _ hpow2
      _ < (2 ^ (2 * m)) ^ s * 2 ^ (2 * m) := Nat.mul_lt_mul_of_pos_left hfac1 hpow2_pos
      _ = 2 ^ (2 * m * s + 2 * m) := by rw [← pow_mul, ← pow_add]
  have hexp_le : 2 * m * s + 2 * m ≤ 2 ^ m - m := by omega
  have heasy_lt : (easyTables m s).card < 2 ^ (2 ^ m - m) :=
    lt_of_lt_of_le heasy_lt_pow (Nat.pow_le_pow_right (by decide) hexp_le)
  have htotal_card : Fintype.card (TruthTable m) = 2 ^ (2 ^ m) := by
    simp [TruthTable]
  have hm_le_pow : m ≤ 2 ^ m := by omega
  have heasy_mul : (easyTables m s).card * 2 ^ m < 2 ^ (2 ^ m) := by
    calc
      (easyTables m s).card * 2 ^ m
        < 2 ^ (2 ^ m - m) * 2 ^ m := Nat.mul_lt_mul_of_pos_right heasy_lt (Nat.two_pow_pos m)
      _ = 2 ^ (2 ^ m) := by rw [← pow_add, Nat.sub_add_cancel hm_le_pow]
  have hpos_tot : (0 : ℝ) < (Fintype.card (TruthTable m) : ℝ) := by
    rw [htotal_card]; positivity
  have hpos_2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have heasy_frac : ((easyTables m s).card : ℝ) / (Fintype.card (TruthTable m) : ℝ) <
      (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div, div_lt_div_iff₀ hpos_tot hpos_2m, one_mul, htotal_card]
    exact_mod_cast heasy_mul
  have hpart : (easyTables m s).card + (hardTables m s).card = Fintype.card (TruthTable m) := by
    have hdisj : Disjoint (easyTables m s) (hardTables m s) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      rw [easyTables, Finset.mem_filter] at hf1
      rw [hardTables, Finset.mem_filter] at hf2
      omega
    have huni : easyTables m s ∪ hardTables m s = Finset.univ := by
      ext f
      simp only [easyTables, hardTables, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact le_or_gt _ _
    rw [← Finset.card_union_of_disjoint hdisj, huni, Finset.card_univ]
  have hsum_one : ((easyTables m s).card : ℝ) / (Fintype.card (TruthTable m) : ℝ) +
      ((hardTables m s).card : ℝ) / (Fintype.card (TruthTable m) : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, div_self hpos_tot.ne']
  exact ⟨heasy_lt, heasy_frac, by linarith⟩

/-- At `s_thresh = 2 ^ (m / 2)`, both Shannon counting side conditions hold for all `m ≥ 10`. -/
theorem shannon_conds_two_pow_half (m : ℕ) (hm : 10 ≤ m) :
    2 * (1 + m + 2 ^ (m / 2)) ≤ 2 ^ m ∧ 2 * m * 2 ^ (m / 2) + 3 * m ≤ 2 ^ m := by
  have hlin : ∀ k : ℕ, 5 ≤ k → 4 * k + 5 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have hhalf : 4 * (m / 2) + 5 ≤ 2 ^ (m / 2) := hlin (m / 2) (by omega)
  have hsq : 2 ^ (m / 2) * 2 ^ (m / 2) ≤ 2 ^ m := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm_le : m ≤ 2 * (m / 2) + 1 := by omega
  have h1 : m * 2 ^ (m / 2) ≤ (2 * (m / 2) + 1) * 2 ^ (m / 2) := Nat.mul_le_mul_right _ hm_le
  have h2 : (4 * (m / 2) + 5) * 2 ^ (m / 2) ≤ 2 ^ (m / 2) * 2 ^ (m / 2) :=
    Nat.mul_le_mul_right _ hhalf
  have hpos : 32 ≤ 2 ^ (m / 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ m / 2 by omega)
  constructor <;> nlinarith

/-- Every polynomial circuit bound `m ^ d + c` is eventually dominated by `2 ^ (m / 2)`. -/
theorem poly_eventually_le_two_pow_half (d c : ℕ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → m ^ d + c ≤ 2 ^ (m / 2) := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hB_pos : (0 : ℝ) < ((3 ^ d + c + 1 : ℕ) : ℝ) := by positivity
  have hev := htend.eventually (gt_mem_nhds (one_div_pos.mpr hB_pos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (2 * N) 2, fun m hm => ?_⟩
  let k := m / 2
  have hk_ge : N ≤ k := by have := le_trans (le_max_left _ _) hm; omega
  have hk_pos : 1 ≤ k := by have := le_trans (le_max_right _ _) hm; omega
  have hm_le : m ≤ 3 * k := by omega
  have hfrac : ((k : ℝ) ^ d) / (2 : ℝ) ^ k < 1 / ((3 ^ d + c + 1 : ℕ) : ℝ) := hN k hk_ge
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (k : ℝ) ^ d * ((3 ^ d + c + 1 : ℕ) : ℝ) < (2 : ℝ) ^ k := by
    rw [div_lt_div_iff₀ h2k_pos hB_pos, one_mul] at hfrac
    exact hfrac
  have hnat : k ^ d * (3 ^ d + c + 1) < 2 ^ k := by exact_mod_cast hmul
  have h1 : 1 ≤ k ^ d := Nat.one_le_pow d k (by omega)
  have hmd : m ^ d ≤ (3 * k) ^ d := Nat.pow_le_pow_left hm_le d
  rw [mul_pow] at hmd
  have hc : c ≤ c * k ^ d := Nat.le_mul_of_pos_right c (by omega)
  have htot : m ^ d + c ≤ k ^ d * (3 ^ d + c + 1) := by nlinarith
  exact htot.trans hnat.le

/-- Uniform acceptance probability of a Boolean distinguisher on a finite domain `α`.
Intended for nonempty finite domains (`[Nonempty α]`); on an empty domain `Fintype.card α = 0`,
real division `0 / 0` evaluates to `0` by convention. -/
def acceptProb {α : Type*} [Fintype α] (D : α → Bool) : ℝ :=
  ((Finset.univ.filter fun x => D x = true).card : ℝ) / (Fintype.card α : ℝ)

/-- Distinguishing advantage of `D : TruthTable m → Bool` between keyed functions `F k` and
uniform random truth tables. -/
def prfAdvantage {Key : Type*} [Fintype Key] {m : ℕ}
    (F : Key → TruthTable m) (D : TruthTable m → Bool) : ℝ :=
  |acceptProb (fun k => D (F k)) - acceptProb D|

/-- A full-truth-table distinguisher `D : TruthTable m → Bool` has nonuniform circuit budget `T`
if it is computed by some fan-in-2 circuit of size `≤ T` over the entire `2 ^ m`-bit truth-table
input. -/
def HasDistinguisherBudget (m T : ℕ) (D : TruthTable m → Bool) : Prop :=
  ∃ t ≤ T, ∃ C : BoolCircuit (2 ^ m) t, C.eval = D

/-- An auditor `A : TruthTable m → Bool` decides MCSP at threshold `s_thresh` when it accepts
exactly the truth tables of circuit size at most `s_thresh`. -/
def DecidesMCSP (m s_thresh : ℕ) (A : TruthTable m → Bool) : Prop :=
  ∀ f : TruthTable m, A f = true ↔ CircuitSize m f ≤ s_thresh

/-- Full-truth-table, nonuniform `(T, ε)`-security: a keyed function family
`F : Key → TruthTable m` is `(T, ε)`-secure if no nonuniform fan-in-2 circuit distinguisher of
size `≤ T` receiving the full `2 ^ m`-bit truth table achieves distinguishing advantage above `ε`.
Note: this is a full-truth-table nonuniform security model over input length `2 ^ m`, not an
oracle-query PRF security model. -/
def IsSecurePRF {Key : Type*} [Fintype Key] {m : ℕ}
    (F : Key → TruthTable m) (T : ℕ) (ε : ℝ) : Prop :=
  ∀ D : TruthTable m → Bool, HasDistinguisherBudget m T D → prfAdvantage F D ≤ ε

/-- **MCSP-PRF Natural-Proofs Collapse (Finite-Blocklength, Full-Truth-Table Nonuniform Form)**:
For any input length `m ≥ 1`, thresholds `s_prf ≤ s_thresh` in the Shannon counting regime
(`2 * (1 + m + s_thresh) ≤ 2 ^ m` and `2 * m * s_thresh + 3 * m ≤ 2 ^ m`), any nonempty finite key
space `Key`, any keyed function family `F : Key → TruthTable m` whose keyed functions have circuit
size at most `s_prf`, and any nonuniform MCSP decider `A : TruthTable m → Bool` of circuit size at
most `T` over the full `2 ^ m`-bit truth table deciding `CircuitSize m f ≤ s_thresh`:
1. `A` accepts every keyed function output (`acceptProb (fun k => A (F k)) = 1`),
2. `A` accepts strictly less than a `2 ^ (-m)` fraction of uniform random truth tables,
3. `A` achieves distinguishing advantage `> 1 - 2 ^ (-m) ≥ 1 / 2`, and
4. `F` cannot satisfy full-truth-table, nonuniform `(T, ε)`-security (`IsSecurePRF F T ε`) for any
   `ε ≤ 1 / 2` (at the same preserved budget `T`; no external growth bound is placed on `T` by
   this reduction, and oracle-query PRF security is not modeled here). -/
theorem mcsp_auditor_breaks_prf_overwhelming_advantage
    {Key : Type*} [Fintype Key] [Nonempty Key]
    {m s_prf s_thresh T : ℕ} (hm : 1 ≤ m) (hs_le : s_prf ≤ s_thresh)
    (hb : 2 * (1 + m + s_thresh) ≤ 2 ^ m) (hs : 2 * m * s_thresh + 3 * m ≤ 2 ^ m)
    (F : Key → TruthTable m) (hF : ∀ k, CircuitSize m (F k) ≤ s_prf)
    (A : TruthTable m → Bool) (hA_bud : HasDistinguisherBudget m T A)
    (hA_mcsp : DecidesMCSP m s_thresh A) :
    acceptProb (fun k => A (F k)) = 1 ∧
    acceptProb A < (2 : ℝ) ^ (-(m : ℤ)) ∧
    1 - (2 : ℝ) ^ (-(m : ℤ)) < prfAdvantage F A ∧
    (1 / 2 : ℝ) < prfAdvantage F A ∧
    ∀ ε : ℝ, ε ≤ 1 / 2 → ¬ IsSecurePRF F T ε := by
  have hprf_one : acceptProb (fun k => A (F k)) = 1 := by
    unfold acceptProb
    have hfilt : (Finset.univ.filter fun k : Key => A (F k) = true) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hA_mcsp (F k)).mpr ((hF k).trans hs_le)
    rw [hfilt, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have hrand_eq : acceptProb A =
      ((easyTables m s_thresh).card : ℝ) / (Fintype.card (TruthTable m) : ℝ) := by
    unfold acceptProb easyTables
    have hfilt : (Finset.univ.filter fun f : TruthTable m => A f = true) =
        Finset.univ.filter fun f : TruthTable m => CircuitSize m f ≤ s_thresh := by
      ext f; simp [hA_mcsp f]
    rw [hfilt]
  have hshannon := (shannon_hard_tables_overwhelming m s_thresh hb hs).2.1
  rw [← hrand_eq] at hshannon
  have htwo_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    exact_mod_cast h1
  have hnonneg : 0 ≤ 1 - acceptProb A := by
    have hle1 : acceptProb A ≤ 1 := by
      unfold acceptProb
      exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (by exact_mod_cast Finset.card_le_univ _)
    linarith
  have hadv_eq : prfAdvantage F A = 1 - acceptProb A := by
    rw [prfAdvantage, hprf_one, abs_of_nonneg hnonneg]
  have hadv_gt : 1 - (2 : ℝ) ^ (-(m : ℤ)) < prfAdvantage F A := by linarith
  have hadv_half : (1 / 2 : ℝ) < prfAdvantage F A := by linarith
  refine ⟨hprf_one, hshannon, hadv_gt, hadv_half, fun ε hε hsec => ?_⟩
  have hle := hsec A hA_bud
  linarith

/-- **Asymptotic MCSP-PRF Natural-Proofs Collapse (Full-Truth-Table Nonuniform Model)**:
For any budget schedule `T : ℕ → ℕ`, if a nonuniform MCSP auditor family `A m : TruthTable m → Bool`
of circuit size at most `T m` over `2 ^ m`-bit truth tables decides `CircuitSize m f ≤ 2 ^ (m / 2)`
for every `m ≥ 10`, then NO polynomial-circuit family `F m : Key m → TruthTable m`
(`CircuitSize m (F m k) ≤ m ^ d + c`) can remain full-truth-table, nonuniform `(T m, 1 / 2)`-secure
at large `m`: there exists `m₀ ≥ 10` such that for every `m ≥ m₀`, `A m` breaks `F m` with
advantage strictly greater than `1 - 2 ^ (-m) ≥ 1 / 2` within the exact preserved budget `T m`.
Note: the reduction preserves the supplied budget `T m` on `2 ^ m`-bit truth tables without
imposing a growth bound on `T`; any efficiency interpretation requires fixing an explicit budget
schedule `T(m)` relative to input length `2 ^ m` (and oracle-query PRF security is not modeled). -/
theorem mcsp_auditor_collapses_all_poly_circuit_prfs
    {Key : ℕ → Type*} [∀ m, Fintype (Key m)] [∀ m, Nonempty (Key m)]
    (T : ℕ → ℕ) (A : ∀ m, TruthTable m → Bool)
    (hA_bud : ∀ m, 10 ≤ m → HasDistinguisherBudget m (T m) (A m))
    (hA_mcsp : ∀ m, 10 ≤ m → DecidesMCSP m (2 ^ (m / 2)) (A m))
    (d c : ℕ) (F : ∀ m, Key m → TruthTable m)
    (hF : ∀ m k, CircuitSize m (F m k) ≤ m ^ d + c) :
    ∃ m₀ : ℕ, 10 ≤ m₀ ∧ ∀ m ≥ m₀,
      1 - (2 : ℝ) ^ (-(m : ℤ)) < prfAdvantage (F m) (A m) ∧
      (1 / 2 : ℝ) < prfAdvantage (F m) (A m) ∧
      ¬ IsSecurePRF (F m) (T m) (1 / 2) := by
  obtain ⟨N, hN⟩ := poly_eventually_le_two_pow_half d c
  refine ⟨max 10 N, le_max_left 10 N, fun m hm => ?_⟩
  have hm10 : 10 ≤ m := (le_max_left 10 N).trans hm
  have hmN : N ≤ m := (le_max_right 10 N).trans hm
  obtain ⟨hb, hs⟩ := shannon_conds_two_pow_half m hm10
  have hbrk := mcsp_auditor_breaks_prf_overwhelming_advantage (by omega) (hN m hmN) hb hs
    (F m) (hF m) (A m) (hA_bud m hm10) (hA_mcsp m hm10)
  exact ⟨hbrk.2.2.1, hbrk.2.2.2.1, hbrk.2.2.2.2 (1 / 2) le_rfl⟩

end MCSPNaturalProofsCollapse

/-! ## Section 4: Stopped e-BH Multi-Docket Governance FDR Control and Exact Clinical-ZK Operating Point -/

section StoppedEBHAndClinicalZKOperatingPoint

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Finset
open DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal
open DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity (ChallengeTape)
open DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage

/-! ### Composite-null e-variables, e-processes, and martingale embedding -/

/-- A real random variable `E : Ω → ℝ` is a composite-null e-variable for a family `ℋ` of
probability measures when under every `P ∈ ℋ` it is integrable, almost surely nonnegative, and
has expectation at most `1`. -/
def IsCompositeEVar {Ω : Type*} [MeasurableSpace Ω]
    (E : Ω → ℝ) (ℋ : Set (Measure Ω)) : Prop :=
  ∀ P ∈ ℋ, Integrable E P ∧ (0 ≤ᵐ[P] E) ∧ ∫ ω, E ω ∂P ≤ 1

/-- A discrete-time stopping rule `τ : Ω → ℕ` is a bounded `ℱ`-stopping time when
`fun ω => (τ ω : WithTop ℕ)` is an `ℱ`-stopping time and admits a uniform deterministic horizon
`N` with `∀ ω, τ ω ≤ N`. -/
def IsBoundedStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : Ω → ℕ) : Prop :=
  IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ)) ∧ ∃ N : ℕ, ∀ ω, τ ω ≤ N

/-- A discrete-time adapted process `E : ℕ → Ω → ℝ` is a composite-null e-process for filtration
`ℱ` and null family `ℋ` when it is `ℱ`-adapted, almost surely nonnegative at every time under
every `P ∈ ℋ`, and remains an integrable e-variable (`∫ E_τ ≤ 1`) at every bounded `ℱ`-stopping
time `τ` under every `P ∈ ℋ`. -/
def IsCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (ℋ : Set (Measure Ω)) : Prop :=
  StronglyAdapted ℱ E ∧
  (∀ P ∈ ℋ, ∀ n, 0 ≤ᵐ[P] E n) ∧
  (∀ P ∈ ℋ, ∀ τ : Ω → ℕ, IsBoundedStoppingTime ℱ τ →
    Integrable (fun ω => E (τ ω) ω) P ∧ ∫ ω, E (τ ω) ω ∂P ≤ 1)

/-- Stopping a composite-null e-process at any bounded stopping time yields a composite-null
e-variable. -/
theorem IsCompositeEProcess.stopped_isCompositeEVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ} {ℋ : Set (Measure Ω)}
    (hE : IsCompositeEProcess E ℱ ℋ) {τ : Ω → ℕ} (hτ : IsBoundedStoppingTime ℱ τ) :
    IsCompositeEVar (fun ω => E (τ ω) ω) ℋ := by
  intro P hP
  obtain ⟨hint, hle⟩ := hE.2.2 P hP τ hτ
  have hae : 0 ≤ᵐ[P] fun ω => E (τ ω) ω := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ E n ω := ae_all_iff.mpr (hE.2.1 P hP)
    filter_upwards [hall] with ω hω using hω (τ ω)
  exact ⟨hint, hae, hle⟩

/-- Stopping an adapted process at a bounded stopping time preserves measurability. -/
theorem measurable_stopped_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ} (hE : StronglyAdapted ℱ E)
    {τ : Ω → ℕ} (hτ : IsBoundedStoppingTime ℱ τ) :
    Measurable fun ω => E (τ ω) ω := by
  obtain ⟨hstop, N, hN⟩ := hτ
  have hlevel : ∀ n : ℕ, MeasurableSet {ω : Ω | τ ω = n} := by
    intro n
    cases n with
    | zero =>
      have hset : {ω : Ω | τ ω = 0} = {ω : Ω | (τ ω : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Nat.cast_le]
        omega
      rw [hset]
      exact ℱ.le 0 _ (hstop 0)
    | succ k =>
      have hset : {ω : Ω | τ ω = k + 1} =
          {ω : Ω | (τ ω : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ)} \
            {ω : Ω | (τ ω : WithTop ℕ) ≤ ((k : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Nat.cast_le]
        omega
      rw [hset]
      exact (ℱ.le (k + 1) _ (hstop (k + 1))).diff (ℱ.le k _ (hstop k))
  have hsum_eq : (fun ω => E (τ ω) ω) =
      fun ω => ∑ n ∈ Finset.range (N + 1), ({ω' : Ω | τ ω' = n}).indicator (E n) ω := by
    ext ω
    symm
    rw [Finset.sum_eq_single (τ ω)]
    · simp
    · intro n _ hne
      simp [Set.indicator_of_notMem, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN ω))) hnot
  rw [hsum_eq]
  exact Finset.measurable_sum _ fun n _ =>
    ((hE n).measurable.mono (ℱ.le n) le_rfl).indicator (hlevel n)

/-- Every nonnegative martingale with initial expectation at most `1` is a composite-null e-process
for its singleton null hypothesis `{P}`. -/
theorem martingale_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) (hnn : ∀ n, 0 ≤ᵐ[P] M n)
    (h0 : ∫ ω, M 0 ω ∂P ≤ 1) :
    IsCompositeEProcess M ℱ {P} := by
  refine ⟨hM.stronglyAdapted, fun Q hQ => ?_, fun Q hQ τ hτ => ?_⟩
  · obtain rfl : P = Q := (Set.mem_singleton_iff.mp hQ).symm
    exact hnn
  · obtain rfl : P = Q := (Set.mem_singleton_iff.mp hQ).symm
    obtain ⟨hstop, N, hN⟩ := hτ
    have hle : ∀ ω, (τ ω : WithTop ℕ) ≤ (N : WithTop ℕ) :=
      fun ω => WithTop.coe_le_coe.mpr (hN ω)
    have hint : Integrable (fun ω => M (τ ω) ω) P :=
      hM.submartingale.integrable_stoppedValue hstop hle
    have heq : ∫ ω, M (τ ω) ω ∂P = ∫ ω, M 0 ω ∂P :=
      bounded_optional_stopping hM hstop hle
    exact ⟨hint, heq ▸ h0⟩

/-- Every sequential likelihood-ratio process `likelihoodRatio P₀ P₁ ℱ` with `P₁ ≪ P₀` is a
composite-null e-process for `{P₀}`. -/
theorem likelihoodRatio_isCompositeEProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hac : P₁ ≪ P₀) :
    IsCompositeEProcess (likelihoodRatio P₀ P₁ ℱ) ℱ {P₀} := by
  refine martingale_isCompositeEProcess (likelihoodRatio_martingale (ℱ := ℱ) hac)
    (fun _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  have hmean : ∫ ω, likelihoodRatio P₀ P₁ ℱ 0 ω ∂P₀ = 1 := by
    simpa using setIntegral_likelihoodRatio (ℱ := ℱ) hac 0 MeasurableSet.univ
  exact hmean.le

/-! ### Wang-Ramdas e-BH step-up procedure and arbitrary-dependence stopped FDR control -/

/-- Wang-Ramdas e-BH rejection threshold for rank `k` at level `α` over finite docket set `ι`:
`#ι / (α * k)`. -/
def ebhThreshold (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) : ℝ :=
  (Fintype.card ι : ℝ) / (α * (k : ℝ))

/-- Step-up rejection count `k*`: largest `k ∈ {1, ..., #ι}` with at least `k` dockets achieving
e-value `≥ #ι / (α * k)`, or `0` if none (or `α ≤ 0`). -/
def ebhCount {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ) : ℕ :=
  if α ≤ 0 then 0
  else (Finset.Icc 1 (Fintype.card ι)).sup fun k =>
    if k ≤ (Finset.univ.filter fun i : ι => ebhThreshold ι α k ≤ e i).card then k else 0

/-- Wang-Ramdas e-BH rejection (unlock) set for e-values `e : ι → ℝ` at level `α`. -/
def ebhRejectionSet {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ) : Finset ι :=
  if α ≤ 0 ∨ ebhCount α e = 0 then ∅
  else Finset.univ.filter fun i : ι => ebhThreshold ι α (ebhCount α e) ≤ e i

/-- True null dockets under probability measure `μ`: those `i : ι` satisfying `μ ∈ H i`. -/
def trueNulls {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) : Finset ι :=
  letI := Classical.decPred fun i : ι => μ ∈ H i
  Finset.univ.filter fun i => μ ∈ H i

lemma mem_trueNulls_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) (i : ι) :
    i ∈ trueNulls H μ ↔ μ ∈ H i := by
  simp [trueNulls]

/-- False discovery proportion (false-unlock fraction) of rejection set `R : Finset ι` under null
hypotheses `H` and true distribution `μ`. -/
def fdp {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) (R : Finset ι) : ℝ :=
  if R.card = 0 then 0 else ((R ∩ trueNulls H μ).card : ℝ) / (R.card : ℝ)

/-- False discovery rate (`FDR`): expected false discovery proportion under `μ`. -/
def fdr {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) (R : Ω → Finset ι) : ℝ :=
  ∫ ω, fdp H μ (R ω) ∂μ

private lemma ebhThreshold_anti {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) :
    ebhThreshold ι α k₂ ≤ ebhThreshold ι α k₁ := by
  unfold ebhThreshold
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hden1 : 0 < α * (k₁ : ℝ) := mul_pos hα hk1_pos
  have hden_le : α * (k₁ : ℝ) ≤ α * (k₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk₁₂) hα.le
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden1 hden_le

private lemma ebhCount_le_card {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ) :
    ebhCount α e ≤ Fintype.card ι := by
  unfold ebhCount
  split_ifs
  · exact Nat.zero_le _
  · refine Finset.sup_le fun k hk => ?_
    split_ifs
    · exact (Finset.mem_Icc.mp hk).2
    · exact Nat.zero_le _

/-- Exact self-consistency of Wang-Ramdas e-BH: for every `α > 0`, the number of rejected dockets
equals the step-up count `ebhCount α e`. -/
theorem card_ebhRejectionSet {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α) (e : ι → ℝ) :
    (ebhRejectionSet α e).card = ebhCount α e := by
  set k := ebhCount α e
  have hnα : ¬ α ≤ 0 := not_le.mpr hα
  by_cases hk0 : k = 0
  · simp [ebhRejectionSet, k, hk0]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hR_eq : ebhRejectionSet α e =
        Finset.univ.filter fun i : ι => ebhThreshold ι α k ≤ e i := by
      simp [ebhRejectionSet, k, hnα, hk0]
    have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : k = 0 := by simp [k, ebhCount, hnα, hem]
      exact hk0 this
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (Fintype.card ι)) hne
      (fun j => if j ≤ (Finset.univ.filter fun i : ι => ebhThreshold ι α j ≤ e i).card then j else 0)
    have hk_eq_sup : k = (Finset.Icc 1 (Fintype.card ι)).sup fun j =>
        if j ≤ (Finset.univ.filter fun i : ι => ebhThreshold ι α j ≤ e i).card then j else 0 := by
      simp [k, ebhCount, hnα]
    rw [← hk_eq_sup] at hk₀_eq
    have hk_le_card : k ≤ (ebhRejectionSet α e).card := by
      by_cases hcond : k₀ ≤ (Finset.univ.filter fun i : ι => ebhThreshold ι α k₀ ≤ e i).card
      · simp only [hcond, ↓reduceIte] at hk₀_eq
        subst hk₀_eq
        rw [hR_eq]
        exact hcond
      · simp only [hcond, ↓reduceIte] at hk₀_eq
        exact absurd hk₀_eq hk0
    set m := (ebhRejectionSet α e).card
    have hm_le_tot : m ≤ Fintype.card ι := Finset.card_le_univ _
    have hm_mem : m ∈ Finset.Icc 1 (Fintype.card ι) :=
      Finset.mem_Icc.mpr ⟨le_trans hk_pos hk_le_card, hm_le_tot⟩
    have hsub : ebhRejectionSet α e ⊆
        Finset.univ.filter fun i : ι => ebhThreshold ι α m ≤ e i := by
      intro i hi
      rw [hR_eq, Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (ebhThreshold_anti hα hk_pos hk_le_card).trans hi.2⟩
    have hm_cond : m ≤ (Finset.univ.filter fun i : ι => ebhThreshold ι α m ≤ e i).card :=
      Finset.card_le_card hsub
    have hm_le_k : m ≤ k := by
      rw [hk_eq_sup]
      have hle := Finset.le_sup (f := fun j =>
        if j ≤ (Finset.univ.filter fun i : ι => ebhThreshold ι α j ≤ e i).card then j else 0) hm_mem
      simpa only [hm_cond, ↓reduceIte] using hle
    exact le_antisymm hm_le_k hk_le_card

private lemma measurable_finset_sup_nat {Ω κ : Type*} [MeasurableSpace Ω]
    (s : Finset κ) (f : κ → Ω → ℕ) (hf : ∀ k ∈ s, Measurable (f k)) :
    Measurable fun ω => s.sup (f · ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
    have heq : (fun ω => (insert a s).sup (f · ω)) =
        fun ω => if f a ω ≤ s.sup (f · ω) then s.sup (f · ω) else f a ω := by
      ext ω
      rw [Finset.sup_insert]
      change max (f a ω) (s.sup (f · ω)) = _
      split_ifs <;> omega
    rw [heq]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hs := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    exact Measurable.ite (measurableSet_le hfa hs) hs hfa

private lemma measurable_ebhCount {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (α : ℝ) {E : ι → Ω → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun ω => ebhCount α (fun i => E i ω) := by
  unfold ebhCount
  by_cases hα : α ≤ 0
  · simp [hα, measurable_const]
  · simp only [hα, ↓reduceIte]
    refine measurable_finset_sup_nat _ _ fun k _ => ?_
    have hcnt : Measurable fun ω =>
        (Finset.univ.filter fun i : ι => ebhThreshold ι α k ≤ E i ω).card := by
      have heq : (fun ω => (Finset.univ.filter fun i : ι => ebhThreshold ι α k ≤ E i ω).card) =
          fun ω => ∑ i : ι, if ebhThreshold ι α k ≤ E i ω then (1 : ℕ) else 0 := by
        ext ω
        rw [Finset.card_filter]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ =>
        Measurable.ite (measurableSet_le measurable_const (hE i)) measurable_const measurable_const
    exact Measurable.ite (measurableSet_le measurable_const hcnt) measurable_const measurable_const

private lemma measurable_fdp_ebhRejectionSet {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (H : ι → Set (Measure Ω)) (μ : Measure Ω) {α : ℝ} (hα : 0 < α)
    {E : ι → Ω → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun ω => fdp H μ (ebhRejectionSet α (fun i => E i ω)) := by
  have hcnt_meas := measurable_ebhCount α hE
  have hmem_meas : ∀ i : ι, MeasurableSet {ω : Ω | i ∈ ebhRejectionSet α (fun j => E j ω)} := by
    intro i
    have hset : {ω : Ω | i ∈ ebhRejectionSet α (fun j => E j ω)} =
        ⋃ k ∈ Finset.Icc 1 (Fintype.card ι),
          ({ω : Ω | ebhCount α (fun j => E j ω) = k} ∩ {ω : Ω | ebhThreshold ι α k ≤ E i ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc]
      constructor
      · intro hi
        have hne : ebhCount α (fun j => E j ω) ≠ 0 := by
          intro hz
          simp [ebhRejectionSet, hz] at hi
        refine ⟨ebhCount α (fun j => E j ω), ⟨Nat.pos_of_ne_zero hne, ebhCount_le_card α _⟩,
          rfl, ?_⟩
        simp only [ebhRejectionSet, not_le.mpr hα, hne, or_self, ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      · rintro ⟨k, ⟨hk1, _⟩, hkeq, hthr⟩
        have hne : ebhCount α (fun j => E j ω) ≠ 0 := by omega
        simp only [ebhRejectionSet, not_le.mpr hα, hne, or_self, ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [hkeq]
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun k _ => ?_
    exact (hcnt_meas (measurableSet_singleton k)).inter (measurableSet_le measurable_const (hE i))
  have hformula : (fun ω => fdp H μ (ebhRejectionSet α (fun j => E j ω))) =
      fun ω => (∑ i ∈ trueNulls H μ,
          if i ∈ ebhRejectionSet α (fun j => E j ω) then (1 : ℝ) else 0) /
        ((max (ebhCount α (fun j => E j ω)) 1 : ℕ) : ℝ) := by
    ext ω
    set R := ebhRejectionSet α (fun j => E j ω)
    have hcard : R.card = ebhCount α (fun j => E j ω) := card_ebhRejectionSet hα _
    have hnum : ((R ∩ trueNulls H μ).card : ℝ) =
        ∑ i ∈ trueNulls H μ, if i ∈ R then (1 : ℝ) else 0 := by
      have hc : (R ∩ trueNulls H μ).card = ∑ i ∈ trueNulls H μ, if i ∈ R then 1 else 0 := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      rw [hc, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    unfold fdp
    by_cases hR0 : R.card = 0
    · simp only [hR0, ↓reduceIte]
      have hR_emp : R = ∅ := Finset.card_eq_zero.mp hR0
      simp [hR_emp]
    · simp only [hR0, ↓reduceIte, hnum, ← hcard]
      have hmax : max R.card 1 = R.card := max_eq_left (Nat.pos_of_ne_zero hR0)
      rw [hmax]
  rw [hformula]
  have hnum_meas : Measurable fun ω =>
      ∑ i ∈ trueNulls H μ, if i ∈ ebhRejectionSet α (fun j => E j ω) then (1 : ℝ) else 0 :=
    Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hmem_meas i) measurable_const measurable_const
  have hden_meas : Measurable fun ω => ((max (ebhCount α (fun j => E j ω)) 1 : ℕ) : ℝ) :=
    (measurable_of_countable fun n : ℕ => ((max n 1 : ℕ) : ℝ)).comp hcnt_meas
  exact hnum_meas.div hden_meas

private lemma fdp_nonneg {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) (R : Finset ι) :
    0 ≤ fdp H μ R := by
  unfold fdp
  split_ifs
  · exact le_rfl
  · positivity

private lemma fdp_le_one {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) (R : Finset ι) :
    fdp H μ R ≤ 1 := by
  unfold fdp
  split_ifs with h0
  · exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

private lemma fdp_ebhRejectionSet_le_sum {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 < α) (H : ι → Set (Measure Ω)) (μ : Measure Ω) {e : ι → ℝ}
    (he_nn : ∀ i ∈ trueNulls H μ, 0 ≤ e i) :
    fdp H μ (ebhRejectionSet α e) ≤
      (α / (Fintype.card ι : ℝ)) * ∑ i ∈ trueNulls H μ, e i := by
  set R := ebhRejectionSet α e
  set I₀ := trueNulls H μ
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  unfold fdp
  by_cases hR0 : R.card = 0
  · simp only [hR0, ↓reduceIte]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg he_nn)
  · simp only [hR0, ↓reduceIte]
    set m := R.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
    have hm_eq : m = ebhCount α e := card_ebhRejectionSet hα e
    have hcard_inter : (R ∩ I₀).card = ∑ i ∈ I₀, if i ∈ R then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [hcard_inter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hiR : i ∈ R
    · simp only [hiR, ↓reduceIte, Nat.cast_one]
      have hcnt_ne : ebhCount α e ≠ 0 := by omega
      have hthr : K / (α * (m : ℝ)) ≤ e i := by
        have hmem : i ∈ ebhRejectionSet α e := hiR
        simp only [ebhRejectionSet, not_le.mpr hα, hcnt_ne, or_self, ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        simpa only [← hm_eq, ebhThreshold, K] using hmem
      calc
        (1 : ℝ) / (m : ℝ) = (α / K) * (K / (α * (m : ℝ))) := by
          field_simp [hα.ne', hK_pos.ne', hm_pos.ne']
        _ ≤ (α / K) * e i := mul_le_mul_of_nonneg_left hthr (by positivity)
    · simp only [hiR, ↓reduceIte, Nat.cast_zero, zero_div]
      exact mul_nonneg (by positivity) (he_nn i hi)

/-- **Stopped e-BH Multi-Docket Governance FDR Control (Arbitrary Dependence)**:
For any finite set `ι` of oversight dockets, composite null families `H : ι → Set (Measure Ω)`,
true probability measure `μ`, target level `α > 0`, composite-null e-processes
`E : ι → ℕ → Ω → ℝ` (`IsCompositeEProcess (E i) ℱ (H i)`), and arbitrary (possibly distinct,
data-dependent, arbitrarily coupled) bounded `ℱ`-stopping times `τ : ι → Ω → ℕ`, gating all
dockets via the Wang-Ramdas e-BH step-up rule on the stopped e-values `E i (τ i ω) ω` controls
expected False Discovery Proportion (false-unlock fraction) by
`(#(trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) ≤ α` under completely arbitrary dependence
across dockets and stopping times. -/
theorem stopped_ebh_multi_docket_fdr_control
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ}
    (H : ι → Set (Measure Ω)) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α)
    (E : ι → ℕ → Ω → ℝ) (hE : ∀ i, IsCompositeEProcess (E i) ℱ (H i))
    (τ : ι → Ω → ℕ) (hτ : ∀ i, IsBoundedStoppingTime ℱ (τ i)) :
    fdr H μ (fun ω => ebhRejectionSet α (fun i => E i (τ i ω) ω)) ≤
      ((trueNulls H μ).card : ℝ) * α / (Fintype.card ι : ℝ) ∧
    ((trueNulls H μ).card : ℝ) * α / (Fintype.card ι : ℝ) ≤ α := by
  by_cases hι : IsEmpty ι
  · have hI₀ : trueNulls H μ = ∅ := Finset.eq_empty_of_isEmpty _
    have hR : ∀ ω, ebhRejectionSet α (fun i => E i (τ i ω) ω) = ∅ :=
      fun _ => Finset.eq_empty_of_isEmpty _
    simp [fdr, fdp, hR, hI₀, Fintype.card_eq_zero, hα.le]
  · rw [not_isEmpty_iff] at hι
    set Eτ : ι → Ω → ℝ := fun i ω => E i (τ i ω) ω
    have hEτ_meas : ∀ i, Measurable (Eτ i) :=
      fun i => measurable_stopped_of_bounded (hE i).1 (hτ i)
    have hEτ_evar : ∀ i ∈ trueNulls H μ,
        Integrable (Eτ i) μ ∧ (0 ≤ᵐ[μ] Eτ i) ∧ ∫ ω, Eτ i ω ∂μ ≤ 1 := by
      intro i hi
      exact (hE i).stopped_isCompositeEVar (hτ i) μ ((mem_trueNulls_iff H μ i).mp hi)
    have hfdp_meas : Measurable fun ω => fdp H μ (ebhRejectionSet α (fun i => Eτ i ω)) :=
      measurable_fdp_ebhRejectionSet H μ hα hEτ_meas
    have hfdp_int : Integrable (fun ω => fdp H μ (ebhRejectionSet α (fun i => Eτ i ω))) μ :=
      Integrable.of_bound hfdp_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fdp_nonneg H μ _)]
        exact fdp_le_one H μ _)
    set I₀ := trueNulls H μ
    set K : ℝ := (Fintype.card ι : ℝ)
    have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
    have hae_nn : ∀ᵐ ω ∂μ, ∀ i ∈ I₀, 0 ≤ Eτ i ω :=
      (ae_ball_iff I₀.countable_toSet).mpr fun i hi => (hEτ_evar i hi).2.1
    have hrhs_int : Integrable (fun ω => (α / K) * ∑ i ∈ I₀, Eτ i ω) μ :=
      (MeasureTheory.integrable_finsetSum I₀ fun i hi => (hEτ_evar i hi).1).const_mul _
    have hfdr_le : fdr H μ (fun ω => ebhRejectionSet α (fun i => Eτ i ω)) ≤
        (I₀.card : ℝ) * α / K := by
      unfold fdr
      calc
        ∫ ω, fdp H μ (ebhRejectionSet α (fun i => Eτ i ω)) ∂μ
          ≤ ∫ ω, (α / K) * ∑ i ∈ I₀, Eτ i ω ∂μ := by
            refine integral_mono_ae hfdp_int hrhs_int ?_
            filter_upwards [hae_nn] with ω hω
            exact fdp_ebhRejectionSet_le_sum hα H μ hω
        _ = (α / K) * ∑ i ∈ I₀, ∫ ω, Eτ i ω ∂μ := by
            rw [integral_const_mul,
              MeasureTheory.integral_finsetSum I₀ fun i hi => (hEτ_evar i hi).1]
        _ ≤ (α / K) * ∑ _i ∈ I₀, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i hi => (hEτ_evar i hi).2.2) (by positivity)
        _ = (I₀.card : ℝ) * α / K := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have hfrac_le : (I₀.card : ℝ) * α / K ≤ α := by
      rw [div_le_iff₀ hK_pos, mul_comm α]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ I₀)) hα.le
    exact ⟨hfdr_le, hfrac_le⟩

/-! ### Exact tightness witness under perfect docket dependence -/

private def fairBoolMeasure : Measure Bool :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac true + (ENNReal.ofReal (1 / 2)) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (f true + f false) / 2 := by
  have h1 : Integrable f ((ENNReal.ofReal (1 / 2)) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f ((ENNReal.ofReal (1 / 2)) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [fairBoolMeasure]
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  ring

/-- **Perfect-Dependence Saturation Witness for Stopped e-BH**:
On `Ω = Bool` with two perfectly correlated dockets (`ι = Fin 2`), identical martingales
(`E 0 = E 1`) stopped deterministically at time `1` with stopped values `2` on `true` and `0` on
`false`, and level `α = 1 / 2`, stopped e-BH achieves exact equality
`fdr = 1 / 2 = (#(trueNulls) / 2) * (1 / 2)`. -/
theorem stopped_ebh_perfect_dependence_tight :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (H : Fin 2 → Set (Measure Bool))
      (E : Fin 2 → ℕ → Bool → ℝ)
      (τ : Fin 2 → Bool → ℕ),
      (∀ i, IsCompositeEProcess (E i) ℱ (H i)) ∧
      (∀ i, IsBoundedStoppingTime ℱ (τ i)) ∧
      (∀ i, Martingale (E i) ℱ fairBoolMeasure) ∧
      (E 0 = E 1) ∧
      (∀ i b, τ i b = 1) ∧
      (∀ i, E i (τ i true) true = 2 ∧ E i (τ i false) false = 0) ∧
      fdr H fairBoolMeasure
          (fun b => ebhRejectionSet (1 / 2) (fun i => E i (τ i b) b)) = (1 / 2 : ℝ) ∧
      ((trueNulls H fairBoolMeasure).card : ℝ) * (1 / 2 : ℝ) / (Fintype.card (Fin 2) : ℝ) =
        (1 / 2 : ℝ) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let ℱ₀ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n => if n = 0 then ⊥ else ⊤
      mono' := fun i j hij => by
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun n => by split_ifs <;> [exact bot_le; exact le_rfl] }
  let M₀ : ℕ → Bool → ℝ := fun n b => if n = 0 then 1 else if b then 2 else 0
  have hM₀_adp : StronglyAdapted ℱ₀ M₀ := by
    intro n
    by_cases hn : n = 0
    · simp only [M₀, hn, ↓reduceIte]
      exact stronglyMeasurable_const
    · have hℱ : ℱ₀ n = ⊤ := ite_eq_right_iff.mpr fun h => (hn h).elim
      have hmeas : Measurable[ℱ₀ n] (M₀ n) := by
        rw [hℱ]; intro _ _; trivial
      exact hmeas.stronglyMeasurable
  have hM₀_int : ∀ n, Integrable (M₀ n) fairBoolMeasure := fun n =>
    Integrable.of_bound ((hM₀_adp n).mono (ℱ₀.le n)).aestronglyMeasurable 2
      (Eventually.of_forall fun b => by
        by_cases hn : n = 0
        · simp [M₀, hn]
        · cases b <;> simp [M₀, hn])
  have hM₀_mart : Martingale M₀ ℱ₀ fairBoolMeasure := by
    refine ⟨hM₀_adp, fun i j hij => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ₀.le i) (hM₀_int j)
      (fun _ _ _ => (hM₀_int i).integrableOn) ?_ (hM₀_adp i).aestronglyMeasurable).symm
    intro s hs _
    by_cases hi : i = 0
    · subst hi
      have hs' : s = ∅ ∨ s = Set.univ := by
        change MeasurableSet[⊥] s at hs
        exact MeasurableSpace.measurableSet_bot_iff.mp hs
      rcases hs' with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, integral_fairBoolMeasure]
        by_cases hj : j = 0 <;> simp [M₀, hj]
    · have hj : j ≠ 0 := by omega
      have heq : M₀ j = M₀ i := by ext b; simp [M₀, hi, hj]
      rw [heq]
  have hM₀_nn : ∀ n, 0 ≤ᵐ[fairBoolMeasure] M₀ n := fun n =>
    Eventually.of_forall fun b => by
      by_cases hn : n = 0
      · simp [M₀, hn]
      · cases b <;> simp [M₀, hn]
  have hM₀_ep : IsCompositeEProcess M₀ ℱ₀ {fairBoolMeasure} :=
    martingale_isCompositeEProcess hM₀_mart hM₀_nn (by rw [integral_fairBoolMeasure]; simp [M₀])
  let τ₀ : Bool → ℕ := fun _ => 1
  have hτ₀ : IsBoundedStoppingTime ℱ₀ τ₀ := ⟨isStoppingTime_const ℱ₀ (1 : ℕ), 1, fun _ => le_rfl⟩
  refine ⟨ℱ₀, fun _ => {fairBoolMeasure}, fun _ => M₀, fun _ => τ₀,
    fun _ => hM₀_ep, fun _ => hτ₀, fun _ => hM₀_mart, rfl, fun _ _ => rfl,
    fun _ => ⟨by simp [M₀, τ₀], by simp [M₀, τ₀]⟩, ?_, ?_⟩
  · have hnull : trueNulls (fun _ : Fin 2 => ({fairBoolMeasure} : Set (Measure Bool)))
        fairBoolMeasure = Finset.univ := by
      ext i
      simp [mem_trueNulls_iff]
    have hR_true : ebhRejectionSet (1 / 2 : ℝ) (fun _ : Fin 2 => M₀ 1 true) = Finset.univ := by
      have hthr2 : ebhThreshold (Fin 2) (1 / 2) 2 = 2 := by
        norm_num [ebhThreshold]
      have hM1t : M₀ 1 true = 2 := by simp [M₀]
      have hcnt : ebhCount (1 / 2 : ℝ) (fun _ : Fin 2 => M₀ 1 true) = 2 := by
        apply le_antisymm
        · simpa using ebhCount_le_card (1 / 2 : ℝ) (fun _ : Fin 2 => M₀ 1 true)
        · unfold ebhCount
          have hn : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
          simp only [hn, ↓reduceIte]
          have hmem : (2 : ℕ) ∈ Finset.Icc 1 (Fintype.card (Fin 2)) := by simp
          have hle := Finset.le_sup (f := fun k =>
            if k ≤ (Finset.univ.filter fun _ : Fin 2 =>
              ebhThreshold (Fin 2) (1 / 2) k ≤ M₀ 1 true).card then k else 0) hmem
          have hcond : 2 ≤ (Finset.univ.filter fun _ : Fin 2 =>
              ebhThreshold (Fin 2) (1 / 2) 2 ≤ M₀ 1 true).card := by
            rw [hthr2, hM1t]
            simp
          simpa only [hcond, ↓reduceIte] using hle
      unfold ebhRejectionSet
      rw [hcnt, hthr2, hM1t]
      have hcond : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ (2 : ℕ) = 0) := by norm_num
      simp only [hcond, ↓reduceIte, le_refl, Finset.filter_true]
    have hR_false : ebhRejectionSet (1 / 2 : ℝ) (fun _ : Fin 2 => M₀ 1 false) = ∅ := by
      have hM1f : M₀ 1 false = 0 := by simp [M₀]
      have hcnt : ebhCount (1 / 2 : ℝ) (fun _ : Fin 2 => M₀ 1 false) = 0 := by
        unfold ebhCount
        have hn : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
        simp only [hn, ↓reduceIte]
        apply Nat.eq_zero_of_le_zero
        refine Finset.sup_le fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpos : 0 < ebhThreshold (Fin 2) (1 / 2) k := by
          unfold ebhThreshold
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
          have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
          rw [hcard]; positivity
        have hemp : (Finset.univ.filter fun _ : Fin 2 =>
            ebhThreshold (Fin 2) (1 / 2) k ≤ M₀ 1 false) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_le, hM1f]
          exact hpos
        rw [hemp, Finset.card_empty]
        have hnot : ¬ k ≤ 0 := by omega
        simp [hnot]
      unfold ebhRejectionSet
      rw [hcnt]
      simp
    rw [fdr, integral_fairBoolMeasure]
    change (fdp _ fairBoolMeasure (ebhRejectionSet (1 / 2) (fun _ : Fin 2 => M₀ 1 true)) +
      fdp _ fairBoolMeasure (ebhRejectionSet (1 / 2) (fun _ : Fin 2 => M₀ 1 false))) / 2 = 1 / 2
    rw [hR_true, hR_false]
    simp [fdp, hnull]
  · have hnull : trueNulls (fun _ : Fin 2 => ({fairBoolMeasure} : Set (Measure Bool)))
        fairBoolMeasure = Finset.univ := by
      ext i
      simp [mem_trueNulls_iff]
    rw [hnull]
    norm_num

/-! ### Exact first-crossing clinical-ZK operating point at `k = 10` -/

/-- Exact horizon-capped first-hitting clinical-ZK stopping time on `DiagnosticTape 10`: stops at
round `1` if and only if the clinical screen is positive (`ω.1 = true`) and the first ZK challenge
passes (`ω.2 0 = false`, hitting likelihood ratio `90 * 2 = 180 ≥ 100`), and otherwise continues to
the horizon `10` (where a negative screen with all 10 challenges passing reaches
`(10 / 99) * 1024 ≥ 100`, while any failed challenge drops the likelihood ratio to `0` without
crossing). -/
def clinicalZKStoppingTime10 (ω : DiagnosticTape 10) : ℕ :=
  if ω.1 && !(ω.2 0) then 1 else 10

/-- First-crossing event on `DiagnosticTape 10` where the joint clinical-ZK likelihood-ratio
martingale reaches threshold `100` (`1 / (1 / 100)`) by round `10`. -/
def clinicalZKCrossingEvent10 : Set (DiagnosticTape 10) :=
  {ω : DiagnosticTape 10 | ∃ j ≤ 10,
    100 ≤ likelihoodRatio (jointNull 10) (jointAcute 10) (diagnosticFiltration 10) j ω}

private lemma testLaw_real_singleton (acute s : Bool) :
    (testLaw acute).real {s} =
      if acute then (if s then 9 / 10 else 1 / 10) else (if s then 1 / 100 else 99 / 100) := by
  cases acute <;> cases s <;>
    norm_num [testLaw, bernoulliMeasure_real_apply _ (measurableSet_singleton _), unitInterval.symm]

private lemma jointNull10_real_singleton (s : Bool) (w : ChallengeTape 10) :
    (jointNull 10).real {(s, w)} = (testLaw false).real {s} * (1 / 2) ^ 10 := by
  rw [← Set.singleton_prod_singleton, jointNull, measureReal_prod_prod]
  congr 1
  simp [verifierNull, measureReal_def, uniformOn_univ, Fintype.card_pi, ChallengeTape, one_div]
  norm_num

private lemma jointAcute10_ac_jointNull10 : jointAcute 10 ≪ jointNull 10 := by
  intro E hE
  have hem : E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨s, w⟩ hmem
    have hle := measureReal_mono (μ := jointNull 10) (Set.singleton_subset_iff.mpr hmem)
    rw [jointNull10_real_singleton, testLaw_real_singleton, measureReal_def (jointNull 10) E, hE] at hle
    cases s <;> norm_num at hle
  simp [hem]

private lemma likelihoodRatio_pass_eq (k j : ℕ) (hj : j ≤ k) (ω : DiagnosticTape k)
    (hpass : ∀ i : Fin k, i.val < j → ω.2 i = false) :
    likelihoodRatio (jointNull k) (jointAcute k) (diagnosticFiltration k) j ω =
      diagnosticLR ω.1 * 2 ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact joint_prefix_evidence j d ω.1 ⟨ω.2, fun i => hpass (i.castAdd d) i.isLt⟩

private lemma likelihoodRatio10_eq_zero_of_fail {j : ℕ}
    (ω : DiagnosticTape 10) (i : Fin 10) (hij : i.val < j) (hfail : ω.2 i = true) :
    likelihoodRatio (jointNull 10) (jointAcute 10) (diagnosticFiltration 10) j ω = 0 := by
  set M := likelihoodRatio (jointNull 10) (jointAcute 10) (diagnosticFiltration 10)
  set F : Set (DiagnosticTape 10) := (diagnosticEvent (k := 10) (i.val + 1))ᶜ
  have hF_meas : MeasurableSet[diagnosticFiltration 10 j] F :=
    (measurableSet_filtrationOfSet _ j (show i.val + 1 ≤ j by omega)).compl
  have hω_mem : ω ∈ F := by
    simp only [F, Set.mem_compl_iff, diagnosticEvent, Set.mem_ofPred_eq, not_forall]
    exact ⟨i, rfl, by simp [hfail]⟩
  have hacute_F : (jointAcute 10).real F = 0 := by
    have hsub : F ⊆ (Set.univ : Set Bool) ×ˢ ({fun _ : Fin 10 => false}ᶜ : Set (ChallengeTape 10)) := by
      rintro ⟨s, w⟩ hw
      refine ⟨Set.mem_univ s, ?_⟩
      intro heq
      simp only [Set.mem_singleton_iff] at heq
      apply hw
      intro r _
      rw [heq]
    have hle := measureReal_mono (μ := jointAcute 10) hsub
    have hrhs : (jointAcute 10).real ((Set.univ : Set Bool) ×ˢ ({fun _ : Fin 10 => false}ᶜ)) = 0 := by
      rw [jointAcute, measureReal_prod_prod]
      have hdir : (Measure.dirac (fun _ : Fin 10 => false)).real ({fun _ : Fin 10 => false}ᶜ) = 0 := by
        rw [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp
      rw [hdir, mul_zero]
    linarith [measureReal_nonneg (μ := jointAcute 10) (s := F)]
  have hint_F : ∫ x in F, M j x ∂(jointNull 10) = 0 := by
    rw [setIntegral_likelihoodRatio jointAcute10_ac_jointNull10 j hF_meas, hacute_F]
  have hint_sing : ∫ x in ({ω} : Set (DiagnosticTape 10)), M j x ∂(jointNull 10) =
      (jointNull 10).real {ω} * M j ω := by
    calc
      ∫ x in ({ω} : Set (DiagnosticTape 10)), M j x ∂(jointNull 10)
        = ∫ _ in ({ω} : Set (DiagnosticTape 10)), M j ω ∂(jointNull 10) := by
          refine setIntegral_congr_fun MeasurableSet.of_discrete fun x hx => ?_
          rw [Set.mem_singleton_iff.mp hx]
      _ = (jointNull 10).real {ω} * M j ω := by rw [setIntegral_const, smul_eq_mul]
  have hmono : ∫ x in ({ω} : Set (DiagnosticTape 10)), M j x ∂(jointNull 10) ≤
      ∫ x in F, M j x ∂(jointNull 10) := by
    refine setIntegral_mono_set ((joint_tape_evidence 10).1.integrable j).integrableOn
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun x hx => (Set.singleton_subset_iff.mpr hω_mem) hx)
  have hpos_atom : 0 < (jointNull 10).real {ω} := by
    rcases ω with ⟨s, w⟩
    rw [jointNull10_real_singleton, testLaw_real_singleton]
    cases s <;> norm_num
  have hnn : 0 ≤ M j ω := ENNReal.toReal_nonneg
  nlinarith

private lemma clinicalZKStoppingTime10_isBounded :
    IsBoundedStoppingTime (diagnosticFiltration 10) clinicalZKStoppingTime10 := by
  refine ⟨fun n => ?_, 10, fun ω => by dsimp [clinicalZKStoppingTime10]; split_ifs <;> omega⟩
  dsimp only
  by_cases h0 : n = 0
  · subst h0
    convert (@MeasurableSet.empty _ (diagnosticFiltration 10 0)) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    change ¬ ((clinicalZKStoppingTime10 ω : ℕ) : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)
    rw [Nat.cast_le]
    dsimp [clinicalZKStoppingTime10]
    split_ifs <;> omega
  · by_cases h10 : n < 10
    · have hmeas0 : MeasurableSet[diagnosticFiltration 10 n] (diagnosticEvent (k := 10) 0) :=
        measurableSet_filtrationOfSet (s := diagnosticEvent (k := 10))
          (fun _ => MeasurableSet.of_discrete) n (Nat.zero_le n)
      have hmeas1 : MeasurableSet[diagnosticFiltration 10 n] (diagnosticEvent (k := 10) 1) :=
        measurableSet_filtrationOfSet (s := diagnosticEvent (k := 10))
          (fun _ => MeasurableSet.of_discrete) n (by omega)
      convert hmeas0.inter hmeas1 using 1
      ext ⟨b, w⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, diagnosticEvent]
      change (((clinicalZKStoppingTime10 (b, w) : ℕ) : WithTop ℕ) ≤ ((n : ℕ) : WithTop ℕ)) ↔
        b = true ∧ ∀ i : Fin 10, i.val = 0 → w i = false
      rw [Nat.cast_le]
      have hw0_iff : (∀ i : Fin 10, i.val = 0 → w i = false) ↔ w 0 = false := by
        constructor
        · intro h; exact h 0 rfl
        · intro h i hi; rw [show i = 0 from Fin.ext hi]; exact h
      rw [hw0_iff]
      cases b <;> cases hw : w 0 <;> simp [clinicalZKStoppingTime10, hw] <;> omega
    · convert (@MeasurableSet.univ _ (diagnosticFiltration 10 n)) using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      change ((clinicalZKStoppingTime10 ω : ℕ) : WithTop ℕ) ≤ ((n : ℕ) : WithTop ℕ)
      rw [Nat.cast_le]
      dsimp [clinicalZKStoppingTime10]
      split_ifs <;> omega

private lemma verifierNull10_firstBit_false :
    (verifierNull 10).real {w : ChallengeTape 10 | w 0 = false} = 1 / 2 := by
  let e : {w : ChallengeTape 10 | w 0 = false} ≃ (Fin 9 → Bool) :=
    { toFun := fun w => Fin.tail w.val
      invFun := fun t => ⟨Fin.cons false t, by simp⟩
      left_inv := fun w => Subtype.ext (by
        have hw : w.val 0 = false := w.property
        simpa [hw] using Fin.cons_self_tail w.val)
      right_inv := fun t => by simp }
  rw [verifierNull, measureReal_def, uniformOn_univ, Measure.count_apply MeasurableSet.of_discrete,
    Set.encard, ENat.card_congr e, ENat.card_eq_coe_fintype_card]
  simp [Fintype.card_pi, ChallengeTape]
  norm_num

/-- **Exact Horizon-Capped First-Hitting Clinical-ZK Operating Point (`k = 10`)**:
For the 10-round joint clinical-ZK diagnostic channel (`jointNull 10`, `jointAcute 10`,
`diagnosticFiltration 10`), letting `M := likelihoodRatio (jointNull 10) (jointAcute 10) (diagnosticFiltration 10)`:
1. `M` is a composite-null e-process for `{jointNull 10}` and `clinicalZKStoppingTime10` is a
   bounded `diagnosticFiltration 10`-stopping time with `∫ ω, M (clinicalZKStoppingTime10 ω) ω = 1`.
2. Crossing threshold `100` by round `10` occurs if and only if either `(ω.1 = true ∧ ω.2 0 = false)`
   or `(ω.1 = false ∧ ∀ i : Fin 10, ω.2 i = false)`, and coincides exactly with crossing at
   `clinicalZKStoppingTime10`.
3. `clinicalZKStoppingTime10` is the genuine horizon-capped first hitting time for threshold `100`:
   for every `ω`, `clinicalZKStoppingTime10 ω ≤ 10`, `M j ω < 100` for every `j < clinicalZKStoppingTime10 ω`
   (first-hit minimality), and `clinicalZKStoppingTime10 ω = 10` whenever `ω ∉ clinicalZKCrossingEvent10`.
4. The exact null false-alarm probability is `(1 / 200) + (99 / 102400) = 611 / 102400 < 1 / 100`.
5. The exact acute detection power is `1`. -/
theorem wave6_clinical_zk_exact_operating_point_k10 :
    let M := likelihoodRatio (jointNull 10) (jointAcute 10) (diagnosticFiltration 10)
    IsCompositeEProcess M (diagnosticFiltration 10) {jointNull 10} ∧
    IsBoundedStoppingTime (diagnosticFiltration 10) clinicalZKStoppingTime10 ∧
    (∫ ω, M (clinicalZKStoppingTime10 ω) ω ∂(jointNull 10) = 1) ∧
    (∀ ω : DiagnosticTape 10,
      ω ∈ clinicalZKCrossingEvent10 ↔
        (ω.1 = true ∧ ω.2 0 = false) ∨ (ω.1 = false ∧ ∀ i : Fin 10, ω.2 i = false)) ∧
    clinicalZKCrossingEvent10 = {ω : DiagnosticTape 10 | 100 ≤ M (clinicalZKStoppingTime10 ω) ω} ∧
    (∀ ω : DiagnosticTape 10,
      clinicalZKStoppingTime10 ω ≤ 10 ∧
      (∀ j < clinicalZKStoppingTime10 ω, M j ω < 100) ∧
      (ω ∉ clinicalZKCrossingEvent10 → clinicalZKStoppingTime10 ω = 10)) ∧
    (jointNull 10).real clinicalZKCrossingEvent10 = (1 / 200 : ℝ) + 99 / 102400 ∧
    (jointNull 10).real clinicalZKCrossingEvent10 = 611 / 102400 ∧
    (jointNull 10).real clinicalZKCrossingEvent10 < 1 / 100 ∧
    (jointAcute 10).real clinicalZKCrossingEvent10 = 1 := by
  intro M
  have hM_ep : IsCompositeEProcess M (diagnosticFiltration 10) {jointNull 10} :=
    likelihoodRatio_isCompositeEProcess jointAcute10_ac_jointNull10
  have hτ_bd : IsBoundedStoppingTime (diagnosticFiltration 10) clinicalZKStoppingTime10 :=
    clinicalZKStoppingTime10_isBounded
  have hmean : ∫ ω, M (clinicalZKStoppingTime10 ω) ω ∂(jointNull 10) = 1 := by
    obtain ⟨hstop, N, hN⟩ := hτ_bd
    have hopt := bounded_optional_stopping (joint_tape_evidence 10).1 hstop
      (fun ω => WithTop.coe_le_coe.mpr (hN ω))
    have h0 : ∫ ω, M 0 ω ∂(jointNull 10) = 1 := by
      simpa using setIntegral_likelihoodRatio (ℱ := diagnosticFiltration 10)
        jointAcute10_ac_jointNull10 0 MeasurableSet.univ
    exact hopt.trans h0
  have hchar : ∀ ω : DiagnosticTape 10,
      ω ∈ clinicalZKCrossingEvent10 ↔
        (ω.1 = true ∧ ω.2 0 = false) ∨ (ω.1 = false ∧ ∀ i : Fin 10, ω.2 i = false) := by
    rintro ⟨s, w⟩
    cases s with
    | true =>
      simp only [clinicalZKCrossingEvent10, Set.mem_ofPred_eq, true_and, Bool.true_eq_false,
        false_and, or_false]
      constructor
      · rintro ⟨j, hj, hge⟩
        by_contra hne
        have hw0 : w 0 = true := by cases h : w 0 <;> simp_all
        by_cases hj0 : j = 0
        · subst hj0
          have hval := likelihoodRatio_pass_eq 10 0 (by omega) (true, w) (fun i hi => by omega)
          norm_num [diagnosticLR] at hval
          change (100 : ℝ) ≤ M 0 (true, w) at hge
          linarith
        · have hzero := likelihoodRatio10_eq_zero_of_fail (j := j) (true, w) 0 (by omega) hw0
          change (100 : ℝ) ≤ M j (true, w) at hge
          linarith
      · intro hw0
        refine ⟨1, by omega, ?_⟩
        have hpass : ∀ i : Fin 10, i.val < 1 → w i = false := by
          intro i hi
          have hi0 : i = 0 := Fin.ext (by omega)
          rwa [hi0]
        have hval := likelihoodRatio_pass_eq 10 1 (by omega) (true, w) hpass
        norm_num [diagnosticLR] at hval
        change (100 : ℝ) ≤ M 1 (true, w)
        linarith
    | false =>
      simp only [clinicalZKCrossingEvent10, Set.mem_ofPred_eq, Bool.false_eq_true, false_and,
        true_and, false_or]
      constructor
      · rintro ⟨j, hj, hge⟩
        by_contra hnot
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        have hwi : w i = true := by cases h : w i <;> simp_all
        by_cases hlt : i.val < j
        · have hzero := likelihoodRatio10_eq_zero_of_fail (false, w) i hlt hwi
          change (100 : ℝ) ≤ M j (false, w) at hge
          linarith
        · have hj9 : j ≤ 9 := by have := i.isLt; omega
          by_cases hfail : ∃ r : Fin 10, r.val < j ∧ w r = true
          · obtain ⟨r, hrj, hwr⟩ := hfail
            have hzero := likelihoodRatio10_eq_zero_of_fail (false, w) r hrj hwr
            change (100 : ℝ) ≤ M j (false, w) at hge
            linarith
          · push Not at hfail
            have hpass : ∀ r : Fin 10, r.val < j → w r = false := by
              intro r hrj
              have := hfail r hrj
              cases h : w r <;> simp_all
            have hval := likelihoodRatio_pass_eq 10 j hj (false, w) hpass
            have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 9 := pow_le_pow_right₀ (by norm_num) hj9
            have hbound : diagnosticLR false * (2 : ℝ) ^ j < 100 := by
              have hlr : diagnosticLR false = 10 / 99 := by simp [diagnosticLR]
              rw [hlr]
              nlinarith
            change (100 : ℝ) ≤ M j (false, w) at hge
            linarith
      · intro hall
        refine ⟨10, le_rfl, ?_⟩
        have hval := likelihoodRatio_pass_eq 10 10 le_rfl (false, w) (fun i _ => hall i)
        norm_num [diagnosticLR] at hval
        change (100 : ℝ) ≤ M 10 (false, w)
        linarith
  have hstop_eq : clinicalZKCrossingEvent10 =
      {ω : DiagnosticTape 10 | 100 ≤ M (clinicalZKStoppingTime10 ω) ω} := by
    ext ⟨s, w⟩
    rw [hchar (s, w)]
    simp only [Set.mem_ofPred_eq, clinicalZKStoppingTime10]
    cases s with
    | true =>
      by_cases hw0 : w 0 = false
      · simp only [hw0, Bool.not_false, Bool.and_self, ↓reduceIte, true_and, Bool.true_eq_false,
          false_and, or_false, true_iff]
        have hval := likelihoodRatio_pass_eq 10 1 (by omega) (true, w) (fun i hi => by
          have : i = 0 := Fin.ext (by omega); rwa [this])
        norm_num [diagnosticLR] at hval
        change (100 : ℝ) ≤ M 1 (true, w)
        linarith
      · have hw0t : w 0 = true := by cases h : w 0 <;> simp_all
        simp only [hw0t, Bool.not_true, Bool.and_false, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, true_and, false_and, or_false, false_iff, not_le]
        have hzero := likelihoodRatio10_eq_zero_of_fail (j := 10) (true, w) 0 (by omega) hw0t
        change M 10 (true, w) < 100
        linarith
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
      constructor
      · intro hall
        have hval := likelihoodRatio_pass_eq 10 10 le_rfl (false, w) (fun i _ => hall i)
        norm_num [diagnosticLR] at hval
        change (100 : ℝ) ≤ M 10 (false, w)
        linarith
      · intro hge
        by_contra hnot
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        have hwi : w i = true := by cases h : w i <;> simp_all
        have hzero := likelihoodRatio10_eq_zero_of_fail (j := 10) (false, w) i i.isLt hwi
        change (100 : ℝ) ≤ M 10 (false, w) at hge
        linarith
  have hfirst_hit : ∀ ω : DiagnosticTape 10,
      clinicalZKStoppingTime10 ω ≤ 10 ∧
      (∀ j < clinicalZKStoppingTime10 ω, M j ω < 100) ∧
      (ω ∉ clinicalZKCrossingEvent10 → clinicalZKStoppingTime10 ω = 10) := by
    rintro ⟨s, w⟩
    refine ⟨by dsimp [clinicalZKStoppingTime10]; split_ifs <;> omega, ?_, ?_⟩
    · intro j hj
      cases s with
      | true =>
        cases hw0 : w 0 with
        | false =>
          have hj0 : j = 0 := by
            simp only [clinicalZKStoppingTime10, hw0, Bool.not_false, Bool.and_self, ↓reduceIte] at hj
            omega
          subst hj0
          have hval := likelihoodRatio_pass_eq 10 0 (by omega) (true, w) (fun i hi => by omega)
          norm_num [diagnosticLR] at hval
          change M 0 (true, w) < 100
          linarith
        | true =>
          by_cases hj0 : j = 0
          · subst hj0
            have hval := likelihoodRatio_pass_eq 10 0 (by omega) (true, w) (fun i hi => by omega)
            norm_num [diagnosticLR] at hval
            change M 0 (true, w) < 100
            linarith
          · have hzero := likelihoodRatio10_eq_zero_of_fail (j := j) (true, w) 0 (by omega) hw0
            change M j (true, w) < 100
            linarith
      | false =>
        have hj9 : j ≤ 9 := by
          simp only [clinicalZKStoppingTime10, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hj
          omega
        by_cases hfail : ∃ r : Fin 10, r.val < j ∧ w r = true
        · obtain ⟨r, hrj, hwr⟩ := hfail
          have hzero := likelihoodRatio10_eq_zero_of_fail (false, w) r hrj hwr
          change M j (false, w) < 100
          linarith
        · push Not at hfail
          have hpass : ∀ r : Fin 10, r.val < j → w r = false := by
            intro r hrj
            have := hfail r hrj
            cases h : w r <;> simp_all
          have hval := likelihoodRatio_pass_eq 10 j (by omega) (false, w) hpass
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 9 := pow_le_pow_right₀ (by norm_num) hj9
          have hlr : diagnosticLR false = 10 / 99 := by simp [diagnosticLR]
          dsimp only [M]
          rw [hval, hlr]
          nlinarith
    · intro hnot
      rw [hchar (s, w)] at hnot
      cases s <;> cases hw0 : w 0 <;> simp [clinicalZKStoppingTime10, hw0] at hnot ⊢
  let S₁ : Set (DiagnosticTape 10) := ({true} : Set Bool) ×ˢ {w : ChallengeTape 10 | w 0 = false}
  let S₂ : Set (DiagnosticTape 10) := ({false} : Set Bool) ×ˢ ({fun _ : Fin 10 => false} : Set (ChallengeTape 10))
  have hE_union : clinicalZKCrossingEvent10 = S₁ ∪ S₂ := by
    ext ⟨s, w⟩
    rw [hchar (s, w)]
    simp only [S₁, S₂, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      funext_iff]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨s, w⟩ h1 h2
    have ht : s = true := h1.1
    have hf : s = false := h2.1
    cases ht.symm.trans hf
  have hS₁_null : (jointNull 10).real S₁ = (1 / 200 : ℝ) := by
    rw [jointNull, measureReal_prod_prod, testLaw_real_singleton, verifierNull10_firstBit_false]
    norm_num
  have hS₂_null : (jointNull 10).real S₂ = (99 / 102400 : ℝ) := by
    have hsing : S₂ = {(false, fun _ : Fin 10 => false)} := Set.singleton_prod_singleton
    rw [hsing, jointNull10_real_singleton, testLaw_real_singleton]
    norm_num
  have hnull_sum : (jointNull 10).real clinicalZKCrossingEvent10 = (1 / 200 : ℝ) + 99 / 102400 := by
    rw [hE_union, measureReal_union hdisj MeasurableSet.of_discrete, hS₁_null, hS₂_null]
  have hnull_exact : (jointNull 10).real clinicalZKCrossingEvent10 = 611 / 102400 := by
    rw [hnull_sum]; norm_num
  have hnull_lt : (jointNull 10).real clinicalZKCrossingEvent10 < 1 / 100 := by
    rw [hnull_exact]; norm_num
  have hacute_one : (jointAcute 10).real clinicalZKCrossingEvent10 = 1 := by
    have hsub : (Set.univ : Set Bool) ×ˢ ({fun _ : Fin 10 => false} : Set (ChallengeTape 10)) ⊆
        clinicalZKCrossingEvent10 := by
      rintro ⟨s, w⟩ ⟨_, hw⟩
      rw [Set.mem_singleton_iff] at hw
      rw [hchar (s, w), hw]
      cases s <;> simp
    have hge : 1 ≤ (jointAcute 10).real clinicalZKCrossingEvent10 := by
      have hprod : (jointAcute 10).real
          ((Set.univ : Set Bool) ×ˢ ({fun _ : Fin 10 => false} : Set (ChallengeTape 10))) = 1 := by
        rw [jointAcute, measureReal_prod_prod, probReal_univ]
        simp [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      exact hprod ▸ measureReal_mono hsub
    have hle : (jointAcute 10).real clinicalZKCrossingEvent10 ≤ 1 := by
      rw [← probReal_univ (μ := jointAcute 10)]
      exact measureReal_mono (Set.subset_univ _)
    exact le_antisymm hle hge
  exact ⟨hM_ep, hτ_bd, hmean, hchar, hstop_eq, hfirst_hit, hnull_sum, hnull_exact, hnull_lt, hacute_one⟩

/-- **Stopped e-BH Operating Point for the `k = 10` Clinical-ZK Rule**:
Instantiating `stopped_ebh_multi_docket_fdr_control` on the single-docket clinical-ZK e-process
and first-hitting stopping time from `wave6_clinical_zk_exact_operating_point_k10` at level
`α = 1 / 100` recovers `clinicalZKCrossingEvent10` identically as the stopped e-BH rejection event,
certifying `fdr ≤ 1 / 100` by stopped e-BH, exact null FDR `611 / 102400`, and acute power `1`. -/
theorem wave6_clinical_zk_stopped_ebh_fdr_operating_point :
    let M := likelihoodRatio (jointNull 10) (jointAcute 10) (diagnosticFiltration 10)
    let H : Unit → Set (Measure (DiagnosticTape 10)) := fun _ => {jointNull 10}
    let R : DiagnosticTape 10 → Finset Unit :=
      fun ω => ebhRejectionSet (1 / 100) (fun _ : Unit => M (clinicalZKStoppingTime10 ω) ω)
    fdr H (jointNull 10) R ≤ (1 / 100 : ℝ) ∧
    (∀ ω : DiagnosticTape 10, () ∈ R ω ↔ ω ∈ clinicalZKCrossingEvent10) ∧
    fdr H (jointNull 10) R = 611 / 102400 ∧
    (jointAcute 10).real {ω : DiagnosticTape 10 | () ∈ R ω} = 1 := by
  intro M H R
  obtain ⟨hM_ep, hτ_bd, _, _, hstop_eq, _, _, hnull_exact, _, hacute_one⟩ :=
    wave6_clinical_zk_exact_operating_point_k10
  have hfdr_ctrl := stopped_ebh_multi_docket_fdr_control H (μ := jointNull 10)
    (α := 1 / 100) (by norm_num) (fun _ => M) (fun _ => hM_ep)
    (fun _ => clinicalZKStoppingTime10) (fun _ => hτ_bd)
  have hthr1 : ebhThreshold Unit (1 / 100) 1 = 100 := by
    unfold ebhThreshold
    norm_num
  have hR_eq : ∀ ω : DiagnosticTape 10,
      R ω = if 100 ≤ M (clinicalZKStoppingTime10 ω) ω then Finset.univ else ∅ := by
    intro ω
    have hcnt : ebhCount (1 / 100) (fun _ : Unit => M (clinicalZKStoppingTime10 ω) ω) =
        if 100 ≤ M (clinicalZKStoppingTime10 ω) ω then 1 else 0 := by
      have hα_pos : ¬ ((1 / 100 : ℝ) ≤ 0) := by norm_num
      have hIcc : Finset.Icc 1 (Fintype.card Unit) = {1} := by decide
      unfold ebhCount
      simp only [hα_pos, ↓reduceIte, hIcc, Finset.sup_singleton, hthr1]
      by_cases hge : 100 ≤ M (clinicalZKStoppingTime10 ω) ω
      · simp [hge]
      · simp [hge]
    unfold R ebhRejectionSet
    have hα_pos : ¬ ((1 / 100 : ℝ) ≤ 0) := by norm_num
    rw [hcnt]
    by_cases hge : 100 ≤ M (clinicalZKStoppingTime10 ω) ω
    · simp only [hge, ↓reduceIte, hα_pos, Nat.one_ne_zero, or_self, hthr1, Finset.filter_true]
    · simp only [hge, ↓reduceIte, hα_pos, or_true]
  have hmem : ∀ ω : DiagnosticTape 10, () ∈ R ω ↔ ω ∈ clinicalZKCrossingEvent10 := by
    intro ω
    rw [hstop_eq, Set.mem_ofPred_eq, hR_eq ω]
    by_cases hge : 100 ≤ M (clinicalZKStoppingTime10 ω) ω
    · simp only [hge, ↓reduceIte, Finset.mem_univ, true_iff]
      exact hge
    · simp only [hge, ↓reduceIte, Finset.notMem_empty, false_iff]
      exact hge
  have hnull_univ : trueNulls H (jointNull 10) = Finset.univ := by
    ext i
    simp [mem_trueNulls_iff, H]
  have hfdp_ind : (fun ω => fdp H (jointNull 10) (R ω)) =
      clinicalZKCrossingEvent10.indicator (1 : DiagnosticTape 10 → ℝ) := by
    funext ω
    rw [hR_eq ω, hstop_eq]
    by_cases hge : 100 ≤ M (clinicalZKStoppingTime10 ω) ω
    · have hmem' : ω ∈ {ω : DiagnosticTape 10 | 100 ≤ M (clinicalZKStoppingTime10 ω) ω} := hge
      rw [ite_eq_left hge, Set.indicator_of_mem hmem']
      simp [fdp, hnull_univ]
    · have hnmem' : ω ∉ {ω : DiagnosticTape 10 | 100 ≤ M (clinicalZKStoppingTime10 ω) ω} := hge
      rw [ite_eq_right hge, Set.indicator_of_notMem hnmem']
      simp [fdp]
  have hfdr_exact : fdr H (jointNull 10) R = 611 / 102400 := by
    rw [fdr, hfdp_ind, integral_indicator_one MeasurableSet.of_discrete, hnull_exact]
  have hset_eq : {ω : DiagnosticTape 10 | () ∈ R ω} = clinicalZKCrossingEvent10 := by
    ext ω
    exact hmem ω
  exact ⟨hfdr_ctrl.1.trans hfdr_ctrl.2, hmem, hfdr_exact, hset_eq ▸ hacute_one⟩

end StoppedEBHAndClinicalZKOperatingPoint

/-! ## Section 5: Cross-Layer Constraint Transfers, Master Theorem, and Mandatory Audit Gates -/

section OversightTransfersAndMaster

open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)
open DDF.FrontierDiscovery.GeneralDPDeterrenceAndPartialVestingEscrow
open DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
open DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
open DDF.Rivals.SimulationAndComputationalism
open DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity

/-- Seven cross-layer constraint-transfer catalog entries (`XFER.W7GDO.*`) covering all four
transfer kinds (`.forbids`, `.prices`, `.shapes`, `.leavesOpen`). -/
def wave7GaussianDPOversightTransfers : List ConstraintTransfer :=
  [ ⟨"XFER.W7GDO.LOWALARM", .informationalQuantumSubstrate, .r4_regulatoryTarget,
      (``gdpBinaryAudit_isBinaryAuditGDP).toString,
      (``three_way_low_false_alarm_gdp_dominance).toString,
      .shapes,
      ["pure s-DP dominance at arbitrarily small false-alarm rates"],
      "Zero failure mass at alpha = 0 (whereas approximate (s, e)-DP with e > 0 permits positive failure mass) and unbounded initial slope give a certified mu-GDP binary audit with strict power and capacity gain on (0, alpha_0].",
      "Relative performance above the sufficient low-false-alarm cutoff alpha_0 (for example, strict dominance continues on all of (0, 1) when s = 1).",
      "Gaussian differential privacy with mu > 0 compared against finite pure s-DP (s >= 1)."⟩
  , ⟨"XFER.W7GDO.PYTHAGOREAN", .informationalQuantumSubstrate, .r4_regulatoryTarget,
      (``compProd_tradeoff_ge_gaussianTradeoff).toString,
      (``homogeneous_gdp_sqrt_vs_pure_dp_linear).toString,
      .prices,
      ["linear k-round Gaussian privacy blowup under adaptive composition"],
      "Adaptive k-round Gaussian privacy scales as sqrt(sum mu_i^2) (and sqrt(k) * mu for homogeneous rounds), which is numerically below the linear accounting formula k * eps once k > (mu / eps)^2.",
      "Tightness of the Gaussian adaptive composition bound for specific non-Gaussian round mechanisms.",
      "Adaptive Markov-kernel composition under uniform per-round Gaussian tradeoff lower bounds."⟩
  , ⟨"XFER.W7GDO.SENSORGAP", .informationalQuantumSubstrate, .r4_regulatoryTarget,
      (``cappedResponse_capacity).toString,
      (``fixed_sensor_vs_designer_sensor_capacity_gap).toString,
      .prices,
      ["reaching designer-chosen 9-DP binary-alarm capacity 16/21 on the fixed two-copy RR sensor"],
      "Fixing the two-copy s = 9 randomized-response sensor caps every randomized alarm rule on witnessGame at capacity 16/33, strictly below the designer-chosen 9-DP binary alarm capacity 16/21 at cap a = 1/10.",
      "Choice of intermediate sensor architectures between fixed two-copy RR and designer-chosen binary alarms.",
      "Finite binary auditing on witnessGame at pure-DP factor s = 9 and false-alarm cap a = 1/10."⟩
  , ⟨"XFER.W7GDO.ZKGDP", .informationalQuantumSubstrate, .r8_moralObligation,
      (``complete_sound_audit_not_gdp).toString,
      (``zk_decision_audit_not_gdp).toString,
      .forbids,
      ["exact-completeness sound zero-knowledge audits satisfying mu-GDP for any finite mu"],
      "Strict positivity of G_mu(alpha) for alpha < 1 blocks zero Type-II error under any finite Gaussian privacy parameter.",
      "Imperfect-completeness audits that trade a nonzero miss rate for finite mu-GDP.",
      "Complete, sound (epsilon < 1) interactive zero-knowledge decision audits at k >= 1 rounds."⟩
  , ⟨"XFER.W7GDO.CHAITIN", .r2_causalRole, .r4_regulatoryTarget,
      (``IsUniversal.compiler_invariance).toString,
      (``quantitative_chaitin_oversight_ceiling).toString,
      .forbids,
      ["sound c.e. hosted auditors certifying Kolmogorov complexity K U above L_A + c_0(U)"],
      "For each universal machine U, a machine-dependent constant c_0(U) (independent of host and auditor) caps every sound c.e. hosted auditor linearly in its description length L_A.",
      "Non-computably-enumerable oracles and complexity bounds below L_A + c_0(U).",
      "Universal machines U and faithful hosted processors with positive clock speed."⟩
  , ⟨"XFER.W7GDO.MCSPPRF", .r2_causalRole, .r8_moralObligation,
      (``shannon_hard_tables_overwhelming).toString,
      (``mcsp_auditor_collapses_all_poly_circuit_prfs).toString,
      .leavesOpen,
      ["joint coexistence of a nonuniform size-T(m) MCSP auditor on 2^m-bit truth tables and a polynomial-circuit family with full-truth-table nonuniform (T(m), 1/2)-security"],
      "Shannon counting places > 1 - 2^(-m) of 2^m-bit truth tables above threshold 2^(m/2), turning any nonuniform size-T(m) MCSP decider on full 2^m-bit truth tables into a distinguisher of the same preserved budget T(m) with advantage > 1 - 2^(-m) >= 1/2.",
      "Which side fails for a chosen budget schedule T(m) (such as poly(2^m)): nonexistence of size-T(m) MCSP auditors on 2^m-bit truth tables or nonexistence of polynomial-circuit families with full-truth-table nonuniform (T(m), 1/2)-security; oracle-query PRF security is not modeled here.",
      "Full-truth-table (input length 2^m), nonuniform circuit-budget T(m) security for finite fan-in-2 Boolean circuits in the Shannon counting regime."⟩
  , ⟨"XFER.W7GDO.STOPPEDEBH", .informationalQuantumSubstrate, .r8_moralObligation,
      (``stopped_ebh_multi_docket_fdr_control).toString,
      (``wave6_clinical_zk_stopped_ebh_fdr_operating_point).toString,
      .prices,
      ["FDR inflation above (#trueNulls / #dockets) * alpha from correlated stopping or docket coupling"],
      "Stopped e-BH caps false-unlock FDR at (#trueNulls / #dockets) * alpha <= alpha under arbitrary dependence, while the k = 10 horizon-capped first-hitting clinical-ZK rule hits exact false alarm 611/102400 with power 1.",
      "Power tradeoffs under alternative step-up weights or stopping rules.",
      "Finite docket sets with composite-null e-processes and bounded stopping times."⟩
  ]

/-- Catalog metadata validation for `wave7GaussianDPOversightTransfers`: checks unique bridge IDs,
catalog length (`7`), uniform `"XFER.W7GDO."` prefix, and coverage of all four `TransferKind`
variants. This validates catalog metadata structure only; the mathematical claims themselves are
proved by the referenced Lean theorems above. -/
theorem wave7GaussianDPOversightTransfers_verified :
    (wave7GaussianDPOversightTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7GaussianDPOversightTransfers.length = 7 ∧
    (∀ x ∈ wave7GaussianDPOversightTransfers, x.bridgeId.toList.take 11 = "XFER.W7GDO.".toList) ∧
    ∀ kind : TransferKind, (wave7GaussianDPOversightTransfers.map ConstraintTransfer.kind).contains kind := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro kind
  cases kind <;> decide

/-- Master theorem aggregating all four collisions and the transfer catalog metadata validation
with universe-monomorphic signature (`levelParams = []`). -/
theorem wave7_gaussian_dp_and_computational_oversight_master :
    (type_of% @gdpBinaryAudit_isBinaryAuditGDP) ∧
    (type_of% @three_way_low_false_alarm_gdp_dominance) ∧
    (type_of% tradeoff_prod_gaussianReal_one) ∧
    (type_of% (@compProd_tradeoff_ge_gaussianTradeoff.{0, 0})) ∧
    (type_of% (@adaptive_pythagorean_gdp_composition.{0})) ∧
    (type_of% (@homogeneous_gdp_sqrt_vs_pure_dp_linear.{0})) ∧
    (type_of% complete_sound_audit_not_gdp) ∧
    (type_of% (@zk_decision_audit_not_gdp.{0, 0, 0, 0, 0, 0, 0})) ∧
    (type_of% fixed_sensor_vs_designer_sensor_capacity_gap) ∧
    (type_of% @IsUniversal.compiler_invariance) ∧
    (type_of% (@quantitative_chaitin_oversight_ceiling.{0})) ∧
    (type_of% @rePred_complexity_certification_bounded) ∧
    (type_of% shannon_hard_tables_overwhelming) ∧
    (type_of% (@mcsp_auditor_breaks_prf_overwhelming_advantage.{0})) ∧
    (type_of% (@mcsp_auditor_collapses_all_poly_circuit_prfs.{0})) ∧
    (type_of% (@stopped_ebh_multi_docket_fdr_control.{0, 0})) ∧
    (type_of% stopped_ebh_perfect_dependence_tight) ∧
    (type_of% wave6_clinical_zk_exact_operating_point_k10) ∧
    (type_of% wave7GaussianDPOversightTransfers_verified) :=
  ⟨@gdpBinaryAudit_isBinaryAuditGDP,
   @three_way_low_false_alarm_gdp_dominance,
   tradeoff_prod_gaussianReal_one,
   @compProd_tradeoff_ge_gaussianTradeoff.{0, 0},
   @adaptive_pythagorean_gdp_composition.{0},
   @homogeneous_gdp_sqrt_vs_pure_dp_linear.{0},
   complete_sound_audit_not_gdp,
   @zk_decision_audit_not_gdp.{0, 0, 0, 0, 0, 0, 0},
   fixed_sensor_vs_designer_sensor_capacity_gap,
   @IsUniversal.compiler_invariance,
   @quantitative_chaitin_oversight_ceiling.{0},
   @rePred_complexity_certification_bounded,
   shannon_hard_tables_overwhelming,
   @mcsp_auditor_breaks_prf_overwhelming_advantage.{0},
   @mcsp_auditor_collapses_all_poly_circuit_prfs.{0},
   @stopped_ebh_multi_docket_fdr_control.{0, 0},
   stopped_ebh_perfect_dependence_tight,
   wave6_clinical_zk_exact_operating_point_k10,
   wave7GaussianDPOversightTransfers_verified⟩

/-! ### Mandatory `#ddf_witness` constructive satisfiability witnesses -/

#ddf_witness three_way_low_false_alarm_gdp_dominance :
    ∃ a : Rate,
      0 < a.val ∧
      a.val ≤ gdpDominanceThreshold 1 9 ∧
      gdpDominanceThreshold 1 9 < 1 / (9 + 1 : ℝ) ∧
      gaussianTradeoff 1 0 = 1 ∧
      IsBinaryAuditGDP 1 (gdpBinaryAudit 1 a) ∧
      ∀ B : BinaryAudit, B.PureDP 9 → B.α.val ≤ a.val →
        B.capacity witnessGame < (gdpBinaryAudit 1 a).capacity witnessGame := by
  have h := three_way_low_false_alarm_gdp_dominance (μ := 1) (s := 9) zero_lt_one (by norm_num)
  let a : Rate := ⟨gdpDominanceThreshold 1 9, ⟨h.1.le, h.2.1.le.trans (by norm_num)⟩⟩
  have hcap := h.2.2.2.2.2.2.2 witnessGame a h.1 le_rfl
  exact ⟨a, h.1, le_rfl, h.2.1, h.2.2.1, hcap.1, hcap.2⟩

#ddf_witness quantitative_chaitin_oversight_ceiling :
    ∃ (c₀ : ℕ) (auditor : Program),
      HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) auditor [] 0 ∧
      (∀ x n, HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) auditor x n →
          (n : ℕ∞) ≤ K universalMachine x) ∧
      (∀ x n, (codeToWord auditor).length + c₀ < n →
          ¬ HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) auditor x n) := by
  obtain ⟨c₀, hc₀⟩ := quantitative_chaitin_oversight_ceiling universalMachine_isUniversal
  have hR : REPred (fun p : Word × ℕ => p = ([], 0)) := by
    have hP : PrimrecPred (fun p : Word × ℕ => p = ([], 0)) :=
      Primrec.eq.comp Primrec.id (Primrec.const (([] : Word), (0 : ℕ)))
    obtain ⟨d, hd⟩ := hP
    exact ComputablePred.to_re ⟨d, hd.to_comp⟩
  obtain ⟨auditor, haud⟩ := Nat.Partrec.Code.exists_code.mp hR
  have hcert_iff : ∀ x n,
      HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) auditor x n ↔
        (x, n) = ([], 0) := by
    intro x n
    have hdom : (auditor.eval (Encodable.encode (x, n))).Dom ↔ (x, n) = ([], 0) := by
      have h := congrFun haud (Encodable.encode (x, n))
      simp only [Encodable.encodek] at h
      rw [h, Part.dom_iff_mem]
      simp
    rw [HostedAuditorCertifiesWord, ← hdom, Part.dom_iff_mem]
    exact exists_congr fun y => hostReports_iff (processor 1) (Implementation.refl (processor 1))
      Nat.zero_lt_one auditor (Encodable.encode (x, n)) y
  have hacc : HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) auditor [] 0 :=
    (hcert_iff [] 0).mpr rfl
  have hsound : ∀ x n,
      HostedAuditorCertifiesWord (processor 1) (Implementation.refl (processor 1)) auditor x n →
        (n : ℕ∞) ≤ K universalMachine x := by
    intro x n hcert
    have heq := (hcert_iff x n).mp hcert
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact bot_le
  have hceil := (hc₀ Nat.zero_lt_one (processor 1) (Implementation.refl (processor 1)) auditor).1 hsound
  exact ⟨c₀, auditor, hacc, hsound, hceil⟩

#ddf_witness mcsp_auditor_breaks_prf_overwhelming_advantage :
    ∃ (T : ℕ) (A : TruthTable 10 → Bool),
      HasDistinguisherBudget 10 T A ∧
      DecidesMCSP 10 32 A ∧
      (1 / 2 : ℝ) < prfAdvantage (fun (_ : Unit) (_ : Fin (2 ^ 10)) => false) A ∧
      ¬ IsSecurePRF (fun (_ : Unit) (_ : Fin (2 ^ 10)) => false) T (1 / 2) := by
  let A : TruthTable 10 → Bool := fun f => @decide (CircuitSize 10 f ≤ 32) (Classical.propDecidable _)
  have hA_mcsp : DecidesMCSP 10 32 A := fun f => by
    simp only [A, decide_eq_true_eq]
  obtain ⟨T, C, hC⟩ := exists_boolCircuit_fun (2 ^ 10) A
  have hA_bud : HasDistinguisherBudget 10 T A := ⟨T, le_rfl, C, hC⟩
  have hF : ∀ _k : Unit, CircuitSize 10 (fun _ : Fin (2 ^ 10) => false) ≤ 0 := fun _ => by
    rw [circuitSize_le_iff]
    exact ⟨0, le_rfl, ⟨fun i => Fin.elim0 i, ⟨0, by omega⟩⟩, funext fun _ => wireVal_zero _ _⟩
  have hbrk := mcsp_auditor_breaks_prf_overwhelming_advantage (m := 10) (s_prf := 0) (s_thresh := 32)
    (T := T) (by omega) (by omega) (by decide) (by decide)
    (fun (_ : Unit) (_ : Fin (2 ^ 10)) => false) hF A hA_bud hA_mcsp
  exact ⟨T, A, hA_bud, hA_mcsp, hbrk.2.2.2.1, hbrk.2.2.2.2 (1 / 2) le_rfl⟩

#ddf_witness stopped_ebh_multi_docket_fdr_control :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (H : Fin 2 → Set (Measure Bool))
      (E : Fin 2 → ℕ → Bool → ℝ)
      (τ : Fin 2 → Bool → ℕ),
      (∀ i, IsCompositeEProcess (E i) ℱ (H i)) ∧
      (∀ i, IsBoundedStoppingTime ℱ (τ i)) ∧
      fdr H fairBoolMeasure
          (fun b => ebhRejectionSet (1 / 2) (fun i => E i (τ i b) b)) ≤ (1 / 2 : ℝ) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  obtain ⟨ℱ, H, E, τ, hE, hτ, _⟩ := stopped_ebh_perfect_dependence_tight
  have hctrl := stopped_ebh_multi_docket_fdr_control H (μ := fairBoolMeasure)
    (α := 1 / 2) (by norm_num) E hE τ hτ
  exact ⟨ℱ, H, E, τ, hE, hτ, hctrl.1.trans hctrl.2⟩

end OversightTransfersAndMaster

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Gaussian Differential Privacy Trade-Off and Oversight Walls"
  master := some ``wave7_gaussian_dp_and_computational_oversight_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7GaussianDPOversightTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7GDO."
  -- Standalone pure-math targets (`homogeneous_gdp_sqrt_vs_pure_dp_linear`, `mcsp_auditor_collapses_all_poly_circuit_prfs`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 7
}

end

end DDF.UnifiedReality.MindBioAndFormation.GaussianDPTradeoffAndOversightWalls
