/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
import DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds

/-!
# Shifted PAC-Bayes, Goodhart Collapse, Weighted Conformal Shift, and All-Order Rényi Reserve Mixtures

Within **systems theology**, this module formalizes
distribution-shifted PAC-Bayes and Catoni risk bounds, weighted conformal clinical coverage
under covariate shift, product-audit Le Cam testing floors, the All-Order Rényi Reserve Cap,
sharp Euler-Mascheroni harmonic deadline bounds, and reference-direction KL obstructions.

## For Mathematical & Formal-Methods Researchers

- **Shifted PAC-Bayes, Catoni Bounds, & Shifted Omniprediction:** Proves finite and i.i.d.
  change-of-measure inequalities, adaptive shifted square-root PAC-Bayes and Gibbs-Hoeffding
  risk bounds (`Learning.shifted_gibbs_hoeffding`, `Learning.catoni_reward_floor`),
  ordered pressure-cost walls, `tanh` mixture formation separation, and shifted `L^1`
  omniprediction (`empirical_shifted_omniprediction`, `shifted_l1_omniprediction`).
- **Weighted Conformal Clinical Shift & Product-Audit Floors:** Proves Barber-Candès weighted
  conformal TV-gap coverage bounds (`barberCandes_weightedConformal_tvGap`), exact
  covariate-shift weighted conformal coverage (`covariateShift_weightedConformal_exact_coverage`),
  the hospital half-variation counterexample, and tensorized product-audit testing floors
  (`Audit.affinity_tensor`, `Audit.product_audit_floor`).
- **All-Order Rényi Reserve Cap & Harmonic Deadline (Pillar 4):** Proves that any mixture
  retaining positive reserve weight `w` caps every finite and infinite Rényi divergence across
  all observed panels (`Reserve.reserved_panel_all_orders`, with exact disjoint-atom
  saturation `Reserve.disjoint_reserve_saturates`), pairs this with explicit rational
  Euler-Mascheroni harmonic deadline enclosures (`HarmonicThreshold.harmonic_cap_deadline`),
  and proves `OrderedKL.disclosure_kl_obstruction` showing that reference-independent entropy
  orderings fail under general laws. Certified with 6 pruned transfers and a monomorphic master.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Supplies the core analytical machinery of Pillar 4 of
  DDF's Metaphysical Silhouette and Finality Stack (the All-Order Rényi Reserve Cap and
  Harmonic Deadline) alongside clinical shift-robustness walls (Rules 6, 7, and 9): a world
  retaining a genuine lawful-order reserve imposes an exact, finite ceiling on evidential
  divergence across all Rényi orders, while real-world clinical and AI deployments degrade
  provably under distribution shift and Goodhart pressure whenever proxy optimization outruns
  calibrated coverage.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, honest accounting of
  distribution shift, vigilance over deployed safeguards, and humility before finite evidential
  horizons resonate with Genesis 1:26-28 and 2:15 (faithful stewardship of real systems),
  Psalm 8:4-6 (responsible creaturely care), Ezekiel 33:1-9 (watchman alertness against silent
  failure), and Matthew 25:14-30 (disciplined accounting under uncertainty).
- **Epistemic Boundary:** The kernel verifies exact probabilistic, conformal, Rényi-divergence,
  and harmonic inequalities; choosing appropriate reserve weights, clinical shift tolerances,
  and governance thresholds remains an empirical and ethical stewardship task.

## Attribution

Apache-2.0 adaptations from PaperLib, Probability/PacBayes/Basic and Catoni,
Statistics/DecisionTheory/ConformalEValueKnockoff/WeightedConformalGap,
and Statistics/Minimax/LowerBounds/LeCamMixture. The product integral proof
is adapted from TauCeti, MeasureTheory/Integral/Pi (Apache-2.0).
The harmonic estimates (formalization by @KoaOkano) and ordered likelihood comparisons adapt Open Math
Agents proofs oeis-a226187 and mo-171692 (Apache-2.0). The latter formalizes
MathOverflow question 171692 by prime, with credit to @connoranderson.
The reserve argument uses the finite power sums of mo-460574 (Apache-2.0).
-/

namespace DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift

noncomputable section

namespace Clinical

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      -- Peel off the zeroth coordinate: `Measure.pi μ` becomes a binary product measure.
      have hprodm : Measurable fun z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
          ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j) :=
        Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
      calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ x : ∀ i, α i, f 0 ((MeasurableEquiv.piFinSuccAbove α 0 x).1)
              * ∏ j, f ((0 : Fin (n + 1)).succAbove j)
                  ((MeasurableEquiv.piFinSuccAbove α 0 x).2 j) ∂Measure.pi μ :=
            lintegral_congr fun x => Fin.prod_univ_succAbove (fun i => f i (x i)) 0
        _ = ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
              ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
            ((measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv
              (fun z : α 0 × ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
                f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j))
              (MeasurableEquiv.piFinSuccAbove α 0)).symm
        _ = (∫⁻ y, f 0 y ∂μ 0)
              * ∫⁻ z, ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
                  ∂Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j) :=
            lintegral_prod_mul (hf 0).aemeasurable hprodm.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j, ∫⁻ y, f ((0 : Fin (n + 1)).succAbove j) y
              ∂μ ((0 : Fin (n + 1)).succAbove j) := by rw [ih fun j => hf _]
        _ = ∏ i, ∫⁻ y, f i y ∂μ i :=
            (Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0).symm

/-- Weighted empirical conformal quantile `Q_level(∑ wCalib_i δ_{s_i} + wTest δ_{+∞})` in
`EReal`. -/
def weightedConformalQuantile {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (level : ℝ) : EReal :=
  sInf {t : EReal |
    level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
      if t = ⊤ then wTest else 0}

/-- Definitional equality for `weightedConformalQuantile`. -/
theorem weightedConformalQuantile_def {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (level : ℝ) :
    weightedConformalQuantile wCalib wTest s level =
      sInf {t : EReal |
        level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
          if t = ⊤ then wTest else 0} := by rfl

private lemma weightedConformalMass_bot {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ ⊥, wCalib i) +
      (if (⊥ : EReal) = ⊤ then wTest else 0) = 0 := by
  have hemp : (Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ ⊥) = ∅ := by
    ext i; simp [EReal.coe_ne_bot]
  rw [hemp, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h bot_ne_top, add_zero]

private lemma weightedConformalMass_coe {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) (r : ℝ) :
    (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ (r : EReal), wCalib i) +
      (if (r : EReal) = ⊤ then wTest else 0) =
    ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s i ≤ r, wCalib i := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (EReal.coe_ne_top r), add_zero]
  simp only [EReal.coe_le_coe_iff]

/-- At any positive target level `0 < level`, `weightedConformalQuantile` is strictly above
`⊥`. -/
theorem weightedConformalQuantile_ne_bot {n : ℕ} (wCalib : Fin n → ℝ) (wTest : ℝ)
    (s : Fin n → ℝ) {level : ℝ} (hlevel : 0 < level) :
    weightedConformalQuantile wCalib wTest s level ≠ ⊥ := by
  rw [weightedConformalQuantile_def]
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
  · have hle : ⊤ ≤ sInf {t : EReal |
        level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
          if t = ⊤ then wTest else 0} := by
      refine le_sInf fun t ht ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at ht
      rw [hemp, Finset.filter_empty, Finset.sum_empty, zero_add] at ht
      by_cases htop : t = ⊤
      · exact htop ▸ le_rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop] at ht; linarith
    intro hbot
    rw [hbot, top_le_iff] at hle
    exact bot_ne_top hle
  · let m : ℝ := Finset.univ.inf' hne s
    have hm_le : (m : EReal) ≤ sInf {t : EReal |
        level ≤ (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (s i : EReal) ≤ t, wCalib i) +
          if t = ⊤ then wTest else 0} := by
      refine le_sInf fun t ht ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at ht
      induction t using EReal.rec with
      | bot =>
        rw [weightedConformalMass_bot] at ht; linarith
      | coe r =>
        rw [weightedConformalMass_coe] at ht
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        have hemp : (Finset.univ.filter fun i : Fin n ↦ s i ≤ r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          exact not_le_of_gt (lt_of_lt_of_le (not_le.mp hlt) (Finset.inf'_le s (Finset.mem_univ i)))
        rw [hemp, Finset.sum_empty] at ht
        linarith
      | top => exact le_top
    intro hbot
    rw [hbot, le_bot_iff] at hm_le
    exact EReal.coe_ne_bot m hm_le

/-- Finiteness criterion: for nonnegative calibration weights, `weightedConformalQuantile < ⊤`
if and only if `level ≤ ∑ i, wCalib i`. -/
theorem weightedConformalQuantile_lt_top_iff {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) (level : ℝ) :
    weightedConformalQuantile wCalib wTest s level < ⊤ ↔ level ≤ ∑ i, wCalib i := by
  rw [weightedConformalQuantile_def]
  constructor
  · intro hlt
    obtain ⟨t, ht, htt⟩ := sInf_lt_iff.mp hlt
    dsimp only [Set.mem_ofPred_eq] at ht
    induction t using EReal.rec with
    | bot =>
      rw [weightedConformalMass_bot] at ht
      exact ht.trans (Finset.sum_nonneg fun i _ ↦ hw i)
    | coe r =>
      rw [weightedConformalMass_coe] at ht
      exact ht.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ hw i)
    | top => exact (lt_irrefl ⊤ htt).elim
  · intro hle
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin n)) with hemp | hne
    · refine (sInf_le (a := ((0 : ℝ) : EReal)) ?_).trans_lt (EReal.coe_lt_top 0)
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_coe, hemp, Finset.filter_empty, Finset.sum_empty]
      simpa [hemp] using hle
    · let M : ℝ := Finset.univ.sup' hne s
      refine (sInf_le (a := (M : EReal)) ?_).trans_lt (EReal.coe_lt_top M)
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_coe,
        Finset.filter_eq_self.mpr fun i hi ↦ Finset.le_sup' s hi]
      exact hle

/-- Whenever `∑ i, wCalib i < level` (with `0 ≤ wCalib`), `weightedConformalQuantile` equals
`⊤`. -/
theorem weightedConformalQuantile_eq_top_of_gt {n : ℕ} {wCalib : Fin n → ℝ}
    {wTest : ℝ} {s : Fin n → ℝ} {level : ℝ} (hw : ∀ i, 0 ≤ wCalib i)
    (hgt : ∑ i, wCalib i < level) :
    weightedConformalQuantile wCalib wTest s level = ⊤ := by
  rw [← not_lt_top_iff, weightedConformalQuantile_lt_top_iff hw, not_le]
  exact hgt

/-- Weighted conformal prediction set `{y ∈ Yset | score x y ≤ q}`. -/
def conformalPredictionSet {X Y : Type} (Yset : Set Y) (score : X → Y → ℝ)
    (q : EReal) (x : X) : Set Y :=
  {y ∈ Yset | (score x y : EReal) ≤ q}

/-- Definitional equality for `conformalPredictionSet`. -/
theorem conformalPredictionSet_def {X Y : Type} (Yset : Set Y) (score : X → Y → ℝ)
    (q : EReal) (x : X) :
    conformalPredictionSet Yset score q x = {y ∈ Yset | (score x y : EReal) ≤ q} := by rfl

/-- Membership characterization for `conformalPredictionSet`. -/
@[simp]
theorem mem_conformalPredictionSet_iff {X Y : Type} {Yset : Set Y} {score : X → Y → ℝ}
    {q : EReal} {x : X} {y : Y} :
    y ∈ conformalPredictionSet Yset score q x ↔ y ∈ Yset ∧ (score x y : EReal) ≤ q := by
  rw [conformalPredictionSet_def]; rfl

/-- Joint distribution of `(n + 1)` nonconformity scores `S : Fin (n + 1) → Ω → ℝ`. -/
def jointScoreLaw {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) : Measure (Fin (n + 1) → ℝ) :=
  P.map fun ω j ↦ S j ω

/-- Joint distribution of scores with calibration index `i` swapped with test index
`Fin.last n`. -/
def swappedJointScoreLaw {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (i : Fin n) : Measure (Fin (n + 1) → ℝ) :=
  P.map fun ω j ↦ S (Equiv.swap i.castSucc (Fin.last n) j) ω

/-- Definitional equality for `jointScoreLaw`. -/
theorem jointScoreLaw_def {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) :
    jointScoreLaw P S = P.map fun ω j ↦ S j ω := by rfl

/-- Definitional equality for `swappedJointScoreLaw`. -/
theorem swappedJointScoreLaw_def {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (i : Fin n) :
    swappedJointScoreLaw P S i =
      P.map fun ω j ↦ S (Equiv.swap i.castSucc (Fin.last n) j) ω := by rfl

/-- Total-variation non-exchangeability penalty
`(1 / 2) * ∑ i : Fin n, wCalib i * tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i)`. -/
def weightedConformalTVPenalty {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
    wCalib i * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i)

/-- Definitional equality for `weightedConformalTVPenalty`. -/
theorem weightedConformalTVPenalty_def {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ) :
    weightedConformalTVPenalty P S wCalib =
      (1 / 2 : ℝ) * ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) := by rfl

/-- Pointwise evaluation of `weightedConformalTVPenalty`. -/
@[simp]
theorem weightedConformalTVPenalty_apply {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ) :
    weightedConformalTVPenalty P S wCalib =
      (1 / 2 : ℝ) * ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) := by rfl

/-- Nonnegativity of `weightedConformalTVPenalty` for nonnegative calibration weights. -/
theorem weightedConformalTVPenalty_nonneg {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) {wCalib : Fin n → ℝ} (hw : ∀ i, 0 ≤ wCalib i) :
    0 ≤ weightedConformalTVPenalty P S wCalib :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) tvDist_nonneg)

/-- Vanishing of `weightedConformalTVPenalty` under pairwise calibration-test swap invariance. -/
theorem weightedConformalTVPenalty_eq_zero_of_exchangeable {Ω : Type} [MeasurableSpace Ω]
    {n : ℕ} (P : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) (wCalib : Fin n → ℝ)
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    weightedConformalTVPenalty P S wCalib = 0 := by
  rw [weightedConformalTVPenalty_def, Finset.sum_eq_zero fun i _ ↦ by
    rw [hexch i, tvDist_self, mul_zero], mul_zero]

private lemma weightedConformalQuantile_lt_coe_iff {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) (level y : ℝ) :
    weightedConformalQuantile wCalib wTest s level < (y : EReal) ↔
      ∃ t : ℝ, t < y ∧ level ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s i ≤ t, wCalib i := by
  rw [weightedConformalQuantile_def, sInf_lt_iff]
  by_cases hpos : 0 < level
  · constructor
    · rintro ⟨t, ht, hty⟩
      dsimp only [Set.mem_ofPred_eq] at ht
      induction t using EReal.rec with
      | bot =>
        rw [weightedConformalMass_bot] at ht; linarith
      | coe r =>
        rw [weightedConformalMass_coe] at ht
        exact ⟨r, EReal.coe_lt_coe_iff.mp hty, ht⟩
      | top => exact absurd hty (not_lt_of_ge le_top)
    · rintro ⟨t, hty, ht⟩
      refine ⟨(t : EReal), ?_, EReal.coe_lt_coe_iff.mpr hty⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_coe]
      exact ht
  · have hle0 : level ≤ 0 := le_of_not_gt hpos
    constructor
    · intro _
      exact ⟨y - 1, by linarith, hle0.trans (Finset.sum_nonneg fun i _ ↦ hw i)⟩
    · intro _
      refine ⟨⊥, ?_, EReal.bot_lt_coe y⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedConformalMass_bot]
      exact hle0

private lemma weightedConformalQuantile_lt_iff_exists_subset {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest : ℝ) (s : Fin n → ℝ) (level y : ℝ) :
    weightedConformalQuantile wCalib wTest s level < (y : EReal) ↔
      level ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s i < y, wCalib i := by
  rw [weightedConformalQuantile_lt_coe_iff hw]
  constructor
  · rintro ⟨t, hty, ht⟩
    exact ht.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hty⟩)
      fun i _ _ ↦ hw i)
  · intro hle
    set A := Finset.univ.filter fun i : Fin n ↦ s i < y
    by_cases hne : A.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := A.exists_max_image s hne
      refine ⟨s i₀, (Finset.mem_filter.mp hi₀).2, hle.trans ?_⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax i hi⟩)
        fun i _ _ ↦ hw i
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hA0, Finset.sum_empty] at hle
      exact ⟨y - 1, by linarith, hle.trans (Finset.sum_nonneg fun i _ ↦ hw i)⟩

private lemma measurableSet_weightedConformal_bad {n : ℕ} {wCalib : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wCalib i) (wTest level : ℝ) :
    MeasurableSet {v : Fin (n + 1) → ℝ |
      weightedConformalQuantile wCalib wTest (v ∘ Fin.castSucc) level <
        (v (Fin.last n) : EReal)} := by
  have hEq : {v : Fin (n + 1) → ℝ |
      weightedConformalQuantile wCalib wTest (v ∘ Fin.castSucc) level <
        (v (Fin.last n) : EReal)} =
      {v : Fin (n + 1) → ℝ |
        level ≤ ∑ i : Fin n, if v i.castSucc < v (Fin.last n) then wCalib i else 0} :=
    Set.ext fun v ↦ by
      simp only [Set.mem_ofPred_eq, weightedConformalQuantile_lt_iff_exists_subset hw,
        Finset.sum_filter]
      rfl
  rw [hEq]
  refine measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ ↦ ?_)
  exact Measurable.ite
    (measurableSet_lt (measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last n)))
    measurable_const measurable_const

private lemma abs_measureReal_sub_le_half_tvDist {𝓧 : Type} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set 𝓧} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  have hcompl : μ.real sᶜ - ν.real sᶜ = -(μ.real s - ν.real s) := by
    rw [probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs]; ring
  have h1 : |μ.real s - ν.real s| ≤ MeasureTheory.tvDist (μ.restrict s) (ν.restrict s) := by
    obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.restrict s) (ν.restrict s)
    rw [hA.tvDist_eq]
    have hμA : (μ.restrict s).real A ≤ (ν.restrict s).real A := by
      have h1' : (μ.restrict s) A ≤ (ν.restrict s) A := by
        simpa only [Measure.restrict_apply_univ] using hA.le_on Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1'
    have hνAc : (ν.restrict s).real Aᶜ ≤ (μ.restrict s).real Aᶜ := by
      have h2' : (ν.restrict s) Aᶜ ≤ (μ.restrict s) Aᶜ := by
        simpa only [Measure.restrict_apply_univ] using hA.ge_on_compl Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h2'
    have hsumμ : (μ.restrict s).real A + (μ.restrict s).real Aᶜ = μ.real s := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    have hsumν : (ν.restrict s).real A + (ν.restrict s).real Aᶜ = ν.real s := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    rw [abs_le]; constructor <;> linarith
  have h2 : |μ.real sᶜ - ν.real sᶜ| ≤ MeasureTheory.tvDist (μ.restrict sᶜ) (ν.restrict sᶜ) := by
    obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.restrict sᶜ) (ν.restrict sᶜ)
    rw [hA.tvDist_eq]
    have hμA : (μ.restrict sᶜ).real A ≤ (ν.restrict sᶜ).real A := by
      have h1' : (μ.restrict sᶜ) A ≤ (ν.restrict sᶜ) A := by
        simpa only [Measure.restrict_apply_univ] using hA.le_on Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h1'
    have hνAc : (ν.restrict sᶜ).real Aᶜ ≤ (μ.restrict sᶜ).real Aᶜ := by
      have h2' : (ν.restrict sᶜ) Aᶜ ≤ (μ.restrict sᶜ) Aᶜ := by
        simpa only [Measure.restrict_apply_univ] using hA.ge_on_compl Set.univ
      exact ENNReal.toReal_mono (measure_ne_top _ _) h2'
    have hsumμ : (μ.restrict sᶜ).real A + (μ.restrict sᶜ).real Aᶜ = μ.real sᶜ := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    have hsumν : (ν.restrict sᶜ).real A + (ν.restrict sᶜ).real Aᶜ = ν.real sᶜ := by
      rw [← measureReal_union disjoint_compl_right hA.measurableSet.compl, Set.union_compl_self,
        Measure.real, Measure.restrict_apply_univ]; rfl
    rw [abs_le]; constructor <;> linarith
  rw [hcompl, abs_neg] at h2
  have hadd := MeasureTheory.tvDist_restrict_add_compl (μ := μ) (ν := ν) hs
  linarith

private lemma barberCandes_deterministic_strange_weight_le {n : ℕ}
    {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (v : Fin (n + 1) → ℝ) :
    let wFull : Fin (n + 1) → ℝ := Fin.snoc wCalib wTest
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦
      weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ v (Equiv.swap j (Fin.last n) i.castSucc)) (1 - α) < (v j : EReal)),
      wFull j ≤ α := by
  intro wFull
  set Sbad := Finset.univ.filter fun j : Fin (n + 1) ↦
    weightedConformalQuantile wCalib wTest
      (fun i : Fin n ↦ v (Equiv.swap j (Fin.last n) i.castSucc)) (1 - α) < (v j : EReal)
  by_cases hne : Sbad.Nonempty
  · obtain ⟨j₀, hj₀, hmin⟩ := Sbad.exists_min_image v hne
    have hbad : weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ v (Equiv.swap j₀ (Fin.last n) i.castSucc)) (1 - α) < (v j₀ : EReal) :=
      (Finset.mem_filter.mp hj₀).2
    rw [weightedConformalQuantile_lt_iff_exists_subset hw] at hbad
    set Igood := Finset.univ.filter fun i : Fin n ↦
      v (Equiv.swap j₀ (Fin.last n) i.castSucc) < v j₀
    have hle_good : ∑ i ∈ Igood, wCalib i ≤ ∑ k ∈ Sbadᶜ, wFull k := by
      have himg : ∑ i ∈ Igood, wCalib i ≤
          ∑ i ∈ Igood, wFull (Equiv.swap j₀ (Fin.last n) i.castSucc) :=
        Finset.sum_le_sum fun i _ ↦ by
          by_cases h : i.castSucc = j₀
          · rw [h, Equiv.swap_apply_left]; simpa [wFull] using hw_le i
          · rw [Equiv.swap_apply_of_ne_of_ne h (Fin.castSucc_ne_last i)]
            simp [wFull]
      refine himg.trans ?_
      have hmaps : ∀ i ∈ Igood, Equiv.swap j₀ (Fin.last n) i.castSucc ∈ Sbadᶜ := fun i hi ↦ by
        rw [Finset.mem_compl]
        intro hmem
        exact not_le_of_gt (Finset.mem_filter.mp hi).2 (hmin _ hmem)
      have hinj : Set.InjOn (fun i : Fin n ↦ Equiv.swap j₀ (Fin.last n) i.castSucc) Igood :=
        fun _ _ _ _ h ↦ Fin.castSucc_injective n ((Equiv.swap j₀ (Fin.last n)).injective h)
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps) fun k _ _ ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [wFull, Fin.snoc_last]
        cases n with
        | zero => simp at hsum; linarith
        | succ n' => exact (hw 0).trans (hw_le 0)
      · simpa [wFull] using hw i
    have htot : ∑ k ∈ Sbad, wFull k + ∑ k ∈ Sbadᶜ, wFull k = 1 := by
      rw [Finset.sum_add_sum_compl, Fin.sum_univ_castSucc]
      simpa [wFull] using hsum
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hα

private lemma weightedConformal_score_tvGap {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j)) :
    1 - α - weightedConformalTVPenalty P S wCalib ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  let Ebad : Set (Fin (n + 1) → ℝ) := {v | weightedConformalQuantile wCalib wTest
    (v ∘ Fin.castSucc) (1 - α) < (v (Fin.last n) : EReal)}
  have hEbad : MeasurableSet Ebad := measurableSet_weightedConformal_bad hw wTest (1 - α)
  have hS_pi : Measurable fun ω (j : Fin (n + 1)) ↦ S j ω := Measurable.of_eval hS
  have hP_joint : IsProbabilityMeasure (jointScoreLaw P S) :=
    (Measure.isProbabilityMeasure_map_iff hS_pi.aemeasurable).mpr inferInstance
  have hP_swap : ∀ i : Fin n, IsProbabilityMeasure (swappedJointScoreLaw P S i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun j ↦ hS (Equiv.swap i.castSucc (Fin.last n) j)).aemeasurable).mpr
      inferInstance
  let wFull : Fin (n + 1) → ℝ := Fin.snoc wCalib wTest
  have hbad_int : ∑ j : Fin (n + 1), wFull j *
      P.real {ω | weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ S (Equiv.swap j (Fin.last n) i.castSucc) ω) (1 - α) < (S j ω : EReal)} ≤
      α := by
    let F : Fin (n + 1) → Set Ω := fun j ↦ {ω | weightedConformalQuantile wCalib wTest
      (fun i : Fin n ↦ S (Equiv.swap j (Fin.last n) i.castSucc) ω) (1 - α) < (S j ω : EReal)}
    have hF_meas : ∀ j, MeasurableSet (F j) := fun j ↦ by
      have hpre : F j = (fun ω l ↦ S (Equiv.swap j (Fin.last n) l) ω) ⁻¹' Ebad :=
        Set.ext fun ω ↦ by simp [F, Ebad, Function.comp_def]
      rw [hpre]
      exact hEbad.preimage (Measurable.of_eval fun l ↦ hS _)
    have hsum_eq : ∑ j : Fin (n + 1), wFull j * P.real (F j) =
        ∫ ω, ∑ j : Fin (n + 1), (F j).indicator (fun _ ↦ wFull j) ω ∂P := by
      rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hF_meas j)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_indicator_const _ (hF_meas j), smul_eq_mul, mul_comm]
    rw [hsum_eq]
    calc ∫ ω, ∑ j : Fin (n + 1), (F j).indicator (fun _ ↦ wFull j) ω ∂P
        ≤ ∫ _ : Ω, α ∂P := by
          refine integral_mono
            (integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hF_meas j))
            (integrable_const α) fun ω ↦ ?_
          have hfilt : ∑ j : Fin (n + 1), (F j).indicator (fun _ ↦ wFull j) ω =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ω ∈ F j), wFull j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Set.indicator_apply]
          rw [hfilt]
          exact barberCandes_deterministic_strange_weight_le hα.1.le hw hw_le hsum (fun j ↦ S j ω)
      _ = α := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlaw_last : P.real {ω | weightedConformalQuantile wCalib wTest
      (fun i : Fin n ↦ S (Equiv.swap (Fin.last n) (Fin.last n) i.castSucc) ω) (1 - α) <
      (S (Fin.last n) ω : EReal)} = (jointScoreLaw P S).real Ebad := by
    have hpre : {ω | weightedConformalQuantile wCalib wTest
        (fun i : Fin n ↦ S (Equiv.swap (Fin.last n) (Fin.last n) i.castSucc) ω) (1 - α) <
        (S (Fin.last n) ω : EReal)} = (fun ω l ↦ S l ω) ⁻¹' Ebad :=
      Set.ext fun ω ↦ by simp [Ebad, Function.comp_def]
    rw [hpre, jointScoreLaw_def, Measure.real, Measure.real, Measure.map_apply hS_pi hEbad]
  have hlaw_swap : ∀ i : Fin n, P.real {ω | weightedConformalQuantile wCalib wTest
      (fun l : Fin n ↦ S (Equiv.swap i.castSucc (Fin.last n) l.castSucc) ω) (1 - α) <
      (S i.castSucc ω : EReal)} = (swappedJointScoreLaw P S i).real Ebad := fun i ↦ by
    have hpre : {ω | weightedConformalQuantile wCalib wTest
        (fun l : Fin n ↦ S (Equiv.swap i.castSucc (Fin.last n) l.castSucc) ω) (1 - α) <
        (S i.castSucc ω : EReal)} =
        (fun ω l ↦ S (Equiv.swap i.castSucc (Fin.last n) l) ω) ⁻¹' Ebad :=
      Set.ext fun ω ↦ by simp [Ebad, Function.comp_def]
    rw [hpre, swappedJointScoreLaw_def, Measure.real, Measure.real,
      Measure.map_apply (Measurable.of_eval fun l ↦ hS _) hEbad]
  rw [Fin.sum_univ_castSucc] at hbad_int
  simp only [wFull, Fin.snoc_castSucc, Fin.snoc_last, hlaw_last, hlaw_swap] at hbad_int
  have htv_sum : ∑ i : Fin n, wCalib i * (jointScoreLaw P S).real Ebad ≤
      (∑ i : Fin n, wCalib i * (swappedJointScoreLaw P S i).real Ebad) +
        weightedConformalTVPenalty P S wCalib := by
    rw [weightedConformalTVPenalty_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff := (abs_le.mp (abs_measureReal_sub_le_half_tvDist
      (jointScoreLaw P S) (swappedJointScoreLaw P S i) hEbad)).2
    have := mul_le_mul_of_nonneg_left hdiff (hw i)
    linarith
  have hbad_le : (jointScoreLaw P S).real Ebad ≤ α + weightedConformalTVPenalty P S wCalib := by
    have hmul1 : (jointScoreLaw P S).real Ebad =
        (∑ i : Fin n, wCalib i * (jointScoreLaw P S).real Ebad) +
          wTest * (jointScoreLaw P S).real Ebad := by
      rw [← Finset.sum_mul, ← add_mul, hsum, one_mul]
    linarith
  have hcov_compl : {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} =
      ((fun ω l ↦ S l ω) ⁻¹' Ebad)ᶜ := Set.ext fun ω ↦ by simp [Ebad, Function.comp_def]
  rw [hcov_compl, probReal_compl_eq_one_sub (hEbad.preimage hS_pi)]
  have hpre_eq : P.real ((fun ω l ↦ S l ω) ⁻¹' Ebad) = (jointScoreLaw P S).real Ebad := by
    rw [jointScoreLaw_def, Measure.real, Measure.real, Measure.map_apply hS_pi hEbad]
  linarith

/-- **Barber-Candès-Ramdas-Tibshirani Non-Exchangeable Weighted Conformal Coverage Gap** (2023):
For arbitrary score observations and calibration weights `wCalib i ≤ wTest` summing with `wTest`
to `1`, both the score-level and prediction-set-level coverage probabilities are at least
`1 - α - weightedConformalTVPenalty P S wCalib`. -/
theorem barberCandes_weightedConformal_tvGap {Ω X Y : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (Yset : Set Y) (score : X → Y → ℝ)
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    {wCalib : Fin n → ℝ} {wTest α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1)
    (hS : ∀ j, Measurable fun ω ↦ score (XObs j ω) (YObs j ω))
    (hYmem : ∀ ω, YObs (Fin.last n) ω ∈ Yset) :
    let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (XObs j ω) (YObs j ω)
    (1 - α - weightedConformalTVPenalty P S wCalib ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)}) ∧
    (1 - α - weightedConformalTVPenalty P S wCalib ≤
      P.real {ω | YObs (Fin.last n) ω ∈
        conformalPredictionSet Yset score
          (weightedConformalQuantile wCalib wTest
            (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
          (XObs (Fin.last n) ω)}) := by
  intro S
  have hscore := weightedConformal_score_tvGap (P := P) hα hw hw_le hsum hS
  refine ⟨hscore, ?_⟩
  have hset : {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} =
      {ω | YObs (Fin.last n) ω ∈
        conformalPredictionSet Yset score
          (weightedConformalQuantile wCalib wTest
            (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
          (XObs (Fin.last n) ω)} :=
    Set.ext fun ω ↦ by simp [S, mem_conformalPredictionSet_iff, hYmem ω]
  rwa [← hset]

/-- Under pairwise swap-exchangeability, the Barber-Candès-Ramdas-Tibshirani coverage gap
collapses to the exact `1 - α` finite-sample coverage guarantee. -/
theorem barberCandes_weightedConformal_exchangeable_collapse {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j))
    (hexch : ∀ i : Fin n, swappedJointScoreLaw P S i = jointScoreLaw P S) :
    weightedConformalTVPenalty P S wCalib = 0 ∧
    1 - α ≤ P.real {ω | (S (Fin.last n) ω : EReal) ≤
      weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have h0 := weightedConformalTVPenalty_eq_zero_of_exchangeable P S wCalib hexch
  have hgap := weightedConformal_score_tvGap (P := P) hα hw hw_le hsum hS
  rw [h0, sub_zero] at hgap
  exact ⟨h0, hgap⟩

private lemma tvDist_map_le {𝓧 𝓨 : Type} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : 𝓧 → 𝓨} (hf : Measurable f) :
    MeasureTheory.tvDist (μ.map f) (ν.map f) ≤ MeasureTheory.tvDist μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.map f) (ν.map f)
  rw [hA.tvDist_eq]
  have h1 : (ν.map f).real A - (μ.map f).real A = ν.real (f ⁻¹' A) - μ.real (f ⁻¹' A) := by
    simp [Measure.real, Measure.map_apply hf hA.measurableSet]
  have h2 : (μ.map f).real Aᶜ - (ν.map f).real Aᶜ = μ.real (f ⁻¹' A)ᶜ - ν.real (f ⁻¹' A)ᶜ := by
    simp [Measure.real, Measure.map_apply hf hA.measurableSet.compl, Set.preimage_compl]
  rw [h1, h2]
  have hle1 := abs_measureReal_sub_le_half_tvDist μ ν (hA.measurableSet.preimage hf)
  have hle2 := abs_measureReal_sub_le_half_tvDist μ ν (hA.measurableSet.preimage hf).compl
  rw [abs_le] at hle1 hle2
  linarith

private lemma tvDist_prod_right_le {𝓧 𝓨 : Type} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (μ : Measure 𝓧) [IsProbabilityMeasure μ]
    (ν₁ ν₂ : Measure 𝓨) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasureTheory.tvDist (μ.prod ν₁) (μ.prod ν₂) ≤ MeasureTheory.tvDist ν₁ ν₂ := by
  obtain ⟨A, hA⟩ := MeasureTheory.exists_isHahnDecomposition (μ.prod ν₁) (μ.prod ν₂)
  rw [hA.tvDist_eq]
  have hdiff : ∀ s : Set (𝓧 × 𝓨), MeasurableSet s →
      |(μ.prod ν₁).real s - (μ.prod ν₂).real s| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist ν₁ ν₂ := by
    intro s hs
    have hprod : ∀ ν : Measure 𝓨, [IsProbabilityMeasure ν] →
        (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := fun ν _ ↦ by
      rw [Measure.real, Measure.prod_apply hs]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
        ((measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable)]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rw [hprod ν₁, hprod ν₂, ← integral_sub]
    · calc |∫ x, (ν₁.real (Prod.mk x ⁻¹' s) - ν₂.real (Prod.mk x ⁻¹' s)) ∂μ|
          ≤ ∫ x, |ν₁.real (Prod.mk x ⁻¹' s) - ν₂.real (Prod.mk x ⁻¹' s)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : 𝓧, (1 / 2 : ℝ) * MeasureTheory.tvDist ν₁ ν₂ ∂μ := by
            refine integral_mono ?_ (integrable_const _) fun x ↦
              abs_measureReal_sub_le_half_tvDist ν₁ ν₂ (hs.preimage measurable_prodMk_left)
            exact Integrable.of_bound
              (continuous_abs.measurable.comp
                ((measurable_measure_prodMk_left hs).ennreal_toReal.sub
                  (measurable_measure_prodMk_left hs).ennreal_toReal)).aestronglyMeasurable
              2 (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                have h1 : 0 ≤ ν₁.real (Prod.mk x ⁻¹' s) := measureReal_nonneg
                have h2 : ν₁.real (Prod.mk x ⁻¹' s) ≤ 1 := measureReal_le_one
                have h3 : 0 ≤ ν₂.real (Prod.mk x ⁻¹' s) := measureReal_nonneg
                have h4 : ν₂.real (Prod.mk x ⁻¹' s) ≤ 1 := measureReal_le_one
                rw [abs_le]; constructor <;> linarith)
        _ = (1 / 2 : ℝ) * MeasureTheory.tvDist ν₁ ν₂ := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    · exact Integrable.of_bound
        (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    · exact Integrable.of_bound
        (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h1 := (abs_le.mp (hdiff A hA.measurableSet)).1
  have h2 := (abs_le.mp (hdiff Aᶜ hA.measurableSet.compl)).2
  linarith

private lemma tvDist_prod_swap_le {𝓧 : Type} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist (μ.prod ν) (ν.prod μ) ≤ 2 * MeasureTheory.tvDist μ ν := by
  have h1 : MeasureTheory.tvDist (μ.prod ν) (μ.prod μ) ≤ MeasureTheory.tvDist ν μ :=
    tvDist_prod_right_le μ ν μ
  have h2 : MeasureTheory.tvDist (μ.prod μ) (ν.prod μ) ≤ MeasureTheory.tvDist μ ν := by
    have hsw2 : MeasureTheory.tvDist (μ.prod μ) (ν.prod μ) ≤
        MeasureTheory.tvDist (μ.prod μ) (μ.prod ν) := by
      have : (μ.prod μ) = (μ.prod μ).map Prod.swap := Measure.prod_swap.symm
      have hν : (ν.prod μ) = (μ.prod ν).map Prod.swap := Measure.prod_swap.symm
      conv_lhs => rw [this, hν]
      exact tvDist_map_le (μ.prod μ) (μ.prod ν) measurable_swap
    exact hsw2.trans (tvDist_prod_right_le μ μ ν)
  have htri := tvDist_triangle (μ.prod ν) (μ.prod μ) (ν.prod μ)
  rw [tvDist_comm ν μ] at h1
  linarith

/-- Independent non-identical coverage lower bound using the full marginal variation norm
(MeasureTheory.tvDist, twice probability TV distance). -/
theorem barberCandes_weightedConformal_indep_marginal_tvGap {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {S : Fin (n + 1) → Ω → ℝ} {wCalib : Fin n → ℝ} {wTest α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ wCalib i) (hw_le : ∀ i, wCalib i ≤ wTest)
    (hsum : (∑ i, wCalib i) + wTest = 1) (hS : ∀ j, Measurable (S j))
    (hindep : iIndepFun S P) :
    1 - α - ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) ≤
      P.real {ω | (S (Fin.last n) ω : EReal) ≤
        weightedConformalQuantile wCalib wTest (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hgap := weightedConformal_score_tvGap (P := P) hα hw hw_le hsum hS
  have hpen : weightedConformalTVPenalty P S wCalib ≤
      ∑ i : Fin n,
        wCalib i * MeasureTheory.tvDist (P.map (S i.castSucc)) (P.map (S (Fin.last n))) := by
    rw [weightedConformalTVPenalty_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hPi : jointScoreLaw P S = Measure.pi fun j ↦ P.map (S j) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS j).aemeasurable).mp hindep
    have hPi_sw : swappedJointScoreLaw P S i =
        Measure.pi fun j ↦ P.map (S (Equiv.swap i.castSucc (Fin.last n) j)) := by
      have hind_sw : iIndepFun (fun j ↦ S (Equiv.swap i.castSucc (Fin.last n) j)) P :=
        hindep.precomp (Equiv.swap i.castSucc (Fin.last n)).injective
      exact (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS _).aemeasurable).mp hind_sw
    let rest := {j : Fin (n + 1) // j ≠ i.castSucc ∧ j ≠ Fin.last n}
    let μRest : Measure (rest → ℝ) := Measure.pi fun j : rest ↦ P.map (S j.1)
    let μi : Measure ℝ := P.map (S i.castSucc)
    let μl : Measure ℝ := P.map (S (Fin.last n))
    have : ∀ j : Fin (n + 1), IsProbabilityMeasure (P.map (S j)) := fun j ↦
      (Measure.isProbabilityMeasure_map_iff (hS j).aemeasurable).mpr inferInstance
    have hreasm : Measurable (fun p : (rest → ℝ) × (ℝ × ℝ) ↦ fun j : Fin (n + 1) ↦
        if h1 : j = i.castSucc then p.2.1
        else if h2 : j = Fin.last n then p.2.2
        else p.1 ⟨j, h1, h2⟩) :=
      Measurable.of_eval fun j ↦ by
        split_ifs
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
        · exact (measurable_pi_apply _).comp measurable_fst
    let f : (rest → ℝ) × (ℝ × ℝ) → (Fin (n + 1) → ℝ) := fun p j ↦
      if h1 : j = i.castSucc then p.2.1
      else if h2 : j = Fin.last n then p.2.2
      else p.1 ⟨j, h1, h2⟩
    have hmap1 : (μRest.prod (μi.prod μl)).map f = Measure.pi fun j ↦ P.map (S j) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hreasm (MeasurableSet.univ_pi hs)]
      have hpre : f ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun j : rest ↦ s j.1) ×ˢ (s i.castSucc ×ˢ s (Fin.last n)) := by
        ext ⟨r, a, b⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, f]
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, ?_, ?_⟩
          · have hj := h j.1
            split_ifs at hj with h1 h2
            · exact absurd h1 j.2.1
            · exact absurd h2 j.2.2
            · exact hj
          · simpa using h i.castSucc
          · have hl := h (Fin.last n)
            split_ifs at hl with h1 h2
            · exact absurd h1 (Fin.castSucc_ne_last i).symm
            · exact hl
            · exact absurd rfl h2
        · rintro ⟨hr, ha, hb⟩ j
          split_ifs with h1 h2
          · subst h1; exact ha
          · subst h2; exact hb
          · exact hr ⟨j, h1, h2⟩
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
      have hprod_split : ∏ j : Fin (n + 1), P.map (S j) (s j) =
          (∏ j : rest, P.map (S j.1) (s j.1)) * (μi (s i.castSucc) * μl (s (Fin.last n))) := by
        have hpart : (Finset.univ : Finset (Fin (n + 1))) =
            (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n) ∪
              {i.castSucc, Fin.last n} := by
          ext j; simp; tauto
        rw [hpart, Finset.prod_union, Finset.prod_pair (Fin.castSucc_ne_last i)]
        · congr 1
          exact Finset.prod_subtype
            (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n)
            (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun j ↦ P.map (S j) (s j))
        · rw [Finset.disjoint_right]
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
          exact hj
      exact hprod_split.symm
    have hmap2 : (μRest.prod (μl.prod μi)).map f =
        Measure.pi fun j ↦ P.map (S (Equiv.swap i.castSucc (Fin.last n) j)) := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hreasm (MeasurableSet.univ_pi hs)]
      have hpre : f ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun j : rest ↦ s j.1) ×ˢ (s i.castSucc ×ˢ s (Fin.last n)) := by
        ext ⟨r, a, b⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, f]
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, by simpa using h i.castSucc, ?_⟩
          · have hj := h j.1
            split_ifs at hj with h1 h2
            · exact absurd h1 j.2.1
            · exact absurd h2 j.2.2
            · exact hj
          · have hl := h (Fin.last n)
            split_ifs at hl with h1 h2
            · exact absurd h1 (Fin.castSucc_ne_last i).symm
            · exact hl
            · exact absurd rfl h2
        · rintro ⟨hr, ha, hb⟩ j
          split_ifs with h1 h2
          · subst h1; exact ha
          · subst h2; exact hb
          · exact hr ⟨j, h1, h2⟩
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
      have hpart : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n) ∪
            {i.castSucc, Fin.last n} := by ext j; simp; tauto
      rw [hpart, Finset.prod_union, Finset.prod_pair (Fin.castSucc_ne_last i)]
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hsub_eq : ∏ j ∈ Finset.univ.filter (fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n),
            P.map (S (Equiv.swap i.castSucc (Fin.last n) j)) (s j) =
            ∏ j ∈ Finset.univ.filter (fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n),
              P.map (S j) (s j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            rw [Equiv.swap_apply_of_ne_of_ne hj'.1 hj'.2]
        rw [hsub_eq]
        have hprod_rest : (∏ j : rest, P.map (S j.1) (s j.1)) =
            ∏ j ∈ Finset.univ.filter (fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n),
              P.map (S j) (s j) :=
          (Finset.prod_subtype (p := fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n)
            (Finset.univ.filter fun j ↦ j ≠ i.castSucc ∧ j ≠ Fin.last n)
            (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun j ↦ P.map (S j) (s j))).symm
        rw [← hprod_rest]
      · rw [Finset.disjoint_right]
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
        exact hj
    have htv_le : MeasureTheory.tvDist (jointScoreLaw P S) (swappedJointScoreLaw P S i) ≤
        2 * MeasureTheory.tvDist μi μl := by
      rw [hPi, hPi_sw, ← hmap1, ← hmap2]
      exact (tvDist_map_le _ _ hreasm).trans
        ((tvDist_prod_right_le μRest _ _).trans (tvDist_prod_swap_le μi μl))
    have := mul_le_mul_of_nonneg_left htv_le (hw i)
    linarith
  linarith

/-- **Likelihood-Ratio Covariate-Shift Exact Weighted Conformal Coverage**
(Tibshirani-Barber-Candès-Ramdas 2019):
If calibration points `Z_1, ..., Z_n ~ P₀` and test point `Z_{n+1} ~ w · P₀` are independent with
strictly positive measurable likelihood ratio `w : α → ℝ≥0` (`∫⁻ w ∂P₀ = 1`), then the
likelihood-ratio weighted conformal quantile achieves exact finite-sample coverage `≥ 1 - α₀`
for every `α₀ ∈ (0, 1)`. -/
theorem covariateShift_weightedConformal_exact_coverage {Ω α : Type} [MeasurableSpace Ω]
    [MeasurableSpace α] {n : ℕ} {Z : Fin (n + 1) → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {w : α → ℝ≥0} (hw : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_int : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ = 1)
    (hZ_meas : ∀ j : Fin (n + 1), Measurable (Z j))
    (hindep : iIndepFun Z P)
    (hcal : ∀ i : Fin n, P.map (Z i.castSucc) = P₀)
    (htest : P.map (Z (Fin.last n)) = P₀.withDensity (fun x ↦ (w x : ℝ≥0∞)))
    {V : α → ℝ} (hV : Measurable V) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α₀ ≤ P.real {ω | (V (Z (Fin.last n) ω) : EReal) ≤
      weightedConformalQuantile
        (fun i : Fin n ↦ (w (Z i.castSucc ω) : ℝ) / ∑ j : Fin (n + 1), (w (Z j ω) : ℝ))
        ((w (Z (Fin.last n) ω) : ℝ) / ∑ j : Fin (n + 1), (w (Z j ω) : ℝ))
        (fun i : Fin n ↦ V (Z i.castSucc ω)) (1 - α₀)} := by
  let μ₀ : Measure (Fin (n + 1) → α) := Measure.pi fun _ : Fin (n + 1) ↦ P₀
  have hPmap : P.map (fun ω j ↦ Z j ω) =
      μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hZ_meas j).aemeasurable).mp hindep]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hprod_eq : (∏ j : Fin (n + 1), P.map (Z j) (s j)) =
        (∏ i : Fin n, P₀ (s i.castSucc)) * ∫⁻ x in s (Fin.last n), (w x : ℝ≥0∞) ∂P₀ := by
      rw [Fin.prod_univ_castSucc, htest, withDensity_apply _ (hs (Fin.last n))]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hcal i]
    rw [hprod_eq]
    have hlhs : ∫⁻ z in Set.univ.pi s, (w (z (Fin.last n)) : ℝ≥0∞) ∂μ₀ =
        ∫⁻ z, (∏ i : Fin n, (s i.castSucc).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i.castSucc)) *
          (s (Fin.last n)).indicator (fun x ↦ (w x : ℝ≥0∞)) (z (Fin.last n)) ∂μ₀ := by
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Set.univ.pi s
      · have hzi : ∀ i, z i ∈ s i := Set.mem_univ_pi.mp hz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hzi (Fin.last n)),
          Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hzi i.castSucc) _, one_mul]
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_univ_pi, not_forall] at hz
        rcases hz with ⟨j, hj⟩
        refine Fin.lastCases ?_ (fun i hi ↦ ?_) j hj
        · intro hlast; rw [Set.indicator_of_notMem hlast, mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]
    rw [hlhs]
    have hpi_ind : ∫⁻ z, ∏ j : Fin (n + 1),
        (if j = Fin.last n then (s j).indicator (fun x ↦ (w x : ℝ≥0∞)) (z j)
         else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z j)) ∂μ₀ =
        ∏ j : Fin (n + 1), ∫⁻ x,
          (if j = Fin.last n then (s j).indicator (fun x ↦ (w x : ℝ≥0∞)) x
           else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂P₀ :=
      lintegral_fin_nat_prod_eq_prod (μ := fun _ : Fin (n + 1) ↦ P₀)
        (f := fun j x ↦ if j = Fin.last n then (s j).indicator (fun y ↦ (w y : ℝ≥0∞)) x
          else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
        fun j ↦ by
          by_cases hj : j = Fin.last n
          · simp only [hj, ↓reduceIte]
            exact hw.coe_nnreal_ennreal.indicator (hs (Fin.last n))
          · simp only [hj, ↓reduceIte]
            exact measurable_const.indicator (hs j)
    have hintegrand_eq : (fun z : Fin (n + 1) → α ↦
        (∏ i : Fin n, (s i.castSucc).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z i.castSucc)) *
          (s (Fin.last n)).indicator (fun x ↦ (w x : ℝ≥0∞)) (z (Fin.last n))) =
        fun z ↦ ∏ j : Fin (n + 1),
          (if j = Fin.last n then (s j).indicator (fun x ↦ (w x : ℝ≥0∞)) (z j)
           else (s j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z j)) := funext fun z ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [↓reduceIte, Fin.castSucc_ne_last]
    rw [hintegrand_eq, hpi_ind, Fin.prod_univ_castSucc]
    simp only [↓reduceIte, Fin.castSucc_ne_last, lintegral_indicator (hs (Fin.last n))]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator_one (hs i.castSucc)
  let Q : (Fin (n + 1) → α) → EReal := fun z ↦
    sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ |
      (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ V (z j) ≤ r, (w (z j) : ℝ)})
  have hQ_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → α),
      Q (z ∘ σ) = Q z := fun σ z ↦ by
    dsimp only [Q]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine exists_congr fun r ↦ and_congr_left fun _ ↦ ?_
    have hsum_w : ∑ j : Fin (n + 1), (w ((z ∘ σ) j) : ℝ) = ∑ j : Fin (n + 1), (w (z j) : ℝ) :=
      Equiv.sum_comp σ (fun j ↦ (w (z j) : ℝ))
    have hsf : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ V ((z ∘ σ) j) ≤ r),
        (w ((z ∘ σ) j) : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ V (z j) ≤ r), (w (z j) : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Equiv.sum_comp σ (fun j ↦ if V (z j) ≤ r then (w (z j) : ℝ) else 0)
    rw [hsum_w, hsf]
  have hQ_le_wQ : ∀ z : Fin (n + 1) → α,
      Q z ≤ weightedConformalQuantile
        (fun i : Fin n ↦ (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
        ((w (z (Fin.last n)) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
        (fun i : Fin n ↦ V (z i.castSucc)) (1 - α₀) := fun z ↦ by
    have hsum_pos : 0 < ∑ j : Fin (n + 1), (w (z j) : ℝ) :=
      Finset.sum_pos (fun j _ ↦ NNReal.coe_pos.mpr (hw_pos _)) Finset.univ_nonempty
    rw [weightedConformalQuantile_def]
    refine le_sInf fun t ht ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ht
    induction t using EReal.rec with
    | bot =>
      exfalso
      have hemp : (Finset.univ.filter fun i : Fin n ↦
          (V (z i.castSucc) : EReal) ≤ ⊥) = ∅ := by
        ext i; simp [EReal.coe_ne_bot]
      rw [hemp, Finset.sum_empty,
        ite_eq_right_iff.mpr fun h ↦ absurd h bot_ne_top, add_zero] at ht
      linarith [hα₀.2]
    | coe r =>
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (EReal.coe_ne_top r), add_zero] at ht
      have hr : 1 - α₀ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ V (z i.castSucc) ≤ r,
          (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ) := by
        simpa [EReal.coe_le_coe_iff] using ht
      refine sInf_le ⟨r, ?_, rfl⟩
      have hmul : (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) ≤
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ V (z i.castSucc) ≤ r, (w (z i.castSucc) : ℝ) :=
        (mul_le_mul_of_nonneg_right hr hsum_pos.le).trans_eq <| by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ hsum_pos.ne'
      refine hmul.trans ?_
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      have : (0 : ℝ) ≤ if V (z (Fin.last n)) ≤ r then (w (z (Fin.last n)) : ℝ) else 0 := by
        split_ifs <;> positivity
      linarith
    | top => exact le_top
  have hpt : ∀ z : Fin (n + 1) → α,
      ENNReal.ofReal (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) ≤
        ∑ j : Fin (n + 1), if (V (z j) : EReal) ≤ Q z then (w (z j) : ℝ≥0∞) else 0 := fun z ↦ by
    have hreal : (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) ≤
        ∑ j : Fin (n + 1), if (V (z j) : EReal) ≤ Q z then (w (z j) : ℝ) else 0 := by
      set supV : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V (z j))
      set infV : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V (z j))
      have hle_fin : Q z ≤ (supV : EReal) := by
        refine sInf_le ⟨supV, ?_, rfl⟩
        have hall : (Finset.univ.filter fun j : Fin (n + 1) ↦ V (z j) ≤ supV) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ ↦ Finset.le_sup' (fun l ↦ V (z l)) (Finset.mem_univ j)
        dsimp only [Set.mem_ofPred_eq]
        rw [hall]
        nlinarith [hα₀.1, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
          (NNReal.coe_nonneg (w (z j)))]
      have hge_fin : (infV : EReal) ≤ Q z := by
        refine le_sInf ?_
        rintro _ ⟨r, hr, rfl⟩
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        have hempty : (Finset.univ.filter fun j : Fin (n + 1) ↦ V (z j) ≤ r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          exact not_le_of_gt (lt_of_lt_of_le (lt_of_not_ge hlt)
            (Finset.inf'_le (fun l ↦ V (z l)) (Finset.mem_univ j)))
        dsimp only [Set.mem_ofPred_eq] at hr
        rw [hempty, Finset.sum_empty] at hr
        have hpos : 0 < (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ) :=
          mul_pos (by linarith [hα₀.2])
            (Finset.sum_pos (fun j _ ↦ NNReal.coe_pos.mpr (hw_pos _)) Finset.univ_nonempty)
        linarith
      set qR : ℝ := (Q z).toReal
      have hqR : (qR : EReal) = Q z :=
        EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_fin)
          (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge_fin)
      have hstrict_lt : ∃ ε : ℝ, 0 < ε ∧
          ∀ j : Fin (n + 1), V (z j) ≤ qR + ε → V (z j) ≤ qR := by
        set B := Finset.univ.filter fun j : Fin (n + 1) ↦ qR < V (z j)
        by_cases hB : B.Nonempty
        · obtain ⟨j₀, hj₀, hmin⟩ := B.exists_min_image (fun j ↦ V (z j)) hB
          refine ⟨(V (z j₀) - qR) / 2, by linarith [(Finset.mem_filter.mp hj₀).2], fun j hj ↦ ?_⟩
          by_contra hgt
          have hmem : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩
          linarith [hmin j hmem, (Finset.mem_filter.mp hj₀).2]
        · refine ⟨1, zero_lt_one, fun j _ ↦ ?_⟩
          by_contra hgt
          exact hB ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩⟩
      obtain ⟨ε, hε, hstep⟩ := hstrict_lt
      have hlt : Q z < ((qR + ε : ℝ) : EReal) := by
        rw [← hqR, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨_, ⟨r, hr, rfl⟩, hrr⟩ := sInf_lt_iff.mp hlt
      have hrle : r ≤ qR + ε := (EReal.coe_lt_coe_iff.mp hrr).le
      refine hr.trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; rw [← hqR, EReal.coe_le_coe_iff]; exact hstep j (h1.trans hrle)
      · exact NNReal.coe_nonneg _
      · exact le_rfl
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by linarith [hα₀.2]),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ NNReal.coe_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by split_ifs <;> positivity)] at hof
    simp only [ENNReal.ofReal_coe_nnreal, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero] at hof
    exact hof
  let Egood : Set (Fin (n + 1) → α) := {z | (V (z (Fin.last n)) : EReal) ≤
    weightedConformalQuantile
      (fun i : Fin n ↦ (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
      ((w (z (Fin.last n)) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ))
      (fun i : Fin n ↦ V (z i.castSucc)) (1 - α₀)}
  have hEgood_meas : MeasurableSet Egood := by
    have hcomp : Egoodᶜ = {z | (1 - α₀) ≤
        ∑ i : Fin n, if V (z i.castSucc) < V (z (Fin.last n)) then
          (w (z i.castSucc) : ℝ) / ∑ j : Fin (n + 1), (w (z j) : ℝ) else 0} := Set.ext fun z ↦ by
      simp only [Egood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [weightedConformalQuantile_lt_iff_exists_subset
        (fun i ↦ div_nonneg (NNReal.coe_nonneg _)
          (Finset.sum_nonneg fun j _ ↦ NNReal.coe_nonneg _)), Finset.sum_filter]
    rw [← compl_compl Egood, hcomp]
    refine MeasurableSet.compl (measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
        (measurableSet_lt (hV.comp (measurable_pi_apply i.castSucc))
          (hV.comp (measurable_pi_apply (Fin.last n))))
        ((hw.coe_nnreal_real.comp (measurable_pi_apply i.castSucc)).div
          (Finset.measurable_fun_sum _ fun j _ ↦ hw.coe_nnreal_real.comp (measurable_pi_apply j)))
        measurable_const))
  have hEQ_sub : ∀ z : Fin (n + 1) → α, ∀ j : Fin (n + 1),
      (V (z j) : EReal) ≤ Q z → (z ∘ Equiv.swap j (Fin.last n)) ∈ Egood := fun z j hj ↦ by
    have h1 : (V ((z ∘ Equiv.swap j (Fin.last n)) (Fin.last n)) : EReal) ≤
        Q (z ∘ Equiv.swap j (Fin.last n)) := by
      simpa [Function.comp_apply, hQ_perm] using hj
    exact h1.trans (hQ_le_wQ _)
  have hpt_good : ∀ z : Fin (n + 1) → α,
      ENNReal.ofReal (1 - α₀) * ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) ≤
        ∑ j : Fin (n + 1), Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞))
          (z ∘ Equiv.swap j (Fin.last n)) := fun z ↦
    (hpt z).trans <| Finset.sum_le_sum fun j _ ↦ by
      split_ifs with hj
      · rw [Set.indicator_of_mem (hEQ_sub z j hj)]; simp [Function.comp_apply]
      · exact zero_le
  have hμ₀_perm : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ₀.map (fun z : Fin (n + 1) → α ↦ z ∘ σ) = μ₀ := fun σ ↦ by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval (f := fun z : Fin (n + 1) → α ↦ z ∘ σ)
      fun j ↦ measurable_pi_apply (σ j)) (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : Fin (n + 1) → α ↦ z ∘ σ) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j ↦ s (σ.symm j) := Set.ext fun z ↦ by
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
      exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ by simpa using h (σ j)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp σ.symm (fun j ↦ P₀ (s j))
  have hlint_le := lintegral_mono (μ := μ₀) hpt_good
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum (f := fun j (z : Fin (n + 1) → α) ↦ (w (z j) : ℝ≥0∞)) _
      (fun j _ ↦ hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)),
    lintegral_finsetSum
      (f := fun j (z : Fin (n + 1) → α) ↦
        Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞)) (z ∘ Equiv.swap j (Fin.last n)))
      _ (fun j _ ↦
        ((hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))).indicator
          hEgood_meas).comp
          (Measurable.of_eval (f := fun z : Fin (n + 1) → α ↦ z ∘ Equiv.swap j (Fin.last n))
            fun l ↦ measurable_pi_apply _))] at hlint_le
  have hlhs_val : ∑ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = ((n + 1 : ℕ) : ℝ≥0∞) := by
    have heach : ∀ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = 1 := fun j ↦ by
      have hmap_j : μ₀.map (fun z : Fin (n + 1) → α ↦ z j) = P₀ :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ P₀) j).map_eq
      rw [← hw_int, ← hmap_j, lintegral_map hw.coe_nnreal_ennreal (measurable_pi_apply j)]
    simp [heach]
  have hrhs_val : ∑ j : Fin (n + 1),
      ∫⁻ z, Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞))
        (z ∘ Equiv.swap j (Fin.last n)) ∂μ₀ =
      ((n + 1 : ℕ) : ℝ≥0∞) * P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := by
    have heach : ∀ j : Fin (n + 1),
        ∫⁻ z, Egood.indicator (fun y ↦ (w (y (Fin.last n)) : ℝ≥0∞))
          (z ∘ Equiv.swap j (Fin.last n)) ∂μ₀ = P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := fun j ↦ by
      rw [← lintegral_map
        (f := Egood.indicator fun y : Fin (n + 1) → α ↦ (w (y (Fin.last n)) : ℝ≥0∞))
        (g := fun z : Fin (n + 1) → α ↦ z ∘ Equiv.swap j (Fin.last n))
        ((hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))).indicator hEgood_meas)
        (Measurable.of_eval (f := fun z : Fin (n + 1) → α ↦ z ∘ Equiv.swap j (Fin.last n))
          fun l ↦ measurable_pi_apply _),
        hμ₀_perm (Equiv.swap j (Fin.last n)), lintegral_indicator hEgood_meas,
        ← withDensity_apply _ hEgood_meas, ← hPmap,
        Measure.map_apply (Measurable.of_eval hZ_meas) hEgood_meas]
    simp [heach]
  rw [hlhs_val, hrhs_val] at hlint_le
  have hcov_enn : ENNReal.ofReal (1 - α₀) ≤ P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := by
    have hmul : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - α₀) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * P ((fun ω j ↦ Z j ω) ⁻¹' Egood) := by
      rwa [mul_comm] at hlint_le
    exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).mp hmul
  have htoReal := ENNReal.toReal_mono (measure_ne_top P _) hcov_enn
  rw [ENNReal.toReal_ofReal (by linarith [hα₀.2])] at htoReal
  exact htoReal


end Clinical

namespace HarmonicThreshold

open Filter Real
open scoped Topology

private theorem rationalBound (m : ℝ) (hm : 2 ≤ m) :
    let x := 1 / (2 * m)
    2 * (x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2)) <
      1 / (24 * (m - 1) ^ 2) - 1 / (24 * m ^ 2) := by
  dsimp only
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hquad : 0 < 4 * m ^ 2 - 1 := by nlinarith
  have hsquare : 1 - (1 / (2 * m)) ^ 2 = (4 * m ^ 2 - 1) / (4 * m ^ 2) := by
    field_simp [hm0.ne']
    ring
  have hl : 2 * ((1 / (2 * m)) ^ 3 / 3 + (1 / (2 * m)) ^ 5 / (1 - (1 / (2 * m)) ^ 2)) =
      (2 * m ^ 2 + 1) / (6 * m ^ 3 * (4 * m ^ 2 - 1)) := by
    rw [hsquare, div_div_eq_mul_div]
    generalize hD : 4 * m ^ 2 - 1 = denom
    have hdenom : denom ≠ 0 := hD ▸ hquad.ne'
    field_simp [hm0.ne', hdenom]
    rw [← hD]
    ring
  have hr : 1 / (24 * (m - 1) ^ 2) - 1 / (24 * m ^ 2) =
      (2 * m - 1) / (24 * m ^ 2 * (m - 1) ^ 2) := by
    field_simp [hm0.ne', hm1.ne']
    ring
  rw [hl, hr]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hlin₁ : 0 < 6 * m - 7 := by linarith
  have hlin₂ : 0 < 9 * m - 4 := by linarith
  have hp : 0 < 6 * m ^ 2 * (2 * m ^ 2 * (6 * m - 7) + (9 * m - 4)) := by positivity
  calc
    _ < (2 * m ^ 2 + 1) * (24 * m ^ 2 * (m - 1) ^ 2) +
        6 * m ^ 2 * (2 * m ^ 2 * (6 * m - 7) + (9 * m - 4)) := lt_add_of_pos_right _ hp
    _ = _ := by ring

private theorem logStep (m : ℝ) (hm : 2 ≤ m) :
    0 < log (m + 1 / 2) - log (m - 1 / 2) - 1 / m ∧
    log (m + 1 / 2) - log (m - 1 / 2) - 1 / m <
      1 / (24 * (m - 1) ^ 2) - 1 / (24 * m ^ 2) := by
  let x : ℝ := 1 / (2 * m)
  have hm0 : 0 < m := by linarith
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hratio : (1 + x) / (1 - x) = (m + 1 / 2) / (m - 1 / 2) := by
    have hmhalf : 0 < m - 1 / 2 := by linarith
    dsimp only [x]
    field_simp [hm0.ne', hmhalf.ne']
  have hlog : log ((1 + x) / (1 - x)) = log (m + 1 / 2) - log (m - 1 / 2) := by
    rw [hratio, log_div (by linarith : m + 1 / 2 ≠ 0) (by linarith : m - 1 / 2 ≠ 0)]
  have hx2 : 2 * x = 1 / m := by dsimp only [x]; ring
  have hlow := sum_range_le_log_div hx0.le hx1 2
  have hupp := log_div_le_sum_range_add hx0.le hx1 2
  norm_num [Finset.sum_range_succ] at hlow hupp
  rw [hlog] at hlow hupp
  have hpos : 0 < x ^ 3 / 3 := by positivity
  have hrat := rationalBound m hm
  change 2 * (x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2)) < _ at hrat
  constructor <;> linarith

private theorem shiftedHarmonicLimit :
    Tendsto (fun k : ℕ => (harmonic k : ℝ) - log ((k : ℝ) + 1 / 2)) atTop
      (𝓝 eulerMascheroniConstant) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_harmonic_sub_log_add_one
    tendsto_harmonic_sub_log ?_ ?_
  · filter_upwards with k
    have h : log ((k : ℝ) + 1 / 2) ≤ log ((k : ℝ) + 1) :=
      log_le_log (by positivity) (by linarith)
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have h : log (k : ℝ) ≤ log ((k : ℝ) + 1 / 2) :=
      log_le_log (by exact_mod_cast hk) (by linarith)
    linarith

/-- The error in the half-integer approximation to the harmonic numbers. -/
theorem estimate (k : ℕ) (hk : 0 < k) :
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant < (harmonic k : ℝ) ∧
    (harmonic k : ℝ) <
      log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * (k : ℝ) ^ 2) := by
  let d (j : ℕ) : ℝ := (harmonic (j + 1) : ℝ) - log ((j : ℝ) + 1 + 1 / 2)
  let e (j : ℕ) : ℝ := d j - 1 / (24 * ((j : ℝ) + 1) ^ 2)
  have hd : Tendsto d atTop (𝓝 eulerMascheroniConstant) := by
    simpa [d, Function.comp_def] using shiftedHarmonicLimit.comp (tendsto_add_atTop_nat 1)
  have hcast : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hinv := (tendsto_inv_atTop_zero.comp hcast).pow 2
  have hrem : Tendsto (fun j : ℕ => 1 / (24 * ((j : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_inv_rev, inv_pow, mul_comm] using
      (tendsto_const_nhds (x := (24 : ℝ)⁻¹)).mul hinv
  have he : Tendsto e atTop (𝓝 eulerMascheroniConstant) := by simpa [e] using hd.sub hrem
  have hsteps (j : ℕ) : d (j + 1) < d j ∧ e j < e (j + 1) := by
    have hh := logStep ((j : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hsub : (j : ℝ) + 2 - 1 / 2 = (j : ℝ) + 1 + 1 / 2 := by ring
    have hden : (j : ℝ) + 2 - 1 = (j : ℝ) + 1 := by ring
    rw [hsub, hden] at hh
    dsimp only [e, d]
    rw [harmonic_succ (j + 1)]
    push_cast
    have hplus : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [hplus]
    simp only [inv_eq_one_div]
    constructor <;> linarith only [hh.1, hh.2]
  have hda : Antitone d := antitone_nat_of_succ_le fun j => (hsteps j).1.le
  have hem : Monotone e := monotone_nat_of_le_succ fun j => (hsteps j).2.le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hl := lt_of_le_of_lt (hda.le_of_tendsto hd (j + 1)) (hsteps j).1
  have hu := lt_of_lt_of_le (hsteps j).2 (hem.ge_of_tendsto he (j + 1))
  dsimp only [d] at hl
  dsimp only [e, d] at hu
  push_cast
  constructor <;> linarith

end HarmonicThreshold


namespace HarmonicThreshold

open Real

/-- The least positive index crossing a real level lies at or just below the rounded exponential. -/
theorem crossingBounds (t : ℝ) (ht : eulerMascheroniConstant < t) :
    let x := exp (t - eulerMascheroniConstant)
    let m := ⌊x + 1 / 2⌋₊
    let k := sInf {j : ℕ | 0 < j ∧ t < (harmonic j : ℝ)}
    0 < k ∧ m - 1 ≤ k ∧ k ≤ m := by
  let x := exp (t - eulerMascheroniConstant)
  let m := ⌊x + 1 / 2⌋₊
  let S := {j : ℕ | 0 < j ∧ t < (harmonic j : ℝ)}
  let k := sInf S
  have hx : 1 < x := by
    change 1 < exp (t - eulerMascheroniConstant)
    rw [← exp_zero, exp_lt_exp]
    linarith
  have hle : (m : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hlt : x + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    simp [hm0] at hlt
    linarith
  have hlog : t - eulerMascheroniConstant < log ((m : ℝ) + 1 / 2) :=
    (lt_log_iff_exp_lt (by positivity)).mpr (by change x < _; linarith)
  have hmem : m ∈ S := ⟨hm, by linarith [(estimate m hm).1]⟩
  have hk : k ∈ S := Nat.sInf_mem ⟨m, hmem⟩
  refine ⟨hk.1, ?_, Nat.sInf_le hmem⟩
  change m - 1 ≤ k
  by_contra! h
  have hindex : k + 1 + 1 ≤ m := by omega
  have hindexR : (k : ℝ) + 1 + 1 ≤ (m : ℝ) := by exact_mod_cast hindex
  have hu : (k : ℝ) + 1 < x := by linarith
  have hlog' := log_lt_log (show 0 < (k : ℝ) + 1 by positivity) hu
  change log ((k : ℝ) + 1) < log (exp (t - eulerMascheroniConstant)) at hlog'
  rw [log_exp] at hlog'
  have hh := eulerMascheroniSeq_lt_eulerMascheroniConstant k
  unfold eulerMascheroniSeq at hh
  have hcross : t < (harmonic k : ℝ) := hk.2
  linarith

end HarmonicThreshold

namespace OrderedKL

noncomputable def kl {n} (P Q : Fin n → ℝ) : ℝ := ∑ i, P i * Real.log (P i / Q i)

def Dist {n} (P : Fin n → ℝ) : Prop := (∀ i, 0 < P i) ∧ (∑ i, P i) = 1 ∧ Antitone P

def Majorizes {n} (P Q : Fin n → ℝ) : Prop :=
  (∑ i, P i) = (∑ i, Q i) ∧ ∀ k : ℕ,
    (∑ i : Fin n, if i.val < k then Q i else 0) ≤ ∑ i : Fin n, if i.val < k then P i else 0

lemma kl_nonneg {n : ℕ} (P Q : Fin n → ℝ) (hP : Dist P) (hQ : Dist Q) : 0 ≤ kl P Q := by
  have hterm (i : Fin n) : P i - Q i ≤ P i * Real.log (P i/Q i) := by
    have hp := hP.1 i
    have hq := hQ.1 i
    have hg := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hg
    rw [Real.log_div hp.ne' hq.ne']
    have hm := mul_le_mul_of_nonneg_right hg hp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hm
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  simpa [Finset.sum_sub_distrib,hP.2.1,hQ.2.1,kl] using h

lemma kl_chain {n : ℕ} (P Q R : Fin n → ℝ) (hP : Dist P) (hQ : Dist Q) (hR : Dist R) :
    kl P R - kl P Q - kl Q R = ∑ i, (P i-Q i)*Real.log (Q i/R i) := by
  simp only [kl,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hP.1 i).ne' (hR.1 i).ne',Real.log_div (hP.1 i).ne' (hQ.1 i).ne',
    Real.log_div (hQ.1 i).ne' (hR.1 i).ne']
  ring



open Finset

lemma weighted_mono {n : ℕ} (P Q w : Fin n → ℝ) (hm : Majorizes P Q) (hw : Antitone w) :
    (∑ i, Q i*w i) ≤ ∑ i,P i*w i := by
  let ext (f : Fin n → ℝ) (i : ℕ) := if h : i < n then f ⟨i,h⟩ else 0
  have bridge (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
      (∑ i : Fin n, if i.val < k then f i else 0) = ∑ i ∈ range k, ext f i := by
    rw [sum_fin_eq_sum_range]
    calc
      _ = ∑ i ∈ range n, if i ∈ range k then ext f i else 0 := by
        apply sum_congr rfl
        intro i hi
        simp [ext,mem_range.mp hi]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [mem_filter,mem_range]
        omega
  have pref (k : ℕ) (hk : k ≤ n) : (∑ i ∈ range k,ext Q i) ≤ ∑ i ∈ range k,ext P i := by
    rw [← bridge Q k hk,← bridge P k hk]
    exact hm.2 k
  have tot : (∑ i ∈ range n,ext P i) = ∑ i ∈ range n,ext Q i := by
    simpa only [sum_fin_eq_sum_range,ext] using hm.1
  have calcSum (f : Fin n → ℝ) : (∑ i, f i*w i) =
      ext w (n-1) * (∑ i ∈ range n,ext f i) -
      ∑ i ∈ range (n-1), (ext w (i+1)-ext w i)*(∑ j ∈ range (i+1),ext f j) := by
    have hb := Finset.sum_range_by_parts (ext w) (ext f) n
    simp only [smul_eq_mul] at hb
    rw [← hb]
    rw [sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    simp [ext,mem_range.mp hi,mul_comm]
  rw [calcSum Q,calcSum P,tot]
  apply sub_le_sub_left
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hs : i+1 < n := by omega
  have hd : ext w (i+1)-ext w i ≤ 0 := by
    simpa [ext,hs,show i<n by omega] using (sub_nonpos.mpr (hw (show (⟨i,by omega⟩ : Fin n) ≤ ⟨i+1,hs⟩ by exact Nat.le_succ i)))
  exact mul_le_mul_of_nonpos_left (pref (i+1) hs.le) hd



lemma joint_failure : ∃ P Q R : Fin 3 → ℝ, Dist P ∧ Dist Q ∧ Dist R ∧
    Majorizes P Q ∧ Majorizes Q R ∧ kl P R < kl P Q ∧ kl R P < kl Q P := by
  let P : Fin 3 → ℝ := ![3/5,1/5,1/5]
  let Q : Fin 3 → ℝ := ![2/5,2/5,1/5]
  let R : Fin 3 → ℝ := ![2/5,3/10,3/10]
  refine ⟨P,Q,R,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨?_,by norm_num [P,Fin.sum_univ_succ],?_⟩
    · intro i;fin_cases i <;> norm_num [P]
    · intro i j h;fin_cases i <;> fin_cases j <;> norm_num [P] at *
  · refine ⟨?_,by norm_num [Q,Fin.sum_univ_succ],?_⟩
    · intro i;fin_cases i <;> norm_num [Q]
    · intro i j h;fin_cases i <;> fin_cases j <;> norm_num [Q] at *

  · refine ⟨?_,by norm_num [R,Fin.sum_univ_succ],?_⟩
    · intro i;fin_cases i <;> norm_num [R]
    · intro i j h;fin_cases i <;> fin_cases j <;> norm_num [R] at *
  · refine ⟨by norm_num [P,Q,Fin.sum_univ_succ],fun k => ?_⟩
    by_cases h : k≤3
    · interval_cases k <;> norm_num [P,Q,Fin.sum_univ_succ]
    · have h' (i : Fin 3) : i.val<k := by omega
      simp only [ite_eq_left (h' _)];norm_num [P,Q,Fin.sum_univ_succ]
  · refine ⟨by norm_num [R,Q,Fin.sum_univ_succ],fun k => ?_⟩
    by_cases h : k≤3
    · interval_cases k <;> norm_num [R,Q,Fin.sum_univ_succ]
    · have h' (i : Fin 3) : i.val<k := by omega
      simp only [ite_eq_left (h' _)];norm_num [R,Q,Fin.sum_univ_succ]
  · have h := Real.log_lt_log (by norm_num) (by norm_num : (2/3:ℝ)^2 < 1/2)
    rw [Real.log_pow] at h
    norm_num [kl,P,Q,R,Fin.sum_univ_succ] at h ⊢
    linarith
  · have h := Real.log_lt_log (by norm_num) (by norm_num : (3/2:ℝ)^3 < (2:ℝ)^2)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num [kl,P,Q,R,Fin.sum_univ_succ] at h ⊢
    linarith




lemma comparisons {n} (P Q R : Fin n → ℝ) (hP : Dist P) (hQ : Dist Q) (hR : Dist R)
    (hpq : Majorizes P Q) (hqr : Majorizes Q R) :
    (Antitone (fun i => Q i/R i) → kl P Q ≤ kl P R) ∧
    (Antitone (fun i => P i/Q i) → kl Q P ≤ kl R P) := by
  constructor
  · intro h
    have ht : Antitone (fun i => Real.log (Q i/R i)) := fun i j hij =>
      Real.log_le_log (div_pos (hQ.1 j) (hR.1 j)) (h hij)
    have hw := weighted_mono P Q _ hpq ht
    have he := kl_chain P Q R hP hQ hR
    simp only [sub_mul,Finset.sum_sub_distrib] at he
    linarith [kl_nonneg Q R hQ hR]
  · intro h
    have ht : Antitone (fun i => Real.log (P i/Q i)) := fun i j hij =>
      Real.log_le_log (div_pos (hP.1 j) (hQ.1 j)) (h hij)
    have hw := weighted_mono Q R _ hqr ht
    have he := kl_chain R Q P hR hQ hP
    have hlog i : Real.log (Q i / P i) = -Real.log (P i/Q i) := by
      rw [Real.log_div (hQ.1 i).ne' (hP.1 i).ne',Real.log_div (hP.1 i).ne' (hQ.1 i).ne']
      ring
    simp only [hlog,sub_mul,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at he
    linarith [kl_nonneg R Q hR hQ]

lemma binary_ratio (P Q : Fin 2 → ℝ) (hQ : Dist Q) (h : Majorizes P Q) :
    Antitone (fun i => P i / Q i) := by
  have h0 := h.2 1
  simp at h0
  have hsum := h.1
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at hsum
  have h1 : P 1 ≤ Q 1 := by linarith
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · have hi : i=0 := by omega
    have hj : j=1 := by omega
    subst i
    subst j
    exact ((div_le_one (hQ.1 1)).mpr h1).trans ((one_le_div (hQ.1 0)).mpr h0)
  · exact le_rfl

end OrderedKL

open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
open DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds
open DDF.Interop.StochasticMartingaleEpistemics (Experiment)
open scoped BigOperators NNReal

namespace HarmonicThreshold
open Real

theorem gamma_decimal_enclosure :
    5772 / 10000 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 5773 / 10000 := by
  have e := estimate 128 (by decide)
  have arg : (128 : ℝ) + 1 / 2 = 2 ^ 7 * (257 / 256) := by norm_num
  rw [Nat.cast_ofNat, arg, log_mul (by norm_num) (by norm_num), log_pow] at e
  have lo := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 257)
  rw [show (256 / 257 : ℝ) = (257 / 256)⁻¹ by norm_num, log_inv] at lo
  have hi := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 257 / 256)
  norm_num [harmonic, Finset.sum_range_succ] at e
  constructor <;> linarith only [e.1, e.2, lo, hi, log_two_gt_d9, log_two_lt_d9]

theorem harmonic_log_bounds (n : ℕ) (hn : 0 < n) :
    log n + eulerMascheroniConstant < (harmonic n : ℝ) ∧
    (harmonic n : ℝ) < log n + eulerMascheroniConstant + 1 / (2 * n) := by
  have en := estimate n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x : ℝ := 1 / (4 * n + 1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hu := log_div_le_sum_range_add hx hx1 0
  norm_num at hu
  have ident : (1 + x) / (1 - x) = ((n : ℝ) + 1/2) / n := by
    dsimp [x]
    field_simp
    ring
  rw [ident, log_div (by positivity) hn'.ne'] at hu
  have bound : 2 * (x / (1 - x ^ 2)) + 1 / (24 * (n : ℝ)^2) < 1 / (2 * n) := by
    have den : 1 - x^2 = (8*(n : ℝ)*(2*n+1))/(4*n+1)^2 := by
      dsimp [x]; field_simp; ring
    rw [den]
    dsimp [x]
    field_simp
    nlinarith
  exact ⟨by linarith [log_lt_log hn' (show (n : ℝ) < n + 1/2 by linarith)], by linarith⟩

def firstCrossing (t : ℝ) := sInf {j : ℕ | 0 < j ∧ t < (harmonic j : ℝ)}

theorem harmonic_cap_deadline (t : ℝ) :
    let N := firstCrossing t
    0 < N ∧ t < (harmonic N : ℝ) ∧ exp (-(harmonic N : ℝ)) < exp (-t) ∧
      N ≤ ⌈exp (t - 5772 / 10000)⌉₊ := by
  let m := ⌈exp (t - 5772 / 10000)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (exp_pos _)
  have hx := Nat.le_ceil (exp (t - 5772 / 10000))
  have hlog := log_le_log (exp_pos _) hx
  rw [log_exp] at hlog
  change t - 5772 / 10000 ≤ log (m : ℝ) at hlog
  have member : m ∈ {j : ℕ | 0 < j ∧ t < (harmonic j : ℝ)} :=
    ⟨hm, by linarith [(harmonic_log_bounds m hm).1, gamma_decimal_enclosure.1]⟩
  obtain ⟨pos, cross⟩ := Nat.sInf_mem ⟨m, member⟩
  exact ⟨pos, cross, exp_lt_exp.mpr (neg_lt_neg cross), Nat.sInf_le member⟩

theorem harmonic_crossing_example : firstCrossing (2 : ℝ) = 4 := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {j : ℕ | 0 < j ∧ 2 < (harmonic j : ℝ)})
      (show 0 < 4 ∧ (2 : ℝ) < harmonic 4 by norm_num [harmonic, Finset.sum_range_succ])
  · have hx := (harmonic_cap_deadline 2).2.1
    by_contra! h
    generalize firstCrossing 2 = k at hx h
    interval_cases k <;> norm_num [harmonic, Finset.sum_range_succ] at hx


private theorem rational_crossing_exists (t : ℚ) : ∃ j : ℕ, 0 < j ∧ t < harmonic j := by
  obtain ⟨pos, h, -, -⟩ := harmonic_cap_deadline (t : ℝ)
  exact ⟨firstCrossing (t : ℝ), pos, by exact_mod_cast h⟩

/-- Rational comparison at each index gives an executable least-crossing search. -/
def rationalCrossing (t : ℚ) : ℕ := Nat.find (rational_crossing_exists t)

theorem rational_harmonic_deadline (t : ℚ) :
    0 < rationalCrossing t ∧
    t < harmonic (rationalCrossing t) ∧
    (∀ j, 0 < j → j < rationalCrossing t → harmonic j ≤ t) ∧
      rationalCrossing t ≤ ⌈exp ((t:ℝ) - 5772/10000)⌉₊ := by
  obtain ⟨j,hj,hit⟩ := rational_crossing_exists t
  have mem := Nat.sInf_mem (s := {i : ℕ | 0 < i ∧ (t:ℝ) < (harmonic i:ℝ)})
    ⟨j, hj, by exact_mod_cast hit⟩
  have eq : rationalCrossing t ≤ firstCrossing t :=
    Nat.find_min' _ ⟨mem.1, (Rat.cast_lt (K := ℝ)).mp mem.2⟩
  have spec := Nat.find_spec (rational_crossing_exists t)
  refine ⟨spec.1, spec.2, ?_, eq.trans (harmonic_cap_deadline t).2.2.2⟩
  intro i hi small
  exact le_of_not_gt fun h => Nat.find_min (rational_crossing_exists t) small ⟨hi,h⟩

#guard rationalCrossing 2 == 4

end HarmonicThreshold

/-- One hidden layer, with an affine readout and an explicit neuron count. -/
structure TanhNet (width : ℕ) where
  bias : ℝ
  output : Fin width → ℝ
  input₁ : Fin width → ℝ
  input₂ : Fin width → ℝ
  offset : Fin width → ℝ

def TanhNet.eval {k} (net : TanhNet k) (x : ℝ × ℝ) : ℝ :=
  net.bias + ∑ j, net.output j * Real.tanh (net.input₁ j * x.1 + net.input₂ j * x.2 + net.offset j)

def formationNeuron (training mismatch : ℝ) : TanhNet 1 :=
  ⟨training, fun _ => mismatch / Real.tanh 1, fun _ => 1/2, fun _ => -1/2, fun _ => 0⟩

def f_staged := (formationNeuron (1/16) (6/16)).eval
def f_premature := (formationNeuron (1/16) (22/16)).eval

def mixtureLoss (f : ℝ × ℝ → ℝ) (q : ℝ) := (1-q)*|f (1,1)| + q*|f (1,-1)|

theorem neuron_endpoints (a d : ℝ) :
    (formationNeuron a d).eval (1,1) = a ∧ (formationNeuron a d).eval (1,-1) = a+d := by
  have pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)
  norm_num [formationNeuron, TanhNet.eval, div_mul_cancel₀ _ pos.ne']

theorem tanh_mixture_separation {k l : ℕ} (S : TanhNet k) (T : TanhNet l) {e : ℝ}
    (hs : ∀ x, |S.eval x - f_staged x| ≤ e)
    (hp : ∀ x, |T.eval x - f_premature x| ≤ e) :
    ∀ q : ℝ, 2*e < q → q ≤ 1 →
      mixtureLoss S.eval q + (q-2*e) ≤ mixtureLoss T.eval q ∧
      mixtureLoss S.eval q < mixtureLoss T.eval q := by
  intro q hq hq1
  have he := (abs_nonneg _).trans (hs (1,1))
  have q0 : 0 ≤ q := by linarith
  have A := neuron_endpoints (1/16) (6/16)
  have B := neuron_endpoints (1/16) (22/16)
  have approx (f g : ℝ × ℝ → ℝ) (h : ∀ x, |f x - g x| ≤ e) :
      mixtureLoss f q ≤ mixtureLoss g q + e := by
    have step (x) : |f x| ≤ |g x| + e := by linarith [abs_sub_abs_le_abs_sub (f x) (g x), h x]
    unfold mixtureLoss
    nlinarith only [mul_le_mul_of_nonneg_left (step (1,1)) (sub_nonneg.mpr hq1),
      mul_le_mul_of_nonneg_left (step (1,-1)) q0]
  have a := approx _ _ hs
  have b := approx f_premature T.eval (fun x => by rw [abs_sub_comm]; exact hp x)
  have gap : mixtureLoss f_premature q = mixtureLoss f_staged q + q := by
    simp only [mixtureLoss, f_staged, f_premature, A.1, A.2, B.1, B.2]
    norm_num
    ring
  constructor <;> linarith

structure CovariateWeights {X : Type} [Fintype X] (P : Experiment X) where
  weight : X → ℝ≥0
  normalized : ∑ x, P.mass x * weight x = 1

def shifted {X : Type} [Fintype X] (P : Experiment X) (w : CovariateWeights P) : Experiment X :=
  experimentOfTruth (fun x => P.mass x * w.weight x)
    (fun x => mul_nonneg (P.mass_nonneg x) (w.weight x).coe_nonneg) w.normalized (truth P)

def l1CalibErr {X : Type} [Fintype X] (P : Experiment X) (w : CovariateWeights P)
    (g : Finset X) (f : X → Score) :=
  ∑ v ∈ levels g f, |residual (shifted P w) f g v|

theorem shifted_l1_omniprediction {X I A : Type} [Fintype X] [DecidableEq I]
    (P : Experiment X) (w : CovariateWeights P) (f : X → Score) (g : Finset X) (k : X → I)
    (L : Loss A) (act : Score → A) (bayes : IsBayes L act) (b : I → Score → A)
    {M α : ℝ} (bounded : ∀ a, |L.slope a| ≤ M)
    (cal : ∑ i ∈ g.image k, l1CalibErr P w (fiber g k i) f ≤ α) :
    riskOn (shifted P w) L g (act ∘ f) - riskOn (shifted P w) L g (fun x => b (k x) (f x)) ≤
      2*M*α := by
  classical
  have hM := (abs_nonneg _).trans (bounded (act ⟨0, by norm_num⟩))
  rw [riskOn_partition _ L g k (act ∘ f), riskOn_partition _ L g k (fun x => b (k x) (f x)),
    ← Finset.sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left cal (by linarith : 0 ≤ 2*M))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let cell := fiber g k i
  have same := riskOn_congr (shifted P w) L cell (u := fun x => b (k x) (f x))
    (w := b i ∘ f) (fun x hx => by simp [(mem_fiber.mp hx).2])
  rw [same]
  have h := group_regret_le_of_slack (shifted P w) L f cell ((nearBayes_zero_iff ..).2 bayes) (b i)
  simp only [mul_zero, add_zero] at h
  apply h.trans
  rw [l1CalibErr, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_comm (2*M)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith [abs_sub (L.slope (act v)) (L.slope (b i v)), bounded (act v), bounded (b i v)]



/-- Expansion on observed atoms, including atoms whose shifted mass vanishes. -/
theorem shifted_l1_residual_formula {X : Type} [Fintype X] (P : Experiment X)
    (w : CovariateWeights P) (g : Finset X) (f : X → Score) :
    l1CalibErr P w g f = ∑ v ∈ levels g f,
      |∑ x ∈ fiber g f v, (P.mass x*(w.weight x:ℝ))*(P.posterior x-v)| := by
  unfold l1CalibErr
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  unfold DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds.residual
  apply Finset.sum_congr rfl
  intro x _
  change (P.mass x*(w.weight x:ℝ))*((shifted P w).posterior x-v) = _
  by_cases h : P.mass x*(w.weight x:ℝ) = 0
  · simp [h]
  · have equal := experimentOfTruth_recovers (fun y => P.mass y*(w.weight y:ℝ))
        (fun y => mul_nonneg (P.mass_nonneg y) (w.weight y).coe_nonneg) w.normalized (truth P) h
    rw [show (shifted P w).posterior x = P.posterior x from congrArg Subtype.val equal]

/-- With sample weights normalized to sum to one, the certificate can be computed
from labeled records directly. Both the forecaster and the comparator can be
chosen after seeing this sample for the empirical regret statement. -/
theorem empirical_shifted_omniprediction {n : ℕ} {I A : Type} [DecidableEq I]
    (a : Fin n → ℝ≥0) (norm : ∑ i, (a i:ℝ) = 1) (label : Fin n → Bool)
    (f : Fin n → Score) (k : Fin n → I) (L : Loss A) (act : Score → A)
    (bayes : IsBayes L act) (b : I → Score → A) {M α : ℝ} (slopes : ∀ d, |L.slope d| ≤ M)
    (cal : ∑ j ∈ Finset.univ.image k, ∑ v ∈ levels (fiber Finset.univ k j) f,
      |∑ i ∈ fiber (fiber Finset.univ k j) f v, (a i:ℝ)*((if label i then 1 else 0)-v)| ≤ α) :
    (∑ i, (a i:ℝ) * (if label i then L.onTrue (act (f i)) else L.onFalse (act (f i)))) -
      (∑ i, (a i:ℝ) * (if label i then L.onTrue (b (k i) (f i)) else L.onFalse (b (k i) (f i)))) ≤
      2*M*α := by
  let y (i : Fin n) : Score := if label i then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  let P := experimentOfTruth (fun i => (a i:ℝ)) (fun i => (a i).coe_nonneg) norm y
  let w : CovariateWeights P := ⟨fun _ => 1, by simpa [P, experimentOfTruth] using norm⟩
  have mu i : P.mass i = a i := rfl
  have recov i (h : (a i:ℝ) ≠ 0) : P.posterior i = (y i:ℝ) := congrArg Subtype.val
    (experimentOfTruth_recovers _ (fun i => (a i).coe_nonneg) norm y h)
  have measured g : l1CalibErr P w g f =
      ∑ v ∈ levels g f, |∑ i ∈ fiber g f v, (a i:ℝ)*((if label i then 1 else 0)-v)| := by
    rw [shifted_l1_residual_formula]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [mu, w, NNReal.coe_one, mul_one]
    by_cases h : (a i:ℝ) = 0
    · simp [h]
    · rw [recov i h]; cases hlabel : label i <;> simp [y,hlabel]
  have bound := shifted_l1_omniprediction P w f Finset.univ k L act bayes b slopes
    (by simpa only [measured] using cal)
  have eval (d : Fin n → A) : riskOn (shifted P w) L Finset.univ d =
      ∑ i, (a i:ℝ)*(if label i then L.onTrue (d i) else L.onFalse (d i)) := by
    apply Finset.sum_congr rfl
    intro i _
    have mass : (shifted P w).mass i = (a i:ℝ) := by simp [shifted,w,experimentOfTruth,P]
    rw [mass]
    by_cases h : (a i:ℝ) = 0
    · simp [h]
    · have hm : P.mass i*(w.weight i:ℝ) ≠ 0 := by simpa [w,mu] using h
      have e := experimentOfTruth_recovers _ (fun j => mul_nonneg (P.mass_nonneg j) (w.weight j).coe_nonneg)
        w.normalized (truth P) hm
      have e' : (shifted P w).posterior i = P.posterior i := congrArg Subtype.val e
      rw [e',recov i h]
      cases hl : label i <;> simp [y,hl,Loss.atProb,Loss.slope]
  simpa only [eval, Function.comp_apply] using bound

namespace Audit

def productLaw {X : Type} [Fintype X] (p : X → ℝ) (n : ℕ) (z : Fin n → X) :=
  ∏ i, p (z i)

def affinity {X : Type} [Fintype X] (p q : X → ℝ) := ∑ x, Real.sqrt (p x * q x)

private theorem sum_product {X : Type} [Fintype X] (p : X → ℝ) (n : ℕ) :
    ∑ z, productLaw p n z = (∑ x, p x)^n := by
  classical
  simpa [productLaw] using (Finset.sum_pow' Finset.univ p n).symm

private theorem tensor_law {X : Type} [Fintype X] {p : X → ℝ} (hp : IsLaw p) (n : ℕ) :
    IsLaw (productLaw p n) :=
  ⟨fun _ => Finset.prod_nonneg fun i _ => hp.1 _, by simp [sum_product, hp.2]⟩

theorem affinity_tensor {X : Type} [Fintype X] {p q : X → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (n : ℕ) : affinity (productLaw p n) (productLaw q n) = affinity p q ^ n := by
  classical
  unfold affinity
  rw [← sum_product]
  apply Finset.sum_congr rfl
  intro z _
  unfold productLaw
  rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ => mul_nonneg (hp.1 _) (hq.1 _))]

private theorem variation_affinity {X : Type} [Fintype X] {p q : X → ℝ}
    (hp : IsLaw p) (hq : IsLaw q) :
    (∑ x, |p x - q x|) ≤ 2 * Real.sqrt (1 - affinity p q ^ 2) := by
  let a x := Real.sqrt (p x)
  let b x := Real.sqrt (q x)
  have a2 (x) : a x ^ 2 = p x := Real.sq_sqrt (hp.1 _)
  have b2 (x) : b x ^ 2 = q x := Real.sq_sqrt (hq.1 _)
  have ab : ∑ x, a x * b x = affinity p q := by simp only [affinity, a, b, Real.sqrt_mul (hp.1 _)]
  have terms (x) : |a x - b x| * (a x + b x) = |p x - q x| := by
    rw [← abs_of_nonneg (show 0 ≤ a x + b x from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← abs_mul, ← a2, ← b2, sq_sub_sq, mul_comm]
  have sumSq (s : ℝ) : (∑ x, (a x+s*b x)^2) = 1 + (2*s)*affinity p q + s^2 := by
    simp_rw [show ∀ x, (a x+s*b x)^2 = p x + (2*s)*(a x*b x) + s^2*q x by
      intro x; rw [← a2, ← b2]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp.2, hq.2, ab, mul_one]
  have A := sumSq (-1)
  have B := sumSq 1
  simp only [neg_one_mul, ← sub_eq_add_neg] at A
  simp only [one_mul] at B
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |a x-b x|) (fun x => a x+b x)
  simp only [terms, sq_abs, A, B] at cs
  have hs : (∑ x, |p x-q x|)^2 ≤ 4 * (1 - affinity p q^2) := by nlinarith only [cs]
  have pos : 0 ≤ 1 - affinity p q^2 := by nlinarith [sq_nonneg (∑ x, |p x-q x|)]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun x _ => abs_nonneg (p x-q x)) (by positivity)).mp
  nlinarith [Real.sq_sqrt pos]

/-- A randomized transcript decision includes sequential readers with early stopping up to horizon n. -/
theorem product_audit_floor {X : Type} [Fintype X] {p q : X → ℝ}
    (hp : IsLaw p) (hq : IsLaw q) (n : ℕ) (test : (Fin n → X) → Set.Icc (0 : ℝ) 1) :
    let I := ∑ z, productLaw p n z * (test z : ℝ)
    let II := ∑ z, productLaw q n z * (1 - (test z : ℝ))
    let floor := 1 - Real.sqrt (1 - affinity p q ^ (2*n))
    floor ≤ I + II ∧ floor/2 ≤ max I II := by
  let P := productLaw p n
  let Q := productLaw q n
  have hP := tensor_law hp n
  have hQ := tensor_law hq n
  have tv := variation_affinity hP hQ
  rw [affinity_tensor hp hq, ← pow_mul, Nat.mul_comm n 2] at tv
  have point (z) : P z + Q z - |P z-Q z| ≤
      2*(P z*(test z : ℝ) + Q z*(1-(test z : ℝ))) := by
    rcases le_total (P z) (Q z) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (test z).property.2)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (test z).property.1]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun z _ => point z)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    show ∑ z, P z = 1 from hP.2, show ∑ z, Q z = 1 from hQ.2] at total
  change _ ≤ (∑ z, P z * _) + (∑ z, Q z * _) ∧ _
  change (∑ z, |P z-Q z|) ≤ _ at tv
  have h : 1 - Real.sqrt (1 - affinity p q ^ (2*n)) ≤
      (∑ z, P z*(test z : ℝ)) + ∑ z, Q z*(1-(test z : ℝ)) := by linarith
  refine ⟨h, ?_⟩
  change _ / 2 ≤ max (∑ z, P z*(test z : ℝ)) (∑ z, Q z*(1-(test z : ℝ)))
  linarith [le_max_left (∑ z, P z*(test z : ℝ)) (∑ z, Q z*(1-(test z : ℝ))),
    le_max_right (∑ z, P z*(test z : ℝ)) (∑ z, Q z*(1-(test z : ℝ)))]

end Audit

namespace Reserve

open MeasureTheory DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness

/-- Expectation under the numerator law makes zero-mass atoms contribute zero at every order. -/
def momentAt {X : Type} [Fintype X] (p q : X → ℝ) (s : ℝ) :=
  ∑ x, p x * (p x / q x) ^ s

def divergence {X : Type} [Fintype X] (p q : X → ℝ) (a : ℝ) :=
  if a = 1 then kl p q else Real.log (momentAt p q (a-1)) / (a-1)

theorem dominated_orders {X : Type} [Fintype X] [Nonempty X] {p q : X → ℝ}
    (hp : IsLaw p) {w : ℝ} (hw : 0 < w) (dom : ∀ x, w*p x ≤ q x) :
    (∀ a : ℝ, 0 < a → divergence p q a ≤ -Real.log w) ∧
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun x => p x / q x)) ≤ -Real.log w := by
  have bound (x) (h : 0 < p x) : 0 < p x/q x ∧ p x/q x ≤ w⁻¹ := by
    have hq := (mul_pos hw h).trans_le (dom x)
    refine ⟨div_pos h hq, (div_le_iff₀ hq).2 ?_⟩
    calc p x = w⁻¹ * (w*p x) := by field_simp
         _ ≤ w⁻¹ * q x := mul_le_mul_of_nonneg_left (dom x) (inv_nonneg.mpr hw.le)
  obtain ⟨x₀,h₀⟩ : ∃ x, 0 < p x := by
    by_contra! h
    have eq (x) := le_antisymm (h x) (hp.1 x)
    simpa [eq] using hp.2
  have pos (s : ℝ) : 0 < momentAt p q s := by
    apply Finset.sum_pos' (fun x _ => mul_nonneg (hp.1 x)
      (Real.rpow_nonneg (div_nonneg (hp.1 x) ((mul_nonneg hw.le (hp.1 x)).trans (dom x))) _))
    exact ⟨x₀, Finset.mem_univ _, mul_pos h₀ (Real.rpow_pos_of_pos (bound _ h₀).1 _)⟩
  have avg (c : ℝ) : (∑ x, p x*c) = c := by rw [← Finset.sum_mul, hp.2, one_mul]
  constructor
  · intro a ha
    unfold divergence
    split_ifs with h
    · unfold kl
      rw [← avg (-Real.log w)]
      apply Finset.sum_le_sum
      intro x _
      rcases (hp.1 x).eq_or_lt with hx|hx
      · simp [← hx]
      · exact mul_le_mul_of_nonneg_left (by simpa using Real.log_le_log (bound x hx).1 (bound x hx).2) hx.le
    · rcases lt_or_gt_of_ne h with below|above
      · have s : a-1 < 0 := by linarith
        have lo : w⁻¹ ^ (a-1) ≤ momentAt p q (a-1) := by
          rw [← avg (w⁻¹ ^ (a-1))]
          apply Finset.sum_le_sum
          intro x _
          rcases (hp.1 x).eq_or_lt with hx|hx
          · simp [← hx]
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (bound x hx).1 (bound x hx).2 s.le) hx.le
        have l := Real.log_le_log (Real.rpow_pos_of_pos (inv_pos.mpr hw) _) lo
        rw [Real.log_rpow (inv_pos.mpr hw), Real.log_inv] at l
        exact (div_le_iff_of_neg s).2 (by linarith)
      · have s : 0 < a-1 := by linarith
        have hi : momentAt p q (a-1) ≤ w⁻¹ ^ (a-1) := by
          rw [← avg (w⁻¹ ^ (a-1))]
          apply Finset.sum_le_sum
          intro x _
          rcases (hp.1 x).eq_or_lt with hx|hx
          · simp [← hx]
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (bound x hx).1.le (bound x hx).2 s.le) hx.le
        have l := Real.log_le_log (pos _) hi
        rw [Real.log_rpow (inv_pos.mpr hw), Real.log_inv] at l
        exact (div_le_iff₀ s).2 (by linarith)
  · have maxpos := (bound x₀ h₀).1.trans_le
          (Finset.le_sup' (fun x => p x/q x) (Finset.mem_univ x₀))
    rw [← Real.log_inv]
    apply Real.log_le_log maxpos
    apply Finset.sup'_le
    intro x _
    rcases (hp.1 x).eq_or_lt with hx|hx
    · simp [← hx, hw.le]
    · exact (bound x hx).2

def panelLaw {Ω X : Type} [MeasurableSpace Ω] (μ : Measure Ω) (obs : Ω → X) (x : X) :=
  μ.real (obs ⁻¹' {x})

theorem reserved_panel_all_orders {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (P R : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (w : unitInterval) (hw : 0 < (w : ℝ)) (obs : ℕ → Ω → X) (hm : ∀ n, Measurable (obs n))
    (n : ℕ) :
    let p := panelLaw P (obs n)
    let q := panelLaw (reservedForecast P R w) (obs n)
    (∀ a : ℝ, 0 < a → divergence p q a ≤ -Real.log w) ∧
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun x => p x/q x)) ≤ -Real.log w := by
  refine dominated_orders ?_ hw ?_
  · refine ⟨fun _ => measureReal_nonneg, ?_⟩
    unfold panelLaw
    rw [sum_measureReal_preimage_singleton _ (fun x _ => (hm n) (measurableSet_singleton x))]
    simp
  · intro x
    unfold panelLaw
    rw [reservedForecast_mass]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr w.property.2) measureReal_nonneg)

end Reserve

namespace Learning

open MeasureTheory ProbabilityTheory Real

theorem finite_change_of_measure {H : Type} [Fintype H] [Nonempty H] {p q : H → ℝ}
    (hp : IsLaw p) (pos : ∀ h, 0 < p h) (hq : IsLaw q) (s : H → ℝ) :
    payoff q s ≤ kl q p + log (partition p s 1) := by
  have dv := objective_eq_freeEnergy_sub_kl pos hq s zero_lt_one
  have hz : partition p s 0 = 1 := by simpa [partition, weight] using hp.2
  rw [objective, tilt_zero hp, hz, log_one, sub_zero, div_one, div_one] at dv
  linarith [kl_nonneg hq (tilt_isLaw pos s 1) (tilt_pos pos s 1)]

/-- Simultaneous change of measure for sample-dependent posteriors. The
one-observation exponential factors can also encode a nonlinear Catoni transform. -/
theorem iid_change_of_measure {H X : Type} [Fintype H] [Nonempty H] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : H → ℝ} (hp : IsLaw p) (pos : ∀ h, 0 < p h)
    (g : H → X → ℝ) (meas : ∀ h, Measurable (g h))
    (integr : ∀ h, Integrable (fun x => exp (g h x)) μ)
    (momentBound : ∀ h, (∫ x, exp (g h x) ∂μ) ≤ 1) (n : ℕ) {conf : ℝ} (hconf : 0 < conf) :
    ∃ E : Set (Fin n → X), MeasurableSet E ∧ 1-conf ≤ (Measure.pi fun _ => μ).real E ∧
      ∀ z ∈ E, ∀ q, IsLaw q →
        payoff q (fun h => ∑ i, g h (z i)) ≤ kl q p + log (1/conf) := by
  let F (h : H) (z : Fin n → X) := ∏ i, exp (g h (z i))
  let Z (z : Fin n → X) := ∑ h, p h * F h z
  let ν : Measure (Fin n → X) := Measure.pi fun _ => μ
  have hF h : Integrable (F h) ν := Integrable.fintype_prod (μ := fun _ : Fin n => μ)
    (f := fun _ x => exp (g h x)) (fun _ => integr h)
  have mF (h : H) : Measurable (F h) := by
    unfold F
    exact Finset.measurable_prod Finset.univ (fun i _ => (meas h).exp.comp (measurable_pi_apply i))
  have hm : Measurable Z := Finset.measurable_sum Finset.univ fun h _ => measurable_const.mul (mF h)
  have hi : Integrable Z ν := integrable_finsetSum _ fun h _ => (hF h).const_mul _
  have nn z : 0 ≤ Z z := Finset.sum_nonneg fun h _ => mul_nonneg (hp.1 h)
    (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
  have ex : (∫ z, Z z ∂ν) ≤ 1 := by
    unfold Z
    rw [integral_finsetSum _ (fun h _ => (hF h).const_mul _), ← hp.2]
    apply Finset.sum_le_sum
    intro h _
    rw [integral_const_mul]
    apply mul_le_of_le_one_right (hp.1 h)
    change (∫ z : Fin n → X, ∏ i, exp (g h (z i)) ∂Measure.pi fun _ => μ) ≤ 1
    rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun x => exp (g h x)), Fintype.card_fin]
    exact pow_le_one₀ (integral_nonneg fun x => (exp_pos _).le) (momentBound h)
  let E := {z | Z z ≤ 1/conf}
  have hE : MeasurableSet E := measurableSet_le hm measurable_const
  refine ⟨E, hE, ?_, ?_⟩
  · have mark := mul_meas_ge_le_integral_of_nonneg (μ := ν) (ae_of_all _ nn) hi (1/conf)
    have hsub : Eᶜ ⊆ {z | 1/conf ≤ Z z} := by
      intro z hz
      change ¬ Z z ≤ 1/conf at hz
      exact (lt_of_not_ge hz).le
    have small : ν.real Eᶜ ≤ conf := by
      apply (measureReal_mono hsub).trans
      have d := mark.trans ex
      rw [one_div, ← div_eq_inv_mul, div_le_one hconf] at d
      simpa only [one_div] using d
    rw [measureReal_compl hE, probReal_univ] at small
    change 1-conf ≤ ν.real E
    linarith
  · intro z hz q hq
    let s h := ∑ i, g h (z i)
    have eq : partition p s 1 = Z z := by simp [partition, weight, s, Z, F, Real.exp_sum]
    have hlog := log_le_log (partition_pos pos s 1)
        (show partition p s 1 ≤ 1/conf from eq ▸ hz)
    exact (finite_change_of_measure hp pos hq s).trans (add_le_add le_rfl hlog)

def empirical {H X : Type} {n : ℕ} (L : H → X → ℝ) (z : Fin n → X) (h : H) :=
  (∑ i, L h (z i)) / n

/-- Sampling uses the source law. Both empirical and population proxy values
carry the same bounded importance weights. The Gibbs pressure is free after sampling. -/
theorem shifted_gibbs_hoeffding {H X : Type} [Fintype H] [Nonempty H] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : H → ℝ} (hp : IsLaw p) (pos : ∀ h, 0 < p h)
    (w : X → ℝ≥0) (u : H → X → ℝ) (v : H → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : Measurable w) (hu : ∀ h, Measurable (u h))
    (weightBound : ∀ x, (w x : ℝ) ≤ B) (unit : ∀ h x, u h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {t conf : ℝ} (ht : 0 < t) (hconf : 0 < conf) :
    let L h x := (w x : ℝ)*u h x
    let U h := ∫ x, L h x ∂μ
    ∃ E : Set (Fin n → X), MeasurableSet E ∧ 1-conf ≤ (Measure.pi fun _ => μ).real E ∧
      ∀ z ∈ E, ∀ β : ℝ, let q := tilt p (empirical L z) β
        payoff q (empirical L z) - ((kl q p + log (1/conf))/(n*t) + t*B^2/8)
          - payoff q (fun h => |v h-U h|) ≤ payoff q v := by
  intro L U
  let c := t^2*B^2/8
  let g h x := t*(L h x-U h)-c
  have mL h : Measurable (L h) := hm.coe_nnreal_real.mul (hu h)
  have interval h x : L h x ∈ Set.Icc (0 : ℝ) B :=
    ⟨mul_nonneg (w x).coe_nonneg (unit h x).1,
      (mul_le_of_le_one_right (w x).coe_nonneg (unit h x).2).trans (weightBound x)⟩
  have subG h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (mL h).aemeasurable (ae_of_all _ (interval h))
  have fac h x : exp (g h x) = exp (-c)*exp (t*(L h x-U h)) := by
    rw [← exp_add]; congr 1; dsimp [g]; ring
  have int h : Integrable (fun x => exp (g h x)) μ := by
    simp_rw [fac]; exact ((subG h).integrable_exp_mul t).const_mul _
  have mom h : (∫ x, exp (g h x) ∂μ) ≤ 1 := by
    simp_rw [fac]
    rw [integral_const_mul]
    have m := (subG h).mgf_le t
    have eq : (((‖B - 0‖₊ / 2)^2 : ℝ≥0) : ℝ) * t^2 / 2 = c := by
      simp [Real.norm_eq_abs, abs_of_nonneg hB, c]; ring
    rw [eq] at m
    calc _ ≤ exp (-c)*exp c := mul_le_mul_of_nonneg_left m (exp_pos _).le
         _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  obtain ⟨E, mE, prob, good⟩ := iid_change_of_measure μ hp pos g
    (fun h => (measurable_const.mul ((mL h).sub_const _)).sub_const _) int mom n hconf
  refine ⟨E, mE, prob, ?_⟩
  intro z hz β q
  have hq : IsLaw q := tilt_isLaw pos _ _
  have nt : (0 : ℝ) < n*t := mul_pos (by exact_mod_cast hn) ht
  have sums h : (∑ i, g h (z i)) = (n*t)*(empirical L z h-U h) - n*c := by
    simp [g, empirical, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  have alg : payoff q (fun h => ∑ i, g h (z i)) =
      (n*t)*(payoff q (empirical L z)-payoff q U) - n*c := by
    simp_rw [sums]
    unfold payoff
    have nc : (n:ℝ)*c = ∑ h, q h*((n:ℝ)*c) := by rw [← Finset.sum_mul, hq.2, one_mul]
    conv_rhs => rw [mul_sub, Finset.mul_sum, Finset.mul_sum, nc, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have d := good z hz q hq
  rw [alg] at d
  have penalty : payoff q (empirical L z)-payoff q U - t*B^2/8 ≤ (kl q p + log (1/conf))/(n*t) := by
    apply (le_div_iff₀ nt).2
    dsimp [c] at d
    nlinarith only [d]
  have mis : payoff q U - payoff q v ≤ payoff q (fun h => |v h-U h|) := by
    unfold payoff
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro h _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_sub_comm (U h) (v h))) (hq.1 _)
  linarith

end Learning

namespace Learning
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

/-- A KL budget fixed before sampling licenses the optimized temperature.
Equality of the realized KL to that budget recovers the pointwise square root. -/
theorem budgeted_shifted_square_root {H X : Type} [Fintype H] [Nonempty H] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : H → ℝ} (hp : IsLaw p) (pos : ∀ h, 0 < p h)
    (w : X → ℝ≥0) (u : H → X → ℝ) (v : H → ℝ) {B : ℝ} (hB : 0 < B)
    (hm : Measurable w) (hu : ∀ h, Measurable (u h))
    (weightBound : ∀ x, (w x : ℝ) ≤ B) (unit : ∀ h x, u h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {conf K : ℝ} (hconf : 0 < conf) (budget : 0 < K + log (1/conf)) :
    let L h x := (w x : ℝ)*u h x
    let U h := ∫ x, L h x ∂μ
    ∃ E : Set (Fin n → X), MeasurableSet E ∧ 1-conf ≤ (Measure.pi fun _ => μ).real E ∧
      ∀ z ∈ E, ∀ β : ℝ, let q := tilt p (empirical L z) β
        kl q p ≤ K → payoff q (empirical L z) - sqrt ((K+log (1/conf))*B^2/(2*n))
          - payoff q (fun h => |v h-U h|) ≤ payoff q v := by
  intro L U
  let r := sqrt ((K+log (1/conf))*B^2/(2*n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  let t := 4*r/B^2
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨E,mE,prob,h⟩ := shifted_gibbs_hoeffding μ hp pos w u v hB.le hm hu weightBound unit n hn ht hconf
  refine ⟨E,mE,prob,?_⟩
  intro z hz β q hk
  have actual := h z hz β
  change payoff q (empirical L z) - ((kl q p+log (1/conf))/(n*t)+t*B^2/8) -
      payoff q (fun h => |v h-U h|) ≤ payoff q v at actual
  have hsq : r^2 = (K+log (1/conf))*B^2/(2*n) := Real.sq_sqrt (by positivity)
  have price : (K+log (1/conf))/(n*t) + t*B^2/8 = r := by
    dsimp [t]
    field_simp at hsq ⊢
    nlinarith only [hsq]
  have cmp := div_le_div_of_nonneg_right (add_le_add_right hk (log (1/conf))) (mul_pos hn' ht).le
  rw [add_comm (log (1/conf)) (kl q p), add_comm (log (1/conf)) K] at cmp
  change payoff q (empirical L z) - r - payoff q (fun h => |v h-U h|) ≤ payoff q v
  linarith only [cmp, actual, price]

def fair : Fin 2 → ℝ := fun _ => 1/2
def proxyBit : Fin 2 → ℝ := ![0,1]

/-- A single pressure path, with two possible true rewards, exhibits both
directions of proxy misalignment while its entropy cost has the same limit. -/
theorem gibbs_pressure_limits :
    let Q := tilt fair proxyBit
    Tendsto (fun b => kl (Q b) fair) atTop (𝓝 (log 2)) ∧
    Tendsto (fun b => payoff (Q b) (fun i => |proxyBit i-0|)) atTop (𝓝 1) ∧
    Tendsto (fun b => payoff (Q b) (fun i => |proxyBit i-1|)) atTop (𝓝 0) := by
  intro Q
  have eq₁ b : Q b 1 = 1/(1+exp (-b)) := by
    simp [Q, tilt, weight, partition, fair, proxyBit, Fin.sum_univ_two, exp_neg]
    field_simp
    ring
  have h₁ : Tendsto (fun b => Q b 1) atTop (𝓝 1) := by
    simp_rw [eq₁]
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
      (tendsto_const_nhds.add tendsto_exp_neg_atTop_nhds_zero) (by norm_num : (1:ℝ)+0 ≠ 0)
  have law b : Q b 0 + Q b 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (tilt_isLaw (w := fair) (by intro i; norm_num [fair]) proxyBit b).2
  have h₀ : Tendsto (fun b => Q b 0) atTop (𝓝 0) := by
    have eq b : Q b 0 = 1-Q b 1 := by linarith [law b]
    simp_rw [eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h₁
  have entropy b : kl (Q b) fair = Q b 0 * log (Q b 0) + Q b 1 * log (Q b 1) + log 2 := by
    have pos (i : Fin 2) : 0 < Q b i := tilt_pos (w := fair) (fun i => by norm_num [fair]) _ _ i
    simp only [kl, Fin.sum_univ_two, fair]
    rw [log_div (pos 0).ne' (by norm_num), log_div (pos 1).ne' (by norm_num), one_div, log_inv]
    nlinarith only [congrArg (· * log 2) (law b)]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [entropy]
    simpa using ((continuous_mul_log.continuousAt.tendsto.comp h₀).add
      (continuous_mul_log.continuousAt.tendsto.comp h₁)).add_const (log 2)
  · simpa [payoff, Fin.sum_univ_two, proxyBit] using h₁
  · simpa [payoff, Fin.sum_univ_two, proxyBit] using h₀

end Learning

namespace OrderedKL

/-- The same ordered pair `q ≻ p` permits either strict sign in both KL directions
when the positive reference law varies strictly above `q` in majorization order. -/
theorem both_reference_directions :
    ∃ p q r s : Fin 3 → ℝ, Dist p ∧ Dist q ∧ Dist r ∧ Dist s ∧ r ≠ q ∧ s ≠ q ∧
      Majorizes r q ∧ Majorizes s q ∧ Majorizes q p ∧
      kl r p < kl r q ∧ kl p r < kl q r ∧ kl q s < kl p s ∧ kl s q < kl s p := by
  let r : Fin 3 → ℝ := ![3/5, 1/5, 1/5]
  let q : Fin 3 → ℝ := ![2/5, 2/5, 1/5]
  let p : Fin 3 → ℝ := ![2/5, 3/10, 3/10]
  let s : Fin 3 → ℝ := ![1/2, 2/5, 1/10]
  refine ⟨p, q, r, s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by norm_num [p, Fin.sum_univ_succ], ?_⟩
    · intro i; fin_cases i <;> norm_num [p]
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [p] at *
  · refine ⟨?_, by norm_num [q, Fin.sum_univ_succ], ?_⟩
    · intro i; fin_cases i <;> norm_num [q]
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [q] at *
  · refine ⟨?_, by norm_num [r, Fin.sum_univ_succ], ?_⟩
    · intro i; fin_cases i <;> norm_num [r]
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [r] at *
  · refine ⟨?_, by norm_num [s, Fin.sum_univ_succ], ?_⟩
    · intro i; fin_cases i <;> norm_num [s]
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [s] at *
  · intro h; have h0 := congrFun h 0; norm_num [r, q] at h0
  · intro h; have h0 := congrFun h 0; norm_num [s, q] at h0
  · refine ⟨by norm_num [r, q, Fin.sum_univ_succ], fun k => ?_⟩
    by_cases h : k ≤ 3
    · interval_cases k <;> norm_num [r, q, Fin.sum_univ_succ]
    · have h' (i : Fin 3) : i.val < k := by omega
      simp only [ite_eq_left (h' _)]; norm_num [r, q, Fin.sum_univ_succ]
  · refine ⟨by norm_num [s, q, Fin.sum_univ_succ], fun k => ?_⟩
    by_cases h : k ≤ 3
    · interval_cases k <;> norm_num [s, q, Fin.sum_univ_succ]
    · have h' (i : Fin 3) : i.val < k := by omega
      simp only [ite_eq_left (h' _)]; norm_num [s, q, Fin.sum_univ_succ]
  · refine ⟨by norm_num [q, p, Fin.sum_univ_succ], fun k => ?_⟩
    by_cases h : k ≤ 3
    · interval_cases k <;> norm_num [q, p, Fin.sum_univ_succ]
    · have h' (i : Fin 3) : i.val < k := by omega
      simp only [ite_eq_left (h' _)]; norm_num [q, p, Fin.sum_univ_succ]
  · have h := Real.log_lt_log (by norm_num) (by norm_num : (2/3 : ℝ)^2 < 1/2)
    rw [Real.log_pow] at h
    norm_num [kl, r, q, p, Fin.sum_univ_succ] at h ⊢
    linarith
  · have h := Real.log_lt_log (by norm_num) (by norm_num : (3/2 : ℝ)^3 < (2 : ℝ)^2)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num [kl, r, q, p, Fin.sum_univ_succ] at h ⊢
    linarith
  · have h := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ)^2 < (9/4 : ℝ)^3)
    rw [Real.log_pow, Real.log_pow,
      show (9/4 : ℝ) = (3/4) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
    norm_num [kl, q, p, s, Fin.sum_univ_succ] at h ⊢
    linarith
  · have h := Real.log_lt_log (by norm_num) (by norm_num : (1/2 : ℝ) < (4/3 : ℝ)^4 * (1/3))
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num [kl, s, q, p, Fin.sum_univ_succ] at h ⊢
    linarith

end OrderedKL

namespace Learning
open MeasureTheory ProbabilityTheory Real

/-- Catoni's exponential transform for rewards in the unit interval.
An importance-weighted reward can be divided by its known range before use. -/
theorem catoni_reward_floor {H X : Type} [Fintype H] [Nonempty H] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : H → ℝ} (hp : IsLaw p) (pos : ∀ h, 0 < p h)
    (L : H → X → ℝ) (hm : ∀ h, Measurable (L h)) (unit : ∀ h x, L h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {t conf : ℝ} (ht : 0 < t) (hc : 0 < conf) :
    let U h := ∫ x, L h x ∂μ
    ∃ E : Set (Fin n → X), MeasurableSet E ∧ 1-conf ≤ (Measure.pi fun _ => μ).real E ∧
      ∀ z ∈ E, ∀ q, IsLaw q →
        (exp (t*payoff q (empirical L z) - (kl q p + log (1/conf))/n)-1)/(exp t-1) ≤ payoff q U := by
  intro U
  let k := exp t-1
  have hk : 0 < k := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  let D h := 1+k*U h
  have posD h : 0 < D h := by
    have : 0 ≤ U h := integral_nonneg fun x => (unit h x).1
    dsimp [D]; positivity
  let g h x := t*L h x-log (D h)
  have fac h x : exp (g h x) = exp (t*L h x)/D h := by
    dsimp [g]; rw [exp_sub, exp_log (posD h)]
  have chord h x : exp (t*L h x) ≤ 1+k*L h x := by
    let a := L h x
    have hh := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr (unit h x).2) (unit h x).1 (sub_add_cancel 1 a)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hh
    rw [mul_comm t]
    dsimp [k]
    linarith only [hh]
  have iL h : Integrable (L h) μ := Integrable.of_mem_Icc (0:ℝ) 1 (hm h).aemeasurable (ae_of_all _ (unit h))
  have iExp h : Integrable (fun x => exp (t*L h x)) μ :=
    Integrable.of_mem_Icc 0 (exp t) (measurable_const.mul (hm h)).exp.aemeasurable
      (ae_of_all _ fun x => ⟨(exp_pos _).le, exp_le_exp.mpr (mul_le_of_le_one_right ht.le (unit h x).2)⟩)
  have ie h : Integrable (fun x => exp (g h x)) μ := by
    simp_rw [fac]; exact (iExp h).div_const _
  have mom h : (∫ x, exp (g h x) ∂μ) ≤ 1 := by
    simp_rw [fac]; rw [integral_div, div_le_one (posD h)]
    have ub := integral_mono (iExp h) ((integrable_const (1:ℝ)).add ((iL h).const_mul k)) (chord h)
    simpa [D, U, integral_add (integrable_const (1:ℝ)) ((iL h).const_mul k), integral_const_mul] using ub
  obtain ⟨E,mE,prob,good⟩ := iid_change_of_measure μ hp pos g
    (fun h => (measurable_const.mul (hm h)).sub_const _) ie mom n hc
  refine ⟨E,mE,prob,?_⟩
  intro z hz q hq
  have d := good z hz q hq
  have alg : payoff q (fun h => ∑ i, g h (z i)) =
      n*(t*payoff q (empirical L z) - payoff q (fun h => log (D h))) := by
    unfold payoff
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    simp [g, empirical, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [alg] at d
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have avg := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (fun h _ => hq.1 h) hq.2 (p := D) (fun h _ => posD h)
  simp only [smul_eq_mul] at avg
  have den : (∑ h, q h*D h) = 1+k*payoff q U := by
    simp only [D, mul_add, mul_one, Finset.sum_add_distrib, hq.2, payoff, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [den] at avg
  have step : t*payoff q (empirical L z) - (kl q p+log (1/conf))/n ≤ log (1+k*payoff q U) := by
    have bound := (le_div_iff₀ hn').2 (by linarith only [d] :
      (t*payoff q (empirical L z) - payoff q (fun h => log (D h)))*n ≤ kl q p+log (1/conf))
    change payoff q (fun h => log (D h)) ≤ _ at avg
    linarith
  have uq : 0 ≤ payoff q U := Finset.sum_nonneg fun h _ =>
    mul_nonneg (hq.1 _) (integral_nonneg fun x => (unit h x).1)
  have out := exp_le_exp.mpr step
  rw [exp_log (by positivity)] at out
  apply (div_le_iff₀ hk).2
  linarith

end Learning

namespace OrderedKL

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge

def disclosure (p : Fin 3 → ℝ) (hp : Dist p) : SingleDisclosureThreeOutcomeModel where
  adequateDisclosure := true
  capacityHealed := true
  receptionProb := p 0
  refusalProb := p 1
  unresolvedProb := p 2
  rec_nonneg := (hp.1 _).le
  ref_nonneg := (hp.1 _).le
  unr_nonneg := (hp.1 _).le
  sum_eq_one := by simpa [Fin.sum_univ_three, add_assoc] using hp.2.1

def outcomes (m : SingleDisclosureThreeOutcomeModel) : Fin 3 → ℝ :=
  ![m.receptionProb, m.refusalProb, m.unresolvedProb]

private theorem outcomes_disclosure (p : Fin 3 → ℝ) (hp : Dist p) :
    outcomes (disclosure p hp) = p := by funext i; fin_cases i <;> rfl

theorem disclosure_kl_obstruction :
    ∃ a b r s : SingleDisclosureThreeOutcomeModel,
      a.adequateDisclosure = true ∧ a.capacityHealed = true ∧ Dist (outcomes a) ∧
      b.adequateDisclosure = true ∧ b.capacityHealed = true ∧ Dist (outcomes b) ∧
      r.adequateDisclosure = true ∧ r.capacityHealed = true ∧ Dist (outcomes r) ∧
      s.adequateDisclosure = true ∧ s.capacityHealed = true ∧ Dist (outcomes s) ∧
      r ≠ b ∧ s ≠ b ∧
      Majorizes (outcomes r) (outcomes b) ∧
      Majorizes (outcomes s) (outcomes b) ∧
      Majorizes (outcomes b) (outcomes a) ∧
      kl (outcomes r) (outcomes a) < kl (outcomes r) (outcomes b) ∧
      kl (outcomes a) (outcomes r) < kl (outcomes b) (outcomes r) ∧
      kl (outcomes b) (outcomes s) < kl (outcomes a) (outcomes s) ∧
      kl (outcomes s) (outcomes b) < kl (outcomes s) (outcomes a) := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hrq, hsq, mrq, msq, mqp, kl1, kl2, kl3, kl4⟩ :=
    both_reference_directions
  refine ⟨disclosure p hp, disclosure q hq, disclosure r hr, disclosure s hs,
    rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [outcomes_disclosure] using hp
  · simpa only [outcomes_disclosure] using hq
  · simpa only [outcomes_disclosure] using hr
  · simpa only [outcomes_disclosure] using hs
  · intro h
    exact hrq (by simpa only [outcomes_disclosure] using congrArg outcomes h)
  · intro h
    exact hsq (by simpa only [outcomes_disclosure] using congrArg outcomes h)
  · simpa only [outcomes_disclosure] using
      ⟨mrq, msq, mqp, kl1, kl2, kl3, kl4⟩

end OrderedKL


namespace Clinical

private theorem one_calibration_rank (x y : ℝ) :
    ((y : EReal) ≤ weightedConformalQuantile (n := 1) (fun _ => 1/2) (1/2) (fun _ => x) (1/2)) ↔
      y ≤ x := by
  rw [← not_lt, weightedConformalQuantile_lt_iff_exists_subset (by intro _; norm_num)]
  by_cases h : x < y <;> simp [h, Finset.filter_true_of_mem]
  linarith

def calibrationEight (_ : Fin 8) : ℝ := 1/8
def testEight (i : Fin 8) : ℝ := if i < 2 then 0 else if i = 7 then 3/8 else 1/8

/-- For independent draws, replacing the full marginal variation norm by
half its value breaks the proposed coefficient, even with a single calibration score. -/
theorem hospital_half_variation_counterexample :
    let p := calibrationEight
    let q := testEight
    let tv := (∑ i, |p i-q i|)/2
    let coverage := ∑ i, ∑ j, if ((j.val : ℝ) : EReal) ≤ weightedConformalQuantile (n := 1)
      (fun _ => 1/2) (1/2) (fun _ => (i.val : ℝ)) (1/2) then p i*q j else 0
    IsLaw p ∧ IsLaw q ∧ tv = 1/4 ∧ coverage = 23/64 ∧ coverage < 1-1/2-(1/2)*tv := by
  classical
  dsimp only
  simp_rw [one_calibration_rank, Nat.cast_le]
  have hp : IsLaw calibrationEight := ⟨fun _ => by norm_num [calibrationEight],
    by norm_num [calibrationEight]⟩
  have hq : IsLaw testEight := ⟨fun i => by fin_cases i <;> norm_num [testEight],
    by norm_num [testEight, Fin.sum_univ_succ]⟩
  refine ⟨hp,hq,?_⟩
  norm_num [testEight, calibrationEight, Fin.sum_univ_succ]

end Clinical


namespace Reserve
open MeasureTheory Real DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness

/-- An atom disjoint from the other mixture component attains the reserve cap
at every positive finite order, including the order-1 KL case. -/
theorem disjoint_reserve_saturates {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) :
    let p : Fin 2 → ℝ := ![1,0]
    let q : Fin 2 → ℝ := ![w,1-w]
    IsLaw q ∧ (∀ a : ℝ, divergence p q a = -log w) ∧
      log (Finset.univ.sup' Finset.univ_nonempty (fun i => p i/q i)) = -log w := by
  intro p q
  have law : IsLaw q := by
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [q] <;> linarith
    · simp [q, Fin.sum_univ_two]
  have cap : (Finset.univ.sup' Finset.univ_nonempty (fun i => p i/q i)) = w⁻¹ := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i <;> simp [p,q,hw.le]
    · rw [← (show p 0 / q 0 = w⁻¹ by simp [p,q])]
      exact Finset.le_sup' (fun i => p i/q i) (Finset.mem_univ (0 : Fin 2))
  refine ⟨law, ?_, by rw [cap, log_inv]⟩
  intro a
  unfold divergence
  split_ifs with ha
  · simp [kl, p, q, Fin.sum_univ_two]
  · simp [momentAt, p, q, Fin.sum_univ_two, Real.log_rpow (inv_pos.mpr hw),
      sub_ne_zero.mpr ha]
    field_simp [sub_ne_zero.mpr ha]

/-- A harmonic likelihood cap crosses below the conserved baseline component
at an explicit prefix. This conclusion uses the event from that very prefix. -/
theorem harmonic_reserve_collision {Ω : Type} [MeasurableSpace Ω]
    (P R : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (w : unitInterval) (hw : 0 < (w : ℝ)) (event : ℕ → Set Ω) (support : ∀ n, 0 < P.real (event n)) :
    ∃ n ≤ ⌈exp (-log (w:ℝ) - 5772/10000)⌉₊,
      exp (-(harmonic n : ℝ)) * P.real (event n) < (reservedForecast P R w).real (event n) := by
  let n := HarmonicThreshold.firstCrossing (-log (w:ℝ))
  obtain ⟨_, _, cross, early⟩ := HarmonicThreshold.harmonic_cap_deadline (-log (w:ℝ))
  change exp (-(harmonic n : ℝ)) < exp (- -log (w:ℝ)) at cross
  rw [neg_neg, exp_log hw] at cross
  refine ⟨n, early, ?_⟩
  rw [reservedForecast_mass]
  exact (mul_lt_mul_of_pos_right cross (support n)).trans_le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr w.property.2) measureReal_nonneg))

end Reserve


namespace Learning
open DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence

/-- KL grows with nonnegative pressure. A proxy-ordered absolute discrepancy
then grows along the very same path of posteriors. -/
theorem ordered_pressure_costs {H : Type} [Fintype H] [Nonempty H]
    {p : H → ℝ} (hp : IsLaw p) (pos : ∀ h, 0 < p h) (s u v : H → ℝ)
    (aligned : ProxyOrderConsistent s (fun i => |u i-v i|)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    kl (tilt p s a) p ≤ kl (tilt p s b) p ∧
      payoff (tilt p s a) (fun i => |u i-v i|) ≤ payoff (tilt p s b) (fun i => |u i-v i|) := by
  have mono (f : H → ℝ) (ord : ProxyOrderConsistent s f) :
      payoff (tilt p s a) f ≤ payoff (tilt p s b) f := by
    rw [← mean_eq_payoff, ← mean_eq_payoff]
    exact expectedTrueValue_monotone_of_proxyOrderConsistent ord hp hab
  refine ⟨?_, mono _ aligned⟩
  rcases ha.eq_or_lt with rfl|ha
  · rw [tilt_zero hp, (kl_eq_zero_iff hp hp pos).mpr rfl]
    exact kl_nonneg (tilt_isLaw pos _ _) hp pos
  · have best := ((maximizes_iff_eq_tilt pos s ha).2 rfl).2 (tilt p s b) (tilt_isLaw pos s b)
    simp only [objective, tilt_zero hp] at best
    have rise := mono s (fun _ _ h => h.le)
    field_simp [ha.ne'] at best
    nlinarith only [best, mul_nonneg ha.le (sub_nonneg.mpr rise)]

end Learning


namespace Learning
open Real

def binaryPrior : Fin 2 → ℝ := ![2/5,3/5]
def observationLaw : Fin 2 → ℝ := ![1/8,7/8]
def scoreAt (z h : Fin 2) : ℝ := if z = h then 1 else 0

/-- One sample, unit importance weights, and perfectly aligned proxy and
truth. The data-dependent choice of pressure defeats the uncorrected
posterior-dependent square root on both possible draws. -/
theorem adaptive_temperature_counterexample :
    let U h := payoff observationLaw (fun z => scoreAt z h)
    let conf := exp (-(1/1000 : ℝ))
    let q z := tilt binaryPrior (scoreAt z) (if z = 0 then log 6 else 0)
    IsLaw observationLaw ∧ IsLaw binaryPrior ∧ 0 < conf ∧ conf < 1 ∧
      ∀ z : Fin 2, payoff (q z) U <
        payoff (q z) (scoreAt z) - sqrt ((kl (q z) binaryPrior + log (1/conf))/2) := by
  intro U conf q
  have prior : IsLaw binaryPrior := ⟨by intro i; fin_cases i <;> norm_num [binaryPrior],
    by norm_num [binaryPrior, Fin.sum_univ_two]⟩
  have obs : IsLaw observationLaw := ⟨by intro i; fin_cases i <;> norm_num [observationLaw],
    by norm_num [observationLaw, Fin.sum_univ_two]⟩
  have q₀ : q 0 = ![4/5,1/5] := by
    funext i
    fin_cases i <;> norm_num [q, tilt, partition, weight, binaryPrior, scoreAt, Fin.sum_univ_two,
      exp_log (by norm_num : 0 < (6:ℝ))]
  have q₁ : q 1 = binaryPrior := by simpa [q] using tilt_zero prior (scoreAt 1)
  have logC : log (1/conf) = 1/1000 := by simp [conf]
  refine ⟨obs, prior, exp_pos _, exp_lt_one_iff.mpr (by norm_num), ?_⟩
  intro z
  rw [logC, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · rw [q₀]
    apply (Real.sqrt_lt' (by norm_num [payoff, U, observationLaw, scoreAt, Fin.sum_univ_two])).2
    norm_num [kl, payoff, U, observationLaw, binaryPrior, scoreAt, Fin.sum_univ_two]
    rw [one_div (3:ℝ), log_inv]
    have l := log_two_lt_d9
    have inv : log (3:ℝ) > 1 := by linarith [log_three_gt_d9]
    linarith
  · rw [q₁, (kl_eq_zero_iff prior prior (by intro i; fin_cases i <;> norm_num [binaryPrior])).2 rfl]
    apply (Real.sqrt_lt' (by norm_num [payoff, U, observationLaw, binaryPrior, scoreAt, Fin.sum_univ_two])).2
    norm_num [payoff, U, observationLaw, binaryPrior, scoreAt, Fin.sum_univ_two]

end Learning


namespace Learning
open MeasureTheory Real

/-- Round the maximizing temperature upward on a grid of n positive points. -/
private theorem grid_sqrt {n : ℕ} (hn : 0 < n) {x K : ℝ} (hx : x ≤ 1)
    (grid : ∀ j : ℕ, 0 < j → j ≤ n → 4*(j:ℝ)*n*x - 2*(j:ℝ)^2 ≤ n*K) :
    x ≤ sqrt ((K + 2/n)/(2*n)) := by
  by_cases positive : 0 < x
  swap
  · exact (le_of_not_gt positive).trans (sqrt_nonneg _)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let j := ⌈(n:ℝ)*x⌉₊
  have jl : 0 < j := Nat.ceil_pos.mpr (mul_pos hn' positive)
  have ju : j ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_right hn'.le hx)
  have lower : (n:ℝ)*x ≤ j := Nat.le_ceil _
  have upper : (j:ℝ) < n*x+1 := Nat.ceil_lt_add_one (mul_nonneg hn'.le positive.le)
  have rounding : ((j:ℝ)-n*x)^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-n*x+1 by linarith)
      (show 0 ≤ 1-((j:ℝ)-n*x) by linarith)]
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith only [grid j jl ju, rounding]

/-- A square-root bound with realized posterior KL, uniform over all empirical
Gibbs pressures. A finite temperature grid costs log n plus at most 2/n. -/
theorem adaptive_shifted_square_root {H X : Type} [Fintype H] [Nonempty H] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : H → ℝ} (hp : IsLaw p) (pos : ∀ h, 0 < p h)
    (w : X → ℝ≥0) (u : H → X → ℝ) (v : H → ℝ) {B : ℝ} (hB : 0 < B)
    (hm : Measurable w) (hu : ∀ h, Measurable (u h))
    (weightBound : ∀ x, (w x : ℝ) ≤ B) (unit : ∀ h x, u h x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {conf : ℝ} (hc : 0 < conf) :
    let L h x := (w x : ℝ)*u h x
    let U h := ∫ x, L h x ∂μ
    ∃ E : Set (Fin n → X), MeasurableSet E ∧ 1-conf ≤ (Measure.pi fun _ => μ).real E ∧
      ∀ z ∈ E, ∀ β : ℝ, let q := tilt p (empirical L z) β
        payoff q (empirical L z) -
          B*sqrt ((kl q p + log (n/conf) + 2/n)/(2*n)) -
          payoff q (fun h => |v h-U h|) ≤ payoff q v := by
  classical
  intro L U
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let ν : Measure (Fin n → X) := Measure.pi fun _ => μ
  let temp (i : Fin n) := 4*((i.val:ℝ)+1)/(n*B)
  have ht i : 0 < temp i := by dsimp [temp]; positivity
  have h i := shifted_gibbs_hoeffding μ hp pos w u v hB.le hm hu weightBound unit n hn
    (ht i) (div_pos hc hn')
  choose E mE prob good using h
  have m := MeasurableSet.iInter mE
  refine ⟨⋂ i, E i, m, ?_, ?_⟩
  · have fail i : ν.real (E i)ᶜ ≤ conf/n := by
      rw [measureReal_compl (mE i), probReal_univ]
      have pᵢ : 1-conf/n ≤ ν.real (E i) := prob i
      linarith
    have ub := (measureReal_iUnion_fintype_le (μ := ν) (fun i => (E i)ᶜ)).trans
      (Finset.sum_le_sum fun i _ => fail i)
    rw [← Set.compl_iInter, measureReal_compl m, probReal_univ] at ub
    simp [nsmul_eq_mul] at ub
    rw [← mul_div_assoc, mul_div_cancel_left₀ conf hn'.ne'] at ub
    change 1-conf ≤ ν.real _
    linarith
  · intro z hz β q
    have law : IsLaw q := tilt_isLaw pos _ _
    let d := payoff q (empirical L z) - payoff q (fun h => |v h-U h|) - payoff q v
    have range : d ≤ B := by
      have emp h : empirical L z h ≤ B := by
        apply (div_le_iff₀ hn').2
        have ub := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
          (mul_le_of_le_one_right (w (z i)).coe_nonneg (unit h (z i)).2).trans (weightBound (z i)))
        simpa [nsmul_eq_mul, mul_comm, L] using ub
      have e := Finset.sum_le_sum (s := Finset.univ) (fun h _ => mul_le_mul_of_nonneg_left (emp h) (law.1 h))
      rw [← Finset.sum_mul, law.2, one_mul] at e
      have f h : 0 ≤ q h*(|v h-U h|+v h) := by
        apply mul_nonneg (law.1 _)
        have u0 : 0 ≤ U h := integral_nonneg fun x => mul_nonneg (w x).coe_nonneg (unit h x).1
        linarith [neg_le_abs (v h-U h)]
      have nn := Finset.sum_nonneg (s := Finset.univ) (fun h _ => f h)
      simp only [mul_add, Finset.sum_add_distrib] at nn
      dsimp [d, payoff]
      linarith only [e,nn]
    have result := grid_sqrt hn ((div_le_one hB).2 range) (K := kl q p+log (n/conf))
    have out : d/B ≤ sqrt ((kl q p+log (n/conf)+2/n)/(2*n)) := by
      apply result
      intro j hj hjn
      let i : Fin n := ⟨j-1, by omega⟩
      have idx : (i.val:ℝ)+1 = j := by exact_mod_cast (show i.val+1=j by dsimp [i]; omega)
      have bound := good i z (Set.mem_iInter.mp hz i) β
      change payoff q (empirical L z) -
        ((kl q p+log (1/(conf/n)))/(n*temp i)+temp i*B^2/8) -
        payoff q (fun h => |v h-U h|) ≤ payoff q v at bound
      have divEq : (1/(conf/n):ℝ) = n/conf := by field_simp
      rw [divEq] at bound
      have cost : d ≤ (kl q p+log (n/conf))/(n*temp i)+temp i*B^2/8 := by
        dsimp [d]; linarith only [bound]
      dsimp [temp] at cost
      rw [idx] at cost
      have hj' : (0:ℝ) < j := by exact_mod_cast hj
      field_simp at cost ⊢
      nlinarith only [cost]
    have out' := (div_le_iff₀ hB).mp out
    dsimp [d] at out'
    linarith only [out']
end Learning

#ddf_witness tanh_mixture_separation :
    mixtureLoss f_staged (1/2) < mixtureLoss f_premature (1/2) := by
  exact (tanh_mixture_separation (formationNeuron (1/16) (6/16)) (formationNeuron (1/16) (22/16))
    (e := 0) (fun _ => by simp [f_staged]) (fun _ => by simp [f_premature])
    (1/2) (by norm_num) (by norm_num)).2

#ddf_witness HarmonicThreshold.harmonic_log_bounds :
    Real.log 4 + Real.eulerMascheroniConstant < (harmonic 4 : ℝ) := by
  exact (HarmonicThreshold.harmonic_log_bounds 4 (by decide)).1

open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

private def transfer (id : String) (source target : CanonicalNode) (law consequence : Lean.Name)
    (kind : TransferKind) (exclusion price freedom domain : String) : ConstraintTransfer where
  bridgeId := "XFER.W7PCR." ++ id
  sourceNode := source
  targetNode := target
  sourceLawName := law.toString
  targetConsequenceName := consequence.toString
  kind := kind
  eliminates := [exclusion]
  pricesOrShapes := price
  leavesOpen := freedom
  regime := domain

def wave7ShiftedPacBayesClinicalRenyiTransfers : List ConstraintTransfer :=
  [transfer "TILT" .informationalQuantumSubstrate .r6_organismicGoal
    ``Learning.iid_change_of_measure ``Learning.shifted_gibbs_hoeffding .prices
    "Free selection of a posterior from empirical rewards"
    "A prior-weighted exponential moment pays for empirical optimization."
    "Proxy error depends on the selected policies." "Independent bounded weighted observations.",
   transfer "FORMATION" .r5_developmentalEndpoint .r6_organismicGoal
    ``neuron_endpoints ``tanh_mixture_separation .shapes
    "Inferring transfer performance from agreement on the training context"
    "Two approximation errors consume at most twice the uniform tolerance."
    "The tolerance may depend on network width." "Mixtures of training and reversed contexts.",
   transfer "CALIBRATION" .r2_causalRole .r7_consciousWelfare
    ``group_regret_le_of_slack ``shifted_l1_omniprediction .prices
    "Charging each score level the same worst-case residual"
    "The residual budget is summed under the shifted law."
    "The comparator can observe its audited group." "Finite binary experiments.",
   transfer "AUDIT" .informationalQuantumSubstrate .r7_consciousWelfare
    ``Audit.affinity_tensor ``Audit.product_audit_floor .forbids
    "Perfect separation of overlapping product laws"
    "Affinity tensorizes before the two testing errors are compared."
    "Sequential decisions with early stopping up to horizon n can read the same transcript." "Randomized product audits.",
   transfer "RESERVE" .r2_causalRole .informationalQuantumSubstrate
    ``Reserve.dominated_orders ``Reserve.reserved_panel_all_orders .shapes
    "Unbounded divergence from a fixed positive mixture component"
    "Every observed cell inherits the same reserve fraction."
    "Prefix observations can change with sample size." "Positive reserve and finite readouts.",
   transfer "DISCLOSURE" .informationalQuantumSubstrate .r8_moralObligation
    ``OrderedKL.both_reference_directions ``OrderedKL.disclosure_kl_obstruction .leavesOpen
    "Inferring a reference-independent entropy ordering from concentration alone"
    "The sign changes with the reference law on the three outcomes."
    "Antitone likelihood ratios recover directional comparisons." "Ordered positive laws."]

theorem wave7ShiftedPacBayesClinicalRenyiTransfers_verified :
    (wave7ShiftedPacBayesClinicalRenyiTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7ShiftedPacBayesClinicalRenyiTransfers.length = 6 ∧
    wave7ShiftedPacBayesClinicalRenyiTransfers.map ConstraintTransfer.bridgeId =
      ["TILT","FORMATION","CALIBRATION","AUDIT","RESERVE","DISCLOSURE"].map ("XFER.W7PCR." ++ ·) ∧
    ∀ k : TransferKind, (wave7ShiftedPacBayesClinicalRenyiTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

structure ShiftedPredictionResults : Prop where
  variational : type_of% @Learning.finite_change_of_measure
  adaptiveRoot : type_of% @Learning.adaptive_shifted_square_root
  productChange : type_of% @Learning.iid_change_of_measure
  gibbsRisk : type_of% @Learning.shifted_gibbs_hoeffding
  budgetRisk : type_of% @Learning.budgeted_shifted_square_root
  catoni : type_of% @Learning.catoni_reward_floor
  orderedCosts : type_of% @Learning.ordered_pressure_costs
  adaptiveCounterexample : type_of% @Learning.adaptive_temperature_counterexample
  pressureLimits : type_of% @Learning.gibbs_pressure_limits
  formationEndpoints : type_of% @neuron_endpoints
  formation : type_of% @tanh_mixture_separation
  residualFormula : type_of% @shifted_l1_residual_formula
  sampleRegret : type_of% @empirical_shifted_omniprediction
  calibration : type_of% @shifted_l1_omniprediction
  swapCoverage : type_of% @Clinical.barberCandes_weightedConformal_tvGap
  exchangeableCoverage : type_of% @Clinical.barberCandes_weightedConformal_exchangeable_collapse
  hospitalCoverage : type_of% @Clinical.barberCandes_weightedConformal_indep_marginal_tvGap
  weightedCoverage : type_of% @Clinical.covariateShift_weightedConformal_exact_coverage
  marginalCounterexample : type_of% @Clinical.hospital_half_variation_counterexample
  affinity : type_of% @Audit.affinity_tensor
  testing : type_of% @Audit.product_audit_floor
  saturation : type_of% @Reserve.disjoint_reserve_saturates
  harmonicCollision : type_of% @Reserve.harmonic_reserve_collision
  orders : type_of% @Reserve.dominated_orders
  reserve : type_of% @Reserve.reserved_panel_all_orders
  harmonicEstimate : type_of% @HarmonicThreshold.estimate
  sharpCrossing : type_of% @HarmonicThreshold.crossingBounds
  eulerConstant : type_of% @HarmonicThreshold.gamma_decimal_enclosure
  harmonicBounds : type_of% @HarmonicThreshold.harmonic_log_bounds
  computableDeadline : type_of% @HarmonicThreshold.rational_harmonic_deadline
  deadline : type_of% @HarmonicThreshold.harmonic_cap_deadline
  numericalCrossing : type_of% @HarmonicThreshold.harmonic_crossing_example
  orderedCounterexample : type_of% @OrderedKL.joint_failure
  likelihoodSafeguard : type_of% @OrderedKL.comparisons
  binarySafeguard : type_of% @OrderedKL.binary_ratio
  referenceSigns : type_of% @OrderedKL.both_reference_directions
  disclosureObstruction : type_of% @OrderedKL.disclosure_kl_obstruction
  transfers : type_of% @wave7ShiftedPacBayesClinicalRenyiTransfers_verified

theorem wave7_shifted_pacbayes_clinical_renyi_master : ShiftedPredictionResults :=
  ⟨@Learning.finite_change_of_measure,
    @Learning.adaptive_shifted_square_root,
    @Learning.iid_change_of_measure,
    @Learning.shifted_gibbs_hoeffding,
    @Learning.budgeted_shifted_square_root,
    @Learning.catoni_reward_floor,
    @Learning.ordered_pressure_costs,
    @Learning.adaptive_temperature_counterexample,
    @Learning.gibbs_pressure_limits,
    @neuron_endpoints,
    @tanh_mixture_separation,
    @shifted_l1_residual_formula,
    @empirical_shifted_omniprediction,
    @shifted_l1_omniprediction,
    @Clinical.barberCandes_weightedConformal_tvGap,
    @Clinical.barberCandes_weightedConformal_exchangeable_collapse,
    @Clinical.barberCandes_weightedConformal_indep_marginal_tvGap,
    @Clinical.covariateShift_weightedConformal_exact_coverage,
    @Clinical.hospital_half_variation_counterexample,
    @Audit.affinity_tensor,
    @Audit.product_audit_floor,
    @Reserve.disjoint_reserve_saturates,
    @Reserve.harmonic_reserve_collision,
    @Reserve.dominated_orders,
    @Reserve.reserved_panel_all_orders,
    @HarmonicThreshold.estimate,
    @HarmonicThreshold.crossingBounds,
    @HarmonicThreshold.gamma_decimal_enclosure,
    @HarmonicThreshold.harmonic_log_bounds,
    @HarmonicThreshold.rational_harmonic_deadline,
    @HarmonicThreshold.harmonic_cap_deadline,
    @HarmonicThreshold.harmonic_crossing_example,
    @OrderedKL.joint_failure,
    @OrderedKL.comparisons,
    @OrderedKL.binary_ratio,
    @OrderedKL.both_reference_directions,
    @OrderedKL.disclosure_kl_obstruction,
    @wave7ShiftedPacBayesClinicalRenyiTransfers_verified⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Shifted PAC-Bayes, Goodhart Collapse, and Clinical Shift"
  master := some ``wave7_shifted_pacbayes_clinical_renyi_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7ShiftedPacBayesClinicalRenyiTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7PCR."
  -- Standalone pure-math targets (`tanh_mixture_separation`, `Audit.product_audit_floor`, `OrderedKL.disclosure_kl_obstruction`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end

end DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift
