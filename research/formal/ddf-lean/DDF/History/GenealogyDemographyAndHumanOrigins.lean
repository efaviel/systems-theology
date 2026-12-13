import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.History.HistoricalSystemsEngine
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Pedigrees, detection, population size, and representation

A pedigree slot identifies a person. A transmitted segment identifies a person and
a homolog at a locus. The probability statements below specify what is sampled and
which copies count as detections. Population sizes use the equal-duration harmonic
model. Marker ages count generations backwards. Contact and appointments are dated
forwards from the founder cohort.
-/

namespace DDF.History.GenealogyDemographyAndHumanOrigins

open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Foundations.ProbabilityAndBayesianInference
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

noncomputable section

section Transmission

variable {Ω L : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Even after conditioning on any supported observation, each direct parent supplies
exactly one copy at a specified locus. The pedigree itself may vary with the outcome. -/
theorem directParent_copy_certain {Person : ℕ → Type*} (P : Ω → PedigreeGraph Person L)
    {n : ℕ} (x : Person (n + 1)) (side : Bool) (locus : L) {E : Set Ω} (hE : μ E ≠ 0) :
    μ[{ω | ∃! copy, ((P ω).blockSource 1 x copy locus).1 = (P ω).parent x side} | E] = 1 := by
  have h : {ω | ∃! copy, ((P ω).blockSource 1 x copy locus).1 = (P ω).parent x side} = univ :=
    eq_univ_iff_forall.mpr fun ω => (P ω).directParent_one_homolog x side locus
  rw [h]
  exact cond_eq_one_of_subset μ MeasurableSet.univ (subset_univ E) hE

/-- For a marked segment along a specified route, loss is absorbing. A constant
conditional chance of surviving the next transmission gives the exact power law. -/
theorem segment_survival {r : ℝ} (survives : ℕ → Set Ω)
    (start : μ.real (survives 0) = 1) (meas : ∀ g, MeasurableSet (survives g))
    (nested : ∀ g, survives (g + 1) ⊆ survives g)
    (step : ∀ g, (μ[survives (g + 1) | survives g]).toReal = r) (g : ℕ) :
    μ.real (survives g) = r ^ g := by
  rw [DDF.History.HistoricalSystemsEngine.nested_chain_mass μ survives g
    (fun k _ => meas k) (fun k _ => nested k), start, one_mul]
  simp [step]

/-- A surviving marked segment has positive probability at every finite depth
even though its probability tends to zero. -/
theorem segment_survival_limit {r : ℝ} (hr : 0 < r) (hlt : r < 1) (survives : ℕ → Set Ω)
    (start : μ.real (survives 0) = 1) (meas : ∀ g, MeasurableSet (survives g))
    (nested : ∀ g, survives (g + 1) ⊆ survives g)
    (step : ∀ g, (μ[survives (g + 1) | survives g]).toReal = r) :
    (∀ g, 0 < μ.real (survives g)) ∧ Tendsto (fun g => μ.real (survives g)) atTop (𝓝 0) := by
  simp_rw [segment_survival μ survives start meas nested step]
  exact ⟨pow_pos hr, tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt⟩

omit [IsProbabilityMeasure μ] in
/-- Each index is a possible detection, including all contributing routes if a
founder occupies several slots. Summing marginal bounds allows arbitrary linkage. -/
theorem finitePanel_detection_bound [Fintype L] (detected : L → Set Ω) {p : ℝ}
    (bound : ∀ l, μ.real (detected l) ≤ p) :
    μ.real (⋃ l, detected l) ≤ Fintype.card L * p := by
  calc
    _ ≤ ∑ l, μ.real (detected l) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : L, p := Finset.sum_le_sum fun l _ => bound l
    _ = _ := by simp

/-- With a fixed finite panel and geometric marginal bounds, the chance that
the entire panel is silent tends to one. The offset counts transmissions after
the starting observation, which can itself be a certain parental contribution. -/
theorem finitePanel_no_detection_tendsto [Fintype L] {r : ℝ} (hr : 0 < r) (hlt : r < 1)
    (detected : ℕ → L → Set Ω) (meas : ∀ g l, MeasurableSet (detected g l))
    (bound : ∀ g l, μ.real (detected g l) ≤ r ^ g) :
    Tendsto (fun g => μ.real (⋃ l, detected g l)ᶜ) atTop (𝓝 1) := by
  have decay : Tendsto (fun g : ℕ => (Fintype.card L : ℝ) * r ^ g) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt).const_mul (Fintype.card L : ℝ)
  have silent := squeeze_zero (fun g => measureReal_nonneg (μ := μ) (s := ⋃ l, detected g l))
    (fun g => finitePanel_detection_bound μ (detected g) (bound g)) decay
  simp_rw [measureReal_compl (MeasurableSet.iUnion (meas _)), probReal_univ]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub silent

/-- Apply the union bound to actual pedigree traces for a descendant in each
cohort. A locus is detected if either copy comes from the founder, across all
slots occupied by that founder. Universality is a separate pedigree hypothesis. -/
theorem universalAncestor_panel_limit {Person : ℕ → Type*} {n : ℕ} [DecidableEq (Person n)]
    [Fintype L] (P : Ω → PedigreeGraph Person L) (a : Person n)
    (x : ∀ g : ℕ, Person (n + (g + 1))) {r : ℝ} (hr : 0 < r) (hlt : r < 1)
    (universal : ∀ ω g, (P ω).UniversalAncestor (n := n) (g + 1) a) :
    let blocks := fun g ω => (P ω).inheritedBlocks (n := n) (g + 1) (x g) a
    (∀ g l, MeasurableSet {ω | l ∈ blocks g ω}) →
    (∀ g l, μ.real {ω | l ∈ blocks g ω} ≤ r ^ g) →
    Tendsto (fun g => μ.real {ω | (P ω).UniversalAncestor (n := n) (g + 1) a ∧
      blocks g ω = ∅}) atTop (𝓝 1) := by
  intro blocks meas bound
  let hits := fun g (l : L) => {ω | l ∈ blocks g ω}
  have event (g : ℕ) : {ω | (P ω).UniversalAncestor (n := n) (g + 1) a ∧ blocks g ω = ∅} =
      (⋃ l, hits g l)ᶜ := by
    ext ω
    simp only [hits, mem_ofPred_eq, universal, true_and, Finset.eq_empty_iff_forall_notMem,
      mem_compl_iff, mem_iUnion, not_exists]
  simp_rw [event]
  exact finitePanel_no_detection_tendsto μ hr hlt hits meas bound

end Transmission

namespace ThresholdPedigree

/-! Both founders are parents of every child in the next cohort. In this example
all loci are linked. A Bernoulli draw selects the initial homolog, and an independent
uniform threshold gives the number of further transmissions before loss. Sharing
these draws across children makes a simultaneous cohort statement possible. -/

abbrev Outcome := Bool × unitInterval

def cutoff (r : unitInterval) (g : ℕ) : unitInterval :=
  ⟨(r : ℝ) ^ g, pow_nonneg r.2.1 _, pow_le_one₀ r.2.1 r.2.2⟩

def pedigree (L : Type*) (r : unitInterval) (ω : Outcome) :
    PedigreeGraph (fun _ => Bool) L where
  parent _ side := side
  distinct _ := Function.injective_id
  homolog {n} _ side _ :=
    side && (if n = 0 then ω.1 else decide (ω.2 ≤ cutoff r n))

def law (r : unitInterval) : Measure Outcome :=
  (bernoulliMeasure true false r).prod volume

instance (r : unitInterval) : IsProbabilityMeasure (law r) := by
  unfold law
  infer_instance

/-- The constant paternal slot reaches the same founder in every positive cohort. -/
theorem universal (L : Type*) (r : unitInterval) (ω : Outcome) (g : ℕ) :
    (pedigree L r ω).UniversalAncestor (n := 0) (g + 1) true := by
  refine ⟨inferInstance, fun x => ⟨fun _ => true, ?_⟩⟩
  induction g with
  | zero => rfl
  | succ g ih => exact ih true

/-- Exact origin of either copy. The first transmission always gives the descendant
a copy from the founder, whichever initial homolog was drawn. -/
theorem source {L : Type*} (r : unitInterval) (ω : Outcome) (g : ℕ)
    (x copy : Bool) (l : L) :
    (pedigree L r ω).blockSource (n := 0) (g + 1) x copy l =
      if copy = true ∧ ω.2 ≤ cutoff r g then (true, ω.1) else (false, false) := by
  induction g generalizing x copy with
  | zero =>
    have h : ω.2 ≤ cutoff r 0 := by
      change (ω.2 : ℝ) ≤ (r : ℝ) ^ 0
      simpa using ω.2.2.2
    cases copy <;> simp [PedigreeGraph.blockSource, pedigree, h]
  | succ g ih =>
    have nested : cutoff r (g + 1) ≤ cutoff r g := by
      change (r : ℝ) ^ (g + 1) ≤ (r : ℝ) ^ g
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg r.2.1 _) r.2.2
    rw [PedigreeGraph.blockSource, ih]
    cases copy <;> by_cases h : ω.2 ≤ cutoff r (g + 1)
    all_goals simp [pedigree, h, fun hh : ω.2 ≤ cutoff r (g + 1) => hh.trans nested]

/-- At positive depth the marked founder homolog has probability exactly one
factor of survival per transmission, including the first. -/
theorem marked_probability {L : Type*} (r : unitInterval) (g : ℕ) (x : Bool) (l : L) :
    (law r).real {ω | (pedigree L r ω).blockSource (n := 0) (g + 1) x true l = (true, true)} =
      (r : ℝ) ^ (g + 1) := by
  have event : {ω | (pedigree L r ω).blockSource (n := 0) (g + 1) x true l = (true, true)} =
      {true} ×ˢ Iic (cutoff r g) := by
    ext ω
    simp only [mem_ofPred_eq, source, true_and, mem_prod, mem_singleton_iff, mem_Iic]
    split_ifs <;> simp_all
  have bern : (bernoulliMeasure true false r).real {true} = (r : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem r (measurableSet_singleton _) rfl (by decide)
  rw [event, law, measureReal_prod_prod, bern, measureReal_def, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (cutoff r g).2.1, pow_succ, mul_comm]
  rfl

/-- All descendants have an empty panel precisely above the threshold. A nonempty
panel makes this equivalence informative even at the first transmission. -/
theorem empty_cohort_iff (L : Type*) [Fintype L] [Nonempty L] (r : unitInterval)
    (ω : Outcome) (g : ℕ) :
    (∀ x, (pedigree L r ω).inheritedBlocks (n := 0) (g + 1) x true = ∅) ↔
      ¬ ω.2 ≤ cutoff r g := by
  constructor
  · intro empty hit
    obtain ⟨l⟩ := ‹Nonempty L›
    have hl : l ∈ (pedigree L r ω).inheritedBlocks (n := 0) (g + 1) false true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, true, by simp [source, hit]⟩
    simp [empty] at hl
  · intro miss x
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨copy, hc⟩ := (Finset.mem_filter.mp hl).2
    simp [source, miss] at hc

/-- Joint probability of universal genealogical ancestry and zero founder blocks
throughout the cohort. At depth one it is zero, and its limit is one. -/
theorem universal_ghost_probability (L : Type*) [Fintype L] [Nonempty L]
    (r : unitInterval) (g : ℕ) :
    (law r).real {ω | (pedigree L r ω).UniversalAncestor (n := 0) (g + 1) true ∧
      ∀ x, (pedigree L r ω).inheritedBlocks (n := 0) (g + 1) x true = ∅} = 1 - (r : ℝ) ^ g := by
  have event : {ω | (pedigree L r ω).UniversalAncestor (n := 0) (g + 1) true ∧
      ∀ x, (pedigree L r ω).inheritedBlocks (n := 0) (g + 1) x true = ∅} =
      univ ×ˢ (Iic (cutoff r g))ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, universal, true_and, empty_cohort_iff, mem_prod,
      mem_univ, mem_compl_iff, mem_Iic]
  rw [event, law, measureReal_prod_prod, probReal_univ, one_mul,
    measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def,
    unitInterval.volume_Iic, ENNReal.toReal_ofReal (cutoff r g).2.1]
  rfl

theorem universal_ghost_limit (L : Type*) [Fintype L] [Nonempty L]
    (r : unitInterval) (hlt : (r : ℝ) < 1) :
    Tendsto (fun g => (law r).real {ω |
      (pedigree L r ω).UniversalAncestor (n := 0) (g + 1) true ∧
      ∀ x, (pedigree L r ω).inheritedBlocks (n := 0) (g + 1) x true = ∅}) atTop (𝓝 1) := by
  simp_rw [universal_ghost_probability]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one r.2.1 hlt)

end ThresholdPedigree

namespace Demography

/-- Census sizes for a window of equally long generations in the harmonic model. -/
structure Window (T : ℕ) where
  census : Fin T → ℝ
  positive : ∀ i, 0 < census i
  duration_pos : 0 < T

namespace Window

variable {T : ℕ} (W : Window T)

def reciprocalSum : ℝ := ∑ i, (W.census i)⁻¹

def effectiveSize : ℝ := T / W.reciprocalSum

def arithmeticMean : ℝ := (∑ i, W.census i) / T

private theorem reciprocalSum_pos : 0 < W.reciprocalSum := by
  have : Nonempty (Fin T) := ⟨⟨0, W.duration_pos⟩⟩
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (W.positive i)) Finset.univ_nonempty

/-- Reciprocal effective size is exactly the mean of the generation-wise
reciprocals. The effective size is strictly positive even for a single generation. -/
theorem effectiveSize_reciprocal :
    0 < W.effectiveSize ∧ 1 / W.effectiveSize = (1 / (T : ℝ)) * ∑ i, 1 / W.census i := by
  have hT : (0 : ℝ) < T := by exact_mod_cast W.duration_pos
  refine ⟨div_pos hT W.reciprocalSum_pos, ?_⟩
  simp [effectiveSize, reciprocalSum, div_eq_mul_inv, mul_comm]

/-- Exact AM-HM gap. A generation far from the harmonic mean contributes its
squared deviation weighted by the reciprocal of its own census size. -/
theorem dispersion_identity :
    ∑ i, (W.census i - W.effectiveSize) ^ 2 / W.census i =
      (T : ℝ) * (W.arithmeticMean - W.effectiveSize) := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast W.duration_pos.ne'
  have cancellation : W.effectiveSize * W.reciprocalSum = T :=
    div_mul_cancel₀ _ W.reciprocalSum_pos.ne'
  have expansion (i : Fin T) : (W.census i - W.effectiveSize) ^ 2 / W.census i =
      (W.census i - 2 * W.effectiveSize) + W.effectiveSize ^ 2 * (W.census i)⁻¹ := by
    field_simp [(W.positive i).ne']
    ring
  simp_rw [expansion]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  change _ - _ + W.effectiveSize ^ 2 * W.reciprocalSum = _
  rw [pow_two, mul_assoc W.effectiveSize, cancellation, arithmeticMean, mul_sub,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hT]
  ring

theorem effectiveSize_le_arithmeticMean : W.effectiveSize ≤ W.arithmeticMean := by
  have h := Finset.sum_nonneg fun (i : Fin T) (_ : i ∈ Finset.univ) =>
    div_nonneg (sq_nonneg (W.census i - W.effectiveSize)) (W.positive i).le
  rw [W.dispersion_identity] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by exact_mod_cast W.duration_pos)).mp h)

/-- Equality forces every census in the window to equal the effective size, and
conversely. This includes the constant and one-generation cases. -/
theorem effectiveSize_eq_mean_iff :
    W.effectiveSize = W.arithmeticMean ↔ ∀ i, W.census i = W.effectiveSize := by
  have hT : (0 : ℝ) < T := by exact_mod_cast W.duration_pos
  constructor
  · intro same i
    have hz := W.dispersion_identity
    rw [← same, sub_self, mul_zero] at hz
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      div_nonneg (sq_nonneg (W.census j - W.effectiveSize)) (W.positive j).le)).mp hz i
        (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp z).resolve_right (W.positive i).ne'))
  · intro uniform
    have hz := W.dispersion_identity
    have h : W.arithmeticMean - W.effectiveSize = 0 := by
      simpa [uniform, hT.ne'] using hz.symm
    exact (sub_eq_zero.mp h).symm

theorem effectiveSize_lt_of_fluctuation {i j : Fin T} (different : W.census i ≠ W.census j) :
    W.effectiveSize < W.arithmeticMean := by
  apply lt_of_le_of_ne W.effectiveSize_le_arithmeticMean
  intro eqn
  have constant := W.effectiveSize_eq_mean_iff.mp eqn
  exact different ((constant i).trans (constant j).symm)

end Window

/-- Integer-valued histories with the same effective size can differ at every
generation and even have different arithmetic means. Four is attained in one
window and is strictly between the two census sizes in the other. -/
theorem effectiveSize_does_not_identify_census :
    ∃ A B : Window 2, A.census = ![4, 4] ∧ B.census = ![3, 6] ∧
      A.effectiveSize = 4 ∧ B.effectiveSize = A.effectiveSize ∧
      A.arithmeticMean < B.arithmeticMean ∧ ∀ i, A.census i ≠ B.census i := by
  let A : Window 2 := ⟨![4, 4], by intro i; fin_cases i <;> norm_num, by decide⟩
  let B : Window 2 := ⟨![3, 6], by intro i; fin_cases i <;> norm_num, by decide⟩
  refine ⟨A, B, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [A, Window.effectiveSize, Window.reciprocalSum, Fin.sum_univ_two]
  · norm_num [A, B, Window.effectiveSize, Window.reciprocalSum, Fin.sum_univ_two]
  · norm_num [A, B, Window.arithmeticMean, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [A, B]

end Demography

namespace MarkerDating

/-! A person label can recur across cohorts. The generation argument distinguishes
its occurrences. The two sampled groups can differ, as when a Y marker is observed
only in its carriers. The sex-specific marker model follows one parental side at
every step and assumes no other incoming source for that marker. -/

variable {X L : Type*} (P : PedigreeGraph (fun _ => X) L)

/-- At the given lookback depth, every ancestral slot of the present cohort is
occupied by one of the two proposed founders. This is an exclusive-pair hypothesis. -/
def ExclusivePair (now d : ℕ) (father mother : X) : Prop :=
  d ≤ now ∧ ∀ (x : X) (slot : Fin d → Bool),
    P.ancestorAt (n := now - d) d x slot = father ∨
    P.ancestorAt (n := now - d) d x slot = mother

def CommonSource {S : Type*} (now : ℕ) (sample : S → X) (side : Bool) (d : ℕ) : Prop :=
  d ≤ now ∧ Nonempty S ∧ ∃ a, ∀ s, P.ancestorAt (n := now - d) d (sample s) (fun _ => side) = a

/-- Least lookback with a common source, defined only for a sample with one. -/
def mrcaAge {S : Type*} (now : ℕ) (sample : S → X) (side : Bool)
    (existsSource : ∃ d, CommonSource P now sample side d) : ℕ := by
  classical
  exact Nat.find existsSource

private theorem side_at_origin (sex : X → Bool)
    (parents : ∀ n (x : X) b, sex (P.parent (n := n) x b) = b)
    (n g : ℕ) (x : X) (side : Bool) :
    sex (P.ancestorAt (n := n) (g + 1) x (fun _ => side)) = side := by
  induction g generalizing x with
  | zero => exact parents n x side
  | succ g ih => exact ih (P.parent x side)

/-- Exclusivity and sex-specific inheritance force both markers through the
corresponding founder. Thus the older of the two MRCA ages bounds the pair's
minimum lookback. The statement does not assign empirical dates to either marker. -/
theorem exclusivePair_bounds_mrca {Y M : Type*} [Nonempty Y] [Nonempty M]
    (y : Y → X) (mt : M → X) (sex : X → Bool)
    (parents : ∀ n (x : X) b, sex (P.parent (n := n) x b) = b)
    {now g : ℕ} {father mother : X} (hf : sex father = true) (hm : sex mother = false)
    (pair : ExclusivePair P now (g + 1) father mother) :
    ∃ (hy : ∃ d, CommonSource P now y true d) (hm' : ∃ d, CommonSource P now mt false d),
      max (mrcaAge P now y true hy) (mrcaAge P now mt false hm') ≤ g + 1 ∧
      (∀ s, P.ancestorAt (n := now - (g + 1)) (g + 1) (y s) (fun _ => true) = father) ∧
      (∀ s, P.ancestorAt (n := now - (g + 1)) (g + 1) (mt s) (fun _ => false) = mother) := by
  classical
  have paternal (s) : P.ancestorAt (n := now - (g + 1)) (g + 1) (y s) (fun _ => true) = father := by
    apply (pair.2 (y s) (fun _ => true)).resolve_right
    intro eqn
    have hs := side_at_origin P sex parents (now - (g + 1)) g (y s) true
    simp [eqn, hm] at hs
  have maternal (s) : P.ancestorAt (n := now - (g + 1)) (g + 1) (mt s) (fun _ => false) = mother := by
    apply (pair.2 (mt s) (fun _ => false)).resolve_left
    intro eqn
    have hs := side_at_origin P sex parents (now - (g + 1)) g (mt s) false
    simp [eqn, hf] at hs
  have yHit : CommonSource P now y true (g + 1) := ⟨pair.1, inferInstance, father, paternal⟩
  have mHit : CommonSource P now mt false (g + 1) := ⟨pair.1, inferInstance, mother, maternal⟩
  exact ⟨⟨_, yHit⟩, ⟨_, mHit⟩, max_le (Nat.find_min' _ yHit) (Nat.find_min' _ mHit), paternal, maternal⟩

/-- In a four-person pedigree, both pure lines have coalesced by two generations
and each founder is universal. Mixed slots still reach all four founders, which
rules out every exclusive pair at precisely that depth. -/
theorem coalescence_and_universality_without_exclusivity :
    let Q := PedigreeGraph.fourPerson Unit
    CommonSource Q 2 (fun b : Bool => (b, true)) true 2 ∧ CommonSource Q 2 id false 2 ∧
      (∀ a, Q.UniversalAncestor (n := 0) 2 a) ∧
      ¬ ∃ father mother, ExclusivePair Q 2 2 father mother := by
  let Q := PedigreeGraph.fourPerson Unit
  have reach (a x : Bool × Bool) :
      Q.ancestorAt (n := 0) 2 x ![a.1, a.2] = a := rfl
  refine ⟨⟨le_rfl, inferInstance, (true, true), fun _ => rfl⟩,
    ⟨le_rfl, inferInstance, (false, false), fun _ => rfl⟩,
    fun a => ⟨inferInstance, fun x => ⟨_, reach a x⟩⟩, ?_⟩
  rintro ⟨f, m, pair⟩
  let a : Bool × Bool := (!f.1, !m.2)
  have h := pair.2 a ![a.1, a.2]
  change a = f ∨ a = m at h
  rcases h with h | h
  · have eqn := congrArg Prod.fst h
    simp [a] at eqn
  · have eqn := congrArg Prod.snd h
    simp [a] at eqn

/-- From cohort one onward there are two paternal lines and a mother common to
every child. Both paternal lines originate with the same man in cohort zero. -/
def twoPaternalLines : PedigreeGraph (fun _ => Bool × Bool) Unit where
  parent {n} x side := (if n = 0 then false else side && x.1, side)
  distinct _ := fun _ _ h => congrArg Prod.snd h
  homolog _ side _ := side

private theorem paternal_origin (n d : ℕ) (b : Bool) :
    twoPaternalLines.ancestorAt (n := n) d (b, true) (fun _ => true) =
      (if n = 0 ∧ 0 < d then false else b, true) := by
  induction d generalizing b with
  | zero => simp [PedigreeGraph.ancestorAt]
  | succ d ih =>
    rw [PedigreeGraph.ancestorAt]
    change twoPaternalLines.ancestorAt (n := n) d
      (if n + d = 0 then false else true && b, true) (fun _ => true) = _
    rw [ih]
    cases n <;> cases d <;> simp

/-- The age gap is unbounded. At any positive present date a mother one generation
back is universal. The exclusive pair in cohort zero attains the exact paternal
MRCA bound for the two sampled sons. -/
theorem universal_parent_with_older_y_mrca (k : ℕ) :
    let Q := twoPaternalLines
    let sons := fun b : Bool => (b, true)
    Q.UniversalAncestor (n := k) 1 (false, false) ∧
      ExclusivePair Q (k + 1) (k + 1) (false, true) (false, false) ∧
      ∃ hy : ∃ d, CommonSource Q (k + 1) sons true d, mrcaAge Q (k + 1) sons true hy = k + 1 := by
  classical
  have universal : twoPaternalLines.UniversalAncestor (n := k) 1 (false, false) := by
    refine ⟨inferInstance, fun x => ⟨fun _ => false, ?_⟩⟩
    simp [PedigreeGraph.ancestorAt, twoPaternalLines]
  have pair (d : ℕ) : ExclusivePair twoPaternalLines (d + 1) (d + 1) (false, true) (false, false) := by
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.sub_self]
    induction d with
    | zero =>
      intro x slot
      cases h : slot 0 <;> simp [PedigreeGraph.ancestorAt, twoPaternalLines, h]
    | succ d ih =>
      intro x slot
      exact ih (twoPaternalLines.parent (n := 0 + (d + 1)) x (slot 0)) (Fin.tail slot)
  let sons := fun b : Bool => (b, true)
  have hit : CommonSource twoPaternalLines (k + 1) sons true (k + 1) :=
    ⟨le_rfl, inferInstance, (false, true), fun b => by simp [sons, paternal_origin]⟩
  have hy := Exists.intro _ hit
  refine ⟨universal, pair k, hy, le_antisymm (Nat.find_min' hy hit) ?_⟩
  change k + 1 ≤ Nat.find hy
  by_contra! recent
  obtain ⟨_, _, a, same⟩ := Nat.find_spec hy
  have different := (same false).trans (same true).symm
  have positive : k + 1 - Nat.find hy ≠ 0 := by omega
  simp [sons, paternal_origin, positive] at different

end MarkerDating

namespace Representation

variable {Person : ℕ → Type*} {L : Type*} (P : PedigreeGraph Person L)

def Descends {n : ℕ} (founder : Person n) (d : ℕ) (x : Person (n + d)) : Prop :=
  ∃ slot, P.ancestorAt d x slot = founder

/-- No parent of a resident lies outside the region before the first possible
contact cohort. The boundary is on the child's date. -/
def IsolatedBefore (contact : ℕ) (resident : ∀ n, Person n → Prop) : Prop :=
  ∀ n, n + 1 < contact → ∀ x, resident (n + 1) x → ∀ side, resident n (P.parent x side)

/-- Follow any slot backwards while the region is closed to incoming parents. -/
theorem precontact_origin_local {contact n d : ℕ} {resident : ∀ n, Person n → Prop}
    (closed : IsolatedBefore P contact resident) (early : n + d < contact)
    (x : Person (n + d)) (hx : resident (n + d) x) (slot : Fin d → Bool) :
    resident n (P.ancestorAt d x slot) := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    exact ih (by omega) (P.parent x (slot 0)) (closed (n + d) early x hx (slot 0)) (Fin.tail slot)

theorem precontact_no_descent {contact n d : ℕ} {resident : ∀ n, Person n → Prop}
    (closed : IsolatedBefore P contact resident) (early : n + d < contact)
    {a : Person n} (outside : ¬ resident n a) {x : Person (n + d)} (hx : resident (n + d) x) :
    ¬ Descends P a d x := by
  rintro ⟨slot, hit⟩
  exact outside (hit ▸ precontact_origin_local P closed early x hx slot)

/-- An appointment specifies who falls within its scope and the first cohort
for which it is in force. A constituency can include unrelated residents. -/
structure FederalAppointment (Person : ℕ → Type*) where
  begins : ℕ
  constituency : ∀ t, Person t → Prop

def Covered (A : FederalAppointment Person) {n : ℕ} (a : Person n) (d : ℕ)
    (x : Person (n + d)) : Prop :=
  Descends P a d x ∨ (A.begins ≤ n + d ∧ A.constituency (n + d) x)

/-- In a model allowing descent or appointment, coverage of an inhabited,
isolated cohort is equivalent to an appointment already in force for every
resident. Both timing and the extent of the constituency matter. -/
theorem precontact_coverage_iff {contact n d : ℕ} {resident : ∀ n, Person n → Prop}
    (closed : IsolatedBefore P contact resident) (early : n + d < contact)
    {a : Person n} (outside : ¬ resident n a) (inhabited : ∃ x, resident (n + d) x)
    (A : FederalAppointment Person) :
    (∀ x, resident (n + d) x → Covered P A a d x) ↔
      A.begins ≤ n + d ∧ ∀ x, resident (n + d) x → A.constituency (n + d) x := by
  constructor
  · intro h
    have appointed (x) (hx : resident (n + d) x) :=
      (h x hx).resolve_left (precontact_no_descent P closed early outside hx)
    obtain ⟨x, hx⟩ := inhabited
    exact ⟨(appointed x hx).1, fun y hy => (appointed y hy).2⟩
  · rintro ⟨started, includes⟩ x hx
    exact Or.inr ⟨started, includes x hx⟩

/-- Before contact the first coordinate is inherited from the child's region.
From the contact cohort onwards each child has a parent from each region. -/
def twoRegions (contact : ℕ) : PedigreeGraph (fun _ => Bool × Bool) Unit where
  parent {n} x side := (if n + 1 < contact then x.1 else side, side)
  distinct _ := fun _ _ h => congrArg Prod.snd h
  homolog _ side _ := side

/-- One pedigree, one pair of marker histories, and two choices of appointment date.
The founder is universal at contact. An eastern resident before contact is covered
under the earlier appointment alone. Both appointments have universal scope. -/
theorem appointment_timing_countermodel :
    let Q := twoRegions 3
    let founder := (false, false)
    let eastern := (true, true)
    Q.UniversalAncestor (n := 0) 3 founder ∧
      MarkerDating.CommonSource Q 3 (fun b : Bool => (b, true)) true 1 ∧
      MarkerDating.CommonSource Q 3 id false 1 ∧
      ¬ Descends Q (n := 0) founder 2 eastern ∧
      ∃ A B : FederalAppointment (fun _ => Bool × Bool),
        A.begins = 1 ∧ B.begins = 3 ∧ A.constituency = B.constituency ∧
        Covered Q A (n := 0) founder 2 eastern ∧ ¬ Covered Q B (n := 0) founder 2 eastern ∧
        ∀ x, Covered Q B (n := 0) founder 3 x := by
  let Q := twoRegions 3
  let resident := fun (_ : ℕ) (x : Bool × Bool) => x.1 = true
  have closed : IsolatedBefore Q 3 resident := by
    intro n early x hx side
    simpa [resident, Q, twoRegions, early] using hx
  have gap : ¬ Descends Q (n := 0) (false, false) 2 (true, true) :=
    precontact_no_descent Q (resident := resident) closed (by decide) (by decide) rfl
  have universal : Q.UniversalAncestor (n := 0) 3 (false, false) :=
    ⟨inferInstance, fun _ => ⟨fun _ => false, rfl⟩⟩
  let A : FederalAppointment (fun _ => Bool × Bool) := ⟨1, fun _ _ => True⟩
  let B : FederalAppointment (fun _ => Bool × Bool) := ⟨3, fun _ _ => True⟩
  refine ⟨universal, ⟨by decide, inferInstance, (true, true), fun _ => rfl⟩,
    ⟨by decide, inferInstance, (false, false), fun _ => rfl⟩, gap,
    A, B, rfl, rfl, rfl, Or.inr ⟨by decide, trivial⟩, ?_, fun x => Or.inl (universal.2 x)⟩
  exact fun h => (by decide : ¬ 3 ≤ 0 + 2) (h.resolve_left gap).1

end Representation

end

end DDF.History.GenealogyDemographyAndHumanOrigins
