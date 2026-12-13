import DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
import DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning
import DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands
import DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance

namespace DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency

open Function Filter DDF.FrontierDiscovery
open scoped NNReal Topology
open DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning
open DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands
open DDF.Reality.TypedBridgeConstitution

noncomputable section

private theorem orbit_bound {E : Type*} [MetricSpace E] {f : E → E} {K : ℝ≥0}
    (hf : ContractingWith K f) {b : E} (hb : IsFixedPt f b) (z : E) (n : ℕ) :
    dist (f^[n] z) b ≤ (K : ℝ)^n * dist z b := by
  simpa only [show f^[n] b = b from hb.iterate n, NNReal.coe_pow] using (hf.2.iterate n).dist_le_mul z b

private theorem orbit_limit {E : Type*} [MetricSpace E] {f : E → E} {K : ℝ≥0}
    (hf : ContractingWith K f) {b : E} (hb : IsFixedPt f b) (z : E) :
    Tendsto (fun n : ℕ => f^[n] z) atTop (𝓝 b) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (orbit_bound hf hb z)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg
    (show (K : ℝ) < 1 from hf.1)).mul_const (dist z b)

theorem trap_obstruction_and_recovery {E : Type*} [MetricSpace E]
    (T : SelfReinforcingTrap E) {s p : E} (hs : T.InTrap s)
    (sep : p ∉ closure {x | T.InTrap x}) (hp : IsFixedPt T.pressureStep p)
    (B : Set E) (safe : ∀ x ∈ B, ¬ T.InTrap x)
    (enter : ∀ x, T.InTrap x → T.exogenousStep x ∈ B)
    {K : ℝ≥0} {R : B → B} (hR : ContractingWith K R)
    (b : B) (hb : IsFixedPt R b) (atTarget : b.val = p) :
    (∀ L : ℝ≥0, ¬ ContractingWith L T.pressureStep) ∧
    ∀ m : ℕ, let z : B := ⟨T.exogenousStep (T.pressureStep^[m] s),
        enter _ ((delayed_exit T hs m).1)⟩
      (∀ n : ℕ, ¬ T.InTrap (R^[n] z).val ∧ dist (R^[n] z) b ≤ (K : ℝ)^n * dist z b) ∧
      Tendsto (fun n : ℕ => (R^[n] z).val) atTop (𝓝 p) ∧
      ∀ x : B, ∀ k : ℕ, 2 ≤ k → minimalPeriod R x ≠ k := by
  constructor
  · intro L hL
    exact sep (mem_closure_of_tendsto (orbit_limit hL hp s)
      (Eventually.of_forall fun n => (delayed_exit T hs n).1))
  · intro m z
    refine ⟨fun n => ⟨safe _ (R^[n] z).property, orbit_bound hR hb z n⟩, ?_,
      fun _ _ hk => contracting_no_minimalPeriod_ge_two hR hk⟩
    subst p
    exact continuous_subtype_val.continuousAt.tendsto.comp (orbit_limit hR hb z)

open MindAttributionCrueltyFluidCompensationAndSomaticBasin
open EndogenousCapacityMillstoneDebtAndHousingTransition

theorem somatic_recovery (s : CogSomaticState) (n : ℕ) :
    let z := somaticTrap.exogenousStep s
    let x := somaticTrap.pressureStep^[n] z
    x.cog - 1 = (1/2 : ℚ)^n * (z.cog - 1) ∧ x.som = 0 := by
  dsimp only
  induction n with
  | zero => simp [somaticTrap, somaticRegStep]
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ]
    constructor
    · change cogStep (1/2) 1 1 _ _ - 1 = _
      unfold cogStep
      rw [ih.2]
      linarith [ih.1]
    · exact ih.2

theorem millstone_clearance :
    0 < debtBalance (1/10) 5 20 5 ∧ debtBalance (1/10) 5 20 6 = 0 := by
  norm_num [debtBalance, debtStep, periodPayment]

theorem monotone_no_minimalPeriod_ge_two {α : Type*} [LinearOrder α] {f : α → α}
    (hf : Monotone f) (x : α) (n : ℕ) (hn : 2 ≤ n) : minimalPeriod f x ≠ n := by
  intro he
  have ret : f^[n] x = x := he ▸ isPeriodicPt_minimalPeriod f x
  have h1 : 1 ≤ n := by omega
  have fix : IsFixedPt f x := by
    rcases le_total x (f x) with h | h
    · exact le_antisymm ((hf.monotone_iterate_of_le_map h h1).trans ret.le) h
    · exact le_antisymm h (ret.ge.trans (hf.antitone_iterate_of_map_le h h1))
  have := minimalPeriod_eq_one_iff_isFixedPt.mpr fix
  omega

private theorem pressure_diff (x y : ℝ) :
    retrainingTrap.pressureStep x - retrainingTrap.pressureStep y =
      (1 + (1-x-y)/4) * (x-y) := by unfold retrainingTrap; dsimp; ring

private theorem pressure_maps {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a 1) :
    retrainingTrap.pressureStep x ∈ Set.Icc a 1 := by
  change a ≤ x + _ ∧ x + _ ≤ 1
  constructor <;> nlinarith [hx.1, hx.2, mul_nonneg (ha.trans hx.1) (sub_nonneg.mpr hx.2),
    sq_nonneg (1-x)]

def unitPressure (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨_, pressure_maps le_rfl x.property⟩

def upperPressure (x : Set.Icc (3/4 : ℝ) 1) : Set.Icc (3/4 : ℝ) 1 :=
  ⟨_, pressure_maps (by norm_num) x.property⟩

theorem millstone_trapped_expansion {x y : ℚ}
    (hx : millstoneTrap.InTrap x) (hy : millstoneTrap.InTrap y) :
    millstoneTrap.pressureStep x - millstoneTrap.pressureStep y = (11/10)*(x-y) := by
  change 50 < x at hx
  change 50 < y at hy
  change (1+1/10)*x - min 5 ((1+1/10)*x) - ((1+1/10)*y - min 5 ((1+1/10)*y)) = _
  rw [min_eq_left (by linarith : 5 ≤ (1+1/10)*x), min_eq_left (by linarith : 5 ≤ (1+1/10)*y)]
  ring

theorem ordered_trap_regimes :
    ((∀ L : ℝ≥0, ¬ ContractingWith L millstoneTrap.pressureStep) ∧
      (∀ x n, 2 ≤ n → minimalPeriod millstoneTrap.pressureStep x ≠ n)) ∧
    ((∀ L : ℝ≥0, ¬ ContractingWith L unitPressure) ∧
      IsFixedPt unitPressure 0 ∧ IsFixedPt unitPressure 1 ∧
      (0 : Set.Icc (0 : ℝ) 1) ≠ 1 ∧ ∀ x n, 2 ≤ n → minimalPeriod unitPressure x ≠ n) := by
  have step (x : ℚ) : millstoneTrap.pressureStep x = max (11/10*x-5) 0 := by
    change (1+1/10)*x - min 5 ((1+1/10)*x) = _
    rcases le_total 5 ((1+1/10)*x) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith), sub_self]
  refine ⟨⟨?_, monotone_no_minimalPeriod_ge_two ?_⟩, ?_⟩
  · intro L h
    have hdist := h.2.dist_le_mul 60 50
    rw [step, step] at hdist
    norm_num [Rat.dist_eq] at hdist
    linarith [show (L : ℝ) < 1 from h.1]
  · intro x y hxy
    rw [step, step]
    gcongr
  · have hz : IsFixedPt unitPressure 0 := Subtype.ext (by norm_num [unitPressure, retrainingTrap])
    have ho : IsFixedPt unitPressure 1 := Subtype.ext (by norm_num [unitPressure, retrainingTrap])
    refine ⟨fun L h => zero_ne_one (h.fixedPoint_unique' hz ho), hz, ho, zero_ne_one,
      monotone_no_minimalPeriod_ge_two ?_⟩
    intro x y hxy
    change retrainingTrap.pressureStep x.val ≤ retrainingTrap.pressureStep y.val
    have hd := pressure_diff y.val x.val
    nlinarith [mul_nonneg (show 0 ≤ 1+(1-y.val-x.val)/4 by linarith [x.property.2, y.property.2])
      (sub_nonneg.mpr (show x.val ≤ y.val from hxy))]

def loadedCognition (c : ℚ) : ℚ := (talkOnlyStep (1/2) 1 1 ⟨c, 1⟩).cog

theorem contraction_can_be_trap :
    let b : Set.Icc (3/4 : ℝ) 1 := ⟨1, by norm_num⟩
    ContractingWith (7/8) upperPressure ∧ retrainingTrap.InTrap b.val ∧
      (∀ x, Tendsto (fun n : ℕ => upperPressure^[n] x) atTop (𝓝 b)) ∧
    ContractingWith (1/2) loadedCognition ∧ somaticTrap.InTrap ⟨0, 1⟩ ∧
      ∀ c, Tendsto (fun n : ℕ => loadedCognition^[n] c) atTop (𝓝 0) := by
  intro b
  have hu : ContractingWith (7/8) upperPressure := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change |retrainingTrap.pressureStep x.val - retrainingTrap.pressureStep y.val| ≤
      ((7/8 : ℝ≥0) : ℝ) * |x.val-y.val|
    rw [pressure_diff, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]
    norm_num
    constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]
  have hl : ContractingWith (1/2) loadedCognition := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp [Rat.dist_eq, loadedCognition, talkOnlyStep, cogStep]
    rw [← mul_sub, abs_mul]
    norm_num
  exact ⟨hu, by norm_num [b, retrainingTrap], orbit_limit hu (Subtype.ext (by
    norm_num [b, upperPressure, retrainingTrap])), hl, by norm_num [somaticTrap],
    orbit_limit hl (by norm_num [IsFixedPt, loadedCognition, talkOnlyStep, cogStep])⟩

open CurriculumOrderingAndPrematureAutonomy NonLinearDynamicsBifurcationChaosAndSharkovsky

/-- A concrete pair shares a fixed point and contracts every pairwise distance.
Its two orders still differ on an initial state one unit below target alignment. -/
theorem curriculum_pairwise_witness (t : AgentState) :
    let F := foundationalStep t 1 (1/2) (1/4)
    let H := highStakesStep t 1 (1/2) (1/2) (1/4)
    IsFixedPt F t ∧ IsFixedPt H t ∧
    (∀ x y, l1Dist (F x) (F y) ≤ 3/4*l1Dist x y) ∧
    (∀ x y, l1Dist (H x) (H y) ≤ 3/4*l1Dist x y) ∧ ¬ Function.Commute F H := by
  intro F H
  refine ⟨foundationalStep_fixedPoint .., highStakesStep_fixedPoint .., ?_, ?_, ?_⟩
  · intro x y
    have h := (foundationalStep_is_l1_contraction y 1 (1/2) (1/4) x
      (by norm_num) (by norm_num) (by norm_num)).1
    have eqDist : l1Dist (F x) (F y) = l1Dist (foundationalStep y 1 (1/2) (1/4) x) y := by
      unfold F l1Dist foundationalStep
      dsimp only
      congr 2 <;> ring
    rw [eqDist]
    convert h using 1
    norm_num
  · intro x y
    have h := (highStakesStep_is_l1_contraction y 1 (1/2) (1/2) (1/4) x
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    have eqDist : l1Dist (H x) (H y) = l1Dist (highStakesStep y 1 (1/2) (1/2) (1/4) x) y := by
      unfold H l1Dist highStakesStep
      dsimp only
      congr 2 <;> ring
    rw [eqDist]
    convert h using 1
    norm_num
  · intro comm
    have eqn := congrArg Prod.snd (comm (t.1-1, t.2))
    dsimp [F, H, foundationalStep, highStakesStep] at eqn
    linarith

theorem contraction_can_be_trap_and_noncommuting_guardrails :
    (type_of% contraction_can_be_trap) ∧ (type_of% ordered_trap_regimes) ∧
    (type_of% @millstone_trapped_expansion) ∧ (type_of% curriculum_pairwise_witness) ∧
    (type_of% curriculum_ordering_contractive_regime_dominance) ∧
    (type_of% contractive_curriculum_ood_dominance) ∧
    (type_of% @logistic_period_two_orbit) ∧ (type_of% logistic_four_all_periods) :=
  ⟨contraction_can_be_trap, ordered_trap_regimes, @millstone_trapped_expansion,
    curriculum_pairwise_witness, curriculum_ordering_contractive_regime_dominance,
    contractive_curriculum_ood_dominance, @logistic_period_two_orbit, logistic_four_all_periods⟩


def corrected (g w x : ℝ) : ℝ := (1-w) * (x + g*x*(1-x))

/-- The secant bound is sharp at the limit of positive secants from zero. -/
theorem corrected_lipschitz_iff {g w k : ℝ} (hg : 0 ≤ g) (hw : w ≤ 1) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |corrected g w x - corrected g w y| ≤ k * |x-y|) ↔ (1-w)*(1+g) ≤ k := by
  have factor (x y : ℝ) : corrected g w x - corrected g w y =
      (1-w)*(1+g*(1-x-y))*(x-y) := by unfold corrected; ring
  constructor
  · intro h
    let C := {x : ℝ | (1-w)*(1+g*(1-x)) ≤ k}
    have closed : IsClosed C := isClosed_le (by fun_prop) continuous_const
    have sub : Set.Ioc (0 : ℝ) 1 ⊆ C := by
      intro x hx
      have bound := h x ⟨hx.1.le, hx.2⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [factor, sub_zero, sub_zero, abs_mul, abs_of_pos hx.1] at bound
      exact (le_abs_self _).trans ((mul_le_mul_iff_left₀ hx.1).mp bound)
    have hz : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    simpa [C] using closure_minimal sub closed hz
  · intro h x hx y hy
    rw [factor, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hw)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hg hx.1, mul_nonneg hg hy.1,
      mul_nonneg hg (sub_nonneg.mpr hx.2), mul_nonneg hg (sub_nonneg.mpr hy.2)]

open IsolationOverfittingAndOpenSystemReception

/-- Joint characterization of the uniform Lipschitz constant `K` on `[0, 1]` and the
equilibrium retention floor `τ` for the fresh-label fraction `w`. This equivalence holds for
every `K : ℝ≥0`, including `K ≥ 1` where strict contraction fails; see
`strict_contraction_retention_budget` for strict contraction (`K < 1`) and
`critical_boundary_subgeometric_decay` for the neutral boundary `K = 1`. -/
theorem contraction_retention_budget {g : ℝ} {η w τ : ℚ} (K : ℝ≥0)
    (hg : 0 ≤ g) (hη : 0 ≤ η) (hη1 : η < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hτ : τ ≤ 1) :
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |corrected g w x - corrected g w y| ≤ (K : ℝ) * |x-y|) ∧
      τ ≤ equilibriumFloor ((1-w)*η) w) ↔
    max (1-(K : ℝ)/(1+(g : ℝ))) ((τ*(1-η)/(1-τ*η) : ℚ) : ℝ) ≤ (w : ℝ) := by
  rw [corrected_lipschitz_iff hg (by exact_mod_cast hw1),
    DDF.UnifiedReality.QuantumAndRelativity.QuantumAIOversight.anchor_band hη hη1 hw hτ, max_le_iff]
  apply and_congr
  · rw [sub_le_comm, le_div_iff₀ (by linarith : 0 < 1+(g : ℝ))]
  · exact_mod_cast Iff.rfl

private theorem corrected_maps_unit {g w : ℝ} (hg : 0 ≤ g) (hw : w ≤ 1)
    (hbound : (1 - w) * (1 + g) ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    corrected g w x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold corrected
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  constructor
  · exact mul_nonneg h1w (add_nonneg hx.1 (mul_nonneg (mul_nonneg hg hx.1) hx1))
  · have hle : x + g * x * (1 - x) ≤ (1 + g) * x := by
      nlinarith [mul_nonneg hg (sq_nonneg x)]
    calc
      (1 - w) * (x + g * x * (1 - x)) ≤ (1 - w) * ((1 + g) * x) :=
        mul_le_mul_of_nonneg_left hle h1w
      _ = ((1 - w) * (1 + g)) * x := by ring
      _ ≤ 1 * 1 := mul_le_mul hbound hx.2 hx.1 zero_le_one
      _ = 1 := one_mul 1

/-- Under the strict contraction requirement `K < 1`, satisfying the joint fresh-label budget
certifies that `corrected g w` restricts to a genuine `ContractingWith K` self-map of `[0, 1]`
whose every orbit remains in `[0, 1]` and decays exponentially to `0` at rate `(K : ℝ) ^ n`,
while maintaining the equilibrium retention floor `τ`. -/
theorem strict_contraction_retention_budget {g : ℝ} {η w τ : ℚ} (K : ℝ≥0)
    (hK : K < 1) (hg : 0 ≤ g) (hη : 0 ≤ η) (hη1 : η < 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hτ : τ ≤ 1)
    (hbudget : max (1 - (K : ℝ) / (1 + g)) ((τ * (1 - η) / (1 - τ * η) : ℚ) : ℝ) ≤ (w : ℝ)) :
    (∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      (∀ x, (f x).val = corrected g w x.val) ∧ ContractingWith K f) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      (corrected g w)^[n] x ∈ Set.Icc (0 : ℝ) 1 ∧
      (corrected g w)^[n] x ≤ (K : ℝ) ^ n * x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (corrected g w)^[n] x) atTop (𝓝 0)) ∧
    τ ≤ equilibriumFloor ((1 - w) * η) w := by
  have hw1R : (w : ℝ) ≤ 1 := by exact_mod_cast hw1
  obtain ⟨hlip, hret⟩ := (contraction_retention_budget K hg hη hη1 hw hw1 hτ).mpr hbudget
  have hK1 : (K : ℝ) < 1 := hK
  have hbound : (1 - (w : ℝ)) * (1 + g) ≤ 1 :=
    ((corrected_lipschitz_iff hg hw1R).mp hlip).trans hK1.le
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨corrected g w x.val, corrected_maps_unit hg hw1R hbound x.property⟩
  have hf : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa only [Subtype.dist_eq, Real.dist_eq] using hlip x.val x.property y.val y.property
  have hz0 : IsFixedPt f ⟨0, le_rfl, zero_le_one⟩ :=
    Subtype.ext (by simp [f, corrected])
  have hiter : ∀ (x : Set.Icc (0 : ℝ) 1) (n : ℕ),
      (f^[n] x).val = (corrected g w)^[n] x.val := by
    intro x n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact congrArg (corrected g w) ih
  refine ⟨⟨f, fun _ => rfl, hf⟩, ?_, ?_, hret⟩
  · intro x hx n
    let x' : Set.Icc (0 : ℝ) 1 := ⟨x, hx⟩
    have hmem : (corrected g w)^[n] x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hiter x' n]
      exact (f^[n] x').property
    have hdist := orbit_bound hf hz0 x' n
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hiter x' n] at hdist
    dsimp only [x'] at hdist
    simp only [sub_zero, abs_of_nonneg hmem.1, abs_of_nonneg hx.1] at hdist
    exact ⟨hmem, hdist⟩
  · intro x hx
    let x' : Set.Icc (0 : ℝ) 1 := ⟨x, hx⟩
    have hlim := continuous_subtype_val.continuousAt.tendsto.comp (orbit_limit hf hz0 x')
    simpa only [Function.comp_def, hiter x'] using hlim

/-- At the exact neutral threshold `K = 1` (`w = g / (1 + g)` for `0 < g`), `corrected g w`
has sharp Lipschitz constant `1` and fails to be a contraction on `[0, 1]`, yet every orbit
on `[0, 1]` still converges to `0` at exact subgeometric `Θ(1 / n)` speed. -/
theorem critical_boundary_subgeometric_decay {g : ℝ} (hg : 0 < g) :
    let w := g / (1 + g)
    (∀ k : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |corrected g w x - corrected g w y| ≤ k * |x - y|) ↔ 1 ≤ k) ∧
    (∀ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      (∀ x, (f x).val = corrected g w x.val) → ∀ K : ℝ≥0, ¬ ContractingWith K f) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      (corrected g w)^[n] x ∈ Set.Icc (0 : ℝ) 1 ∧
      x / (1 + (n : ℝ) * g * x) ≤ (corrected g w)^[n] x ∧
      (corrected g w)^[n] x ≤ (1 + g) * x / (1 + g + (n : ℝ) * g * x) ∧
      (corrected g w)^[n] x ≤ (1 + g) / (1 + g + (n : ℝ) * g * x)) ∧
    (∀ n : ℕ, (corrected g w)^[n] 1 ≤ (1 + g) / (1 + ((n : ℝ) + 1) * g)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (corrected g w)^[n] x) atTop (𝓝 0)) := by
  intro w
  have h1g : 0 < 1 + g := by linarith
  have hw0 : 0 ≤ w := div_nonneg hg.le h1g.le
  have hw1 : w ≤ 1 := (div_le_one h1g).mpr (by linarith)
  have hfactor : (1 - w) * (1 + g) = 1 := by
    dsimp [w]
    field_simp
    ring
  have hlip : ∀ k : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |corrected g w x - corrected g w y| ≤ k * |x - y|) ↔ 1 ≤ k := by
    intro k
    rw [corrected_lipschitz_iff hg.le hw1, hfactor]
  have hstep : ∀ y : ℝ, corrected g w y = y * (1 - w * y) := by
    intro y
    unfold corrected
    dsimp [w]
    field_simp
    ring
  have horbit : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      (corrected g w)^[n] x ∈ Set.Icc (0 : ℝ) 1 ∧
      x / (1 + (n : ℝ) * g * x) ≤ (corrected g w)^[n] x ∧
      (corrected g w)^[n] x ≤ (1 + g) * x / (1 + g + (n : ℝ) * g * x) := by
    intro x hx n
    induction n with
    | zero =>
      refine ⟨hx, ?_, ?_⟩
      · simp
      · have hne : 1 + g ≠ 0 := h1g.ne'
        simp [mul_div_cancel_left₀ x hne]
    | succ n ih =>
      obtain ⟨hmem, hlo, hhi⟩ := ih
      rw [iterate_succ_apply']
      generalize (corrected g w)^[n] x = y at hmem hlo hhi ⊢
      have hmem' : corrected g w y ∈ Set.Icc (0 : ℝ) 1 :=
        corrected_maps_unit hg.le hw1 hfactor.le hmem
      rw [hstep] at hmem' ⊢
      refine ⟨hmem', ?_, ?_⟩
      · let B : ℝ := x / (1 + (n : ℝ) * g * x)
        have hx0 : 0 ≤ x := hx.1
        have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hmem.2
        have hden : 0 < 1 + (n : ℝ) * g * x := by positivity
        have hden1 : 0 < 1 + ((n + 1 : ℕ) : ℝ) * g * x := by positivity
        have hB0 : 0 ≤ B := div_nonneg hx0 hden.le
        have hB1 : B ≤ 1 := (div_le_one hden).mpr (by nlinarith [hx.2, mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hg.le hx0)])
        have h1gB : 0 < 1 + g * B := by nlinarith
        have h1gB_eq : 1 + g * B = (1 + ((n + 1 : ℕ) : ℝ) * g * x) / (1 + (n : ℝ) * g * x) := by
          dsimp [B]
          rw [Nat.cast_succ]
          field_simp [hden.ne']
          ring
        have hBnext : x / (1 + ((n + 1 : ℕ) : ℝ) * g * x) = B / (1 + g * B) := by
          rw [h1gB_eq]
          dsimp [B]
          rw [div_div_div_cancel_right₀ hden.ne']
        rw [hBnext, div_le_iff₀ h1gB]
        have hkey : (1 + g) * B ≤ y * (1 + g - g * y) * (1 + g * B) := by
          have hid : y * (1 + g - g * y) * (1 + g * B) - (1 + g) * B =
              (1 - y) * g ^ 2 * B ^ 2 + (y - B) + g * (1 + g * B) * (1 - y) * (y - B) := by ring
          have ht1 : 0 ≤ (1 - y) * g ^ 2 * B ^ 2 := by positivity
          have ht2 : 0 ≤ y - B := sub_nonneg.mpr hlo
          have ht3 : 0 ≤ g * (1 + g * B) * (1 - y) * (y - B) :=
            mul_nonneg (mul_nonneg (mul_nonneg hg.le h1gB.le) hy1) ht2
          linarith
        have hrewrite : (1 + g) * (y * (1 - w * y) * (1 + g * B)) =
            y * (1 + g - g * y) * (1 + g * B) := by
          dsimp [w]
          field_simp [h1g.ne']
        nlinarith
      · let A : ℝ := (1 + g) * x / (1 + g + (n : ℝ) * g * x)
        have hx0 : 0 ≤ x := hx.1
        have hden : 0 < 1 + g + (n : ℝ) * g * x := by positivity
        have hden1 : 0 < 1 + g + ((n + 1 : ℕ) : ℝ) * g * x := by positivity
        have hA0 : 0 ≤ A := div_nonneg (mul_nonneg h1g.le hx0) hden.le
        have h1wA : 0 < 1 + w * A := by positivity
        have h1wA_eq : 1 + w * A = (1 + g + ((n + 1 : ℕ) : ℝ) * g * x) / (1 + g + (n : ℝ) * g * x) := by
          dsimp [A, w]
          rw [Nat.cast_succ]
          field_simp [h1g.ne', hden.ne']
          ring
        have hAnext : (1 + g) * x / (1 + g + ((n + 1 : ℕ) : ℝ) * g * x) = A / (1 + w * A) := by
          rw [h1wA_eq]
          dsimp [A]
          rw [div_div_div_cancel_right₀ hden.ne']
        rw [hAnext, le_div_iff₀ h1wA]
        have hid : A - y * (1 - w * y) * (1 + w * A) =
            (A - y) * ((w * y - 1 / 2) ^ 2 + 3 / 4) + w ^ 2 * y ^ 3 := by ring
        have ht1 : 0 ≤ (A - y) * ((w * y - 1 / 2) ^ 2 + 3 / 4) :=
          mul_nonneg (sub_nonneg.mpr hhi) (by positivity)
        have ht2 : 0 ≤ w ^ 2 * y ^ 3 := mul_nonneg (sq_nonneg w) (pow_nonneg hmem.1 3)
        linarith
  refine ⟨hlip, ?_, ?_, ?_, ?_⟩
  · intro f hfeq K hK
    have hKlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |corrected g w x - corrected g w y| ≤ (K : ℝ) * |x - y| := by
      intro x hx y hy
      have hd := hK.2.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
      simpa only [Subtype.dist_eq, Real.dist_eq, hfeq] using hd
    have h1K : (1 : ℝ) ≤ (K : ℝ) := (hlip (K : ℝ)).mp hKlip
    exact not_lt.mpr h1K hK.1
  · intro x hx n
    obtain ⟨hmem, hlo, hhi⟩ := horbit x hx n
    have hx0 : 0 ≤ x := hx.1
    have hden : 0 < 1 + g + (n : ℝ) * g * x := by positivity
    have hhi2 : (1 + g) * x / (1 + g + (n : ℝ) * g * x) ≤ (1 + g) / (1 + g + (n : ℝ) * g * x) :=
      div_le_div_of_nonneg_right (by nlinarith [hx.2]) hden.le
    exact ⟨hmem, hlo, hhi, hhi.trans hhi2⟩
  · intro n
    have h1 := (horbit 1 ⟨zero_le_one, le_rfl⟩ n).2.2
    rw [mul_one, mul_one, show 1 + g + (n : ℝ) * g = 1 + ((n : ℝ) + 1) * g by ring] at h1
    exact h1
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · have hzero : ∀ n : ℕ, (corrected g w)^[n] 0 = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply', ih]; simp [corrected]
      simp_rw [hzero]
      exact tendsto_const_nhds
    · apply squeeze_zero (fun n => (horbit x hx n).1.1) (fun n => (horbit x hx n).2.2)
      have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (g * x)) atTop atTop :=
        Tendsto.atTop_mul_const (mul_pos hg hxpos) tendsto_natCast_atTop_atTop
      have hdenom : Tendsto (fun n : ℕ => (1 + g) + (n : ℝ) * g * x) atTop atTop := by
        simpa only [mul_assoc] using tendsto_atTop_add_const_left atTop (1 + g) hmul
      exact tendsto_const_nhds.div_atTop hdenom

/-- Inside DDF's admissible retraining parameter domain (`0 < u < 1`, `0 < γ ≤ 1`, `g = γ * u`,
`0 ≤ w ≤ 1`), the effective growth factor `(1 - w) * (1 + g)` satisfies `(1 - w) * (1 + g) < 2 < 3`,
staying strictly below the logistic period-2 bifurcation window `3 < r`, and `corrected g w`
restricts to a monotone self-map of `[0, 1]` with no periodic orbit of minimal period `≥ 2`. -/
theorem retraining_domain_below_period_two_window {u γ w : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let g := γ * u
    g < 1 ∧
    (1 - w) * (1 + g) < 2 ∧
    (2 : ℝ) < 3 ∧
    (w < 1 → ¬ ∃ x : ℝ, minimalPeriod (logistic ((1 - w) * (1 + g))) x = 2) ∧
    (∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      (∀ x, (f x).val = corrected g w x.val) ∧
      Monotone f ∧
      ∀ x n, 2 ≤ n → minimalPeriod f x ≠ n) := by
  intro g
  have hg0 : 0 < g := mul_pos hγ0 hu0
  have hg1 : g < 1 := by
    have : γ * u ≤ 1 * u := mul_le_mul_of_nonneg_right hγ1 hu0.le
    linarith
  have hlt2 : (1 - w) * (1 + g) < 2 := by nlinarith
  have hlt3 : (1 - w) * (1 + g) < 3 := by linarith
  have hmaps : ∀ x ∈ Set.Icc (0 : ℝ) 1, corrected g w x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    unfold corrected
    have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hinner0 : 0 ≤ x + g * x * (1 - x) :=
      add_nonneg hx.1 (mul_nonneg (mul_nonneg hg0.le hx.1) hx1)
    have hinner1 : x + g * x * (1 - x) ≤ 1 := by
      have hfac : 1 - (x + g * x * (1 - x)) = (1 - x) * (1 - g * x) := by ring
      have hgx : g * x ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [mul_nonneg hx1 (sub_nonneg.mpr hgx)]
    exact ⟨mul_nonneg h1w hinner0, by nlinarith⟩
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x => ⟨corrected g w x.val, hmaps x.val x.property⟩
  have hmono : Monotone f := by
    intro x y hxy
    change corrected g w x.val ≤ corrected g w y.val
    have hdiff : corrected g w y.val - corrected g w x.val =
        (1 - w) * (1 + g * (1 - y.val - x.val)) * (y.val - x.val) := by
      unfold corrected; ring
    have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have hslope : 0 ≤ 1 + g * (1 - y.val - x.val) := by
      nlinarith [x.property.2, y.property.2]
    have hdx : 0 ≤ y.val - x.val := sub_nonneg.mpr hxy
    have hnn := mul_nonneg (mul_nonneg h1w hslope) hdx
    linarith
  refine ⟨hg1, hlt2, by norm_num, ?_, ⟨f, fun _ => rfl, hmono, monotone_no_minimalPeriod_ge_two hmono⟩⟩
  intro hwl
  have hrpos : 0 < (1 - w) * (1 + g) := mul_pos (sub_pos.mpr hwl) (by linarith)
  rw [logistic_period_two_iff hrpos]
  linarith

theorem worked_fresh_correction :
    (∀ k : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |corrected (1/4) (3/4) x - corrected (1/4) (3/4) y| ≤ k * |x-y|) ↔ 5/16 ≤ k) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      (corrected (1/4) (3/4))^[n] (retrainingTrap.exogenousStep x) ≤ (5/16)^n / 4) ∧
    corrected (1/4) (1/5) 1 = 4/5 ∧ retrainingTrap.InTrap (corrected (1/4) (1/5) 1) := by
  refine ⟨fun k => ?_, ?_, by norm_num [corrected], by norm_num [corrected, retrainingTrap]⟩
  · rw [corrected_lipschitz_iff (by norm_num) (by norm_num)]
    norm_num
  · intro x hx n
    have init := pressure_maps (a := 0) le_rfl hx
    have orbit (j : ℕ) : let z := (corrected (1/4) (3/4))^[j] (retrainingTrap.exogenousStep x)
                         0 ≤ z ∧ z ≤ (5/16)^j / 4 ∧ z ≤ 1 := by
      induction j with
      | zero =>
        change 0 ≤ (1-3/4)*retrainingTrap.pressureStep x ∧
          (1-3/4)*retrainingTrap.pressureStep x ≤ (5/16)^0/4 ∧
          (1-3/4)*retrainingTrap.pressureStep x ≤ 1
        refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith [init.1, init.2]
      | succ j ih =>
        dsimp only at ih ⊢
        rw [iterate_succ_apply', pow_succ]
        generalize (corrected (1/4) (3/4))^[j] (retrainingTrap.exogenousStep x) = z at *
        have hz := pressure_maps (a := 0) le_rfl (show z ∈ Set.Icc (0 : ℝ) 1 from ⟨ih.1, ih.2.2⟩)
        change 0 ≤ (1-3/4)*retrainingTrap.pressureStep z ∧ _
        refine ⟨by linarith [hz.1], ?_, ?_⟩
        · unfold corrected
          nlinarith [ih.2.1, sq_nonneg z]
        · change (1-3/4)*retrainingTrap.pressureStep z ≤ 1
          linarith [hz.2]
    exact (orbit n).2.1


open DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS
open DDF.DeepReality.AlgorithmicGameTheoryPriceOfAnarchy
open StochasticDominanceAndRiskAverseWelfare BayesianPersuasionKamenicaGentzkow
open MechanismDesignMyersonRevenueEquivalence DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
open DDF.Economics.MechanismDesignAndIncentiveCompatibility (HighestBidRule)
open ConcurrentDualAxisDiscernmentAndCorporateEquilibria

def spreadPrior (g : Dilemma) : Belief :=
  ⟨cooperationSpread.leftShare (dilemmaGrid g), (cooperationSpread.leftShare_pos _).le,
    by linarith [cooperationSpread.rightShare_pos (dilemmaGrid g)]⟩

def cost (q : Belief) : ℝ := Pigou.network.socialCost (Pigou.splitFlow q.val)
def pay (R : HighestBidRule Bool) (i : Bool) (q : Belief) : ℝ := secondPayment R i q.val

/-- Exact posterior-variance pricing identities for quadratic payoffs: Pigou routing cost
`cost q = 1 - q + q ^ 2` and the uniform-rival auction interim payment `pay R i q = q ^ 2 / 2`
(corresponding to the affine allocation `x v = v`). This `1 / 2 * posteriorVariance` law is
specific to affine allocations / quadratic interim payments; see
`nonquadratic_myerson_breaks_variance_pricing` for an explicit non-quadratic Myerson
counterexample. -/
private theorem pricing_identity (R : HighestBidRule Bool) (i : Bool) (μ : Belief)
    {S : Type*} [Fintype S] (π : Experiment S) (τ : PosteriorLaw S) (hi : Induces μ π τ) :
    posteriorVariance μ τ = τ.expect cost - cost μ ∧
    posteriorVariance μ τ = 2 * (τ.expect (pay R i) - pay R i μ) := by
  have h := persuasion_auction_pigou_variance_identity R i μ π τ hi
  unfold cost pay
  constructor <;> linarith only [h.2.2.2.1, h.2.2.2.2.2.1]

private theorem split_variance (μ : Belief) {S : Type*} [Fintype S] (τ : PosteriorLaw S)
    (hm : τ.mean = μ.val) :
    posteriorVariance μ τ + τ.expect (fun q => q.val*(1-q.val)) = μ.val*(1-μ.val) := by
  unfold posteriorVariance PosteriorLaw.expect
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ s, ((1-2*μ.val)*(τ.weights.mass s * (τ.belief s).val) +
          τ.weights.mass s * μ.val^2) := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (1-2*μ.val)*τ.mean + μ.val^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, τ.weights.total, one_mul]
      rfl
    _ = _ := by rw [hm]; ring

/-- Disclosure pricing at the cooperation-spread prior. The `1 / 2 * posteriorVariance` payment
premium and `posteriorVariance` routing-cost premium are scoped to affine allocations and
quadratic payoffs (`pay R i q = q ^ 2 / 2` and `cost q = 1 - q + q ^ 2`); general non-quadratic
Myerson mechanisms depend on higher moments, as certified by
`nonquadratic_myerson_breaks_variance_pricing`. -/
theorem spread_disclosure_pricing (g : Dilemma) (R : HighestBidRule Bool) (i : Bool)
    {S : Type*} [Fintype S] (π : Experiment S) (τ : PosteriorLaw S)
    (hi : Induces (spreadPrior g) π τ) :
    let μ := spreadPrior g
    let D := g.T - g.P
    let Q := cooperationSpread.lottery (dilemmaGrid g)
    μ.val = cooperationSpread.leftShare (dilemmaGrid g) ∧ μ.val = (g.T-g.R)/D ∧
    (∀ u : ℝ → ℝ, expectedUtility (dilemmaGrid g) Q u =
      (fullDisclosureLaw μ).expect (fun q => u (g.T-D*q.val))) ∧
    (g.T-g.R)*(g.R-g.P) = D^2*(posteriorVariance μ τ + τ.expect (fun q => q.val*(1-q.val))) ∧
    posteriorVariance μ τ = τ.expect cost - cost μ ∧
    posteriorVariance μ τ = 2*(τ.expect (pay R i) - pay R i μ) ∧
    ∀ d : ℝ, d < 1 → (ESS (binaryPayoff (g.tftDefect d)) 1 ↔ μ.val < d) := by
  intro μ D Q
  have hμ : μ.val = (g.T-g.R)/D := rfl
  have hD : D ≠ 0 := (sub_pos.mpr (g.reward.trans g.temptation)).ne'
  have hmean := (bayes_plausible_iff_signal_exists μ τ).2 ⟨π, hi⟩
  obtain ⟨hc, hp⟩ := pricing_identity R i μ π τ hi
  refine ⟨rfl, hμ, ?_, ?_, hc, hp, fun d hd => ?_⟩
  · intro u
    change expectedUtility _ (cooperationSpread.lottery _) _ = _
    rw [ElementarySpread.expectedUtility_lottery]
    have base : expectedUtility (dilemmaGrid g) (cooperateLottery 1) u = u g.R := by
      simp [expectedUtility, cooperateLottery, dilemmaGrid, Fin.sum_univ_four]
    rw [base]
    change u g.R + 1*(μ.val*u g.P + (1-μ.val)*u g.T - u g.R) = _
    simp [fullDisclosureLaw, binaryLaw, binaryRow, PosteriorLaw.expect, D]
  · rw [split_variance μ τ hmean, hμ]
    field_simp [hD]
    dsimp [D]
    ring
  · exact ((replicator_pac_stochastic_dominance_frontier.2.1 g).2.2.2.2.1 hd)

/-- Explicit non-quadratic Myerson counterexample showing that the `1 / 2 * posteriorVariance`
disclosure pricing identity does not extend beyond affine allocations / quadratic payoffs.
For the quadratic monotone allocation `x v = v ^ 2` on `[0, 1]`, Myerson's payment formula gives
the cubic payment rule `t v = 2 * v ^ 3 / 3`. Two explicit Bayes-plausible discrete posterior
laws at prior `μ = 1 / 2` share the exact same mean `1 / 2` and exact same variance `1 / 8`,
yet yield strictly different Myerson payment premiums `5 / 48 ≠ 7 / 48`. -/
theorem nonquadratic_myerson_breaks_variance_pricing :
    let x : ℝ → ℝ := fun v => v ^ 2
    let t : ℝ → ℝ := fun v => 2 * v ^ 3 / 3
    let μ : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
    let τ₁ : PosteriorLaw Bool :=
      binaryLaw ⟨2 / 3, by norm_num, by norm_num⟩
        ⟨0, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩
    let τ₂ : PosteriorLaw Bool :=
      binaryLaw ⟨1 / 3, by norm_num, by norm_num⟩
        ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
    IncentiveCompatibleOn (Set.Icc 0 1) x t ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, t v = v * x v - utility x t 0 - ∫ u in (0 : ℝ)..v, x u) ∧
    (∃ exp₁ : Experiment Bool, Induces μ exp₁ τ₁) ∧
    (∃ exp₂ : Experiment Bool, Induces μ exp₂ τ₂) ∧
    τ₁.mean = 1 / 2 ∧ τ₂.mean = 1 / 2 ∧
    posteriorVariance μ τ₁ = 1 / 8 ∧ posteriorVariance μ τ₂ = 1 / 8 ∧
    τ₁.expect (fun q => t q.val) - t μ.val = 5 / 48 ∧
    τ₂.expect (fun q => t q.val) - t μ.val = 7 / 48 ∧
    τ₁.expect (fun q => t q.val) - t μ.val ≠ τ₂.expect (fun q => t q.val) - t μ.val ∧
    ¬ ∃ f : ℝ → ℝ → ℝ, ∀ {S : Type} [Fintype S] (sig : Experiment S) (τ : PosteriorLaw S),
      Induces μ sig τ → τ.expect (fun q => t q.val) - t μ.val = f τ.mean (posteriorVariance μ τ) := by
  intro x t μ τ₁ τ₂
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmono : MonotoneOn x (Set.Icc 0 1) := by
    intro a ha b hb hab
    dsimp [x]
    nlinarith [ha.1, hb.1]
  have hpay_id : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      t v = v * x v - utility x t 0 - ∫ u in (0 : ℝ)..v, x u := by
    intro v _
    dsimp [x, t, utility]
    rw [integral_pow]
    ring
  have hic : IncentiveCompatibleOn (Set.Icc 0 1) x t :=
    (myerson_characterization h0mem).mpr ⟨hmono, hpay_id⟩
  have hmyerson : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      t v = v * x v - utility x t 0 - ∫ u in (0 : ℝ)..v, x u := by
    intro v hv
    have hsub : Set.uIcc 0 v ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hv.1]
      exact Set.Icc_subset_Icc_right hv.2
    exact myerson_payment hic hsub
  have hm₁ : τ₁.mean = 1 / 2 := by
    norm_num [τ₁, PosteriorLaw.mean, PosteriorLaw.expect, binaryLaw, binaryRow, Fintype.sum_bool]
  have hm₂ : τ₂.mean = 1 / 2 := by
    norm_num [τ₂, PosteriorLaw.mean, PosteriorLaw.expect, binaryLaw, binaryRow, Fintype.sum_bool]
  have hexp₁ : ∃ exp₁ : Experiment Bool, Induces μ exp₁ τ₁ :=
    (bayes_plausible_iff_signal_exists μ τ₁).mp (by simpa [μ] using hm₁)
  have hexp₂ : ∃ exp₂ : Experiment Bool, Induces μ exp₂ τ₂ :=
    (bayes_plausible_iff_signal_exists μ τ₂).mp (by simpa [μ] using hm₂)
  have hv₁ : posteriorVariance μ τ₁ = 1 / 8 := by
    norm_num [μ, τ₁, posteriorVariance, PosteriorLaw.expect, binaryLaw, binaryRow, Fintype.sum_bool]
  have hv₂ : posteriorVariance μ τ₂ = 1 / 8 := by
    norm_num [μ, τ₂, posteriorVariance, PosteriorLaw.expect, binaryLaw, binaryRow, Fintype.sum_bool]
  have hp₁ : τ₁.expect (fun q => t q.val) - t μ.val = 5 / 48 := by
    norm_num [μ, τ₁, t, PosteriorLaw.expect, binaryLaw, binaryRow, Fintype.sum_bool]
  have hp₂ : τ₂.expect (fun q => t q.val) - t μ.val = 7 / 48 := by
    norm_num [μ, τ₂, t, PosteriorLaw.expect, binaryLaw, binaryRow, Fintype.sum_bool]
  have hne : τ₁.expect (fun q => t q.val) - t μ.val ≠ τ₂.expect (fun q => t q.val) - t μ.val := by
    rw [hp₁, hp₂]
    norm_num
  refine ⟨hic, hmyerson, hexp₁, hexp₂, hm₁, hm₂, hv₁, hv₂, hp₁, hp₂, hne, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨exp₁, h₁⟩ := hexp₁
  obtain ⟨exp₂, h₂⟩ := hexp₂
  have e₁ := hf exp₁ τ₁ h₁
  have e₂ := hf exp₂ τ₂ h₂
  rw [hm₁, hv₁, hp₁] at e₁
  rw [hm₂, hv₂, hp₂] at e₂
  linarith

theorem capture_cutoff_iff {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → RoleTuple)
    (h₀ : ℝ) (w r share : Fin n → ℝ) (access secrecy : Bool) (msg : String)
    (R : HighestBidRule Bool) (i : Bool) (μ : Belief) {S : Type*} [Fintype S]
    (π : Experiment S) (τ : PosteriorLaw S) (hi : Induces μ π τ) :
    let subsidy := fun j => share j * (τ.expect (pay R i) - pay R i μ)
    let G := captureGame roles h₀ w r subsidy access secrecy msg
    (¬ IsPureNash G allComply) ↔
    ∃ j, 2*(r j - w j*(h₀*(2*(n : ℝ)-1))) < share j * posteriorVariance μ τ := by
  classical
  dsimp only
  rw [captureGame_allComply_isPureNash_iff hn, not_forall]
  have hpay := (persuasion_auction_pigou_variance_identity R i μ π τ hi).2.2.2.2.2.1
  have hvar : posteriorVariance μ τ = 2 * (τ.expect (pay R i) - pay R i μ) := by
    unfold pay
    linarith only [hpay]
  apply exists_congr
  intro j
  rw [not_le, hvar]
  constructor <;> intro h <;> linarith


open MultiContextFormationAndOODGeneralization GridPhaseSynchronizationAndFaultCurrent
open DDF.DeepReality.OptimalControlAndBellmanOptimality
open DDF.Economics.DebtUsuryAndJubileeResetDynamics
open DDF.Biology.EcosystemTrophicNetworksAndResilience

def ood (t s : AgentState) : ℚ :=
  absLoss (linearPolicy feat2 (stateWeights t)) oodCtx2
    (linearPolicy feat2 (stateWeights s) oodCtx2)

def stock (n : ℕ) : ℝ :=
  let M : AlleeModel := ⟨1, 20, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  M.step^[n] 9

/-- Each period earns the curriculum cash increment and pays the phase-dependent fault loss. -/
def redemptionControl (cash g V θ : ℝ) : ControlSystem Unit Unit :=
  faultPenalizedControl ⟨fun _ _ => (), fun _ _ => cash, fun _ => 0⟩ g V 0 (fun _ => θ)

def redeem (cash : ℝ) (β : ℝ≥0) (hb : β < 1) (g V θ : ℝ) : ℝ :=
  let M := redemptionControl cash g V θ
  (bellman_backup_contracting M hb).fixedPoint (M.backup β) ()

theorem redeem_eq (cash : ℝ) (β : ℝ≥0) (hb : β < 1) (g V θ : ℝ) :
    redeem cash β hb g V θ = (cash - faultPower g V θ V 0)/(1-(β : ℝ)) := by
  let M := redemptionControl cash g V θ
  let val := (bellman_backup_contracting M hb).fixedPoint (M.backup β)
  have hfix : M.backup β val = val := (bellman_backup_contracting M hb).fixedPoint_isFixedPt
  have hs := congrFun hfix ()
  have eqn : cash - faultPower g V θ V 0 + β * val () = val () := by
    simpa [M, ControlSystem.backup, ControlSystem.score, redemptionControl,
      faultPenalizedControl, Finset.univ_unique] using hs
  change val () = _
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr (show (β : ℝ) < 1 from hb)))).2
  linarith

theorem robust_curriculum_redemption (t s : AgentState) (a u v h ρ μ k : ℚ)
    (ha : 0 < a) (hh : 0 < h) (hv : 0 < v) (hvu : v < u) (hau : a*u < 1)
    (hk : 0 < k) (hkρ : k < ρ) (hhρ : h*ρ < 1) (hμ : 0 < h*μ) (hμ1 : h*μ < 1)
    (hs : s.1 < t.1) (ht : t.2 ≤ s.2) (price : ℝ) {r g V : ℝ}
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hV : 0 ≤ V) (β : ℝ≥0) (hb : β < 1) (n : ℕ) :
    let st := stagedSchedule t a u v h ρ μ k s
    let rv := reversedSchedule t a u v h ρ μ k s
    let cash := price * ((ood t rv - ood t st : ℚ) : ℝ)
    let G := h*a*k*(u-v)*(t.1-s.1)
    ((∀ θ : ℝ, ∃ p : ℕ → ℝ, (∀ j, p j ≤ stock j) ∧
      debt r 170 p n ≤ redeem cash β hb g V θ) ↔
      (1-(β : ℝ))*debt r 170 stock n + 4*g*V^2 ≤ price*(G : ℝ)) ∧
    70/11 + (n : ℝ)*(r*(70/11)) ≤ debt r 170 stock n := by
  intro st rv cash G
  have gap : ood t rv - ood t st = G :=
    (contractive_curriculum_ood_dominance t a u v h ρ μ k s
      ha hh hv hvu hau hk hkρ hhρ hμ hμ1 hs ht).1
  have cashEq : cash = price*(G : ℝ) := by dsimp only [cash]; rw [gap]
  have denom : 0 < 1-(β : ℝ) := sub_pos.mpr hb
  obtain ⟨bound, _, peak⟩ := antiphase_fault_power_max hg hV hV 0
  have worst : faultPower g V Real.pi V 0 = 4*g*V^2 := by
    simpa [pow_two, mul_assoc] using peak rfl
  refine ⟨⟨?_, ?_⟩, pulse_funded_debt_floor hr stock (fun _ => le_rfl) n⟩
  · intro hall
    obtain ⟨p, cap, ok⟩ := hall Real.pi
    have minDebt := debt_comparison (initial := 170) (r := r) (by linarith) n
      (fun j _ => cap j)
    rw [redeem_eq, worst, cashEq] at ok
    have := (le_div_iff₀ denom).mp (minDebt.trans ok)
    linarith
  · intro enough θ
    refine ⟨stock, fun _ => le_rfl, ?_⟩
    rw [redeem_eq, cashEq, le_div_iff₀ denom]
    have cap : faultPower g V θ V 0 ≤ 4*g*V^2 := by
      simpa [zero_add, worst] using bound θ
    linarith


def wave5DynamicalPhasesTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W5DYN.SEPARATION"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``delayed_exit).toString
      targetConsequenceName := (``trap_obstruction_and_recovery).toString
      kind := .forbids
      eliminates := ["Global contraction to a fixed point separated from a pressure-closed trap"]
      pricesOrShapes := "Any finite intervention delay leaves the recovery rate valid from the new entry point."
      leavesOpen := "The size of the initial recovery distance."
      regime := "Metric state space with an invariant safe basin." },
    { bridgeId := "XFER.W5DYN.ORDER"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r6_organismicGoal
      sourceLawName := (``monotone_no_minimalPeriod_ge_two).toString
      targetConsequenceName := (``ordered_trap_regimes).toString
      kind := .forbids
      eliminates := ["Nontrivial periodic orbits in either ordered pressure model"]
      pricesOrShapes := "Order constrains recurrence even when contraction fails."
      leavesOpen := "Unbounded growth in the debt model."
      regime := "Rational balances and contamination on the unit interval." },
    { bridgeId := "XFER.W5DYN.ENDPOINT"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``contraction_can_be_trap).toString
      targetConsequenceName := (``contraction_can_be_trap_and_noncommuting_guardrails).toString
      kind := .leavesOpen
      eliminates := ["Inferring escape from convergence alone"]
      pricesOrShapes := "The upper contamination interval and fixed somatic load each contract to a trapped endpoint."
      leavesOpen := "The desirability of the fixed point and the order of curriculum steps."
      regime := "Invariant intervals and the fixed-load cognitive coordinate." },
    { bridgeId := "XFER.W5DYN.LABELS"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``corrected_lipschitz_iff).toString
      targetConsequenceName := (``contraction_retention_budget).toString
      kind := .prices
      eliminates := ["Fresh-label fractions below either necessary threshold"]
      pricesOrShapes := "The larger of the secant and retention thresholds is sufficient."
      leavesOpen := "Choices of the desired contraction factor and retention floor."
      regime := "Unit-interval rates with nonnegative gain and retention below one." },
    { bridgeId := "XFER.W5DYN.DISCLOSURE"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``cooperationSpread_leftShare_eq_tft_threshold).toString
      targetConsequenceName := (``spread_disclosure_pricing).toString
      kind := .shapes
      eliminates := ["Treating the two endpoint weights as free parameters"]
      pricesOrShapes := "The spread fixes the disclosure prior and divides variance into resolved and residual risk."
      leavesOpen := "The intermediate experiment chosen at that prior."
      regime := "Ordered dilemma payoffs and finite induced posterior laws." },
    { bridgeId := "XFER.W5DYN.CAPTURE"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r8_moralObligation
      sourceLawName := (``persuasion_auction_pigou_variance_identity).toString
      targetConsequenceName := (``capture_cutoff_iff).toString
      kind := .prices
      eliminates := ["Destabilization through a deviation that only ties compliance"]
      pricesOrShapes := "A strict officer-specific subsidy threshold characterizes loss of the compliance equilibrium."
      leavesOpen := "The identity of the officer who first crosses the threshold."
      regime := "Binary office actions with at least two officers." },
    { bridgeId := "XFER.W5DYN.SOLVENCY"
      sourceNode := .r5_developmentalEndpoint
      targetNode := .r6_organismicGoal
      sourceLawName := (``antiphase_fault_power_max).toString
      targetConsequenceName := (``robust_curriculum_redemption).toString
      kind := .prices
      eliminates := ["Uniform solvency below the attained antiphase cutoff"]
      pricesOrShapes := "The exact curriculum cash gain must fund discounted stock-limited debt and peak fault power."
      leavesOpen := "Redemption at phases with smaller fault losses."
      regime := "A continuing single-state cash flow and the worked Allee stock path." } ]

theorem wave5DynamicalPhasesTransfers_verified :
    (wave5DynamicalPhasesTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    5 ≤ wave5DynamicalPhasesTransfers.length ∧
    (∀ t ∈ wave5DynamicalPhasesTransfers, t.bridgeId.toList.take 11 = "XFER.W5DYN.".toList) ∧
    ∀ k : TransferKind, (wave5DynamicalPhasesTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

theorem wave5_dynamical_phases_disclosure_solvency_master :
    (type_of% @trap_obstruction_and_recovery) ∧
    (type_of% @somatic_recovery) ∧
    (type_of% @millstone_clearance) ∧
    (type_of% @monotone_no_minimalPeriod_ge_two) ∧
    (type_of% @contraction_can_be_trap_and_noncommuting_guardrails) ∧
    (type_of% @contraction_retention_budget) ∧
    (type_of% @worked_fresh_correction) ∧
    (type_of% @spread_disclosure_pricing) ∧
    (type_of% @capture_cutoff_iff) ∧
    (type_of% @robust_curriculum_redemption) ∧
    (type_of% @wave5DynamicalPhasesTransfers_verified) :=
  ⟨@trap_obstruction_and_recovery,
    @somatic_recovery,
    @millstone_clearance,
    @monotone_no_minimalPeriod_ge_two,
    @contraction_can_be_trap_and_noncommuting_guardrails,
    @contraction_retention_budget,
    @worked_fresh_correction,
    @spread_disclosure_pricing,
    @capture_cutoff_iff,
    @robust_curriculum_redemption,
    @wave5DynamicalPhasesTransfers_verified⟩

end
end DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
