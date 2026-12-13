/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Reality.GroundAndContingency
import DDF.Interop.BenzmuellerModalUltrafilter
import DDF.Meta.ModalCollapseMasterTaxonomy
import DDF.Physics.QuantumStatesAndObservables
import DDF.Physics.QuantumEntanglementAndBellInequality
import DDF.Physics.SpacetimeCausalityAndRelativity
import DDF.Physics.PhysicalLawContingencyAndFineTuning

/-!
# Necessary Grounding and Contingent Physics

Two accessible worlds share a grounding relation, Minkowski event space, and
spin experiment. They vary the law and coefficient of a scalar response. The
actual calibration is interpreted by the existence of a mediated dependent.
The joint model establishes compatibility. Its scalar response and its spin
preparation are specified physical data.

The two detectors have a common causal past and spacelike separation. Their
probabilities and correlations are computed from one density operator. A
single probability measure on hidden states suffices to formulate the local
bound, even when the hidden state space is infinite.

## For Mathematical & Formal-Methods Researchers
This module bridges modal grounding ontology (`GroundingFrame`, Benzmuller modal
ultrafilters, and the `ModalCollapseMasterTaxonomy` hierarchy `L0..L4`) directly
to relativistic quantum mechanics (`Minkowski13`, `DensityState`, CHSH singlet
correlations). On the modal side, `calibrationModel` pairs each world with a
distinct `(ResponseLaw, ℝ)` calibration (`setting_injective`), proving
`setting_contingent_iff` and `collapse_iff_settings_fixed` (`ModalCollapse K`
iff `L3` holds at every world), paired with explicit separation countermodels
(`regress_countermodel`, `collapse_countermodel`). On the quantum-relativistic
side, `local_integral_chsh` proves the measure-theoretic Bell/CHSH inequality
`|chsh ...| ≤ 2` over arbitrary measurable hidden-variable probability spaces
`(Λ, μ)`, and `hidden_variable_countermodel` together with `sharp_local_separator`
prove that the spacelike-separated singlet correlation table violates every local
hidden-variable integral representation while a deterministic shared bit saturates
the classical bound `2` yet misses the quantum table.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this bridge
demonstrates that a necessary, self-existent ontological ground does not force
physical laws to collapse into rigid fatalistic necessity, nor does it trap
physical reality inside local classical determinism. The modal bridge shows
precisely how contingent physical calibrations coexist with a single necessary
ground without incurring modal collapse, while the Bell/CHSH no-go theorem
establishes that even within physics itself, local hidden-variable accounts
cannot exhaust the correlations exhibited by relativistic quantum preparations.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Colossians 1:15-20** (*"by him all things were created... and in him all things
  hold together"*): Resonates with `GroundedCalibration` and `OntologyPhysicsBridge`,
  in which a single necessary ground sustains genuinely contingent physical laws
  and constants across accessible worlds without collapsing creaturely contingency.
- **Romans 8:18-23** (*"the creation was subjected to futility... in hope"*):
  Resonates with the distinction between necessary ontological grounding and the
  contingent, dynamical, non-classical calibration of physical spacetime reality.
- **Revelation 21:4-5** (*"a new heaven and a new earth"*): Resonates with
  `setting_contingent_iff` and `collapse_countermodel`, confirming formally that
  contingent physical calibrations are neither logically identical to the necessary
  ground nor locked forever into a single necessary physical regime.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.GroundAndContingency
open DDF.Interop.BenzmuellerModalUltrafilter
open DDF.Meta.ModalCollapseMasterTaxonomy
open DDF.Physics.PhysicalLawContingencyAndFineTuning
open DDF.Physics.QuantumStatesAndObservables
open DDF.Physics.QuantumEntanglementAndBellInequality
open DDF.Physics.SpacetimeCausalityAndRelativity
open Relation Real MeasureTheory
open scoped ComplexOrder Kronecker

noncomputable section

/-- Both calibrations start from the same freely specified boundary. -/
def problem : Bool → ℝ → InitialProblem ResponseLaw ℝ ℝ
  | true, x => ⟨.linear, 1, x⟩
  | false, x => ⟨.quadratic, 0, x⟩

def setting (w : Bool) : ResponseLaw × ℝ := (problem w 1).setting

/-- Each world realizes one ordered pair of law and dimensionless coefficient. -/
def calibrationModel (K : KripkeFrame Bool) : CreationModel Bool (ResponseLaw × ℝ) where
  frame := K
  population w := {setting w}

theorem setting_injective : Function.Injective setting := by
  intro u v h
  cases u <;> cases v <;> first | rfl | exact ResponseLaw.noConfusion (congrArg Prod.fst h)

/-- The actual law and the actual coefficient each express the grounded atom
in this interpretation. Both readings therefore test the very same alternative. -/
theorem physical_fibers :
    {w | (setting w).1 = (setting true).1} = createdAtom ∧
    {w | (setting w).2 = (setting true).2} = createdAtom := by
  constructor <;> ext w <;> rw [mem_createdAtom_iff] <;> cases w <;>
    norm_num [setting, problem, InitialProblem.setting]

/-- Exactly the edge to the other world witnesses loss of the selected setting. -/
theorem setting_contingent_iff (K : KripkeFrame Bool) (w : Bool) :
    (calibrationModel K).ContingentCreature w (setting w) ↔ K.access w (!w) := by
  constructor
  · rintro ⟨_, v, hv, absent⟩
    have diff : v ≠ w := by
      rintro rfl
      exact absent (Set.mem_singleton _)
    cases w <;> cases v <;> first | exact hv | exact (diff rfl).elim
  · intro edge
    refine ⟨Set.mem_singleton _, !w, edge, ?_⟩
    change setting w ≠ setting (!w)
    intro same
    have h := setting_injective same
    cases w <;> contradiction

/-- The population of settings separates the worlds, so its persistence at
every base point tests collapse for the full language of world propositions. -/
theorem collapse_iff_settings_fixed (K : KripkeFrame Bool) :
    ModalCollapse K ↔ ∀ w, (calibrationModel K).L3 w := by
  apply (calibrationModel K).l4_iff_all_l3_of_injective
  intro u v same
  apply setting_injective
  exact Set.singleton_injective same

/-- A single source generates positivity in both worlds. Its path to the
physical atom must pass through an intermediate level. -/
structure GroundedCalibration : Prop where
  adequate : GroundingAdequacy finiteHierarchy
  wellFounded : WellFounded finiteHierarchy.sustains
  uniqueGround : ∃! g, SelfExistentGround finiteHierarchy g
  identifies : ∀ w g, SelfExistentGround finiteHierarchy g ↔
    NecessarilyExists KripkeFrame.twoWorld finiteHierarchy.existsAt w g ∧
    hierarchyPositivity.GeneratesAt w g
  principal : hierarchyPositivity.IsPrincipalModalUltrafilter 0
  mediated : TransGen finiteHierarchy.sustains 0 2 ∧ ¬ DependsOn finiteHierarchy 2 0
  lawFiber : {w | (setting w).1 = (setting true).1} = existenceSet finiteHierarchy 2
  coefficientFiber : {w | (setting w).2 = (setting true).2} = existenceSet finiteHierarchy 2
  alternative : true ∈ KripkeFrame.twoWorld.dia
    {w | (setting w).1 ≠ (setting true).1 ∧ (setting w).2 ≠ (setting true).2}
  contingent : (calibrationModel KripkeFrame.twoWorld).ContingentCreature true (setting true)
  equivalence : Equivalence KripkeFrame.twoWorld.access
  noncollapse : ¬ ModalCollapse KripkeFrame.twoWorld

theorem grounded_calibration : GroundedCalibration := by
  obtain ⟨adequate, wf, _, root, path, indirect⟩ := finiteHierarchy_grounding
  obtain ⟨_, _, compat, _, _, _, _, _⟩ := finiteHierarchy_grounding_compatibility
  obtain ⟨equiv, principal, _, _, _, _⟩ := s5_godlike_contingent_atom_model
  have unique (g : Fin 3) (hg : SelfExistentGround finiteHierarchy g) : g = 0 :=
    (hierarchy_godlike_iff true g).mp ((compat true g).2.mpr hg)
  have loss := (setting_contingent_iff KripkeFrame.twoWorld true).mpr (by trivial)
  refine ⟨adequate, wf, ⟨0, root, unique⟩, ?_, principal, ⟨path, indirect⟩,
    physical_fibers.1, physical_fibers.2, ?_, loss, equiv, ?_⟩
  · intro w g
    rw [← (compat w g).2, ← (compat w g).1,
      ← hierarchyPositivity.godlike_iff_generatesAt principal.1 w g, and_self]
  · refine ⟨false, by trivial, ?_⟩
    norm_num [setting, problem, InitialProblem.setting]
  · intro collapse
    obtain ⟨_, v, edge, absent⟩ := loss
    exact absent (((calibrationModel _).l3_necessary_of_mem true
      ((collapse_iff_settings_fixed _).mp collapse true) (Set.mem_singleton _)).2 v edge)

/-- Deterministic evolution agrees for the entire unit-boundary history.
Changing the preparation to two resolves the ambiguity in a single step. -/
structure CalibrationDynamics : Prop where
  deterministic : ∀ w x, ∃! u, Solves response (problem w x) u
  sharedHistory : trajectory response (problem true 1) = trajectory response (problem false 1)
  distinguishable : trajectory response (problem true 2) 1 ≠ trajectory response (problem false 2) 1
  underdetermined : ∀ w, ¬ EntailsInput response (Set.range setting) (fun c => c.setting = setting w)

theorem calibration_dynamics : CalibrationDynamics := by
  have distinct : setting true ≠ setting false := fun h => Bool.noConfusion (setting_injective h)
  obtain ⟨_, _, omitTrue, omitFalse⟩ := law_internal_incompleteness response
    (menu := Set.range setting) ⟨true, rfl⟩ ⟨false, rfl⟩ distinct (1 : ℝ)
  exact ⟨fun w x => unique_history response (problem w x), indistinguishable_history.1,
    indistinguishable_history.2, fun w => by cases w <;> assumption⟩

/-! ## A common preparation and two local measurements -/

abbrev SpinIndex := Fin 2 × Fin 2

/-- The observable and Bell interfaces use the same positive trace-one matrix. -/
def observableState {ι : Type*} [Fintype ι] (ρ : Density ι) : DensityState ι :=
  ⟨ρ.matrix, ρ.positive, ρ.trace_one⟩

/-- A joint outcome has a self-adjoint effect on the two-spin space. -/
def spinPairEffect (θ φ : ℝ) (a b : Bool) : Observable SpinIndex where
  matrix := (spinMeasurement θ).effect a ⊗ₖ (spinMeasurement φ).effect b
  hermitian := (((spinMeasurement θ).positive a).kronecker ((spinMeasurement φ).positive b)).isHermitian

/-- The complex moment of a joint outcome is the real Born probability embedded
in the complex scalars. This holds for every two-spin density and angle pair. -/
theorem moment_eq_joint (ρ : Density SpinIndex) (θ φ : ℝ) (a b : Bool) :
    moment (observableState ρ) (spinPairEffect θ φ a b).matrix =
      (joint ρ (spinMeasurement θ) (spinMeasurement φ) a b : ℂ) :=
  (moment_of_hermitian (observableState ρ) (spinPairEffect θ φ a b)).symm

/-- Real expectation of the operator that interchanges the two spins. -/
def swapExpectation : Matrix SpinIndex SpinIndex ℂ →ₗ[ℝ] ℝ where
  toFun R := ∑ i : Fin 2, ∑ j : Fin 2, (R (i, j) (j, i)).re
  map_add' R S := by simp [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' r R := by simp [Matrix.smul_apply, mul_add]

/-- On a product density the swap reads the overlap of the two local states,
which is nonnegative by positivity of the Born functional. -/
theorem swap_product_nonnegative (ρ σ : Density (Fin 2)) :
    0 ≤ swapExpectation (ρ.matrix ⊗ₖ σ.matrix) := by
  simpa only [swapExpectation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.kronecker_apply,
    Density.expect, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    using ρ.expect_nonneg σ.positive

/-- A separable density is a finite convex mixture of tensor products of local densities. -/
def Separable (ρ : Density SpinIndex) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (A B : Fin n → Density (Fin 2)),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ ρ.matrix = ∑ k, p k • ((A k).matrix ⊗ₖ (B k).matrix)

/-- The antisymmetric state's swap expectation is negative one. Every term of
a separable decomposition would instead contribute a nonnegative summand. -/
theorem singlet_entangled : ¬ Separable singlet := by
  have negative : swapExpectation singlet.matrix = -1 := by
    simp only [swapExpectation, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
    change (((2 : ℂ)⁻¹ * (0 * star 0)).re + ((2 : ℂ)⁻¹ * (1 * star (-1))).re) +
      (((2 : ℂ)⁻¹ * (-1 * star 1)).re + ((2 : ℂ)⁻¹ * (0 * star 0)).re) = -1
    norm_num
  rintro ⟨n, p, A, B, hp, _, mix⟩
  rw [mix, map_sum] at negative
  have pos : 0 ≤ ∑ k, swapExpectation (p k • ((A k).matrix ⊗ₖ (B k).matrix)) := by
    apply Finset.sum_nonneg
    intro k _
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hp k) (swap_product_nonnegative _ _)
  linarith

structure Experiment where
  source : Minkowski13
  left : Minkowski13
  right : Minkowski13
  state : Density SpinIndex

/-- The two detectors lie on opposite light rays from the preparation. -/
def singletExperiment : Experiment where
  source := 0
  left := (1, !₂[-1, 0, 0])
  right := (1, !₂[1, 0, 0])
  state := singlet

def Experiment.probability (e : Experiment) (θ φ : ℝ) (a b : Bool) : ℝ :=
  (moment (observableState e.state) (spinPairEffect θ φ a b).matrix).re

def Experiment.correlation (e : Experiment) (θ φ : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, sign a * sign b * e.probability θ φ a b

theorem singlet_table :
    singletExperiment.correlation = singletCorrelation := by
  funext θ φ
  simp only [Experiment.correlation, Experiment.probability, moment_eq_joint, Complex.ofReal_re]
  rfl

/-- Positive causal reachability is invariant under every subluminal boost
along a unit axis, including paths with arbitrarily many intermediate events. -/
theorem boost_path_iff {n : Space3} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    (p q : Minkowski13) :
    TransGen CausalFuture (boost n v p) (boost n v q) ↔ TransGen CausalFuture p q := by
  rw [causal_path_iff, causal_path_iff, causalFuture_boost_iff hn hv]

/-- Geometric conditions on the same detector sites used for the spin experiment. -/
structure CausalGeometry (e : Experiment) : Prop where
  acyclic : ∀ p : Minkowski13, ¬ TransGen CausalFuture p p
  intervalInvariant : ∀ (n : Space3), ‖n‖ = 1 → ∀ v : ℝ, |v| < 1 → ∀ p q : Minkowski13,
    interval (boost n v p) (boost n v q) = interval p q
  commonPast : TransGen CausalFuture e.source e.left ∧ TransGen CausalFuture e.source e.right
  spacelike : 0 < interval e.left e.right
  separated : ∀ (n : Space3), ‖n‖ = 1 → ∀ v : ℝ, |v| < 1 →
    ¬ TransGen CausalFuture (boost n v e.left) (boost n v e.right) ∧
    ¬ TransGen CausalFuture (boost n v e.right) (boost n v e.left)

theorem detector_geometry : CausalGeometry singletExperiment := by
  refine ⟨no_closed_causal_path, fun _ hn _ hv => interval_boost hn hv,
    ⟨.single ?_, .single ?_⟩, ?_, ?_⟩
  · norm_num [singletExperiment, causalFuture_space]
  · norm_num [singletExperiment, causalFuture_space]
  · norm_num [singletExperiment, interval, eta_space, PiLp.sub_apply]
  · intro n hn v hv
    rw [boost_path_iff hn hv, boost_path_iff hn hv]
    exact ⟨fun h => lt_irrefl (1 : ℝ) (time_lt_of_causal_path h),
      fun h => lt_irrefl (1 : ℝ) (time_lt_of_causal_path h)⟩

/-- The sign convention for CHSH pairs Alice's first setting with Bob's sum. -/
def aliceAngle (x : Bool) : ℝ := if x then π / 2 else 0
def bobAngle (y : Bool) : ℝ := if y then 3 * π / 4 else π / 4

def Experiment.table (e : Experiment) (x y : Bool) : ℝ := e.correlation (aliceAngle x) (bobAngle y)

structure BellStatistics (e : Experiment) : Prop where
  entangled : ¬ Separable e.state
  marginal : ∀ θ φ a b,
    (∑ t, e.probability θ φ a t) = 1 / 2 ∧ (∑ t, e.probability θ φ t b) = 1 / 2
  chshValue : |chsh e.table true false false true| = 2 * √2
  violates : 2 < |chsh e.table true false false true|

theorem detector_statistics : BellStatistics singletExperiment := by
  have eqv : |chsh singletExperiment.table true false false true| = 2 * √2 := by
    simpa [chsh, Experiment.table, singlet_table, aliceAngle, bobAngle]
      using singlet_chsh_violation.1
  refine ⟨singlet_entangled, ?_, eqv, eqv ▸ singlet_chsh_violation.2⟩
  intro θ φ a b
  simpa only [Experiment.probability, moment_eq_joint, Complex.ofReal_re, singletExperiment]
    using singlet_marginals θ φ a b

/-- Run the response law for a specified time, then use its output as the
common angular offset of the two analyzers in this preparation. -/
def Experiment.calibratedTable (e : Experiment) (w : Bool) (z : ℝ) (step : ℕ)
    (x y : Bool) : ℝ :=
  let offset := trajectory response (problem w z) step
  e.correlation (aliceAngle x + offset) (bobAngle y + offset)

/-- A common rotation cancels in the angle difference defining the singlet
correlation, including when the two calibrations yield distinct rotations. -/
theorem calibrated_singlet_table (w : Bool) (z : ℝ) (step : ℕ) :
    singletExperiment.calibratedTable w z step = singletExperiment.table := by
  funext x y
  simp only [Experiment.calibratedTable, Experiment.table, singlet_table, singlet_correlation,
    add_sub_add_right_eq_sub]

/-- A concrete joint realization on one modal base and with one spin
experiment. The distinct calibrations share the same admissible experiment. -/
theorem OntologyPhysicsBridge :
    GroundedCalibration ∧ CalibrationDynamics ∧
    ∃ e : Experiment, CausalGeometry e ∧ BellStatistics e ∧
      ∀ w z step, e.calibratedTable w z step = e.table ∧
        2 < |chsh (e.calibratedTable w z step) true false false true| := by
  refine ⟨grounded_calibration, calibration_dynamics, singletExperiment, detector_geometry,
    detector_statistics, ?_⟩
  intro w z step
  rw [calibrated_singlet_table]
  exact ⟨rfl, detector_statistics.violates⟩

/-! ## Separating models -/

/-- Keep both worlds and their calibration atom. Reversing the natural order
gives a rootless regress even though all dependents have explanations and no
positive path can return to its start. -/
theorem regress_countermodel :
    GroundingAdequacy endlessRegress ∧
    (∀ x, existenceSet endlessRegress x = createdAtom) ∧
    (∀ x, ¬ TransGen endlessRegress.sustains x x) ∧
    ¬ WellFounded endlessRegress.sustains ∧ ¬ ∃ g, SelfExistentGround endlessRegress g := by
  obtain ⟨adequate, _, _, illFounded, noGround, _⟩ := endless_regress_without_ground
  refine ⟨adequate, ?_, ?_, illFounded, noGround⟩
  · intro x
    exact Set.ext fun w => (mem_createdAtom_iff w).symm
  · have decreases {x y : ℕ} (path : TransGen endlessRegress.sustains x y) : y < x := by
      induction path with
      | single edge => exact edge
      | tail _ edge ih => exact lt_trans edge ih
    exact fun x path => lt_irrefl x (decreases path)

/-- Retain the two physical calibrations and restrict access to equality. -/
def diagonal : KripkeFrame Bool := ⟨Eq⟩

/-- The two responses remain distinguishable under intervention, but collapse
makes the selected physical specification necessary at each base world. -/
theorem collapse_countermodel :
    CalibrationDynamics ∧ ModalCollapse diagonal ∧ PositivityRigid diagonal hierarchyPositivity ∧
    (∃! g, SelfExistentGround finiteHierarchy g) ∧
    ¬ contingentAt diagonal finiteHierarchy finiteHierarchy.actual 2 ∧
    ∀ w, (calibrationModel diagonal).NecessaryCreature w (setting w) ∧
      ¬ (calibrationModel diagonal).ContingentCreature w (setting w) := by
  have collapse : ModalCollapse diagonal := diagonal.collapse_iff.mpr (fun _ _ h => h)
  refine ⟨calibration_dynamics, collapse, (modal_collapse_iff_positivity_rigidity _ _
    grounded_calibration.principal.1).mp collapse, grounded_calibration.uniqueGround, ?_, ?_⟩
  · rintro ⟨present, v, edge, absent⟩
    exact absent (show v ∈ existenceSet finiteHierarchy 2 from
      (show finiteHierarchy.actual = v from edge) ▸ present)
  intro w
  have fixed := (collapse_iff_settings_fixed diagonal).mp collapse w
  have necessary := (calibrationModel diagonal).l3_necessary_of_mem w fixed
    (c := setting w) (Set.mem_singleton _)
  exact ⟨necessary, fun lost =>
    (calibrationModel diagonal).necessary_ne_contingent w necessary lost rfl⟩

/-- With any probability space of hidden states, integration preserves the
pointwise local bound. Each response can depend on its own setting and on the
shared hidden state. The same prior is used at all four setting pairs. -/
theorem local_integral_chsh {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    (A B : Bool → Λ → ℝ) (hA : ∀ x, Measurable (A x)) (hB : ∀ y, Measurable (B y))
    (boundA : ∀ x l, |A x l| ≤ 1) (boundB : ∀ y l, |B y l| ≤ 1) :
    |chsh (fun x y => ∫ l, A x l * B y l ∂μ) true false false true| ≤ 2 := by
  let f (x y : Bool) (l : Λ) := A x l * B y l
  have integrable (x y) : Integrable (f x y) μ := by
    apply Integrable.of_bound ((hA x).mul (hB y)).aestronglyMeasurable 1
    apply ae_of_all
    intro l
    simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, one_mul] using
      (mul_le_mul (boundA x l) (boundB y l) (abs_nonneg _) zero_le_one)
  let s : Λ → ℝ := f true false + f true true + f false false - f false true
  have bound : ∀ᵐ l ∂μ, ‖s l‖ ≤ (2 : ℝ) := ae_of_all _ fun l =>
    LocalModel.pointwise_chsh (boundA true l) (boundA false l) (boundB false l) (boundB true l)
  have integrated : (∫ l, s l ∂μ) = chsh (fun x y => ∫ l, f x y l ∂μ) true false false true := by
    unfold s chsh
    have first := (integrable true false).add (integrable true true)
    rw [integral_sub' (first.add (integrable false false)) (integrable false true),
      integral_add' first (integrable false false),
      integral_add' (integrable true false) (integrable true true)]
  have estimate := norm_integral_le_of_norm_le_const bound
  simpa only [integrated, Real.norm_eq_abs, probReal_univ, mul_one, f] using estimate

/-- No normalized local representation of the detector table exists, even
with continuous hidden variables and stochastic bounded conditional means. -/
theorem hidden_variable_countermodel {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (A B : Bool → Λ → ℝ)
    (hA : ∀ x, Measurable (A x)) (hB : ∀ y, Measurable (B y))
    (boundA : ∀ x l, |A x l| ≤ 1) (boundB : ∀ y l, |B y l| ≤ 1) :
    ¬ ∀ x y, singletExperiment.table x y = ∫ l, A x l * B y l ∂μ := by
  intro agreement
  have eqTable := funext fun x => funext (agreement x)
  have violates := detector_statistics.violates
  rw [eqTable] at violates
  exact violates.not_ge (local_integral_chsh μ A B hA hB boundA boundB)

/-- The finite local bound is sharp on these labels, and a deterministic
shared bit attaining it still misses at least one measured correlation. -/
theorem sharp_local_separator :
    ∃ M : LocalModel Bool Bool Bool, |chsh M.correlation true false false true| = 2 ∧
      ∃ x y, M.correlation x y ≠ singletExperiment.table x y := by
  obtain ⟨M, _, left, right, sat⟩ := fair_shared_bit_saturates
  have sharp : chsh M.correlation true false false true = 2 := by
    simpa only [chsh, LocalModel.correlation, left, right] using sat
  refine ⟨M, by rw [sharp, abs_of_nonneg (by norm_num)], ?_⟩
  by_contra! agreement
  apply no_local_model_for_singlet M
  simpa only [Experiment.table, singlet_table, aliceAngle, bobAngle] using agreement

#print axioms OntologyPhysicsBridge
#print axioms regress_countermodel
#print axioms collapse_countermodel
#print axioms hidden_variable_countermodel
#print axioms sharp_local_separator

end

end DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
