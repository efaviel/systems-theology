import DDF.Foundations.FiniteProbabilityAndTilting
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation

/-!
# Three-Way Biological Repair Decoupling, Boundary Mechanotransduction, Kinetic Proofreading, and Two-Level Price Dynamics

This standalone module formalizes four mathematical structures in systems biology,
developmental mechanotransduction, nonequilibrium biochemical fidelity, and
multi-level evolutionary selection:

## Main Results

1. **Part I: Three-Way Biological Repair Decoupling (`ThreeWayRepairDecoupling`)**
   - Formalizes an organism morphological state system separating barrier
     maintenance (`TissueMaintained`), present physiological function
     (`OrganFunctional`), and latent bioelectric regenerative competence
     (`LatentRegenerable`) together with encoded target morphology
     (`LatentTargetMorphology`), along with concrete biological operators
     `wound`, `fibroticClosure`, `regenerationClosure`, `excise`, and
     `bioelectricPatternEdit`.
   - `three_repair_predicates_mutually_independent`: All 8 truth-value
     combinations of `(TissueMaintained, OrganFunctional, LatentRegenerable)`
     are realizable.
   - `fibrotic_closure_restores_maintenance_while_destroying_regeneration`:
     Constructive trajectory proving that fibrotic wound closure restores
     barrier maintenance (`TissueMaintained`) while actively destroying
     `LatentRegenerable`, preventing post-excision morphological recovery.
   - `anatomically_identical_functional_states_regenerate_distinct_morphologies`:
     Two states identical on `(TissueMaintained, OrganFunctional, presentAnatomy)`
     regenerate distinct morphologies after identical excision following
     `bioelectricPatternEdit`.

2. **Part II: Cumulative Logarithmic-Strain Path Memory and Non-Vitalist
   Boundary-Condition Mechanotransduction (`LogarithmicStrainPathMemory`,
   `BoundaryConditionMechanotransduction`)**
   - Defines cumulative logarithmic strain `cumLogStrain l t := Real.log (l t / l 0)`
     and instantaneous strain rate `instStrainRate l l' t := l' t / l t`, proving
     the exact derivative link `hasDerivAt_cumLogStrain`, time-reparameterization
     invariance (`cumLogStrain_reparam_invariant`), and path underdetermination
     (`equal_instantaneous_rate_underdetermines_cumulative_strain`) via two
     explicit positive smooth paths matching length, velocity, and instantaneous
     strain rate at `t = 1` while attaining strictly different cumulative strains
     `0` vs. `-Real.log 2`.
   - Models a general `n`-interior-node (`n + 2` total nodes) 1D discrete
     elliptic elastic lattice `u : Fin (n + 2) → ℝ` with uniform interior force
     balance `u_{i-1} - 2 * u_i + u_{i+1} + f = 0`, proves exact existence and
     uniqueness of the steady state (`symmetricSteadyState_unique`), and proves
     `boundary_switch_flips_developmental_fate_with_identical_interior_law` as
     well as the concrete 3-node (`n = 1` interior node) zero-added-tension
     Dirichlet-to-Neumann anchor-release flip
     (`neumann_release_flips_developmental_fate_with_identical_interior_law`).

3. **Part III: Hopfield-Ninio Kinetic Proofreading and Closure of Constraints
   (`HopfieldNinioKineticProofreading`, `ClosureOfConstraints`)**
   - Formalizes both exact single-step and two-stage Markov branching fluxes,
     proving the exact single-step equilibrium barrier
     (`singleStepError_gt_eqErrorRatio`), the exact two-stage finite-rate
     criterion (`proofreadingError_lt_eqErrorRatio_iff`), the reduced-form
     finite-drive thermodynamic fidelity law
     (`finiteDriveError_beats_equilibrium_iff_pos_drive`), and the capstone
     `kinetic_proofreading_squares_discrimination_at_energy_cost`.
   - Formalizes finite biological constraint networks with a `Maintains`
     relation, proving that every nonempty finite acyclic cascade has an
     unmaintained root (`acyclic_finset_has_unmaintained_root`), every nonempty
     finite constraint-closed set contains a directed cycle
     (`constraintClosed_implies_cycle`), and an explicit asymmetric 3-cycle
     achieves root-free internal closure while the coupled finite-drive
     proofreading bound still requires positive external free-energy drive
     (`constraint_closure_strictly_stronger_than_acyclic_cascade`).

4. **Part IV: Exact Two-Level Price Equation (`TwoLevelPriceEquation`)**
   - Formalizes a finite multi-group population (`GroupPopulation G`) with
     arbitrary positive group sizes `N_g > 0` and positive group fitness sums
     under faithful transmission.
   - Proves the exact two-level Price identity (`two_level_price_equation_exact`),
     the law of total covariance (`law_of_total_covariance`), and the exact
     free-rider collapse vs. between-group coherence threshold
     (`between_group_coherence_overcomes_within_group_free_riding_iff`), together
     with explicit two-group survival and single-group panmictic collapse
     witnesses (`exists_multilevel_coherence_survival_despite_within_group_freeriding`,
     `panmictic_single_group_collapses_under_freeriding`).

## Explicit Modeling Boundaries

- **Discrete biological state machine (Part I)**: Models the logical
  independence of barrier maintenance, present physiological function, latent
  regenerative competence, and target pattern encoding via an explicit state
  space and transition operators, not continuous morphogen PDEs.
- **1D scalar path strain and discrete elliptic lattice (Part II)**:
  Cumulative logarithmic strain is modeled as a 1D scalar length ratio
  `Real.log (l t / l 0)` rather than a 3D finite-deformation tensor; the
  mechanical lattice models uniform 1D linear elliptic force balance with a
  threshold readout on peak displacement `maxStress u`.
- **Two-stage Markov branching and reduced-form drive law (Part III)**:
  `singleStep_flux_ratio_eq` and `proofreading_flux_ratio_eq` derive exact
  steady-state flux ratios for one-stage and irreversible two-stage branching;
  `finiteDriveError` is a reduced-form cycle-drive formula parameterized by
  `γ = exp(Δμ / kT)` rather than a full reversible multi-state master-equation
  derivation, and `ClosureOfConstraints` models static finite directed
  maintenance graphs.
- **Faithful-transmission selection identity (Part IV)**:
  `two_level_price_equation_exact` formalizes the exact selection covariance
  decomposition assuming faithful transmission (zero transmission-bias term
  `E[w Δz] = 0`) and strictly positive group fitness sums.
-/

namespace DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction

open scoped BigOperators

/-! ## Part I: Three-Way Biological Repair Decoupling -/

section ThreeWayRepairDecoupling

/-- Concrete macroscopic body-plan morphologies for planarian-style polarity
reprogramming examples. -/
inductive PlanarianMorph where
  | singleHead
  | doubleHead
  | scarredStump
  deriving DecidableEq, Repr

/-- Organism morphological state tracking three structurally independent repair
axes (`tissueMaintained`, `organFunctional`, `latentRegenerable`) together with
present anatomy and the latent bioelectric target morphology used during
regenerative reconstruction. -/
structure OrganismState (MorphType : Type*) where
  tissueMaintained : Bool
  organFunctional : Bool
  latentRegenerable : Bool
  presentAnatomy : MorphType
  latentTargetMorphology : MorphType
  deriving DecidableEq

/-- Predicate: the structural tissue barrier is closed and maintained. -/
def TissueMaintained {MorphType : Type*} (s : OrganismState MorphType) : Prop :=
  s.tissueMaintained = true

/-- Predicate: present physiological organ function is intact. -/
def OrganFunctional {MorphType : Type*} (s : OrganismState MorphType) : Prop :=
  s.organFunctional = true

/-- Predicate: latent bioelectric and positional competence to regenerate the
encoded target morphology after excision is intact. -/
def LatentRegenerable {MorphType : Type*} (s : OrganismState MorphType) : Prop :=
  s.latentRegenerable = true

/-- Accessor for the latent bioelectric target morphology encoded in state `s`. -/
def LatentTargetMorphology {MorphType : Type*} (s : OrganismState MorphType) : MorphType :=
  s.latentTargetMorphology

/-- Surface wounding breaches structural barrier maintenance
(`tissueMaintained := false`) while preserving present organ function, anatomy,
latent regenerative competence, and target morphology. -/
def wound {MorphType : Type*} (s : OrganismState MorphType) : OrganismState MorphType :=
  { s with tissueMaintained := false }

/-- Fibrotic or macrophage-depleted scar closure restores barrier maintenance
(`tissueMaintained := true`) while actively extinguishing latent regenerative
competence (`latentRegenerable := false`), leaving present anatomy and current
organ function unchanged. -/
def fibroticClosure {MorphType : Type*} (s : OrganismState MorphType) :
    OrganismState MorphType :=
  { s with
    tissueMaintained := true
    latentRegenerable := false }

/-- Regenerative closure seals the barrier (`tissueMaintained := true`). When
latent regenerative competence is intact (`s.latentRegenerable = true`), it
rebuilds `s.latentTargetMorphology` and restores physiological function
(`organFunctional := true`); otherwise it only seals over existing anatomy. -/
def regenerationClosure {MorphType : Type*} (s : OrganismState MorphType) :
    OrganismState MorphType :=
  match s.latentRegenerable with
  | true =>
    { s with
      tissueMaintained := true
      organFunctional := true
      presentAnatomy := s.latentTargetMorphology }
  | false =>
    { s with tissueMaintained := true }

/-- Excision removes the functional organ, opening the tissue barrier,
suspending physiological function, and leaving `stump` as present anatomy while
preserving latent regenerative competence and target pattern memory. -/
def excise {MorphType : Type*} (stump : MorphType) (s : OrganismState MorphType) :
    OrganismState MorphType :=
  { s with
    tissueMaintained := false
    organFunctional := false
    presentAnatomy := stump }

/-- Transient bioelectric pattern editing rewrites `latentTargetMorphology` to
`newTarget` without altering present barrier maintenance, physiological
function, regenerative competence, or present anatomy. -/
def bioelectricPatternEdit {MorphType : Type*} (newTarget : MorphType)
    (s : OrganismState MorphType) : OrganismState MorphType :=
  { s with latentTargetMorphology := newTarget }

/-- **Full 8-Cell Mutual Independence**:
For every inhabited morphology type `MorphType`, every one of the 8 truth-value
triples `(b_m, b_f, b_r) : Bool × Bool × Bool` is realized by an explicit
`OrganismState MorphType`. -/
theorem three_repair_predicates_mutually_independent
    {MorphType : Type*} (m : MorphType) :
    ∀ b_m b_f b_r : Bool,
      ∃ s : OrganismState MorphType,
        (TissueMaintained s ↔ b_m = true) ∧
        (OrganFunctional s ↔ b_f = true) ∧
        (LatentRegenerable s ↔ b_r = true) := by
  intro b_m b_f b_r
  exact ⟨⟨b_m, b_f, b_r, m, m⟩, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The projection of organism states onto the three repair-axis flags is
surjective onto all 8 cells of `Bool × Bool × Bool`. -/
theorem repair_predicates_surjective_onto_eight_cells
    {MorphType : Type*} (m : MorphType) :
    Function.Surjective
      (fun s : OrganismState MorphType =>
        (s.tissueMaintained, s.organFunctional, s.latentRegenerable)) := by
  rintro ⟨b_m, b_f, b_r⟩
  exact ⟨⟨b_m, b_f, b_r, m, m⟩, rfl⟩

/-- **Fibrotic Closure Actively Blocks Regeneration**:
Starting from a functional, regenerable organism `s₀` (regardless of initial
barrier state), wounding opens the barrier while preserving `LatentRegenerable`.
Applying `fibroticClosure` restores `TissueMaintained` and preserves
`OrganFunctional`, yet actively destroys `LatentRegenerable`. Consequently,
subsequent excision and closure (`s₃`) recover barrier integrity without
restoring function or target morphology, whereas the un-scarred organism
(`s_regen`) recovers all three axes and reconstructs `s₀.latentTargetMorphology`. -/
theorem fibrotic_closure_restores_maintenance_while_destroying_regeneration
    {MorphType : Type*} (s₀ : OrganismState MorphType) (stump : MorphType)
    (hF : OrganFunctional s₀) (hR : LatentRegenerable s₀)
    (hne : stump ≠ s₀.latentTargetMorphology) :
    let s₁ := wound s₀
    let s₂ := fibroticClosure s₁
    let s₃ := regenerationClosure (excise stump s₂)
    let s_regen := regenerationClosure (excise stump s₀)
    (¬ TissueMaintained s₁ ∧ LatentRegenerable s₁) ∧
    (TissueMaintained s₂ ∧ OrganFunctional s₂ ∧ ¬ LatentRegenerable s₂) ∧
    (TissueMaintained s₃ ∧ ¬ OrganFunctional s₃ ∧
      s₃.presentAnatomy = stump ∧ s₃.presentAnatomy ≠ s₀.latentTargetMorphology) ∧
    (TissueMaintained s_regen ∧ OrganFunctional s_regen ∧ LatentRegenerable s_regen ∧
      s_regen.presentAnatomy = s₀.latentTargetMorphology) := by
  rcases s₀ with ⟨_, of, lr, _, _⟩
  dsimp only [OrganFunctional, LatentRegenerable] at hF hR
  subst hF hR
  dsimp only [TissueMaintained, OrganFunctional, LatentRegenerable,
    wound, fibroticClosure, regenerationClosure, excise]
  exact ⟨⟨Bool.noConfusion, rfl⟩, ⟨rfl, rfl, Bool.noConfusion⟩,
    ⟨rfl, Bool.noConfusion, rfl, hne⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Latent Pattern Decoupling**:
Two intact, functional, regenerable organism states `s₁` and `s₂` (where `s₂`
is obtained from `s₁` by `bioelectricPatternEdit m₂`) agree identically on
`TissueMaintained`, `OrganFunctional`, and `presentAnatomy`, yet regenerate
into strictly distinct morphologies (`m₁ ≠ m₂`) after identical excision and
regenerative closure. -/
theorem anatomically_identical_functional_states_regenerate_distinct_morphologies
    {MorphType : Type*} (m₁ m₂ stump : MorphType) (hne : m₁ ≠ m₂) :
    ∃ s₁ s₂ : OrganismState MorphType,
      s₂ = bioelectricPatternEdit m₂ s₁ ∧
      TissueMaintained s₁ ∧ TissueMaintained s₂ ∧
      OrganFunctional s₁ ∧ OrganFunctional s₂ ∧
      s₁.presentAnatomy = s₂.presentAnatomy ∧
      LatentTargetMorphology s₁ ≠ LatentTargetMorphology s₂ ∧
      let r₁ := regenerationClosure (excise stump s₁)
      let r₂ := regenerationClosure (excise stump s₂)
      TissueMaintained r₁ ∧ OrganFunctional r₁ ∧ r₁.presentAnatomy = m₁ ∧
      TissueMaintained r₂ ∧ OrganFunctional r₂ ∧ r₂.presentAnatomy = m₂ ∧
      r₁.presentAnatomy ≠ r₂.presentAnatomy := by
  let s₁ : OrganismState MorphType := ⟨true, true, true, m₁, m₁⟩
  let s₂ : OrganismState MorphType := bioelectricPatternEdit m₂ s₁
  refine ⟨s₁, s₂, rfl, rfl, rfl, rfl, rfl, rfl, hne, ?_⟩
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hne⟩

/-- Concrete planarian instantiation: a bioelectrically reprogrammed intact
single-head organism is anatomically and functionally indistinguishable from an
unedited single-head organism prior to excision, yet regenerates a double-head
morphology after identical excision. -/
theorem planarian_double_head_bioelectric_reprogramming :
    ∃ s₁ s₂ : OrganismState PlanarianMorph,
      s₂ = bioelectricPatternEdit PlanarianMorph.doubleHead s₁ ∧
      TissueMaintained s₁ ∧ TissueMaintained s₂ ∧
      OrganFunctional s₁ ∧ OrganFunctional s₂ ∧
      s₁.presentAnatomy = PlanarianMorph.singleHead ∧
      s₂.presentAnatomy = PlanarianMorph.singleHead ∧
      (regenerationClosure (excise PlanarianMorph.scarredStump s₁)).presentAnatomy =
        PlanarianMorph.singleHead ∧
      (regenerationClosure (excise PlanarianMorph.scarredStump s₂)).presentAnatomy =
        PlanarianMorph.doubleHead ∧
      (regenerationClosure (excise PlanarianMorph.scarredStump s₁)).presentAnatomy ≠
        (regenerationClosure (excise PlanarianMorph.scarredStump s₂)).presentAnatomy := by
  have hne : PlanarianMorph.singleHead ≠ PlanarianMorph.doubleHead :=
    fun h => PlanarianMorph.noConfusion h
  refine ⟨⟨true, true, true, .singleHead, .singleHead⟩,
    bioelectricPatternEdit .doubleHead ⟨true, true, true, .singleHead, .singleHead⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hne⟩

end ThreeWayRepairDecoupling

/-! ## Part II: Cumulative Logarithmic-Strain Path Memory and Boundary Mechanotransduction -/

noncomputable section

section LogarithmicStrainPathMemory

/-- Cumulative logarithmic (Hencky) strain accumulated by a positive tissue-length
path `l` between reference time `0` and time `t`. -/
def cumLogStrain (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (l t / l 0)

/-- Instantaneous logarithmic strain rate `l'(t) / l(t)` of a tissue-length
path `l` with velocity `l'`. -/
def instStrainRate (l l' : ℝ → ℝ) (t : ℝ) : ℝ :=
  l' t / l t

/-- Cumulative logarithmic strain vanishes at `t = 0` for any nonzero initial length. -/
theorem cumLogStrain_zero (l : ℝ → ℝ) (hl0 : l 0 ≠ 0) :
    cumLogStrain l 0 = 0 := by
  dsimp only [cumLogStrain]
  rw [div_self hl0, Real.log_one]

/-- Path-segment additivity (cocycle property) of cumulative logarithmic strain
for strictly positive length trajectories. -/
theorem cumLogStrain_add_segment (l : ℝ → ℝ) {t₁ t₂ : ℝ}
    (h0 : 0 < l 0) (h1 : 0 < l t₁) (h2 : 0 < l t₂) :
    cumLogStrain l t₂ = cumLogStrain l t₁ + Real.log (l t₂ / l t₁) := by
  dsimp only [cumLogStrain]
  rw [Real.log_div h2.ne' h0.ne', Real.log_div h1.ne' h0.ne', Real.log_div h2.ne' h1.ne']
  ring

/-- Exact differential link: the time derivative of cumulative logarithmic
strain is the instantaneous logarithmic strain rate `l'(t) / l(t)`. -/
theorem hasDerivAt_cumLogStrain {l l' : ℝ → ℝ} {t : ℝ}
    (hl0 : l 0 ≠ 0) (hlt : l t ≠ 0) (hderiv : HasDerivAt l (l' t) t) :
    HasDerivAt (cumLogStrain l) (instStrainRate l l' t) t := by
  have hdiv : HasDerivAt (fun s => l s / l 0) (l' t / l 0) t := hderiv.div_const (l 0)
  have hlog : HasDerivAt (fun s => Real.log (l s / l 0)) ((l' t / l 0) / (l t / l 0)) t :=
    hdiv.log (div_ne_zero hlt hl0)
  have hrate : (l' t / l 0) / (l t / l 0) = instStrainRate l l' t := by
    dsimp only [instStrainRate]
    exact div_div_div_cancel_right₀ hl0 (l' t) (l t)
  rw [hrate] at hlog
  exact hlog

/-- **Reparameterization Invariance of Cumulative Logarithmic Strain**:
Under any time reparameterization `τ` fixing `τ 0 = 0` (in particular, any
monotone clock schedule), cumulative logarithmic strain depends only on the
traversed endpoint `τ t` and not on the clock schedule along the path. -/
theorem cumLogStrain_reparam_invariant (l τ : ℝ → ℝ) (hτ0 : τ 0 = 0) (t : ℝ) :
    cumLogStrain (l ∘ τ) t = cumLogStrain l (τ t) := by
  simp only [cumLogStrain, Function.comp_apply, hτ0]

/-- By contrast, the instantaneous strain rate is not reparameterization-invariant:
under a differentiable clock warping `τ`, it scales multiplicatively by `τ'(t)`. -/
theorem instStrainRate_reparam_chain {l l' τ τ' : ℝ → ℝ} {t : ℝ}
    (hl : HasDerivAt l (l' (τ t)) (τ t)) (hτ : HasDerivAt τ (τ' t) t) :
    HasDerivAt (l ∘ τ) (l' (τ t) * τ' t) t ∧
    instStrainRate (l ∘ τ) (fun s => l' (τ s) * τ' s) t =
      instStrainRate l l' (τ t) * τ' t := by
  refine ⟨hl.comp t hτ, ?_⟩
  dsimp only [instStrainRate, Function.comp_apply]
  ring

/-- Constant unit tissue-length path `l₁(t) = 1`. -/
def constantLengthPath (_ : ℝ) : ℝ := 1

/-- Smooth parabolic relaxation path `l₂(t) = 1 + (t - 1)^2` starting at length `2`
and settling to length `1` with zero velocity at `t = 1`. -/
def parabolicLengthPath (t : ℝ) : ℝ := 1 + (t - 1) ^ 2

theorem constantLengthPath_pos (t : ℝ) : 0 < constantLengthPath t := by
  dsimp only [constantLengthPath]
  norm_num

theorem parabolicLengthPath_pos (t : ℝ) : 0 < parabolicLengthPath t := by
  dsimp only [parabolicLengthPath]
  linarith [sq_nonneg (t - 1)]

theorem hasDerivAt_constantLengthPath (t : ℝ) :
    HasDerivAt constantLengthPath 0 t :=
  hasDerivAt_const t (1 : ℝ)

theorem hasDerivAt_parabolicLengthPath (t : ℝ) :
    HasDerivAt parabolicLengthPath (2 * (t - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id' t).sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2)
      (((2 : ℕ) : ℝ) * (t - 1) ^ (2 - 1) * 1) t :=
    h1.pow 2
  have h3 : HasDerivAt (fun s : ℝ => 1 + (s - 1) ^ 2)
      (((2 : ℕ) : ℝ) * (t - 1) ^ (2 - 1) * 1) t := h2.const_add (1 : ℝ)
  have hval : ((2 : ℕ) : ℝ) * (t - 1) ^ (2 - 1) * 1 = 2 * (t - 1) := by
    change ((2 : ℕ) : ℝ) * (t - 1) ^ 1 * 1 = 2 * (t - 1)
    push_cast
    ring
  rw [hval] at h3
  exact h3

/-- **Instantaneous Rate Underdetermines Cumulative Path Strain**:
There exist two strictly positive, everywhere differentiable tissue-length
trajectories `l₁` and `l₂` that agree identically at `t = 1` in instantaneous
length, instantaneous velocity, and instantaneous strain rate, yet hold strictly
distinct cumulative logarithmic path strains (`0` vs. `-Real.log 2`). -/
theorem equal_instantaneous_rate_underdetermines_cumulative_strain :
    ∃ (l₁ l₂ l₁' l₂' : ℝ → ℝ),
      (∀ t, 0 < l₁ t) ∧
      (∀ t, 0 < l₂ t) ∧
      (∀ t, HasDerivAt l₁ (l₁' t) t) ∧
      (∀ t, HasDerivAt l₂ (l₂' t) t) ∧
      l₁ 1 = l₂ 1 ∧
      l₁' 1 = l₂' 1 ∧
      instStrainRate l₁ l₁' 1 = instStrainRate l₂ l₂' 1 ∧
      cumLogStrain l₁ 1 = 0 ∧
      cumLogStrain l₂ 1 = -Real.log 2 ∧
      cumLogStrain l₂ 1 < cumLogStrain l₁ 1 ∧
      cumLogStrain l₁ 1 ≠ cumLogStrain l₂ 1 := by
  have hc₁ : cumLogStrain constantLengthPath 1 = 0 := by
    dsimp only [cumLogStrain, constantLengthPath]
    rw [div_one, Real.log_one]
  have hc₂ : cumLogStrain parabolicLengthPath 1 = -Real.log 2 := by
    dsimp only [cumLogStrain, parabolicLengthPath]
    have hnum : (1 : ℝ) + (1 - 1) ^ 2 = 1 := by norm_num
    have hden : (1 : ℝ) + (0 - 1) ^ 2 = 2 := by norm_num
    rw [hnum, hden, one_div, Real.log_inv]
  have hlog2 : 0 < Real.log 2 := DDF.Foundations.FiniteProbabilityAndTilting.log_two_pos
  have hlt : cumLogStrain parabolicLengthPath 1 < cumLogStrain constantLengthPath 1 := by
    rw [hc₁, hc₂]
    linarith
  refine ⟨constantLengthPath, parabolicLengthPath, fun _ => 0, fun t => 2 * (t - 1),
    constantLengthPath_pos, parabolicLengthPath_pos,
    hasDerivAt_constantLengthPath, hasDerivAt_parabolicLengthPath,
    ?_, ?_, ?_, hc₁, hc₂, hlt, ne_of_gt hlt⟩
  · dsimp only [constantLengthPath, parabolicLengthPath]
    norm_num
  · norm_num
  · dsimp only [instStrainRate, constantLengthPath, parabolicLengthPath]
    norm_num

end LogarithmicStrainPathMemory

section BoundaryConditionMechanotransduction

/-- Uniform interior elliptic force-balance equation
`u_{i-1} - 2 * u_i + u_{i+1} + f = 0` at every interior node `1 ≤ i ≤ n` of a
1D discrete elastic tissue lattice `u : Fin (n + 2) -> ℝ`. -/
def InteriorForceBalance {n : ℕ} (f : ℝ) (u : Fin (n + 2) → ℝ) : Prop :=
  ∀ i : Fin n,
    u ⟨i.val, by omega⟩ - 2 * u ⟨i.val + 1, by omega⟩ + u ⟨i.val + 2, by omega⟩ + f = 0

/-- Symmetric fixed-value boundary condition pinning both lattice endpoints to `B`. -/
def SymmetricBoundary {n : ℕ} (B : ℝ) (u : Fin (n + 2) → ℝ) : Prop :=
  u ⟨0, by omega⟩ = B ∧ u ⟨n + 1, by omega⟩ = B

/-- Zero-tension tethered Dirichlet boundary (`u_0 = 0`, `u_{n+1} = 0`). -/
def DirichletBoundary {n : ℕ} (u : Fin (n + 2) → ℝ) : Prop :=
  SymmetricBoundary 0 u

/-- Mixed Neumann-Dirichlet boundary (`u_0 = u_1`, `u_{n+1} = 0`) corresponding
to releasing the left mechanical tether to a zero-flux free edge while keeping
the right boundary anchored at zero. -/
def NeumannDirichletBoundary {n : ℕ} (u : Fin (n + 2) → ℝ) : Prop :=
  u ⟨0, by omega⟩ = u ⟨1, by omega⟩ ∧ u ⟨n + 1, by omega⟩ = 0

/-- Peak mechanical stress/displacement across the finite lattice. -/
def maxStress {n : ℕ} (u : Fin (n + 2) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ u

/-- Thresholded macroscopic developmental fate readout triggered once peak
lattice stress reaches or exceeds `τ`. -/
def DevelopmentalFate {n : ℕ} (τ : ℝ) (u : Fin (n + 2) → ℝ) : Prop :=
  τ ≤ maxStress u

/-- Closed-form parabolic steady-state profile for the `n`-interior-node
(`n + 2` total nodes) 1D discrete elliptic lattice with interior forcing `f`
and symmetric boundary value `B`. -/
def symmetricSteadyState (n : ℕ) (f B : ℝ) (k : Fin (n + 2)) : ℝ :=
  B + (f / 2) * (k.val : ℝ) * (((n + 1 : ℕ) : ℝ) - (k.val : ℝ))

theorem symmetricSteadyState_satisfies_interior (n : ℕ) (f B : ℝ) :
    InteriorForceBalance f (symmetricSteadyState n f B) := by
  intro i
  dsimp only [symmetricSteadyState]
  push_cast
  ring

theorem symmetricSteadyState_satisfies_boundary (n : ℕ) (f B : ℝ) :
    SymmetricBoundary B (symmetricSteadyState n f B) := by
  constructor <;> (dsimp only [symmetricSteadyState]; push_cast; ring)

private theorem harmonic_linear_profile {n : ℕ} (d : Fin (n + 2) → ℝ)
    (hd0 : d ⟨0, by omega⟩ = 0)
    (hint : ∀ i : Fin n,
      d ⟨i.val, by omega⟩ - 2 * d ⟨i.val + 1, by omega⟩ + d ⟨i.val + 2, by omega⟩ = 0) :
    ∀ (k : ℕ) (hk : k < n + 2), d ⟨k, hk⟩ = (k : ℝ) * d ⟨1, by omega⟩
  | 0, _ => by
      rw [Nat.cast_zero, zero_mul]
      exact hd0
  | 1, _ => by
      rw [Nat.cast_one, one_mul]
  | m + 2, hk => by
      have hm : m < n := by omega
      have h0 := harmonic_linear_profile d hd0 hint m (by omega)
      have h1 := harmonic_linear_profile d hd0 hint (m + 1) (by omega)
      have hstep := hint ⟨m, hm⟩
      dsimp only at hstep
      have hlin : d ⟨m + 2, hk⟩ = 2 * d ⟨m + 1, by omega⟩ - d ⟨m, by omega⟩ := by linarith
      rw [hlin, h1, h0]
      push_cast
      ring

/-- Uniqueness of the steady state for the general `n`-interior-node (`n + 2`
total nodes) 1D discrete elliptic lattice under fixed symmetric boundary values `B`. -/
theorem symmetricSteadyState_unique {n : ℕ} {f B : ℝ} {u : Fin (n + 2) → ℝ}
    (huInt : InteriorForceBalance f u) (huB : SymmetricBoundary B u) :
    u = symmetricSteadyState n f B := by
  let d : Fin (n + 2) → ℝ := fun k => u k - symmetricSteadyState n f B k
  have hBsol := symmetricSteadyState_satisfies_boundary n f B
  have hd0 : d ⟨0, by omega⟩ = 0 := by
    dsimp only [d]
    linarith [huB.1, hBsol.1]
  have hdlast : d ⟨n + 1, by omega⟩ = 0 := by
    dsimp only [d]
    linarith [huB.2, hBsol.2]
  have hint : ∀ i : Fin n,
      d ⟨i.val, by omega⟩ - 2 * d ⟨i.val + 1, by omega⟩ + d ⟨i.val + 2, by omega⟩ = 0 := by
    intro i
    have h1 := huInt i
    have h2 := symmetricSteadyState_satisfies_interior n f B i
    dsimp only [d]
    linarith
  have hlast := harmonic_linear_profile d hd0 hint (n + 1) (by omega)
  rw [hdlast] at hlast
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hd1 : d ⟨1, by omega⟩ = 0 := by
    rcases mul_eq_zero.mp hlast.symm with h | h
    · exact False.elim (hn1 h)
    · exact h
  funext k
  have hk := harmonic_linear_profile d hd0 hint k.val k.isLt
  rw [hd1, mul_zero] at hk
  have hdk : d k = 0 := hk
  dsimp only [d] at hdk
  linarith

theorem maxStress_add_const {n : ℕ} (c : ℝ) (g : Fin (n + 2) → ℝ) :
    maxStress (fun k => c + g k) = c + maxStress g := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ => ?_
    have hle : g k ≤ maxStress g := Finset.le_sup' g (Finset.mem_univ k)
    linarith
  · obtain ⟨k, hk, hmax⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ)
        (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n + 2))).Nonempty) g
    dsimp only [maxStress]
    rw [hmax]
    exact Finset.le_sup' (fun j => c + g j) hk

theorem maxStress_symmetricSteadyState_shift (n : ℕ) (f B : ℝ) :
    maxStress (symmetricSteadyState n f B) = B + maxStress (symmetricSteadyState n f 0) := by
  have hfun : symmetricSteadyState n f B = fun k => B + symmetricSteadyState n f 0 k := by
    funext k
    dsimp only [symmetricSteadyState]
    ring
  rw [hfun, maxStress_add_const]

/-- **Boundary-Condition Fate Switching Under Identical Interior Laws**:
For every interior node count `n : ℕ` (`n + 2` total nodes), interior physical
parameter `f : ℝ`, positive boundary tension `T > 0`, and threshold `τ` in the
switching band
`(maxStress (symmetricSteadyState n f 0), T + maxStress (symmetricSteadyState n f 0)]`:
1. Both unique steady states `u_D` (zero-tension Dirichlet boundary) and `u_T`
   (elevated boundary tension `T`) obey the exact same interior force-balance
   equation `InteriorForceBalance f` with zero violation of any interior law.
2. Toggling only the boundary condition shifts peak stress by `+T` and flips
   macroscopic developmental fate from `¬ DevelopmentalFate τ u_D` to
   `DevelopmentalFate τ u_T`. -/
theorem boundary_switch_flips_developmental_fate_with_identical_interior_law
    (n : ℕ) (f T τ : ℝ) (hT : 0 < T)
    (hτ_lo : maxStress (symmetricSteadyState n f 0) < τ)
    (hτ_hi : τ ≤ T + maxStress (symmetricSteadyState n f 0)) :
    let u_D := symmetricSteadyState n f 0
    let u_T := symmetricSteadyState n f T
    InteriorForceBalance f u_D ∧
    InteriorForceBalance f u_T ∧
    (DirichletBoundary u_D ∧ ∀ u, InteriorForceBalance f u → DirichletBoundary u → u = u_D) ∧
    (SymmetricBoundary T u_T ∧ ∀ u, InteriorForceBalance f u → SymmetricBoundary T u → u = u_T) ∧
    maxStress u_D < maxStress u_T ∧
    ¬ DevelopmentalFate τ u_D ∧
    DevelopmentalFate τ u_T := by
  dsimp only
  have hshift := maxStress_symmetricSteadyState_shift n f T
  refine ⟨symmetricSteadyState_satisfies_interior n f 0,
    symmetricSteadyState_satisfies_interior n f T,
    ⟨symmetricSteadyState_satisfies_boundary n f 0,
      fun _ huI huB => symmetricSteadyState_unique huI huB⟩,
    ⟨symmetricSteadyState_satisfies_boundary n f T,
      fun _ huI huB => symmetricSteadyState_unique huI huB⟩,
    by linarith,
    fun h => by dsimp only [DevelopmentalFate] at h; linarith,
    by dsimp only [DevelopmentalFate]; linarith⟩

/-- Concrete 3-node (`n = 1` interior node) Dirichlet vs. Neumann anchor-release
fate switch: without adding any external boundary tension, releasing the left
anchor from tethered Dirichlet (`u_0 = 0, u_2 = 0`) to free-edge Neumann
(`u_0 = u_1, u_2 = 0`) under identical interior forcing `f > 0` doubles the
unique steady-state peak stress from `f / 2` to `f`, flipping developmental fate
for every threshold `τ ∈ (f / 2, f]`. -/
theorem neumann_release_flips_developmental_fate_with_identical_interior_law
    {f τ : ℝ} (hf : 0 < f) (hτ_lo : f / 2 < τ) (hτ_hi : τ ≤ f) :
    let u_D : Fin 3 → ℝ := symmetricSteadyState 1 f 0
    let u_N : Fin 3 → ℝ := fun k => match k.val with | 2 => 0 | _ => f
    InteriorForceBalance f u_D ∧
    InteriorForceBalance f u_N ∧
    (DirichletBoundary u_D ∧ ∀ u, InteriorForceBalance f u → DirichletBoundary u → u = u_D) ∧
    (NeumannDirichletBoundary u_N ∧
      ∀ u, InteriorForceBalance f u → NeumannDirichletBoundary u → u = u_N) ∧
    maxStress u_D = f / 2 ∧
    maxStress u_N = f ∧
    ¬ DevelopmentalFate τ u_D ∧
    DevelopmentalFate τ u_N := by
  dsimp only
  let u_D : Fin 3 → ℝ := symmetricSteadyState 1 f 0
  let u_N : Fin 3 → ℝ := fun k => match k.val with | 2 => 0 | _ => f
  have hND_int : InteriorForceBalance f u_N := by
    intro i
    fin_cases i
    change u_N 0 - 2 * u_N 1 + u_N 2 + f = 0
    change f - 2 * f + 0 + f = 0
    ring
  have hND_bnd : NeumannDirichletBoundary u_N := by
    constructor
    · change f = f
      rfl
    · change (0 : ℝ) = 0
      rfl
  have hND_uniq : ∀ u, InteriorForceBalance f u → NeumannDirichletBoundary u → u = u_N := by
    intro u huI huB
    have hstep : u 0 - 2 * u 1 + u 2 + f = 0 := huI 0
    have h01 : u 0 = u 1 := huB.1
    have h2 : u 2 = 0 := huB.2
    have h1 : u 1 = f := by linarith
    have h0 : u 0 = f := by linarith
    funext k
    fin_cases k
    · change u 0 = f
      exact h0
    · change u 1 = f
      exact h1
    · change u 2 = 0
      exact h2
  have hvalD0 : u_D 0 = 0 := by
    change (0 : ℝ) + f / 2 * ((0 : ℕ) : ℝ) * (((1 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 0
    push_cast
    ring
  have hvalD1 : u_D 1 = f / 2 := by
    change (0 : ℝ) + f / 2 * ((1 : ℕ) : ℝ) * (((1 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = f / 2
    push_cast
    ring
  have hvalD2 : u_D 2 = 0 := by
    change (0 : ℝ) + f / 2 * ((2 : ℕ) : ℝ) * (((1 + 1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) = 0
    push_cast
    ring
  have hmaxD : maxStress u_D = f / 2 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ => ?_
      fin_cases k
      · change u_D 0 ≤ f / 2
        rw [hvalD0]
        linarith
      · change u_D 1 ≤ f / 2
        exact le_of_eq hvalD1
      · change u_D 2 ≤ f / 2
        rw [hvalD2]
        linarith
    · rw [← hvalD1]
      exact Finset.le_sup' u_D (Finset.mem_univ (1 : Fin 3))
  have hmaxN : maxStress u_N = f := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ => ?_
      fin_cases k
      · change f ≤ f
        exact le_rfl
      · change f ≤ f
        exact le_rfl
      · change (0 : ℝ) ≤ f
        exact hf.le
    · have hval : u_N 1 = f := rfl
      rw [← hval]
      exact Finset.le_sup' u_N (Finset.mem_univ (1 : Fin 3))
  refine ⟨symmetricSteadyState_satisfies_interior 1 f 0,
    hND_int,
    ⟨symmetricSteadyState_satisfies_boundary 1 f 0,
      fun _ huI huB => symmetricSteadyState_unique huI huB⟩,
    ⟨hND_bnd, hND_uniq⟩,
    hmaxD, hmaxN,
    fun h => by dsimp only [DevelopmentalFate] at h; rw [hmaxD] at h; linarith,
    by dsimp only [DevelopmentalFate]; rw [hmaxN]; exact hτ_hi⟩

end BoundaryConditionMechanotransduction

/-! ## Part III: Hopfield-Ninio Kinetic Proofreading and Closure of Constraints -/

section HopfieldNinioKineticProofreading

/-- Equilibrium Boltzmann discrimination ratio `f₀ = exp(-ΔG / kT)` set by the
binding free-energy difference `ΔG` between cognate and non-cognate substrates. -/
def eqErrorRatio (ΔG kT : ℝ) : ℝ :=
  Real.exp (-(ΔG / kT))

/-- Ideal two-stage irreversible Hopfield-Ninio proofreading error floor `f₀^2`. -/
def idealProofreadingError (ΔG kT : ℝ) : ℝ :=
  (eqErrorRatio ΔG kT) ^ 2

theorem eqErrorRatio_pos (ΔG kT : ℝ) : 0 < eqErrorRatio ΔG kT :=
  Real.exp_pos _

theorem eqErrorRatio_lt_one {ΔG kT : ℝ} (hΔG : 0 < ΔG) (hkT : 0 < kT) :
    eqErrorRatio ΔG kT < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hΔG hkT))

theorem sq_lt_self_of_Ioo {f₀ : ℝ} (h0 : 0 < f₀) (h1 : f₀ < 1) :
    f₀ ^ 2 < f₀ := by
  rw [sq]
  simpa only [one_mul] using mul_lt_mul_of_pos_right h1 h0

/-- Steady-state product formation flux of a single reversible binding step
followed by catalysis at rate `v_cat`. -/
def singleStepFlux (k_on k_off v_cat : ℝ) : ℝ :=
  k_on * v_cat / (k_off + v_cat)

/-- Single-step discrimination error ratio `(k_R + v_cat) / (k_W + v_cat)`. -/
def singleStepError (k_R k_W v_cat : ℝ) : ℝ :=
  (k_R + v_cat) / (k_W + v_cat)

/-- Exact flux ratio of wrong to right product formation in a single-step
Michaelis-Menten recognition pathway. -/
theorem singleStep_flux_ratio_eq {k_on k_R k_W v_cat : ℝ}
    (hon : 0 < k_on) (hR : 0 < k_R) (hW : 0 < k_W) (hv : 0 < v_cat) :
    singleStepFlux k_on k_W v_cat / singleStepFlux k_on k_R v_cat =
      singleStepError k_R k_W v_cat := by
  dsimp only [singleStepFlux, singleStepError]
  have h1 : k_R + v_cat ≠ 0 := (add_pos hR hv).ne'
  have h2 : k_W + v_cat ≠ 0 := (add_pos hW hv).ne'
  have hon' : k_on ≠ 0 := hon.ne'
  have hv' : v_cat ≠ 0 := hv.ne'
  field_simp <;> ring

/-- **Single-Step Equilibrium Discrimination Barrier**:
Under detailed-balance binding specificity `k_R = f₀ * k_W` with `f₀ < 1`,
any positive catalytic rate `v_cat > 0` yields an error ratio strictly bounded
below by `f₀`. -/
theorem singleStepError_gt_eqErrorRatio {f₀ k_W v_cat : ℝ}
    (hf1 : f₀ < 1) (hW : 0 < k_W) (hv : 0 < v_cat) :
    f₀ < singleStepError (f₀ * k_W) k_W v_cat := by
  dsimp only [singleStepError]
  have hden : 0 < k_W + v_cat := by linarith
  rw [lt_div_iff₀ hden]
  have hv_lt : f₀ * v_cat < 1 * v_cat := mul_lt_mul_of_pos_right hf1 hv
  have hexp : f₀ * (k_W + v_cat) = f₀ * k_W + f₀ * v_cat := by ring
  linarith

/-- Steady-state flux of a two-stage Hopfield-Ninio kinetic proofreading scheme:
stage-1 activation at rate `m` followed by stage-2 incorporation at rate `v_p`
competing against irreversible proofreading discard at rate `l_off`. -/
def proofreadingFlux (k_on k_off m l_off v_p : ℝ) : ℝ :=
  (k_on * m / (k_off + m)) * (v_p / (l_off + v_p))

/-- Exact two-stage Markov branching error ratio of Hopfield-Ninio kinetic
proofreading. -/
def proofreadingError (k_R k_W m l_R l_W v_p : ℝ) : ℝ :=
  ((k_R + m) / (k_W + m)) * ((l_R + v_p) / (l_W + v_p))

/-- Exact wrong-to-right flux ratio for the two-stage Markov branching
proofreading network. -/
theorem proofreading_flux_ratio_eq {k_on k_R k_W m l_R l_W v_p : ℝ}
    (hon : 0 < k_on) (hR : 0 < k_R) (hW : 0 < k_W) (hm : 0 < m)
    (hlR : 0 < l_R) (hlW : 0 < l_W) (hv : 0 < v_p) :
    proofreadingFlux k_on k_W m l_W v_p / proofreadingFlux k_on k_R m l_R v_p =
      proofreadingError k_R k_W m l_R l_W v_p := by
  dsimp only [proofreadingFlux, proofreadingError]
  have h1 : k_R + m ≠ 0 := (add_pos hR hm).ne'
  have h2 : k_W + m ≠ 0 := (add_pos hW hm).ne'
  have h3 : l_R + v_p ≠ 0 := (add_pos hlR hv).ne'
  have h4 : l_W + v_p ≠ 0 := (add_pos hlW hv).ne'
  have hon' : k_on ≠ 0 := hon.ne'
  have hm' : m ≠ 0 := hm.ne'
  have hv' : v_p ≠ 0 := hv.ne'
  field_simp <;> ring

/-- Every finite-rate two-stage proofreading network with stage specificities
`k_R = f₀ * k_W` and `l_R = f₀ * l_W` is bounded strictly below by `f₀^2`. -/
theorem proofreadingError_gt_sq {f₀ k_W m l_W v_p : ℝ}
    (hf0 : 0 < f₀) (hf1 : f₀ < 1) (hW : 0 < k_W) (hl : 0 < l_W)
    (hm : 0 < m) (hv : 0 < v_p) :
    f₀ ^ 2 < proofreadingError (f₀ * k_W) k_W m (f₀ * l_W) l_W v_p := by
  have h1 : f₀ < (f₀ * k_W + m) / (k_W + m) :=
    singleStepError_gt_eqErrorRatio hf1 hW hm
  have h2 : f₀ < (f₀ * l_W + v_p) / (l_W + v_p) :=
    singleStepError_gt_eqErrorRatio hf1 hl hv
  have hstep1 : f₀ * f₀ < ((f₀ * k_W + m) / (k_W + m)) * f₀ :=
    mul_lt_mul_of_pos_right h1 hf0
  have hpos1 : 0 < (f₀ * k_W + m) / (k_W + m) := hf0.trans h1
  have hstep2 :
      ((f₀ * k_W + m) / (k_W + m)) * f₀ <
        ((f₀ * k_W + m) / (k_W + m)) * ((f₀ * l_W + v_p) / (l_W + v_p)) :=
    mul_lt_mul_of_pos_left h2 hpos1
  dsimp only [proofreadingError]
  rw [sq]
  exact hstep1.trans hstep2

/-- **Exact Finite-Rate Proofreading Criterion**:
For `f₀ < 1` and positive rates `k_W, l_W, m, v_p`, two-stage kinetic
proofreading strictly beats the equilibrium barrier `f₀` if and only if the
forward kinetic product satisfies `m * v_p < f₀ * k_W * l_W`. -/
theorem proofreadingError_lt_eqErrorRatio_iff {f₀ k_W m l_W v_p : ℝ}
    (hf1 : f₀ < 1) (hW : 0 < k_W) (hl : 0 < l_W)
    (hm : 0 < m) (hv : 0 < v_p) :
    proofreadingError (f₀ * k_W) k_W m (f₀ * l_W) l_W v_p < f₀ ↔
      m * v_p < f₀ * k_W * l_W := by
  dsimp only [proofreadingError]
  have hden1 : 0 < k_W + m := by linarith
  have hden2 : 0 < l_W + v_p := by linarith
  have hden : 0 < (k_W + m) * (l_W + v_p) := mul_pos hden1 hden2
  rw [div_mul_div_comm, div_lt_iff₀ hden]
  have hdiff :
      f₀ * ((k_W + m) * (l_W + v_p)) - (f₀ * k_W + m) * (f₀ * l_W + v_p) =
        (1 - f₀) * (f₀ * k_W * l_W - m * v_p) := by
    ring
  have h1f : 0 < 1 - f₀ := by linarith
  constructor
  · intro hlt
    have hpos : 0 < (1 - f₀) * (f₀ * k_W * l_W - m * v_p) := by linarith
    have hsub : 0 < f₀ * k_W * l_W - m * v_p := (mul_pos_iff_of_pos_left h1f).mp hpos
    linarith
  · intro hlt
    have hpos : 0 < (1 - f₀) * (f₀ * k_W * l_W - m * v_p) := mul_pos h1f (by linarith)
    linarith

/-- Reduced-form finite-drive Hopfield-Ninio proofreading error ratio
`f₀ * (1 + f₀ * γ) / (f₀ + γ)` parameterized by a thermodynamic cycle drive
ratio `γ = exp(Δμ / kT) > 0` (recovering `f₀` at equilibrium `γ = 1`, and
strictly bounded below by `f₀^2` while approaching `f₀^2` as `γ → ∞`). -/
def finiteDriveError (f₀ γ : ℝ) : ℝ :=
  f₀ * (1 + f₀ * γ) / (f₀ + γ)

theorem finiteDriveError_at_one {f₀ : ℝ} (hf0 : 0 < f₀) :
    finiteDriveError f₀ 1 = f₀ := by
  dsimp only [finiteDriveError]
  have hne : f₀ + 1 ≠ 0 := (by linarith : (0 : ℝ) < f₀ + 1).ne'
  field_simp <;> ring

theorem finiteDriveError_gt_sq {f₀ γ : ℝ} (hf0 : 0 < f₀) (hf1 : f₀ < 1) (hγ : 0 < γ) :
    f₀ ^ 2 < finiteDriveError f₀ γ := by
  dsimp only [finiteDriveError]
  have hden : 0 < f₀ + γ := by linarith
  rw [lt_div_iff₀ hden]
  have hfac : f₀ * (1 + f₀ * γ) - f₀ ^ 2 * (f₀ + γ) = f₀ * (1 - f₀) * (1 + f₀) := by ring
  have hpos : 0 < f₀ * (1 - f₀) * (1 + f₀) :=
    mul_pos (mul_pos hf0 (by linarith)) (by linarith)
  linarith

theorem finiteDriveError_lt_eqErrorRatio_iff {f₀ γ : ℝ}
    (hf0 : 0 < f₀) (hf1 : f₀ < 1) (hγ : 0 < γ) :
    finiteDriveError f₀ γ < f₀ ↔ 1 < γ := by
  dsimp only [finiteDriveError]
  have hden : 0 < f₀ + γ := by linarith
  rw [div_lt_iff₀ hden]
  have hdiff : f₀ * (f₀ + γ) - f₀ * (1 + f₀ * γ) = f₀ * (1 - f₀) * (γ - 1) := by ring
  have hc : 0 < f₀ * (1 - f₀) := mul_pos hf0 (by linarith)
  constructor
  · intro hlt
    have hpos : 0 < f₀ * (1 - f₀) * (γ - 1) := by linarith
    have hsub : 0 < γ - 1 := (mul_pos_iff_of_pos_left hc).mp hpos
    linarith
  · intro hgt
    have hpos : 0 < f₀ * (1 - f₀) * (γ - 1) := mul_pos hc (by linarith)
    linarith

/-- **Thermodynamic Work Requirement for Proofreading Fidelity**:
With cycle drive `γ = Real.exp (Δμ / kT)`, the reduced-form finite-drive
proofreading error strictly beats the equilibrium error barrier
`f₀ = Real.exp (-(ΔG / kT))` if and only if external free-energy dissipation is
strictly positive (`0 < Δμ`). -/
theorem finiteDriveError_beats_equilibrium_iff_pos_drive {ΔG kT Δμ : ℝ}
    (hΔG : 0 < ΔG) (hkT : 0 < kT) :
    finiteDriveError (eqErrorRatio ΔG kT) (Real.exp (Δμ / kT)) < eqErrorRatio ΔG kT ↔
      0 < Δμ := by
  have hf0 : 0 < eqErrorRatio ΔG kT := eqErrorRatio_pos ΔG kT
  have hf1 : eqErrorRatio ΔG kT < 1 := eqErrorRatio_lt_one hΔG hkT
  rw [finiteDriveError_lt_eqErrorRatio_iff hf0 hf1 (Real.exp_pos _), Real.one_lt_exp_iff]
  constructor
  · intro hdiv
    have hmul : 0 < (Δμ / kT) * kT := mul_pos hdiv hkT
    rw [div_mul_cancel₀ Δμ hkT.ne'] at hmul
    exact hmul
  · intro hμ
    exact div_pos hμ hkT

/-- **Hopfield-Ninio Kinetic Proofreading Squares Discrimination at Energy Cost**:
For every binding gap `ΔG > 0`, thermal scale `kT > 0`, and positive off/catalytic
rates `k_W, l_W, v_cat > 0`, with `f₀ := eqErrorRatio ΔG kT`:
1. `0 < f₀ < 1` and `f₀^2 < f₀` strictly.
2. Every single-step equilibrium pathway satisfies `f₀ < singleStepError (f₀ * k_W) k_W v_cat`.
3. The ideal two-stage proofreading error equals `f₀^2` and strictly beats `f₀`.
4. For every tolerance `ε > 0`, explicit positive two-stage Markov rates
   `m > 0, v_p > 0` achieve `f₀^2 < proofreadingError`, `proofreadingError < f₀`,
   and `proofreadingError < f₀^2 + ε`.
5. Under the reduced-form finite-drive formula `finiteDriveError` with chemical
   free-energy drive `Δμ`, zero drive (`Δμ = 0`) recovers exactly the
   equilibrium floor `f₀`, and beating `f₀` holds if and only if `0 < Δμ`. -/
theorem kinetic_proofreading_squares_discrimination_at_energy_cost
    {ΔG kT k_W l_W v_cat : ℝ}
    (hΔG : 0 < ΔG) (hkT : 0 < kT) (hW : 0 < k_W) (hl : 0 < l_W) (hv : 0 < v_cat) :
    let f₀ := eqErrorRatio ΔG kT
    (0 < f₀ ∧ f₀ < 1 ∧ f₀ ^ 2 < f₀) ∧
    f₀ < singleStepError (f₀ * k_W) k_W v_cat ∧
    (idealProofreadingError ΔG kT = f₀ ^ 2 ∧ idealProofreadingError ΔG kT < f₀) ∧
    (∀ ε > 0, ∃ m v_p : ℝ, 0 < m ∧ 0 < v_p ∧
      f₀ ^ 2 < proofreadingError (f₀ * k_W) k_W m (f₀ * l_W) l_W v_p ∧
      proofreadingError (f₀ * k_W) k_W m (f₀ * l_W) l_W v_p < f₀ ∧
      proofreadingError (f₀ * k_W) k_W m (f₀ * l_W) l_W v_p < f₀ ^ 2 + ε) ∧
    (finiteDriveError f₀ (Real.exp (0 / kT)) = f₀ ∧
      ∀ Δμ : ℝ, finiteDriveError f₀ (Real.exp (Δμ / kT)) < f₀ ↔ 0 < Δμ) := by
  dsimp only
  let f₀ : ℝ := eqErrorRatio ΔG kT
  have hf0 : 0 < f₀ := eqErrorRatio_pos ΔG kT
  have hf1 : f₀ < 1 := eqErrorRatio_lt_one hΔG hkT
  have hsq : f₀ ^ 2 < f₀ := sq_lt_self_of_Ioo hf0 hf1
  refine ⟨⟨hf0, hf1, hsq⟩,
    singleStepError_gt_eqErrorRatio hf1 hW hv,
    ⟨rfl, hsq⟩,
    ?_,
    ⟨?_, fun Δμ => finiteDriveError_beats_equilibrium_iff_pos_drive hΔG hkT⟩⟩
  · intro ε hε
    let δ : ℝ := min (f₀ / 2) (min (1 / 2) (ε / 4))
    have hδ_pos : 0 < δ :=
      lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    have hδ_f0 : δ ≤ f₀ / 2 := min_le_left _ _
    have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eps : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    let m : ℝ := δ * k_W
    let v_p : ℝ := δ * l_W
    have hm : 0 < m := mul_pos hδ_pos hW
    have hvp : 0 < v_p := mul_pos hδ_pos hl
    refine ⟨m, v_p, hm, hvp,
      proofreadingError_gt_sq hf0 hf1 hW hl hm hvp, ?_, ?_⟩
    · rw [proofreadingError_lt_eqErrorRatio_iff hf1 hW hl hm hvp]
      have hδsq : δ ^ 2 < f₀ := by
        have h1 : δ * δ ≤ (f₀ / 2) * δ :=
          mul_le_mul_of_nonneg_right hδ_f0 hδ_pos.le
        have h2 : (f₀ / 2) * δ ≤ (f₀ / 2) * (f₀ / 2) :=
          mul_le_mul_of_nonneg_left hδ_f0 (by linarith)
        have h3 : (f₀ / 2) * (f₀ / 2) = f₀ ^ 2 / 4 := by ring
        rw [sq]
        linarith
      have hkl : 0 < k_W * l_W := mul_pos hW hl
      have hmv : m * v_p = δ ^ 2 * (k_W * l_W) := by
        dsimp only [m, v_p]
        ring
      have hmul : δ ^ 2 * (k_W * l_W) < f₀ * (k_W * l_W) :=
        mul_lt_mul_of_pos_right hδsq hkl
      rw [hmv, mul_assoc]
      exact hmul
    · have hsimp :
          proofreadingError (f₀ * k_W) k_W m (f₀ * l_W) l_W v_p =
            ((f₀ + δ) / (1 + δ)) ^ 2 := by
        dsimp only [proofreadingError, m, v_p]
        have h1 : k_W + δ * k_W ≠ 0 := (add_pos hW (mul_pos hδ_pos hW)).ne'
        have h2 : l_W + δ * l_W ≠ 0 := (add_pos hl (mul_pos hδ_pos hl)).ne'
        have h3 : 1 + δ ≠ 0 := (by linarith : (0 : ℝ) < 1 + δ).ne'
        field_simp <;> ring
      have hfrac_lt : (f₀ + δ) / (1 + δ) < f₀ + δ := by
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
        have hprod : 0 < (f₀ + δ) * δ := mul_pos (by linarith) hδ_pos
        have hexp : (f₀ + δ) * (1 + δ) = (f₀ + δ) + (f₀ + δ) * δ := by ring
        linarith
      have hfrac_pos : 0 < (f₀ + δ) / (1 + δ) :=
        div_pos (by linarith) (by linarith)
      have hsq_lt : ((f₀ + δ) / (1 + δ)) ^ 2 < (f₀ + δ) ^ 2 := by
        have hmul1 : ((f₀ + δ) / (1 + δ)) * ((f₀ + δ) / (1 + δ)) <
            (f₀ + δ) * ((f₀ + δ) / (1 + δ)) :=
          mul_lt_mul_of_pos_right hfrac_lt hfrac_pos
        have hmul2 : (f₀ + δ) * ((f₀ + δ) / (1 + δ)) < (f₀ + δ) * (f₀ + δ) :=
          mul_lt_mul_of_pos_left hfrac_lt (by linarith)
        rw [sq, sq]
        exact hmul1.trans hmul2
      have hterm : 2 * f₀ * δ + δ ^ 2 < 4 * δ := by
        have hfδ : f₀ * δ < 1 * δ := mul_lt_mul_of_pos_right hf1 hδ_pos
        have hδ2 : δ * δ ≤ (1 / 2) * δ := mul_le_mul_of_nonneg_right hδ_half hδ_pos.le
        rw [sq, mul_assoc]
        linarith
      have h4 : 4 * δ ≤ ε := by linarith
      have hexp_eq : (f₀ + δ) ^ 2 = f₀ ^ 2 + (2 * f₀ * δ + δ ^ 2) := by ring
      rw [hsimp]
      linarith
  · rw [zero_div, Real.exp_zero]
    exact finiteDriveError_at_one hf0

end HopfieldNinioKineticProofreading

end

section ClosureOfConstraints

/-- Strict asymmetry of a directed maintenance relation (`a` maintains `b`
precludes `b` directly maintaining `a`). -/
def IsAsymmetric {C : Type*} (R : C → C → Prop) : Prop :=
  ∀ a b, R a b → ¬ R b a

/-- Acyclicity of a maintenance relation: no constraint transitively maintains itself. -/
def IsAcyclic {C : Type*} (Maintains : C → C → Prop) : Prop :=
  ∀ x : C, ¬ Relation.TransGen Maintains x x

/-- Montevil-Mossio organizational closure of constraints on a finite set `S`:
every constraint in `S` is maintained by at least one constraint in `S`. -/
def IsConstraintClosed {C : Type*} (Maintains : C → C → Prop) (S : Finset C) : Prop :=
  ∀ c ∈ S, ∃ c' ∈ S, Maintains c' c

/-- An unmaintained root inside `S`: a constraint `r ∈ S` maintained by no
element of `S`, therefore requiring external maintenance outside `S`. -/
def IsUnmaintainedRoot {C : Type*} (Maintains : C → C → Prop) (S : Finset C) (r : C) : Prop :=
  r ∈ S ∧ ∀ c' ∈ S, ¬ Maintains c' r

private theorem acyclic_finset_has_unmaintained_root_aux
    {C : Type*} [DecidableEq C] (Maintains : C → C → Prop)
    (hAcyc : IsAcyclic Maintains) :
    ∀ (n : ℕ) (S : Finset C), S.card = n → S.Nonempty →
      ∃ r, IsUnmaintainedRoot Maintains S r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hne
    obtain ⟨x, hx⟩ := hne
    by_cases hroot : ∀ c' ∈ S, ¬ Maintains c' x
    · exact ⟨x, hx, hroot⟩
    · push Not at hroot
      obtain ⟨y₀, hy₀S, hy₀x⟩ := hroot
      classical
      let T : Finset C := S.filter (fun y => Relation.TransGen Maintains y x)
      have hTne : T.Nonempty :=
        ⟨y₀, Finset.mem_filter.mpr ⟨hy₀S, Relation.TransGen.single hy₀x⟩⟩
      have hTsub : T ⊆ S.erase x := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨?_, hy'.1⟩
        intro hyx
        rw [hyx] at hy'
        exact hAcyc x hy'.2
      have hTlt : T.card < n := by
        have hle : T.card ≤ (S.erase x).card := Finset.card_le_card hTsub
        have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
        omega
      obtain ⟨r, hrT, hrMin⟩ := ih T.card hTlt T rfl hTne
      have hr' := Finset.mem_filter.mp hrT
      refine ⟨r, hr'.1, ?_⟩
      intro c' hc'S hc'r
      have hc'T : c' ∈ T :=
        Finset.mem_filter.mpr ⟨hc'S, Relation.TransGen.head hc'r hr'.2⟩
      exact hrMin c' hc'T hc'r

/-- Every nonempty finite acyclic constraint cascade contains an unmaintained
root requiring external synthesis or repair. -/
theorem acyclic_finset_has_unmaintained_root
    {C : Type*} [DecidableEq C] (Maintains : C → C → Prop)
    (hAcyc : IsAcyclic Maintains) (S : Finset C) (hne : S.Nonempty) :
    ∃ r, IsUnmaintainedRoot Maintains S r :=
  acyclic_finset_has_unmaintained_root_aux Maintains hAcyc S.card S rfl hne

/-- No nonempty finite acyclic cascade can achieve organizational closure of constraints. -/
theorem acyclic_cascade_not_constraintClosed
    {C : Type*} [DecidableEq C] (Maintains : C → C → Prop)
    (hAcyc : IsAcyclic Maintains) (S : Finset C) (hne : S.Nonempty) :
    ¬ IsConstraintClosed Maintains S := by
  intro hClosed
  obtain ⟨r, hrS, hrMin⟩ := acyclic_finset_has_unmaintained_root Maintains hAcyc S hne
  obtain ⟨c', hc'S, hc'r⟩ := hClosed r hrS
  exact hrMin c' hc'S hc'r

private theorem transGen_mono {C : Type*} {R₁ R₂ : C → C → Prop}
    (hsub : ∀ a b, R₁ a b → R₂ a b) {a b : C} (h : Relation.TransGen R₁ a b) :
    Relation.TransGen R₂ a b := by
  induction h with
  | single hab => exact Relation.TransGen.single (hsub _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hsub _ _ hbc)

private theorem transGen_left_mem {C : Type*} {Maintains : C → C → Prop} {S : Finset C}
    {a b : C} (h : Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Maintains u v) a b) :
    a ∈ S := by
  induction h with
  | single hab => exact hab.1
  | tail _ _ ih => exact ih

/-- Any nonempty finite constraint-closed set must contain a directed
maintenance cycle inside `S` (and has zero internal unmaintained roots). -/
theorem constraintClosed_implies_cycle
    {C : Type*} [DecidableEq C] (Maintains : C → C → Prop)
    {S : Finset C} (hne : S.Nonempty) (hClosed : IsConstraintClosed Maintains S) :
    (∃ x ∈ S, Relation.TransGen Maintains x x) ∧
    (∀ r, ¬ IsUnmaintainedRoot Maintains S r) := by
  refine ⟨?_, fun r ⟨hrS, hrMin⟩ => ?_⟩
  · by_contra hNoCycle
    push Not at hNoCycle
    let R : C → C → Prop := fun u v => u ∈ S ∧ v ∈ S ∧ Maintains u v
    have hAcyc : IsAcyclic R := by
      intro x hx
      have hxS : x ∈ S := transGen_left_mem hx
      exact hNoCycle x hxS (transGen_mono (fun _ _ h => h.2.2) hx)
    obtain ⟨r, hrS, hrMin⟩ := acyclic_finset_has_unmaintained_root R hAcyc S hne
    obtain ⟨c', hc'S, hc'r⟩ := hClosed r hrS
    exact hrMin c' hc'S ⟨hc'S, hrS, hc'r⟩
  · obtain ⟨c', hc'S, hc'r⟩ := hClosed r hrS
    exact hrMin c' hc'S hc'r

/-- Asymmetric 3-constraint closed cycle (`0 → 1 → 2 → 0`). -/
def cycle3Maintains (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

/-- Asymmetric 3-constraint acyclic cascade (`0 → 1 → 2`). -/
def cascade3Maintains (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

theorem cycle3Maintains_asymmetric : IsAsymmetric cycle3Maintains := by
  intro a b hab hba
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hba with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

theorem cascade3Maintains_asymmetric : IsAsymmetric cascade3Maintains := by
  intro a b hab hba
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hba with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · rcases hba with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

private theorem cascade3Maintains_val_lt {a b : Fin 3} (h : cascade3Maintains a b) :
    a.val < b.val := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem cascade3Maintains_transGen_val_lt {a b : Fin 3}
    (h : Relation.TransGen cascade3Maintains a b) : a.val < b.val := by
  induction h with
  | single hab => exact cascade3Maintains_val_lt hab
  | tail _ hbc ih => exact lt_trans ih (cascade3Maintains_val_lt hbc)

theorem cascade3Maintains_acyclic : IsAcyclic cascade3Maintains :=
  fun x hx => lt_irrefl x.val (cascade3Maintains_transGen_val_lt hx)

theorem cycle3Maintains_closed : IsConstraintClosed cycle3Maintains Finset.univ := by
  intro c _
  fin_cases c
  · exact ⟨2, Finset.mem_univ _, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, Finset.mem_univ _, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem cascade3Maintains_root_zero :
    IsUnmaintainedRoot cascade3Maintains Finset.univ (0 : Fin 3) := by
  refine ⟨Finset.mem_univ _, fun _ _ h => ?_⟩
  rcases h with ⟨_, h0⟩ | ⟨_, h0⟩ <;> exact absurd h0 (by decide)

/-- **Montevil-Mossio Closure of Constraints Strictly Separates Closed Cycles
from Acyclic Cascades (While Remaining Coupled to Positive Drive)**:
1. Every nonempty finite acyclic constraint network possesses an unmaintained
   root and cannot be constraint-closed.
2. Every nonempty finite constraint-closed network contains a directed cycle
   and has zero internal unmaintained roots.
3. On `Fin 3`, the strictly asymmetric cycle `cycle3Maintains` achieves full
   root-free closure, whereas the strictly asymmetric cascade
   `cascade3Maintains` is acyclic, has unmaintained root `0`, and fails closure.
4. Coupling with the reduced-form finite-drive proofreading law shows that for
   any binding specificity gap `ΔG > 0` and thermal scale `kT > 0`, beating the
   equilibrium error bound `eqErrorRatio ΔG kT` under `finiteDriveError` still
   requires strictly positive external chemical free-energy drive `0 < Δμ`. -/
theorem constraint_closure_strictly_stronger_than_acyclic_cascade
    {ΔG kT : ℝ} (hΔG : 0 < ΔG) (hkT : 0 < kT) :
    (∀ (C : Type) [DecidableEq C] (M : C → C → Prop) (S : Finset C),
      S.Nonempty → IsAcyclic M →
        (∃ r, IsUnmaintainedRoot M S r) ∧ ¬ IsConstraintClosed M S) ∧
    (∀ (C : Type) [DecidableEq C] (M : C → C → Prop) (S : Finset C),
      S.Nonempty → IsConstraintClosed M S →
        (∃ x ∈ S, Relation.TransGen M x x) ∧ ∀ r, ¬ IsUnmaintainedRoot M S r) ∧
    (IsAsymmetric cycle3Maintains ∧
      IsConstraintClosed cycle3Maintains Finset.univ ∧
      (∀ r, ¬ IsUnmaintainedRoot cycle3Maintains Finset.univ r)) ∧
    (IsAsymmetric cascade3Maintains ∧
      IsAcyclic cascade3Maintains ∧
      IsUnmaintainedRoot cascade3Maintains Finset.univ (0 : Fin 3) ∧
      ¬ IsConstraintClosed cascade3Maintains Finset.univ) ∧
    (∀ Δμ : ℝ,
      finiteDriveError (eqErrorRatio ΔG kT) (Real.exp (Δμ / kT)) < eqErrorRatio ΔG kT ↔
        0 < Δμ) := by
  refine ⟨fun _ _ M S hne hAcyc =>
      ⟨acyclic_finset_has_unmaintained_root M hAcyc S hne,
        acyclic_cascade_not_constraintClosed M hAcyc S hne⟩,
    fun _ _ M _ hne hClosed => constraintClosed_implies_cycle M hne hClosed,
    ⟨cycle3Maintains_asymmetric, cycle3Maintains_closed,
      (constraintClosed_implies_cycle cycle3Maintains
        ⟨(0 : Fin 3), Finset.mem_univ _⟩ cycle3Maintains_closed).2⟩,
    ⟨cascade3Maintains_asymmetric, cascade3Maintains_acyclic,
      cascade3Maintains_root_zero,
      acyclic_cascade_not_constraintClosed cascade3Maintains cascade3Maintains_acyclic
        Finset.univ ⟨(0 : Fin 3), Finset.mem_univ _⟩⟩,
    fun Δμ => finiteDriveError_beats_equilibrium_iff_pos_drive hΔG hkT⟩

end ClosureOfConstraints

/-! ## Part IV: Exact Two-Level Price Equation -/

noncomputable section

section TwoLevelPriceEquation

/-- Finite population partitioned into `G > 0` groups, where each group `g` has
positive size `size g > 0`, individual trait values `trait g i`, individual
fitness values `fit g i`, and strictly positive total group fitness. -/
structure GroupPopulation (G : ℕ) where
  groups_pos : 0 < G
  size : Fin G → ℕ
  size_pos : ∀ g : Fin G, 0 < size g
  trait : (g : Fin G) → Fin (size g) → ℝ
  fit : (g : Fin G) → Fin (size g) → ℝ
  groupFitSum_pos : ∀ g : Fin G, 0 < ∑ i : Fin (size g), fit g i

/-- Total population size summed over all `G` groups. -/
def totalSize {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G, (P.size g : ℝ)

/-- Relative population share `q_g = N_g / N_tot` of group `g`. -/
def groupWeight {G : ℕ} (P : GroupPopulation G) (g : Fin G) : ℝ :=
  (P.size g : ℝ) / totalSize P

/-- Within-group mean trait `z_g`. -/
def groupMeanTrait {G : ℕ} (P : GroupPopulation G) (g : Fin G) : ℝ :=
  (∑ i : Fin (P.size g), P.trait g i) / (P.size g : ℝ)

/-- Within-group mean fitness `w_g`. -/
def groupMeanFit {G : ℕ} (P : GroupPopulation G) (g : Fin G) : ℝ :=
  (∑ i : Fin (P.size g), P.fit g i) / (P.size g : ℝ)

/-- Aggregate fitness across all individuals in all groups. -/
def globalFitSum {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G, ∑ i : Fin (P.size g), P.fit g i

/-- Aggregate trait sum across all individuals in all groups. -/
def globalTraitSum {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G, ∑ i : Fin (P.size g), P.trait g i

/-- Aggregate fitness-weighted trait sum across all individuals in all groups. -/
def globalFitTraitSum {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G, ∑ i : Fin (P.size g), P.fit g i * P.trait g i

/-- Global pre-selection mean trait `z_bar`. -/
def globalMeanTrait {G : ℕ} (P : GroupPopulation G) : ℝ :=
  globalTraitSum P / totalSize P

/-- Global mean fitness `W_bar`. -/
def globalMeanFit {G : ℕ} (P : GroupPopulation G) : ℝ :=
  globalFitSum P / totalSize P

/-- Global post-selection mean trait `z_bar'` under faithful transmission. -/
def nextGlobalMeanTrait {G : ℕ} (P : GroupPopulation G) : ℝ :=
  globalFitTraitSum P / globalFitSum P

/-- One-generation change in global mean cooperative trait `Delta_z_bar = z_bar' - z_bar`. -/
def deltaMeanTrait {G : ℕ} (P : GroupPopulation G) : ℝ :=
  nextGlobalMeanTrait P - globalMeanTrait P

/-- Within-group covariance `Cov_within(w_{g,i}, z_{g,i})` inside group `g`. -/
def covWithin {G : ℕ} (P : GroupPopulation G) (g : Fin G) : ℝ :=
  (∑ i : Fin (P.size g),
    (P.fit g i - groupMeanFit P g) * (P.trait g i - groupMeanTrait P g)) / (P.size g : ℝ)

/-- Group-size-weighted expectation of within-group covariance `E_between[Cov_within]`. -/
def expectedWithinCov {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G, groupWeight P g * covWithin P g

/-- Between-group covariance `Cov_between(w_g, z_g)` weighted by group shares `q_g`. -/
def covBetween {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G,
    groupWeight P g * (groupMeanFit P g - globalMeanFit P) *
      (groupMeanTrait P g - globalMeanTrait P)

/-- Between-group trait variance `Var_between(z_g)` weighted by group shares `q_g`. -/
def varBetweenTrait {G : ℕ} (P : GroupPopulation G) : ℝ :=
  ∑ g : Fin G, groupWeight P g * (groupMeanTrait P g - globalMeanTrait P) ^ 2

/-- Total individual-level fitness-trait covariance across the full population. -/
def totalCov {G : ℕ} (P : GroupPopulation G) : ℝ :=
  (∑ g : Fin G, ∑ i : Fin (P.size g),
    (P.fit g i - globalMeanFit P) * (P.trait g i - globalMeanTrait P)) / totalSize P

theorem size_cast_pos {G : ℕ} (P : GroupPopulation G) (g : Fin G) :
    (0 : ℝ) < (P.size g : ℝ) :=
  Nat.cast_pos.mpr (P.size_pos g)

theorem totalSize_pos {G : ℕ} (P : GroupPopulation G) : 0 < totalSize P :=
  Finset.sum_pos (fun g _ => size_cast_pos P g) ⟨⟨0, P.groups_pos⟩, Finset.mem_univ _⟩

theorem groupWeight_pos {G : ℕ} (P : GroupPopulation G) (g : Fin G) :
    0 < groupWeight P g :=
  div_pos (size_cast_pos P g) (totalSize_pos P)

theorem groupMeanFit_pos {G : ℕ} (P : GroupPopulation G) (g : Fin G) :
    0 < groupMeanFit P g :=
  div_pos (P.groupFitSum_pos g) (size_cast_pos P g)

theorem globalFitSum_pos {G : ℕ} (P : GroupPopulation G) : 0 < globalFitSum P :=
  Finset.sum_pos (fun g _ => P.groupFitSum_pos g) ⟨⟨0, P.groups_pos⟩, Finset.mem_univ _⟩

theorem globalMeanFit_pos {G : ℕ} (P : GroupPopulation G) : 0 < globalMeanFit P :=
  div_pos (globalFitSum_pos P) (totalSize_pos P)

theorem sum_groupWeight {G : ℕ} (P : GroupPopulation G) :
    ∑ g : Fin G, groupWeight P g = 1 := by
  dsimp only [groupWeight]
  rw [← Finset.sum_div]
  exact div_self (totalSize_pos P).ne'

private def groupLaw {G : ℕ} (P : GroupPopulation G) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ (Fin G) where
  prob := groupWeight P
  nonneg := fun g => (groupWeight_pos P g).le
  sum_one := sum_groupWeight P

private def withinLaw {G : ℕ} (P : GroupPopulation G) (g : Fin G) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ (Fin (P.size g)) where
  prob := fun _ => (1 : ℝ) / (P.size g : ℝ)
  nonneg := fun _ => div_nonneg zero_le_one (size_cast_pos P g).le
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_self (size_cast_pos P g).ne']

private theorem popLaw_prob {G : ℕ} (P : GroupPopulation G)
    (x : Σ g : Fin G, Fin (P.size g)) :
    (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P)).prob x =
      1 / totalSize P := by
  dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw,
    groupLaw, withinLaw, groupWeight]
  rw [mul_one_div, div_div, mul_comm (totalSize P), ← div_div, div_self (size_cast_pos P x.1).ne']

private theorem expectation_withinLaw {G : ℕ} (P : GroupPopulation G) (g : Fin G)
    (f : Fin (P.size g) → ℝ) :
    DDF.Foundations.FiniteProbabilityAndTilting.expectation (withinLaw P g) f =
      (∑ i : Fin (P.size g), f i) / (P.size g : ℝ) := by
  dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation, withinLaw]
  rw [← Finset.mul_sum, mul_comm, mul_one_div]

private theorem expectation_popLaw {G : ℕ} (P : GroupPopulation G)
    (f : (Σ g : Fin G, Fin (P.size g)) → ℝ) :
    DDF.Foundations.FiniteProbabilityAndTilting.expectation
        (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P)) f =
      (∑ g : Fin G, ∑ i : Fin (P.size g), f ⟨g, i⟩) / totalSize P := by
  dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation]
  simp_rw [popLaw_prob]
  rw [← Finset.mul_sum, Fintype.sum_sigma, mul_comm, mul_one_div]

theorem sum_groupWeight_mul_meanTrait {G : ℕ} (P : GroupPopulation G) :
    ∑ g : Fin G, groupWeight P g * groupMeanTrait P g = globalMeanTrait P := by
  have h := DDF.Foundations.FiniteProbabilityAndTilting.law_of_total_expectation
    (groupLaw P) (withinLaw P) (fun x => P.trait x.1 x.2)
  dsimp only at h
  rw [expectation_popLaw] at h
  simp_rw [expectation_withinLaw] at h
  exact h.symm

theorem sum_groupWeight_mul_meanFit {G : ℕ} (P : GroupPopulation G) :
    ∑ g : Fin G, groupWeight P g * groupMeanFit P g = globalMeanFit P := by
  have h := DDF.Foundations.FiniteProbabilityAndTilting.law_of_total_expectation
    (groupLaw P) (withinLaw P) (fun x => P.fit x.1 x.2)
  dsimp only at h
  rw [expectation_popLaw] at h
  simp_rw [expectation_withinLaw] at h
  exact h.symm

private theorem covWithin_eq_hub {G : ℕ} (P : GroupPopulation G) (g : Fin G) :
    covWithin P g =
      DDF.Foundations.FiniteProbabilityAndTilting.covariance
        (withinLaw P g) (P.fit g) (P.trait g) := by
  unfold DDF.Foundations.FiniteProbabilityAndTilting.covariance
    DDF.Foundations.FiniteProbabilityAndTilting.centered
  simp_rw [expectation_withinLaw]
  rfl

private theorem covBetween_eq_hub {G : ℕ} (P : GroupPopulation G) :
    covBetween P =
      DDF.Foundations.FiniteProbabilityAndTilting.covariance
        (groupLaw P) (groupMeanFit P) (groupMeanTrait P) := by
  unfold covBetween DDF.Foundations.FiniteProbabilityAndTilting.covariance
    DDF.Foundations.FiniteProbabilityAndTilting.centered
  have hF : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (groupLaw P) (groupMeanFit P) = globalMeanFit P :=
    sum_groupWeight_mul_meanFit P
  have hT : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (groupLaw P) (groupMeanTrait P) = globalMeanTrait P :=
    sum_groupWeight_mul_meanTrait P
  simp_rw [hF, hT]
  dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation, groupLaw]
  exact Finset.sum_congr rfl fun g _ => by ring

private theorem totalCov_eq_hub {G : ℕ} (P : GroupPopulation G) :
    totalCov P =
      DDF.Foundations.FiniteProbabilityAndTilting.covariance
        (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P))
        (fun x => P.fit x.1 x.2) (fun x => P.trait x.1 x.2) := by
  unfold DDF.Foundations.FiniteProbabilityAndTilting.covariance
    DDF.Foundations.FiniteProbabilityAndTilting.centered
  simp_rw [expectation_popLaw]
  rfl

private theorem weightedExpectation_popLaw_fit_trait {G : ℕ} (P : GroupPopulation G) :
    DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation
        (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P))
        (fun x => P.fit x.1 x.2) (fun x => P.trait x.1 x.2) =
      nextGlobalMeanTrait P := by
  unfold DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation
  rw [expectation_popLaw, expectation_popLaw]
  exact div_div_div_cancel_right₀ (totalSize_pos P).ne' _ _

theorem covWithin_eq {G : ℕ} (P : GroupPopulation G) (g : Fin G) :
    covWithin P g =
      (∑ i : Fin (P.size g), P.fit g i * P.trait g i) / (P.size g : ℝ) -
        groupMeanFit P g * groupMeanTrait P g := by
  rw [covWithin_eq_hub, DDF.Foundations.FiniteProbabilityAndTilting.covariance_eq_mixed_moment]
  simp_rw [expectation_withinLaw]
  rfl

theorem covBetween_eq {G : ℕ} (P : GroupPopulation G) :
    covBetween P =
      (∑ g : Fin G, groupWeight P g * groupMeanFit P g * groupMeanTrait P g) -
        globalMeanFit P * globalMeanTrait P := by
  rw [covBetween_eq_hub, DDF.Foundations.FiniteProbabilityAndTilting.covariance_eq_mixed_moment]
  have hF : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (groupLaw P) (groupMeanFit P) = globalMeanFit P :=
    sum_groupWeight_mul_meanFit P
  have hT : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (groupLaw P) (groupMeanTrait P) = globalMeanTrait P :=
    sum_groupWeight_mul_meanTrait P
  rw [hF, hT]
  dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.expectation, groupLaw]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by ring

theorem totalCov_eq {G : ℕ} (P : GroupPopulation G) :
    totalCov P =
      globalFitTraitSum P / totalSize P - globalMeanFit P * globalMeanTrait P := by
  rw [totalCov_eq_hub, DDF.Foundations.FiniteProbabilityAndTilting.covariance_eq_mixed_moment]
  simp_rw [expectation_popLaw]
  rfl

private theorem withinLaw_fit_fun {G : ℕ} (P : GroupPopulation G) :
    (fun g => DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (withinLaw P g) (fun i => P.fit g i)) = groupMeanFit P :=
  funext fun g => expectation_withinLaw P g (P.fit g)

private theorem withinLaw_trait_fun {G : ℕ} (P : GroupPopulation G) :
    (fun g => DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (withinLaw P g) (fun i => P.trait g i)) = groupMeanTrait P :=
  funext fun g => expectation_withinLaw P g (P.trait g)

private theorem withinLaw_cov_fun {G : ℕ} (P : GroupPopulation G) :
    (fun g => DDF.Foundations.FiniteProbabilityAndTilting.covariance
      (withinLaw P g) (fun i => P.fit g i) (fun i => P.trait g i)) = covWithin P :=
  funext fun g => (covWithin_eq_hub P g).symm

/-- Exact law of total covariance across group partitions. -/
theorem law_of_total_covariance {G : ℕ} (P : GroupPopulation G) :
    totalCov P = covBetween P + expectedWithinCov P := by
  rw [totalCov_eq_hub, covBetween_eq_hub]
  have h := DDF.Foundations.FiniteProbabilityAndTilting.law_of_total_covariance
    (groupLaw P) (withinLaw P) (fun x => P.fit x.1 x.2) (fun x => P.trait x.1 x.2)
  dsimp only at h
  rw [withinLaw_fit_fun, withinLaw_trait_fun, withinLaw_cov_fun] at h
  exact h

theorem expectedWithinCov_eq {G : ℕ} (P : GroupPopulation G) :
    expectedWithinCov P =
      globalFitTraitSum P / totalSize P -
        ∑ g : Fin G, groupWeight P g * groupMeanFit P g * groupMeanTrait P g := by
  have h := law_of_total_covariance P
  rw [totalCov_eq, covBetween_eq] at h
  linarith

/-- Exact single-level Price equation (under faithful transmission) relating
`W_bar * Delta_z_bar` to total individual-level fitness-trait covariance. -/
theorem total_covariance_price_equation {G : ℕ} (P : GroupPopulation G) :
    globalMeanFit P * deltaMeanTrait P = totalCov P := by
  have hw : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P))
      (fun x => P.fit x.1 x.2) ≠ 0 := by
    rw [expectation_popLaw]
    exact (globalMeanFit_pos P).ne'
  have h := DDF.Foundations.FiniteProbabilityAndTilting.price_equation_mul_exact
    (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P))
    (fun x => P.fit x.1 x.2) (fun x => P.trait x.1 x.2) (fun _ => 0) hw
  simp only [add_zero, mul_zero,
    DDF.Foundations.FiniteProbabilityAndTilting.expectation_const] at h
  rw [weightedExpectation_popLaw_fit_trait, expectation_popLaw, expectation_popLaw,
    ← totalCov_eq_hub] at h
  exact h

theorem globalMeanFit_mul_deltaMeanTrait {G : ℕ} (P : GroupPopulation G) :
    globalMeanFit P * deltaMeanTrait P =
      globalFitTraitSum P / totalSize P - globalMeanFit P * globalMeanTrait P := by
  rw [total_covariance_price_equation, totalCov_eq]

/-- **Exact Two-Level Price Identity**:
For every finite multi-group population `P : GroupPopulation G` with arbitrary
positive group sizes under faithful transmission (zero transmission-bias term),
`W_bar * Delta_z_bar = Cov_between(w_g, z_g) + E_between[Cov_within(w_{g,i}, z_{g,i})]`. -/
theorem two_level_price_equation_exact {G : ℕ} (P : GroupPopulation G) :
    globalMeanFit P * deltaMeanTrait P = covBetween P + expectedWithinCov P := by
  have hw : DDF.Foundations.FiniteProbabilityAndTilting.expectation
      (DDF.Foundations.FiniteProbabilityAndTilting.mixtureLaw (groupLaw P) (withinLaw P))
      (fun x => P.fit x.1 x.2) ≠ 0 := by
    rw [expectation_popLaw]
    exact (globalMeanFit_pos P).ne'
  have h := DDF.Foundations.FiniteProbabilityAndTilting.two_level_price_equation_exact
    (groupLaw P) (withinLaw P) (fun x => P.fit x.1 x.2) (fun x => P.trait x.1 x.2)
    (fun _ => 0) hw
  dsimp only at h
  simp only [add_zero, mul_zero,
    DDF.Foundations.FiniteProbabilityAndTilting.expectation_const] at h
  rw [withinLaw_fit_fun, withinLaw_trait_fun, withinLaw_cov_fun, ← covBetween_eq_hub,
    weightedExpectation_popLaw_fit_trait, expectation_popLaw, expectation_popLaw] at h
  have hmul := congrArg (globalMeanFit P * ·) h
  change globalMeanFit P * deltaMeanTrait P =
    globalMeanFit P * ((covBetween P + expectedWithinCov P) / globalMeanFit P) at hmul
  rw [mul_div_cancel₀ _ (globalMeanFit_pos P).ne'] at hmul
  exact hmul

/-- Vanishing between-group trait variance forces between-group covariance to zero. -/
theorem covBetween_eq_zero_of_varBetweenTrait_eq_zero {G : ℕ} (P : GroupPopulation G)
    (hvar : varBetweenTrait P = 0) :
    covBetween P = 0 := by
  dsimp only [varBetweenTrait] at hvar
  have hnonneg : ∀ g ∈ (Finset.univ : Finset (Fin G)),
      0 ≤ groupWeight P g * (groupMeanTrait P g - globalMeanTrait P) ^ 2 :=
    fun g _ => mul_nonneg (groupWeight_pos P g).le (sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hvar
  dsimp only [covBetween]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hg0 := hzero g hg
  have hsq0 : (groupMeanTrait P g - globalMeanTrait P) ^ 2 = 0 :=
    (mul_eq_zero.mp hg0).resolve_left (groupWeight_pos P g).ne'
  have hdiff0 : groupMeanTrait P g - globalMeanTrait P = 0 := sq_eq_zero_iff.mp hsq0
  rw [hdiff0, mul_zero]

/-- Any single panmictic group (`G = 1`) has identically zero between-group trait
variance and zero between-group covariance. -/
theorem single_group_varBetweenTrait_eq_zero (P : GroupPopulation 1) :
    varBetweenTrait P = 0 ∧ covBetween P = 0 := by
  have hw0 : groupWeight P 0 = 1 := by
    have hw := sum_groupWeight P
    rw [Fin.sum_univ_one] at hw
    exact hw
  have hmean : globalMeanTrait P = groupMeanTrait P 0 := by
    rw [← sum_groupWeight_mul_meanTrait, Fin.sum_univ_one, hw0, one_mul]
  have hvar : varBetweenTrait P = 0 := by
    dsimp only [varBetweenTrait]
    rw [Fin.sum_univ_one, hmean, sub_self, sq, mul_zero, mul_zero]
  exact ⟨hvar, covBetween_eq_zero_of_varBetweenTrait_eq_zero P hvar⟩

/-- **Free-Rider Collapse vs. Multi-Level Coherence Survival**:
When within-group selection strictly favors free-riders (`expectedWithinCov P < 0`):
1. Global cooperative coherence strictly increases (`0 < deltaMeanTrait P`) if
   and only if between-group covariance strictly exceeds the magnitude of
   within-group free-rider selection (`-expectedWithinCov P < covBetween P`).
2. Whenever between-group trait variance vanishes (`varBetweenTrait P = 0`),
   between-group covariance collapses to `0` and global cooperative coherence
   strictly declines (`deltaMeanTrait P < 0`). -/
theorem between_group_coherence_overcomes_within_group_free_riding_iff
    {G : ℕ} (P : GroupPopulation G) (hFree : expectedWithinCov P < 0) :
    (0 < deltaMeanTrait P ↔ -expectedWithinCov P < covBetween P) ∧
    (varBetweenTrait P = 0 → covBetween P = 0 ∧ deltaMeanTrait P < 0) := by
  have hW : 0 < globalMeanFit P := globalMeanFit_pos P
  have hPrice := two_level_price_equation_exact P
  constructor
  · constructor
    · intro hpos
      have hmul : 0 < globalMeanFit P * deltaMeanTrait P := mul_pos hW hpos
      linarith
    · intro hcov
      have hmul : 0 < globalMeanFit P * deltaMeanTrait P := by linarith
      exact (mul_pos_iff_of_pos_left hW).mp hmul
  · intro hvar
    have hcov0 : covBetween P = 0 := covBetween_eq_zero_of_varBetweenTrait_eq_zero P hvar
    refine ⟨hcov0, ?_⟩
    have hneg' : 0 < globalMeanFit P * (-deltaMeanTrait P) := by
      rw [mul_neg]
      linarith
    have hpos' : 0 < -deltaMeanTrait P := (mul_pos_iff_of_pos_left hW).mp hneg'
    linarith

/-- In any single panmictic group (`G = 1`), within-group free-rider advantage
unavoidably drives global cooperative coherence strictly downward. -/
theorem panmictic_single_group_collapses_under_freeriding
    (P : GroupPopulation 1) (hFree : expectedWithinCov P < 0) :
    varBetweenTrait P = 0 ∧ covBetween P = 0 ∧ deltaMeanTrait P < 0 := by
  obtain ⟨hvar, hcov⟩ := single_group_varBetweenTrait_eq_zero P
  have hcoll := (between_group_coherence_overcomes_within_group_free_riding_iff P hFree).2 hvar
  exact ⟨hvar, hcov, hcoll.2⟩

private def cohTrait (g : Fin 2) (i : Fin 3) : ℝ :=
  match g.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, _ => 0
  | _, 0 => 1
  | _, _ => 0

private def cohFit (g : Fin 2) (i : Fin 3) : ℝ :=
  match g.val, i.val with
  | 0, 0 => 9
  | 0, 1 => 9
  | 0, _ => 10
  | _, 0 => 5
  | _, _ => 6

/-- Concrete two-group multi-level population (`N_0 = N_1 = 3`):
Group 0 has 2 cooperators (`fit = 9`) and 1 free-rider (`fit = 10`);
Group 1 has 1 cooperator (`fit = 5`) and 2 free-riders (`fit = 6`).
Within every group free-riders strictly out-reproduce cooperators, yet
between-group selection increases global cooperation from `1 / 2` to `23 / 45`. -/
def twoGroupCoherencePop : GroupPopulation 2 where
  groups_pos := by norm_num
  size := fun _ => 3
  size_pos := fun _ => by norm_num
  trait := cohTrait
  fit := cohFit
  groupFitSum_pos := fun g => by
    fin_cases g
    · dsimp only
      rw [Fin.sum_univ_three]
      change (0 : ℝ) < 9 + 9 + 10
      norm_num
    · dsimp only
      rw [Fin.sum_univ_three]
      change (0 : ℝ) < 5 + 6 + 6
      norm_num

theorem twoGroupCoherencePop_totalSize : totalSize twoGroupCoherencePop = 6 := by
  dsimp only [totalSize, twoGroupCoherencePop]
  rw [Fin.sum_univ_two]
  norm_num

theorem twoGroupCoherencePop_groupMeanTrait_0 :
    groupMeanTrait twoGroupCoherencePop 0 = 2 / 3 := by
  dsimp only [groupMeanTrait, twoGroupCoherencePop]
  rw [Fin.sum_univ_three]
  change ((1 : ℝ) + 1 + 0) / ((3 : ℕ) : ℝ) = 2 / 3
  norm_num

theorem twoGroupCoherencePop_groupMeanTrait_1 :
    groupMeanTrait twoGroupCoherencePop 1 = 1 / 3 := by
  dsimp only [groupMeanTrait, twoGroupCoherencePop]
  rw [Fin.sum_univ_three]
  change ((1 : ℝ) + 0 + 0) / ((3 : ℕ) : ℝ) = 1 / 3
  norm_num

theorem twoGroupCoherencePop_groupMeanFit_0 :
    groupMeanFit twoGroupCoherencePop 0 = 28 / 3 := by
  dsimp only [groupMeanFit, twoGroupCoherencePop]
  rw [Fin.sum_univ_three]
  change ((9 : ℝ) + 9 + 10) / ((3 : ℕ) : ℝ) = 28 / 3
  norm_num

theorem twoGroupCoherencePop_groupMeanFit_1 :
    groupMeanFit twoGroupCoherencePop 1 = 17 / 3 := by
  dsimp only [groupMeanFit, twoGroupCoherencePop]
  rw [Fin.sum_univ_three]
  change ((5 : ℝ) + 6 + 6) / ((3 : ℕ) : ℝ) = 17 / 3
  norm_num

theorem twoGroupCoherencePop_covWithin (g : Fin 2) :
    covWithin twoGroupCoherencePop g = -2 / 9 := by
  fin_cases g
  · change covWithin twoGroupCoherencePop 0 = -2 / 9
    rw [covWithin_eq, twoGroupCoherencePop_groupMeanFit_0,
      twoGroupCoherencePop_groupMeanTrait_0]
    change (∑ i : Fin 3, cohFit 0 i * cohTrait 0 i) / ((3 : ℕ) : ℝ) -
      (28 / 3) * (2 / 3) = -2 / 9
    rw [Fin.sum_univ_three]
    change ((9 : ℝ) * 1 + 9 * 1 + 10 * 0) / ((3 : ℕ) : ℝ) -
      (28 / 3) * (2 / 3) = -2 / 9
    norm_num
  · change covWithin twoGroupCoherencePop 1 = -2 / 9
    rw [covWithin_eq, twoGroupCoherencePop_groupMeanFit_1,
      twoGroupCoherencePop_groupMeanTrait_1]
    change (∑ i : Fin 3, cohFit 1 i * cohTrait 1 i) / ((3 : ℕ) : ℝ) -
      (17 / 3) * (1 / 3) = -2 / 9
    rw [Fin.sum_univ_three]
    change ((5 : ℝ) * 1 + 6 * 0 + 6 * 0) / ((3 : ℕ) : ℝ) -
      (17 / 3) * (1 / 3) = -2 / 9
    norm_num

theorem twoGroupCoherencePop_expectedWithinCov :
    expectedWithinCov twoGroupCoherencePop = -2 / 9 := by
  dsimp only [expectedWithinCov, groupWeight]
  rw [Fin.sum_univ_two, twoGroupCoherencePop_totalSize,
    twoGroupCoherencePop_covWithin 0, twoGroupCoherencePop_covWithin 1]
  change ((3 : ℕ) : ℝ) / 6 * (-2 / 9) + ((3 : ℕ) : ℝ) / 6 * (-2 / 9) = -2 / 9
  norm_num

theorem twoGroupCoherencePop_globalMeanTrait :
    globalMeanTrait twoGroupCoherencePop = 1 / 2 := by
  rw [← sum_groupWeight_mul_meanTrait]
  dsimp only [groupWeight]
  rw [Fin.sum_univ_two, twoGroupCoherencePop_totalSize,
    twoGroupCoherencePop_groupMeanTrait_0, twoGroupCoherencePop_groupMeanTrait_1]
  change ((3 : ℕ) : ℝ) / 6 * (2 / 3) + ((3 : ℕ) : ℝ) / 6 * (1 / 3) = 1 / 2
  norm_num

theorem twoGroupCoherencePop_globalMeanFit :
    globalMeanFit twoGroupCoherencePop = 15 / 2 := by
  rw [← sum_groupWeight_mul_meanFit]
  dsimp only [groupWeight]
  rw [Fin.sum_univ_two, twoGroupCoherencePop_totalSize,
    twoGroupCoherencePop_groupMeanFit_0, twoGroupCoherencePop_groupMeanFit_1]
  change ((3 : ℕ) : ℝ) / 6 * (28 / 3) + ((3 : ℕ) : ℝ) / 6 * (17 / 3) = 15 / 2
  norm_num

theorem twoGroupCoherencePop_covBetween :
    covBetween twoGroupCoherencePop = 11 / 36 := by
  dsimp only [covBetween, groupWeight]
  rw [Fin.sum_univ_two, twoGroupCoherencePop_totalSize,
    twoGroupCoherencePop_globalMeanFit, twoGroupCoherencePop_globalMeanTrait,
    twoGroupCoherencePop_groupMeanFit_0, twoGroupCoherencePop_groupMeanFit_1,
    twoGroupCoherencePop_groupMeanTrait_0, twoGroupCoherencePop_groupMeanTrait_1]
  change ((3 : ℕ) : ℝ) / 6 * (28 / 3 - 15 / 2) * (2 / 3 - 1 / 2) +
    ((3 : ℕ) : ℝ) / 6 * (17 / 3 - 15 / 2) * (1 / 3 - 1 / 2) = 11 / 36
  norm_num

theorem twoGroupCoherencePop_deltaMeanTrait :
    deltaMeanTrait twoGroupCoherencePop = 1 / 90 := by
  have hP := two_level_price_equation_exact twoGroupCoherencePop
  rw [twoGroupCoherencePop_globalMeanFit, twoGroupCoherencePop_covBetween,
    twoGroupCoherencePop_expectedWithinCov] at hP
  linarith

/-- Non-vacuity witness for multi-level selection (Simpson's reversal):
free-riders strictly out-reproduce cooperators in every group
(`∀ g, covWithin P g < 0`), yet global cooperative coherence strictly increases
(`deltaMeanTrait P = 1 / 90 > 0`) because between-group covariance (`11 / 36`)
strictly exceeds the magnitude of within-group free-riding (`2 / 9`). -/
theorem exists_multilevel_coherence_survival_despite_within_group_freeriding :
    ∃ P : GroupPopulation 2,
      (∀ g : Fin 2, covWithin P g < 0) ∧
      expectedWithinCov P < 0 ∧
      -expectedWithinCov P < covBetween P ∧
      0 < deltaMeanTrait P := by
  refine ⟨twoGroupCoherencePop, fun g => ?_, ?_, ?_, ?_⟩
  · rw [twoGroupCoherencePop_covWithin g]
    norm_num
  · rw [twoGroupCoherencePop_expectedWithinCov]
    norm_num
  · rw [twoGroupCoherencePop_expectedWithinCov, twoGroupCoherencePop_covBetween]
    norm_num
  · rw [twoGroupCoherencePop_deltaMeanTrait]
    norm_num

end TwoLevelPriceEquation

end

end DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction
