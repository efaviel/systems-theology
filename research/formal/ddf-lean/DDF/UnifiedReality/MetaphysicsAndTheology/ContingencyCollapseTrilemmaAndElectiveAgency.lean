/-
  DDF.UnifiedReality.MetaphysicsAndTheology.ContingencyCollapseTrilemmaAndElectiveAgency
  Discipline: Systems Theology | Elijah Faviel

  Contingency-Collapse Trilemma, Elective Agency, and Semantic Grounding Floor:
  1. Part I: The Exact Trilemma of Contingent Creation from a Unique Necessary
     Simple Foundation (`SimpleNecessaryCreationSystem`), uniting structural
     grounding unity (`one_necessary_source`, `unity_iff`), cross-world
     Thomistic simplicity and pure actuality (`GroundLaws`, `Aseity`,
     `NonComposition`, `ActusPurus`, `DivineSimplicity`, `CreativeLaws`),
     Benzmuller modal ultrafilter rigidity
     (`modal_collapse_iff_positivity_rigidity`, `positive_lift_iff`, with both
     the universal-frame `Subsingleton World` separation and a non-vacuous
     multi-world `discreteFrame Bool` witness), and profile-level pushforward
     transition laws (`profileLaw`, `profileMass`, `shannonEntropy`, `klNats`)
     invariant under duplicating worlds with identical creation profiles.
     Proves `simple_necessary_system_unique_pure_root` (preserving uniqueness,
     `Aseity`, `NonComposition`, and `ActusPurus` across every world `w`),
     `deterministic_impersonal_forces_modal_collapse`, the exact 3-way
     partition `contingent_creation_trilemma` (Branch 1: Deterministic
     Impersonal Modal Collapse; Branch 2: Brute Stochastic Chance with strictly
     positive profile-level Shannon entropy and contrastive KL surprisal;
     Branch 3: Extrinsic Non-Stochastic Selection / Elective Intentional Agency
     with `profileMass = 1`, `¬ IntrinsicContent`, and `GenuineContingency`),
     and constructs three concrete finite witnesses
     (`contingent_creation_trilemma_all_three_branches_inhabited`) sharing the
     same necessary simple pure-act root across all worlds.
  2. Part II: Intelligence, Representational Capacity Floor, and Semantic
     Non-Reduction (Rung 7 -> 8). Frames `elective_selection_representational_floor`
     explicitly on a `RepresentationalSelector` (`menu`, `rep`, `choose`),
     proving `menu.card <= Fintype.card Code` and bit-capacity floor
     `1 <= Real.logb 2 menu.card <= Real.logb 2 (Fintype.card Code)` via
     `readout_on_iff`, `no_readout_of_fiber_split`, and `entropy_uniform`,
     paired with `single_act_extrinsic_agency_bypasses_internal_code_register`
     contrasting internal multi-state codes against single-act (`Unit`)
     extrinsic Thomistic agency. Proves
     `blind_syntactic_or_survival_surrogate_fails_semantic_grounding` (coupling
     EAAN reflected survival-curve indistinguishability and `7 / 19` minimax
     reliability error floor with stateless behavioral mimicry) and
     `behavioral_fiber_curtain_leaves_intentionality_open` (the honest Engine 1
     epistemic curtain `BehavioralFiberCurtain`, sharp Bayes-risk lower bound,
     and unbounded-history calibration recovery).
  3. Part III: Verified 6-entry `ConstraintTransfer` atlas (`XFER.W13CTE.*`)
     spanning all four transfer kinds, monomorphic master theorem
     (`levelParams = []`) covering every public local theorem with zero
     exemptions, constructive non-vacuous witness exercising all parts
     (including EAAN), and `#ddf_audit_frontier_module`.

-/

import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.Rivals.ClassicalThomisticSimplicity
import DDF.Interop.BenzmuellerModalUltrafilter
import DDF.Foundations.ModalAndOntology
import DDF.Foundations.InformationAndCoding
import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import DDF.Extensions.EvolutionaryReliabilityAndEAAN
import DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Contingency-Collapse Trilemma, Elective Agency, and Semantic Grounding Floor

Within systems theology, once well-founded
grounding unity, cross-world grounding laws, and contingent-grounding PSR
establish a unique, necessarily existing, simple, pure-act foundation across
every world (`one_necessary_source`, `unity_iff`, `simplicity_of_aseity`), the
next structural gate asks how genuine modal contingency of creation is possible.

1. **Part I (Contingency-Collapse Trilemma):** Under `S.Premises` (cross-world
   `GroundLaws`, well-foundedness, connectedness, local joining, contingent PSR,
   cross-world `Aseity` of `S.agency.essence`, `DivineSimplicity`, `CreativeLaws`
   modeling effective sourcing across all three branches, and actual-world
   transition support `0 < S.lottery.prob S.actual`), pushforward onto the
   finite space of distinct creation profiles (`profileLaw S`, invariant under
   duplicating worlds carrying identical profiles) partitions every system into
   exactly one of three mutually exclusive regimes:
   - *Branch 1 (`DeterministicImpersonalRegime`):* `IntrinsicContent S.agency`
     forces `ModalCollapse S.agency`, `¬ GenuineContingency S.agency`, and
     profile mass `1` on the unique creation profile.
   - *Branch 2 (`BruteStochasticChanceRegime`):* `GenuineContingency S.agency`
     with `profileMass S S.actual < 1`, forcing strictly positive profile-level
     Shannon entropy (`0 < shannonEntropy (profileLaw S)`) and strictly positive
     contrastive KL surprisal (`-Real.log (profileMass S S.actual) > 0`),
     invariant under world duplication.
   - *Branch 3 (`ExtrinsicNonStochasticSelectionRegime`, aliased as
     `NonChanceOutsideSelectionRegime`; legacy compatibility alias
     `ElectiveIntentionalAgencyRegime`):* `GenuineContingency S.agency`,
     `¬ IntrinsicContent S.agency`, and `profileMass S S.actual = 1` (zero
     profile-level stochastic entropy; every positive-mass world realizes the
     actual creation profile via non-chance outside selection without altering
     the simple intrinsic act). Scope boundary: this predicate tests
     non-chance outside selection over the creation lottery alone and does not
     couple `agency.created` to `orders` unless an explicit `Creature → Being`
     creation-presence bridge (`CreationPresenceBridge`) is supplied; for the
     canonical Rung 7 ladder of record certifying signal- and goal-responsive
     decision competence on the aligned `Fin 4` carrier, see
     `SingleCarrierAttributeLadderAndHingeExtensions` (`RootDecisionTrial` and
     `RungAt`).

2. **Part II (Representational Intelligence Floor and Semantic Non-Reduction):**
   - A faithful `RepresentationalSelector` discriminating `k >= 2` distinct
     creation profiles via an internal code `rep : Profile -> Code` requires
     `k <= Fintype.card Code` and at least `Real.logb 2 k >= 1` bit of internal
     code capacity (`readout_on_iff`, `no_readout_of_fiber_split`,
     `entropy_uniform`). In explicit contrast, a single-act (`Unit`) Thomistic
     agency bypasses an internal multi-state code register precisely because its
     differentiation is extrinsic (`¬ IntrinsicContent`).
   - Reflected EAAN ecologies share identical survival curves across all
     horizons while inverting survivor reliability (`33 / 38` vs `5 / 38`) and
     optimal policy (`follow` vs `reverse`) with sharp `7 / 19` minimax
     reliability-estimation error, and stateless lookup mimics match recurrent
     circuits on public transcripts while losing causal integration.
   - `BehavioralFiberCurtain` isolates the exact Engine 1 observational limit:
     finite external transcripts alone leave inner integration, valence,
     standing, and monitoring fidelity open (with sharp Bayes-risk floor
     `min (p * L_FN) ((1 - p) * L_FP)`), while an explicit calibrated shared
     decoder over all histories restores standing classification.

## For Mathematical & Formal-Methods Researchers
This module proves an exact three-way partition (`contingent_creation_trilemma`)
over any `SimpleNecessaryCreationSystem` obeying cross-world grounding laws,
well-foundedness, `DivineSimplicity`, and `CreativeLaws`: pushing the transition
lottery forward onto creation profiles (`profileLaw`, invariant under world
duplication) forces every model into exactly one of deterministic modal collapse,
brute stochastic chance (`0 < shannonEntropy` and `-Real.log (profileMass) > 0`),
or extrinsic non-stochastic selection (`profileMass = 1`, `¬ IntrinsicContent`,
`GenuineContingency`), with all three branches explicitly inhabited on a shared
necessary pure-act root (`contingent_creation_trilemma_all_three_branches_inhabited`).
Part II establishes an exact information-theoretic capacity floor
(`Real.logb 2 menu.card ≤ Real.logb 2 (Fintype.card Code)`) for internal
representational selectors contrasted with single-act (`Unit`) extrinsic agency,
couples evolutionary survival-only indistinguishability (`7 / 19` minimax error)
with stateless behavioral mimicry, and isolates the sharp Bayes-risk curtain
`BehavioralFiberCurtain` on external transcripts.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
formalizes the classical problem of how a necessary, simple Creator can freely
create a contingent world without collapsing into Spinozistic fatalism or
unexplained cosmic luck. If creation is fixed by intrinsic necessity, modal
contingency vanishes; if it is driven by unguided stochastic chance, irreducible
entropy and ungrounded surprisal enter at the root; the only non-collapsing,
non-chance alternative is extrinsic elective agency. Simultaneously, the
semantic grounding and behavioral-curtain theorems show that mere survival
selection or outward behavioral imitation cannot reduce genuine intentional
agency, while finite external transcripts remain open without a calibrated
interpretive bridge.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Deuteronomy 30:19** (*"I have set before you life and death... Therefore
  choose life"*): Resonates with `GenuineContingency` and the rejection of
  fatalistic modal collapse (`deterministic_impersonal_forces_modal_collapse`),
  preserving real modal alternatives at both creation and creaturely choice.
- **Matthew 23:37** (*"How often would I have gathered your children together...
  and you were not willing"*): Resonates with the non-reductive distinction
  between genuine intentional agency and deterministic or merely mechanical
  behavior (`BehavioralFiberCurtain`).
- **Revelation 3:20** (*"Behold, I stand at the door and knock"*): Resonates with
  extrinsic, non-coercive agency that differentiates genuine relational response
  from automatic necessity or blind randomness.
- **Isaiah 53:4-6 & 2 Corinthians 5:18-21** (*"God was reconciling the world to
  himself"*): Resonates with purposeful elective freedom at the creative root,
  establishing the modal space required for subsequent voluntary redemptive
  action rather than blind fatalism.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.ContingencyCollapseTrilemmaAndElectiveAgency

open scoped BigOperators
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (GroundingConnected GroundingLocalJoin unity_iff one_necessary_source)
open DDF.Rivals.ClassicalThomisticSimplicity
  (GroundOrder GroundLaws Aseity NonComposition ActusPurus Agency DivineSimplicity
    CreativeLaws IntrinsicContent simplicity_of_aseity will_eq_essence same_intrinsic_act
    modalCollapse_iff_intrinsicContent realizes_any_creation_profile
    distinct_acts_of_distinct_creation)
open DDF.Interop.BenzmuellerModalUltrafilter
  (PositivityFilter PositivityRigid liftProposition modal_collapse_iff_positivity_rigidity)
open DDF.Foundations.ModalAndOntology
  (KripkeFrame readout_on_iff no_readout_of_fiber_split exists_root_of_acc_inv)
open DDF.Foundations.InformationAndCoding
  (IsProbabilityOn entropy entropyTerm uniformMass entropy_uniform entropy_pointMass
    entropy_relabel fairBit entropy_fairBit)
open DDF.Foundations.FiniteProbabilityAndTilting
  (FiniteLaw klNats log_two_pos klNats_nonneg klNats_eq_zero_iff)
open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
  (Machine Probe Subject counter counterWithPhase counterSubject ordinaryTone
    invertedTone absentTone monitoring_fidelity_underdetermined
    inverted_valence_and_zombie_equivalence no_behavioral_standing_test
    standing_classifier_of_shared_decoder report_resolution_changes_content_recovery)
open DDF.Extensions.EvolutionaryReliabilityAndEAAN
  (Ecology Policy indistinguishable_survival_opposite_policies)
open DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship
  (CausalAgent Transcript cell integrationLoss
    behavioral_indistinguishability_with_opposite_integration)
open DDF.Reality.TypedBridgeConstitution
  (TransferKind ConstraintTransfer)
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

noncomputable section

/-! ## Part I: The Exact Trilemma of Contingent Creation from a Unique Necessary Simple Foundation -/

section ContingencyCollapseTrilemma

/-- Genuine modal contingency of creation: at least one creature is created in
one possible world and absent in another. -/
def GenuineContingency {World Act Creature : Type*}
    (M : Agency World Act Creature) : Prop :=
  ∃ w₁ w₂ : World, ∃ c : Creature, M.created w₁ c ∧ ¬ M.created w₂ c

/-- Two worlds share the exact same creation profile under `M`. -/
def SameCreationProfile {World Act Creature : Type*}
    (M : Agency World Act Creature) (w₁ w₂ : World) : Prop :=
  ∀ c : Creature, M.created w₁ c ↔ M.created w₂ c

/-- Genuine contingency of creation is logically equivalent to the failure of
Thomistic modal collapse. -/
theorem genuineContingency_iff_not_modalCollapse {World Act Creature : Type*}
    (M : Agency World Act Creature) :
    GenuineContingency M ↔ ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse M := by
  constructor
  · rintro ⟨w₁, w₂, c, h₁, h₂⟩ hCol
    exact h₂ (hCol w₁ c h₁ w₂)
  · intro hNot
    unfold DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse
      DDF.Rivals.ClassicalThomisticSimplicity.Necessary at hNot
    push Not at hNot
    rcases hNot with ⟨w₁, c, h₁, w₂, h₂⟩
    exact ⟨w₁, w₂, c, h₁, h₂⟩

private theorem modalCollapse_iff_forall_sameCreationProfile {World Act Creature : Type*}
    (M : Agency World Act Creature) :
    DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse M ↔
      ∀ w₁ w₂ : World, SameCreationProfile M w₁ w₂ := by
  constructor
  · intro hCol w₁ w₂ c
    exact ⟨fun h1 => hCol w₁ c h1 w₂, fun h2 => hCol w₂ c h2 w₁⟩
  · intro hSame w c hwc v
    exact (hSame w v c).mp hwc

private theorem sameCreationProfile_iff_eq {World Act Creature : Type*}
    (M : Agency World Act Creature) (u w : World) :
    SameCreationProfile M u w ↔ M.created u = M.created w := by
  constructor
  · intro h
    funext c
    exact propext (h c)
  · intro h c
    rw [h]

private theorem sameCreationProfile_symm {World Act Creature : Type*}
    {M : Agency World Act Creature} {w₁ w₂ : World}
    (h : SameCreationProfile M w₁ w₂) : SameCreationProfile M w₂ w₁ :=
  fun c => (h c).symm

/-- Discrete reflexive Kripke frame (`access w v ↔ w = v`), where modal
collapse and positivity rigidity hold non-vacuously even on multi-world
carriers such as `Bool`. -/
def discreteFrame (W : Type*) : KripkeFrame W := ⟨Eq⟩

/-- Shannon entropy of a finite real probability law in nats, linked directly
to `InformationAndCoding.entropy` in bits by scaling by `Real.log 2`. -/
def shannonEntropy {Ω : Type*} [Fintype Ω] (μ : FiniteLaw ℝ Ω) : ℝ :=
  entropy Finset.univ μ.prob * Real.log 2

private theorem shannonEntropy_eq_sum_negMulLog {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw ℝ Ω) :
    shannonEntropy μ = ∑ ω : Ω, Real.negMulLog (μ.prob ω) := by
  unfold shannonEntropy entropy entropyTerm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact div_mul_cancel₀ _ log_two_pos.ne'

/-- Any finite probability law placing strictly positive mass on two distinct
atoms has strictly positive Shannon entropy in both nats and bits, and assigns
probability strictly below `1` to every atom. -/
theorem shannonEntropy_pos_of_two_pos_atoms {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw ℝ Ω) {w₁ w₂ : Ω} (hne : w₁ ≠ w₂)
    (h₁ : 0 < μ.prob w₁) (h₂ : 0 < μ.prob w₂) :
    0 < shannonEntropy μ ∧
    0 < entropy Finset.univ μ.prob ∧
    ∀ w : Ω, μ.prob w < 1 := by
  classical
  have hPairLe : μ.prob w₁ + μ.prob w₂ ≤ 1 := by
    have hSub : ({w₁, w₂} : Finset Ω) ⊆ Finset.univ := Finset.subset_univ _
    have hSumLe : ∑ ω ∈ ({w₁, w₂} : Finset Ω), μ.prob ω ≤ ∑ ω : Ω, μ.prob ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ω _ _ => μ.nonneg ω)
    rw [Finset.sum_pair hne, μ.sum_one] at hSumLe
    exact hSumLe
  have hLt1 : μ.prob w₁ < 1 := by linarith
  have hTermPos : 0 < Real.negMulLog (μ.prob w₁) := by
    unfold Real.negMulLog
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr h₁) (Real.log_neg h₁ hLt1)
  have hSumPos : 0 < ∑ ω : Ω, Real.negMulLog (μ.prob ω) :=
    Finset.sum_pos'
      (fun ω _ => Real.negMulLog_nonneg (μ.nonneg ω) (μ.le_one ω))
      ⟨w₁, Finset.mem_univ w₁, hTermPos⟩
  have hNatPos : 0 < shannonEntropy μ := by
    rw [shannonEntropy_eq_sum_negMulLog]
    exact hSumPos
  have hBitPos : 0 < entropy Finset.univ μ.prob := by
    unfold shannonEntropy at hNatPos
    exact (mul_pos_iff_of_pos_right log_two_pos).mp hNatPos
  have hAllLt1 : ∀ w : Ω, μ.prob w < 1 := by
    intro w
    by_cases hw : w = w₁
    · exact hw ▸ hLt1
    · have hLe : μ.prob w + μ.prob w₁ ≤ 1 := by
        have hSumLe : ∑ u ∈ ({w, w₁} : Finset Ω), μ.prob u ≤ ∑ u : Ω, μ.prob u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => μ.nonneg u)
        rw [Finset.sum_pair hw, μ.sum_one] at hSumLe
        exact hSumLe
      linarith
  exact ⟨hNatPos, hBitPos, hAllLt1⟩

/-- Point-mass (degenerate) finite probability law concentrated at `w₀`. -/
def diracLaw {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w₀ : Ω) : FiniteLaw ℝ Ω where
  prob w := if w = w₀ then 1 else 0
  nonneg w := by
    by_cases h : w = w₀
    · simp [h]
    · simp [h]
  sum_one := by simp

private theorem shannonEntropy_diracLaw {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w₀ : Ω) :
    shannonEntropy (diracLaw w₀) = 0 := by
  unfold shannonEntropy diracLaw
  rw [entropy_pointMass Finset.univ w₀, zero_mul]

/-- Exact KL surprisal of a point-mass selection relative to any ambient
probability law `μ` supporting `w₀`: `klNats (diracLaw w₀) μ = -Real.log (μ.prob w₀)`,
strictly positive whenever `μ.prob w₀ < 1`. -/
theorem klNats_diracLaw_eq_neg_log {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FiniteLaw ℝ Ω) {w₀ : Ω} (hPos : 0 < μ.prob w₀) :
    klNats (diracLaw w₀).prob μ.prob = -Real.log (μ.prob w₀) ∧
    (μ.prob w₀ < 1 → 0 < klNats (diracLaw w₀).prob μ.prob) := by
  have hEq : klNats (diracLaw w₀).prob μ.prob = -Real.log (μ.prob w₀) := by
    unfold klNats diracLaw
    have hSum :
        (∑ ω : Ω, (if ω = w₀ then (1 : ℝ) else 0) *
          Real.log ((if ω = w₀ then (1 : ℝ) else 0) / μ.prob ω)) =
        ∑ ω : Ω, if ω = w₀ then Real.log (1 / μ.prob w₀) else 0 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ω = w₀
      · subst h
        simp
      · simp [h]
    rw [hSum, Finset.sum_ite_eq' Finset.univ w₀ (fun _ => Real.log (1 / μ.prob w₀))]
    simp [Real.log_inv]
  refine ⟨hEq, fun hLt1 => ?_⟩
  have hSup : ∀ ω : Ω, 0 < (diracLaw w₀).prob ω → 0 < μ.prob ω := by
    intro ω hω
    by_cases h : ω = w₀
    · exact h ▸ hPos
    · simp [diracLaw, h] at hω
  have hNonneg : 0 ≤ klNats (diracLaw w₀).prob μ.prob := klNats_nonneg (diracLaw w₀) μ hSup
  have hNeZero : klNats (diracLaw w₀).prob μ.prob ≠ 0 := by
    intro hZero
    have hFunEq := (klNats_eq_zero_iff (diracLaw w₀) μ hSup).mp hZero
    have hAt : (diracLaw w₀).prob w₀ = μ.prob w₀ := congrFun hFunEq w₀
    simp [diracLaw] at hAt
    linarith
  exact lt_of_le_of_ne hNonneg (Ne.symm hNeZero)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Data carrier of a creation system uniting world-indexed grounding orders,
a designated actual world, a Thomistic creative agency over `Being`, and a
finite transition probability law over candidate worlds. -/
structure SimpleNecessaryCreationSystem (World Being Power Creature : Type)
    [Fintype World] where
  orders : World → GroundOrder Being Power
  actual : World
  agency : Agency World Being Creature
  lottery : FiniteLaw ℝ World

/-- The exact structural and metaphysical premises anchoring a
`SimpleNecessaryCreationSystem` on a unique, necessarily existing, simple,
pure-act root preserved across EVERY world `w`:
1. Cross-world `GroundLaws`, well-foundedness, `GroundingConnected`, and
   `GroundingLocalJoin` at every world `w`, plus actual existence and
   contingent-grounding PSR at `S.actual`.
2. Cross-world `Aseity (S.orders w) S.agency.essence` at every world `w`.
3. `DivineSimplicity S.agency` and `CreativeLaws S.agency` (note: `CreativeLaws`
   models effective sourcing across all three branches without presuming
   libertarian agency in Branches 1 or 2).
4. Actual-world support `0 < S.lottery.prob S.actual`, forbidding degenerate
   lotteries that place zero probability on the actual world. -/
def SimpleNecessaryCreationSystem.Premises
    {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) : Prop :=
  (∀ w : World, GroundLaws (S.orders w)) ∧
  (∀ w : World, WellFounded (S.orders w).prior) ∧
  (∃ x, (S.orders S.actual).present x) ∧
  (∀ w : World, GroundingConnected (S.orders w)) ∧
  (∀ w : World, GroundingLocalJoin (S.orders w)) ∧
  (∀ x, (S.orders S.actual).present x →
    (∃ w, ¬ (S.orders w).present x) → ∃ a, (S.orders S.actual).prior a x) ∧
  (∀ w : World, Aseity (S.orders w) S.agency.essence) ∧
  DivineSimplicity S.agency ∧
  CreativeLaws S.agency ∧
  0 < S.lottery.prob S.actual

/-! ### Profile-Level Pushforward Distribution (Invariant to Duplicate Identical Worlds) -/

/-- The finite set of distinct creation profiles realized across `World`. -/
def profileSupport {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) :
    Finset (Creature → Prop) := by
  classical
  exact Finset.univ.image S.agency.created

/-- Pushforward lottery mass assigned to a creation profile `p : Creature → Prop`,
summing `S.lottery.prob u` over all worlds `u` realizing `p`. Invariant under
duplicating worlds that carry identical creation profiles. -/
def createdProfileMass {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (p : Creature → Prop) : ℝ := by
  classical
  exact ∑ u : World, if S.agency.created u = p then S.lottery.prob u else 0

/-- Pushforward lottery mass of the creation profile realized at world `w`. -/
def profileMass {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (w : World) : ℝ :=
  createdProfileMass S (S.agency.created w)

/-- Canonical element of the distinct creation-profile subtype `{p // p ∈ profileSupport S}`
corresponding to world `w`. -/
def profileIdx {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (w : World) : {p // p ∈ profileSupport S} := by
  classical
  exact ⟨S.agency.created w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩

private theorem createdProfileMass_nonneg {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (p : Creature → Prop) :
    0 ≤ createdProfileMass S p := by
  classical
  unfold createdProfileMass
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact S.lottery.nonneg u
  · exact le_rfl

private theorem sum_createdProfileMass_eq_one {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) :
    ∑ p ∈ profileSupport S, createdProfileMass S p = 1 := by
  classical
  unfold profileSupport createdProfileMass
  rw [Finset.sum_comm]
  have hEach : ∀ u : World,
      (∑ p ∈ Finset.univ.image S.agency.created,
        if S.agency.created u = p then S.lottery.prob u else 0) = S.lottery.prob u := by
    intro u
    have hMem : S.agency.created u ∈ Finset.univ.image S.agency.created :=
      Finset.mem_image_of_mem _ (Finset.mem_univ u)
    rw [Finset.sum_ite_eq (Finset.univ.image S.agency.created) (S.agency.created u)
      (fun _ => S.lottery.prob u), ite_eq_left hMem]
  calc
    (∑ u : World, ∑ p ∈ Finset.univ.image S.agency.created,
        if S.agency.created u = p then S.lottery.prob u else 0)
        = ∑ u : World, S.lottery.prob u := Finset.sum_congr rfl fun u _ => hEach u
    _ = 1 := S.lottery.sum_one

/-- Pushforward finite probability law on the finite subtype of distinct
realizable creation profiles `{p // p ∈ profileSupport S}`. Measuring Shannon
entropy and KL surprisal on `profileLaw S` ensures duplicate worlds carrying
identical creation profiles never inflate entropy or fake stochasticity. -/
def profileLaw {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) :
    FiniteLaw ℝ {p // p ∈ profileSupport S} where
  prob p := createdProfileMass S p.1
  nonneg p := createdProfileMass_nonneg S p.1
  sum_one := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (f := createdProfileMass S)]
    exact sum_createdProfileMass_eq_one S

/-- Point-mass law on `{p // p ∈ profileSupport S}` concentrated at the
creation profile of world `w`. -/
def profileDiracLaw {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (w : World) :
    FiniteLaw ℝ {p // p ∈ profileSupport S} := by
  classical
  exact diracLaw (profileIdx S w)

private theorem lottery_prob_le_profileMass {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) (w : World) :
    S.lottery.prob w ≤ profileMass S w := by
  classical
  unfold profileMass createdProfileMass
  have hSingle :
      (if S.agency.created w = S.agency.created w then S.lottery.prob w else 0) ≤
        ∑ u : World, if S.agency.created u = S.agency.created w then S.lottery.prob u else 0 :=
    Finset.single_le_sum
      (f := fun u => if S.agency.created u = S.agency.created w then S.lottery.prob u else 0)
      (fun u _ => by split_ifs; exact S.lottery.nonneg u; exact le_rfl)
      (Finset.mem_univ w)
  simpa only [ite_true] using hSingle

private theorem profileMass_le_one {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) (w : World) :
    profileMass S w ≤ 1 :=
  (profileLaw S).le_one (profileIdx S w)

private theorem profileLaw_eq_dirac_of_mass_one {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) {w : World}
    (hOne : profileMass S w = 1) :
    profileLaw S = profileDiracLaw S w := by
  classical
  ext q
  unfold profileDiracLaw diracLaw
  by_cases hEq : q = profileIdx S w
  · subst hEq
    simpa [profileLaw, profileMass, profileIdx] using hOne
  · simp only [ite_eq_right hEq]
    have hPairLe : (profileLaw S).prob q + (profileLaw S).prob (profileIdx S w) ≤ 1 := by
      have hSub : ({q, profileIdx S w} : Finset {p // p ∈ profileSupport S}) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hSum := Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun x _ _ => (profileLaw S).nonneg x)
      rw [Finset.sum_pair hEq, (profileLaw S).sum_one] at hSum
      exact hSum
    have hAtW : (profileLaw S).prob (profileIdx S w) = 1 := by
      simpa [profileLaw, profileMass, profileIdx] using hOne
    linarith [(profileLaw S).nonneg q]

private theorem profileMass_eq_one_iff_support_same {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) (w : World) :
    profileMass S w = 1 ↔ ∀ u : World, 0 < S.lottery.prob u → SameCreationProfile S.agency u w := by
  classical
  constructor
  · intro hOne u huPos
    rw [sameCreationProfile_iff_eq]
    by_contra hNe
    have hIdxNe : profileIdx S u ≠ profileIdx S w := fun hEq =>
      hNe (congrArg Subtype.val hEq)
    have hZero : (profileLaw S).prob (profileIdx S u) = 0 := by
      rw [profileLaw_eq_dirac_of_mass_one S hOne]
      simp [profileDiracLaw, diracLaw, hIdxNe]
    have hPos : 0 < (profileLaw S).prob (profileIdx S u) :=
      lt_of_lt_of_le huPos (lottery_prob_le_profileMass S u)
    linarith
  · intro hAll
    unfold profileMass createdProfileMass
    have hEq :
        (∑ u : World, if S.agency.created u = S.agency.created w then S.lottery.prob u else 0) =
          ∑ u : World, S.lottery.prob u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : S.lottery.prob u = 0
      · simp [hu]
      · have huPos : 0 < S.lottery.prob u := lt_of_le_of_ne (S.lottery.nonneg u) (Ne.symm hu)
        have hSame := (sameCreationProfile_iff_eq S.agency u w).mp (hAll u huPos)
        simp [hSame]
    rw [hEq, S.lottery.sum_one]

/-- **Branch 1 (Deterministic Impersonal Grounding):**
The creative terminus factors functionally through the unique intrinsic act
(`IntrinsicContent S.agency`), collapsing creation across all worlds. -/
def DeterministicImpersonalRegime {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) : Prop :=
  IntrinsicContent S.agency

/-- **Branch 2 (Brute Stochastic Chance):**
Genuine modal contingency holds (`GenuineContingency S.agency`) and the
pushforward probability mass on the actual creation profile is strictly less
than `1` (`profileMass S S.actual < 1`), forcing strictly positive mass on at
least two distinct creation profiles and strictly positive profile-level
Shannon entropy and contrastive KL surprisal (invariant under world duplication). -/
def BruteStochasticChanceRegime {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) : Prop :=
  GenuineContingency S.agency ∧ profileMass S S.actual < 1

/-- **Branch 3 (Extrinsic Non-Stochastic Selection / Non-Chance Outside Selection):**
Genuine modal contingency holds (`GenuineContingency S.agency`) without
intrinsic determination (`¬ IntrinsicContent S.agency`), while the pushforward
mass on the actual creation profile equals `1` (`profileMass S S.actual = 1`),
yielding zero profile-level stochastic entropy and zero contrastive KL gap on
distinct profiles. This condition isolates non-chance outside selection over the
creation lottery; intrinsic intentionality or signal- and goal-responsive
decision competence requires additional structure (see `RootDecisionTrial`
and `DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions.RungAt` as the canonical
ladder of record). -/
def ExtrinsicNonStochasticSelectionRegime {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) : Prop :=
  GenuineContingency S.agency ∧ ¬ IntrinsicContent S.agency ∧ profileMass S S.actual = 1

/-- Primary descriptive alias for Branch 3: non-chance outside selection over the
creation profile lottery, without claiming intrinsic intentionality from the
lottery classifier alone. -/
abbrev NonChanceOutsideSelectionRegime {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) : Prop :=
  ExtrinsicNonStochasticSelectionRegime S

/-- Deprecated compatibility alias retained for downstream cross-references; tests
only `NonChanceOutsideSelectionRegime` (non-chance outside selection). For the
canonical Rung 7 ladder of record testing signal- and goal-responsive decision
competence, see `RootDecisionTrial` and
`DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions.RungAt`. -/
abbrev ElectiveIntentionalAgencyRegime {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) : Prop :=
  NonChanceOutsideSelectionRegime S

/-- **Foundational Uniqueness, Necessity, and Cross-World Simplicity / Pure Actuality:**
Under `S.Premises`, directly applying `unity_iff`, `one_necessary_source`,
`simplicity_of_aseity`, and `exists_root_of_acc_inv` proves that
`g = S.agency.essence` is:
1. The unique `Aseity` foundation of actual reality (`∃! g, Aseity (S.orders S.actual) g`)
   and the unique `Aseity` foundation at EVERY world `w`.
2. Necessarily present (`∀ w, (S.orders w).present g`), metaphysically simple
   (`∀ w, NonComposition (S.orders w) g`), and purely actual
   (`∀ w, ActusPurus (S.orders w) g`) across EVERY world `w`, grounding every
   present being in every world `w`.
3. Identical across all worlds to `S.agency.esse w`, `S.agency.intellect w`,
   and `S.agency.will w`. -/
theorem simple_necessary_system_unique_pure_root
    {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (hP : S.Premises) :
    (∀ w : World, ∃! g : Being, Aseity (S.orders w) g) ∧
    (∃! g : Being,
      (∀ w : World, Aseity (S.orders w) g) ∧
      (∀ w : World, (S.orders w).present g) ∧
      (∀ w : World, NonComposition (S.orders w) g) ∧
      (∀ w : World, ActusPurus (S.orders w) g) ∧
      (∀ w : World, ∀ x : Being, (S.orders w).present x →
        Relation.ReflTransGen (S.orders w).prior g x) ∧
      g = S.agency.essence ∧
      (∀ w : World, S.agency.esse w = g ∧ S.agency.intellect w = g ∧ S.agency.will w = g)) := by
  obtain ⟨hGroundLaws, hWf, hSomeone, hConnected, hLocalJoin, hExplains,
    hEssAseity, hDivSimple, _, _⟩ := hP
  have hBack : ∀ w : World, ∀ {a b : Being},
      (S.orders w).prior a b → (S.orders w).present b → (S.orders w).present a :=
    fun w {_ _} h hp => (hGroundLaws w).sustains h hp
  have hUnityAll : ∀ w : World, ∃! g : Being, Aseity (S.orders w) g := by
    intro w
    exact (unity_iff (S.orders w) (fun h hp => hBack w h hp) (hWf w)
      ⟨S.agency.essence, (hEssAseity w).1⟩).mpr ⟨hConnected w, hLocalJoin w⟩
  obtain ⟨g, ⟨hAseityAct, hNec, _⟩, hUniqNec⟩ :=
    one_necessary_source (S.orders S.actual) (fun w x => (S.orders w).present x) S.actual
      (fun _ => Iff.rfl) (fun h hp => hBack S.actual h hp) (hWf S.actual) hSomeone
      (hConnected S.actual) (hLocalJoin S.actual) hExplains
  have hEqEss : g = S.agency.essence := by
    rcases hUnityAll S.actual with ⟨_, _, hUniqAct⟩
    exact (hUniqAct g hAseityAct).trans (hUniqAct S.agency.essence (hEssAseity S.actual)).symm
  have hAseityAll : ∀ w : World, Aseity (S.orders w) g := fun w => hEqEss.symm ▸ hEssAseity w
  have hSimpleAll : ∀ w : World, NonComposition (S.orders w) g ∧ ActusPurus (S.orders w) g :=
    fun w => simplicity_of_aseity (hGroundLaws w) (hAseityAll w)
  have hGroundsAll : ∀ w : World, ∀ x : Being, (S.orders w).present x →
      Relation.ReflTransGen (S.orders w).prior g x := by
    intro w x hx
    obtain ⟨r, hrPres, hrNoPrior, hPath⟩ :=
      exists_root_of_acc_inv (R := (S.orders w).prior) (Inv := (S.orders w).present)
        (fun h hp => hBack w h hp) ((hWf w).apply x) hx
    rcases hUnityAll w with ⟨_, _, hUniqW⟩
    have hrg : r = g := (hUniqW r ⟨hrPres, hrNoPrior⟩).trans (hUniqW g (hAseityAll w)).symm
    exact hrg ▸ hPath
  have hSimpleAct : ∀ w : World,
      S.agency.esse w = g ∧ S.agency.intellect w = g ∧ S.agency.will w = g := by
    intro w
    obtain ⟨hEsse, hInt, _⟩ := hDivSimple w
    refine ⟨hEsse.trans hEqEss.symm, hInt.trans (hEsse.trans hEqEss.symm),
      (will_eq_essence hDivSimple w).trans hEqEss.symm⟩
  refine ⟨hUnityAll, g, ⟨hAseityAll, hNec, fun w => (hSimpleAll w).1,
    fun w => (hSimpleAll w).2, hGroundsAll, hEqEss, hSimpleAct⟩, ?_⟩
  intro g' hg'
  exact hUniqNec g' ⟨hg'.1 S.actual, hg'.2.1, hg'.2.2.2.2.1 S.actual⟩

/-- **Deterministic Impersonal Grounding Forces Modal Collapse (With Multi-World Rigidity Separation):**
On any `SimpleNecessaryCreationSystem S` with `DivineSimplicity S.agency` and
`CreativeLaws S.agency`:
1. Deterministic functional grounding through the unique simple act is
   logically equivalent to `IntrinsicContent S.agency`, to Thomistic
   `ModalCollapse S.agency`, to `¬ GenuineContingency S.agency`, and to
   cross-world constancy of creation profiles (`∀ w₁ w₂, SameCreationProfile`).
2. Consequently, `DeterministicImpersonalRegime S` forces `ModalCollapse S.agency`,
   `¬ GenuineContingency S.agency`, `profileMass S S.actual = 1`, and zero
   profile-level Shannon entropy (`shannonEntropy (profileLaw S) = 0`).
3. **Benzmuller Modal Ultrafilter Rigidity (Universal vs. Discrete Multi-World):**
   - On `KripkeFrame.universal World`, for any modal ultrafilter `P`,
     `PositivityRigid (KripkeFrame.universal World) P ↔ Subsingleton World`
     (isolating transparently why universal-frame rigidity forces single-world
     collapse), and `GenuineContingency S.agency` refutes universal-frame
     rigidity by flipping positivity of `liftProposition {w | S.agency.created w c}`
     via `P.positive_lift_iff`.
   - On the discrete reflexive frame `discreteFrame World` (which accommodates
     genuine multi-world carriers such as `Bool` with `false ≠ true`), EVERY
     modal ultrafilter `P` satisfies BOTH `BenzmuellerModalUltrafilter.ModalCollapse`
     AND `PositivityRigid (discreteFrame World) P` non-vacuously! -/
theorem deterministic_impersonal_forces_modal_collapse
    {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (hSimple : DivineSimplicity S.agency) (hLaws : CreativeLaws S.agency) :
    ((∃ det : Being → Creature → Prop, ∀ w c, S.agency.created w c ↔ det (S.agency.will w) c) ↔
      IntrinsicContent S.agency) ∧
    (IntrinsicContent S.agency ↔ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency) ∧
    (DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ↔ ¬ GenuineContingency S.agency) ∧
    (DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ↔
      ∀ w₁ w₂ : World, SameCreationProfile S.agency w₁ w₂) ∧
    (DeterministicImpersonalRegime S →
      DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
      ¬ GenuineContingency S.agency ∧
      profileMass S S.actual = 1 ∧
      shannonEntropy (profileLaw S) = 0) ∧
    (∀ (P : PositivityFilter World Being), P.IsModalUltrafilter →
      (PositivityRigid (KripkeFrame.universal World) P ↔ Subsingleton World) ∧
      (PositivityRigid (KripkeFrame.universal World) P →
        DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
        IntrinsicContent S.agency ∧
        ¬ GenuineContingency S.agency) ∧
      (GenuineContingency S.agency →
        ¬ PositivityRigid (KripkeFrame.universal World) P ∧
        ∃ w₁ w₂ : World, ∃ c : Creature,
          P.Positive w₁ (liftProposition {w | S.agency.created w c}) ∧
          ¬ P.Positive w₂ (liftProposition {w | S.agency.created w c})) ∧
      (DDF.Interop.BenzmuellerModalUltrafilter.ModalCollapse (discreteFrame World) ∧
        PositivityRigid (discreteFrame World) P)) := by
  have hDetIff :
      (∃ det : Being → Creature → Prop, ∀ w c, S.agency.created w c ↔ det (S.agency.will w) c) ↔
        IntrinsicContent S.agency := by
    constructor
    · rintro ⟨det, hDet⟩
      refine ⟨det, fun w c => ?_⟩
      exact ⟨fun hInt => (hDet w c).mp (hLaws.efficacy hInt),
        fun hD => hLaws.sourcing ((hDet w c).mpr hD)⟩
    · rintro ⟨content, hCont⟩
      refine ⟨content, fun w c => ?_⟩
      exact ⟨fun hCr => (hCont w c).mp (hLaws.sourcing hCr),
        fun hC => hLaws.efficacy ((hCont w c).mpr hC)⟩
  have hColIff :
      IntrinsicContent S.agency ↔ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency :=
    (modalCollapse_iff_intrinsicContent hSimple hLaws).symm
  have hNotContIff :
      DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ↔
        ¬ GenuineContingency S.agency := by
    rw [genuineContingency_iff_not_modalCollapse, not_not]
  have hSameIff := modalCollapse_iff_forall_sameCreationProfile S.agency
  refine ⟨hDetIff, hColIff, hNotContIff, hSameIff, ?_, ?_⟩
  · intro hDet
    have hCol := hColIff.mp hDet
    have hNoCont := hNotContIff.mp hCol
    have hMassOne : profileMass S S.actual = 1 :=
      (profileMass_eq_one_iff_support_same S S.actual).mpr (fun u _ => hSameIff.mp hCol u S.actual)
    have hEntZero : shannonEntropy (profileLaw S) = 0 := by
      classical
      rw [profileLaw_eq_dirac_of_mass_one S hMassOne]
      unfold profileDiracLaw
      exact shannonEntropy_diracLaw (profileIdx S S.actual)
    exact ⟨hCol, hNoCont, hMassOne, hEntZero⟩
  · intro P hU
    have hRigIff := modal_collapse_iff_positivity_rigidity (KripkeFrame.universal World) P hU
    have hRigSubIff : PositivityRigid (KripkeFrame.universal World) P ↔ Subsingleton World := by
      rw [← hRigIff]
      constructor
      · intro hFrameCol
        refine ⟨fun u v => ?_⟩
        exact (KripkeFrame.universal World).collapse_iff.mp hFrameCol u v trivial
      · intro hSub
        exact (KripkeFrame.universal World).collapse_iff.mpr (fun u v _ => hSub.elim u v)
    have hRigForces : PositivityRigid (KripkeFrame.universal World) P →
        DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
        IntrinsicContent S.agency ∧
        ¬ GenuineContingency S.agency := by
      intro hRig
      have hFrameCol := hRigIff.mpr hRig
      have hAgencyCol : DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency := by
        intro w c hwc v
        exact hFrameCol {u | S.agency.created u c} hwc v trivial
      exact ⟨hAgencyCol, hColIff.mpr hAgencyCol, hNotContIff.mp hAgencyCol⟩
    have hDiscCol : DDF.Interop.BenzmuellerModalUltrafilter.ModalCollapse (discreteFrame World) :=
      (discreteFrame World).collapse_iff.mpr (fun _ _ h => h)
    have hDiscRig : PositivityRigid (discreteFrame World) P :=
      (modal_collapse_iff_positivity_rigidity (discreteFrame World) P hU).mp hDiscCol
    refine ⟨hRigSubIff, hRigForces, fun hCont => ?_, ⟨hDiscCol, hDiscRig⟩⟩
    refine ⟨fun hRig => (hRigForces hRig).2.2 hCont, ?_⟩
    rcases hCont with ⟨w₁, w₂, c, h₁, h₂⟩
    have hPos1 : P.Positive w₁ (liftProposition {w | S.agency.created w c}) :=
      (P.positive_lift_iff w₁ ⟨(hU w₁).1⟩ {w | S.agency.created w c}).mpr h₁
    have hNotPos2 : ¬ P.Positive w₂ (liftProposition {w | S.agency.created w c}) := by
      intro hPos2
      exact h₂ ((P.positive_lift_iff w₂ ⟨(hU w₂).1⟩ {w | S.agency.created w c}).mp hPos2)
    exact ⟨w₁, w₂, c, hPos1, hNotPos2⟩

/-- **The Exact Trilemma of Contingent Creation (`contingent_creation_trilemma`):**
For EVERY `SimpleNecessaryCreationSystem S` satisfying `S.Premises` (cross-world
unique necessary simple pure-act root, `DivineSimplicity`, `CreativeLaws`
modeling effective sourcing across all three branches, and actual-world support
`0 < S.lottery.prob S.actual`):
0. The unique foundation `g = S.agency.essence` holds `Aseity`, necessary
   presence, `NonComposition`, and `ActusPurus` across EVERY world `w`.
1. `S` falls into **exactly one** of three mutually exclusive creation regimes:
   - `DeterministicImpersonalRegime S`,
   - `BruteStochasticChanceRegime S`,
   - `ExtrinsicNonStochasticSelectionRegime S` (alias `ElectiveIntentionalAgencyRegime S`).
2. **Branch 1 (Deterministic Impersonal):** forces `ModalCollapse S.agency`,
   `¬ GenuineContingency S.agency`, `profileMass S S.actual = 1`, and
   `shannonEntropy (profileLaw S) = 0`.
3. **Branch 2 (Brute Stochastic Chance):** yields `GenuineContingency S.agency`
   at the price of strictly positive **profile-level** Shannon entropy
   (`0 < shannonEntropy (profileLaw S)` and `0 < entropy Finset.univ (profileLaw S).prob`,
   invariant under duplicating identical worlds!), no profile of probability `1`,
   exact contrastive KL surprisal
   `klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob = -Real.log (profileMass S S.actual) > 0`,
   and a distinct positive-mass alternative world `wAlt` sharing the exact same
   simple intrinsic act (`S.agency.will S.actual = S.agency.will wAlt`) with
   strictly positive contrastive KL surprisal.
4. **Branch 3 (Extrinsic Non-Stochastic Selection / Elective Intentional Agency):**
   yields `GenuineContingency S.agency`, `¬ ModalCollapse S.agency`,
   `¬ IntrinsicContent S.agency`, `profileMass S S.actual = 1`, zero
   profile-level stochastic entropy (`shannonEntropy (profileLaw S) = 0`) and
   zero contrastive KL surprisal, every positive-mass world sharing `S.actual`'s
   creation profile while an unchosen distinct realizable alternative `wAlt` has
   `S.lottery.prob wAlt = 0` and `profileMass S wAlt = 0` under the exact same
   simple intrinsic act, alongside `realizes_any_creation_profile` witnessing
   that any prescribed creation profile admits a simple single-act `Agency`
   realization via extrinsic termination. -/
theorem contingent_creation_trilemma
    {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (hP : S.Premises) :
    -- 0. Unique necessary simple pure-act root preserved across every world
    (∃! g : Being,
      (∀ w : World, Aseity (S.orders w) g) ∧
      (∀ w : World, (S.orders w).present g) ∧
      (∀ w : World, NonComposition (S.orders w) g) ∧
      (∀ w : World, ActusPurus (S.orders w) g) ∧
      g = S.agency.essence) ∧
    -- 1. Exact exhaustive and pairwise mutually exclusive 3-way partition
    (DeterministicImpersonalRegime S ∨
      BruteStochasticChanceRegime S ∨
      ExtrinsicNonStochasticSelectionRegime S) ∧
    ¬ (DeterministicImpersonalRegime S ∧ BruteStochasticChanceRegime S) ∧
    ¬ (DeterministicImpersonalRegime S ∧ ExtrinsicNonStochasticSelectionRegime S) ∧
    ¬ (BruteStochasticChanceRegime S ∧ ExtrinsicNonStochasticSelectionRegime S) ∧
    -- 2. Branch 1 consequence: deterministic intrinsic grounding forces modal collapse
    (DeterministicImpersonalRegime S →
      DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
      ¬ GenuineContingency S.agency ∧
      profileMass S S.actual = 1 ∧
      shannonEntropy (profileLaw S) = 0) ∧
    -- 3. Branch 2 consequence: brute stochastic chance forces profile-level entropy and KL gap
    (BruteStochasticChanceRegime S →
      GenuineContingency S.agency ∧
      ¬ IntrinsicContent S.agency ∧
      0 < shannonEntropy (profileLaw S) ∧
      0 < entropy Finset.univ (profileLaw S).prob ∧
      (∀ p : {p // p ∈ profileSupport S}, (profileLaw S).prob p < 1) ∧
      klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob =
        -Real.log (profileMass S S.actual) ∧
      0 < klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob ∧
      ∃ wAlt : World,
        0 < S.lottery.prob wAlt ∧
        0 < profileMass S wAlt ∧
        ¬ SameCreationProfile S.agency S.actual wAlt ∧
        S.agency.will S.actual = S.agency.will wAlt ∧
        0 < klNats (profileDiracLaw S wAlt).prob (profileLaw S).prob) ∧
    -- 4. Branch 3 consequence: extrinsic non-stochastic selection reconciles simplicity and contingency
    (ExtrinsicNonStochasticSelectionRegime S →
      GenuineContingency S.agency ∧
      ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
      ¬ IntrinsicContent S.agency ∧
      profileMass S S.actual = 1 ∧
      shannonEntropy (profileLaw S) = 0 ∧
      klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob = 0 ∧
      (∀ w : World, 0 < S.lottery.prob w → SameCreationProfile S.agency w S.actual) ∧
      (∃ wAlt : World,
        S.lottery.prob wAlt = 0 ∧
        profileMass S wAlt = 0 ∧
        ¬ SameCreationProfile S.agency S.actual wAlt ∧
        S.agency.will S.actual = S.agency.will wAlt) ∧
      (∀ profile : World → Creature → Prop,
        ∃ M : Agency World Unit Creature,
          DivineSimplicity M ∧ CreativeLaws M ∧ ∀ w c, M.created w c ↔ profile w c)) := by
  classical
  have hDivSimple : DivineSimplicity S.agency := hP.2.2.2.2.2.2.2.1
  have hCreLaws : CreativeLaws S.agency := hP.2.2.2.2.2.2.2.2.1
  have hActPos : 0 < S.lottery.prob S.actual := hP.2.2.2.2.2.2.2.2.2
  have hActProfPos : 0 < profileMass S S.actual :=
    lt_of_lt_of_le hActPos (lottery_prob_le_profileMass S S.actual)
  obtain ⟨_, g, ⟨hAseityAll, hNecAll, hNonCompAll, hPureActAll, _, hEqEss, _⟩, _⟩ :=
    simple_necessary_system_unique_pure_root S hP
  have hUniqueRoot : ∃! g : Being,
      (∀ w : World, Aseity (S.orders w) g) ∧
      (∀ w : World, (S.orders w).present g) ∧
      (∀ w : World, NonComposition (S.orders w) g) ∧
      (∀ w : World, ActusPurus (S.orders w) g) ∧
      g = S.agency.essence := by
    refine ⟨g, ⟨hAseityAll, hNecAll, hNonCompAll, hPureActAll, hEqEss⟩, ?_⟩
    intro g' hg'
    exact hg'.2.2.2.2.trans hEqEss.symm
  have hDetThm := deterministic_impersonal_forces_modal_collapse S hDivSimple hCreLaws
  have hIntIffNoCont : IntrinsicContent S.agency ↔ ¬ GenuineContingency S.agency :=
    hDetThm.2.1.trans hDetThm.2.2.1
  have hPart :
      DeterministicImpersonalRegime S ∨
      BruteStochasticChanceRegime S ∨
      ExtrinsicNonStochasticSelectionRegime S := by
    by_cases hInt : IntrinsicContent S.agency
    · exact Or.inl hInt
    · have hCont : GenuineContingency S.agency := by
        by_contra hNo
        exact hInt (hIntIffNoCont.mpr hNo)
      rcases lt_or_eq_of_le (profileMass_le_one S S.actual) with hLt | hEq
      · exact Or.inr (Or.inl ⟨hCont, hLt⟩)
      · exact Or.inr (Or.inr ⟨hCont, hInt, hEq⟩)
  have hExcl12 : ¬ (DeterministicImpersonalRegime S ∧ BruteStochasticChanceRegime S) :=
    fun ⟨h1, h2⟩ => hIntIffNoCont.mp h1 h2.1
  have hExcl13 : ¬ (DeterministicImpersonalRegime S ∧ ExtrinsicNonStochasticSelectionRegime S) :=
    fun ⟨h1, h3⟩ => h3.2.1 h1
  have hExcl23 : ¬ (BruteStochasticChanceRegime S ∧ ExtrinsicNonStochasticSelectionRegime S) :=
    fun ⟨h2, h3⟩ => (ne_of_lt h2.2) h3.2.2
  have hB1 : DeterministicImpersonalRegime S →
      DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
      ¬ GenuineContingency S.agency ∧
      profileMass S S.actual = 1 ∧
      shannonEntropy (profileLaw S) = 0 :=
    hDetThm.2.2.2.2.1
  have hB2 : BruteStochasticChanceRegime S →
      GenuineContingency S.agency ∧
      ¬ IntrinsicContent S.agency ∧
      0 < shannonEntropy (profileLaw S) ∧
      0 < entropy Finset.univ (profileLaw S).prob ∧
      (∀ p : {p // p ∈ profileSupport S}, (profileLaw S).prob p < 1) ∧
      klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob =
        -Real.log (profileMass S S.actual) ∧
      0 < klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob ∧
      ∃ wAlt : World,
        0 < S.lottery.prob wAlt ∧
        0 < profileMass S wAlt ∧
        ¬ SameCreationProfile S.agency S.actual wAlt ∧
        S.agency.will S.actual = S.agency.will wAlt ∧
        0 < klNats (profileDiracLaw S wAlt).prob (profileLaw S).prob := by
    rintro ⟨hCont, hLt1⟩
    have hNotInt : ¬ IntrinsicContent S.agency := fun hInt => hIntIffNoCont.mp hInt hCont
    have hNotAllSame : ¬ ∀ u : World, 0 < S.lottery.prob u → SameCreationProfile S.agency u S.actual := by
      intro hAll
      have hEq1 := (profileMass_eq_one_iff_support_same S S.actual).mpr hAll
      linarith
    push Not at hNotAllSame
    rcases hNotAllSame with ⟨wAlt, hwAltPos, hDiffAlt⟩
    have hDiffSymm : ¬ SameCreationProfile S.agency S.actual wAlt := fun hSame =>
      hDiffAlt (sameCreationProfile_symm hSame)
    have hIdxNe : profileIdx S S.actual ≠ profileIdx S wAlt := fun hEq =>
      hDiffSymm ((sameCreationProfile_iff_eq S.agency S.actual wAlt).mpr (congrArg Subtype.val hEq))
    have hAltProfPos : 0 < profileMass S wAlt :=
      lt_of_lt_of_le hwAltPos (lottery_prob_le_profileMass S wAlt)
    obtain ⟨hEntNat, hEntBit, hAllLt1⟩ :=
      shannonEntropy_pos_of_two_pos_atoms (profileLaw S) hIdxNe hActProfPos hAltProfPos
    have hKlAct := klNats_diracLaw_eq_neg_log (profileLaw S) (w₀ := profileIdx S S.actual) hActProfPos
    have hKlAlt := klNats_diracLaw_eq_neg_log (profileLaw S) (w₀ := profileIdx S wAlt) hAltProfPos
    have hKlActEq : klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob =
        -Real.log (profileMass S S.actual) := by
      simpa only [profileDiracLaw, profileLaw, profileMass, profileIdx] using hKlAct.1
    have hKlActPos : 0 < klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob := by
      simpa only [profileDiracLaw] using hKlAct.2 hLt1
    have hKlAltPos : 0 < klNats (profileDiracLaw S wAlt).prob (profileLaw S).prob := by
      simpa only [profileDiracLaw] using hKlAlt.2 (hAllLt1 (profileIdx S wAlt))
    exact ⟨hCont, hNotInt, hEntNat, hEntBit, hAllLt1, hKlActEq, hKlActPos,
      ⟨wAlt, hwAltPos, hAltProfPos, hDiffSymm, same_intrinsic_act hDivSimple S.actual wAlt, hKlAltPos⟩⟩
  have hB3 : ExtrinsicNonStochasticSelectionRegime S →
      GenuineContingency S.agency ∧
      ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency ∧
      ¬ IntrinsicContent S.agency ∧
      profileMass S S.actual = 1 ∧
      shannonEntropy (profileLaw S) = 0 ∧
      klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob = 0 ∧
      (∀ w : World, 0 < S.lottery.prob w → SameCreationProfile S.agency w S.actual) ∧
      (∃ wAlt : World,
        S.lottery.prob wAlt = 0 ∧
        profileMass S wAlt = 0 ∧
        ¬ SameCreationProfile S.agency S.actual wAlt ∧
        S.agency.will S.actual = S.agency.will wAlt) ∧
      (∀ profile : World → Creature → Prop,
        ∃ M : Agency World Unit Creature,
          DivineSimplicity M ∧ CreativeLaws M ∧ ∀ w c, M.created w c ↔ profile w c) := by
    rintro ⟨hCont, _, hMassOne⟩
    have hNotCol : ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse S.agency :=
      (genuineContingency_iff_not_modalCollapse S.agency).mp hCont
    rcases hCont with ⟨u, v, c, huc, hNotVc⟩
    -- Confirm directly via `distinct_acts_of_distinct_creation` that identical intrinsic acts
    -- alongside distinct creation profiles forbid `IntrinsicContent`.
    have hNotIntDirect : ¬ IntrinsicContent S.agency := fun hInt =>
      distinct_acts_of_distinct_creation hCreLaws hInt huc hNotVc
        (same_intrinsic_act hDivSimple u v)
    have hLawEqDirac : profileLaw S = profileDiracLaw S S.actual :=
      profileLaw_eq_dirac_of_mass_one S hMassOne
    have hEntZero : shannonEntropy (profileLaw S) = 0 := by
      rw [hLawEqDirac]
      unfold profileDiracLaw
      exact shannonEntropy_diracLaw (profileIdx S S.actual)
    have hKlZero : klNats (profileDiracLaw S S.actual).prob (profileLaw S).prob = 0 := by
      have hKl := klNats_diracLaw_eq_neg_log (profileLaw S) (w₀ := profileIdx S S.actual) hActProfPos
      have hVal : (profileLaw S).prob (profileIdx S S.actual) = 1 := by
        simpa [profileLaw, profileMass, profileIdx] using hMassOne
      simpa only [profileDiracLaw, hVal, Real.log_one, neg_zero] using hKl.1
    have hSupportSame : ∀ w : World, 0 < S.lottery.prob w → SameCreationProfile S.agency w S.actual :=
      (profileMass_eq_one_iff_support_same S S.actual).mp hMassOne
    have hExAlt : ∃ wAlt : World, ¬ SameCreationProfile S.agency S.actual wAlt := by
      by_cases hSameU : SameCreationProfile S.agency S.actual u
      · refine ⟨v, fun hSameV => ?_⟩
        exact hNotVc ((hSameV c).mp ((hSameU c).mpr huc))
      · exact ⟨u, hSameU⟩
    rcases hExAlt with ⟨wAlt, hAltDiff⟩
    have hwAltZero : S.lottery.prob wAlt = 0 := by
      have hNotPos : ¬ 0 < S.lottery.prob wAlt := fun hPos =>
        hAltDiff (sameCreationProfile_symm (hSupportSame wAlt hPos))
      exact le_antisymm (le_of_not_gt hNotPos) (S.lottery.nonneg wAlt)
    have hAltMassZero : profileMass S wAlt = 0 := by
      have hIdxNe : profileIdx S wAlt ≠ profileIdx S S.actual := fun hEq =>
        hAltDiff ((sameCreationProfile_iff_eq S.agency S.actual wAlt).mpr
          (congrArg Subtype.val hEq).symm)
      have hVal : (profileLaw S).prob (profileIdx S wAlt) = 0 := by
        rw [hLawEqDirac]
        simp [profileDiracLaw, diracLaw, hIdxNe]
      exact hVal
    refine ⟨⟨u, v, c, huc, hNotVc⟩, hNotCol, hNotIntDirect, hMassOne, hEntZero, hKlZero,
      hSupportSame,
      ⟨wAlt, hwAltZero, hAltMassZero, hAltDiff, same_intrinsic_act hDivSimple S.actual wAlt⟩,
      fun profile => realizes_any_creation_profile profile⟩
  exact ⟨hUniqueRoot, hPart, hExcl12, hExcl13, hExcl23, hB1, hB2, hB3⟩

/-! ### Constructive Finite Witnesses for All Three Branches of the Trilemma -/

open DDF.Rivals.ClassicalThomisticSimplicity.Models (BeingHere order order_laws
  order_wellFounded unique_ground source_alone_without_creation mixedAgency
  mixed_simple mixed_creative_laws)

/-- Fair two-world probability law assigning probability `1 / 2` to each Boolean world. -/
def fairBoolLaw : FiniteLaw ℝ Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private theorem order_some_connected (c : Bool) : GroundingConnected (order (some c)) := by
  have hPathFromSource : ∀ x : BeingHere, (order (some c)).present x →
      Relation.ReflTransGen (DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.GroundingLink (order (some c))) .source x ∧
      Relation.ReflTransGen (DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.GroundingLink (order (some c))) x .source := by
    intro x hx
    cases x with
    | source => exact ⟨.refl, .refl⟩
    | basis b =>
      have hEq : b = c := (Option.some.inj hx).symm
      subst hEq
      have hEdge : (order (some b)).prior .source (.basis b) := .sustain rfl
      exact ⟨.single ⟨trivial, rfl, Or.inl hEdge⟩, .single ⟨rfl, trivial, Or.inr hEdge⟩⟩
    | whole b =>
      have hEq : b = c := (Option.some.inj hx).symm
      subst hEq
      have hE1 : (order (some b)).prior .source (.basis b) := .sustain rfl
      have hE2 : (order (some b)).prior (.basis b) (.whole b) := .constitute rfl
      let L := DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.GroundingLink (order (some b))
      have h1 : L .source (.basis b) := ⟨trivial, rfl, Or.inl hE1⟩
      have h2 : L (.basis b) (.whole b) := ⟨rfl, rfl, Or.inl hE2⟩
      have h2' : L (.whole b) (.basis b) := ⟨rfl, rfl, Or.inr hE2⟩
      have h1' : L (.basis b) .source := ⟨rfl, trivial, Or.inr hE1⟩
      exact ⟨(Relation.ReflTransGen.single h1).tail h2, (Relation.ReflTransGen.single h2').tail h1'⟩
  intro a b ha hb
  exact (hPathFromSource a ha).2.trans (hPathFromSource b hb).1

private theorem order_none_connected : GroundingConnected (order none) := by
  intro a b ha hb
  have haS : a = .source := (source_alone_without_creation a).mp ha
  have hbS : b = .source := (source_alone_without_creation b).mp hb
  subst haS; subst hbS
  exact .refl

private theorem order_some_localJoin (c : Bool) : GroundingLocalJoin (order (some c)) := by
  intro x a b _ ha hb
  cases ha with
  | sustain =>
    cases hb with
    | sustain => exact ⟨.source, .refl, .refl⟩
  | constitute =>
    cases hb with
    | constitute => exact ⟨.basis _, .refl, .refl⟩

private theorem order_none_localJoin : GroundingLocalJoin (order none) := by
  intro x a b _ ha _
  cases ha with
  | sustain h => cases h
  | constitute h => cases h

private theorem order_option_connected (o : Option Bool) : GroundingConnected (order o) := by
  cases o with
  | none => exact order_none_connected
  | some c => exact order_some_connected c

private theorem order_option_localJoin (o : Option Bool) : GroundingLocalJoin (order o) := by
  cases o with
  | none => exact order_none_localJoin
  | some c => exact order_some_localJoin c

private theorem order_some_explains (choice : Bool → Option Bool) (hAct : choice true = some true) :
    ∀ x : BeingHere, (order (choice true)).present x →
      (∃ w : Bool, ¬ (order (choice w)).present x) →
      ∃ a : BeingHere, (order (choice true)).prior a x := by
  rw [hAct]
  intro x hx hAbs
  cases x with
  | source =>
    rcases hAbs with ⟨w, hw⟩
    exact (hw trivial).elim
  | basis b =>
    have hEq : b = true := (Option.some.inj hx).symm
    subst hEq
    exact ⟨.source, .sustain rfl⟩
  | whole b =>
    have hEq : b = true := (Option.some.inj hx).symm
    subst hEq
    exact ⟨.basis true, .constitute rfl⟩

/-- Concrete Branch 1 witness (Deterministic Impersonal Modal Collapse) over
`Bool` worlds and `BeingHere` beings. -/
def branch1CollapseSystem : SimpleNecessaryCreationSystem Bool BeingHere Unit Bool where
  orders := fun _ => order (some true)
  actual := true
  agency := mixedAgency (fun _ : Bool => some true)
  lottery := diracLaw true

/-- Concrete Branch 2 witness (Brute Stochastic Chance with exact `Real.log 2`
profile-level Shannon entropy and `Real.log 2` contrastive KL gap) over `Bool`
worlds and `BeingHere` beings. -/
def branch2StochasticSystem : SimpleNecessaryCreationSystem Bool BeingHere Unit Bool where
  orders := fun w => order (if w then some true else none)
  actual := true
  agency := mixedAgency (fun w : Bool => if w then some true else none)
  lottery := fairBoolLaw

/-- Concrete Branch 3 witness (Extrinsic Non-Stochastic Selection / Elective
Intentional Simple Creator realizing genuine contingency without modal collapse
and with zero profile-level stochastic entropy) over `Bool` worlds and
`BeingHere` beings. -/
def branch3ElectiveSystem : SimpleNecessaryCreationSystem Bool BeingHere Unit Bool where
  orders := fun w => order (if w then some true else none)
  actual := true
  agency := mixedAgency (fun w : Bool => if w then some true else none)
  lottery := diracLaw true

private theorem branch1CollapseSystem_premises : branch1CollapseSystem.Premises :=
  ⟨fun _ => order_laws (some true),
   fun _ => order_wellFounded (some true),
   ⟨.source, trivial⟩,
   fun _ => order_some_connected true,
   fun _ => order_some_localJoin true,
   order_some_explains (fun _ => some true) rfl,
   fun _ => (unique_ground (some true) .source).mpr rfl,
   mixed_simple _,
   mixed_creative_laws _,
   by norm_num [branch1CollapseSystem, diracLaw]⟩

private theorem branch2StochasticSystem_premises : branch2StochasticSystem.Premises :=
  ⟨fun w => order_laws (if w then some true else none),
   fun w => order_wellFounded (if w then some true else none),
   ⟨.source, trivial⟩,
   fun w => order_option_connected (if w then some true else none),
   fun w => order_option_localJoin (if w then some true else none),
   order_some_explains (fun w => if w then some true else none) rfl,
   fun w => (unique_ground (if w then some true else none) .source).mpr rfl,
   mixed_simple _,
   mixed_creative_laws _,
   by norm_num [branch2StochasticSystem, fairBoolLaw]⟩

private theorem branch3ElectiveSystem_premises : branch3ElectiveSystem.Premises :=
  ⟨fun w => order_laws (if w then some true else none),
   fun w => order_wellFounded (if w then some true else none),
   ⟨.source, trivial⟩,
   fun w => order_option_connected (if w then some true else none),
   fun w => order_option_localJoin (if w then some true else none),
   order_some_explains (fun w => if w then some true else none) rfl,
   fun w => (unique_ground (if w then some true else none) .source).mpr rfl,
   mixed_simple _,
   mixed_creative_laws _,
   by norm_num [branch3ElectiveSystem, diracLaw]⟩

private theorem branch2_profiles_ne :
    branch2StochasticSystem.agency.created true ≠ branch2StochasticSystem.agency.created false := by
  intro hEq
  have hAtTrue : branch2StochasticSystem.agency.created false true := by
    rw [← hEq]
    rfl
  cases hAtTrue

private theorem branch2_profileMass_eq_half (b : Bool) :
    profileMass branch2StochasticSystem b = 1 / 2 := by
  classical
  unfold profileMass createdProfileMass
  rw [Fintype.sum_bool]
  cases b
  · rw [ite_eq_right branch2_profiles_ne, ite_eq_left rfl]
    norm_num [branch2StochasticSystem, fairBoolLaw]
  · rw [ite_eq_left rfl, ite_eq_right branch2_profiles_ne.symm]
    norm_num [branch2StochasticSystem, fairBoolLaw]

private theorem branch2_profileLaw_entropy :
    entropy Finset.univ (profileLaw branch2StochasticSystem).prob = 1 ∧
    shannonEntropy (profileLaw branch2StochasticSystem) = Real.log 2 := by
  classical
  let e : Bool ≃ {p // p ∈ profileSupport branch2StochasticSystem} :=
    { toFun := fun b => profileIdx branch2StochasticSystem b
      invFun := fun p => decide (p.1 true)
      left_inv := fun b => by
        cases b
        · simp [profileIdx, branch2StochasticSystem, mixedAgency, order]
        · simp [profileIdx, branch2StochasticSystem, mixedAgency, order]
      right_inv := fun ⟨p, hp⟩ => by
        obtain ⟨u, _, rfl⟩ :=
          (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hp
        cases u
        · apply Subtype.ext
          simp [profileIdx, branch2StochasticSystem, mixedAgency, order]
        · apply Subtype.ext
          simp [profileIdx, branch2StochasticSystem, mixedAgency, order] }
  have hComp : (profileLaw branch2StochasticSystem).prob ∘ e.symm.symm = fairBit := by
    funext b
    simpa [e, profileLaw, profileMass, profileIdx, fairBit] using branch2_profileMass_eq_half b
  have hBit : entropy Finset.univ (profileLaw branch2StochasticSystem).prob = 1 := by
    have hRel := entropy_relabel e.symm (profileLaw branch2StochasticSystem).prob
    rw [hComp, entropy_fairBit] at hRel
    exact hRel.symm
  exact ⟨hBit, by unfold shannonEntropy; rw [hBit, one_mul]⟩

/-- **All Three Branches of the Trilemma Are Constructively Inhabited (With Multi-World Rigidity Witness):**
On the shared finite carrier `(Bool, BeingHere, Unit, Bool)` anchored at the
exact same unique necessary simple pure-act root `BeingHere.source` across
EVERY world `w : Bool`, all three systems satisfy `S.Premises` (including
actual-world support `0 < S.lottery.prob true` and cross-world `GroundLaws` /
`Aseity`):
1. `branch1CollapseSystem` realizes Branch 1 (`DeterministicImpersonalRegime`,
   `ModalCollapse`, `¬ GenuineContingency`, `profileMass = 1`, zero
   profile-level Shannon entropy), AND demonstrates non-vacuous multi-world
   `ModalCollapse (discreteFrame Bool)` and
   `PositivityRigid (discreteFrame Bool) (PositivityFilter.principal .source)`
   on the 2-world carrier `Bool` (`false ≠ true`).
2. `branch2StochasticSystem` realizes Branch 2 (`BruteStochasticChanceRegime`,
   `GenuineContingency`, `profileMass = 1 / 2`, exact profile-level
   `shannonEntropy (profileLaw ...) = Real.log 2`, exact bit entropy `1`, and
   exact profile-level KL contrastive gap `Real.log 2`).
3. `branch3ElectiveSystem` realizes Branch 3 (`ExtrinsicNonStochasticSelectionRegime`
   / `ElectiveIntentionalAgencyRegime`, `GenuineContingency`, `¬ ModalCollapse`,
   `¬ IntrinsicContent`, `DivineSimplicity`, cross-world `NonComposition` and
   `ActusPurus` of `.source` at EVERY world `w : Bool`, `profileMass = 1`, and
   zero profile-level Shannon entropy). -/
theorem contingent_creation_trilemma_all_three_branches_inhabited :
    -- Branch 1 witness + non-vacuous multi-world discreteFrame PositivityRigid witness
    (branch1CollapseSystem.Premises ∧
      DeterministicImpersonalRegime branch1CollapseSystem ∧
      DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse branch1CollapseSystem.agency ∧
      ¬ GenuineContingency branch1CollapseSystem.agency ∧
      profileMass branch1CollapseSystem true = 1 ∧
      shannonEntropy (profileLaw branch1CollapseSystem) = 0 ∧
      DDF.Interop.BenzmuellerModalUltrafilter.ModalCollapse (discreteFrame Bool) ∧
      PositivityRigid (discreteFrame Bool) (PositivityFilter.principal BeingHere.source) ∧
      ¬ PositivityRigid (KripkeFrame.universal Bool) (PositivityFilter.principal BeingHere.source)) ∧
    -- Branch 2 witness: Brute Stochastic Lottery with exact Real.log 2 profile-level entropy
    (branch2StochasticSystem.Premises ∧
      BruteStochasticChanceRegime branch2StochasticSystem ∧
      GenuineContingency branch2StochasticSystem.agency ∧
      profileMass branch2StochasticSystem true = 1 / 2 ∧
      shannonEntropy (profileLaw branch2StochasticSystem) = Real.log 2 ∧
      entropy Finset.univ (profileLaw branch2StochasticSystem).prob = 1 ∧
      klNats (profileDiracLaw branch2StochasticSystem true).prob
        (profileLaw branch2StochasticSystem).prob = Real.log 2) ∧
    -- Branch 3 witness: Extrinsic Non-Stochastic Simple Creator across every world
    (branch3ElectiveSystem.Premises ∧
      ExtrinsicNonStochasticSelectionRegime branch3ElectiveSystem ∧
      GenuineContingency branch3ElectiveSystem.agency ∧
      ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse branch3ElectiveSystem.agency ∧
      ¬ IntrinsicContent branch3ElectiveSystem.agency ∧
      DivineSimplicity branch3ElectiveSystem.agency ∧
      (∀ w : Bool, NonComposition (branch3ElectiveSystem.orders w) .source) ∧
      (∀ w : Bool, ActusPurus (branch3ElectiveSystem.orders w) .source) ∧
      (∀ w : Bool, (branch3ElectiveSystem.orders w).present .source) ∧
      profileMass branch3ElectiveSystem true = 1 ∧
      shannonEntropy (profileLaw branch3ElectiveSystem) = 0) := by
  have hP1 := branch1CollapseSystem_premises
  have hP2 := branch2StochasticSystem_premises
  have hP3 := branch3ElectiveSystem_premises
  have hB1Col : DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse branch1CollapseSystem.agency := by
    intro w c hwc v
    exact hwc
  have hB1Int : DeterministicImpersonalRegime branch1CollapseSystem :=
    (modalCollapse_iff_intrinsicContent (mixed_simple _) (mixed_creative_laws _)).mp hB1Col
  have hB1Det := deterministic_impersonal_forces_modal_collapse branch1CollapseSystem
    (mixed_simple _) (mixed_creative_laws _)
  obtain ⟨_, hB1NoCont, hB1Mass, hB1Ent⟩ := hB1Det.2.2.2.2.1 hB1Int
  have hPrinU : (PositivityFilter.principal (W := Bool) BeingHere.source).IsModalUltrafilter :=
    (PositivityFilter.principal_isPrincipalModalUltrafilter BeingHere.source).1
  have hDiscPair := (hB1Det.2.2.2.2.2 (PositivityFilter.principal BeingHere.source) hPrinU).2.2.2
  have hUnivNotRig :
      ¬ PositivityRigid (KripkeFrame.universal Bool) (PositivityFilter.principal BeingHere.source) := by
    intro hRig
    have hSub : Subsingleton Bool :=
      (hB1Det.2.2.2.2.2 (PositivityFilter.principal BeingHere.source) hPrinU).1.mp hRig
    exact Bool.false_ne_true (hSub.elim false true)
  have hB2Cont : GenuineContingency branch2StochasticSystem.agency :=
    ⟨true, false, true, rfl, by intro h; cases h⟩
  have hB2Mass : profileMass branch2StochasticSystem true = 1 / 2 := branch2_profileMass_eq_half true
  have hB2Reg : BruteStochasticChanceRegime branch2StochasticSystem :=
    ⟨hB2Cont, by change profileMass branch2StochasticSystem true < 1; rw [hB2Mass]; norm_num⟩
  have hB2Ent := branch2_profileLaw_entropy
  have hB2Tri := (contingent_creation_trilemma branch2StochasticSystem hP2).2.2.2.2.2.2.1 hB2Reg
  have hB2Kl :
      klNats (profileDiracLaw branch2StochasticSystem true).prob
        (profileLaw branch2StochasticSystem).prob = Real.log 2 := by
    change klNats (profileDiracLaw branch2StochasticSystem branch2StochasticSystem.actual).prob
      (profileLaw branch2StochasticSystem).prob = Real.log 2
    rw [hB2Tri.2.2.2.2.2.1]
    change -Real.log (profileMass branch2StochasticSystem true) = Real.log 2
    rw [hB2Mass, one_div, Real.log_inv, neg_neg]
  have hB3Cont : GenuineContingency branch3ElectiveSystem.agency :=
    ⟨true, false, true, rfl, by intro h; cases h⟩
  have hB3NotCol : ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse branch3ElectiveSystem.agency :=
    (genuineContingency_iff_not_modalCollapse branch3ElectiveSystem.agency).mp hB3Cont
  have hB3NotInt : ¬ IntrinsicContent branch3ElectiveSystem.agency := fun hInt =>
    hB3NotCol ((modalCollapse_iff_intrinsicContent (mixed_simple _) (mixed_creative_laws _)).mpr hInt)
  have hB3Mass : profileMass branch3ElectiveSystem true = 1 := by
    apply (profileMass_eq_one_iff_support_same branch3ElectiveSystem true).mpr
    intro u huPos
    cases u
    · simp [branch3ElectiveSystem, diracLaw] at huPos
    · intro c; exact Iff.rfl
  have hB3Reg : ExtrinsicNonStochasticSelectionRegime branch3ElectiveSystem :=
    ⟨hB3Cont, hB3NotInt, hB3Mass⟩
  have hB3Tri := (contingent_creation_trilemma branch3ElectiveSystem hP3).2.2.2.2.2.2.2 hB3Reg
  obtain ⟨_, g3, ⟨_, hNec3, hNonComp3, hPure3, _, hEqEss3, _⟩, _⟩ :=
    simple_necessary_system_unique_pure_root branch3ElectiveSystem hP3
  have hg3Source : g3 = .source := hEqEss3
  subst hg3Source
  refine ⟨⟨hP1, hB1Int, hB1Col, hB1NoCont, hB1Mass, hB1Ent, hDiscPair.1, hDiscPair.2, hUnivNotRig⟩,
    ⟨hP2, hB2Reg, hB2Cont, hB2Mass, hB2Ent.2, hB2Ent.1, hB2Kl⟩,
    ⟨hP3, hB3Reg, hB3Cont, hB3NotCol, hB3NotInt, mixed_simple _, hNonComp3, hPure3, hNec3,
      hB3Mass, hB3Tri.2.2.2.2.1⟩⟩

/-- Spliced witness combining Branch 3's contingent creative agency and Dirac
lottery with Branch 1's constant grounding orders (`fun _ => order (some true)`).
Demonstrates transparently that `SimpleNecessaryCreationSystem.Premises` alone
does not bind `agency.created` to `orders.present`. -/
def splicedConstantOrderSystem : SimpleNecessaryCreationSystem Bool BeingHere Unit Bool where
  orders := branch1CollapseSystem.orders
  actual := true
  agency := branch3ElectiveSystem.agency
  lottery := branch3ElectiveSystem.lottery

/-- Explicit creation-to-being bridge binding `S.agency.created` to presence in
`S.orders` through an interpretation `embed : Creature → Being`. -/
def CreationPresenceBridge {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature)
    (embed : Creature → Being) : Prop :=
  ∀ w c, S.agency.created w c ↔ (S.orders w).present (embed c)

/-- **Creation-to-Being Grounding Order Boundary:**
1. Without an explicit `Creature → Being` bridge, `splicedConstantOrderSystem`
   satisfies `Premises`, `GenuineContingency`, and `NonChanceOutsideSelectionRegime`
   while keeping identical grounding orders across all worlds (`∀ w v, orders w = orders v`).
2. Once `CreationPresenceBridge S embed` is supplied, `GenuineContingency S.agency`
   strictly forces distinct grounding orders across worlds (`∃ w₁ w₂, S.orders w₁ ≠ S.orders w₂`). -/
theorem creation_orders_coupling_boundary :
    (splicedConstantOrderSystem.Premises ∧
      GenuineContingency splicedConstantOrderSystem.agency ∧
      NonChanceOutsideSelectionRegime splicedConstantOrderSystem ∧
      ∀ w v : Bool, splicedConstantOrderSystem.orders w = splicedConstantOrderSystem.orders v) ∧
    (∀ {World Being Power Creature : Type} [Fintype World]
      (S : SimpleNecessaryCreationSystem World Being Power Creature)
      (embed : Creature → Being),
      CreationPresenceBridge S embed →
      GenuineContingency S.agency →
      ∃ w₁ w₂ : World, S.orders w₁ ≠ S.orders w₂) := by
  have hP1 := branch1CollapseSystem_premises
  have hB3 := contingent_creation_trilemma_all_three_branches_inhabited.2.2
  have hPremSplice : splicedConstantOrderSystem.Premises :=
    ⟨hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1, hP1.2.2.2.2.1, hP1.2.2.2.2.2.1,
     hP1.2.2.2.2.2.2.1, hB3.1.2.2.2.2.2.2.2.1, hB3.1.2.2.2.2.2.2.2.2.1,
     hB3.1.2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨hPremSplice, hB3.2.2.1, hB3.2.1, fun _ _ => rfl⟩, ?_⟩
  intro World Being Power Creature _ S embed hBridge ⟨w₁, w₂, c, h1, h2⟩
  refine ⟨w₁, w₂, fun hEq => ?_⟩
  have hPres1 : (S.orders w₁).present (embed c) := (hBridge w₁ c).mp h1
  rw [hEq] at hPres1
  exact h2 ((hBridge w₂ c).mpr hPres1)

end ContingencyCollapseTrilemma

/-! ## Part II: Intelligence, Representational Capacity Floor, and Semantic Non-Reduction (Rung 7 -> 8) -/

section RepresentationalFloorAndSemanticGrounding

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- An internal representational selector over a finite menu `menu : Finset Profile`
of candidate creation profiles, mapping profiles into an internal code space
`Code` via `rep : Profile -> Code` and reading out the chosen profile via
`choose : Code -> Profile`. -/
structure RepresentationalSelector (Profile Code : Type) where
  menu : Finset Profile
  rep : Profile → Code
  choose : Code → Profile

/-- Faithfulness of a `RepresentationalSelector`: reading `choose (rep p)`
recovers every candidate profile `p` in `menu` without ambiguity. -/
def RepresentationalSelector.Faithful {Profile Code : Type}
    (sel : RepresentationalSelector Profile Code) : Prop :=
  ∀ p ∈ sel.menu, sel.choose (sel.rep p) = p

/-- **Elective Selection Representational Capacity Floor (`Rung 7 -> 8`):**
Suppose a faithful `RepresentationalSelector` (`sel.Faithful`) discriminates a
finite menu `sel.menu` of `k = sel.menu.card >= 2` distinct realizable creation
profiles through an internal representation space `Code`. Then:
1. `sel.rep` is strictly injective on `sel.menu` (`readout_on_iff`): no two
   distinct candidate profiles may collapse onto the same internal code.
2. Any representation collision (`rep' p₁ = rep' p₂` with `p₁ ≠ p₂`) strictly
   forbids separating `p₁` from `p₂` via any predicate on `Code`
   (`no_readout_of_fiber_split`).
3. The internal code space must satisfy the exact cardinality floor
   `sel.menu.card <= Fintype.card Code` (and `2 <= Fintype.card Code`).
4. The selector requires strictly positive representational bit capacity
   `1 <= Real.logb 2 sel.menu.card <= Real.logb 2 (Fintype.card Code)`, bounded
   above by the uniform-code Shannon entropy (`entropy_uniform`). -/
theorem elective_selection_representational_floor
    {Profile Code : Type} [DecidableEq Profile] [Fintype Code] [DecidableEq Code]
    (sel : RepresentationalSelector Profile Code)
    (hk : 2 ≤ sel.menu.card) (hFaith : sel.Faithful) :
    Set.InjOn sel.rep (sel.menu : Set Profile) ∧
    (∀ {rep' : Profile → Code} {p₁ p₂ : Profile},
      rep' p₁ = rep' p₂ → p₁ ≠ p₂ →
        ¬ ∃ test : Code → Prop, ∀ p : Profile, test (rep' p) ↔ p = p₁) ∧
    sel.menu.card ≤ Fintype.card Code ∧
    2 ≤ Fintype.card Code ∧
    (1 : ℝ) ≤ Real.logb 2 (sel.menu.card : ℝ) ∧
    0 < Real.logb 2 (sel.menu.card : ℝ) ∧
    Real.logb 2 (sel.menu.card : ℝ) ≤ Real.logb 2 (Fintype.card Code : ℝ) ∧
    Real.logb 2 (sel.menu.card : ℝ) ≤ entropy (Finset.univ : Finset Code) (uniformMass Finset.univ) := by
  have hNonemptyMenu : sel.menu.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, _⟩ := hNonemptyMenu
  have : Nonempty Profile := ⟨p₀⟩
  have hInj : Set.InjOn sel.rep (sel.menu : Set Profile) :=
    (readout_on_iff (sel.menu : Set Profile) sel.rep id).mp ⟨sel.choose, hFaith⟩
  have hNoSplit : ∀ {rep' : Profile → Code} {p₁ p₂ : Profile},
      rep' p₁ = rep' p₂ → p₁ ≠ p₂ →
        ¬ ∃ test : Code → Prop, ∀ p : Profile, test (rep' p) ↔ p = p₁ := by
    intro rep' p₁ p₂ hColl hNe
    exact no_readout_of_fiber_split (P := fun p => p = p₁) hColl rfl hNe.symm
  have hCardLe : sel.menu.card ≤ Fintype.card Code := by
    calc sel.menu.card = (sel.menu.image sel.rep).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Finset.univ : Finset Code).card := Finset.card_le_univ _
      _ = Fintype.card Code := Finset.card_univ
  have hCodeGe2 : 2 ≤ Fintype.card Code := le_trans hk hCardLe
  have hDPos : (0 : ℝ) < (sel.menu.card : ℝ) := by
    have : 0 < sel.menu.card := by omega
    exact_mod_cast this
  have hGeOne : (1 : ℝ) ≤ Real.logb 2 (sel.menu.card : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (sel.menu.card : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk)
  have hLogPos : 0 < Real.logb 2 (sel.menu.card : ℝ) := lt_of_lt_of_le zero_lt_one hGeOne
  have hLogLe : Real.logb 2 (sel.menu.card : ℝ) ≤ Real.logb 2 (Fintype.card Code : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hDPos (by exact_mod_cast hCardLe)
  have hCodeNonempty : (Finset.univ : Finset Code).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    have h0 : Fintype.card Code = 0 := by
      rw [← Finset.card_univ, hEmp, Finset.card_empty]
    omega
  have hEntUnif :
      entropy (Finset.univ : Finset Code) (uniformMass Finset.univ) =
        Real.logb 2 (Fintype.card Code : ℝ) := by
    simpa [Finset.card_univ] using entropy_uniform hCodeNonempty
  exact ⟨hInj, hNoSplit, hCardLe, hCodeGe2, hGeOne, hLogPos, hLogLe, hEntUnif ▸ hLogLe⟩

/-- **Explicit Contrast: Single-Act (`Unit`) Extrinsic Simplicity vs. Internal Multi-State Codes:**
Clarifies the exact architectural boundary between Part I and Part II:
1. No `RepresentationalSelector` operating through a 1-state internal code
   (`Code = Unit`, `Fintype.card Unit = 1`) can faithfully discriminate a menu
   of `k >= 2` candidate creation profiles.
2. In direct contrast, a single-act (`Act = Unit`) Thomistic `Agency` still
   realizes genuinely distinct creation profiles across worlds with
   `DivineSimplicity` and `CreativeLaws` (`realizes_any_creation_profile`),
   bypassing an internal multi-state register precisely because its
   differentiation is extrinsic (`¬ IntrinsicContent`). -/
theorem single_act_extrinsic_agency_bypasses_internal_code_register :
    (∀ (Profile : Type) [DecidableEq Profile] (sel : RepresentationalSelector Profile Unit),
      2 ≤ sel.menu.card → ¬ sel.Faithful) ∧
    (∃ M : Agency Bool Unit Bool,
      DivineSimplicity M ∧
      CreativeLaws M ∧
      GenuineContingency M ∧
      ¬ IntrinsicContent M ∧
      ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse M) := by
  refine ⟨fun Profile _ sel hk hFaith => ?_, ?_⟩
  · have hGe2 := (elective_selection_representational_floor sel hk hFaith).2.2.2.1
    have hCard1 : Fintype.card Unit = 1 := Fintype.card_unit
    omega
  · obtain ⟨M, hSimple, hLaws, hProf⟩ :=
      realizes_any_creation_profile (fun (w : Bool) (c : Bool) => w = true ∧ c = true)
    have hCrT : M.created true true := (hProf true true).mpr ⟨rfl, rfl⟩
    have hNotCrF : ¬ M.created false true := fun h => Bool.false_ne_true ((hProf false true).mp h).1
    have hCont : GenuineContingency M := ⟨true, false, true, hCrT, hNotCrF⟩
    have hNotCol : ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse M :=
      (genuineContingency_iff_not_modalCollapse M).mp hCont
    have hNotInt : ¬ IntrinsicContent M := fun hInt =>
      hNotCol ((modalCollapse_iff_intrinsicContent hSimple hLaws).mpr hInt)
    exact ⟨M, hSimple, hLaws, hCont, hNotInt, hNotCol⟩

/-- **Honest Epistemic Curtain (`BehavioralFiberCurtain`):**
Two systems `x, y : S` produce identical external observable readouts
(`observe x = observe y`) while splitting on an internal semantic, intentional,
or causal-integration property (`Internal x ∧ ¬ Internal y`). -/
def BehavioralFiberCurtain {S O : Type*} (observe : S → O) (Internal : S → Prop) : Prop :=
  ∃ x y : S, observe x = observe y ∧ Internal x ∧ ¬ Internal y

/-- Any `BehavioralFiberCurtain` strictly forbids mechanical external detection
of `Internal` from `observe` alone (Engine 1 fiber-quotient blindness). -/
theorem behavioralFiberCurtain_forbids_external_detector {S O : Type*}
    {observe : S → O} {Internal : S → Prop}
    (hCurtain : BehavioralFiberCurtain observe Internal) :
    ¬ ∃ detector : O → Prop, ∀ s : S, detector (observe s) ↔ Internal s := by
  rcases hCurtain with ⟨x, y, hObs, hx, hy⟩
  exact no_readout_of_fiber_split hObs hx hy

private theorem channel_rounds_one_posterior
    (s : DDF.Extensions.EvolutionaryReliabilityAndEAAN.Channel) (p : unitInterval)
    (h1 : 0 < ((s.rounds 1).predict p).val) (h : 0 < (s.predict p).val) :
    (s.rounds 1).posterior p h1 = s.posterior p h := by
  apply Subtype.ext
  change p.val * (s.onFirst ^ 1).val /
      (p.val * (s.onFirst ^ 1).val + (1 - p.val) * (s.onSecond ^ 1).val) =
    p.val * s.onFirst.val /
      (p.val * s.onFirst.val + (1 - p.val) * s.onSecond.val)
  simp

/-- **Observational Ambiguity of Survival-Only Selection and Stateless Mimicry:**
Couples EAAN evolutionary survival-curve indistinguishability
(`indistinguishable_survival_opposite_policies`, `Ecology.survival_only_minimax_error`)
and stateless behavioral mimicry (`behavioral_indistinguishability_with_opposite_integration`)
with Engine 1 fiber-quotient blindness (`no_readout_of_fiber_split`) to prove:
1. **Survival-Only Policy and Reliability Ambiguity (EAAN):** There exist an
   ecology `e`, population/decoder pair `(p, d)`, and stakes `terms` whose
   survival curve `e.survivalCurve p d` matches its reflected twin
   `(symm p, symm d)` at EVERY horizon `n`, yet yields opposite survivor
   reliabilities (`33 / 38` vs `5 / 38`), opposite strictly optimal policies
   (`Policy.follow` vs `Policy.reverse`), a sharp survival-only minimax
   reliability-estimation error floor of `7 / 19`, and a
   `BehavioralFiberCurtain` forbidding any survival-curve predicate recovering
   `Policy.follow.StrictlyBest`.
2. **Stateless Behavioral Mimicry vs. Causal Integration:** For every
   transcript mode `speaks : Bool`, the recurrent agent `cell true speaks` and
   stateless lookup mimic `cell false speaks` produce identical public
   transcripts while splitting strictly on causal integration
   (`0 < integrationLoss` vs `0`), establishing a `BehavioralFiberCurtain` that
   forbids both external predicate detectors and Boolean classifiers of
   `0 < integrationLoss`. -/
theorem blind_syntactic_or_survival_surrogate_fails_semantic_grounding :
    -- (a) Survival-only observational ambiguity for reliability and optimal policy (EAAN)
    (∃ (e : Ecology) (p d : unitInterval) (terms : DDF.Reality.TruthEncounterAndEpistemicLight.RelianceTerms)
       (h : 0 < ((e.naturalistic d).predict p).val)
       (k : 0 < ((e.naturalistic (unitInterval.symm d)).predict (unitInterval.symm p)).val),
      e.survivalCurve p d = e.survivalCurve (unitInterval.symm p) (unitInterval.symm d) ∧
      ((e.naturalistic d).posterior p h).val = 33 / 38 ∧
      ((e.naturalistic (unitInterval.symm d)).posterior (unitInterval.symm p) k).val = 5 / 38 ∧
      Policy.follow.StrictlyBest terms ((e.naturalistic d).posterior p h) ∧
      Policy.reverse.StrictlyBest terms
        ((e.naturalistic (unitInterval.symm d)).posterior (unitInterval.symm p) k) ∧
      (∀ (h1 : 0 < (((e.naturalistic d).rounds 1).predict p).val)
         (k1 : 0 < (((e.naturalistic (unitInterval.symm d)).rounds 1).predict (unitInterval.symm p)).val)
         (estimate : (ℕ → unitInterval) → ℝ),
        (7 / 19 : ℝ) ≤
          max |estimate (e.survivalCurve p d) - (((e.naturalistic d).rounds 1).posterior p h1).val|
            |estimate (e.survivalCurve (unitInterval.symm p) (unitInterval.symm d)) -
              (((e.naturalistic (unitInterval.symm d)).rounds 1).posterior (unitInterval.symm p) k1).val|) ∧
      BehavioralFiberCurtain
        (fun cfg : unitInterval × unitInterval => e.survivalCurve cfg.1 cfg.2)
        (fun cfg => ∃ hs : 0 < ((e.naturalistic cfg.2).predict cfg.1).val,
          Policy.follow.StrictlyBest terms ((e.naturalistic cfg.2).posterior cfg.1 hs)) ∧
      ¬ ∃ detector : (ℕ → unitInterval) → Prop,
          ∀ cfg : unitInterval × unitInterval,
            detector (e.survivalCurve cfg.1 cfg.2) ↔
              ∃ hs : 0 < ((e.naturalistic cfg.2).predict cfg.1).val,
                Policy.follow.StrictlyBest terms ((e.naturalistic cfg.2).posterior cfg.1 hs)) ∧
    -- (b) Stateless behavioral mimicry vs causal integration
    (∀ speaks : Bool,
      (cell true speaks).behavior = (cell false speaks).behavior ∧
      0 < integrationLoss (cell true speaks) ∧
      integrationLoss (cell false speaks) = 0 ∧
      (∀ C : Transcript → Bool,
        ¬ ∀ i : Bool, C (cell i speaks).behavior = true ↔ 0 < integrationLoss (cell i speaks))) ∧
    BehavioralFiberCurtain CausalAgent.behavior (fun a => 0 < integrationLoss a) ∧
    ¬ ∃ detector : Transcript → Prop,
        ∀ a : CausalAgent, detector a.behavior ↔ 0 < integrationLoss a := by
  obtain ⟨e, p, d, terms, h, k, hSurv, hHigh, hLow, hBestFollow, hBestRev⟩ :=
    indistinguishable_survival_opposite_policies
  have hCurveEq :
      e.survivalCurve p d = e.survivalCurve (unitInterval.symm p) (unitInterval.symm d) := by
    funext n
    exact hSurv n
  have hMinimax :
      ∀ (h1 : 0 < (((e.naturalistic d).rounds 1).predict p).val)
        (k1 : 0 < (((e.naturalistic (unitInterval.symm d)).rounds 1).predict (unitInterval.symm p)).val)
        (estimate : (ℕ → unitInterval) → ℝ),
        (7 / 19 : ℝ) ≤
          max |estimate (e.survivalCurve p d) - (((e.naturalistic d).rounds 1).posterior p h1).val|
            |estimate (e.survivalCurve (unitInterval.symm p) (unitInterval.symm d)) -
              (((e.naturalistic (unitInterval.symm d)).rounds 1).posterior (unitInterval.symm p) k1).val| := by
    intro h1 k1 estimate
    have hMM := (e.survival_only_minimax_error p d 1 h1 k1 estimate).1
    have hEqX : (((e.naturalistic d).rounds 1).posterior p h1).val = 33 / 38 := by
      rw [channel_rounds_one_posterior (e.naturalistic d) p h1 h]
      exact hHigh
    have hEqY :
        (((e.naturalistic (unitInterval.symm d)).rounds 1).posterior (unitInterval.symm p) k1).val =
          5 / 38 := by
      rw [channel_rounds_one_posterior (e.naturalistic (unitInterval.symm d)) (unitInterval.symm p) k1 k]
      exact hLow
    have hGap : |(((e.naturalistic d).rounds 1).posterior p h1).val -
        (((e.naturalistic (unitInterval.symm d)).rounds 1).posterior (unitInterval.symm p) k1).val| / 2 =
        7 / 19 := by
      rw [hEqX, hEqY]
      norm_num
    simpa only [hGap] using hMM
  have hNotFollowRefl :
      ¬ ∃ hs : 0 < ((e.naturalistic (unitInterval.symm d)).predict (unitInterval.symm p)).val,
        Policy.follow.StrictlyBest terms
          ((e.naturalistic (unitInterval.symm d)).posterior (unitInterval.symm p) hs) := by
    rintro ⟨hs, hFol⟩
    have hPostEq :
        (e.naturalistic (unitInterval.symm d)).posterior (unitInterval.symm p) hs =
          (e.naturalistic (unitInterval.symm d)).posterior (unitInterval.symm p) k := rfl
    rw [hPostEq] at hFol
    exact lt_asymm (hFol .reverse (by decide)) (hBestRev .follow (by decide))
  let survObs : unitInterval × unitInterval → (ℕ → unitInterval) :=
    fun cfg => e.survivalCurve cfg.1 cfg.2
  let survPred : unitInterval × unitInterval → Prop :=
    fun cfg => ∃ hs : 0 < ((e.naturalistic cfg.2).predict cfg.1).val,
      Policy.follow.StrictlyBest terms ((e.naturalistic cfg.2).posterior cfg.1 hs)
  have hSurvCurtain : BehavioralFiberCurtain survObs survPred :=
    ⟨(p, d), (unitInterval.symm p, unitInterval.symm d), hCurveEq, ⟨h, hBestFollow⟩, hNotFollowRefl⟩
  have hNoSurvDet :
      ¬ ∃ detector : (ℕ → unitInterval) → Prop,
        ∀ cfg : unitInterval × unitInterval, detector (survObs cfg) ↔ survPred cfg :=
    no_readout_of_fiber_split (observe := survObs) (P := survPred)
      (x := (p, d)) (y := (unitInterval.symm p, unitInterval.symm d))
      hCurveEq ⟨h, hBestFollow⟩ hNotFollowRefl
  have hWave9All : ∀ speaks : Bool,
      (cell true speaks).behavior = (cell false speaks).behavior ∧
      0 < integrationLoss (cell true speaks) ∧
      integrationLoss (cell false speaks) = 0 ∧
      (∀ C : Transcript → Bool,
        ¬ ∀ i : Bool, C (cell i speaks).behavior = true ↔ 0 < integrationLoss (cell i speaks)) := by
    intro speaks
    obtain ⟨hBeh, hPos, hZero, _, _, hNoClass⟩ :=
      behavioral_indistinguishability_with_opposite_integration speaks
    exact ⟨funext hBeh, hPos, hZero, fun C => (hNoClass C).1⟩
  obtain ⟨hBehT, hPosT, hZeroT, _⟩ := hWave9All true
  have hNotPosF : ¬ 0 < integrationLoss (cell false true) := by
    rw [hZeroT]
    exact lt_irrefl 0
  have hBehCurtain : BehavioralFiberCurtain CausalAgent.behavior (fun a => 0 < integrationLoss a) :=
    ⟨cell true true, cell false true, hBehT, hPosT, hNotPosF⟩
  have hNoBehDet :
      ¬ ∃ detector : Transcript → Prop,
        ∀ a : CausalAgent, detector a.behavior ↔ 0 < integrationLoss a :=
    no_readout_of_fiber_split (observe := CausalAgent.behavior)
      (P := fun a => 0 < integrationLoss a)
      (x := cell true true) (y := cell false true) hBehT hPosT hNotPosF
  exact ⟨⟨e, p, d, terms, h, k, hCurveEq, hHigh, hLow, hBestFollow, hBestRev,
      hMinimax, hSurvCurtain, hNoSurvDet⟩,
    hWave9All, hBehCurtain, hNoBehDet⟩

/-- **Honest Epistemic Curtain (`behavioral_fiber_curtain_leaves_intentionality_open`):**
Preserves Engine 1 honesty by proving exact observational ambiguity limits under
external behavioral transcripts and adaptive probes alone, together with the
exact calibration premises that restore recovery:
1. **Causal Integration Curtain and Bayes-Risk Lower Bound (AI Moral Standing + Engine 1):**
   `BehavioralFiberCurtain` on `CausalAgent.behavior` vs `0 < integrationLoss`,
   forbidding any transcript-only predicate detector (`no_readout_of_fiber_split`)
   and imposing the sharp Bayes-risk lower bound `min (p * L_FN) ((1 - p) * L_FP)`
   under every interior prior `0 < p < 1` and positive asymmetric losses.
2. **Phenomenal Valence and Moral Standing Curtain:** Identical adaptive probe
   responses across `ordinaryTone`, `invertedTone`, and `absentTone`
   (`inverted_valence_and_zombie_equivalence`), forming a `BehavioralFiberCurtain`
   for `Subject.HasStanding` and ruling out any standing classifier on public
   profiles alone (`no_behavioral_standing_test`).
3. **Monitoring Fidelity Curtain:** Identical adaptive probe responses across
   `counter id` and `counterWithPhase` with opposite `Machine.FaithfulMonitor`
   (`monitoring_fidelity_underdetermined`).
4. **Unbounded-History Calibration Recovery (Sharpness):** Supplying an explicit
   shared decoder calibrated over all histories restores standing classification
   (`standing_classifier_of_shared_decoder`), and full monitor resolution
   restores intentional content recovery
   (`report_resolution_changes_content_recovery`). -/
theorem behavioral_fiber_curtain_leaves_intentionality_open :
    -- 1. Causal integration curtain and sharp Bayes-risk lower bound
    (BehavioralFiberCurtain CausalAgent.behavior (fun a => 0 < integrationLoss a) ∧
      ¬ ∃ detector : Transcript → Prop,
          ∀ a : CausalAgent, detector a.behavior ↔ 0 < integrationLoss a) ∧
    (∀ (speaks : Bool) (C : Transcript → Bool) (p L_FN L_FP : ℝ),
      0 < p → p < 1 → 0 < L_FN → 0 < L_FP →
      min (p * L_FN) ((1 - p) * L_FP) ≤
        DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds.channelBayesRisk
          p L_FN L_FP
          (DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship.fiberChannel speaks)
          (DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship.probeDecision C)) ∧
    -- 2. Phenomenal valence / moral standing curtain on identical adaptive probes
    (BehavioralFiberCurtain
      (fun s : Subject ℕ ℕ Bool ℕ ℕ => s.machine.profile)
      Subject.HasStanding ∧
      ¬ ∃ detector : (List ℕ → Bool × ℕ) → Prop,
          ∀ s : Subject ℕ ℕ Bool ℕ ℕ, detector s.machine.profile ↔ s.HasStanding) ∧
    (¬ ∃ judge : (List ℕ → Bool × ℕ) → Prop,
      ∀ s : Subject ℕ ℕ Bool ℕ ℕ, s.ClaimsOnPresence →
        (∀ h, (s.machine.profile h).2 = s.machine.state h) →
        (judge s.machine.profile ↔ s.HasStanding)) ∧
    -- 3. Monitoring fidelity underdetermined by all adaptive probes
    ((∀ e, Probe.run (counter id).profile [] e = Probe.run counterWithPhase.profile [] e) ∧
      (counter id).FaithfulMonitor ∧ ¬ counterWithPhase.FaithfulMonitor) ∧
    -- 4. Sharpness: calibrated shared decoder over all histories and full monitor resolution
    ((∀ (population : Set (Subject ℕ ℕ Bool ℕ ℕ)) (decode : ℕ → Option ℝ),
      (∀ s ∈ population, s.ClaimsOnPresence) →
      (∀ s ∈ population, ∀ h, decode (s.machine.profile h).2 = s.qualia (s.machine.state h)) →
      ∀ s ∈ population, (∃ h v, decode (s.machine.profile h).2 = some v) ↔ s.HasStanding) ∧
      ((counterSubject id ordinaryTone).ExpressesContent ∧
        ¬ (counterSubject (fun n => decide (0 < n)) ordinaryTone).ExpressesContent)) := by
  obtain ⟨hBehT, hPosT, hZeroT, _, _, _⟩ :=
    behavioral_indistinguishability_with_opposite_integration true
  have hBehEq : (cell true true).behavior = (cell false true).behavior := funext hBehT
  have hNotPosF : ¬ 0 < integrationLoss (cell false true) := by
    rw [hZeroT]
    exact lt_irrefl 0
  have hBehCurtain : BehavioralFiberCurtain CausalAgent.behavior (fun a => 0 < integrationLoss a) :=
    ⟨cell true true, cell false true, hBehEq, hPosT, hNotPosF⟩
  have hNoBehDet :
      ¬ ∃ detector : Transcript → Prop,
        ∀ a : CausalAgent, detector a.behavior ↔ 0 < integrationLoss a :=
    no_readout_of_fiber_split (observe := CausalAgent.behavior)
      (P := fun a => 0 < integrationLoss a)
      (x := cell true true) (y := cell false true) hBehEq hPosT hNotPosF
  have hRiskFloor : ∀ (speaks : Bool) (C : Transcript → Bool) (p L_FN L_FP : ℝ),
      0 < p → p < 1 → 0 < L_FN → 0 < L_FP →
      min (p * L_FN) ((1 - p) * L_FP) ≤
        DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds.channelBayesRisk
          p L_FN L_FP
          (DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship.fiberChannel speaks)
          (DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship.probeDecision C) := by
    intro speaks C p L_FN L_FP hp hp' hFN hFP
    exact (((behavioral_indistinguishability_with_opposite_integration speaks).2.2.2.2.2 C).2
      p L_FN L_FP 1 hp hp' hFN hFP (by norm_num) le_rfl).2.1
  have hInv := inverted_valence_and_zombie_equivalence
  have hStandA : (counterSubject id ordinaryTone).HasStanding := hInv.2.2.2.2.2.2.2.2.2.1
  have hNoStandZ : ¬ (counterSubject id absentTone).HasStanding := hInv.2.2.2.2.2.2.2.2.2.2.2
  have hProfEq :
      (counterSubject id ordinaryTone).machine.profile =
        (counterSubject id absentTone).machine.profile := rfl
  have hSubjCurtain :
      BehavioralFiberCurtain
        (fun s : Subject ℕ ℕ Bool ℕ ℕ => s.machine.profile)
        Subject.HasStanding :=
    ⟨counterSubject id ordinaryTone, counterSubject id absentTone, hProfEq, hStandA, hNoStandZ⟩
  have hNoSubjDet :
      ¬ ∃ detector : (List ℕ → Bool × ℕ) → Prop,
        ∀ s : Subject ℕ ℕ Bool ℕ ℕ, detector s.machine.profile ↔ s.HasStanding :=
    no_readout_of_fiber_split
      (observe := fun s : Subject ℕ ℕ Bool ℕ ℕ => s.machine.profile)
      (P := Subject.HasStanding)
      (x := counterSubject id ordinaryTone) (y := counterSubject id absentTone)
      hProfEq hStandA hNoStandZ
  exact ⟨⟨hBehCurtain, hNoBehDet⟩, hRiskFloor, ⟨hSubjCurtain, hNoSubjDet⟩,
    no_behavioral_standing_test, monitoring_fidelity_underdetermined,
    ⟨fun pop dec hCl hCal => standing_classifier_of_shared_decoder pop dec hCl hCal,
      report_resolution_changes_content_recovery ordinaryTone⟩⟩

end RepresentationalFloorAndSemanticGrounding

/-! ## Part III: Transfer Atlas (`XFER.W13CTE.*`), Monomorphic Master, Witness, and Audit -/

section TransfersAndMaster

/-- Six verified `ConstraintTransfer` records prefixed `"XFER.W13CTE."`,
covering all four `TransferKind` modes (`.forbids`, `.prices`, `.shapes`,
`.leavesOpen`), each built via `ConstraintTransfer.ofNames` with direct 1-hop
pruned proof-body dependencies on imported `DDF.*` theorems. -/
def wave13ContingencyAgencyTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames
      "XFER.W13CTE.UNIQUEROOT"
      .layer0Ground
      .r9_ultimateTelos
      ``DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.one_necessary_source
      ``simple_necessary_system_unique_pure_root
      .shapes
      ["Multiple competing foundations or contingent/composite roots across worlds in any SimpleNecessaryCreationSystem satisfying S.Premises"]
      "Applies one_necessary_source, unity_iff, simplicity_of_aseity, and exists_root_of_acc_inv to derive that S.agency.essence is the unique Aseity root at every world w, necessarily present, NonComposition, and ActusPurus across all worlds, grounding every present being and coinciding with esse, intellect, and will."
      "Whether the unique simple foundation creates deterministically, stochastically, or via extrinsic non-stochastic selection."
      "SimpleNecessaryCreationSystem satisfying S.Premises: cross-world GroundLaws, WellFounded prior, GroundingConnected, GroundingLocalJoin, actual existence, contingent PSR, cross-world Aseity of S.agency.essence, DivineSimplicity, CreativeLaws, and 0 < S.lottery.prob S.actual."
  , ConstraintTransfer.ofNames
      "XFER.W13CTE.MODALCOLLAPSE"
      .layer0Ground
      .r9_ultimateTelos
      ``DDF.Rivals.ClassicalThomisticSimplicity.modalCollapse_iff_intrinsicContent
      ``deterministic_impersonal_forces_modal_collapse
      .forbids
      ["Reconciling genuine modal contingency of creation with deterministic intrinsic grounding (IntrinsicContent) under DivineSimplicity and CreativeLaws, or combining GenuineContingency with universal-frame PositivityRigid"]
      "Equates deterministic functional grounding through S.agency.will with IntrinsicContent, Thomistic ModalCollapse, and failure of GenuineContingency (forcing profileMass = 1 and zero profile entropy); proves universal-frame PositivityRigid iff Subsingleton World via modal_collapse_iff_positivity_rigidity and positive_lift_iff while exhibiting non-vacuous multi-world rigidity on discreteFrame World."
      "Non-rigid extrinsic creative relations (Branches 2 and 3) where IntrinsicContent fails."
      "SimpleNecessaryCreationSystem with DivineSimplicity S.agency and CreativeLaws S.agency, paired with modal ultrafilter PositivityFilter on universal and discrete frames."
  , ConstraintTransfer.ofNames
      "XFER.W13CTE.ELECTIVETRILEMMA"
      .layer0Ground
      .r9_ultimateTelos
      ``DDF.Rivals.ClassicalThomisticSimplicity.realizes_any_creation_profile
      ``contingent_creation_trilemma
      .shapes
      ["Escaping the exact 3-way partition among DeterministicImpersonalRegime, BruteStochasticChanceRegime (with positive profile-level Shannon entropy and KL gap), and ExtrinsicNonStochasticSelectionRegime"]
      "Under S.Premises (cross-world GroundLaws/Aseity, DivineSimplicity, CreativeLaws modeling effective sourcing across all branches, and 0 < S.lottery.prob S.actual), pushes S.lottery forward to profileLaw S (invariant to duplicate identical worlds), proving Branch 2 forces 0 < shannonEntropy (profileLaw S) and contrastive KL gap -log(profileMass S actual) > 0 while Branch 3 attains profileMass = 1 and zero profile entropy alongside realizes_any_creation_profile witnessing simple extrinsic realization."
      "Which of the three constructively inhabited regimes governs a given model, and the substantive agency interpretation identifying Branch 3's non-stochastic extrinsic selection with libertarian elective will."
      "Any SimpleNecessaryCreationSystem satisfying S.Premises over a finite world carrier."
  , ConstraintTransfer.ofNames
      "XFER.W13CTE.REPFLOOR"
      .informationalQuantumSubstrate
      .r6_organismicGoal
      ``DDF.Foundations.ModalAndOntology.readout_on_iff
      ``elective_selection_representational_floor
      .prices
      ["Faithfully discriminating a menu of k >= 2 distinct creation profiles through an internal RepresentationalSelector with fewer than k code states or fewer than log2 k bits of capacity"]
      "Applies readout_on_iff, no_readout_of_fiber_split, and entropy_uniform directly on RepresentationalSelector (menu, rep, choose) to prove faithful recovery of k >= 2 profiles forces InjOn rep menu, menu.card <= Fintype.card Code, and 1 <= Real.logb 2 menu.card <= Real.logb 2 (Fintype.card Code), contrasted in single_act_extrinsic_agency_bypasses_internal_code_register with single-act (Unit) extrinsic Thomistic agency."
      "Internal code architecture above the log2 k bit floor, and extrinsic single-act differentiation where IntrinsicContent fails."
      "Faithful RepresentationalSelector discriminating a finite menu of k >= 2 creation profiles through a finite Code type."
  , ConstraintTransfer.ofNames
      "XFER.W13CTE.SURVIVALBLIND"
      .r3_selectedEffect
      .r7_consciousWelfare
      ``DDF.Extensions.EvolutionaryReliabilityAndEAAN.indistinguishable_survival_opposite_policies
      ``blind_syntactic_or_survival_surrogate_fails_semantic_grounding
      .forbids
      ["Recovering survivor reliability or strictly optimal follow-vs-reverse policy from survival curves alone, or recovering causal integrationLoss > 0 from Wave 9 public transcripts alone"]
      "Couples EAAN reflected ecologies sharing identical survival curves at every horizon with opposite survivor reliabilities (33/38 vs 5/38), opposite strictly optimal policies (follow vs reverse), and sharp 7/19 minimax reliability-estimation error floor alongside Wave 9 recurrent vs lookup CausalAgent behavioral indistinguishability and Engine 1 no_readout_of_fiber_split."
      "Any additional non-survival or internal causal premise separating reflected survival histories or recurrent vs lookup circuits."
      "EAAN reflected binary ecologies with RelianceTerms and Wave 9 two-bit CausalAgent circuits under public transcript observation."
  , ConstraintTransfer.ofNames
      "XFER.W13CTE.BEHAVIORALCURTAIN"
      .r7_consciousWelfare
      .r8_moralObligation
      ``DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship.behavioral_indistinguishability_with_opposite_integration
      ``behavioral_fiber_curtain_leaves_intentionality_open
      .leavesOpen
      ["Identifying causal integration, phenomenal valence/standing, or faithful monitoring solely from public transcripts or adaptive-probe profiles without an internal causal or calibrated-decoder premise"]
      "Establishes BehavioralFiberCurtain across Wave 9 causal integration (imposing the sharp Bayes-risk lower bound min(p*L_FN, (1-p)*L_FP) on every transcript classifier), ConsciousnessQualiaAndIntentionality adaptive-probe valence/standing splits (ordinaryTone, invertedTone, absentTone), and monitoring fidelity, while proving an explicit shared decoder calibrated across all histories restores standing classification and full report resolution restores content recovery."
      "Inner causal integration, felt valence, moral standing, and monitoring fidelity under external-transcript-only observation without internal causal or calibrated-decoder premises."
      "Wave 9 CausalAgent transcripts under asymmetric binary Bayes risk and ConsciousnessQualiaAndIntentionality adaptive-probe Subject populations." ]

/-- Metadata certification of `wave13ContingencyAgencyTransfers`: exact length `6`,
duplicate-free `"XFER.W13CTE."`-prefixed bridge IDs, explicit bridge list, and
full 4-mode `TransferKind` coverage. -/
theorem wave13ContingencyAgencyTransfers_verified :
    wave13ContingencyAgencyTransfers.length = 6 ∧
    (wave13ContingencyAgencyTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave13ContingencyAgencyTransfers.map ConstraintTransfer.bridgeId =
      ["UNIQUEROOT", "MODALCOLLAPSE", "ELECTIVETRILEMMA",
       "REPFLOOR", "SURVIVALBLIND", "BEHAVIORALCURTAIN"].map ("XFER.W13CTE." ++ ·) ∧
    ∀ k : TransferKind,
      (wave13ContingencyAgencyTransfers.map ConstraintTransfer.kind).contains k = true := by
  refine ⟨rfl, by decide, rfl, fun k => by cases k <;> decide⟩

/-- Bundled monomorphic (`levelParams = []`) results proposition covering every
public theorem of this module with zero exemptions. -/
def Wave13ContingencyAgencyResults : Prop :=
  -- 1. Genuine contingency iff failure of Thomistic modal collapse
  (∀ {World Act Creature : Type} (M : Agency World Act Creature),
    GenuineContingency M ↔ ¬ DDF.Rivals.ClassicalThomisticSimplicity.ModalCollapse M) ∧
  -- 2. Strict positivity of Shannon entropy for two positive atoms
  (∀ {Ω : Type} [Fintype Ω] (μ : FiniteLaw ℝ Ω) {w₁ w₂ : Ω},
    w₁ ≠ w₂ → 0 < μ.prob w₁ → 0 < μ.prob w₂ →
    0 < shannonEntropy μ ∧ 0 < entropy Finset.univ μ.prob ∧ ∀ w : Ω, μ.prob w < 1) ∧
  -- 3. Exact KL surprisal of a point-mass selection relative to an ambient law
  (∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (μ : FiniteLaw ℝ Ω) {w₀ : Ω},
    0 < μ.prob w₀ →
    klNats (diracLaw w₀).prob μ.prob = -Real.log (μ.prob w₀) ∧
    (μ.prob w₀ < 1 → 0 < klNats (diracLaw w₀).prob μ.prob)) ∧
  -- 4. Unique necessary cross-world simple pure-act root of every SimpleNecessaryCreationSystem
  type_of% (@simple_necessary_system_unique_pure_root) ∧
  -- 5. Deterministic impersonal grounding and universal vs discrete positivity rigidity
  type_of% (@deterministic_impersonal_forces_modal_collapse) ∧
  -- 6. Exact 3-way trilemma of contingent creation on profile-level pushforward law
  type_of% (@contingent_creation_trilemma) ∧
  -- 7. Concrete finite inhabitation of all three trilemma branches + multi-world rigidity
  type_of% (@contingent_creation_trilemma_all_three_branches_inhabited) ∧
  -- 7b. Creation-to-being grounding-order coupling boundary
  type_of% (@creation_orders_coupling_boundary) ∧
  -- 8. RepresentationalSelector capacity and bit floor
  type_of% (@elective_selection_representational_floor) ∧
  -- 9. Explicit contrast: single-act (Unit) extrinsic simplicity bypasses internal code register
  type_of% (@single_act_extrinsic_agency_bypasses_internal_code_register) ∧
  -- 10. BehavioralFiberCurtain forbids external mechanical detectors
  (∀ {S O : Type} {observe : S → O} {Internal : S → Prop},
    BehavioralFiberCurtain observe Internal →
      ¬ ∃ detector : O → Prop, ∀ s : S, detector (observe s) ↔ Internal s) ∧
  -- 11. Survival-only observational ambiguity (EAAN) and stateless mimicry
  type_of% (@blind_syntactic_or_survival_surrogate_fails_semantic_grounding) ∧
  -- 12. Honest epistemic curtain leaving inner integration/standing/monitoring open
  type_of% (@behavioral_fiber_curtain_leaves_intentionality_open) ∧
  -- 13. Transfer atlas metadata verification
  type_of% (@wave13ContingencyAgencyTransfers_verified)

/-- **Monomorphic Master Theorem (`levelParams = []`) for the Contingency-Collapse
Trilemma and Elective Agency.**
Directly bundles all 13 public theorems of this module with 100% public theorem
coverage and zero exemptions. -/
theorem wave13_contingency_collapse_trilemma_and_elective_agency_master :
    Wave13ContingencyAgencyResults :=
  ⟨fun M => genuineContingency_iff_not_modalCollapse M,
   fun {_ _} μ {_ _} hne h₁ h₂ => shannonEntropy_pos_of_two_pos_atoms μ hne h₁ h₂,
   fun {_ _ _} μ {_} hPos => klNats_diracLaw_eq_neg_log μ hPos,
   @simple_necessary_system_unique_pure_root,
   @deterministic_impersonal_forces_modal_collapse,
   @contingent_creation_trilemma,
   @contingent_creation_trilemma_all_three_branches_inhabited,
   @creation_orders_coupling_boundary,
   @elective_selection_representational_floor,
   @single_act_extrinsic_agency_bypasses_internal_code_register,
   fun hCurt => behavioralFiberCurtain_forbids_external_detector hCurt,
   @blind_syntactic_or_survival_surrogate_fails_semantic_grounding,
   @behavioral_fiber_curtain_leaves_intentionality_open,
   @wave13ContingencyAgencyTransfers_verified⟩

-- Constructive non-vacuity witness exercising
-- `wave13_contingency_collapse_trilemma_and_elective_agency_master` across
-- all three trilemma branches (including profile-level entropy, cross-world
-- pure actuality, and non-vacuous multi-world `discreteFrame Bool` rigidity),
-- `RepresentationalSelector` bit capacity vs single-act (`Unit`) extrinsic
-- contrast, genuine EAAN survival-curve ambiguity (`33/38` vs `5/38`, `7/19`
-- minimax floor), `BehavioralFiberCurtain`, and the 6-transfer atlas.
#ddf_witness wave13_contingency_collapse_trilemma_and_elective_agency_master :
    -- Part I witnesses: all 3 branches + non-vacuous 2-world discrete rigidity
    (DeterministicImpersonalRegime branch1CollapseSystem ∧
      ¬ GenuineContingency branch1CollapseSystem.agency ∧
      PositivityRigid (discreteFrame Bool)
        (PositivityFilter.principal DDF.Rivals.ClassicalThomisticSimplicity.Models.BeingHere.source)) ∧
    (BruteStochasticChanceRegime branch2StochasticSystem ∧
      shannonEntropy (profileLaw branch2StochasticSystem) = Real.log 2 ∧
      0 < klNats (profileDiracLaw branch2StochasticSystem true).prob
        (profileLaw branch2StochasticSystem).prob) ∧
    (ExtrinsicNonStochasticSelectionRegime branch3ElectiveSystem ∧
      GenuineContingency branch3ElectiveSystem.agency ∧
      (∀ w : Bool, ActusPurus (branch3ElectiveSystem.orders w) .source) ∧
      profileMass branch3ElectiveSystem true = 1 ∧
      shannonEntropy (profileLaw branch3ElectiveSystem) = 0) ∧
    -- Part II witnesses: RepresentationalSelector floor + Unit contrast + EAAN + behavioral curtain
    ((2 : ℕ) ≤ Fintype.card Bool ∧
      (1 : ℝ) ≤ Real.logb 2 (Fintype.card Bool : ℝ) ∧
      (∀ sel : RepresentationalSelector Bool Unit, 2 ≤ sel.menu.card → ¬ sel.Faithful) ∧
      (∃ (e : Ecology) (p d : unitInterval)
         (h : 0 < ((e.naturalistic d).predict p).val)
         (k : 0 < ((e.naturalistic (unitInterval.symm d)).predict (unitInterval.symm p)).val),
        e.survivalCurve p d = e.survivalCurve (unitInterval.symm p) (unitInterval.symm d) ∧
        ((e.naturalistic d).posterior p h).val = 33 / 38 ∧
        ((e.naturalistic (unitInterval.symm d)).posterior (unitInterval.symm p) k).val = 5 / 38) ∧
      BehavioralFiberCurtain CausalAgent.behavior (fun a => 0 < integrationLoss a) ∧
      ¬ ∃ detector : Transcript → Prop,
          ∀ a : CausalAgent, detector a.behavior ↔ 0 < integrationLoss a) ∧
    -- Part III witness: 6 verified transfers
    wave13ContingencyAgencyTransfers.length = 6 := by
  obtain ⟨_, _, _, _, hDet, hTri, hInhab, _, hRepFloor, hUnitContrast, hCurtForb, hBlind,
    hCurtain, hTransVer⟩ :=
    wave13_contingency_collapse_trilemma_and_elective_agency_master
  have hB1 := hInhab.1
  have hB2 := hInhab.2.1
  have hB3 := hInhab.2.2
  have hB1NoCont := (hDet branch1CollapseSystem
    hB1.1.2.2.2.2.2.2.2.1 hB1.1.2.2.2.2.2.2.2.2.1).2.2.2.2.1 hB1.2.1 |>.2.1
  have hB2KlPos :
      0 < klNats (profileDiracLaw branch2StochasticSystem true).prob
        (profileLaw branch2StochasticSystem).prob := by
    rw [hB2.2.2.2.2.2.2]
    exact log_two_pos
  have hB3Tri := (hTri branch3ElectiveSystem hB3.1).2.2.2.2.2.2.2 hB3.2.1
  let boolSel : RepresentationalSelector Bool Bool := ⟨Finset.univ, id, id⟩
  have hRep := hRepFloor boolSel (by decide) (fun _ _ => rfl)
  have hBitLe : (1 : ℝ) ≤ Real.logb 2 (Fintype.card Bool : ℝ) :=
    hRep.2.2.2.2.1.trans hRep.2.2.2.2.2.2.1
  obtain ⟨e, p, d, _, h, k, hSurvEq, hHigh, hLow, _⟩ := hBlind.1
  exact ⟨⟨hB1.2.1, hB1NoCont, hB1.2.2.2.2.2.2.2.1⟩,
    ⟨hB2.2.1, hB2.2.2.2.2.1, hB2KlPos⟩,
    ⟨hB3.2.1, hB3Tri.1, hB3.2.2.2.2.2.2.2.1, hB3Tri.2.2.2.1, hB3Tri.2.2.2.2.1⟩,
    ⟨hRep.2.2.2.1, hBitLe, hUnitContrast.1 Bool,
      ⟨e, p, d, h, k, hSurvEq, hHigh, hLow⟩,
      hCurtain.1.1, hCurtForb hCurtain.1.1⟩,
    hTransVer.1⟩

end TransfersAndMaster

end

#ddf_audit_frontier_module
  ({ label := "Contingency-Collapse Trilemma and Elective Agency"
     master := some ``wave13_contingency_collapse_trilemma_and_elective_agency_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     checkStructureFieldsLive :=
       [ ``SimpleNecessaryCreationSystem
       , ``RepresentationalSelector ]
     bridgeIdPrefix := "XFER.W13CTE."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     extraCouplings :=
       [ (``DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.unity_iff,
          ``simple_necessary_system_unique_pure_root)
       , (``DDF.Rivals.ClassicalThomisticSimplicity.simplicity_of_aseity,
          ``simple_necessary_system_unique_pure_root)
       , (``DDF.Foundations.ModalAndOntology.exists_root_of_acc_inv,
          ``simple_necessary_system_unique_pure_root)
       , (``DDF.Interop.BenzmuellerModalUltrafilter.modal_collapse_iff_positivity_rigidity,
          ``deterministic_impersonal_forces_modal_collapse)
       , (``DDF.Interop.BenzmuellerModalUltrafilter.PositivityFilter.positive_lift_iff,
          ``deterministic_impersonal_forces_modal_collapse)
       , (``DDF.Rivals.ClassicalThomisticSimplicity.distinct_acts_of_distinct_creation,
          ``contingent_creation_trilemma)
       , (``DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split,
          ``elective_selection_representational_floor)
       , (``DDF.Foundations.InformationAndCoding.entropy_uniform,
          ``elective_selection_representational_floor)
       , (``DDF.Rivals.ClassicalThomisticSimplicity.realizes_any_creation_profile,
          ``single_act_extrinsic_agency_bypasses_internal_code_register)
       , (``DDF.Extensions.EvolutionaryReliabilityAndEAAN.Ecology.survival_only_minimax_error,
          ``blind_syntactic_or_survival_surrogate_fails_semantic_grounding)
       , (``DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split,
          ``blind_syntactic_or_survival_surrogate_fails_semantic_grounding)
       , (``DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship.behavioral_indistinguishability_with_opposite_integration,
          ``blind_syntactic_or_survival_surrogate_fails_semantic_grounding)
       , (``DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split,
          ``behavioral_fiber_curtain_leaves_intentionality_open)
       , (``DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality.inverted_valence_and_zombie_equivalence,
          ``behavioral_fiber_curtain_leaves_intentionality_open)
       , (``DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality.no_behavioral_standing_test,
          ``behavioral_fiber_curtain_leaves_intentionality_open)
       , (``DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality.monitoring_fidelity_underdetermined,
          ``behavioral_fiber_curtain_leaves_intentionality_open)
       ] } : DDF.Meta.KernelHygieneAndVacuityAudit.ModuleAuditConfig).withTransfers
    wave13ContingencyAgencyTransfers

end DDF.UnifiedReality.MetaphysicsAndTheology.ContingencyCollapseTrilemmaAndElectiveAgency
