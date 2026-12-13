import DDF.Reality.TypedBridgeConstitution
import DDF.Reality.SilhouetteIdentifiability
import Mathlib.Tactic

/-!
# Axiom of Purpose Model Theory (ZF vs. ZFC Model-Theoretic Discipline)

## Big Picture: What Is This File Doing and Why?

In mathematical logic, the Axiom of Choice is never just asserted without study:
logicians build models of ZF where Choice holds (ZFC) alongside countermodels
where Choice fails, proving both **relative consistency** and **independence**.
This module applies the exact same discipline to the **Axiom of Purpose**: it is
modeled strictly as an explicit predicate on candidate universes (NEVER as a
global Lean `axiom`).

A reader can trace four explicit postulates and how cleanly they separate:

1. **Part 1 (`P1`, `SatisfiesTypedDescription`) and Normative Postulate `N`:**
   Requires a concrete `StratifiedHistory` exhibiting non-collapsed Rung 4 active
   feedback and satisfying **Normative Postulate `N`** at Rung 8 (the non-fungible
   bearer floor forbidding the sacrifice of an individual claimant for aggregate
   gain).
2. **Part 2 (`P2`, `SatisfiesCrossScaleCoherence`) synced to the live Bridge Census:**
   Requires a candidate universe to hypothesize a cross-scale Rubenstein bridge
   within tolerance `[0, 1/2]`. Separately, `currentEmpiricalBridgeCensusCertified`
   links live to `TypedBridgeConstitution.phase2CertifiedEmpiricalCount = 1`
   (`BRG.EMP.01` retrospective external-cohort benchmark on UCI Heart Disease,
   `n = 617`).
3. **Part 3 (`P3`, `SatisfiesCommonRootPurpose`), Metaphysical Root Postulate `R`,
   and Explicit Coupling Postulate `C` (`PostulateC_CommonRootCoupling`):**
   - **Common-Root Postulate `R` (`FourAnchorRoots.isCommonRoot`):** Requires all
     four classical anchors (`existence`, `intelligibility`, `goodness`, `telos`)
     to point strictly to `.unifiedRoot` (blocking four copies of `.existenceOnly`
     from passing). Cross-death bearer redress is kept distinct as a separate
     promissory extension rather than smuggled into `R` alone.
   - **Coupling Postulate `C` (`PostulateC_CommonRootCoupling`):** Explicitly
     asserts that cross-domain observables follow `coupledJointDist` (zero
     mismatch mass `(true, false)` and `2:1` gain on `(true, true)`, while keeping
     single-domain marginals identical at `1/2, 1/2`).
4. **Exact Separations, Independence Countermodels, and Open Subjecthood:**
   - **Exact 3-way root partition (`root_trichotomy`):** Every anchor assignment
     is strictly one of `isNoRoot`, `isCommonRoot`, or `isPluralOrPartialRoot`.
   - **Independence & Representation Conservativity (`commonRootPurpose_independent_of_physics_and_typed_rungs`,
     `commonRootPurpose_conservative_over_physics`):** Both `noRootNaturalistModel`
     and `pluralRootModel` satisfy `P1 ∧ P2` on the exact same physical base
     and single-domain marginals (`1/2, 1/2`) while refuting `P3`.
   - **Root-vs-Coupling Separation (`root_and_coupling_postulate_separated`):**
     Exhibits two countermodels (`noRootCoupledModel` and `commonRootUncoupledModel`)
     proving that a bare metaphysical root label does NOT automatically entail
     observable cross-domain coupling, and an observable coupled forecast does NOT
     deductively force a common root. Observable separation happens transparently
     through `PostulateC_CommonRootCoupling`, never by relabeling.
   - **Open Foundational Subjecthood (`epistemicSubjectVerdict`):** Two admissible
     common-root models (`impersonalLaw` vs. `personalSubject`) sharing the exact
     same physical base keep foundational subjecthood `.openUnsettled`.

## Scope

This file models the Axiom of Purpose as an explicit predicate on universe
structures rather than a global Lean `axiom`, showing which commitments are
logically independent and requiring `PostulateC_CommonRootCoupling` whenever
cross-domain observable coupling is claimed.
-/

namespace DDF.Reality.AxiomOfPurposeModelTheory

open DDF.Reality.CanonicalPurposeTower
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.SilhouetteIdentifiability
open scoped BigOperators

/-! ## 1. Root Kinds, Clean 3-Way Trichotomy, and Substantive Model Carrier -/

/-- Classification of the metaphysical ground assigned to each of the four
classical anchors (existence, intelligibility, goodness, telos). Distinguishing
domain-specific partial roots from `.unifiedRoot` prevents collapsing a single
domain (such as bare existence) into a false common root. -/
inductive RootKind where
  /-- No metaphysical ground assigned to this anchor (brute / ungrounded). -/
  | none
  /-- Ground covering existence alone, without intelligibility, goodness, or telos. -/
  | existenceOnly
  /-- Ground covering intelligibility/lawfulness alone. -/
  | intelligibilityOnly
  /-- Ground covering moral goodness alone. -/
  | goodnessOnly
  /-- Ground covering ultimate end/telos alone. -/
  | telosOnly
  /-- Single unified ground jointly rooting existence, intelligibility, goodness, and telos. -/
  | unifiedRoot
  deriving DecidableEq, Repr, Inhabited

/-- Assigns a `RootKind` to each of the four classical philosophical anchors of a
candidate universe model. -/
structure FourAnchorRoots where
  /-- Grounding status of why anything exists at all. -/
  existenceRoot : RootKind
  /-- Grounding status of why reality obeys intelligible mathematical order. -/
  intelligibilityRoot : RootKind
  /-- Grounding status of objective moral goodness and non-fungible standing. -/
  goodnessRoot : RootKind
  /-- Grounding status of whole-history ultimate end or completion. -/
  telosRoot : RootKind
  deriving DecidableEq, Repr, Inhabited

/-- Strict common-root predicate (Postulate `R`): all four anchors must point
specifically to `.unifiedRoot`. Requiring `.unifiedRoot` explicitly blocks the
trivial loophole where four copies of `.existenceOnly` are equal to one another
without genuinely unifying all four domains. -/
def FourAnchorRoots.isCommonRoot (r : FourAnchorRoots) : Prop :=
  r.existenceRoot = .unifiedRoot ∧
  r.intelligibilityRoot = .unifiedRoot ∧
  r.goodnessRoot = .unifiedRoot ∧
  r.telosRoot = .unifiedRoot

/-- Strict no-root predicate: every anchor is `.none` (purely ungrounded model). -/
def FourAnchorRoots.isNoRoot (r : FourAnchorRoots) : Prop :=
  r.existenceRoot = .none ∧
  r.intelligibilityRoot = .none ∧
  r.goodnessRoot = .none ∧
  r.telosRoot = .none

/-- Complete plural/partial-root predicate: covers every assignment that is
neither all-`.none` nor all-`.unifiedRoot` (including split or mixed roots). -/
def FourAnchorRoots.isPluralOrPartialRoot (r : FourAnchorRoots) : Prop :=
  ¬ r.isNoRoot ∧ ¬ r.isCommonRoot

/-- **Exact Three-Way Root Trichotomy.**
Plain English: Every possible `FourAnchorRoots` configuration falls into
EXACTLY ONE of three mutually exclusive buckets: no-root, common-root, or
plural/partial-root, with zero overlap and zero unclassified gaps. -/
theorem root_trichotomy (r : FourAnchorRoots) :
    (r.isNoRoot ∧ ¬ r.isCommonRoot ∧ ¬ r.isPluralOrPartialRoot) ∨
    (r.isCommonRoot ∧ ¬ r.isNoRoot ∧ ¬ r.isPluralOrPartialRoot) ∨
    (r.isPluralOrPartialRoot ∧ ¬ r.isNoRoot ∧ ¬ r.isCommonRoot) := by
  by_cases hN : r.isNoRoot
  · left
    refine ⟨hN, ?_, fun hP => hP.1 hN⟩
    intro hC
    have h1 : r.existenceRoot = .none := hN.1
    have h2 : r.existenceRoot = .unifiedRoot := hC.1
    exact RootKind.noConfusion (h1.symm.trans h2)
  · by_cases hC : r.isCommonRoot
    · right; left
      exact ⟨hC, hN, fun hP => hP.2 hC⟩
    · right; right
      exact ⟨⟨hN, hC⟩, hN, hC⟩

/-- **Boundary Sanity Checks for Root Classification.**
Plain English: Confirms two edge cases so the definitions cannot silently weaken:
1. Assigning `.existenceOnly` to all four slots does NOT count as `isCommonRoot`.
2. Mixing `.unifiedRoot` in two slots with `.goodnessOnly` and `.telosOnly` in
   the other two is classified strictly as `isPluralOrPartialRoot`. -/
theorem root_classification_regression_tests :
    ¬ (FourAnchorRoots.mk .existenceOnly .existenceOnly .existenceOnly .existenceOnly).isCommonRoot ∧
    (FourAnchorRoots.mk .unifiedRoot .unifiedRoot .goodnessOnly .telosOnly).isPluralOrPartialRoot := by
  refine ⟨fun h => RootKind.noConfusion h.1, ⟨fun h => RootKind.noConfusion h.1, fun h => RootKind.noConfusion h.2.2.1⟩⟩

/-- Purely physical base model carrying state dynamics `step`, observation map
`obs`, and a normalized positive-support probability distribution `physDist`
over physical observations `Obs`. -/
structure PhysicalBase (State Obs : Type) [Fintype Obs] [DecidableEq Obs] where
  /-- Deterministic one-step physical transition function. -/
  step : State → State
  /-- Physical observation readout from state to outcome. -/
  obs : State → Obs
  /-- Normalized finite probability distribution over observable physical outcomes. -/
  physDist : FinDist Obs
  /-- Strict positivity of every physical outcome probability (safe likelihood ratios). -/
  physProb_pos : ∀ o, 0 < physDist.prob o

/-- Live Boolean indicator synced directly to the audited bridge census in
`TypedBridgeConstitution`: currently `true` because `phase2CertifiedEmpiricalCount = 1`
(`BRG.EMP.01` evaluated on the external UCI Heart Disease cohort, `n = 617`;
mechanism-level cohort evaluation with `predictiveRatio = none`). -/
def currentEmpiricalBridgeCensusCertified : Bool :=
  decide (0 < phase2CertifiedEmpiricalCount)

/-- Certifies that the live empirical bridge census flag evaluates to `true`
because `BRG.EMP.01` is certified (mechanism-level evaluation). -/
theorem currentEmpiricalBridgeCensusCertified_eq_true :
    currentEmpiricalBridgeCensusCertified = true := by
  simp [currentEmpiricalBridgeCensusCertified, phase2CertifiedEmpiricalCount_eq_one]

/-- Complete candidate universe model used to test consistency, independence,
conservativity, and cross-domain coupling. Combines a purely physical base, a
concrete `StratifiedHistory`, a hypothesized Rubenstein bridge tolerance, a
normalized cross-domain joint observable forecast, the four metaphysical anchor
roots, and the foundational subject status. -/
structure PurposeUniverseModel (State Obs : Type) [Fintype Obs] [DecidableEq Obs] where
  /-- Underlying purely physical dynamics and probability distribution. -/
  base : PhysicalBase State Obs
  /-- Realized multi-rung history on the shared `StratifiedHistory` carrier. -/
  history : StratifiedHistory
  /-- Hypothesized Rubenstein L1 error tolerance for cross-scale bridging. -/
  hypothesizedBridgeEps : Rat
  /-- Whether the universe model posits a cross-scale causal bridge at all. -/
  hypothesizesCrossScaleBridge : Bool
  /-- Testable joint probability forecast over two binary cross-domain observables. -/
  jointDomainForecast : FinDist (Bool × Bool)
  /-- Metaphysical anchor assignments across existence, intelligibility, goodness, and telos. -/
  roots : FourAnchorRoots
  /-- Foundational subjecthood status (`openUnsettled`, `impersonalLaw`, or `personalSubject`). -/
  rootSubject : RootSubjectStatus

/-- Convenience projection extracting the physical transition step of universe `U`. -/
def PurposeUniverseModel.step {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : S → S := U.base.step

/-- Convenience projection extracting the physical observation readout of universe `U`. -/
def PurposeUniverseModel.obs {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : S → O := U.base.obs

/-- Convenience projection extracting the physical outcome probability `physDist.prob o`. -/
def PurposeUniverseModel.physProb {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) (o : O) : Rat := U.base.physDist.prob o

/-- **Part 1 (`P1`, Substantive Typed Description + Normative Postulate `N`).**
Plain English: Holds when the universe's realized history exhibits genuine Rung 4
active regulatory feedback (`activeFeedback = true`) AND satisfies the Rung 8
additive bearer floor (`admissible true`, i.e., Normative Postulate `N` protecting
each individual claimant from sacrifice for aggregate gains). -/
def SatisfiesTypedDescription {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.history.activeFeedback = true ∧ U.history.forgetToRung8.admissible true

/-- **Part 2 (`P2`, Hypothesized Cross-Scale Coherence).**
Plain English: Holds when a candidate universe model posits a cross-scale bridge
with Rubenstein L1 error inside the admissible band `[0, 1/2]`.
Boundary: This is a model-level predicate about what a candidate universe
hypothesizes; live empirical census status is tracked separately by
`currentEmpiricalBridgeCensusCertified` (`true` for mechanism-only `BRG.EMP.01`,
with `0` unblinded worldview pre-registered forecasts). -/
def SatisfiesCrossScaleCoherence {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.hypothesizesCrossScaleBridge = true ∧
  0 ≤ U.hypothesizedBridgeEps ∧
  U.hypothesizedBridgeEps ≤ maxAdmissibleRubensteinTol

/-- **Explicit Coupling Postulate `C` (`PostulateC_CommonRootCoupling`).**
Plain English: Named transparently alongside Normative Postulate `N` (non-fungible
bearer floor) and Common-Root Postulate `R` (all four anchors unified at
`.unifiedRoot`), this postulate explicitly asserts that cross-domain observables
follow `coupledJointDist` (predicting zero mismatch `(true, false)` and `2:1`
elevated match `(true, true)` while keeping single-domain marginals equal to
`1/2, 1/2`). Separating `C` from bare `R` guarantees that nobody mistakes a
stipulated testable coupling rule for a purely deductive consequence of a
metaphysical label. -/
def PostulateC_CommonRootCoupling {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.jointDomainForecast = coupledJointDist

/-- **Part 3 (`P3`, Common-Root Axiom of Purpose = `R ∧ C`).**
Plain English: Holds when a universe BOTH unifies all four classical anchors at
`.unifiedRoot` (Postulate `R`) AND explicitly adopts `PostulateC_CommonRootCoupling`
(Postulate `C`). -/
def SatisfiesCommonRootPurpose {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.roots.isCommonRoot ∧ PostulateC_CommonRootCoupling U

/-- Predicate selecting purely ungrounded (no-root) candidate universe models. -/
def IsNoRootModel {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.roots.isNoRoot

/-- Predicate selecting plural or partial-root candidate universe models. -/
def IsPluralRootModel {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.roots.isPluralOrPartialRoot

/-- Mutual exclusion: no model satisfying `P3` (`SatisfiesCommonRootPurpose`) can
simultaneously be a no-root model. -/
theorem commonRoot_excludes_noRoot {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) (hCR : SatisfiesCommonRootPurpose U) :
    ¬ IsNoRootModel U := by
  intro hNR
  exact RootKind.noConfusion (hCR.1.1.symm.trans hNR.1)

/-- Mutual exclusion: no model satisfying `P3` (`SatisfiesCommonRootPurpose`) can
simultaneously be a plural or partial-root model. -/
theorem commonRoot_excludes_pluralRoot {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) (hCR : SatisfiesCommonRootPurpose U) :
    ¬ IsPluralRootModel U :=
  fun hPR => hPR.2 hCR.1

/-! ## 2. Concrete Finite Models, Consistency, Independence & Observable Coupling -/

/-- Shared toy physical base with identity dynamics and fair `1/2, 1/2`
observations, reused identically across all five comparison models below so
every separation theorem holds on the EXACT same physical laws. -/
def canonicalPhysicalBase : PhysicalBase Bool Bool where
  step := id
  obs := id
  physDist :=
    { prob := fun _ => 1 / 2
      nonneg := fun _ => by norm_num
      sum_one := by simp }
  physProb_pos _ := by norm_num

/-- Concrete coherent `StratifiedHistory` (active feedback `true`, claimant
welfare `1 ≥ 0`, aggregate welfare `10 ≥ 0`, zero unrepaired bearers)
parameterized by `subj : RootSubjectStatus`. -/
def canonicalCoherentHistory (subj : RootSubjectStatus) : StratifiedHistory where
  physicalRestState := 0
  activeFeedback := true
  developmentalEndpoint := true
  feltValence := .neutral
  claimantWelfare := 1
  aggregateWelfare := 10
  unrepairedBearers := 0
  rootSubject := subj

/-- Helper constructor building a candidate universe on `canonicalPhysicalBase`
and `canonicalCoherentHistory` while varying only the anchor roots, joint
cross-domain forecast, and foundational subject status. -/
def mkSharedModel (roots : FourAnchorRoots) (jointDist : FinDist (Bool × Bool))
    (subj : RootSubjectStatus) : PurposeUniverseModel Bool Bool where
  base := canonicalPhysicalBase
  history := canonicalCoherentHistory subj
  hypothesizedBridgeEps := 0
  hypothesizesCrossScaleBridge := true
  jointDomainForecast := jointDist
  roots := roots
  rootSubject := subj

/-- Witness model: common-root + coupled cross-domain forecast + personal subject. -/
def commonRootPersonalModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.unifiedRoot, .unifiedRoot, .unifiedRoot, .unifiedRoot⟩ coupledJointDist .personalSubject

/-- Witness model: common-root + coupled cross-domain forecast + impersonal law. -/
def commonRootImpersonalModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.unifiedRoot, .unifiedRoot, .unifiedRoot, .unifiedRoot⟩ coupledJointDist .impersonalLaw

/-- Witness model: common-root + coupled cross-domain forecast + open/unsettled subjecthood. -/
def commonRootOpenSubjectModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.unifiedRoot, .unifiedRoot, .unifiedRoot, .unifiedRoot⟩ coupledJointDist .openUnsettled

/-- Countermodel 1 for independence: ungrounded naturalist model (`roots = all .none`,
independent joint forecast) on the exact same physical base and coherent history. -/
def noRootNaturalistModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.none, .none, .none, .none⟩ independentJointDist .impersonalLaw

/-- Countermodel 2 for independence: split plural-root model (each anchor has a
separate domain-specific root, independent joint forecast) on the exact same
physical base and coherent history. -/
def pluralRootModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.existenceOnly, .intelligibilityOnly, .goodnessOnly, .telosOnly⟩ independentJointDist .openUnsettled

/-- Helper lemma: `canonicalCoherentHistory` satisfies the Rung 8 bearer floor (`N`). -/
private theorem canonicalCoherentHistory_admissible (subj : RootSubjectStatus) :
    (canonicalCoherentHistory subj).forgetToRung8.admissible true := by
  simp [canonicalCoherentHistory, StratifiedHistory.forgetToRung8, MoralObligationScenario.admissible]

/-- Helper lemma: exact zero tolerance lies within `maxAdmissibleRubensteinTol` (`1/2`). -/
private theorem zero_le_maxRubenstein : (0 : Rat) ≤ maxAdmissibleRubensteinTol := by
  unfold maxAdmissibleRubensteinTol; norm_num

/-- **Relative Consistency Theorem Across All Three Subjecthood Settings.**
Plain English: Like proving ZFC is consistent by constructing concrete models,
this theorem exhibits explicit finite universes satisfying `P1 ∧ P2 ∧ P3` under
`.personalSubject`, `.impersonalLaw`, and `.openUnsettled`.
Boundary: Proves logical consistency (no hidden contradiction inside `P1 ∧ P2 ∧ P3`),
NOT that any of these models is empirically proved true. -/
theorem commonRootPurpose_consistent_across_rootSubjects :
    (SatisfiesTypedDescription commonRootPersonalModel ∧
     SatisfiesCrossScaleCoherence commonRootPersonalModel ∧
     SatisfiesCommonRootPurpose commonRootPersonalModel) ∧
    (SatisfiesTypedDescription commonRootImpersonalModel ∧
     SatisfiesCrossScaleCoherence commonRootImpersonalModel ∧
     SatisfiesCommonRootPurpose commonRootImpersonalModel) ∧
    (SatisfiesTypedDescription commonRootOpenSubjectModel ∧
     SatisfiesCrossScaleCoherence commonRootOpenSubjectModel ∧
     SatisfiesCommonRootPurpose commonRootOpenSubjectModel) := by
  refine ⟨⟨⟨rfl, canonicalCoherentHistory_admissible .personalSubject⟩,
           ⟨rfl, le_rfl, zero_le_maxRubenstein⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩,
          ⟨⟨rfl, canonicalCoherentHistory_admissible .impersonalLaw⟩,
           ⟨rfl, le_rfl, zero_le_maxRubenstein⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩,
          ⟨⟨rfl, canonicalCoherentHistory_admissible .openUnsettled⟩,
           ⟨rfl, le_rfl, zero_le_maxRubenstein⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩⟩

/-- **Strict Independence Theorem (Physics & Typed Rungs Do Not Force `P3`).**
Plain English: Both `noRootNaturalistModel` and `pluralRootModel` satisfy all of
`P1` (active feedback + Normative Postulate `N`) and `P2` (cross-scale coherence)
while strictly refuting `P3` (`SatisfiesCommonRootPurpose`), even though they
share the EXACT same physical trajectories, the EXACT same physical probabilities
(`BF = 1`), and the EXACT same single-domain marginal probabilities (`1/2, 1/2`)
as `commonRootPersonalModel`.
Boundary: Establishes that `P3` is genuinely independent of single-domain
physics and typed biological/moral structure; it cannot be smuggled in as a
deductive consequence of lower rungs. -/
theorem commonRootPurpose_independent_of_physics_and_typed_rungs :
    (SatisfiesTypedDescription noRootNaturalistModel ∧
     SatisfiesCrossScaleCoherence noRootNaturalistModel ∧
     IsNoRootModel noRootNaturalistModel ∧
     ¬ SatisfiesCommonRootPurpose noRootNaturalistModel) ∧
    (SatisfiesTypedDescription pluralRootModel ∧
     SatisfiesCrossScaleCoherence pluralRootModel ∧
     IsPluralRootModel pluralRootModel ∧
     ¬ SatisfiesCommonRootPurpose pluralRootModel) ∧
    (∀ n s, noRootNaturalistModel.step^[n] s = commonRootPersonalModel.step^[n] s) ∧
    (∀ o, commonRootPersonalModel.physProb o / noRootNaturalistModel.physProb o = 1) ∧
    (∀ x : Bool,
      (∑ y : Bool, commonRootPersonalModel.jointDomainForecast.prob (x, y)) =
      (∑ y : Bool, noRootNaturalistModel.jointDomainForecast.prob (x, y))) := by
  refine ⟨⟨⟨rfl, canonicalCoherentHistory_admissible .impersonalLaw⟩,
           ⟨rfl, le_rfl, zero_le_maxRubenstein⟩,
           ⟨rfl, rfl, rfl, rfl⟩, fun h => RootKind.noConfusion h.1.1⟩,
          ⟨⟨rfl, canonicalCoherentHistory_admissible .openUnsettled⟩,
           ⟨rfl, le_rfl, zero_le_maxRubenstein⟩,
           ⟨fun h => RootKind.noConfusion h.1, fun h => RootKind.noConfusion h.1⟩,
           fun h => RootKind.noConfusion h.1.1⟩,
          fun _ _ => rfl,
          fun o => by simp [PurposeUniverseModel.physProb, commonRootPersonalModel,
                            noRootNaturalistModel, mkSharedModel, canonicalPhysicalBase],
          cross_domain_joint_coupling_fixture.1⟩

/-! ## 3. Conservative Over Single-Domain Physics, Observable Coupling Across Domains -/

/-- Canonical expansion wrapping ANY arbitrary `PhysicalBase B` inside a
universe model satisfying `P1 ∧ P2 ∧ P3` without modifying a single detail of `B`. -/
def PhysicalBase.expandWithCommonRoot {S O : Type} [Fintype O] [DecidableEq O]
    (B : PhysicalBase S O) (subj : RootSubjectStatus) : PurposeUniverseModel S O where
  base := B
  history := canonicalCoherentHistory subj
  hypothesizedBridgeEps := 0
  hypothesizesCrossScaleBridge := true
  jointDomainForecast := coupledJointDist
  roots := ⟨.unifiedRoot, .unifiedRoot, .unifiedRoot, .unifiedRoot⟩
  rootSubject := subj

/-- **Lower-Physics Conservativity Theorem.**
Plain English: Suppose you prove some purely physical property `Φ B` by assuming
all of `P1 ∧ P2 ∧ P3`. Then `Φ B` already held for `B` without those assumptions!
In short, adding the Axiom of Purpose never alters or distorts purely physical
theorems.
Boundary: Applies strictly to properties `Φ` referencing only `U.base`
(single-domain physics), NOT to cross-domain joint observables. -/
theorem commonRootPurpose_conservative_over_physics {S O : Type} [Fintype O] [DecidableEq O]
    (Φ : PhysicalBase S O → Prop) (B : PhysicalBase S O)
    (hExpanded : ∀ (U : PurposeUniverseModel S O),
      U.base = B →
      SatisfiesTypedDescription U → SatisfiesCrossScaleCoherence U →
      SatisfiesCommonRootPurpose U →
      Φ U.base) :
    Φ B := by
  let U := B.expandWithCommonRoot .openUnsettled
  have hP1 : SatisfiesTypedDescription U := ⟨rfl, canonicalCoherentHistory_admissible .openUnsettled⟩
  have hP2 : SatisfiesCrossScaleCoherence U := ⟨rfl, le_rfl, zero_le_maxRubenstein⟩
  have hP3 : SatisfiesCommonRootPurpose U := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  exact hExpanded U rfl hP1 hP2 hP3

/-- **Observable Cross-Domain Coupling Sentence.**
Plain English: A purely observational predicate that reads ONLY the universe's
testable joint probability forecast `U.jointDomainForecast` (never inspecting
the metaphysical `roots` tag!). It holds when cross-domain mismatch `(true, false)`
has probability `0` and joint match `(true, true)` has probability `1/2` (giving
a `2:1` likelihood lift over an independent `1/4` baseline while paying real
falsification risk on `(true, false)`). -/
def ObservableCrossDomainCoupling {S O : Type} [Fintype O] [DecidableEq O]
    (U : PurposeUniverseModel S O) : Prop :=
  U.jointDomainForecast.prob (true, false) = 0 ∧
  U.jointDomainForecast.prob (true, true) = 1 / 2

/-- **Observable Cross-Domain Non-Conservativity Theorem.**
Plain English: While `P3` is conservative over single-domain physics (`BF = 1`),
it is NOT empty on joint cross-domain observables because `P3` includes
`PostulateC_CommonRootCoupling`:
1. Every `P3` model entails `ObservableCrossDomainCoupling`.
2. Both `noRootNaturalistModel` and `pluralRootModel` (which satisfy `P1 ∧ P2`
   with identical physics and single-domain marginals) strictly refute
   `ObservableCrossDomainCoupling` because their independent product puts mass
   `1/4 ≠ 0` on `(true, false)`.
Boundary: The next theorem (`root_and_coupling_postulate_separated`) proves
this testable separation comes specifically from `PostulateC_CommonRootCoupling`,
not from the bare `roots` label alone. -/
theorem commonRootPurpose_nonconservative_on_coupled_observables :
    (∀ {S O : Type} [Fintype O] [DecidableEq O] (U : PurposeUniverseModel S O),
      SatisfiesCommonRootPurpose U → ObservableCrossDomainCoupling U) ∧
    ¬ ObservableCrossDomainCoupling noRootNaturalistModel ∧
    ¬ ObservableCrossDomainCoupling pluralRootModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro S O _ _ U hCR
    rw [ObservableCrossDomainCoupling, hCR.2]
    exact ⟨by simp [coupledJointDist], by simp [coupledJointDist]⟩
  · intro h
    have hBad : independentJointDist.prob (true, false) = 0 := h.1
    simp [independentJointDist] at hBad
  · intro h
    have hBad : independentJointDist.prob (true, false) = 0 := h.1
    simp [independentJointDist] at hBad

/-- Independence Countermodel A: a no-root model (`roots = all .none`) paired
with `coupledJointDist`. Proves that observable cross-domain coupling can hold
without a common metaphysical root `R`. -/
def noRootCoupledModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.none, .none, .none, .none⟩ coupledJointDist .impersonalLaw

/-- Independence Countermodel B: a common-root model (`roots = all .unifiedRoot`)
paired with `independentJointDist`. Proves that adopting a bare common-root tag
`R` without `PostulateC_CommonRootCoupling` produces NO cross-domain coupling! -/
def commonRootUncoupledModel : PurposeUniverseModel Bool Bool :=
  mkSharedModel ⟨.unifiedRoot, .unifiedRoot, .unifiedRoot, .unifiedRoot⟩ independentJointDist .openUnsettled

/-- **Explicit Root-vs-Coupling Separation Theorem (`R` vs. `C`).**
Plain English: Prevents a subtle philosophical sleight-of-hand where someone
claims a bare metaphysical label ("there is a common root `R`") automatically
yields empirical predictions. This theorem proves all three boundaries cleanly:
1. `SatisfiesCommonRootPurpose U` is explicitly the conjunction of `R`
   (`U.roots.isCommonRoot`) and `C` (`PostulateC_CommonRootCoupling U`).
2. `noRootCoupledModel` has NO root (`IsNoRootModel`) yet satisfies
   `ObservableCrossDomainCoupling`, so observing coupling does not deductively
   prove `R`.
3. `commonRootUncoupledModel` has a common root (`R`) yet FAILS both
   `PostulateC_CommonRootCoupling` and `ObservableCrossDomainCoupling`, so `R`
   alone does not deductively entail coupling.
Boundary: Guarantees complete honesty about which postulate (`C`, not bare `R`)
generates testable cross-domain likelihood differences. -/
theorem root_and_coupling_postulate_separated :
    (∀ {S O : Type} [Fintype O] [DecidableEq O] (U : PurposeUniverseModel S O),
      SatisfiesCommonRootPurpose U ↔ U.roots.isCommonRoot ∧ PostulateC_CommonRootCoupling U) ∧
    (IsNoRootModel noRootCoupledModel ∧ ObservableCrossDomainCoupling noRootCoupledModel) ∧
    (commonRootUncoupledModel.roots.isCommonRoot ∧
     ¬ PostulateC_CommonRootCoupling commonRootUncoupledModel ∧
     ¬ ObservableCrossDomainCoupling commonRootUncoupledModel) := by
  refine ⟨fun _ => Iff.rfl, ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [noRootCoupledModel, mkSharedModel, coupledJointDist], by simp [noRootCoupledModel, mkSharedModel, coupledJointDist]⟩⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · intro hC
    have hEq := congrArg (fun d => d.prob (true, false)) hC
    simp [commonRootUncoupledModel, mkSharedModel, independentJointDist, coupledJointDist] at hEq
  · intro hObs
    have hBad : independentJointDist.prob (true, false) = 0 := hObs.1
    simp [independentJointDist] at hBad

/-- Epistemic subjecthood aggregation rule: when two admissible models agree on
`rootSubject`, report that shared status; when they disagree (such as an
impersonal-law model and a personal-subject model sharing identical physics),
honestly report `.openUnsettled`. -/
def epistemicSubjectVerdict {S O : Type} [Fintype O] [DecidableEq O]
    (m₁ m₂ : PurposeUniverseModel S O) : RootSubjectStatus :=
  if m₁.rootSubject == m₂.rootSubject then m₁.rootSubject else .openUnsettled

/-- **Neutral Alignment of Existence and Intelligibility Under Open Subjecthood.**
Plain English: Aligning existence and intelligibility at a common root works
identically across open, impersonal, and personal models on the exact same
physical base, so physical lawfulness leaves `epistemicSubjectVerdict` strictly
`.openUnsettled`.
Boundary: Blocks jumping from cosmic intelligibility directly to personal
subjecthood without additional distinguishing channels. -/
theorem logos_rule_settling_aligns_existence_and_intelligibility_neutrally :
    commonRootOpenSubjectModel.roots.existenceRoot = commonRootOpenSubjectModel.roots.intelligibilityRoot ∧
    commonRootImpersonalModel.roots.existenceRoot = commonRootImpersonalModel.roots.intelligibilityRoot ∧
    commonRootPersonalModel.roots.existenceRoot = commonRootPersonalModel.roots.intelligibilityRoot ∧
    commonRootImpersonalModel.base = commonRootPersonalModel.base ∧
    epistemicSubjectVerdict commonRootImpersonalModel commonRootPersonalModel = .openUnsettled := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- Master verification theorem certifying every guarantee of `K.ONT.024`:
three-way root trichotomy and regression checks, live empirical census flag
(`true` via mechanism-only `BRG.EMP.01`), relative consistency across all three
subjecthood settings, strict independence of `P3` from physics and typed rungs
(`BF = 1` on physics and single-domain marginals), observable cross-domain
coupling separation, explicit separation of `R` from `PostulateC_CommonRootCoupling`
via both countermodels, and open epistemic subjecthood verdict. -/
theorem axiomOfPurposeModelTheory_master_verified :
    (¬ (FourAnchorRoots.mk .existenceOnly .existenceOnly .existenceOnly .existenceOnly).isCommonRoot ∧
     (FourAnchorRoots.mk .unifiedRoot .unifiedRoot .goodnessOnly .telosOnly).isPluralOrPartialRoot) ∧
    currentEmpiricalBridgeCensusCertified = true ∧
    (SatisfiesCommonRootPurpose commonRootPersonalModel ∧
     SatisfiesCommonRootPurpose commonRootImpersonalModel ∧
     SatisfiesCommonRootPurpose commonRootOpenSubjectModel) ∧
    (¬ SatisfiesCommonRootPurpose noRootNaturalistModel ∧
     ¬ SatisfiesCommonRootPurpose pluralRootModel) ∧
    (∀ o, commonRootPersonalModel.physProb o / noRootNaturalistModel.physProb o = 1) ∧
    (∀ x : Bool,
      (∑ y : Bool, commonRootPersonalModel.jointDomainForecast.prob (x, y)) =
      (∑ y : Bool, noRootNaturalistModel.jointDomainForecast.prob (x, y))) ∧
    (ObservableCrossDomainCoupling commonRootPersonalModel ∧
     ¬ ObservableCrossDomainCoupling noRootNaturalistModel ∧
     ¬ ObservableCrossDomainCoupling pluralRootModel) ∧
    (IsNoRootModel noRootCoupledModel ∧ ObservableCrossDomainCoupling noRootCoupledModel ∧
     commonRootUncoupledModel.roots.isCommonRoot ∧ ¬ PostulateC_CommonRootCoupling commonRootUncoupledModel) ∧
    epistemicSubjectVerdict commonRootImpersonalModel commonRootPersonalModel = .openUnsettled :=
  ⟨root_classification_regression_tests,
   currentEmpiricalBridgeCensusCertified_eq_true,
   ⟨commonRootPurpose_consistent_across_rootSubjects.1.2.2,
    commonRootPurpose_consistent_across_rootSubjects.2.1.2.2,
    commonRootPurpose_consistent_across_rootSubjects.2.2.2.2⟩,
   ⟨commonRootPurpose_independent_of_physics_and_typed_rungs.1.2.2.2,
    commonRootPurpose_independent_of_physics_and_typed_rungs.2.1.2.2.2⟩,
   commonRootPurpose_independent_of_physics_and_typed_rungs.2.2.2.1,
   commonRootPurpose_independent_of_physics_and_typed_rungs.2.2.2.2,
   ⟨commonRootPurpose_nonconservative_on_coupled_observables.1 commonRootPersonalModel
      commonRootPurpose_consistent_across_rootSubjects.1.2.2,
    commonRootPurpose_nonconservative_on_coupled_observables.2.1,
    commonRootPurpose_nonconservative_on_coupled_observables.2.2⟩,
   ⟨root_and_coupling_postulate_separated.2.1.1,
    root_and_coupling_postulate_separated.2.1.2,
    root_and_coupling_postulate_separated.2.2.1,
    root_and_coupling_postulate_separated.2.2.2.1⟩,
   logos_rule_settling_aligns_existence_and_intelligibility_neutrally.2.2.2.2⟩

end DDF.Reality.AxiomOfPurposeModelTheory
