import DDF.Reality.SilhouetteIdentifiability
import DDF.FrontierDiscovery.PersonalFidelityVsImpersonalAggregation
import Mathlib.Tactic

/-!
# Feasibility of order hypotheses

The sieve asks for a single policy consistent with all observations in a query.
Empirical, causal, normative and common-root requirements enter separately.
The aggregate obstruction concerns a bearer-indexed claim measured through an
anonymous statistic. Numerical sensitivity is conditional on supplied ratios.
-/

namespace DDF.Reality.InverseDivinitySolver

open DDF.Reality.CanonicalPurposeTower
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.SilhouetteIdentifiability
open DDF.FrontierDiscovery.PersonalFidelityVsImpersonalAggregation
open scoped BigOperators

/-! ## 1. Neutral Order Hypotheses, Native Realizations & Shared Nuisance -/

/-- The 8 rival candidate hypotheses about ultimate cosmic order evaluated by
the inverse solver, spanning ungrounded naturalisms, impersonal cosmic orders,
and personal-theist families. -/
inductive SourceModel where
  /-- Brute physical naturalism with no metaphysical common root. -/
  | noSourceNaturalism
  /-- Emergent naturalism with higher-scale structure but no common metaphysical root. -/
  | emergentNaturalism
  /-- Impersonal value-maximizing order optimizing aggregate totals without non-fungible individual standing. -/
  | impersonalAggregateAxiarchy
  /-- Impersonal common-root order honoring genuine secondary causality and non-fungible bearer standing. -/
  | impersonalBearerOrder
  /-- Personal God directly causing every physical transition, eliminating genuine secondary creature causality. -/
  | strictOccasionalism
  /-- Personal God whose bare decree overrides non-fungible bearer standing. -/
  | divineCommandVoluntarism
  /-- Interventionist order precluding the observed suffering across its policies. -/
  | constantInterventionTheism
  /-- Personal Logos sustaining stable secondary laws, non-coercive disclosure, and non-fungible bearer standing. -/
  | personalLogosConstrainedCorner
  deriving DecidableEq, Repr, Inhabited

/-- Neutral top-level alias recommended for symmetric worldview comparisons. -/
abbrev OrderHypothesis := SourceModel

/-- Exhaustive ordered catalog of all 8 candidate order hypotheses. -/
def allSourceModels : List SourceModel :=
  [ .noSourceNaturalism
  , .emergentNaturalism
  , .impersonalAggregateAxiarchy
  , .impersonalBearerOrder
  , .strictOccasionalism
  , .divineCommandVoluntarism
  , .constantInterventionTheism
  , .personalLogosConstrainedCorner
  ]

/-- Verifies the solver evaluates exactly 8 candidate models. -/
theorem allSourceModels_length : allSourceModels.length = 8 := by decide

/-- Completeness check: every `SourceModel` constructor is included in `allSourceModels`. -/
theorem mem_allSourceModels (m : SourceModel) : m ∈ allSourceModels := by
  cases m <;> decide

/-- The 6 concrete reality constraints tested by the solver, cleanly tagged into
four epistemic groups: Empirical (`E`), Structural (`S`), Normative (`N`), and
Common-Root Purpose (`R`). -/
inductive RealityConstraint where
  /-- `E`: The world obeys stable, repeatable secondary physical regularities. -/
  | e_lawfulSecondaryRegularity
  /-- `E`: Deep-time predation and uncompensated innocent suffering actually occur. -/
  | e_observedInnocentAndDeepTimeSuffering
  /-- `E`: Persistent non-resistant nonbelief actually occurs. -/
  | e_persistentNonbelief
  /-- `S`: Creatures possess genuine secondary causal efficacy (not merely puppets). -/
  | s_genuineSecondaryCausality
  /-- `N`: Individual conscious bearers hold non-fungible moral standing (Postulate `N`). -/
  | n_nonFungibleBearerStanding
  /-- `R`: Existence, intelligibility, goodness, and telos share a common root (Postulate `R`). -/
  | r_commonRootPurpose
  deriving DecidableEq, Repr, Inhabited

/-- The four constraint tiers so readers can see at a glance which eliminations
come from raw observation (`E`) vs. explicit philosophical postulates (`S`, `N`, `R`). -/
inductive ConstraintGroup where
  /-- Directly observed empirical realities (`E`). -/
  | empiricalE
  /-- Structural causal agency constraint (`S`). -/
  | structuralS
  /-- Normative non-fungible standing postulate (`N`). -/
  | normativeN
  /-- Metaphysical common-root purpose postulate (`R`). -/
  | purposeR
  deriving DecidableEq, Repr, Inhabited

/-- Maps each `RealityConstraint` to its epistemic `ConstraintGroup`. -/
def RealityConstraint.group : RealityConstraint → ConstraintGroup
  | .e_lawfulSecondaryRegularity => .empiricalE
  | .e_observedInnocentAndDeepTimeSuffering => .empiricalE
  | .e_persistentNonbelief => .empiricalE
  | .s_genuineSecondaryCausality => .structuralS
  | .n_nonFungibleBearerStanding => .normativeN
  | .r_commonRootPurpose => .purposeR

/-- Constraint query `E` alone: the three observed empirical facts. -/
def constraintsE : List RealityConstraint :=
  [ .e_lawfulSecondaryRegularity
  , .e_observedInnocentAndDeepTimeSuffering
  , .e_persistentNonbelief
  ]

/-- Constraint query `E + S`: empirical facts plus genuine secondary causality. -/
def constraintsES : List RealityConstraint :=
  constraintsE ++ [.s_genuineSecondaryCausality]

/-- Constraint query `E + S + N`: adds non-fungible bearer standing (`N`). -/
def constraintsESN : List RealityConstraint :=
  constraintsES ++ [.n_nonFungibleBearerStanding]

/-- Full constraint query `E + S + N + R`: adds common-root purpose (`R`). -/
def constraintsESNR : List RealityConstraint :=
  constraintsESN ++ [.r_commonRootPurpose]

/-- Binary classification of whether a candidate realization's ultimate order is
impersonal or personal (tracked explicitly to test whether `E + S + N + R` fixes it). -/
inductive OrderSubjectKind where
  /-- Impersonal law, principle, or ungrounded order. -/
  | impersonalOrder
  /-- Personal intentional subject. -/
  | personalSubject
  deriving DecidableEq, Repr, Inhabited

/-- Complete policy/nuisance realization `z` inhabited by a candidate model.
Every constraint in a conjunctive query `cs` MUST be satisfied simultaneously by
the EXACT SAME realization `z` (`∃ z, AdmissibleFor m z ∧ ∀ c ∈ cs, realizesConstraint z c`),
blocking models from swapping incompatible excuses across different constraints. -/
structure NuisancePolicyProfile where
  /-- Whether the realization operates via stable secondary laws. -/
  usesSecondaryLaws : Bool
  /-- Whether creatures exercise genuine secondary causal agency. -/
  genuineCreatureCausality : Bool
  /-- Whether the realization permits deep-time and innocent suffering. -/
  permitsDeepTimeAndInnocentSuffering : Bool
  /-- Whether disclosure is non-coercive (permitting persistent non-resistant nonbelief). -/
  nonCoerciveDisclosure : Bool
  /-- Whether individual bearers receive non-fungible moral standing. -/
  honorsNonFungibleStanding : Bool
  /-- Whether the realization posits a unified common metaphysical root. -/
  hasCommonRoot : Bool
  /-- Whether the realization's order is impersonal or personal. -/
  subjectKind : OrderSubjectKind
  deriving DecidableEq, Repr, Inhabited

/-- Canonical native realization profile encoding the structural commitments of
each of the 8 `SourceModel` families. -/
def nativeRealization : SourceModel → NuisancePolicyProfile
  | .noSourceNaturalism =>
      ⟨true, true, true, true, true, false, .impersonalOrder⟩
  | .emergentNaturalism =>
      ⟨true, true, true, true, true, false, .impersonalOrder⟩
  | .impersonalAggregateAxiarchy =>
      ⟨true, true, true, true, false, true, .impersonalOrder⟩
  | .impersonalBearerOrder =>
      ⟨true, true, true, true, true, true, .impersonalOrder⟩
  | .strictOccasionalism =>
      ⟨true, false, true, true, true, true, .personalSubject⟩
  | .divineCommandVoluntarism =>
      ⟨true, true, true, true, false, true, .personalSubject⟩
  | .constantInterventionTheism =>
      ⟨false, false, false, false, true, true, .personalSubject⟩
  | .personalLogosConstrainedCorner =>
      ⟨true, true, true, true, true, true, .personalSubject⟩

/-- Predicate expressing that an evaluation functional `G` over a 2-person
welfare vector can certify Normative Postulate `N` (specifically, whether
injured bearer `0` reached restoration threshold `t`) via some test `P (G w)`. -/
def CertifiesBearerRedress (G : (Fin 2 → ℚ) → ℚ) (t : ℚ) : Prop :=
  ∃ P : ℚ → Prop, ∀ w : Fin 2 → ℚ, P (G w) ↔ w 0 ≥ t

/-- **Why Permutation-Invariant Aggregates Cannot Certify Postulate `N`.**
Plain English: Directly derives from `PersonalFidelityVsImpersonalAggregation`
that ANY evaluation rule `G` that is blind to who is who (permutation-invariant,
like sum, mean, or anonymous utilitarian welfare) is mathematically incapable of
certifying whether injured person `0` actually received redress `w 0 ≥ t`.
Boundary: Proves the structural impossibility for anonymous aggregate functionals;
it does not prevent bearer-indexed evaluation rules from certifying `N`. -/
theorem permutation_invariant_aggregate_cannot_certify_N
    (G : (Fin 2 → ℚ) → ℚ) (hPerm : PermutationInvariant G) (t : ℚ) :
    ¬ CertifiesBearerRedress G t := by
  rintro ⟨P, hP⟩
  exact no_anonymous_functional_separates_redress (le_rfl : 2 ≤ 2) (0 : Fin 2) (1 : Fin 2)
    (by decide) t ⟨G, P, hPerm, hP⟩

/-- These stipulated policy modes vary which observations can be realized
together. The regularity policy permits a stable law with coercive disclosure.
The disclosure policy permits non-coercive disclosure with irregular transitions. -/
inductive PolicyMode where
  | native | regularity | disclosure
  deriving DecidableEq, Repr, Inhabited

def policyRealization (m : SourceModel) (mode : PolicyMode) : NuisancePolicyProfile :=
  let z := nativeRealization m
  match mode with
  | .native => z
  | .regularity => { z with usesSecondaryLaws := true, nonCoerciveDisclosure := false }
  | .disclosure => { z with usesSecondaryLaws := false, nonCoerciveDisclosure := true }

/-- Include the aggregate model's proposed bearer-sensitive extension in the search.
Its eligibility depends on whether an anonymous observation can certify redress. -/
def candidateRealizations (m : SourceModel) : List NuisancePolicyProfile :=
  let policies := [PolicyMode.native, .regularity, .disclosure].map (policyRealization m)
  if m = .impersonalAggregateAxiarchy then
    policies ++ policies.map (fun z => { z with honorsNonFungibleStanding := true })
  else policies

def AdmissibleFor (m : SourceModel) (z : NuisancePolicyProfile) : Prop :=
  z ∈ candidateRealizations m ∧
    (m = .impersonalAggregateAxiarchy → z.honorsNonFungibleStanding = true →
      ∃ (G : (Fin 2 → ℚ) → ℚ) (t : ℚ), PermutationInvariant G ∧ CertifiesBearerRedress G t)

/-- Executable test for the semantic eligibility condition on candidate policies. -/
def eligiblePolicy (m : SourceModel) (z : NuisancePolicyProfile) : Bool :=
  !(m == .impersonalAggregateAxiarchy && z.honorsNonFungibleStanding)

theorem admissible_iff_eligible (m : SourceModel) (z : NuisancePolicyProfile) :
    AdmissibleFor m z ↔ z ∈ candidateRealizations m ∧ eligiblePolicy m z = true := by
  constructor
  · rintro ⟨hz, cert⟩
    refine ⟨hz, ?_⟩
    by_cases hm : m = .impersonalAggregateAxiarchy
    · cases h : z.honorsNonFungibleStanding with
      | false => simp [eligiblePolicy, h]
      | true =>
        obtain ⟨G, t, hp, hc⟩ := cert hm h
        exact False.elim (permutation_invariant_aggregate_cannot_certify_N G hp t hc)
    · simp [eligiblePolicy, hm]
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    intro hm hc
    simp [eligiblePolicy, hm, hc] at h

/-- Every family admits two policies distinguished by observable disclosure behavior. -/
theorem distinct_admissible_realizations (m : SourceModel) :
    AdmissibleFor m (policyRealization m .regularity) ∧
    AdmissibleFor m (policyRealization m .disclosure) ∧
    (policyRealization m .regularity).nonCoerciveDisclosure ≠
      (policyRealization m .disclosure).nonCoerciveDisclosure := by
  simp only [admissible_iff_eligible]
  cases m <;> decide

/-- Semantic check evaluating whether a single complete realization `z`
satisfies reality constraint `c`. -/
def realizesConstraint (z : NuisancePolicyProfile) (c : RealityConstraint) : Bool :=
  match c with
  | .e_lawfulSecondaryRegularity => z.usesSecondaryLaws
  | .e_observedInnocentAndDeepTimeSuffering => z.permitsDeepTimeAndInnocentSuffering
  | .e_persistentNonbelief => z.nonCoerciveDisclosure
  | .s_genuineSecondaryCausality => z.genuineCreatureCausality
  | .n_nonFungibleBearerStanding => z.honorsNonFungibleStanding
  | .r_commonRootPurpose => z.hasCommonRoot

/-- One admissible policy must explain the entire query. -/
def JointlyFeasible (m : SourceModel) (cs : List RealityConstraint) : Prop :=
  ∃ z, AdmissibleFor m z ∧ ∀ c ∈ cs, realizesConstraint z c = true

def hasJointWitness (m : SourceModel) (cs : List RealityConstraint) : Bool :=
  (candidateRealizations m).any fun z => eligiblePolicy m z && cs.all (realizesConstraint z)

def satisfies (m : SourceModel) (c : RealityConstraint) : Bool := hasJointWitness m [c]

def feasibleModels (cs : List RealityConstraint) : List SourceModel :=
  allSourceModels.filter fun m => hasJointWitness m cs

theorem solver_sound_and_complete (m : SourceModel) (cs : List RealityConstraint) :
    m ∈ feasibleModels cs ↔ JointlyFeasible m cs := by
  simp only [feasibleModels, List.mem_filter, mem_allSourceModels, true_and, hasJointWitness,
    List.any_eq_true, Bool.and_eq_true, List.all_eq_true, JointlyFeasible, admissible_iff_eligible]
  constructor
  · rintro ⟨z, hz, he, hall⟩
    exact ⟨z, ⟨hz, he⟩, hall⟩
  · rintro ⟨z, ⟨hz, he⟩, hall⟩
    exact ⟨z, hz, he, hall⟩

theorem excluded_iff_every_policy_fails (m : SourceModel) (cs : List RealityConstraint) :
    m ∉ feasibleModels cs ↔ ∀ z, AdmissibleFor m z → ∃ c ∈ cs, realizesConstraint z c = false := by
  classical
  simp [solver_sound_and_complete, JointlyFeasible, not_forall]

/-- Both singleton queries can succeed even when no policy satisfies their conjunction. -/
theorem separate_observations_need_one_policy :
    JointlyFeasible .constantInterventionTheism [.e_lawfulSecondaryRegularity] ∧
    JointlyFeasible .constantInterventionTheism [.e_persistentNonbelief] ∧
    ¬ JointlyFeasible .constantInterventionTheism [.e_lawfulSecondaryRegularity,
      .e_persistentNonbelief] := by
  simp only [← solver_sound_and_complete]
  decide

/-- Soundness half: every model returned by `feasibleModels cs` is genuinely `JointlyFeasible`. -/
theorem solver_sound {m : SourceModel} {cs : List RealityConstraint}
    (h : m ∈ feasibleModels cs) : JointlyFeasible m cs :=
  (solver_sound_and_complete m cs).mp h

/-- Completeness half: every `JointlyFeasible` model is guaranteed to be returned by `feasibleModels cs`. -/
theorem solver_complete {m : SourceModel} {cs : List RealityConstraint}
    (h : JointlyFeasible m cs) : m ∈ feasibleModels cs :=
  (solver_sound_and_complete m cs).mpr h

/-- Every admissible aggregate policy claiming bearer-indexed standing would need
an anonymous functional that distinguishes victim redress from redirection. -/
theorem aggregate_infeasible_when_N_required {cs : List RealityConstraint}
    (requiresN : .n_nonFungibleBearerStanding ∈ cs) :
    ¬ JointlyFeasible .impersonalAggregateAxiarchy cs := by
  rintro ⟨z, hz, hall⟩
  obtain ⟨G, t, hp, hc⟩ := hz.2 rfl (hall _ requiresN)
  exact permutation_invariant_aggregate_cannot_certify_N G hp t hc

/-- Redirecting a grant preserves every anonymous statistic. Requiring named-bearer
redress excludes the entire aggregate family. Two indexed models supply witnesses. -/
theorem anonymous_aggregate_excluded_by_lower_layer_redirection
    (F : (Fin 2 → ℚ) → ℚ) (hPerm : PermutationInvariant F) (δ threshold : ℚ) :
    F (grantTo (fun _ => (0 : ℚ)) 1 δ) = F (grantTo (fun _ => (0 : ℚ)) 0 δ) ∧
    ¬ CertifiesBearerRedress F threshold ∧
    ¬ JointlyFeasible .impersonalAggregateAxiarchy constraintsESN ∧
    JointlyFeasible .impersonalBearerOrder constraintsESN ∧
    JointlyFeasible .personalLogosConstrainedCorner constraintsESN := by
  refine ⟨anonymous_aggregate_blind_to_transfer_redirection hPerm
      (base := fun _ => (0 : ℚ)) (a := (0 : Fin 2)) (b := (1 : Fin 2)) rfl δ,
    permutation_invariant_aggregate_cannot_certify_N F hPerm threshold,
    ?_, ?_, ?_⟩
  · exact aggregate_infeasible_when_N_required (by decide)
  · rw [← solver_sound_and_complete]; decide
  · rw [← solver_sound_and_complete]; decide

/-! ## Illustrative normalized distributions for sensitivity analysis -/

/-- Fixed-policy sensitivity inputs for suffering. These weights are stipulated separately from feasibility. -/
def sufferingForecast : SourceModel → FinDist Bool
  | .constantInterventionTheism => diracBool false
  | .personalLogosConstrainedCorner =>
      { prob := fun b => if b then 2 / 5 else 3 / 5
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }
  | .strictOccasionalism =>
      { prob := fun b => if b then 2 / 5 else 3 / 5
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }
  | .divineCommandVoluntarism =>
      { prob := fun b => if b then 1 / 2 else 1 / 2
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp }
  | _ =>
      { prob := fun b => if b then 4 / 5 else 1 / 5
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }

/-- Example distribution for sensitivity to nonbelief observations. -/
def nonbeliefForecast : SourceModel → FinDist Bool
  | .constantInterventionTheism => diracBool false
  | .personalLogosConstrainedCorner =>
      { prob := fun b => if b then 1 / 2 else 1 / 2
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp }
  | .strictOccasionalism =>
      { prob := fun b => if b then 1 / 2 else 1 / 2
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp }
  | .divineCommandVoluntarism =>
      { prob := fun b => if b then 3 / 5 else 2 / 5
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }
  | _ =>
      { prob := fun b => if b then 4 / 5 else 1 / 5
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }

/-- Zero-support-safe typed likelihood-ratio outcome comparing `m₁` against `m₂`
on observed suffering (`obs = true`). Placing `constantInterventionTheism` in the
denominator cleanly returns `.rivalZeroSupport` instead of dividing by zero. -/
def sufferingOutcome (m₁ m₂ : SourceModel) : ForecastRatioOutcome :=
  (TypedForecastPair.mk (sufferingForecast m₁) (sufferingForecast m₂)).evalRatio true

/-- Zero-support-safe typed likelihood-ratio outcome comparing `m₁` against `m₂`
on observed persistent nonbelief (`obs = true`). -/
def nonbeliefOutcome (m₁ m₂ : SourceModel) : ForecastRatioOutcome :=
  (TypedForecastPair.mk (nonbeliefForecast m₁) (nonbeliefForecast m₂)).evalRatio true

/-- Positive-support rational suffering LR `P(m₁) / P(m₂)`, requiring a proof
`0 < P(m₂)` so division by zero is statically impossible. -/
def sufferingLRPos (m₁ m₂ : SourceModel) (hPos : 0 < (sufferingForecast m₂).prob true) : Rat :=
  (TypedForecastPair.mk (sufferingForecast m₁) (sufferingForecast m₂)).likelihoodRatioPos true hPos

/-- Positive-support rational nonbelief LR `P(m₁) / P(m₂)`, requiring a proof
`0 < P(m₂)`. -/
def nonbeliefLRPos (m₁ m₂ : SourceModel) (hPos : 0 < (nonbeliefForecast m₂).prob true) : Rat :=
  (TypedForecastPair.mk (nonbeliefForecast m₁) (nonbeliefForecast m₂)).likelihoodRatioPos true hPos

/-- Positivity witness confirming `impersonalBearerOrder` assigns strictly
positive probability (`4/5 > 0`) to both observed suffering and observed nonbelief. -/
theorem impersonalBearerOrder_adverse_pos :
    0 < (sufferingForecast .impersonalBearerOrder).prob true ∧
    0 < (nonbeliefForecast .impersonalBearerOrder).prob true := by
  refine ⟨?_, ?_⟩ <;> simp [sufferingForecast, nonbeliefForecast]

/-- **Zero-Support Safety Check on Adverse Channels.**
Plain English: Verifies that comparing `personalLogosConstrainedCorner` against
`constantInterventionTheism` (which puts probability `0` on observed evil)
returns `.rivalZeroSupport` rather than silently collapsing `x / 0` to `0`,
comparing `constantInterventionTheism` against itself returns `.bothZeroSupport`,
and comparing `constantInterventionTheism` against `impersonalBearerOrder`
returns genuine `.finiteBF 0`. -/
theorem zero_support_adverse_comparisons_never_collapse_to_zero :
    sufferingOutcome .personalLogosConstrainedCorner .constantInterventionTheism = .rivalZeroSupport ∧
    nonbeliefOutcome .personalLogosConstrainedCorner .constantInterventionTheism = .rivalZeroSupport ∧
    sufferingOutcome .constantInterventionTheism .constantInterventionTheism = .bothZeroSupport ∧
    sufferingOutcome .constantInterventionTheism .impersonalBearerOrder = .finiteBF 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sufferingOutcome, nonbeliefOutcome, TypedForecastPair.evalRatio,
          sufferingForecast, nonbeliefForecast, diracBool]

/-- Reciprocal threshold for any positive input ratio and any additional factor. -/
theorem breakeven_threshold_algebra
    (r bfDist : Rat) (hr : 0 < r) :
    (1 < r * bfDist ↔ r⁻¹ < bfDist) ∧
    (r * bfDist = 1 ↔ bfDist = r⁻¹) := by
  constructor
  · constructor
    · intro h
      have h1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h1
      exact h1
    · intro h
      have h1 := mul_lt_mul_of_pos_left h hr
      rw [mul_inv_cancel₀ hr.ne'] at h1
      exact h1
  · constructor
    · intro h
      have h1 : r⁻¹ * (r * bfDist) = r⁻¹ * 1 := congrArg (r⁻¹ * ·) h
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h1
      exact h1
    · intro h
      rw [h, mul_inv_cancel₀ hr.ne']

/-- Concrete Hinge 1 break-even threshold: comparing `personalLogosConstrainedCorner`
against `impersonalBearerOrder` across `sufferingForecast` and `nonbeliefForecast`
gives joint ratio `5 / 16`, so an extra distinguishing factor `x` tips the balance
above `1` iff `16 / 5 < x`. -/
theorem personal_beats_impersonal_iff_extra_factor_exceeds (x : Rat) :
    1 < ((sufferingForecast .personalLogosConstrainedCorner).prob true *
         (nonbeliefForecast .personalLogosConstrainedCorner).prob true) /
        ((sufferingForecast .impersonalBearerOrder).prob true *
         (nonbeliefForecast .impersonalBearerOrder).prob true) * x ↔ 16 / 5 < x := by
  have h :
      ((sufferingForecast .personalLogosConstrainedCorner).prob true *
       (nonbeliefForecast .personalLogosConstrainedCorner).prob true) /
      ((sufferingForecast .impersonalBearerOrder).prob true *
       (nonbeliefForecast .impersonalBearerOrder).prob true) = 5 / 16 := by
    simp [sufferingForecast, nonbeliefForecast]
    norm_num
  rw [h]
  have hAlg := (breakeven_threshold_algebra (5 / 16) x (by norm_num)).1
  simpa using hAlg

/-! ## 4. Galois Connection, Complete 5-Class Partition & Exact Feasible Sets -/

/-- Polar operator (models side): returns the set of all `SourceModel`s
supporting each observation in isolation. Joint queries use `JointlyFeasible`. -/
def polarModels (C : Set RealityConstraint) : Set SourceModel :=
  { m | ∀ c ∈ C, satisfies m c = true }

/-- Polar operator (constraints side): returns the set of all `RealityConstraint`s
satisfied simultaneously by every model in set `M`. -/
def polarConstraints (M : Set SourceModel) : Set RealityConstraint :=
  { c | ∀ m ∈ M, satisfies m c = true }

/-- **Inverse Solver Galois Connection.**
Plain English: Every model in `M` satisfies every constraint in `C` if and only
if every constraint in `C` holds across all models in `M`. Gives the standard
formal-concept-analysis duality between models and constraints. -/
theorem inverse_solver_galois_connection (M : Set SourceModel) (C : Set RealityConstraint) :
    M ⊆ polarModels C ↔ C ⊆ polarConstraints M := by
  constructor
  · intro h c hc m hm
    exact h hm c hc
  · intro h m hm c hc
    exact h hc m hm

/-- Monotonicity of constraints (antitonicity): adding more constraints
(`C₁ ⊆ C₂`) can only shrink (never expand) the set of feasible models. -/
theorem polarModels_antitone {C₁ C₂ : Set RealityConstraint} (h : C₁ ⊆ C₂) :
    polarModels C₂ ⊆ polarModels C₁ :=
  fun _ hm c hc => hm c (h hc)

/-- Exact 6-bit compatibility signature of a `SourceModel` across all 6
constraints `[E_law, E_suff, E_nonb, S_sec, N_stand, R_root]`. -/
def compatibilitySignature (m : SourceModel) : List Bool :=
  constraintsESNR.map (satisfies m)

/-- Helper deduplicating a list of 6-bit compatibility signatures while
preserving distinct entries. -/
def dedupSigs : List (List Bool) → List (List Bool)
  | [] => []
  | s :: ss => if ss.contains s then dedupSigs ss else s :: dedupSigs ss

/-- Exact 5 observational equivalence classes induced across the 8 models by the
6 compatibility constraints. Models placed in the same inner list (such as
`impersonalBearerOrder` and `personalLogosConstrainedCorner`) are provably
indistinguishable by compatibility checks alone. -/
def compatibilityEquivalenceClasses : List (List SourceModel) :=
  [ [.noSourceNaturalism, .emergentNaturalism]
  , [.impersonalAggregateAxiarchy, .divineCommandVoluntarism]
  , [.impersonalBearerOrder, .personalLogosConstrainedCorner]
  , [.strictOccasionalism]
  , [.constantInterventionTheism]
  ]

/-- Returns `true` iff models `m₁` and `m₂` appear together inside one of the 5
listed equivalence blocks of `compatibilityEquivalenceClasses`. -/
def sameCompatClass (m₁ m₂ : SourceModel) : Bool :=
  compatibilityEquivalenceClasses.any fun cls => cls.contains m₁ && cls.contains m₂

/-- **Complete Biconditional 5-Class Partition Certificate.**
Plain English: Certifies across ALL `8 × 8 = 64` ordered pairs of models that:
1. Every one of the 8 `SourceModel`s appears exactly once in `compatibilityEquivalenceClasses`.
2. Two models lie in the same block IF AND ONLY IF their 6-bit compatibility
   signatures are identical.
3. There are strictly `5` distinct signatures across all 8 models (showing
   honestly which pairs remain tied under compatibility checks alone). -/
theorem compatibility_partitions_into_five_classes :
    compatibilityEquivalenceClasses.length = 5 ∧
    compatibilityEquivalenceClasses.flatten.length = 8 ∧
    (dedupSigs (allSourceModels.map compatibilitySignature)).length = 5 ∧
    (∀ m : SourceModel, m ∈ compatibilityEquivalenceClasses.flatten) ∧
    (∀ m₁ m₂ : SourceModel, sameCompatClass m₁ m₂ = true ↔
      compatibilitySignature m₁ = compatibilitySignature m₂) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro m; cases m <;> decide
  · intro m₁ m₂; cases m₁ <;> cases m₂ <;> decide

/-- **Trait Identifiability on `E + S + N + R` Survivors.**
Plain English: Every surviving model under `E + S + N + R` has genuine creature
causality (`true`) and non-fungible bearer standing (`true`), YET foundational
`subjectKind` remains **FREE** (both `.impersonalOrder` and `.personalSubject`
survive in the feasible set).
Boundary: Explicitly certifies that `E + S + N + R` never forces personalism
over an impersonal bearer-sensitive order. -/
theorem esnr_identifies_causation_and_standing_leaves_subject_free :
    (∀ m ∈ feasibleModels constraintsESNR, (nativeRealization m).genuineCreatureCausality = true) ∧
    (∀ m ∈ feasibleModels constraintsESNR, (nativeRealization m).honorsNonFungibleStanding = true) ∧
    (∃ m₁ ∈ feasibleModels constraintsESNR, ∃ m₂ ∈ feasibleModels constraintsESNR,
      (nativeRealization m₁).subjectKind = .impersonalOrder ∧
      (nativeRealization m₂).subjectKind = .personalSubject) := by
  refine ⟨by decide, by decide,
    ⟨.impersonalBearerOrder, by decide, .personalLogosConstrainedCorner, by decide, rfl, rfl⟩⟩

/-- **Sieve Stage 1 (`E` Alone):** 7 of 8 models survive observed empirical facts
(including `noSourceNaturalism`); ONLY `constantInterventionTheism` is eliminated. -/
theorem feasible_under_E_alone :
    feasibleModels constraintsE =
      [ .noSourceNaturalism
      , .emergentNaturalism
      , .impersonalAggregateAxiarchy
      , .impersonalBearerOrder
      , .strictOccasionalism
      , .divineCommandVoluntarism
      , .personalLogosConstrainedCorner
      ] ∧
    .constantInterventionTheism ∉ feasibleModels constraintsE ∧
    .noSourceNaturalism ∈ feasibleModels constraintsE := by
  decide

/-- **Sieve Stage 2 (`E + S`):** Adding genuine secondary creature causality
eliminates `strictOccasionalism`, leaving 6 survivors. -/
theorem feasible_under_E_S :
    feasibleModels constraintsES =
      [ .noSourceNaturalism
      , .emergentNaturalism
      , .impersonalAggregateAxiarchy
      , .impersonalBearerOrder
      , .divineCommandVoluntarism
      , .personalLogosConstrainedCorner
      ] ∧
    .strictOccasionalism ∉ feasibleModels constraintsES := by
  decide

/-- **Sieve Stage 3 (`E + S + N`):** Adding non-fungible bearer standing (`N`)
eliminates `impersonalAggregateAxiarchy` and `divineCommandVoluntarism`, leaving
4 survivors (including both naturalisms). -/
theorem feasible_under_E_S_N :
    feasibleModels constraintsESN =
      [ .noSourceNaturalism
      , .emergentNaturalism
      , .impersonalBearerOrder
      , .personalLogosConstrainedCorner
      ] ∧
    .impersonalAggregateAxiarchy ∉ feasibleModels constraintsESN ∧
    .divineCommandVoluntarism ∉ feasibleModels constraintsESN ∧
    .noSourceNaturalism ∈ feasibleModels constraintsESN := by
  decide

/-- **Sieve Stage 4 (`E + S + N + R`):** Adding Common-Root Purpose (`R`) drops
both ungrounded naturalisms, leaving ONLY `impersonalBearerOrder` and
`personalLogosConstrainedCorner`. -/
theorem feasible_under_E_S_N_R :
    feasibleModels constraintsESNR =
      [ .impersonalBearerOrder
      , .personalLogosConstrainedCorner
      ] ∧
    .impersonalBearerOrder ∈ feasibleModels constraintsESNR ∧
    .personalLogosConstrainedCorner ∈ feasibleModels constraintsESNR ∧
    .noSourceNaturalism ∉ feasibleModels constraintsESNR := by
  decide

/-- **Sensitivity to Postulate `N`:** Dropping Normative Postulate `N` while
keeping `E + S + R` immediately restores BOTH `impersonalAggregateAxiarchy` and
`divineCommandVoluntarism` to feasibility, showing transparently that `N` is
what excluded them. -/
theorem withdrawing_N_revives_axiarchy_and_voluntarism :
    .impersonalAggregateAxiarchy ∈ feasibleModels (constraintsES ++ [.r_commonRootPurpose]) ∧
    .divineCommandVoluntarism ∈ feasibleModels (constraintsES ++ [.r_commonRootPurpose]) := by
  decide

/-- The exact sieve is certified against shared-policy semantics. The sensitivity
threshold is universally quantified over its inputs. -/
theorem inverseDivinitySolver_master_verified :
    (∀ m cs, m ∈ feasibleModels cs ↔ JointlyFeasible m cs) ∧
    (∀ m cs, m ∉ feasibleModels cs ↔ ∀ z, AdmissibleFor m z →
      ∃ c ∈ cs, realizesConstraint z c = false) ∧
    (∀ (G : (Fin 2 → ℚ) → ℚ), PermutationInvariant G → ∀ t, ¬ CertifiesBearerRedress G t) ∧
    (feasibleModels constraintsE).length = 7 ∧
    (feasibleModels constraintsES).length = 6 ∧
    (feasibleModels constraintsESN).length = 4 ∧
    feasibleModels constraintsESNR = [.impersonalBearerOrder, .personalLogosConstrainedCorner] ∧
    (∀ r x : Rat, 0 < r → (1 < r * x ↔ r⁻¹ < x) ∧ (r * x = 1 ↔ x = r⁻¹)) :=
  ⟨solver_sound_and_complete, excluded_iff_every_policy_fails,
    permutation_invariant_aggregate_cannot_certify_N, by decide, by decide, by decide,
    feasible_under_E_S_N_R.1, breakeven_threshold_algebra⟩

end DDF.Reality.InverseDivinitySolver
