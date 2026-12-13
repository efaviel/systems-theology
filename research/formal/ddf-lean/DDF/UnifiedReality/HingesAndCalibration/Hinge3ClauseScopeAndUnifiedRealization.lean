/-
  DDF.UnifiedReality.HingesAndCalibration.Hinge3ClauseScopeAndUnifiedRealization
  Discipline: Systems Theology | Elijah Faviel

  Kernel-Proved Hinge 3 Joint Sensitivity Grid (Global-Clause vs.
  Passage-Specific Accounting, Order-Reversal Invariance, Robust Preference
  Regions, and Cross-Stream Dependence Sensitivity) and Unified 5-Layer Shared
  Realization with Explicit Minimal Inconsistent Subsets for systems theology.

  Architectural summary:
  1. Part I (Kernel-Proved Hinge 3 Joint Sensitivity Grid):
     - Defines the 8-pair Hinge 3 stress grid `h3SensitivityPairs` (`2^8 = 256`
       combinations), `h3GridReadings`, `h3GridOutcome` (calling
       `compileCertifiedProfileFromReadings` directly across all 3 calibration
       modes `.standard`, `.instrumentalCreation`, `.instrumentalAndBroadCult`
       and both clause-accounting modes `.globalClause`, `.passageSpecific`),
       `h3GridSubmask`, and `h3IsInclusionMinimalFlip`.
     - `h3_global_clause_sensitivity_exact`: under Stage 1 monotone copy-star
       aggregation, proves the exact algebraic survival law under `.globalClause`
       (bits 3, 4, 5 equal and bits (6, 7) ≠ (1, 0), giving `8 * 2 * 3 = 48`
       surviving and `208` double-charge rejected masks), exact
       `(creatorFavored, commissionedAgentFavored, tied, rejected)` counts
       (`24/24/0/208`, `20/28/0/208`, `11/37/0/208`), exact minimum Hamming
       weight flip distances (`3`, `3`, `2`) with complete minimum-weight flip
       sets (`{7, 131}`, `{7, 131, 133, 134}`, `{3, 5, 6, 129, 130}`), AND the
       distinct complete inclusion-minimal flip sets (`10`, `11`, and `9` masks).
     - `h3_grid_reversal_invariance`: proves via `LogicEngine.singleAuthorJointLR_perm`
       that reversing the reading list preserves the exact compiled
       `h3GridOutcome` (`isOk`, `VerdictStatus`, and exact rational
       `hinge3PosteriorOdds`) across all 256 masks, all 3 calibration modes, and
       both clause-accounting modes.
     - `h3_passage_specific_sensitivity_exact`: proves that under
       pericope-aware `.passageSpecific` (matching `Mark 13:32` and `Matt 24:36`
       via `synopticSourcePericopeKey`), exactly `128` pericope-coherent grid
       masks (`testBit 3 = testBit 4`) compile cleanly with
       `profileReadingsConsistent = true` while all `128` split-Olivet masks
       (`testBit 3 ≠ testBit 4`) are rejected, matches `.globalClause`
       identically on verdict and rational posterior odds across all `48`
       globally admissible masks (while stored `hinge3ClauseAccountingMode`
       differs), and establishes exact counts (`72/56/0/128`, `51/77/0/128`,
       `29/99/0/128`), exact explicit minimum Hamming weight flip sets
       (`{7, 131}`, `10` weight-3 masks, `8` weight-2 masks), and exact explicit
       complete inclusion-minimal flip sets (`19`, `17`, `12` masks, including
       strictly higher-weight witnesses `27`, `27` & `248`, and `152`).
     - `h3_robust_preference_regions`: proves nested calibration monotonicity,
       identifies the exact 11-mask Creator-robust core and 24-mask Agent-robust
       core across all 6 `(calibration × accounting)` regimes, and supplies
       explicit load-bearing boundary witnesses flipping under calibration mode
       alone (`i = 133`, `i = 3`) or clause-accounting mode alone (`i = 32`, `i = 27`).
     - `h3_cross_stream_copy_sensitivity`: evaluates exact rational Bayes
       factors and posterior odds across `cCross ∈ [0, 1]` under monotone
       copy-star aggregation for `baselineRestorativeReadings` and
       `commissionedAgentRivalReadings` under `.standard` and
       `.instrumentalAndBroadCult`, proving that `.standard` baseline stays
       strictly Creator-favored (`≥ 13 / 8 > 1`) for ALL `c ∈ [0, 1]`, that
       `commissionedAgentRivalReadings` stays strictly Agent-favored
       (`≤ 21 / 988 < 1`) for ALL `c ∈ [0, 1]`, and that `.instrumentalAndBroadCult`
       baseline crosses `1` at the unique algebraic threshold
       `c* = (247 - √(169 + 360 * √(3456 / 13))) / 180 ∈ (9405/10000, 9406/10000)`
       satisfying `13 * (13 - 10 * c*)^2 * (13 - 9 * c*)^2 = 3456`.
  2. Part II (Unified 5-Layer Shared Realization and Minimal Inconsistent Subsets):
     - Defines the 8-profile certified lattice `alignedCertifiedProfile (a c d : Bool)`
       (reusing the canonical baseline and rival reading lists
       `baselineRestorativeReadings` and `commissionedAgentRivalReadings` to
       compile eight newly named certified profiles covering all 8 `(H1, H3, H4)`
       combinations through live `compileCertifiedProfileFromReadings`),
       `UnifiedSharedModel`, `H3ProfileAligned`, `MultiHingeProfileAligned`,
       `UnifiedModelCoherent`, `geometricHalfHazard`, and `canonicalUnifiedModel`
       coupling all five layers simultaneously: attribute ladder + chained forcing
       (`M.cosmos`), certified profile alignment on Hinges 1, 3, and 4
       (`MultiHingeProfileAligned`), policy-coupled execution-level
       operational-to-moral correspondence (`M.moralArena.policy = M.cosmos.policy`
       + `ExecutionLevelRealization`), public-observation `ObsEq` archive quotient
       (`16 -> 16 -> 8`, distinct from additionally disclosing the non-public
       `CommissionRecord` equality `C.commission.agent = C.commission.issuer`,
       which splits bit `c` across every horizon `n`), and `[0, 1]`-bounded,
       cap-compliant Hinge 4 finality hazard dynamics (`1 - h(t) ≤ num / den`
       under `.uniformCap num den`, eliminating both negative survival
       probabilities and resistance-cap violations).
     - `unified_shared_model_all_16_aligned_realized`: proves all `16 = 2^4`
       aligned hinge worlds simultaneously realize `UnifiedModelCoherent`, are
       pairwise distinct on `cosmos`, obey the exact `16 -> 16 -> 8` public
       `ObsEq` archive quotient (and the `c`-splitting `CommissionRecord`
       refinement), and enforce `0 ≤ surv M.finalityHazard T ≤ 1` for every `T`.
     - `unified_minimal_inconsistent_subsets`: proves four explicit cross-layer
       minimal inconsistent subsets at their displayed premise boundaries over
       their respective carriers (MIS-1 on `(Cosmos, InterpretationProfile)`,
       MIS-2 on `Cosmos`, MIS-3 on `(OperationalResponseSystem, CreatorMoralArena)`
       for every `j : Fin 6`, MIS-4a and MIS-4b on `AdmissiblePaths`), with
       concrete satisfiability witnesses for every proper subset.
  3. Part III (Pruned Transfer Atlas `XFER.H3UR.*`, Monomorphic Master Theorem,
     Constructive `#ddf_witness`, and `#ddf_audit_frontier_module` Gate).
-/

import DDF.Kernel.LogicEngine
import DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality
import DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib.Tactic

/-!
# Hinge 3 Clause-Scope Sensitivity and Unified 5-Layer Realization

Within **systems theology**, this standalone
frontier module delivers a complete 256-case Hinge 3 sensitivity audit and a unified
5-layer shared realization with explicit minimal inconsistent cross-layer subsets.

## For Mathematical & Formal-Methods Researchers

- **Exact 256-Case Hinge 3 Clause-Scope Sensitivity Grid:** Evaluates all `2^8 = 256` binary
  stress combinations across 3 calibration modes (`.standard`, `.instrumentalCreation`,
  `.instrumentalAndBroadCult`) and 2 clause-accounting modes (`.globalClause`,
  `.passageSpecific`) directly through live `compileCertifiedProfileFromReadings`. Proves exact
  survival laws (`48` surviving / `208` double-charge rejected under `.globalClause`, `128`
  pericope-coherent masks surviving / `128` split-Olivet masks rejected under `.passageSpecific`,
  matching the exact `(72, 56, 0, 128)`, `(51, 77, 0, 128)`, and `(29, 99, 0, 128)` partitions
  across the three calibration modes and agreeing identically on the `48` shared masks), exact
  order-reversal invariance (`h3_grid_reversal_invariance`), complete minimum-Hamming-weight
  and inclusion-minimal flip sets, exact robust cores (`11` Creator-robust, `24` Agent-robust),
  and the exact algebraic cross-stream copy-dependence tipping threshold
  `c* ∈ (9405/10000, 9406/10000)` satisfying `13 * (13 - 10 * c*)^2 * (13 - 9 * c*)^2 = 3456`.
- **Unified 5-Layer `UnifiedSharedModel` & Minimal Inconsistent Subsets:** Realizes all
  `16 = 2^4` aligned chained-forcing worlds simultaneously across the attribute ladder,
  8-profile certified `LogicEngine` compilation, policy-coupled `ExecutionLevelRealization`,
  `16 -> 16 -> 8` public archive quotients (contrasted against non-public `CommissionRecord`
  bit splitting), and cap-compliant Hinge 4 hazard dynamics (`0 ≤ surv ≤ 1`). Proves four
  cross-layer minimal inconsistent subsets (`MIS-1`, `MIS-2`, `MIS-3`, `MIS-4a/b`) with
  explicit satisfiability witnesses for every proper subset.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Embodies Rules 3, 4, and 5 of systems theology: Stage 1
  original-language readings are never cherry-picked or double-charged; both Creator and
  Commissioned-Agent readings are audited across all 256 sensitivity combinations, order
  permutations, calibration stress tests, and cross-stream copying parameters, surfacing exact
  robust preference cores and exact boundary passages where modeling choices move the verdict.
- **Scriptural Resonances (Structural & Theological):** Framed strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, testing multi-witness
  Christological and creedal evidence transparently under strict anti-double-counting rules
  resonates with Deuteronomy 19:15 (multiple independent witnesses), Luke 1:1-4 (orderly
  investigative custody), 1 Corinthians 15:3-8 (early multi-stream creedal transmission),
  and Acts 17:11 (Berean examination testing claims against the texts).
- **Epistemic Boundary:** The Lean kernel certifies exact arithmetic outcomes of the declared
  Stage 1 reading compilations and 5-layer model couplings; it exposes rather than conceals
  how calibration assumptions and clause-scope granularity affect Hinge 3 odds.

## Architectural Overview

1. A complete kernel-proved 256-case Hinge 3 joint sensitivity audit comparing
   `.globalClause` against `.passageSpecific` accounting across all three
   calibration modes, order-reversal invariance, robust preference regions,
   and cross-stream copy-dependence sensitivity;
2. One shared 5-layer `UnifiedSharedModel` simultaneously realizing all 16
   aligned chained-forcing worlds across the attribute ladder, certified
   compiled profiles, execution-level operational/moral correspondence,
   archive quotients, and finality dynamics, together with four explicit
   minimal inconsistent cross-layer subsets.
-/

namespace DDF.UnifiedReality.HingesAndCalibration.Hinge3ClauseScopeAndUnifiedRealization

open scoped BigOperators
open DDF.Kernel
open DDF.Kernel.ReadingBridge
open DDF.Kernel.PhilologyLattice
open DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
open DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy
  (CreatorMoralArena fixedArena covenantPolicy ValueBridge CovenantLoveCreator
   FiveStructuralInvariants FreeTruthfulEndorsement CompleteRescue CompleteRedress
   intermittent_respite_recovers_without_selecting_assent
   named_redress_requires_payment_and_independent_clearance
   value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff)
open DDF.UnifiedReality.JusticeAndInstitutions.TheodicyArenaAndSixEngineIndependence
  (OperationalResponseSystem AdmissibleSystem EngineReq canonicalResponseSystem
   patternSystem claimantToMoralBearer completionTime rescueLatency approvalStepCost
   closedLoopState all_six_engines_jointly_satisfiable six_engine_all_64_truth_patterns)
open DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions
  (Cosmos PublicArchive publicObservation ObsEq AllTen CoherentChainedPremises
   FitsTwoDateForecast canonicalCosmos canonicalCosmos_allTen stillAdverseLaw
   SourcePromiseOwner LocalAgentPromiseOwner
   SourceSpeaker CommissionedSpeaker VoluntarilyReconciledFinality)
open DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality
  (alignedChainedCosmos AlignedHingeChoices realizeAlignedChained alignedCompatibleCount
   aligned_16_world_family_complete coherent_chained_forces_half_reserve_and_excludes_32_family
   respiteHazard coercedHazard surv endogenous_coercion_vs_respite_dichotomy
   AdmissiblePaths PrefixClosedPaths AlwaysAdmissibleRefusal OpenRefusalAtEveryPrefix
   PointwiseUniversalWelcome eventuallyWelcomingPaths
   almost_sure_vs_pointwise_universality_boundary)
open DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice
  (ExecutionLevelRealization moralArenaForPattern
   execution_level_realization_blocks_any_failed_engine
   execution_level_all_64_patterns_realized)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

/-! ## Part I: Kernel-Proved Hinge 3 Joint Sensitivity Grid -/

section PartIHinge3JointSensitivity

/-- Paired Creator-vs-Commissioned-Agent alternatives across the eight baseline
Hinge 3 passages (`2^8 = 256` combinations). -/
def h3SensitivityPairs : List (String × String) :=
  [ ("R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT")
  , ("R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN1.COMMISSIONED_AGENT")
  , ("R.ER.HEB1.ONTOLOGICAL_RADIANCE", "R.ER.HEB1.APPOINTED_EXALTED_HEIR")
  , ("R.SYN.MARK.13.32.KENOSIS", "R.SYN.MARK.13.32.AGENT")
  , ("R.SYN.MATT.24.36.KENOSIS", "R.SYN.MATT.24.36.AGENT")
  , ("R.JA.JOHN14.ECONOMIC_SUBORDINATION", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION")
  , ("R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.ER.REV5.AGENT_CULTIC_EXCEPTION")
  , ("R.HIS.PLINY.DIVINE_WORSHIP", "R.HIS.PLINY.EXALTED_AGENT") ]

/-- Reading list for grid mask `i : Fin 256`, replacing each baseline Hinge 3
passage `j` whose bit `i.val.testBit j` is set with its paired alternative. -/
def h3GridReadings (i : Fin 256) : List String :=
  let mods := h3SensitivityPairs.zipIdx.filterMap fun (p, j) =>
    if i.val.testBit j then some p else none
  baselineRestorativeReadings.map fun r => (mods.lookup r).getD r

/-- Live certified compilation outcome for reading list `rs` under calibration
mode `m` and clause-accounting mode `cm`, invoking
`compileCertifiedProfileFromReadings` directly against `standardPhilologyDossiers`. -/
def h3GridOutcome (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (rs : List String) : Except String (VerdictStatus × Rat) :=
  match compileCertifiedProfileFromReadings "test" "test" rs standardPhilologyDossiers m cm with
  | .error err => .error err
  | .ok p => .ok ((evalHinge3 p).status, hinge3PosteriorOdds p)

/-- Number of paired Hinge 3 passages substituted away from baseline in mask `i`. -/
def h3GridPopcount (i : Fin 256) : Nat :=
  (List.range 8).foldl (fun acc j => if i.val.testBit j then acc + 1 else acc) 0

/-- Bitwise submask inclusion on the 8-pair Hinge 3 grid: every passage
substituted away from baseline in `a` is also substituted in `b`. -/
def h3GridSubmask (a b : Fin 256) : Bool :=
  (a.val &&& b.val) == a.val

/-- Inclusion-minimal flipping mask predicate under calibration mode `m` and
clause-accounting mode `cm`: `i` flips Hinge 3 to `.commissionedAgentFavored`
and NO proper submask `j` of `i` flips Hinge 3 to `.commissionedAgentFavored`
under the same `(m, cm)`. Strictly distinguishes inclusion minimality from
global minimum Hamming weight (`h3GridPopcount`). -/
def h3IsInclusionMinimalFlip (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (i : Fin 256) : Prop :=
  (h3GridOutcome m cm (h3GridReadings i)).toOption.map Prod.fst = some .commissionedAgentFavored ∧
  ∀ j : Fin 256, j ≠ i → h3GridSubmask j i = true →
    (h3GridOutcome m cm (h3GridReadings j)).toOption.map Prod.fst ≠ some .commissionedAgentFavored

instance (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) :
    DecidablePred (h3IsInclusionMinimalFlip m cm) := fun i => by
  unfold h3IsInclusionMinimalFlip
  infer_instance

/-- Exact algebraic survival predicate under `.globalClause`: bits `(3, 4, 5)`
(`Mark 13:32`, `Matt 24:36`, `John 14:28`) are all equal, and bits `(6, 7)`
(`Rev 5`, `Pliny`) are not `(1, 0)`. -/
def h3GlobalClauseSurvives (i : Fin 256) : Bool :=
  (i.val.testBit 3 == i.val.testBit 4 && i.val.testBit 4 == i.val.testBit 5) &&
  !(i.val.testBit 6 && !i.val.testBit 7)

/-- Exact algebraic survival predicate under pericope-aware `.passageSpecific`:
parallel Synoptic accounts of the Olivet hour saying (`Mark 13:32` bit 3 and
`Matt 24:36` bit 4) map to `"synoptic:olivet_hour_saying"` via
`synopticSourcePericopeKey` and must agree (`testBit 3 == testBit 4`), while
distinct pericopes (`John 14:28`, `Rev 5`, `Pliny`) vary independently. -/
def h3PassageSpecificSurvives (i : Fin 256) : Bool :=
  i.val.testBit 3 == i.val.testBit 4

/-- Unified algebraic survival predicate across both clause-accounting modes. -/
private def h3ModeSurvives (cm : Hinge3ClauseAccountingMode) (i : Fin 256) : Bool :=
  match cm with
  | .globalClause => h3GlobalClauseSurvives i
  | .passageSpecific => h3PassageSpecificSurvives i

/-- Extract weighted Hinge 3 projections of `rids` reweighted under calibration
mode `m`, used for cross-stream copy-rate sensitivity analysis. -/
def h3WeightedProjsOf (m : Hinge3CalibrationMode) (rids : List String) :
    List PrimaryReadingProjection :=
  let expanded := expandReadingsForCompilation rids
  let raw := (expanded.flatMap projectEntries).filter isWeightedHinge3Projection
  raw.map (reweightHinge3Projection m)

/-! ### Exact Equational Compiler Factorization on the 8-Pair Grid Universe -/

private def gridPremStrings : List String :=
  [ "R.PREM.H1.PERSONAL_OWNER"
  , "R.PREM.H2.SENSITIVE_NOSEEUM"
  , "R.PREM.H2.RESOLUTION_OFFSETS_COST"
  , "R.PREM.H4.VOLUNTARY_ONLY"
  , "R.PREM.H4.UNIFORM_CAP"
  , "R.PREM.H5.POSITIVE_RESERVE"
  , "R.PREM.SAFE.STRENGTHENED"
  , "R.PREM.ALLOC.BEARER_FLOOR"
  , "R.PREM.ONT.WELLFOUNDED_GROUND"
  , "R.PREM.ONT.CREATIVE_FREEDOM_L0"
  , "R.PREM.ONT.NUMERICAL_CONTINUITY"
  , "R.PREM.EPIST.LATENT_COPY_MIX"
  , "R.PREM.AI.OPEN_STANDING" ]

private def baselineRestorativeReadingsList : List String :=
  [ "R.OT.EXOD.3.14.ASEITY"
  , "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
  , "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
  , "R.ER.COL1.CREATOR_SUPREMACY"
  , "R.GA.JOHN1.CREATOR_LOGOS"
  , "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
  , "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
  , "R.PREMX.H4.SCALAR_MARGIN"
  , "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"
  , "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
  , "R.OT.GEN.1.26-28.SHARED_IMAGE"
  , "R.SYN.MARK.13.32.KENOSIS"
  , "R.SYN.MATT.24.36.KENOSIS"
  , "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
  , "R.ER.REV5.JOINT_COSMIC_WORSHIP"
  , "R.HIS.PLINY.DIVINE_WORSHIP"
  , "R.OT.GEN.1.1-3.EX_NIHILO"
  , "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"
  , "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"
  , "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE"
  , "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY" ]

private theorem baselineRestorativeReadings_eq_list :
    baselineRestorativeReadings = baselineRestorativeReadingsList := rfl

private def gridRawStrings : List String :=
  baselineRestorativeReadings ++ h3SensitivityPairs.map Prod.snd

private def gridRawStringsList : List String :=
  baselineRestorativeReadingsList ++
  [ "R.ER.COL1.WISDOM_FIRST_AGENT"
  , "R.GA.JOHN1.COMMISSIONED_AGENT"
  , "R.ER.HEB1.APPOINTED_EXALTED_HEIR"
  , "R.SYN.MARK.13.32.AGENT"
  , "R.SYN.MATT.24.36.AGENT"
  , "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"
  , "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
  , "R.HIS.PLINY.EXALTED_AGENT" ]

private theorem gridRawStrings_eq_list : gridRawStrings = gridRawStringsList := rfl

private def alignedExtraRawStrings : List String :=
  [ "R.PREMX.H1.PRIMITIVE_GROUND"
  , "R.GA.MATT12.32.IRREVOCABLE_REFUSAL" ]

private def alignedExtraPremStrings : List String :=
  [ "R.PREM.H1.LOCAL_RESTORER"
  , "R.PREM.H4.HARDENING" ]

private def alignedRawStrings : List String :=
  gridRawStrings ++ alignedExtraRawStrings

private def alignedRawStringsList : List String :=
  gridRawStringsList ++ alignedExtraRawStrings

private theorem alignedRawStrings_eq_list : alignedRawStrings = alignedRawStringsList := rfl

private def alignedPremStrings : List String :=
  gridPremStrings ++ alignedExtraPremStrings

private def gridUniverse : List String :=
  gridRawStrings ++ gridPremStrings

private def alignedUniverse : List String :=
  alignedRawStrings ++ alignedPremStrings

private def gridSourceCheckStrings : List String :=
  h3SensitivityPairs.flatMap (fun (p : String × String) => [p.1, p.2]) ++
  creatorContestedLimitationAgentReadings ++
  agentContestedWorshipCreatorReadings ++
  [ "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
  , "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
  , "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
  , "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
  , "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" ]

private def fastProjOfReading (r : String) : List PrimaryReadingProjection :=
  match r with
  | "R.OT.EXOD.3.14.ASEITY" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H1.PERSONAL_OWNER",
       strength := .supports,
       rationale := "Self-existent divine identity grounds personal ultimate ownership.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.OT.PS.22.1-2.UNANSWERED_ADDRESS" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H2.SENSITIVE_NOSEEUM",
       strength := .supports,
       rationale := "Unanswered cry registers the evidential pressure of missing diagnostic sightings.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H2.RESOLUTION_OFFSETS_COST",
       strength := .supports,
       rationale := "Eschatological individual redress forecasts a post-mortem resolution factor offsetting mortal cost; in Hinge 2 formal accounting, promised future consolation stands alongside unminimized historical affliction without retroactively erasing the evidential weight of present horror.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.ER.COL1.CREATOR_SUPREMACY" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY",
       strength := .supports,
       rationale := "Unrestricted creation in, through, and for the Son supports Creator identity.",
       likelihoodFactor := 13, witnessStream := "pauline" }]
  | "R.GA.JOHN1.CREATOR_LOGOS" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY",
       strength := .supports,
       rationale := "Unrestricted creation-mediation of the Word supports divine-identity prerogative odds.",
       likelihoodFactor := 13, witnessStream := "johannine" }]
  | "R.ER.HEB1.ONTOLOGICAL_RADIANCE" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY",
       strength := .supports,
       rationale := "Exact imprint of divine being and Psalm 102 creator address support Creator identity.",
       likelihoodFactor := 13, witnessStream := "hebrews_catholic" }]
  | "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H4.VOLUNTARY_ONLY",
       strength := .constrains,
       rationale := "Knocking and invitation imagery constrains finality to non-coercive voluntary consent.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.PREMX.H4.SCALAR_MARGIN" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H4.UNIFORM_CAP",
       strength := .entails,
       rationale := "Uniform scalar continuation dominance with vanishing error drives stayChance -> 0.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H5.POSITIVE_RESERVE",
       strength := .supports,
       rationale := "Acute nociceptive survival gain supports non-selective regularity for protective pathways.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.SAFE.STRENGTHENED",
       strength := .supports,
       rationale := "Separating personal release from trust restoration enforces strengthened safeguarding.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.OT.GEN.1.26-28.SHARED_IMAGE" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.ALLOC.BEARER_FLOOR",
       strength := .supports,
       rationale := "Universal image-bearing dignity enforces per-bearer moral floors over utilitarian sacrifice.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.SYN.MARK.13.32.KENOSIS" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.INCARNATION_PENALTY_BITS",
       strength := .supports,
       rationale := "Kenotic human-knowledge limitation keeps the saying neutral in likelihood while incurring the 3-bit incarnation specification cost.",
       likelihoodFactor := 1, witnessStream := "synoptic" }]
  | "R.SYN.MATT.24.36.KENOSIS" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.INCARNATION_PENALTY_BITS",
       strength := .supports,
       rationale := "Kenotic reading accommodates genuine human epistemic limitation at the 3-bit incarnation specification cost.",
       likelihoodFactor := 1, witnessStream := "synoptic" }]
  | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.INCARNATION_PENALTY_BITS",
       strength := .supports,
       rationale := "Economic taxis reading reconciles Father-Son mission asymmetry at the 3-bit incarnation specification cost.",
       likelihoodFactor := 1, witnessStream := "johannine" }]
  | "R.ER.REV5.JOINT_COSMIC_WORSHIP" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY",
       strength := .supports,
       rationale := "Universal joint doxology to God and the Lamb alongside angelic refusal supports Creator identity.",
       likelihoodFactor := 13, witnessStream := "revelation" }]
  | "R.HIS.PLINY.DIVINE_WORSHIP" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY",
       strength := .supports,
       rationale := "Early second-century predawn hymn 'Christo quasi deo' supports cultic divine identity.",
       likelihoodFactor := 13, witnessStream := "independent" }]
  | "R.OT.GEN.1.1-3.EX_NIHILO" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.ONT.WELLFOUNDED_GROUND",
       strength := .supports,
       rationale := "Creation from nothing locates the root of all contingent beings in an ungrounded Creator.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.ONT.CREATIVE_FREEDOM_L0",
       strength := .supports,
       rationale := "An eternal will specifying one contingent beginning preserves creative freedom L0.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.ONT.NUMERICAL_CONTINUITY",
       strength := .supports,
       rationale := "Transformed somatic resurrection preserves numerical continuity of the same bearer.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.EPIST.LATENT_COPY_MIX",
       strength := .constrains,
       rationale := "Honore (1968) Synoptic Triple Tradition verbatim overlap (43.56% Mk-Mt, 33.49% Mk-Lk) constrains testimony aggregation to copy-dependence discounting.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.AI.OPEN_STANDING",
       strength := .constrains,
       rationale := "Covert consciousness in behaviorally unresponsive patients constrains behavioral sufficiency.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.ER.COL1.WISDOM_FIRST_AGENT" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "Reading firstborn of creation as first-created cosmic deputy favors commissioned agency.",
       likelihoodFactor := 3 / 13, witnessStream := "pauline" }]
  | "R.GA.JOHN1.COMMISSIONED_AGENT" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "Reading Logos as a commissioned envoy keeps evidence within the agent hypothesis.",
       likelihoodFactor := 3 / 13, witnessStream := "johannine" }]
  | "R.ER.HEB1.APPOINTED_EXALTED_HEIR" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "Appointed royal heir reading emphasizes conferred messianic investiture.",
       likelihoodFactor := 6 / 13, witnessStream := "hebrews_catholic" }]
  | "R.SYN.MARK.13.32.AGENT" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "Reserved-hour ignorance reading favors a subordinate commissioned agent.",
       likelihoodFactor := 1 / 13, witnessStream := "synoptic" }]
  | "R.SYN.MATT.24.36.AGENT" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "Commissioned-agent reading treats non-omniscience as direct evidence against Creator identity.",
       likelihoodFactor := 1 / 13, witnessStream := "synoptic" }]
  | "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "Ontological subordination reading favors a commissioned agent distinct from the Creator.",
       likelihoodFactor := 1 / 13, witnessStream := "johannine" }]
  | "R.ER.REV5.AGENT_CULTIC_EXCEPTION" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.CREATOR_SHORTER_BITS",
       strength := .supports,
       rationale := "Commissioned-agent cultic-exception clause absorbs Revelation 5 joint worship at the 3-bit agent specification cost.",
       likelihoodFactor := 1, witnessStream := "revelation" }]
  | "R.HIS.PLINY.EXALTED_AGENT" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES",
       strength := .supports,
       rationale := "External Roman summary without liturgical transcript leaves exalted-agent veneration open.",
       likelihoodFactor := 6 / 13, witnessStream := "independent" }]
  | "R.PREMX.H1.PRIMITIVE_GROUND" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H1.LOCAL_RESTORER",
       strength := .supports,
       rationale := "Primitive normative grounding pairs with a local faithful restorer on the FairMenu archive.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | "R.GA.MATT12.32.IRREVOCABLE_REFUSAL" =>
    [{ sourceReadingId := r, targetPremiseReadingId := "R.PREM.H4.HARDENING",
       strength := .supports,
       rationale := "Irrevocable refusal against clear light models cumulative hardening closing future assent.",
       likelihoodFactor := 1, witnessStream := "independent" }]
  | _ => []

private def fastSourceId (r : String) : Option String :=
  match r with
  | "R.ER.COL1.CREATOR_SUPREMACY" | "R.ER.COL1.WISDOM_FIRST_AGENT" => some "SRC.NT.COL.1.15-20"
  | "R.GA.JOHN1.CREATOR_LOGOS" | "R.GA.JOHN1.COMMISSIONED_AGENT" => some "SRC.NT.JOHN.1.1-18"
  | "R.ER.HEB1.ONTOLOGICAL_RADIANCE" | "R.ER.HEB1.APPOINTED_EXALTED_HEIR" => some "SRC.NT.HEB.1.1-4"
  | "R.SYN.MARK.13.32.KENOSIS" | "R.SYN.MARK.13.32.AGENT" => some "SRC.NT.SYN.MARK.13.32"
  | "R.SYN.MATT.24.36.KENOSIS" | "R.SYN.MATT.24.36.AGENT" => some "SRC.NT.SYN.MATT.24.36"
  | "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE" => some "SRC.NT.MATT.28.18-20"
  | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" | "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" => some "SRC.NT.JA.JOHN.14.15-28"
  | "R.ER.REV5.JOINT_COSMIC_WORSHIP" | "R.ER.REV5.AGENT_CULTIC_EXCEPTION" => some "SRC.NT.REV.5.11-14"
  | "R.HIS.PLINY.DIVINE_WORSHIP" | "R.HIS.PLINY.EXALTED_AGENT"
  | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION" => some "SRC.HIS.PLINY.EP.10.96"
  | "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"
  | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION" => some "SRC.HISX.ALEXAMENOS.GRAFFITO"
  | "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"
  | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION" => some "SRC.HISX.KEFAR.OTHNAY.AKEPTOUS"
  | "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"
  | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION" => some "SRC.HISC.MELITO.PERIPASCHA"
  | "R.HISC.POLYCARP.WORSHIP_BOUNDARY"
  | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" => some "SRC.HISC.MARTYRIUM.POLYCARPI"
  | _ => none

private def publicReadingSourceIdFast (rid : String) : Option String :=
  let bucket := match DDF.Sources.readingBucket rid with
    | 0 => DDF.Sources.otScriptureReadings
    | 1 => DDF.Sources.otTorahHistoryReadings
    | 2 => DDF.Sources.otWisdomProphetsReadings
    | 3 => DDF.Sources.gospelsActsReadings
    | 4 => DDF.Sources.synopticsExtendedReadings
    | 5 => DDF.Sources.johnActsExtendedReadings
    | 6 => DDF.Sources.epistlesRevReadings
    | 7 => DDF.Sources.paulineExtendedReadings
    | 8 => DDF.Sources.catholicRevExtendedReadings
    | 9 => DDF.Sources.empiricalReadings
    | 10 => DDF.Sources.empiricalExtendedReadings
    | 11 => DDF.Sources.historicalReadings
    | 12 => DDF.Sources.historicalExtendedReadings
    | 13 => DDF.Sources.premiseReadings
    | 14 => DDF.Sources.premiseExtendedReadings
    | 15 => DDF.Sources.canonicalCompletionReadings
    | 16 => DDF.Sources.historicalComparativeReadings
    | 17 => DDF.Sources.se1TorahReadings
    | 18 => DDF.Sources.se2OTHistoryReadings
    | 19 => DDF.Sources.se3WisdomPsalmsReadings
    | 20 => DDF.Sources.se4MajorProphetsReadings
    | 21 => DDF.Sources.se5MinorProphetsReadings
    | 22 => DDF.Sources.se6SynopticsReadings
    | 23 => DDF.Sources.se7JohnActsReadings
    | 24 => DDF.Sources.se8EpistlesRevReadings
    | 25 => DDF.Sources.philologyRuledOutReadings
    | 26 => DDF.Sources.empiricalPublishedReadings
    | 27 => DDF.Sources.empiricalHingeCalibrationReadings
    | 28 => DDF.Sources.empiricalMultiStudyReadings
    | _ => []
  (bucket.find? fun r => r.readingId == rid).map (·.sourceId)

private def publicSamePassageConflictOn (srcIdFn : String → Option String)
    (projs : List PrimaryReadingProjection) : Bool :=
  if projs.length ≤ 1 then false
  else
    let srcIds := projs.filterMap fun pr => srcIdFn pr.sourceReadingId
    !(DDF.Sources.listNoDups srcIds)

private def publicPassageScopeOf (srcIdFn : String → Option String) (rid : String) :
    Hinge3ClauseScope :=
  match srcIdFn rid with
  | some sid => .passage sid
  | none => .globalSide

private def publicClauseEntries (srcIdFn : String → Option String) (uniqueRids : List String)
    (allProjs : List PrimaryReadingProjection) : List Hinge3ClauseEntry :=
  let direct : List Hinge3ClauseEntry := uniqueRids.flatMap fun rid =>
    match rid with
    | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
      [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
    | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
      [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
    | "R.SYN.MARK.13.32.KENOSIS"
    | "R.SYN.MATT.24.36.KENOSIS"
    | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
      [{ readingId := rid, side := .creator, scope := publicPassageScopeOf srcIdFn rid, grossBits := 3 }]
    | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
    | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
      [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
    | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
    | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
    | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
    | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
    | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
    | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
      [{ readingId := rid, side := .agent, scope := publicPassageScopeOf srcIdFn rid, grossBits := 3 }]
    | _ => []
  let extra : List Hinge3ClauseEntry := allProjs.filterMap fun pr =>
    if pr.strength == .supports && pr.targetPremiseReadingId == "R.PREM.H3.INCARNATION_PENALTY_BITS" then
      if direct.any (fun c => c.readingId == pr.sourceReadingId) then none
      else some { readingId := pr.sourceReadingId, side := .creator, scope := .globalSide, grossBits := 3 }
    else if pr.strength == .supports && pr.targetPremiseReadingId == "R.PREM.H3.CREATOR_SHORTER_BITS" then
      if direct.any (fun c => c.readingId == pr.sourceReadingId) then none
      else some { readingId := pr.sourceReadingId, side := .agent, scope := .globalSide, grossBits := 3 }
    else none
  direct ++ extra

private def publicNormalizeH3 (srcIdFn : String → Option String) (uniqueRids : List String)
    (allProjs : List PrimaryReadingProjection)
    (mode : Hinge3CalibrationMode) (clauseMode : Hinge3ClauseAccountingMode) :
    Hinge3NormalizedAccounting :=
  let clauses := publicClauseEntries srcIdFn uniqueRids allProjs
  let creatorActive := clauses.any (fun c => c.side == .creator)
  let agentActive := clauses.any (fun c => c.side == .agent)
  let creatorSpec := if creatorActive then specCreatorTwoNatures else specCreatorSimple
  let agentSpec := if agentActive then specAgentCulticExceptionMinimal else specAgentStrictMonotheism
  let cGross := specBits creatorSpec
  let aGross := specBits agentSpec
  let netBits := extraBits creatorSpec agentSpec
  let hasNeutral := uniqueRids.contains "R.PREM.H3.NEUTRAL_BITS"
  let (creatorDouble, agentDouble) :=
    match clauseMode with
    | .globalClause =>
      let cd :=
        if creatorActive then
          creatorContestedLimitationAgentReadings.filter uniqueRids.contains ++
          (if uniqueRids.contains "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" then
            ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"] else [])
        else []
      let ad :=
        if agentActive then
          agentContestedWorshipCreatorReadings.filter uniqueRids.contains ++
          (if uniqueRids.contains "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" then
            ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"] else [])
        else []
      (cd, ad)
    | .passageSpecific =>
      let creatorGlobalActive := clauses.any (fun c => c.side == .creator && c.scope == .globalSide)
      let creatorPericopes := (clauses.filterMap fun c =>
        if c.side == .creator then
          match c.scope with
          | .passage s => some s
          | .globalSide => none
        else none).map synopticSourcePericopeKey
      let agentGlobalActive := clauses.any (fun c => c.side == .agent && c.scope == .globalSide)
      let agentPericopes := (clauses.filterMap fun c =>
        if c.side == .agent then
          match c.scope with
          | .passage s => some s
          | .globalSide => none
        else none).map synopticSourcePericopeKey
      let cd :=
        if !creatorActive then []
        else
          (creatorContestedLimitationAgentReadings.filter fun rid =>
            uniqueRids.contains rid &&
            (creatorGlobalActive ||
              match srcIdFn rid with
              | some sid => creatorPericopes.contains (synopticSourcePericopeKey sid)
              | none => false)) ++
          (if uniqueRids.contains "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" then
            ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"] else [])
      let ad :=
        if !agentActive then []
        else
          (agentContestedWorshipCreatorReadings.filter fun rid =>
            uniqueRids.contains rid &&
            (agentGlobalActive ||
              match srcIdFn rid with
              | some sid => agentPericopes.contains (synopticSourcePericopeKey sid)
              | none => false)) ++
          (if uniqueRids.contains "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" then
            ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"] else [])
      (cd, ad)
  { codeFamily := .flatTwoBitSwitch
    calibrationMode := mode
    clauseAccountingMode := clauseMode
    clauses := clauses
    creatorClauseActive := creatorActive
    agentClauseActive := agentActive
    creatorGrossBits := cGross
    agentGrossBits := aGross
    netExtraBits := netBits
    hasExplicitNeutralBitsPremise := hasNeutral
    creatorDoubleChargedPassages := creatorDouble
    agentDoubleChargedPassages := agentDouble
    hasNeutralBitsConflict := hasNeutral && netBits != 0
    hasDoubleCharge := !creatorDouble.isEmpty || !agentDouble.isEmpty }

private def publicProjMatches (p : InterpretationProfile) (netH3Bits : Int)
    (copyConstrained : Bool) (pr : PrimaryReadingProjection) : Bool :=
  match pr.strength with
  | .entails => readingMatchesPremise p pr.targetPremiseReadingId
  | .constrains => readingMatchesPremise p pr.targetPremiseReadingId
  | .supports =>
    if isHinge3EvidenceTarget pr.targetPremiseReadingId then
      decide (0 < p.hinge3PrerogativeBF)
    else if isHinge3ClauseTarget pr.targetPremiseReadingId then
      p.hinge3ExtraBits == netH3Bits
    else if pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES" &&
        p.testimonyDependence == .latentCopyMix &&
        copyConstrained then
      true
    else
      readingMatchesPremise p pr.targetPremiseReadingId

private def publicConsistentCore (srcIdFn : String → Option String) (p : InterpretationProfile)
    (uniqueRids : List String) (allProjs : List PrimaryReadingProjection)
    (h3PassageProjs _h3Projs : List PrimaryReadingProjection)
    (h3Acct : Hinge3NormalizedAccounting) (bfMatches : Bool) : Bool :=
  let copyConstrained :=
    uniqueRids.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
    allProjs.any fun pr =>
      pr.strength == .constrains && pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX"
  let epSuppProjs := allProjs.filter fun pr =>
    pr.strength == .supports &&
    (pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
     pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")
  profileDomainsValid p &&
  !publicSamePassageConflictOn srcIdFn h3PassageProjs &&
  !publicSamePassageConflictOn srcIdFn epSuppProjs &&
  !hasMutualExclusionFamilyConflict uniqueRids &&
  !h3Acct.hasDoubleCharge &&
  !h3Acct.hasNeutralBitsConflict &&
  bfMatches &&
  uniqueRids.all (readingMatchesPremise p) &&
  allProjs.all (publicProjMatches p h3Acct.netExtraBits copyConstrained)

private def publicFinalizeH3 (pass2Base : InterpretationProfile)
    (h3Acct : Hinge3NormalizedAccounting) (h3Projs : List PrimaryReadingProjection) :
    InterpretationProfile :=
  let hasClause := h3Acct.creatorClauseActive || h3Acct.agentClauseActive
  { pass2Base with
    hinge3ExtraBits :=
      if hasClause then h3Acct.netExtraBits
      else pass2Base.hinge3ExtraBits
    hinge3PrerogativeBF :=
      if h3Projs.isEmpty then pass2Base.hinge3PrerogativeBF
      else aggregateHinge3PrerogativeBF h3Projs
    hinge3CalibrationMode := h3Acct.calibrationMode
    hinge3ClauseAccountingMode := h3Acct.clauseAccountingMode
    hinge3CodeFamily := h3Acct.codeFamily
    hinge3CreatorGrossBits := h3Acct.creatorGrossBits
    hinge3AgentGrossBits := h3Acct.agentGrossBits }

private def publicCompileTail (pid lbl : String) (expanded : List String)
    (expProjs : List PrimaryReadingProjection) (srcIdFn : String → Option String)
    (h3Mode : Hinge3CalibrationMode) (clauseMode : Hinge3ClauseAccountingMode) :
    Except String InterpretationProfile :=
  let h3PassageProjs := expProjs.filter isHinge3PassageProjection
  if publicSamePassageConflictOn srcIdFn h3PassageProjs then
    .error s!"Profile `{pid}` activates conflicting Hinge 3 readings of the same source passage."
  else if hasMutualExclusionFamilyConflict expanded then
    .error s!"Profile `{pid}` activates mutually exclusive readings of the same textual family."
  else
    let rawH3Projs := expProjs.filter isWeightedHinge3Projection
    if true && !h3PassageProjs.isEmpty && !declaresAllContestedHinge3Passages expanded then
      .error s!"Profile `{pid}` scores Hinge 3 primary readings without declaring Mark 13:32, Matt 24:36, and John 14:28."
    else
      let h3Acct := publicNormalizeH3 srcIdFn expanded expProjs h3Mode clauseMode
      if h3Acct.hasDoubleCharge then
        .error s!"Profile `{pid}` double-charges a Hinge 3 MDL clause across contested passages (creator={String.intercalate ", " h3Acct.creatorDoubleChargedPassages}; agent={String.intercalate ", " h3Acct.agentDoubleChargedPassages})."
      else if h3Acct.hasNeutralBitsConflict then
        .error s!"Profile `{pid}` violates Hinge 3 anti-free-lunch lock: R.PREM.H3.NEUTRAL_BITS (0 bits) conflicts with active clause charge ({h3Acct.netExtraBits} bits)."
      else
        let h3Projs := rawH3Projs.map (reweightHinge3Projection h3Mode)
        if h3Projs.any (fun pr => decide (pr.likelihoodFactor ≤ 0)) then
          .error s!"Profile `{pid}` supplies a non-positive Hinge 3 likelihood factor."
        else
          let seed : InterpretationProfile :=
            { neutralCalibrationBase with profileId := pid, profileLabel := lbl, activeReadings := expanded }
          let pass1 := expanded.foldl applyIndependentReading seed
          let pass2Base := expanded.foldl applyRelationalReading pass1
          let pass2 := publicFinalizeH3 pass2Base h3Acct h3Projs
          if !publicConsistentCore srcIdFn pass2 expanded expProjs h3PassageProjs h3Projs h3Acct true then
            .error s!"Profile `{pid}` contains conflicting readings or out-of-domain parameters."
          else
            .ok pass2

private def fastDedup (xs : List String) : List String :=
  xs.foldl (init := []) fun acc x => if acc.contains x then acc else acc ++ [x]

private def fastExpand (rids : List String) : List String :=
  let entries := rids.flatMap fastProjOfReading
  let copyConstrained :=
    rids.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
    entries.any fun pr =>
      pr.strength == .constrains && pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX"
  let projected := entries.filterMap fun pr =>
    match pr.strength with
    | .entails => some pr.targetPremiseReadingId
    | .constrains => some pr.targetPremiseReadingId
    | .supports =>
      if isHinge3EvidenceTarget pr.targetPremiseReadingId ||
         isHinge3ClauseTarget pr.targetPremiseReadingId then none
      else if copyConstrained && pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES" then none
      else some pr.targetPremiseReadingId
  fastDedup (rids ++ projected)

private theorem list_filter_eq_nil_of {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, h a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_filter_eq_of_eq_on {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem list_filterMap_eq_of_eq_on {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem ite_not_empty_eq {α : Type} {xs : List String} {a b : α} (h : xs = []) :
    (if !xs.isEmpty then a else b) = b := by
  rw [h]; rfl

/-- Single one-time Stage 1 philology verification across all 46 strings in the
extended aligned universe (31 raw readings + 15 projected non-H3 premises,
covering all 256 Hinge 3 grid masks and all 8 Part II aligned certified profiles). -/
private theorem aligned_philology_once :
    (let ro := ruledOutReadingIds standardPhilologyDossiers
     alignedUniverse.all (fun s => !isStandardRuledOutFast s && !ro.contains s)) = true ∧
    (let rev := reviewedReadingIds standardPhilologyDossiers
     alignedUniverse.all (fun s =>
       isNonTextPremiseOrEmpirical s ||
       (isRegisteredReadingId s && !isNonTextRegistryNamespace s && rev.contains s))) = true := by
  constructor <;> decide +kernel

/-- Single one-time projection verification across all 31 raw readings and 15
projected premises in `alignedUniverse`, reused across expansion, compilation,
cross-stream sensitivity, and the 8-profile Part II certified lattice without
redundant `projectEntries` lookups. -/
private theorem aligned_raw_projs_once :
    alignedRawStrings.all (fun s => decide (projectEntries s = fastProjOfReading s)) = true := by
  decide +kernel

private theorem aligned_prem_projs_once :
    alignedPremStrings.all (fun s =>
      decide (projectEntries s = []) &&
      decide (fastProjOfReading s = [])) = true := by
  decide +kernel

private theorem gridRaw_sub_alignedRaw {s : String} (hs : s ∈ gridRawStrings) :
    s ∈ alignedRawStrings :=
  List.mem_append_left _ hs

private theorem gridUniverse_sub_alignedUniverse {s : String} (hs : s ∈ gridUniverse) :
    s ∈ alignedUniverse := by
  rcases List.mem_append.mp hs with hR | hP
  · exact List.mem_append_left _ (List.mem_append_left _ hR)
  · exact List.mem_append_right _ (List.mem_append_left _ hP)

private theorem projectEntries_eq_fast_on_univ {s : String} (hs : s ∈ gridUniverse) :
    projectEntries s = fastProjOfReading s := by
  rcases List.mem_append.mp (gridUniverse_sub_alignedUniverse hs) with hRaw | hPrem
  · exact of_decide_eq_true (List.all_eq_true.mp aligned_raw_projs_once s hRaw)
  · have h := List.all_eq_true.mp aligned_prem_projs_once s hPrem
    simp only [Bool.and_eq_true] at h
    exact (of_decide_eq_true h.1).trans (of_decide_eq_true h.2).symm

private theorem flatMap_eq_of_mem_eq {α β : Type} (f g : α → List β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Single one-time source-ID verification across all 16 grid H3 readings,
all contested Hinge 3 readings (including `Matt 28:18`), and all passage-scoped
clause readings. -/
private theorem grid_source_ids_once :
    gridSourceCheckStrings.all (fun s => decide (publicReadingSourceIdFast s = fastSourceId s)) = true := by
  decide +kernel

private theorem publicReadingSourceIdFast_eq_fast {s : String} (hs : s ∈ gridSourceCheckStrings) :
    publicReadingSourceIdFast s = fastSourceId s :=
  of_decide_eq_true (List.all_eq_true.mp grid_source_ids_once s hs)

private theorem publicClauseEntries_eq_fast (uniqueRids : List String)
    (allProjs : List PrimaryReadingProjection) :
    publicClauseEntries publicReadingSourceIdFast uniqueRids allProjs =
      publicClauseEntries fastSourceId uniqueRids allProjs := by
  have hScope : ∀ rid : String,
      (match rid with
      | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
        [{ readingId := rid, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 }]
      | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
        [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
      | "R.SYN.MARK.13.32.KENOSIS"
      | "R.SYN.MATT.24.36.KENOSIS"
      | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
        [{ readingId := rid, side := .creator, scope := publicPassageScopeOf publicReadingSourceIdFast rid, grossBits := 3 }]
      | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
      | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
        [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
      | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
      | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
      | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
      | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
      | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
      | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
        [{ readingId := rid, side := .agent, scope := publicPassageScopeOf publicReadingSourceIdFast rid, grossBits := 3 }]
      | _ => [] : List Hinge3ClauseEntry) =
      (match rid with
      | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
        [{ readingId := rid, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 }]
      | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
        [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
      | "R.SYN.MARK.13.32.KENOSIS"
      | "R.SYN.MATT.24.36.KENOSIS"
      | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
        [{ readingId := rid, side := .creator, scope := publicPassageScopeOf fastSourceId rid, grossBits := 3 }]
      | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
      | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
        [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
      | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
      | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
      | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
      | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
      | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
      | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
        [{ readingId := rid, side := .agent, scope := publicPassageScopeOf fastSourceId rid, grossBits := 3 }]
      | _ => [] : List Hinge3ClauseEntry) := by
    intro rid
    split <;> rfl
  unfold publicClauseEntries
  dsimp only
  have hDir :
      (uniqueRids.flatMap fun rid =>
        (match rid with
        | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
          [{ readingId := rid, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 }]
        | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
          [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
        | "R.SYN.MARK.13.32.KENOSIS"
        | "R.SYN.MATT.24.36.KENOSIS"
        | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
          [{ readingId := rid, side := .creator, scope := publicPassageScopeOf publicReadingSourceIdFast rid, grossBits := 3 }]
        | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
        | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
          [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
        | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
        | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
        | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
        | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
        | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
        | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
          [{ readingId := rid, side := .agent, scope := publicPassageScopeOf publicReadingSourceIdFast rid, grossBits := 3 }]
        | _ => [] : List Hinge3ClauseEntry)) =
      (uniqueRids.flatMap fun rid =>
        (match rid with
        | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
          [{ readingId := rid, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 }]
        | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
          [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
        | "R.SYN.MARK.13.32.KENOSIS"
        | "R.SYN.MATT.24.36.KENOSIS"
        | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
          [{ readingId := rid, side := .creator, scope := publicPassageScopeOf fastSourceId rid, grossBits := 3 }]
        | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
        | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
          [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
        | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
        | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
        | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
        | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
        | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
        | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
          [{ readingId := rid, side := .agent, scope := publicPassageScopeOf fastSourceId rid, grossBits := 3 }]
        | _ => [] : List Hinge3ClauseEntry)) :=
    flatMap_eq_of_mem_eq _ _ uniqueRids (fun rid _ => hScope rid)
  simp only [hDir]

private theorem publicSamePassageConflictOn_eq_fast (projs : List PrimaryReadingProjection)
    (hSrc : ∀ pr ∈ projs, pr.sourceReadingId ∈ gridSourceCheckStrings) :
    publicSamePassageConflictOn publicReadingSourceIdFast projs =
      publicSamePassageConflictOn fastSourceId projs := by
  unfold publicSamePassageConflictOn
  split
  · rfl
  · dsimp only
    congr 2
    exact list_filterMap_eq_of_eq_on _ _ projs
      (fun pr hpr => publicReadingSourceIdFast_eq_fast (hSrc pr hpr))

private theorem publicNormalizeH3_eq_fast (uniqueRids : List String)
    (allProjs : List PrimaryReadingProjection)
    (mode : Hinge3CalibrationMode) (clauseMode : Hinge3ClauseAccountingMode) :
    publicNormalizeH3 publicReadingSourceIdFast uniqueRids allProjs mode clauseMode =
      publicNormalizeH3 fastSourceId uniqueRids allProjs mode clauseMode := by
  unfold publicNormalizeH3
  dsimp only
  rw [publicClauseEntries_eq_fast]
  cases clauseMode with
  | globalClause => rfl
  | passageSpecific =>
    dsimp only
    have hcd :
        (creatorContestedLimitationAgentReadings.filter fun rid =>
          uniqueRids.contains rid &&
          ((publicClauseEntries fastSourceId uniqueRids allProjs).any (fun c => c.side == .creator && c.scope == .globalSide) ||
            match publicReadingSourceIdFast rid with
            | some sid =>
              (((publicClauseEntries fastSourceId uniqueRids allProjs).filterMap fun c =>
                if c.side == .creator then match c.scope with | .passage s => some s | .globalSide => none else none).map
                  synopticSourcePericopeKey).contains (synopticSourcePericopeKey sid)
            | none => false)) =
        (creatorContestedLimitationAgentReadings.filter fun rid =>
          uniqueRids.contains rid &&
          ((publicClauseEntries fastSourceId uniqueRids allProjs).any (fun c => c.side == .creator && c.scope == .globalSide) ||
            match fastSourceId rid with
            | some sid =>
              (((publicClauseEntries fastSourceId uniqueRids allProjs).filterMap fun c =>
                if c.side == .creator then match c.scope with | .passage s => some s | .globalSide => none else none).map
                  synopticSourcePericopeKey).contains (synopticSourcePericopeKey sid)
            | none => false)) := by
      apply list_filter_eq_of_eq_on
      intro rid hrid
      have hMem : rid ∈ gridSourceCheckStrings := by
        unfold gridSourceCheckStrings
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hrid))
      rw [publicReadingSourceIdFast_eq_fast hMem]
    have had :
        (agentContestedWorshipCreatorReadings.filter fun rid =>
          uniqueRids.contains rid &&
          ((publicClauseEntries fastSourceId uniqueRids allProjs).any (fun c => c.side == .agent && c.scope == .globalSide) ||
            match publicReadingSourceIdFast rid with
            | some sid =>
              (((publicClauseEntries fastSourceId uniqueRids allProjs).filterMap fun c =>
                if c.side == .agent then match c.scope with | .passage s => some s | .globalSide => none else none).map
                  synopticSourcePericopeKey).contains (synopticSourcePericopeKey sid)
            | none => false)) =
        (agentContestedWorshipCreatorReadings.filter fun rid =>
          uniqueRids.contains rid &&
          ((publicClauseEntries fastSourceId uniqueRids allProjs).any (fun c => c.side == .agent && c.scope == .globalSide) ||
            match fastSourceId rid with
            | some sid =>
              (((publicClauseEntries fastSourceId uniqueRids allProjs).filterMap fun c =>
                if c.side == .agent then match c.scope with | .passage s => some s | .globalSide => none else none).map
                  synopticSourcePericopeKey).contains (synopticSourcePericopeKey sid)
            | none => false)) := by
      apply list_filter_eq_of_eq_on
      intro rid hrid
      have hMem : rid ∈ gridSourceCheckStrings := by
        unfold gridSourceCheckStrings
        exact List.mem_append_left _ (List.mem_append_right _ hrid)
      rw [publicReadingSourceIdFast_eq_fast hMem]
    simp only [hcd, had]

private theorem publicCompileTail_srcId_eq_fast (pid lbl : String) (expanded : List String)
    (expProjs : List PrimaryReadingProjection)
    (hH3Src : ∀ pr ∈ expProjs.filter isHinge3PassageProjection,
      pr.sourceReadingId ∈ gridSourceCheckStrings)
    (hEpEmpty : (expProjs.filter fun pr =>
      pr.strength == .supports &&
      (pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
       pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")) = [])
    (h3Mode : Hinge3CalibrationMode) (clauseMode : Hinge3ClauseAccountingMode) :
    publicCompileTail pid lbl expanded expProjs publicReadingSourceIdFast h3Mode clauseMode =
      publicCompileTail pid lbl expanded expProjs fastSourceId h3Mode clauseMode := by
  unfold publicCompileTail
  dsimp only
  rw [publicSamePassageConflictOn_eq_fast _ hH3Src]
  rw [publicNormalizeH3_eq_fast]
  have hCore : ∀ p h3p h3a,
      publicConsistentCore publicReadingSourceIdFast p expanded expProjs
        (expProjs.filter isHinge3PassageProjection) h3p h3a true =
      publicConsistentCore fastSourceId p expanded expProjs
        (expProjs.filter isHinge3PassageProjection) h3p h3a true := by
    intro p h3p h3a
    unfold publicConsistentCore
    dsimp only
    rw [publicSamePassageConflictOn_eq_fast _ hH3Src, hEpEmpty]
    rfl
  simp only [hCore]

private theorem expandReadings_eq_fast (rs : List String)
    (hRaw : ∀ r ∈ rs, r ∈ alignedRawStrings) :
    expandReadingsForCompilation rs = fastExpand rs := by
  unfold expandReadingsForCompilation fastExpand
  dsimp only
  rw [flatMap_eq_of_mem_eq _ fastProjOfReading rs (fun x hx => by
    have hMem := hRaw x hx
    have hEq := of_decide_eq_true (List.all_eq_true.mp aligned_raw_projs_once x hMem)
    rw [alignedRawStrings_eq_list] at hMem
    simp only [alignedRawStringsList, gridRawStringsList, baselineRestorativeReadingsList,
      alignedExtraRawStrings, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hEq)]
  rfl

/-- Master exact compiler reduction on the extended aligned universe: replaces
all repeated `standardPhilologyDossiers`, `ReadingBridge.projectEntries`, and
`DDF.Sources` lookups by the one-time verified lookup tables with zero
approximation. Works uniformly for every forward grid mask, every reversed grid
mask, `commissionedAgentRivalReadings`, and all 8 Part II aligned certified
profiles. -/
private theorem compileCertified_eq_fast (pid lbl : String) (a b : String) (rest : List String)
    (hRaw : ∀ r ∈ (a :: b :: rest), r ∈ alignedRawStrings)
    (hExpUniv : ∀ r ∈ fastExpand (a :: b :: rest), r ∈ alignedUniverse)
    (hContested : declaresAllContestedHinge3Passages (fastExpand (a :: b :: rest)) = true)
    (hH3Src : ∀ pr ∈ ((fastExpand (a :: b :: rest)).flatMap fastProjOfReading).filter isHinge3PassageProjection,
      pr.sourceReadingId ∈ gridSourceCheckStrings)
    (hEpEmpty : (((fastExpand (a :: b :: rest)).flatMap fastProjOfReading).filter fun pr =>
      pr.strength == .supports &&
      (pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
       pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")) = [])
    (h3Mode : Hinge3CalibrationMode) (clauseMode : Hinge3ClauseAccountingMode) :
    compileCertifiedProfileFromReadings pid lbl (a :: b :: rest) standardPhilologyDossiers h3Mode clauseMode =
      publicCompileTail pid lbl (fastExpand (a :: b :: rest))
        ((fastExpand (a :: b :: rest)).flatMap fastProjOfReading) fastSourceId h3Mode clauseMode := by
  have hExp : expandReadingsForCompilation (a :: b :: rest) = fastExpand (a :: b :: rest) :=
    expandReadings_eq_fast (a :: b :: rest) hRaw
  have hDossNonempty : standardPhilologyDossiers.isEmpty = false := by decide +kernel
  have hRO : ∀ s ∈ alignedUniverse,
      (isStandardRuledOutFast s || (ruledOutReadingIds standardPhilologyDossiers).contains s) = false := by
    intro s hs
    have h := List.all_eq_true.mp aligned_philology_once.1 s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1, h.2]
    rfl
  have hRev : ∀ s ∈ alignedUniverse, isNonTextPremiseOrEmpirical s = false →
      (!isRegisteredReadingId s || isNonTextRegistryNamespace s ||
        !(reviewedReadingIds standardPhilologyDossiers).contains s) = false := by
    intro s hs hne
    have h1 := List.all_eq_true.mp aligned_philology_once.2 s hs
    rw [hne, Bool.false_or] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    rw [h1.1.1, h1.1.2, h1.2]
    rfl
  unfold compileCertifiedProfileFromReadings
  simp only [hDossNonempty, Bool.false_eq_true, ↓reduceIte, hExp, hContested,
    Bool.not_true, Bool.and_false]
  unfold compileProfileFromReadings
  dsimp only
  have h1 : ((a :: b :: rest).filter (fun r =>
      isStandardRuledOutFast r || (ruledOutReadingIds standardPhilologyDossiers).contains r)) = [] :=
    list_filter_eq_nil_of _ _ (fun s hs => hRO s (List.mem_append_left _ (hRaw s hs)))
  have h2 : (if ((expandReadingsForCompilation (a :: b :: rest)).filter fun rid => !(a :: b :: rest).contains rid).isEmpty then []
      else ((expandReadingsForCompilation (a :: b :: rest)).filter fun rid => !(a :: b :: rest).contains rid).filter
        (fun r => isStandardRuledOutFast r || (ruledOutReadingIds standardPhilologyDossiers).contains r)) = [] := by
    rw [hExp]
    split
    · rfl
    · exact list_filter_eq_nil_of _ _ (fun s hs => hRO s (hExpUniv s (List.mem_filter.mp hs).1))
  have h3 : (let nonExempt := (expandReadingsForCompilation (a :: b :: rest)).filter fun rid => !isNonTextPremiseOrEmpirical rid
      if nonExempt.isEmpty then []
      else
        let revIds := reviewedReadingIds standardPhilologyDossiers
        nonExempt.filter fun rid =>
          !isRegisteredReadingId rid || isNonTextRegistryNamespace rid || !revIds.contains rid) = [] := by
    rw [hExp]
    dsimp only
    split
    · rfl
    · refine list_filter_eq_nil_of _ _ (fun s hs => ?_)
      have hMem := List.mem_filter.mp hs
      exact hRev s (hExpUniv s hMem.1) (by simpa using hMem.2)
  rw [ite_not_empty_eq h1, ite_not_empty_eq h2]
  refine (ite_not_empty_eq h3).trans ?_
  rw [hExp]
  rw [flatMap_eq_of_mem_eq _ fastProjOfReading (fastExpand (a :: b :: rest)) (fun s hs => by
    rcases List.mem_append.mp (hExpUniv s hs) with hR | hP
    · have hEq := of_decide_eq_true (List.all_eq_true.mp aligned_raw_projs_once s hR)
      rw [alignedRawStrings_eq_list] at hR
      simp only [alignedRawStringsList, gridRawStringsList, baselineRestorativeReadingsList,
        alignedExtraRawStrings, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hEq
    · simp only [alignedPremStrings, gridPremStrings, alignedExtraPremStrings,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        rfl)]
  exact publicCompileTail_srcId_eq_fast pid lbl (fastExpand (a :: b :: rest))
    ((fastExpand (a :: b :: rest)).flatMap fastProjOfReading) hH3Src hEpEmpty h3Mode clauseMode

/-! ### Algebraic Permutation Invariance of Copy-Discounted Aggregation -/

private theorem perm_discountedSameDirection (c : Rat) (side : Bool) {xs ys : List Rat}
    (h : xs.Perm ys) :
    discountedSameDirectionWithModel .singleVoiceCommonShock c side xs =
      discountedSameDirectionWithModel .singleVoiceCommonShock c side ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact nomatch h.nil_eq
  | cons a l =>
    cases l with
    | nil =>
      have hy : ys = [a] := (List.Perm.singleton_eq h).symm
      rw [hy]
    | cons b l' =>
      cases ys with
      | nil => exact nomatch h.symm.nil_eq
      | cons a' m =>
        cases m with
        | nil =>
          have hLen := h.length_eq
          simp at hLen
        | cons b' m' =>
          unfold discountedSameDirectionWithModel
          dsimp only
          cases side with
          | true =>
            simp only [↓reduceIte]
            exact singleAuthorJointLR_perm c h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [singleAuthorJointLR_perm c (h.map (1 / ·))]

private theorem perm_discountedStreamLR (c : Rat) {xs ys : List Rat} (h : xs.Perm ys) :
    discountedStreamLR c xs = discountedStreamLR c ys := by
  unfold discountedStreamLR discountedStreamWithModel
  have hAny : xs.any (fun f => decide (f ≤ 0)) = ys.any (fun f => decide (f ≤ 0)) := by
    cases hx : xs.any (fun f => decide (f ≤ 0)) with
    | true =>
      obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp hx
      have hy : ys.any (fun f => decide (f ≤ 0)) = true :=
        List.any_eq_true.mpr ⟨r, h.mem_iff.mp hr, hle⟩
      exact hy.symm
    | false =>
      cases hy : ys.any (fun f => decide (f ≤ 0)) with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hle⟩ := List.any_eq_true.mp hy
        have h1 : xs.any (fun f => decide (f ≤ 0)) = true :=
          List.any_eq_true.mpr ⟨r, h.mem_iff.mpr hr, hle⟩
        rw [hx] at h1
        exact nomatch h1
  rw [hAny]
  split
  · rfl
  · dsimp only
    rw [perm_discountedSameDirection c true (h.filter _),
        perm_discountedSameDirection c false (h.filter _)]

/-! ### Per-Stream Exact Factors and 256-Bit Kernel Verdict Certification -/

private def cCreateVal : Hinge3CalibrationMode → Rat
  | .standard => 13
  | _ => 13 / 3

private def cCultVal : Hinge3CalibrationMode → Rat
  | .instrumentalAndBroadCult => 13 / 4
  | _ => 13

/-- Stream-factored per-stream likelihood ratios for 8 Boolean bits under
calibration mode `m`, using exact reduced rational scalars for paired
intra-stream combinations (`21 / 988` Johannine under monotone copy-star,
`1917 / 50245` Synoptic under `.sharedPericopeStar`). -/
private def fastStreamFactorsBits (m : Hinge3CalibrationMode)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List Rat :=
  let cCreate := cCreateVal m
  let cCult := cCultVal m
  let fPaul : Rat := if b0 then 3 / 13 else cCreate
  let fJohn : Rat :=
    if b5 then
      if b1 then 21 / 988 else cCreate * (1 / 13)
    else
      if b1 then 3 / 13 else cCreate
  let fHeb : Rat := if b2 then 6 / 13 else cCreate
  let fSyn : List Rat :=
    if b3 && b4 then [1917 / 50245]
    else if b3 || b4 then [1 / 13]
    else []
  let fRev : List Rat := if b6 then [] else [cCult]
  let fInd : Rat := if b7 then 6 / 13 else cCult;
  [fPaul, fJohn, fHeb] ++ fSyn ++ fRev ++ [fInd]

private def fastStreamFactors (m : Hinge3CalibrationMode) (i : Nat) : List Rat :=
  fastStreamFactorsBits m (i.testBit 0) (i.testBit 1) (i.testBit 2) (i.testBit 3)
    (i.testBit 4) (i.testBit 5) (i.testBit 6) (i.testBit 7)

private def fastStreamFactorsRevBits (m : Hinge3CalibrationMode)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List Rat :=
  let cCreate := cCreateVal m
  let cCult := cCultVal m
  let fPaul : Rat := if b0 then 3 / 13 else cCreate
  let fJohn : Rat :=
    if b5 then
      if b1 then 21 / 988 else cCreate * (1 / 13)
    else
      if b1 then 3 / 13 else cCreate
  let fHeb : Rat := if b2 then 6 / 13 else cCreate
  let fSyn : List Rat :=
    if b3 && b4 then [1917 / 50245]
    else if b3 || b4 then [1 / 13]
    else []
  let fRev : List Rat := if b6 then [] else [cCult]
  let fInd : Rat := if b7 then 6 / 13 else cCult
  if b5 then
    [fInd] ++ fRev ++ [fJohn] ++ fSyn ++ [fHeb, fPaul]
  else
    [fInd] ++ fRev ++ fSyn ++ [fHeb, fJohn, fPaul]

private def fastNetBitsBits (b3 b4 b5 b6 : Bool) : Int :=
  let cAct := !b3 || !b4 || !b5
  let aAct := b6
  (if cAct then (15 : Int) else 12) - (if aAct then 15 else 12)

private def fastNetBits (i : Nat) : Int :=
  fastNetBitsBits (i.testBit 3) (i.testBit 4) (i.testBit 5) (i.testBit 6)

private def fastGridBF (m : Hinge3CalibrationMode) (i : Nat) : Rat :=
  discountedStreamLR defaultCrossStreamCommonSourceRate (fastStreamFactors m i)

private def fastGridOdds (m : Hinge3CalibrationMode) (i : Nat) : Rat :=
  fastGridBF m i * signedTwoPow (-fastNetBits i)

/-- Exact 256-bit Creator-favored verdict bitmask for each calibration mode
(`mStd`, `mIC`, `mIBC`) under Stage 1 monotone copy-star aggregation, certified
directly against `fastGridOdds` by pure kernel reduction. -/
private def creatorBitmask : Hinge3CalibrationMode → Nat
  | .standard => 454087219272972621666772125042736365642420718632132041431418776958214831999
  | .instrumentalCreation => 27065672086294431385880492212734206188560226072859204027195151816575
  | .instrumentalAndBroadCult => 27065672086269911457220928998158711579166832141851282726845885251863

private theorem fastGridBF_matches_bitmask_standard :
    (List.range 256).all (fun i =>
      let bf := fastGridBF .standard i
      let o := bf * signedTwoPow (-fastNetBits i)
      decide (0 < bf) &&
        if (creatorBitmask .standard).testBit i then decide (1 < o) else decide (o < 1)) = true := by
  decide +kernel

private theorem fastGridBF_matches_bitmask_ic :
    (List.range 256).all (fun i =>
      let bf := fastGridBF .instrumentalCreation i
      let o := bf * signedTwoPow (-fastNetBits i)
      decide (0 < bf) &&
        if (creatorBitmask .instrumentalCreation).testBit i then decide (1 < o) else decide (o < 1)) = true := by
  decide +kernel

private theorem fastGridBF_matches_bitmask_ibc :
    (List.range 256).all (fun i =>
      let bf := fastGridBF .instrumentalAndBroadCult i
      let o := bf * signedTwoPow (-fastNetBits i)
      decide (0 < bf) &&
        if (creatorBitmask .instrumentalAndBroadCult).testBit i then decide (1 < o) else decide (o < 1)) = true := by
  decide +kernel

private theorem fastGridBF_pos_and_verdict (m : Hinge3CalibrationMode) (i : Fin 256) :
    0 < fastGridBF m i.val ∧
    (if (creatorBitmask m).testBit i.val then 1 < fastGridOdds m i.val
     else fastGridOdds m i.val < 1) := by
  have hAll :
      (List.range 256).all (fun k =>
        let bf := fastGridBF m k
        let o := bf * signedTwoPow (-fastNetBits k)
        decide (0 < bf) &&
          if (creatorBitmask m).testBit k then decide (1 < o) else decide (o < 1)) = true := by
    cases m
    · exact fastGridBF_matches_bitmask_standard
    · exact fastGridBF_matches_bitmask_ic
    · exact fastGridBF_matches_bitmask_ibc
  have hi := List.all_eq_true.mp hAll i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true] at hi
  refine ⟨of_decide_eq_true hi.1, ?_⟩
  cases hb : (creatorBitmask m).testBit i.val with
  | true =>
    simp only [hb, ↓reduceIte] at hi ⊢
    exact of_decide_eq_true hi.2
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    exact of_decide_eq_true hi.2

/-- Exact public mirror of `hinge3StreamFactors`, definitionally equal to the
private helper inside `aggregateHinge3PrerogativeBF`. -/
private def publicStreamFactors (projs : List PrimaryReadingProjection) : List Rat :=
  let streams := fastDedup (projs.map (·.witnessStream))
  streams.map fun stream =>
    let group := projs.filter fun pr => pr.witnessStream == stream
    let c := hinge3StreamCopyRate stream
    let factors :=
      if stream == "synoptic" then
        let keys := fastDedup (group.map fun pr => synopticPericopeKey pr.sourceReadingId)
        keys.map fun key =>
          let accounts := group.filter fun pr => synopticPericopeKey pr.sourceReadingId == key
          discountedStreamWithModel .sharedPericopeStar (empiricalIntraStreamCopyRate "synoptic_parallel")
            (accounts.map (·.likelihoodFactor))
      else group.map (·.likelihoodFactor)
    discountedStreamWithModel (hinge3StreamModel stream) c factors

private theorem aggregateH3_eq_public (projs : List PrimaryReadingProjection) :
    aggregateHinge3PrerogativeBF projs =
      discountedStreamLR defaultCrossStreamCommonSourceRate (publicStreamFactors projs) := by
  have hNe : defaultCrossStreamCommonSourceRate ≠ 0 := by decide +kernel
  unfold aggregateHinge3PrerogativeBF aggregateHinge3PrerogativeBFWithCrossStream
  rw [ite_eq_right hNe]
  rfl

private theorem perm_rev_list4 {α : Type} (a b c d : α) :
    [d, c, b, a].Perm [a, b, c, d] :=
  List.reverse_perm [a, b, c, d]

private theorem perm_rev_list5 {α : Type} (a b c d e : α) :
    [e, d, c, b, a].Perm [a, b, c, d, e] :=
  List.reverse_perm [a, b, c, d, e]

private theorem perm_rev_list6 {α : Type} (a b c d e f : α) :
    [f, e, d, c, b, a].Perm [a, b, c, d, e, f] :=
  List.reverse_perm [a, b, c, d, e, f]

private theorem perm_b5_list4 {α : Type} (p j h ind : α) :
    [ind, j, h, p].Perm [p, j, h, ind] :=
  (List.Perm.cons ind (List.Perm.swap h j [p])).trans (perm_rev_list4 p j h ind)

private theorem perm_b5_list5a {α : Type} (p j h s ind : α) :
    [ind, j, s, h, p].Perm [p, j, h, s, ind] :=
  ((List.Perm.cons ind (List.Perm.swap s j [h, p])).trans
    (List.Perm.cons ind (List.Perm.cons s (List.Perm.swap h j [p])))).trans
    (perm_rev_list5 p j h s ind)

private theorem perm_b5_list5b {α : Type} (p j h r ind : α) :
    [ind, r, j, h, p].Perm [p, j, h, r, ind] :=
  (List.Perm.cons ind (List.Perm.cons r (List.Perm.swap h j [p]))).trans
    (perm_rev_list5 p j h r ind)

private theorem perm_b5_list6 {α : Type} (p j h s r ind : α) :
    [ind, r, j, s, h, p].Perm [p, j, h, s, r, ind] :=
  ((List.Perm.cons ind (List.Perm.cons r (List.Perm.swap s j [h, p]))).trans
    (List.Perm.cons ind (List.Perm.cons r (List.Perm.cons s (List.Perm.swap h j [p]))))).trans
    (perm_rev_list6 p j h s r ind)

private theorem fastStreamFactorsRevBits_perm (m : Hinge3CalibrationMode)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (fastStreamFactorsRevBits m b0 b1 b2 b3 b4 b5 b6 b7).Perm
      (fastStreamFactorsBits m b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold fastStreamFactorsRevBits fastStreamFactorsBits
  dsimp only
  cases b5 <;> cases b3 <;> cases b4 <;> cases b6 <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.or_self, Bool.or_false,
      Bool.or_true, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append]
  · exact perm_rev_list5 _ _ _ _ _
  · exact perm_rev_list4 _ _ _ _
  · exact perm_rev_list6 _ _ _ _ _ _
  · exact perm_rev_list5 _ _ _ _ _
  · exact perm_rev_list6 _ _ _ _ _ _
  · exact perm_rev_list5 _ _ _ _ _
  · exact perm_rev_list6 _ _ _ _ _ _
  · exact perm_rev_list5 _ _ _ _ _
  · exact perm_b5_list5b _ _ _ _ _
  · exact perm_b5_list4 _ _ _ _
  · exact perm_b5_list6 _ _ _ _ _ _
  · exact perm_b5_list5a _ _ _ _ _
  · exact perm_b5_list6 _ _ _ _ _ _
  · exact perm_b5_list5a _ _ _ _ _
  · exact perm_b5_list6 _ _ _ _ _ _
  · exact perm_b5_list5a _ _ _ _ _

/-! ### Symbolic 8-Bit Factorization of Grid Expansion, Compilation, and Accounting -/

private def pairPick (j : Nat) (b : Bool) : String :=
  match j with
  | 0 => if b then "R.ER.COL1.WISDOM_FIRST_AGENT" else "R.ER.COL1.CREATOR_SUPREMACY"
  | 1 => if b then "R.GA.JOHN1.COMMISSIONED_AGENT" else "R.GA.JOHN1.CREATOR_LOGOS"
  | 2 => if b then "R.ER.HEB1.APPOINTED_EXALTED_HEIR" else "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
  | 3 => if b then "R.SYN.MARK.13.32.AGENT" else "R.SYN.MARK.13.32.KENOSIS"
  | 4 => if b then "R.SYN.MATT.24.36.AGENT" else "R.SYN.MATT.24.36.KENOSIS"
  | 5 => if b then "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" else "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
  | 6 => if b then "R.ER.REV5.AGENT_CULTIC_EXCEPTION" else "R.ER.REV5.JOINT_COSMIC_WORSHIP"
  | _ => if b then "R.HIS.PLINY.EXALTED_AGENT" else "R.HIS.PLINY.DIVINE_WORSHIP"

private def h3GridBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List String :=
  [ "R.OT.EXOD.3.14.ASEITY"
  , "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
  , "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
  , pairPick 0 b0
  , pairPick 1 b1
  , pairPick 2 b2
  , "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
  , "R.PREMX.H4.SCALAR_MARGIN"
  , "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"
  , "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
  , "R.OT.GEN.1.26-28.SHARED_IMAGE"
  , pairPick 3 b3
  , pairPick 4 b4
  , pairPick 5 b5
  , pairPick 6 b6
  , pairPick 7 b7
  , "R.OT.GEN.1.1-3.EX_NIHILO"
  , "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"
  , "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"
  , "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE"
  , "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY" ]

private def mods8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List (String × String) :=
  (if b0 then [("R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT")] else []) ++
  (if b1 then [("R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN1.COMMISSIONED_AGENT")] else []) ++
  (if b2 then [("R.ER.HEB1.ONTOLOGICAL_RADIANCE", "R.ER.HEB1.APPOINTED_EXALTED_HEIR")] else []) ++
  (if b3 then [("R.SYN.MARK.13.32.KENOSIS", "R.SYN.MARK.13.32.AGENT")] else []) ++
  (if b4 then [("R.SYN.MATT.24.36.KENOSIS", "R.SYN.MATT.24.36.AGENT")] else []) ++
  (if b5 then [("R.JA.JOHN14.ECONOMIC_SUBORDINATION", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION")] else []) ++
  (if b6 then [("R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.ER.REV5.AGENT_CULTIC_EXCEPTION")] else []) ++
  (if b7 then [("R.HIS.PLINY.DIVINE_WORSHIP", "R.HIS.PLINY.EXALTED_AGENT")] else [])

private theorem lookup_ite_skip {α β : Type} [BEq α] (b : Bool) (k r : α) (v : β) (l : List (α × β))
    (hne : (r == k) = false) :
    ((if b then [(k, v)] else []) ++ l).lookup r = l.lookup r := by
  cases b <;> simp [List.lookup, hne]

private theorem lookup_ite_hit {α : Type} [BEq α] (b : Bool) (k v : α) (l : List (α × α))
    (heq : (k == k) = true) (hnone : l.lookup k = none) :
    (((if b then [(k, v)] else []) ++ l).lookup k).getD k = if b then v else k := by
  cases b <;> simp [List.lookup, heq, hnone]

private theorem filterMap_pair_cons {α : Type} (b : Bool) (p : α) (j : Nat) (l : List (α × Nat))
    (f : Nat → Bool) (hb : f j = b) :
    ((p, j) :: l).filterMap (fun x => if f x.2 then some x.1 else none) =
      (if b then [p] else []) ++ l.filterMap (fun x => if f x.2 then some x.1 else none) := by
  cases b <;> simp [List.filterMap, hb]

private theorem h3GridReadings_eq_bits (i : Fin 256) :
    h3GridReadings i =
      h3GridBits (i.val.testBit 0) (i.val.testBit 1) (i.val.testBit 2) (i.val.testBit 3)
        (i.val.testBit 4) (i.val.testBit 5) (i.val.testBit 6) (i.val.testBit 7) := by
  set b0 := i.val.testBit 0
  set b1 := i.val.testBit 1
  set b2 := i.val.testBit 2
  set b3 := i.val.testBit 3
  set b4 := i.val.testBit 4
  set b5 := i.val.testBit 5
  set b6 := i.val.testBit 6
  set b7 := i.val.testBit 7
  have hMods :
      (h3SensitivityPairs.zipIdx.filterMap fun (p, j) =>
        if i.val.testBit j then some p else none) = mods8 b0 b1 b2 b3 b4 b5 b6 b7 := by
    unfold h3SensitivityPairs mods8
    change ([ (("R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"), 0)
            , (("R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN1.COMMISSIONED_AGENT"), 1)
            , (("R.ER.HEB1.ONTOLOGICAL_RADIANCE", "R.ER.HEB1.APPOINTED_EXALTED_HEIR"), 2)
            , (("R.SYN.MARK.13.32.KENOSIS", "R.SYN.MARK.13.32.AGENT"), 3)
            , (("R.SYN.MATT.24.36.KENOSIS", "R.SYN.MATT.24.36.AGENT"), 4)
            , (("R.JA.JOHN14.ECONOMIC_SUBORDINATION", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"), 5)
            , (("R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.ER.REV5.AGENT_CULTIC_EXCEPTION"), 6)
            , (("R.HIS.PLINY.DIVINE_WORSHIP", "R.HIS.PLINY.EXALTED_AGENT"), 7) ].filterMap
            fun x => if i.val.testBit x.2 then some x.1 else none) = _
    rw [filterMap_pair_cons b0 _ 0 _ i.val.testBit rfl,
        filterMap_pair_cons b1 _ 1 _ i.val.testBit rfl,
        filterMap_pair_cons b2 _ 2 _ i.val.testBit rfl,
        filterMap_pair_cons b3 _ 3 _ i.val.testBit rfl,
        filterMap_pair_cons b4 _ 4 _ i.val.testBit rfl,
        filterMap_pair_cons b5 _ 5 _ i.val.testBit rfl,
        filterMap_pair_cons b6 _ 6 _ i.val.testBit rfl,
        filterMap_pair_cons b7 _ 7 _ i.val.testBit rfl]
    simp [List.append_assoc]
  have hFix : ∀ r : String,
      (r == "R.ER.COL1.CREATOR_SUPREMACY") = false →
      (r == "R.GA.JOHN1.CREATOR_LOGOS") = false →
      (r == "R.ER.HEB1.ONTOLOGICAL_RADIANCE") = false →
      (r == "R.SYN.MARK.13.32.KENOSIS") = false →
      (r == "R.SYN.MATT.24.36.KENOSIS") = false →
      (r == "R.JA.JOHN14.ECONOMIC_SUBORDINATION") = false →
      (r == "R.ER.REV5.JOINT_COSMIC_WORSHIP") = false →
      (r == "R.HIS.PLINY.DIVINE_WORSHIP") = false →
      ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup r).getD r = r := by
    intro r h0 h1 h2 h3 h4 h5 h6 h7
    unfold mods8
    simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ h0, lookup_ite_skip b1 _ _ _ _ h1,
        lookup_ite_skip b2 _ _ _ _ h2, lookup_ite_skip b3 _ _ _ _ h3,
        lookup_ite_skip b4 _ _ _ _ h4, lookup_ite_skip b5 _ _ _ _ h5,
        lookup_ite_skip b6 _ _ _ _ h6]
    cases b7 <;> simp [h7]
  have hP0 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.ER.COL1.CREATOR_SUPREMACY").getD
      "R.ER.COL1.CREATOR_SUPREMACY" = pairPick 0 b0 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    apply lookup_ite_hit _ _ _ _ rfl
    rw [lookup_ite_skip b1 _ _ _ _ rfl, lookup_ite_skip b2 _ _ _ _ rfl,
        lookup_ite_skip b3 _ _ _ _ rfl, lookup_ite_skip b4 _ _ _ _ rfl,
        lookup_ite_skip b5 _ _ _ _ rfl, lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  have hP1 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.GA.JOHN1.CREATOR_LOGOS").getD
      "R.GA.JOHN1.CREATOR_LOGOS" = pairPick 1 b1 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl]
    apply lookup_ite_hit _ _ _ _ rfl
    rw [lookup_ite_skip b2 _ _ _ _ rfl, lookup_ite_skip b3 _ _ _ _ rfl,
        lookup_ite_skip b4 _ _ _ _ rfl, lookup_ite_skip b5 _ _ _ _ rfl,
        lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  have hP2 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.ER.HEB1.ONTOLOGICAL_RADIANCE").getD
      "R.ER.HEB1.ONTOLOGICAL_RADIANCE" = pairPick 2 b2 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl, lookup_ite_skip b1 _ _ _ _ rfl]
    apply lookup_ite_hit _ _ _ _ rfl
    rw [lookup_ite_skip b3 _ _ _ _ rfl, lookup_ite_skip b4 _ _ _ _ rfl,
        lookup_ite_skip b5 _ _ _ _ rfl, lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  have hP3 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.SYN.MARK.13.32.KENOSIS").getD
      "R.SYN.MARK.13.32.KENOSIS" = pairPick 3 b3 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl, lookup_ite_skip b1 _ _ _ _ rfl,
        lookup_ite_skip b2 _ _ _ _ rfl]
    apply lookup_ite_hit _ _ _ _ rfl
    rw [lookup_ite_skip b4 _ _ _ _ rfl, lookup_ite_skip b5 _ _ _ _ rfl,
        lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  have hP4 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.SYN.MATT.24.36.KENOSIS").getD
      "R.SYN.MATT.24.36.KENOSIS" = pairPick 4 b4 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl, lookup_ite_skip b1 _ _ _ _ rfl,
        lookup_ite_skip b2 _ _ _ _ rfl, lookup_ite_skip b3 _ _ _ _ rfl]
    apply lookup_ite_hit _ _ _ _ rfl
    rw [lookup_ite_skip b5 _ _ _ _ rfl, lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  have hP5 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.JA.JOHN14.ECONOMIC_SUBORDINATION").getD
      "R.JA.JOHN14.ECONOMIC_SUBORDINATION" = pairPick 5 b5 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl, lookup_ite_skip b1 _ _ _ _ rfl,
        lookup_ite_skip b2 _ _ _ _ rfl, lookup_ite_skip b3 _ _ _ _ rfl,
        lookup_ite_skip b4 _ _ _ _ rfl]
    apply lookup_ite_hit _ _ _ _ rfl
    rw [lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  have hP6 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.ER.REV5.JOINT_COSMIC_WORSHIP").getD
      "R.ER.REV5.JOINT_COSMIC_WORSHIP" = pairPick 6 b6 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl, lookup_ite_skip b1 _ _ _ _ rfl,
        lookup_ite_skip b2 _ _ _ _ rfl, lookup_ite_skip b3 _ _ _ _ rfl,
        lookup_ite_skip b4 _ _ _ _ rfl, lookup_ite_skip b5 _ _ _ _ rfl]
    apply lookup_ite_hit _ _ _ _ rfl
    cases b7 <;> rfl
  have hP7 : ((mods8 b0 b1 b2 b3 b4 b5 b6 b7).lookup "R.HIS.PLINY.DIVINE_WORSHIP").getD
      "R.HIS.PLINY.DIVINE_WORSHIP" = pairPick 7 b7 := by
    unfold mods8 pairPick; simp only [List.append_assoc]
    rw [lookup_ite_skip b0 _ _ _ _ rfl, lookup_ite_skip b1 _ _ _ _ rfl,
        lookup_ite_skip b2 _ _ _ _ rfl, lookup_ite_skip b3 _ _ _ _ rfl,
        lookup_ite_skip b4 _ _ _ _ rfl, lookup_ite_skip b5 _ _ _ _ rfl,
        lookup_ite_skip b6 _ _ _ _ rfl]
    cases b7 <;> rfl
  unfold h3GridReadings
  dsimp only
  rw [hMods, baselineRestorativeReadings_eq_list]
  unfold baselineRestorativeReadingsList h3GridBits
  simp only [List.map_cons, List.map_nil,
    hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7,
    hFix "R.OT.EXOD.3.14.ASEITY" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.OT.PS.22.1-2.UNANSWERED_ADDRESS" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.PREMX.H4.SCALAR_MARGIN" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.OT.GEN.1.26-28.SHARED_IMAGE" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.OT.GEN.1.1-3.EX_NIHILO" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE" rfl rfl rfl rfl rfl rfl rfl rfl,
    hFix "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY" rfl rfl rfl rfl rfl rfl rfl rfl]

/-- Slot classifier separating all 34 positions of `h3GridBits ++ gridPremStrings`
independently of the 8 Boolean choices, giving instant `Nodup` and membership
proofs without scanning all 256 masks. -/
private def gridSlot (s : String) : Nat :=
  match s with
  | "R.OT.EXOD.3.14.ASEITY" => 0
  | "R.OT.PS.22.1-2.UNANSWERED_ADDRESS" => 1
  | "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS" => 2
  | "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION" => 3
  | "R.PREMX.H4.SCALAR_MARGIN" => 4
  | "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN" => 5
  | "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS" => 6
  | "R.OT.GEN.1.26-28.SHARED_IMAGE" => 7
  | "R.OT.GEN.1.1-3.EX_NIHILO" => 8
  | "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING" => 9
  | "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY" => 10
  | "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE" => 11
  | "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY" => 12
  | "R.PREM.H1.PERSONAL_OWNER" => 13
  | "R.PREM.H2.SENSITIVE_NOSEEUM" => 14
  | "R.PREM.H2.RESOLUTION_OFFSETS_COST" => 15
  | "R.PREM.H4.VOLUNTARY_ONLY" => 16
  | "R.PREM.H4.UNIFORM_CAP" => 17
  | "R.PREM.H5.POSITIVE_RESERVE" => 18
  | "R.PREM.SAFE.STRENGTHENED" => 19
  | "R.PREM.ALLOC.BEARER_FLOOR" => 20
  | "R.PREM.ONT.WELLFOUNDED_GROUND" => 21
  | "R.PREM.ONT.CREATIVE_FREEDOM_L0" => 22
  | "R.PREM.ONT.NUMERICAL_CONTINUITY" => 23
  | "R.PREM.EPIST.LATENT_COPY_MIX" => 24
  | "R.PREM.AI.OPEN_STANDING" => 25
  | "R.ER.COL1.CREATOR_SUPREMACY" | "R.ER.COL1.WISDOM_FIRST_AGENT" => 26
  | "R.GA.JOHN1.CREATOR_LOGOS" | "R.GA.JOHN1.COMMISSIONED_AGENT" => 27
  | "R.ER.HEB1.ONTOLOGICAL_RADIANCE" | "R.ER.HEB1.APPOINTED_EXALTED_HEIR" => 28
  | "R.SYN.MARK.13.32.KENOSIS" | "R.SYN.MARK.13.32.AGENT" => 29
  | "R.SYN.MATT.24.36.KENOSIS" | "R.SYN.MATT.24.36.AGENT" => 30
  | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" | "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" => 31
  | "R.ER.REV5.JOINT_COSMIC_WORSHIP" | "R.ER.REV5.AGENT_CULTIC_EXCEPTION" => 32
  | "R.HIS.PLINY.DIVINE_WORSHIP" | "R.HIS.PLINY.EXALTED_AGENT" => 33
  | _ => 99

private theorem gridSlot_pairPick0 (b : Bool) : gridSlot (pairPick 0 b) = 26 := by cases b <;> rfl
private theorem gridSlot_pairPick1 (b : Bool) : gridSlot (pairPick 1 b) = 27 := by cases b <;> rfl
private theorem gridSlot_pairPick2 (b : Bool) : gridSlot (pairPick 2 b) = 28 := by cases b <;> rfl
private theorem gridSlot_pairPick3 (b : Bool) : gridSlot (pairPick 3 b) = 29 := by cases b <;> rfl
private theorem gridSlot_pairPick4 (b : Bool) : gridSlot (pairPick 4 b) = 30 := by cases b <;> rfl
private theorem gridSlot_pairPick5 (b : Bool) : gridSlot (pairPick 5 b) = 31 := by cases b <;> rfl
private theorem gridSlot_pairPick6 (b : Bool) : gridSlot (pairPick 6 b) = 32 := by cases b <;> rfl
private theorem gridSlot_pairPick7 (b : Bool) : gridSlot (pairPick 7 b) = 33 := by cases b <;> rfl

private theorem fastDedup_foldl_eq (acc xs : List String)
    (hDisj : ∀ x ∈ xs, x ∉ acc) (hNodup : xs.Nodup) :
    xs.foldl (init := acc) (fun a x => if a.contains x then a else a ++ [x]) = acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hNodup
    have ha : acc.contains a = false := by
      cases hc : acc.contains a with
      | false => rfl
      | true => exact (hDisj a List.mem_cons_self (List.contains_iff_mem.mp hc)).elim
    simp only [List.foldl_cons, ha, Bool.false_eq_true, ↓reduceIte]
    rw [ih (acc ++ [a]) (fun x hx hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hDisj x (List.mem_cons_of_mem a hx) h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hNodup.1 hx) hNodup.2]
    simp [List.append_assoc]

private theorem fastDedup_of_nodup {xs : List String} (h : xs.Nodup) :
    fastDedup xs = xs := by
  simpa [fastDedup] using fastDedup_foldl_eq [] xs (by simp) h

private def gridExpList (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List String :=
  if rev then (h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).reverse ++ gridPremStrings.reverse
  else h3GridBits b0 b1 b2 b3 b4 b5 b6 b7 ++ gridPremStrings

private theorem nodup_gridExpList (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7).Nodup := by
  apply List.Nodup.of_map gridSlot
  cases rev <;>
    simp only [gridExpList, h3GridBits, gridPremStrings, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      gridSlot_pairPick0, gridSlot_pairPick1, gridSlot_pairPick2, gridSlot_pairPick3,
      gridSlot_pairPick4, gridSlot_pairPick5, gridSlot_pairPick6, gridSlot_pairPick7,
      ↓reduceIte, Bool.false_eq_true] <;>
    decide

private def h3PairProj (j : Nat) (b : Bool) : PrimaryReadingProjection :=
  match fastProjOfReading (pairPick j b) with
  | pr :: _ => pr
  | [] =>
    { sourceReadingId := "", targetPremiseReadingId := "", strength := .supports,
      rationale := "", likelihoodFactor := 1, witnessStream := "" }

private theorem fastProj_pairPick0 (b : Bool) : fastProjOfReading (pairPick 0 b) = [h3PairProj 0 b] := by cases b <;> rfl
private theorem fastProj_pairPick1 (b : Bool) : fastProjOfReading (pairPick 1 b) = [h3PairProj 1 b] := by cases b <;> rfl
private theorem fastProj_pairPick2 (b : Bool) : fastProjOfReading (pairPick 2 b) = [h3PairProj 2 b] := by cases b <;> rfl
private theorem fastProj_pairPick3 (b : Bool) : fastProjOfReading (pairPick 3 b) = [h3PairProj 3 b] := by cases b <;> rfl
private theorem fastProj_pairPick4 (b : Bool) : fastProjOfReading (pairPick 4 b) = [h3PairProj 4 b] := by cases b <;> rfl
private theorem fastProj_pairPick5 (b : Bool) : fastProjOfReading (pairPick 5 b) = [h3PairProj 5 b] := by cases b <;> rfl
private theorem fastProj_pairPick6 (b : Bool) : fastProjOfReading (pairPick 6 b) = [h3PairProj 6 b] := by cases b <;> rfl
private theorem fastProj_pairPick7 (b : Bool) : fastProjOfReading (pairPick 7 b) = [h3PairProj 7 b] := by cases b <;> rfl

private theorem h3PairProj_expand_none (j : Nat) (b : Bool) (hj : j < 8) (cc : Bool) :
    (let pr := h3PairProj j b
     match pr.strength with
     | .entails => some pr.targetPremiseReadingId
     | .constrains => some pr.targetPremiseReadingId
     | .supports =>
       if isHinge3EvidenceTarget pr.targetPremiseReadingId ||
          isHinge3ClauseTarget pr.targetPremiseReadingId then none
       else if cc && pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES" then none
       else some pr.targetPremiseReadingId) = none := by
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> cases cc <;> rfl

private theorem fastExpand_h3GridBits_both (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    fastExpand (if rev then (h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).reverse
                else h3GridBits b0 b1 b2 b3 b4 b5 b6 b7) =
      gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hCopy : ∀ rs : List String,
      "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE" ∈ rs →
      (rs.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
        (rs.flatMap fastProjOfReading).any fun pr =>
          pr.strength == .constrains &&
          pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX") = true := by
    intro rs hMem
    rw [Bool.or_eq_true]
    right
    rw [List.any_eq_true]
    refine ⟨{ sourceReadingId := "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE",
              targetPremiseReadingId := "R.PREM.EPIST.LATENT_COPY_MIX",
              strength := .constrains,
              rationale := "Honore (1968) Synoptic Triple Tradition verbatim overlap (43.56% Mk-Mt, 33.49% Mk-Lk) constrains testimony aggregation to copy-dependence discounting.",
              likelihoodFactor := 1, witnessStream := "independent" },
      List.mem_flatMap.mpr ⟨"R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", hMem, by decide⟩,
      rfl⟩
  have hHonMem : "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE" ∈
      (if rev then (h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).reverse
       else h3GridBits b0 b1 b2 b3 b4 b5 b6 b7) := by
    cases rev <;> simp [h3GridBits]
  unfold fastExpand
  dsimp only
  rw [hCopy _ hHonMem]
  have hProjEq :
      (((if rev then (h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).reverse
         else h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).flatMap fastProjOfReading).filterMap fun pr =>
        match pr.strength with
        | .entails => some pr.targetPremiseReadingId
        | .constrains => some pr.targetPremiseReadingId
        | .supports =>
          if isHinge3EvidenceTarget pr.targetPremiseReadingId ||
             isHinge3ClauseTarget pr.targetPremiseReadingId then none
          else if true && pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES" then none
          else some pr.targetPremiseReadingId) =
      if rev then gridPremStrings.reverse else gridPremStrings := by
    cases rev <;>
      (simp only [h3GridBits, gridPremStrings, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil,
        fastProj_pairPick0, fastProj_pairPick1, fastProj_pairPick2, fastProj_pairPick3,
        fastProj_pairPick4, fastProj_pairPick5, fastProj_pairPick6, fastProj_pairPick7,
        ↓reduceIte, Bool.false_eq_true]
       dsimp only [fastProjOfReading]
       simp only [List.cons_append, List.nil_append, List.filterMap_cons, List.filterMap_nil,
        h3PairProj_expand_none 0 b0 (by decide) true,
        h3PairProj_expand_none 1 b1 (by decide) true,
        h3PairProj_expand_none 2 b2 (by decide) true,
        h3PairProj_expand_none 3 b3 (by decide) true,
        h3PairProj_expand_none 4 b4 (by decide) true,
        h3PairProj_expand_none 5 b5 (by decide) true,
        h3PairProj_expand_none 6 b6 (by decide) true,
        h3PairProj_expand_none 7 b7 (by decide) true]
       rfl)
  rw [hProjEq]
  have hAppendEq :
      (if rev then (h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).reverse else h3GridBits b0 b1 b2 b3 b4 b5 b6 b7) ++
        (if rev then gridPremStrings.reverse else gridPremStrings) =
      gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7 := by
    cases rev <;> rfl
  rw [hAppendEq]
  exact fastDedup_of_nodup (nodup_gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7)

private def h3OnlyProjs (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : List PrimaryReadingProjection :=
  let fwd := [h3PairProj 0 b0, h3PairProj 1 b1, h3PairProj 2 b2, h3PairProj 3 b3,
              h3PairProj 4 b4, h3PairProj 5 b5, h3PairProj 6 b6, h3PairProj 7 b7]
  if rev then fwd.reverse else fwd

private theorem h3PairProj_isPassage (j : Nat) (b : Bool) (hj : j < 8) :
    isHinge3PassageProjection (h3PairProj j b) = true := by
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl

private theorem h3PairProj_not_ep (j : Nat) (b : Bool) (hj : j < 8) :
    ((h3PairProj j b).strength == .supports &&
      ((h3PairProj j b).targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
       (h3PairProj j b).targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")) = false := by
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl

private theorem grid_exp_flatMap_h3P_and_ep (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let projs := (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7).flatMap fastProjOfReading
    projs.filter isHinge3PassageProjection = h3OnlyProjs rev b0 b1 b2 b3 b4 b5 b6 b7 ∧
    projs.filter isWeightedHinge3Projection =
      (h3OnlyProjs rev b0 b1 b2 b3 b4 b5 b6 b7).filter isWeightedHinge3Projection ∧
    (projs.filter fun pr =>
      pr.strength == .supports &&
      (pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
       pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")) = [] := by
  dsimp only
  have hPremNil : gridPremStrings.flatMap fastProjOfReading = [] ∧
      gridPremStrings.reverse.flatMap fastProjOfReading = [] := ⟨rfl, rfl⟩
  cases rev with
  | false =>
    simp only [gridExpList, Bool.false_eq_true, ↓reduceIte, List.flatMap_append, hPremNil.1,
      List.append_nil, h3GridBits, List.flatMap_cons, List.flatMap_nil,
      fastProj_pairPick0, fastProj_pairPick1, fastProj_pairPick2, fastProj_pairPick3,
      fastProj_pairPick4, fastProj_pairPick5, fastProj_pairPick6, fastProj_pairPick7]
    dsimp only [fastProjOfReading]
    simp only [List.cons_append, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [h3OnlyProjs, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
        h3PairProj_isPassage 0 b0 (by decide), h3PairProj_isPassage 1 b1 (by decide),
        h3PairProj_isPassage 2 b2 (by decide), h3PairProj_isPassage 3 b3 (by decide),
        h3PairProj_isPassage 4 b4 (by decide), h3PairProj_isPassage 5 b5 (by decide),
        h3PairProj_isPassage 6 b6 (by decide), h3PairProj_isPassage 7 b7 (by decide)]
      rfl
    · simp only [h3OnlyProjs, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]
      rfl
    · simp only [List.filter_cons, List.filter_nil,
        h3PairProj_not_ep 0 b0 (by decide), h3PairProj_not_ep 1 b1 (by decide),
        h3PairProj_not_ep 2 b2 (by decide), h3PairProj_not_ep 3 b3 (by decide),
        h3PairProj_not_ep 4 b4 (by decide), h3PairProj_not_ep 5 b5 (by decide),
        h3PairProj_not_ep 6 b6 (by decide), h3PairProj_not_ep 7 b7 (by decide)]
      rfl
  | true =>
    simp only [gridExpList, ↓reduceIte, hPremNil.2,
      List.append_nil, h3GridBits, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.flatMap_cons,
      fastProj_pairPick0, fastProj_pairPick1, fastProj_pairPick2, fastProj_pairPick3,
      fastProj_pairPick4, fastProj_pairPick5, fastProj_pairPick6, fastProj_pairPick7]
    dsimp only [fastProjOfReading]
    simp only [List.cons_append, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [h3OnlyProjs, ↓reduceIte, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.filter_cons, List.filter_nil,
        h3PairProj_isPassage 0 b0 (by decide), h3PairProj_isPassage 1 b1 (by decide),
        h3PairProj_isPassage 2 b2 (by decide), h3PairProj_isPassage 3 b3 (by decide),
        h3PairProj_isPassage 4 b4 (by decide), h3PairProj_isPassage 5 b5 (by decide),
        h3PairProj_isPassage 6 b6 (by decide), h3PairProj_isPassage 7 b7 (by decide)]
      rfl
    · simp only [h3OnlyProjs, ↓reduceIte, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.filter_cons, List.filter_nil]
      rfl
    · simp only [List.filter_cons, List.filter_nil,
        h3PairProj_not_ep 0 b0 (by decide), h3PairProj_not_ep 1 b1 (by decide),
        h3PairProj_not_ep 2 b2 (by decide), h3PairProj_not_ep 3 b3 (by decide),
        h3PairProj_not_ep 4 b4 (by decide), h3PairProj_not_ep 5 b5 (by decide),
        h3PairProj_not_ep 6 b6 (by decide), h3PairProj_not_ep 7 b7 (by decide)]
      rfl

private theorem h3PairProj_isWeighted (j : Nat) (b : Bool) (hj : j < 8) :
    isWeightedHinge3Projection (h3PairProj j b) =
      match j with
      | 3 | 4 | 5 => b
      | 6 => !b
      | _ => true := by
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl

private theorem discountedStreamWithModel_singleton (mdl : StreamDependenceModel) (c x : Rat)
    (hx : 0 < x) :
    discountedStreamWithModel mdl c [x] = x := by
  unfold discountedStreamWithModel
  have hNotLe : ¬ (x ≤ 0) := not_le.mpr hx
  simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_false hNotLe,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : 1 < x
  · have hNotLt : ¬ (x < 1) := not_lt.mpr h1.le
    simp [h1, hNotLt, discountedSameDirectionWithModel]
  · by_cases h2 : x < 1
    · simp [hx, h1, h2, discountedSameDirectionWithModel]
    · have hEq : x = 1 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [hEq, discountedSameDirectionWithModel]

private theorem reweight_h3_fields (m : Hinge3CalibrationMode) (b0 b1 b2 b7 : Bool) :
    (reweightHinge3Projection m (h3PairProj 0 b0)).witnessStream = "pauline" ∧
    (reweightHinge3Projection m (h3PairProj 0 b0)).likelihoodFactor = (if b0 then 3 / 13 else cCreateVal m) ∧
    (reweightHinge3Projection m (h3PairProj 1 b1)).witnessStream = "johannine" ∧
    (reweightHinge3Projection m (h3PairProj 1 b1)).likelihoodFactor = (if b1 then 3 / 13 else cCreateVal m) ∧
    (reweightHinge3Projection m (h3PairProj 2 b2)).witnessStream = "hebrews_catholic" ∧
    (reweightHinge3Projection m (h3PairProj 2 b2)).likelihoodFactor = (if b2 then 6 / 13 else cCreateVal m) ∧
    (reweightHinge3Projection m (h3PairProj 3 true)).witnessStream = "synoptic" ∧
    synopticPericopeKey (reweightHinge3Projection m (h3PairProj 3 true)).sourceReadingId = "synoptic:olivet_hour_saying" ∧
    (reweightHinge3Projection m (h3PairProj 3 true)).likelihoodFactor = 1 / 13 ∧
    (reweightHinge3Projection m (h3PairProj 4 true)).witnessStream = "synoptic" ∧
    synopticPericopeKey (reweightHinge3Projection m (h3PairProj 4 true)).sourceReadingId = "synoptic:olivet_hour_saying" ∧
    (reweightHinge3Projection m (h3PairProj 4 true)).likelihoodFactor = 1 / 13 ∧
    (reweightHinge3Projection m (h3PairProj 5 true)).witnessStream = "johannine" ∧
    (reweightHinge3Projection m (h3PairProj 5 true)).likelihoodFactor = 1 / 13 ∧
    (reweightHinge3Projection m (h3PairProj 6 false)).witnessStream = "revelation" ∧
    (reweightHinge3Projection m (h3PairProj 6 false)).likelihoodFactor = cCultVal m ∧
    (reweightHinge3Projection m (h3PairProj 7 b7)).witnessStream = "independent" ∧
    (reweightHinge3Projection m (h3PairProj 7 b7)).likelihoodFactor = (if b7 then 6 / 13 else cCultVal m) := by
  refine ⟨by cases m <;> cases b0 <;> decide +kernel,
    by cases m <;> cases b0 <;> decide +kernel,
    by cases m <;> cases b1 <;> decide +kernel,
    by cases m <;> cases b1 <;> decide +kernel,
    by cases m <;> cases b2 <;> decide +kernel,
    by cases m <;> cases b2 <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    by cases m <;> cases b7 <;> decide +kernel,
    by cases m <;> cases b7 <;> decide +kernel⟩

private theorem johannine_pair_eval (m : Hinge3CalibrationMode) (b1 : Bool) :
    let x : Rat := if b1 then 3 / 13 else cCreateVal m
    discountedStreamWithModel (hinge3StreamModel "johannine") (hinge3StreamCopyRate "johannine") [x, 1 / 13] =
      (if b1 then 21 / 988 else cCreateVal m * (1 / 13)) ∧
    discountedStreamWithModel (hinge3StreamModel "johannine") (hinge3StreamCopyRate "johannine") [1 / 13, x] =
      (if b1 then 21 / 988 else cCreateVal m * (1 / 13)) := by
  cases m <;> cases b1 <;> decide +kernel

private theorem synoptic_eval_exact :
    discountedStreamWithModel (hinge3StreamModel "synoptic") (hinge3StreamCopyRate "synoptic")
      [discountedStreamWithModel .sharedPericopeStar (empiricalIntraStreamCopyRate "synoptic_parallel") [1 / 13, 1 / 13]] =
      1917 / 50245 ∧
    discountedStreamWithModel (hinge3StreamModel "synoptic") (hinge3StreamCopyRate "synoptic")
      [discountedStreamWithModel .sharedPericopeStar (empiricalIntraStreamCopyRate "synoptic_parallel") [1 / 13]] =
      1 / 13 := by
  decide +kernel

private theorem pos_stream_scalars (m : Hinge3CalibrationMode) (b0 b1 b2 b7 : Bool) :
    0 < (if b0 then (3 / 13 : Rat) else cCreateVal m) ∧
    0 < (if b1 then (3 / 13 : Rat) else cCreateVal m) ∧
    0 < (if b2 then (6 / 13 : Rat) else cCreateVal m) ∧
    0 < cCultVal m ∧
    0 < (if b7 then (6 / 13 : Rat) else cCultVal m) := by
  refine ⟨by cases m <;> cases b0 <;> norm_num [cCreateVal],
    by cases m <;> cases b1 <;> norm_num [cCreateVal],
    by cases m <;> cases b2 <;> norm_num [cCreateVal],
    by cases m <;> norm_num [cCultVal],
    by cases m <;> cases b7 <;> norm_num [cCultVal]⟩

private theorem publicStreamFactors_h3Only_eq (rev : Bool) (m : Hinge3CalibrationMode)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    publicStreamFactors
      (((h3OnlyProjs rev b0 b1 b2 b3 b4 b5 b6 b7).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection m)) =
      if rev then fastStreamFactorsRevBits m b0 b1 b2 b3 b4 b5 b6 b7
      else fastStreamFactorsBits m b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hF := reweight_h3_fields m b0 b1 b2 b7
  rcases hF with ⟨hw0, hl0, hw1, hl1, hw2, hl2, hw3, hk3, hl3, hw4, hk4, hl4,
                  hw5, hl5, hw6, hl6, hw7, hl7⟩
  have hPos := pos_stream_scalars m b0 b1 b2 b7
  rcases hPos with ⟨hp0, hp1, hp2, hp6, hp7⟩
  have hJ := johannine_pair_eval m b1
  have hS := synoptic_eval_exact
  have hs0 := discountedStreamWithModel_singleton (hinge3StreamModel "pauline") (hinge3StreamCopyRate "pauline") _ hp0
  have hs1 := discountedStreamWithModel_singleton (hinge3StreamModel "johannine") (hinge3StreamCopyRate "johannine") _ hp1
  have hs2 := discountedStreamWithModel_singleton (hinge3StreamModel "hebrews_catholic") (hinge3StreamCopyRate "hebrews_catholic") _ hp2
  have hs6 := discountedStreamWithModel_singleton (hinge3StreamModel "revelation") (hinge3StreamCopyRate "revelation") _ hp6
  have hs7 := discountedStreamWithModel_singleton (hinge3StreamModel "independent") (hinge3StreamCopyRate "independent") _ hp7
  cases rev <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    simp (config := { decide := true }) only [h3OnlyProjs, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.filter_cons, List.filter_nil, List.map_cons,
      List.map_nil,
      h3PairProj_isWeighted 0 b0 (by decide), h3PairProj_isWeighted 1 b1 (by decide),
      h3PairProj_isWeighted 2 b2 (by decide), h3PairProj_isWeighted 7 b7 (by decide),
      publicStreamFactors, fastDedup, List.foldl_cons, List.foldl_nil,
      hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hk3, hk4,
      hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7,
      hs0, hs1, hs2, hs6, hs7, hJ.1, hJ.2, hS.1, hS.2,
      fastStreamFactorsBits, fastStreamFactorsRevBits, ↓reduceIte]

private theorem aggregateH3_grid_eq (rev : Bool) (m : Hinge3CalibrationMode) (i : Fin 256) :
    let rs := if rev then (h3GridReadings i).reverse else h3GridReadings i
    aggregateHinge3PrerogativeBF
      ((((fastExpand rs).flatMap fastProjOfReading).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection m)) = fastGridBF m i.val := by
  dsimp only
  rw [h3GridReadings_eq_bits i, fastExpand_h3GridBits_both]
  rw [(grid_exp_flatMap_h3P_and_ep rev _ _ _ _ _ _ _ _).2.1]
  rw [aggregateH3_eq_public, publicStreamFactors_h3Only_eq]
  cases rev with
  | false => rfl
  | true =>
    exact perm_discountedStreamLR defaultCrossStreamCommonSourceRate
      (fastStreamFactorsRevBits_perm m _ _ _ _ _ _ _ _)

/-- Exact closed-form non-H3 baseline `InterpretationProfile` produced by Pass 1
and Pass 2 of compilation for every grid mask (forward or reversed). -/
private def gridPass2Profile (pid lbl : String) (expRids : List String) : InterpretationProfile :=
  { profileId := pid
    profileLabel := lbl
    activeReadings := expRids
    hinge1Owner := .personalSource
    hinge2Mode := .mortalMarginal
    hinge2ObservedCostRatio := 1
    hinge2SightingRatio := 2
    hinge2ResolutionFactor := 1
    hinge3ExtraBits := 0
    hinge3CosmoBF := 1
    hinge3MiracleBF := 1
    hinge3PrerogativeBF := 1
    hinge4SealPolicy := .voluntaryOnly
    hinge4Dynamics := .uniformCap 1 2
    hinge4PermitsSeal := false
    hinge5Mode := .selectiveDomainLawful
    hinge5ReserveWeight := 1 / 2
    hinge5SelectiveCap := 1 / 2
    hinge5AnimalEpisodes := 10
    safeguarding := .strengthenedSuite
    allocation := .bearerFloorPreserving
    ontologyGround := .wellFoundedGround
    modalCreation := .creativeFreedomL0
    identityContinuity := .numericalContinuity
    testimonyDependence := .latentCopyMix
    aiStanding := .openStanding
    cosmoForecastBF := none
    signChannelBF := none }

private theorem applyInd_and_Rel_raw_noop (s : String) (hs : s ∈ gridRawStrings)
    (p : InterpretationProfile) :
    applyIndependentReading p s = p ∧ applyRelationalReading p s = p := by
  rw [gridRawStrings_eq_list] at hs
  simp only [gridRawStringsList, baselineRestorativeReadingsList,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

private theorem foldl_noop {α β : Type} (f : α → β → α) (xs : List β) (a : α)
    (h : ∀ x ∈ xs, ∀ z, f z x = z) : xs.foldl f a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self a]
    exact ih a (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem pairPick_mem_gridRaw (j : Nat) (b : Bool) (hj : j < 8) :
    pairPick j b ∈ gridRawStrings := by
  have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

private theorem h3GridBits_sub_raw (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    ∀ r ∈ h3GridBits b0 b1 b2 b3 b4 b5 b6 b7, r ∈ gridRawStrings := by
  intro r hr
  simp only [h3GridBits, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact pairPick_mem_gridRaw 0 b0 (by decide)
  · exact pairPick_mem_gridRaw 1 b1 (by decide)
  · exact pairPick_mem_gridRaw 2 b2 (by decide)
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact pairPick_mem_gridRaw 3 b3 (by decide)
  · exact pairPick_mem_gridRaw 4 b4 (by decide)
  · exact pairPick_mem_gridRaw 5 b5 (by decide)
  · exact pairPick_mem_gridRaw 6 b6 (by decide)
  · exact pairPick_mem_gridRaw 7 b7 (by decide)
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem pass2Base_grid_eq (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let expRids := gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7
    let seed : InterpretationProfile :=
      { neutralCalibrationBase with profileId := "test", profileLabel := "test", activeReadings := expRids }
    expRids.foldl applyRelationalReading (expRids.foldl applyIndependentReading seed) =
      gridPass2Profile "test" "test" expRids := by
  dsimp only
  have hSub := h3GridBits_sub_raw b0 b1 b2 b3 b4 b5 b6 b7
  have hSubRev : ∀ r ∈ (h3GridBits b0 b1 b2 b3 b4 b5 b6 b7).reverse, r ∈ gridRawStrings :=
    fun r hr => hSub r (List.mem_reverse.mp hr)
  cases rev with
  | false =>
    unfold gridExpList
    simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_append]
    rw [foldl_noop applyIndependentReading _ _ (fun x hx z => (applyInd_and_Rel_raw_noop x (hSub x hx) z).1)]
    rw [foldl_noop applyRelationalReading _ _ (fun x hx z => (applyInd_and_Rel_raw_noop x (hSub x hx) z).2)]
    rfl
  | true =>
    unfold gridExpList
    simp only [↓reduceIte, List.foldl_append]
    rw [foldl_noop applyIndependentReading _ _ (fun x hx z => (applyInd_and_Rel_raw_noop x (hSubRev x hx) z).1)]
    rw [foldl_noop applyRelationalReading _ _ (fun x hx z => (applyInd_and_Rel_raw_noop x (hSubRev x hx) z).2)]
    rfl

private theorem contains_rev_append (xs ys : List String) (r : String) :
    (xs.reverse ++ ys.reverse).contains r = (xs ++ ys).contains r := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem gridExpList_contains_irrel_rev (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (r : String) :
    (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7).contains r =
      (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r := by
  cases rev with
  | false => rfl
  | true => exact contains_rev_append _ _ r

private theorem gridExpList_slot_lt_34 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    ∀ s ∈ gridExpList false b0 b1 b2 b3 b4 b5 b6 b7, gridSlot s < 34 := by
  intro s hs
  have hMap : gridSlot s ∈ (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).map gridSlot :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  have hConst : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).map gridSlot =
      [0, 1, 2, 26, 27, 28, 3, 4, 5, 6, 7, 29, 30, 31, 32, 33, 8, 9, 10, 11, 12,
       13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := by
    simp only [gridExpList, Bool.false_eq_true, ↓reduceIte, h3GridBits, gridPremStrings,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      gridSlot_pairPick0, gridSlot_pairPick1, gridSlot_pairPick2, gridSlot_pairPick3,
      gridSlot_pairPick4, gridSlot_pairPick5, gridSlot_pairPick6, gridSlot_pairPick7]
    rfl
  rw [hConst] at hMap
  exact of_decide_eq_true (List.all_eq_true.mp (by decide :
    ([0, 1, 2, 26, 27, 28, 3, 4, 5, 6, 7, 29, 30, 31, 32, 33, 8, 9, 10, 11, 12,
      13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] : List Nat).all (fun n => decide (n < 34)) = true)
    (gridSlot s) hMap)

private theorem gridExpList_contains_slot99 (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (r : String)
    (h99 : gridSlot r = 99) :
    (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7).contains r = false := by
  rw [gridExpList_contains_irrel_rev]
  cases hc : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r with
  | false => rfl
  | true =>
    have hlt := gridExpList_slot_lt_34 b0 b1 b2 b3 b4 b5 b6 b7 r (List.contains_iff_mem.mp hc)
    rw [h99] at hlt
    omega

private theorem gridExpList_contains_pair_slot (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let e := gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7
    e.contains "R.SYN.MARK.13.32.AGENT" = b3 ∧
    e.contains "R.SYN.MATT.24.36.AGENT" = b4 ∧
    e.contains "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" = b5 ∧
    e.contains "R.ER.REV5.JOINT_COSMIC_WORSHIP" = !b6 ∧
    e.contains "R.HIS.PLINY.DIVINE_WORSHIP" = !b7 ∧
    e.contains "R.SYN.MARK.13.32.KENOSIS" = !b3 ∧
    e.contains "R.SYN.MATT.24.36.KENOSIS" = !b4 ∧
    e.contains "R.JA.JOHN14.ECONOMIC_SUBORDINATION" = !b5 := by
  dsimp only
  simp only [gridExpList_contains_irrel_rev]
  -- Direct case proof per pair slot using membership + slot mismatch
  have hCase : ∀ (r : String) (slot : Nat), gridSlot r = slot →
      (slot = 29 → r ≠ pairPick 3 b3 → (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r = false) ∧
      (slot = 30 → r ≠ pairPick 4 b4 → (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r = false) ∧
      (slot = 31 → r ≠ pairPick 5 b5 → (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r = false) ∧
      (slot = 32 → r ≠ pairPick 6 b6 → (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r = false) ∧
      (slot = 33 → r ≠ pairPick 7 b7 → (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r = false) := by
    intro r slot hsr
    have hElim : ∀ (s : String) (hs : s ∈ gridExpList false b0 b1 b2 b3 b4 b5 b6 b7),
        (gridSlot s = 29 → s = pairPick 3 b3) ∧
        (gridSlot s = 30 → s = pairPick 4 b4) ∧
        (gridSlot s = 31 → s = pairPick 5 b5) ∧
        (gridSlot s = 32 → s = pairPick 6 b6) ∧
        (gridSlot s = 33 → s = pairPick 7 b7) := by
      intro s hs
      simp only [gridExpList, Bool.false_eq_true, ↓reduceIte, h3GridBits, gridPremStrings,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        try simp only [gridSlot_pairPick0, gridSlot_pairPick1, gridSlot_pairPick2,
          gridSlot_pairPick3, gridSlot_pairPick4, gridSlot_pairPick5, gridSlot_pairPick6,
          gridSlot_pairPick7]
      all_goals refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      all_goals trivial
    refine ⟨fun hs29 hne => ?_, fun hs30 hne => ?_, fun hs31 hne => ?_,
            fun hs32 hne => ?_, fun hs33 hne => ?_⟩
    · cases hc : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r with
      | false => rfl
      | true => exact (hne ((hElim r (List.contains_iff_mem.mp hc)).1 (hsr.trans hs29))).elim
    · cases hc : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r with
      | false => rfl
      | true => exact (hne ((hElim r (List.contains_iff_mem.mp hc)).2.1 (hsr.trans hs30))).elim
    · cases hc : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r with
      | false => rfl
      | true => exact (hne ((hElim r (List.contains_iff_mem.mp hc)).2.2.1 (hsr.trans hs31))).elim
    · cases hc : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r with
      | false => rfl
      | true => exact (hne ((hElim r (List.contains_iff_mem.mp hc)).2.2.2.1 (hsr.trans hs32))).elim
    · cases hc : (gridExpList false b0 b1 b2 b3 b4 b5 b6 b7).contains r with
      | false => rfl
      | true => exact (hne ((hElim r (List.contains_iff_mem.mp hc)).2.2.2.2 (hsr.trans hs33))).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases b3 with
    | true => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | false => exact (hCase _ 29 rfl).1 rfl (by decide)
  · cases b4 with
    | true => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | false => exact (hCase _ 30 rfl).2.1 rfl (by decide)
  · cases b5 with
    | true => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | false => exact (hCase _ 31 rfl).2.2.1 rfl (by decide)
  · cases b6 with
    | false => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | true => exact (hCase _ 32 rfl).2.2.2.1 rfl (by decide)
  · cases b7 with
    | false => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | true => exact (hCase _ 33 rfl).2.2.2.2 rfl (by decide)
  · cases b3 with
    | false => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | true => exact (hCase _ 29 rfl).1 rfl (by decide)
  · cases b4 with
    | false => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | true => exact (hCase _ 30 rfl).2.1 rfl (by decide)
  · cases b5 with
    | false => exact List.contains_iff_mem.mpr (by simp [gridExpList, h3GridBits, pairPick])
    | true => exact (hCase _ 31 rfl).2.2.1 rfl (by decide)

private theorem grid_structural_symbolic (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let expRids := gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7
    let projs := expRids.flatMap fastProjOfReading
    let h3P := projs.filter isHinge3PassageProjection
    declaresAllContestedHinge3Passages expRids = true ∧
    (∀ pr ∈ h3P, pr.sourceReadingId ∈ gridSourceCheckStrings) ∧
    publicSamePassageConflictOn fastSourceId h3P = false ∧
    hasMutualExclusionFamilyConflict expRids = false ∧
    (projs.filter isWeightedHinge3Projection).isEmpty = false := by
  dsimp only
  have hCont := gridExpList_contains_pair_slot rev b0 b1 b2 b3 b4 b5 b6 b7
  rcases hCont with ⟨hcM3A, hcM4A, hcJ5A, hcR6C, hcP7C, hcM3K, hcM4K, hcJ5E⟩
  have hH3P := (grid_exp_flatMap_h3P_and_ep rev b0 b1 b2 b3 b4 b5 b6 b7).1
  have hH3W := (grid_exp_flatMap_h3P_and_ep rev b0 b1 b2 b3 b4 b5 b6 b7).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold declaresAllContestedHinge3Passages contestedHinge3Passages
    simp only [List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      hcM3K, hcM3A, hcM4K, hcM4A, hcJ5E, hcJ5A, Bool.or_false, Bool.and_true]
    cases b3 <;> cases b4 <;> cases b5 <;> rfl
  · intro pr hpr
    rw [hH3P] at hpr
    have hSrcMem : ∀ j b, j < 8 → (h3PairProj j b).sourceReadingId ∈ gridSourceCheckStrings := by
      intro j b hj
      have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide
    cases rev <;>
      simp only [h3OnlyProjs, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte,
        Bool.false_eq_true] at hpr <;>
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hSrcMem _ _ (by decide)
  · rw [hH3P]
    have hSid : ∀ j b, j < 8 → fastSourceId (h3PairProj j b).sourceReadingId =
        match j with
        | 0 => some "SRC.NT.COL.1.15-20"
        | 1 => some "SRC.NT.JOHN.1.1-18"
        | 2 => some "SRC.NT.HEB.1.1-4"
        | 3 => some "SRC.NT.SYN.MARK.13.32"
        | 4 => some "SRC.NT.SYN.MATT.24.36"
        | 5 => some "SRC.NT.JA.JOHN.14.15-28"
        | 6 => some "SRC.NT.REV.5.11-14"
        | _ => some "SRC.HIS.PLINY.EP.10.96" := by
      intro j b hj
      have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl
    unfold publicSamePassageConflictOn
    cases rev <;>
      simp only [h3OnlyProjs, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.length_cons, List.length_nil, List.filterMap_cons,
        List.filterMap_nil,
        hSid 0 b0 (by decide), hSid 1 b1 (by decide), hSid 2 b2 (by decide),
        hSid 3 b3 (by decide), hSid 4 b4 (by decide), hSid 5 b5 (by decide),
        hSid 6 b6 (by decide), hSid 7 b7 (by decide),
        ↓reduceIte, Bool.false_eq_true] <;>
      decide
  · unfold hasMutualExclusionFamilyConflict
    have hDedupEq : fastDedup (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7) =
        gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7 :=
      fastDedup_of_nodup (nodup_gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7)
    change (!(DDF.Sources.listNoDups ((fastDedup (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7)).filterMap
      mutuallyExclusiveReadingFamily))) = false
    rw [hDedupEq]
    have hFam : ∀ j b, j < 8 → mutuallyExclusiveReadingFamily (pairPick j b) =
        match j with
        | 3 => some "FAMILY.MARK.13.32.HOUR"
        | 4 => some "FAMILY.MATT.24.36.HOUR"
        | 5 => some "FAMILY.JOHN.14.28.SUBORDINATION"
        | 6 => some "FAMILY.REV.5.WORSHIP"
        | 7 => some "FAMILY.PLINY.10.96.WORSHIP"
        | _ => none := by
      intro j b hj
      have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl
    cases rev <;>
      simp only [gridExpList, h3GridBits, gridPremStrings, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.filterMap_cons, List.filterMap_nil,
        hFam 0 b0 (by decide), hFam 1 b1 (by decide), hFam 2 b2 (by decide),
        hFam 3 b3 (by decide), hFam 4 b4 (by decide), hFam 5 b5 (by decide),
        hFam 6 b6 (by decide), hFam 7 b7 (by decide),
        ↓reduceIte, Bool.false_eq_true] <;>
      decide
  · rw [hH3W]
    cases rev <;>
      simp only [h3OnlyProjs, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.filter_cons, List.filter_nil,
        h3PairProj_isWeighted 0 b0 (by decide), h3PairProj_isWeighted 7 b7 (by decide),
        ↓reduceIte, Bool.false_eq_true, List.isEmpty_cons]

private def gridDirectClauses (rev b3 b4 b5 b6 : Bool) : List Hinge3ClauseEntry :=
  let c3 : List Hinge3ClauseEntry :=
    if b3 then [] else [{ readingId := "R.SYN.MARK.13.32.KENOSIS", side := .creator,
                          scope := .passage "SRC.NT.SYN.MARK.13.32", grossBits := 3 }]
  let c4 : List Hinge3ClauseEntry :=
    if b4 then [] else [{ readingId := "R.SYN.MATT.24.36.KENOSIS", side := .creator,
                          scope := .passage "SRC.NT.SYN.MATT.24.36", grossBits := 3 }]
  let c5 : List Hinge3ClauseEntry :=
    if b5 then [] else [{ readingId := "R.JA.JOHN14.ECONOMIC_SUBORDINATION", side := .creator,
                          scope := .passage "SRC.NT.JA.JOHN.14.15-28", grossBits := 3 }]
  let c6 : List Hinge3ClauseEntry :=
    if b6 then [{ readingId := "R.ER.REV5.AGENT_CULTIC_EXCEPTION", side := .agent,
                  scope := .passage "SRC.NT.REV.5.11-14", grossBits := 3 }] else []
  if rev then c6 ++ c5 ++ c4 ++ c3 else c3 ++ c4 ++ c5 ++ c6

private theorem publicClauseEntries_grid_eq (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let expRids := gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7
    publicClauseEntries fastSourceId expRids (expRids.flatMap fastProjOfReading) =
      gridDirectClauses rev b3 b4 b5 b6 := by
  dsimp only
  unfold publicClauseEntries
  dsimp only
  have hDirPair : ∀ j b, j < 8 →
      ((match pairPick j b with
       | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
         [{ readingId := pairPick j b, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 }]
       | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
         [{ readingId := pairPick j b, side := .agent, scope := .globalSide, grossBits := 3 }]
       | "R.SYN.MARK.13.32.KENOSIS"
       | "R.SYN.MATT.24.36.KENOSIS"
       | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
         [{ readingId := pairPick j b, side := .creator, scope := publicPassageScopeOf fastSourceId (pairPick j b), grossBits := 3 }]
       | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
       | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
         [{ readingId := pairPick j b, side := .creator, scope := .globalSide, grossBits := 3 }]
       | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
       | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
       | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
       | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
       | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
       | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
         [{ readingId := pairPick j b, side := .agent, scope := publicPassageScopeOf fastSourceId (pairPick j b), grossBits := 3 }]
       | _ => []) : List Hinge3ClauseEntry) =
      match j with
      | 3 => if b then [] else [{ readingId := "R.SYN.MARK.13.32.KENOSIS", side := .creator,
                                  scope := .passage "SRC.NT.SYN.MARK.13.32", grossBits := 3 }]
      | 4 => if b then [] else [{ readingId := "R.SYN.MATT.24.36.KENOSIS", side := .creator,
                                  scope := .passage "SRC.NT.SYN.MATT.24.36", grossBits := 3 }]
      | 5 => if b then [] else [{ readingId := "R.JA.JOHN14.ECONOMIC_SUBORDINATION", side := .creator,
                                  scope := .passage "SRC.NT.JA.JOHN.14.15-28", grossBits := 3 }]
      | 6 => if b then [{ readingId := "R.ER.REV5.AGENT_CULTIC_EXCEPTION", side := .agent,
                          scope := .passage "SRC.NT.REV.5.11-14", grossBits := 3 }] else []
      | _ => [] := by
    intro j b hj
    have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> rfl
  have hDirEq :
      ((gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7).flatMap fun rid =>
        (match rid with
        | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
          [{ readingId := rid, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 }]
        | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
          [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
        | "R.SYN.MARK.13.32.KENOSIS"
        | "R.SYN.MATT.24.36.KENOSIS"
        | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
          [{ readingId := rid, side := .creator, scope := publicPassageScopeOf fastSourceId rid, grossBits := 3 }]
        | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
        | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
          [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
        | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
        | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
        | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
        | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
        | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
        | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
          [{ readingId := rid, side := .agent, scope := publicPassageScopeOf fastSourceId rid, grossBits := 3 }]
        | _ => [] : List Hinge3ClauseEntry)) = gridDirectClauses rev b3 b4 b5 b6 := by
    cases rev <;>
      simp only [gridExpList, gridDirectClauses, h3GridBits, gridPremStrings, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.flatMap_cons,
        List.flatMap_nil,
        hDirPair 0 b0 (by decide), hDirPair 1 b1 (by decide), hDirPair 2 b2 (by decide),
        hDirPair 3 b3 (by decide), hDirPair 4 b4 (by decide), hDirPair 5 b5 (by decide),
        hDirPair 6 b6 (by decide), hDirPair 7 b7 (by decide),
        ↓reduceIte, Bool.false_eq_true] <;>
      simp
  rw [hDirEq]
  have hExtraNone : ∀ (pr : PrimaryReadingProjection),
      pr ∈ (gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7).flatMap fastProjOfReading →
      ((if pr.strength == .supports && pr.targetPremiseReadingId == "R.PREM.H3.INCARNATION_PENALTY_BITS" then
        if (gridDirectClauses rev b3 b4 b5 b6).any (fun c => c.readingId == pr.sourceReadingId) then none
        else some ({ readingId := pr.sourceReadingId, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 } : Hinge3ClauseEntry)
      else if pr.strength == .supports && pr.targetPremiseReadingId == "R.PREM.H3.CREATOR_SHORTER_BITS" then
        if (gridDirectClauses rev b3 b4 b5 b6).any (fun c => c.readingId == pr.sourceReadingId) then none
        else some ({ readingId := pr.sourceReadingId, side := Hinge3ClauseSide.agent, scope := Hinge3ClauseScope.globalSide, grossBits := 3 } : Hinge3ClauseEntry)
      else none) : Option Hinge3ClauseEntry) = none := by
    intro pr hpr
    rcases List.mem_flatMap.mp hpr with ⟨s, hs, hprs⟩
    have hNoExtra : ∀ (j : Nat) (bj : Bool), j < 8 →
        (j = 3 → bj = b3) → (j = 4 → bj = b4) → (j = 5 → bj = b5) → (j = 6 → bj = b6) →
        let q := h3PairProj j bj
        ((if q.strength == .supports && q.targetPremiseReadingId == "R.PREM.H3.INCARNATION_PENALTY_BITS" then
          if (gridDirectClauses rev b3 b4 b5 b6).any (fun c => c.readingId == q.sourceReadingId) then none
          else some ({ readingId := q.sourceReadingId, side := Hinge3ClauseSide.creator, scope := Hinge3ClauseScope.globalSide, grossBits := 3 } : Hinge3ClauseEntry)
        else if q.strength == .supports && q.targetPremiseReadingId == "R.PREM.H3.CREATOR_SHORTER_BITS" then
          if (gridDirectClauses rev b3 b4 b5 b6).any (fun c => c.readingId == q.sourceReadingId) then none
          else some ({ readingId := q.sourceReadingId, side := Hinge3ClauseSide.agent, scope := Hinge3ClauseScope.globalSide, grossBits := 3 } : Hinge3ClauseEntry)
        else none) : Option Hinge3ClauseEntry) = none := by
      intro j bj hj h3 h4 h5 h6
      have hjCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases bj <;> rfl
      · cases bj <;> rfl
      · cases bj <;> rfl
      · rw [h3 rfl]; cases rev <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
      · rw [h4 rfl]; cases rev <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
      · rw [h5 rfl]; cases rev <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
      · rw [h6 rfl]; cases rev <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
      · cases bj <;> rfl
    have hsRaw : s ∈ h3GridBits b0 b1 b2 b3 b4 b5 b6 b7 := by
      cases rev with
      | false =>
        rcases List.mem_append.mp hs with h1 | h2
        · exact h1
        · have hEmpty : fastProjOfReading s = [] :=
            of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
              gridPremStrings.all (fun x => decide (fastProjOfReading x = [])) = true) s h2)
          rw [hEmpty] at hprs; exact nomatch hprs
      | true =>
        rcases List.mem_append.mp hs with h1 | h2
        · exact List.mem_reverse.mp h1
        · have hEmpty : fastProjOfReading s = [] :=
            of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
              gridPremStrings.all (fun x => decide (fastProjOfReading x = [])) = true) s (List.mem_reverse.mp h2))
          rw [hEmpty] at hprs; exact nomatch hprs
    simp only [h3GridBits, List.mem_cons, List.not_mem_nil, or_false] at hsRaw
    rcases hsRaw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (rw [fastProj_pairPick0] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 0 b0 (by decide) (by omega) (by omega) (by omega) (by omega))
      | (rw [fastProj_pairPick1] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 1 b1 (by decide) (by omega) (by omega) (by omega) (by omega))
      | (rw [fastProj_pairPick2] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 2 b2 (by decide) (by omega) (by omega) (by omega) (by omega))
      | (rw [fastProj_pairPick3] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 3 b3 (by decide) (fun _ => rfl) (by omega) (by omega) (by omega))
      | (rw [fastProj_pairPick4] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 4 b4 (by decide) (by omega) (fun _ => rfl) (by omega) (by omega))
      | (rw [fastProj_pairPick5] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 5 b5 (by decide) (by omega) (by omega) (fun _ => rfl) (by omega))
      | (rw [fastProj_pairPick6] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 6 b6 (by decide) (by omega) (by omega) (by omega) (fun _ => rfl))
      | (rw [fastProj_pairPick7] at hprs; simp at hprs; subst hprs;
          exact hNoExtra 7 b7 (by decide) (by omega) (by omega) (by omega) (by omega))
      | (simp [fastProjOfReading] at hprs; subst hprs; rfl)
  have hFilterMapNil : ∀ {α β : Type} (f : α → Option β) (xs : List α),
      (∀ x ∈ xs, f x = none) → xs.filterMap f = [] := by
    intro α β f xs h
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons, h a List.mem_cons_self]
      exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))
  rw [hFilterMapNil _ _ hExtraNone, List.append_nil]

private theorem publicNormalizeH3_grid_exact (rev b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    let expRids := gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7
    let projs := expRids.flatMap fastProjOfReading
    let h3G := publicNormalizeH3 fastSourceId expRids projs .standard .globalClause
    let h3P := publicNormalizeH3 fastSourceId expRids projs .standard .passageSpecific
    let surv : Bool := (b3 == b4 && b4 == b5) && !(b6 && !b7)
    let survP : Bool := b3 == b4
    h3G.hasDoubleCharge = !surv ∧
    h3G.creatorDoubleChargedPassages =
      (if !b3 || !b4 || !b5 then creatorContestedLimitationAgentReadings.filter expRids.contains else []) ∧
    h3G.agentDoubleChargedPassages =
      (if b6 then agentContestedWorshipCreatorReadings.filter expRids.contains else []) ∧
    h3P.hasDoubleCharge = !survP ∧
    h3P.creatorDoubleChargedPassages =
      (if b3 != b4 then (if b3 then ["R.SYN.MARK.13.32.AGENT"] else ["R.SYN.MATT.24.36.AGENT"]) else []) ∧
    h3P.agentDoubleChargedPassages = [] ∧
    h3G.hasNeutralBitsConflict = false ∧
    h3P.hasNeutralBitsConflict = false ∧
    h3G.netExtraBits = fastNetBitsBits b3 b4 b5 b6 ∧
    h3P.netExtraBits = fastNetBitsBits b3 b4 b5 b6 ∧
    (h3G.creatorClauseActive || h3G.agentClauseActive || (fastNetBitsBits b3 b4 b5 b6 == 0)) = true ∧
    (h3P.creatorClauseActive || h3P.agentClauseActive || (fastNetBitsBits b3 b4 b5 b6 == 0)) = true := by
  dsimp only
  unfold publicNormalizeH3
  dsimp only
  rw [publicClauseEntries_grid_eq]
  have hPair := gridExpList_contains_pair_slot rev b0 b1 b2 b3 b4 b5 b6 b7
  rcases hPair with ⟨hcM3A, hcM4A, hcJ5A, hcR6C, hcP7C, _, _, _⟩
  have hNeut := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.PREM.H3.NEUTRAL_BITS" rfl
  have hComm := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" rfl
  have hPrerog := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" rfl
  have hMatt28 := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE" rfl
  have hAlex := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS" rfl
  have hKef := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS" rfl
  have hMel := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY" rfl
  have hPoly := gridExpList_contains_slot99 rev b0 b1 b2 b3 b4 b5 b6 b7 "R.HISC.POLYCARP.WORSHIP_BOUNDARY" rfl
  simp only [hNeut, hComm, hPrerog, hMatt28, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    creatorContestedLimitationAgentReadings, agentContestedWorshipCreatorReadings,
    List.filter_cons, List.filter_nil, hcM3A, hcM4A, hcJ5A, hcR6C, hcP7C, hAlex, hKef, hMel, hPoly,
    fastSourceId, synopticSourcePericopeKey]
  cases rev <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem publicNormalizeH3_mode_fields (expRids : List String)
    (projs : List PrimaryReadingProjection) (m : Hinge3CalibrationMode)
    (cm : Hinge3ClauseAccountingMode) :
    let a := publicNormalizeH3 fastSourceId expRids projs m cm
    let b := publicNormalizeH3 fastSourceId expRids projs .standard cm
    a.hasDoubleCharge = b.hasDoubleCharge ∧
    a.creatorDoubleChargedPassages = b.creatorDoubleChargedPassages ∧
    a.agentDoubleChargedPassages = b.agentDoubleChargedPassages ∧
    a.hasNeutralBitsConflict = b.hasNeutralBitsConflict ∧
    a.netExtraBits = b.netExtraBits ∧
    a.creatorClauseActive = b.creatorClauseActive ∧
    a.agentClauseActive = b.agentClauseActive := by
  cases cm <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readingMatchesPremise_gridPass2_update
    (pid lbl : String) (rids : List String) (eb : Int) (bf : Rat)
    (hm : Hinge3CalibrationMode) (hcm : Hinge3ClauseAccountingMode)
    (hcf : Hinge3CodeFamily) (cg ag : Nat) (r : String)
    (hNotH3 : r ≠ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" ∧
              r ≠ "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" ∧
              r ≠ "R.PREM.H3.NEUTRAL_BITS" ∧
              r ≠ "R.PREM.H3.INCARNATION_PENALTY_BITS" ∧
              r ≠ "R.PREM.H3.CREATOR_SHORTER_BITS") :
    readingMatchesPremise
      { gridPass2Profile pid lbl rids with
        hinge3ExtraBits := eb
        hinge3PrerogativeBF := bf
        hinge3CalibrationMode := hm
        hinge3ClauseAccountingMode := hcm
        hinge3CodeFamily := hcf
        hinge3CreatorGrossBits := cg
        hinge3AgentGrossBits := ag } r =
    readingMatchesPremise (gridPass2Profile "test" "test" []) r := by
  unfold readingMatchesPremise
  split <;> simp_all [gridPass2Profile, hinge2CombinedFactor]

private theorem grid_univ_consistency_once :
    gridUniverse.all (fun s =>
      readingMatchesPremise (gridPass2Profile "test" "test" []) s &&
      !([ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
        , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
        , "R.PREM.H3.NEUTRAL_BITS"
        , "R.PREM.H3.INCARNATION_PENALTY_BITS"
        , "R.PREM.H3.CREATOR_SHORTER_BITS" ].contains s)) = true ∧
    gridUniverse.all (fun s =>
      (fastProjOfReading s).all fun pr =>
        match pr.strength with
        | .entails | .constrains =>
          readingMatchesPremise (gridPass2Profile "test" "test" []) pr.targetPremiseReadingId &&
          !([ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
            , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
            , "R.PREM.H3.NEUTRAL_BITS"
            , "R.PREM.H3.INCARNATION_PENALTY_BITS"
            , "R.PREM.H3.CREATOR_SHORTER_BITS" ].contains pr.targetPremiseReadingId)
        | .supports =>
          isHinge3EvidenceTarget pr.targetPremiseReadingId ||
          isHinge3ClauseTarget pr.targetPremiseReadingId ||
          (readingMatchesPremise (gridPass2Profile "test" "test" []) pr.targetPremiseReadingId &&
           !([ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
             , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
             , "R.PREM.H3.NEUTRAL_BITS"
             , "R.PREM.H3.INCARNATION_PENALTY_BITS"
             , "R.PREM.H3.CREATOR_SHORTER_BITS" ].contains pr.targetPremiseReadingId))) = true ∧
    gridUniverse.all (fun s =>
      [Hinge3CalibrationMode.standard, .instrumentalCreation, .instrumentalAndBroadCult].all fun m =>
        !(((fastProjOfReading s).filter isWeightedHinge3Projection).map (reweightHinge3Projection m)).any
          (fun pr => decide (pr.likelihoodFactor ≤ 0))) = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem not_in_h3_list_implies {r : String}
    (h : ([ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
          , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
          , "R.PREM.H3.NEUTRAL_BITS"
          , "R.PREM.H3.INCARNATION_PENALTY_BITS"
          , "R.PREM.H3.CREATOR_SHORTER_BITS" ].contains r) = false) :
    r ≠ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" ∧
    r ≠ "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" ∧
    r ≠ "R.PREM.H3.NEUTRAL_BITS" ∧
    r ≠ "R.PREM.H3.INCARNATION_PENALTY_BITS" ∧
    r ≠ "R.PREM.H3.CREATOR_SHORTER_BITS" := by
  have hNotMem : r ∉ [ "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
                     , "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
                     , "R.PREM.H3.NEUTRAL_BITS"
                     , "R.PREM.H3.INCARNATION_PENALTY_BITS"
                     , "R.PREM.H3.CREATOR_SHORTER_BITS" ] := by
    intro hm
    have hc := List.contains_iff_mem.mpr hm
    rw [h] at hc
    exact nomatch hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotMem
  exact ⟨hNotMem.1, hNotMem.2.1, hNotMem.2.2.1, hNotMem.2.2.2.1, hNotMem.2.2.2.2⟩

private theorem grid_compile_exact_profile (i : Fin 256) (rev : Bool)
    (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) :
    let rs := if rev then (h3GridReadings i).reverse else h3GridReadings i
    if h3ModeSurvives cm i = false then
      ∃ cd ad : List String,
        cd = (match cm with
          | .globalClause =>
            if !i.val.testBit 3 || !i.val.testBit 4 || !i.val.testBit 5 then
              creatorContestedLimitationAgentReadings.filter (fastExpand (h3GridReadings i)).contains
            else []
          | .passageSpecific =>
            if i.val.testBit 3 != i.val.testBit 4 then
              (if i.val.testBit 3 then ["R.SYN.MARK.13.32.AGENT"] else ["R.SYN.MATT.24.36.AGENT"])
            else []) ∧
        ad = (match cm with
          | .globalClause =>
            if i.val.testBit 6 then
              agentContestedWorshipCreatorReadings.filter (fastExpand (h3GridReadings i)).contains
            else []
          | .passageSpecific => []) ∧
        compileCertifiedProfileFromReadings "test" "test" rs standardPhilologyDossiers m cm =
          .error s!"Profile `test` double-charges a Hinge 3 MDL clause across contested passages (creator={String.intercalate ", " cd}; agent={String.intercalate ", " ad})."
    else
      ∃ p : InterpretationProfile,
        compileCertifiedProfileFromReadings "test" "test" rs standardPhilologyDossiers m cm = .ok p ∧
        p.isUnsatOrInvalid = false ∧
        p.hinge3CosmoBF = 1 ∧
        p.hinge3MiracleBF = 1 ∧
        p.hinge3ExtraBits = fastNetBits i.val ∧
        p.hinge3PrerogativeBF = fastGridBF m i.val := by
  dsimp only
  set b0 := i.val.testBit 0
  set b1 := i.val.testBit 1
  set b2 := i.val.testBit 2
  set b3 := i.val.testBit 3
  set b4 := i.val.testBit 4
  set b5 := i.val.testBit 5
  set b6 := i.val.testBit 6
  set b7 := i.val.testBit 7
  have hGrid : h3GridReadings i = h3GridBits b0 b1 b2 b3 b4 b5 b6 b7 := h3GridReadings_eq_bits i
  set rs := if rev then (h3GridReadings i).reverse else h3GridReadings i
  have hExpEq : fastExpand rs = gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7 := by
    change fastExpand (if rev then (h3GridReadings i).reverse else h3GridReadings i) = _
    rw [hGrid]
    exact fastExpand_h3GridBits_both rev b0 b1 b2 b3 b4 b5 b6 b7
  have hExpFwd : fastExpand (h3GridReadings i) = gridExpList false b0 b1 b2 b3 b4 b5 b6 b7 := by
    rw [hGrid]
    exact fastExpand_h3GridBits_both false b0 b1 b2 b3 b4 b5 b6 b7
  have hRsRaw : ∀ r ∈ rs, r ∈ gridRawStrings := by
    intro r hr
    change r ∈ (if rev then (h3GridReadings i).reverse else h3GridReadings i) at hr
    rw [hGrid] at hr
    cases rev with
    | false => exact h3GridBits_sub_raw b0 b1 b2 b3 b4 b5 b6 b7 r hr
    | true => exact h3GridBits_sub_raw b0 b1 b2 b3 b4 b5 b6 b7 r (List.mem_reverse.mp hr)
  have hExpUniv : ∀ r ∈ gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7, r ∈ gridUniverse := by
    intro r hr
    unfold gridUniverse
    cases rev with
    | false =>
      rcases List.mem_append.mp hr with h1 | h2
      · exact List.mem_append_left _ (h3GridBits_sub_raw b0 b1 b2 b3 b4 b5 b6 b7 r h1)
      · exact List.mem_append_right _ h2
    | true =>
      rcases List.mem_append.mp hr with h1 | h2
      · exact List.mem_append_left _ (h3GridBits_sub_raw b0 b1 b2 b3 b4 b5 b6 b7 r (List.mem_reverse.mp h1))
      · exact List.mem_append_right _ (List.mem_reverse.mp h2)
  have hRsCons : ∃ a b rest, rs = a :: b :: rest := by
    have hLen : rs.length = 21 := by
      change (if rev then (h3GridReadings i).reverse else h3GridReadings i).length = 21
      rw [hGrid]
      cases rev <;> simp [h3GridBits]
    cases hrs : rs with
    | nil => simp [hrs] at hLen
    | cons a l =>
      cases hl : l with
      | nil => simp [hrs, hl] at hLen
      | cons b rest => exact ⟨a, b, rest, rfl⟩
  have hStruct := grid_structural_symbolic rev b0 b1 b2 b3 b4 b5 b6 b7
  rcases hStruct with ⟨hCont, hSrcAll, hNoSame, hNoFam, hWNonempty⟩
  have hEpEmpty := (grid_exp_flatMap_h3P_and_ep rev b0 b1 b2 b3 b4 b5 b6 b7).2.2
  have hNorm := publicNormalizeH3_grid_exact rev b0 b1 b2 b3 b4 b5 b6 b7
  rcases hNorm with ⟨hDCG, hCDG, hADG, hDCP, hCDP, hADP, hNoNG, hNoNP, hBitsG, hBitsP, hActG, hActP⟩
  set expRids := gridExpList rev b0 b1 b2 b3 b4 b5 b6 b7
  set projs := expRids.flatMap fastProjOfReading
  rcases hRsCons with ⟨a, b, rest, hrsEq⟩
  have hCompEq :
      compileCertifiedProfileFromReadings "test" "test" rs standardPhilologyDossiers m cm =
        publicCompileTail "test" "test" expRids projs fastSourceId m cm := by
    have hCE := compileCertified_eq_fast "test" "test" a b rest
      (by intro r hr; rw [← hrsEq] at hr; exact gridRaw_sub_alignedRaw (hRsRaw r hr))
      (by intro r hr; rw [← hrsEq, hExpEq] at hr; exact gridUniverse_sub_alignedUniverse (hExpUniv r hr))
      (by rw [← hrsEq, hExpEq]; exact hCont)
      (by intro pr hpr; rw [← hrsEq, hExpEq] at hpr; exact hSrcAll pr hpr)
      (by rw [← hrsEq, hExpEq]; exact hEpEmpty)
      m cm
    rw [← hrsEq, hExpEq] at hCE
    exact hCE
  rw [hCompEq]
  unfold publicCompileTail
  dsimp only
  rw [hNoSame, hNoFam, hCont]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  have hModeEq := publicNormalizeH3_mode_fields expRids projs m cm
  by_cases hRej : h3ModeSurvives cm i = false
  · rw [ite_eq_left hRej]
    have hPre : toString "Profile `" ++ toString "test" ++
        toString "` double-charges a Hinge 3 MDL clause across contested passages (creator=" =
        toString "Profile `test` double-charges a Hinge 3 MDL clause across contested passages (creator=" := rfl
    cases cm with
    | globalClause =>
      have hNotSurv : h3GlobalClauseSurvives i = false := hRej
      have hDCHold : (publicNormalizeH3 fastSourceId expRids projs m .globalClause).hasDoubleCharge = true := by
        rw [hModeEq.1, hDCG]
        change (!h3GlobalClauseSurvives i) = true
        rw [hNotSurv]; rfl
      rw [hDCHold]
      simp only [↓reduceIte]
      have hFilterEq :
          creatorContestedLimitationAgentReadings.filter expRids.contains =
            creatorContestedLimitationAgentReadings.filter (fastExpand (h3GridReadings i)).contains ∧
          agentContestedWorshipCreatorReadings.filter expRids.contains =
            agentContestedWorshipCreatorReadings.filter (fastExpand (h3GridReadings i)).contains := by
        rw [hExpFwd]
        exact ⟨list_filter_eq_of_eq_on _ _ _ (fun r _ => gridExpList_contains_irrel_rev rev b0 b1 b2 b3 b4 b5 b6 b7 r),
               list_filter_eq_of_eq_on _ _ _ (fun r _ => gridExpList_contains_irrel_rev rev b0 b1 b2 b3 b4 b5 b6 b7 r)⟩
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hModeEq.2.1, hModeEq.2.2.1, hCDG, hADG, hFilterEq.1, hFilterEq.2, hPre]
    | passageSpecific =>
      have hNotSurv : h3PassageSpecificSurvives i = false := hRej
      have hDCHold : (publicNormalizeH3 fastSourceId expRids projs m .passageSpecific).hasDoubleCharge = true := by
        rw [hModeEq.1, hDCP]
        change (!h3PassageSpecificSurvives i) = true
        rw [hNotSurv]; rfl
      rw [hDCHold]
      simp only [↓reduceIte]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hModeEq.2.1, hModeEq.2.2.1, hCDP, hADP, hPre]
  · rw [ite_eq_right hRej]
    have hSurv : h3ModeSurvives cm i = true := by
      cases hs : h3ModeSurvives cm i with
      | true => rfl
      | false => exact (hRej hs).elim
    have hNoDC : (publicNormalizeH3 fastSourceId expRids projs m cm).hasDoubleCharge = false := by
      rw [hModeEq.1]
      cases cm with
      | globalClause =>
        rw [hDCG]
        change (!h3GlobalClauseSurvives i) = false
        rw [show h3GlobalClauseSurvives i = true from hSurv]; rfl
      | passageSpecific =>
        rw [hDCP]
        change (!h3PassageSpecificSurvives i) = false
        rw [show h3PassageSpecificSurvives i = true from hSurv]; rfl
    have hNoNeut : (publicNormalizeH3 fastSourceId expRids projs m cm).hasNeutralBitsConflict = false := by
      rw [hModeEq.2.2.2.1]
      cases cm <;> assumption
    have hBitsEq : (publicNormalizeH3 fastSourceId expRids projs m cm).netExtraBits = fastNetBits i.val := by
      rw [hModeEq.2.2.2.2.1]
      cases cm <;> assumption
    have hActOrZero : (publicNormalizeH3 fastSourceId expRids projs m cm).creatorClauseActive = true ∨
        (publicNormalizeH3 fastSourceId expRids projs m cm).agentClauseActive = true ∨
        fastNetBits i.val = 0 := by
      rw [hModeEq.2.2.2.2.2.1, hModeEq.2.2.2.2.2.2]
      cases cm with
      | globalClause => simpa [fastNetBits, Bool.or_eq_true, or_assoc] using hActG
      | passageSpecific => simpa [fastNetBits, Bool.or_eq_true, or_assoc] using hActP
    have hPosLR : ((projs.filter isWeightedHinge3Projection).map (reweightHinge3Projection m)).any
        (fun pr => decide (pr.likelihoodFactor ≤ 0)) = false := by
      cases hAny : ((projs.filter isWeightedHinge3Projection).map (reweightHinge3Projection m)).any
          (fun pr => decide (pr.likelihoodFactor ≤ 0)) with
      | false => rfl
      | true =>
        exfalso
        rcases List.any_eq_true.mp hAny with ⟨q, hqMem, hqLe⟩
        rcases List.mem_map.mp hqMem with ⟨pr, hprFilt, rfl⟩
        rcases List.mem_filter.mp hprFilt with ⟨hprProjs, hprW⟩
        rcases List.mem_flatMap.mp hprProjs with ⟨s, hsExp, hprS⟩
        have hsU := hExpUniv s hsExp
        have hChkS := List.all_eq_true.mp grid_univ_consistency_once.2.2 s hsU
        have hChkM := List.all_eq_true.mp hChkS m (by cases m <;> simp)
        have hNotAny : (((fastProjOfReading s).filter isWeightedHinge3Projection).map
            (reweightHinge3Projection m)).any (fun x => decide (x.likelihoodFactor ≤ 0)) = false := by
          simpa using hChkM
        have hInSub : reweightHinge3Projection m pr ∈
            ((fastProjOfReading s).filter isWeightedHinge3Projection).map (reweightHinge3Projection m) :=
          List.mem_map.mpr ⟨pr, List.mem_filter.mpr ⟨hprS, hprW⟩, rfl⟩
        have hTrueAny : (((fastProjOfReading s).filter isWeightedHinge3Projection).map
            (reweightHinge3Projection m)).any (fun x => decide (x.likelihoodFactor ≤ 0)) = true :=
          List.any_eq_true.mpr ⟨reweightHinge3Projection m pr, hInSub, hqLe⟩
        rw [hNotAny] at hTrueAny
        exact nomatch hTrueAny
    rw [hNoDC, hNoNeut, hPosLR]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hPass2Eq := pass2Base_grid_eq rev b0 b1 b2 b3 b4 b5 b6 b7
    have hBFEq :
        aggregateHinge3PrerogativeBF ((projs.filter isWeightedHinge3Projection).map (reweightHinge3Projection m)) =
          fastGridBF m i.val := by
      have h := aggregateH3_grid_eq rev m i
      dsimp only at h
      rw [hExpEq] at h
      exact h
    have hBFPos : 0 < fastGridBF m i.val := (fastGridBF_pos_and_verdict m i).1
    set h3Acct := publicNormalizeH3 fastSourceId expRids projs m cm
    set h3Projs := (projs.filter isWeightedHinge3Projection).map (reweightHinge3Projection m)
    set pass2 := publicFinalizeH3 (expRids.foldl applyRelationalReading (expRids.foldl applyIndependentReading
      { neutralCalibrationBase with profileId := "test", profileLabel := "test", activeReadings := expRids }))
      h3Acct h3Projs
    have hPass2Bits : pass2.hinge3ExtraBits = fastNetBits i.val := by
      change (if h3Acct.creatorClauseActive || h3Acct.agentClauseActive then h3Acct.netExtraBits
        else (expRids.foldl applyRelationalReading (expRids.foldl applyIndependentReading _)).hinge3ExtraBits) = fastNetBits i.val
      rw [hPass2Eq]
      rcases hActOrZero with h1 | h2 | h0
      · simp [h1, hBitsEq]
      · simp [h2, hBitsEq]
      · split_ifs <;> simp [hBitsEq, h0, gridPass2Profile]
    have hPass2BF : pass2.hinge3PrerogativeBF = fastGridBF m i.val := by
      have hNeEmpty : h3Projs.isEmpty = false := by
        simp [h3Projs, hWNonempty]
      change (if h3Projs.isEmpty then _ else aggregateHinge3PrerogativeBF h3Projs) = fastGridBF m i.val
      rw [hNeEmpty]
      exact hBFEq
    have hPass2Struct :
        pass2 =
          { gridPass2Profile "test" "test" expRids with
            hinge3ExtraBits := pass2.hinge3ExtraBits
            hinge3PrerogativeBF := pass2.hinge3PrerogativeBF
            hinge3CalibrationMode := h3Acct.calibrationMode
            hinge3ClauseAccountingMode := h3Acct.clauseAccountingMode
            hinge3CodeFamily := h3Acct.codeFamily
            hinge3CreatorGrossBits := h3Acct.creatorGrossBits
            hinge3AgentGrossBits := h3Acct.agentGrossBits } := by
      dsimp only [pass2, publicFinalizeH3]
      rw [hPass2Eq]
    have hDomValid : profileDomainsValid pass2 = true := by
      rw [hPass2Struct, hPass2BF]
      unfold profileDomainsValid gridPass2Profile
      dsimp only
      simp [hBFPos]
      norm_num [ResistanceDynamics.isValid]
    have hExpAllMatch : expRids.all (readingMatchesPremise pass2) = true := by
      refine List.all_eq_true.mpr fun r hr => ?_
      have hU := List.all_eq_true.mp grid_univ_consistency_once.1 r (hExpUniv r hr)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
      rw [hPass2Struct, readingMatchesPremise_gridPass2_update _ _ _ _ _ _ _ _ _ _ _
        (not_in_h3_list_implies hU.2)]
      exact hU.1
    have hProjAllMatch :
        projs.all (publicProjMatches pass2 h3Acct.netExtraBits
          (expRids.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
            projs.any fun pr => pr.strength == .constrains &&
              pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX")) = true := by
      refine List.all_eq_true.mpr fun pr hpr => ?_
      rcases List.mem_flatMap.mp hpr with ⟨s, hsExp, hprS⟩
      have hU := List.all_eq_true.mp (List.all_eq_true.mp grid_univ_consistency_once.2.1 s (hExpUniv s hsExp)) pr hprS
      unfold publicProjMatches
      rw [hBitsEq]
      cases hst : pr.strength with
      | entails =>
        simp only [hst, Bool.and_eq_true, Bool.not_eq_true'] at hU
        rw [hPass2Struct, readingMatchesPremise_gridPass2_update _ _ _ _ _ _ _ _ _ _ _
          (not_in_h3_list_implies hU.2)]
        exact hU.1
      | constrains =>
        simp only [hst, Bool.and_eq_true, Bool.not_eq_true'] at hU
        rw [hPass2Struct, readingMatchesPremise_gridPass2_update _ _ _ _ _ _ _ _ _ _ _
          (not_in_h3_list_implies hU.2)]
        exact hU.1
      | supports =>
        simp only [hst] at hU
        by_cases hEv : isHinge3EvidenceTarget pr.targetPremiseReadingId = true
        · simp [hEv, hPass2BF, hBFPos]
        · by_cases hCl : isHinge3ClauseTarget pr.targetPremiseReadingId = true
          · simp [hEv, hCl, hPass2Bits]
          · simp only [hEv, hCl, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hU
            simp only [hEv, hCl, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · rfl
            · rw [hPass2Struct, readingMatchesPremise_gridPass2_update _ _ _ _ _ _ _ _ _ _ _
                (not_in_h3_list_implies hU.2)]
              exact hU.1
    have hConsTrue : publicConsistentCore fastSourceId pass2 expRids projs
        (projs.filter isHinge3PassageProjection) h3Projs h3Acct true = true := by
      unfold publicConsistentCore
      dsimp only
      rw [hDomValid, hNoSame, hEpEmpty, hNoFam, hNoDC, hNoNeut, hExpAllMatch, hProjAllMatch]
      rfl
    have hNotUnsat : pass2.isUnsatOrInvalid = false := by
      rw [hPass2Struct]
      unfold gridPass2Profile
      norm_num [InterpretationProfile.isUnsatOrInvalid,
        InterpretationProfile.nonHinge3DomainsValid, ResistanceDynamics.isValid]
    rw [hConsTrue]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨pass2, rfl, hNotUnsat, by rw [hPass2Struct]; rfl,
      by rw [hPass2Struct]; rfl, hPass2Bits, hPass2BF⟩

/-- Exact closed-form evaluation of `h3GridOutcome m cm` on both forward and
reversed grid reading lists for every mask `i : Fin 256`, every calibration
mode `m`, and every clause-accounting mode `cm`. -/
private theorem h3GridOutcome_exact (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (i : Fin 256) (rev : Bool) :
    let rs := if rev then (h3GridReadings i).reverse else h3GridReadings i
    if h3ModeSurvives cm i = false then
      ∃ cd ad : List String,
        cd = (match cm with
          | .globalClause =>
            if !i.val.testBit 3 || !i.val.testBit 4 || !i.val.testBit 5 then
              creatorContestedLimitationAgentReadings.filter (fastExpand (h3GridReadings i)).contains
            else []
          | .passageSpecific =>
            if i.val.testBit 3 != i.val.testBit 4 then
              (if i.val.testBit 3 then ["R.SYN.MARK.13.32.AGENT"] else ["R.SYN.MATT.24.36.AGENT"])
            else []) ∧
        ad = (match cm with
          | .globalClause =>
            if i.val.testBit 6 then
              agentContestedWorshipCreatorReadings.filter (fastExpand (h3GridReadings i)).contains
            else []
          | .passageSpecific => []) ∧
        h3GridOutcome m cm rs =
          .error s!"Profile `test` double-charges a Hinge 3 MDL clause across contested passages (creator={String.intercalate ", " cd}; agent={String.intercalate ", " ad})."
    else
      h3GridOutcome m cm rs =
        .ok (if (creatorBitmask m).testBit i.val then .creatorFavored else .commissionedAgentFavored,
             fastGridOdds m i.val) := by
  dsimp only
  have hProf := grid_compile_exact_profile i rev m cm
  dsimp only at hProf
  by_cases hRej : h3ModeSurvives cm i = false
  · rw [ite_eq_left hRej]
    rw [ite_eq_left hRej] at hProf
    rcases hProf with ⟨cd, ad, hcd, had, hErr⟩
    exact ⟨cd, ad, hcd, had, by unfold h3GridOutcome; rw [hErr]⟩
  · rw [ite_eq_right hRej]
    rw [ite_eq_right hRej] at hProf
    rcases hProf with ⟨p, hOk, hValid, hCos, hMir, hBits, hBF⟩
    unfold h3GridOutcome
    rw [hOk]
    have hOdds : hinge3PosteriorOdds p = fastGridOdds m i.val := by
      unfold hinge3PosteriorOdds fastGridOdds
      rw [hCos, hMir, hBF, hBits]
      simp
    have hPosAndVerdict := fastGridBF_pos_and_verdict m i
    have hBFPos : 0 < p.hinge3PrerogativeBF := by rw [hBF]; exact hPosAndVerdict.1
    have hEval : (evalHinge3 p).status =
        if (creatorBitmask m).testBit i.val then .creatorFavored else .commissionedAgentFavored := by
      unfold evalHinge3
      have hGuard : (decide (p.hinge3CosmoBF ≤ 0) || decide (p.hinge3MiracleBF ≤ 0) ||
          decide (p.hinge3PrerogativeBF ≤ 0)) = false := by
        rw [hCos, hMir]
        have hNotLe : ¬ p.hinge3PrerogativeBF ≤ 0 := not_le.mpr hBFPos
        simp [hNotLe]
      simp only [hValid, hGuard, Bool.false_eq_true, ↓reduceIte, hOdds]
      cases hb : (creatorBitmask m).testBit i.val with
      | true =>
        have hGt : 1 < fastGridOdds m i.val := by
          simpa [hb] using hPosAndVerdict.2
        simp [hGt]; rfl
      | false =>
        have hLt : fastGridOdds m i.val < 1 := by
          simpa [hb] using hPosAndVerdict.2
        have hNotGt : ¬ (1 < fastGridOdds m i.val) := not_lt.mpr hLt.le
        have hNeOne : fastGridOdds m i.val ≠ 1 := ne_of_lt hLt
        simp [hNotGt, hNeOne]; rfl
    dsimp only
    rw [hEval, hOdds]

private def maskStatusOpt (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (i : Fin 256) : Option VerdictStatus :=
  if !h3ModeSurvives cm i then none
  else some (if (creatorBitmask m).testBit i.val then .creatorFavored else .commissionedAgentFavored)

private theorem outcome_toOption_fst_eq (m : Hinge3CalibrationMode)
    (cm : Hinge3ClauseAccountingMode) (i : Fin 256) :
    (h3GridOutcome m cm (h3GridReadings i)).toOption.map Prod.fst = maskStatusOpt m cm i := by
  have h := h3GridOutcome_exact m cm i false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  unfold maskStatusOpt
  by_cases hRej : h3ModeSurvives cm i = false
  · rw [ite_eq_left hRej] at h
    rcases h with ⟨_, _, _, _, hErr⟩
    rw [hErr]
    simp [hRej, Except.toOption]
  · rw [ite_eq_right hRej] at h
    rw [h]
    have hSurv : h3ModeSurvives cm i = true := by
      cases hs : h3ModeSurvives cm i with
      | true => rfl
      | false => exact (hRej hs).elim
    simp [hSurv, Except.toOption]

private def countStatus (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (st : VerdictStatus) : Nat :=
  (Finset.univ.filter fun i : Fin 256 =>
    (h3GridOutcome m cm (h3GridReadings i)).toOption.map Prod.fst = some st).card

private def countRejected (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) : Nat :=
  (Finset.univ.filter fun i : Fin 256 =>
    !(h3GridOutcome m cm (h3GridReadings i)).isOk).card

private def countMaskStatus (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (st : VerdictStatus) : Nat :=
  (Finset.univ.filter fun i : Fin 256 => maskStatusOpt m cm i = some st).card

private def countMaskRejected (cm : Hinge3ClauseAccountingMode) : Nat :=
  (Finset.univ.filter fun i : Fin 256 => !h3ModeSurvives cm i).card

private theorem countStatus_eq_mask (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (st : VerdictStatus) :
    countStatus m cm st = countMaskStatus m cm st := by
  unfold countStatus countMaskStatus
  congr 1
  ext i
  simp [outcome_toOption_fst_eq]

private theorem countRejected_eq_mask (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) :
    countRejected m cm = countMaskRejected cm := by
  unfold countRejected countMaskRejected
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := h3GridOutcome_exact m cm i false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hRej : h3ModeSurvives cm i = false
  · rw [ite_eq_left hRej] at h
    rcases h with ⟨_, _, _, _, hErr⟩
    rw [hErr]
    simp [hRej, Except.isOk, Except.toBool]
  · rw [ite_eq_right hRej] at h
    rw [h]
    have hSurv : h3ModeSurvives cm i = true := by
      cases hs : h3ModeSurvives cm i with
      | true => rfl
      | false => exact (hRej hs).elim
    simp [hSurv, Except.isOk, Except.toBool]

private theorem finRange_map_val (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
    have hEq : (Fin.val ∘ Fin.castSucc) = (Fin.val : Fin k → Nat) := rfl
    rw [hEq, ih, List.range_succ]
    rfl

private theorem fin256_card_eq_range (p : Fin 256 → Bool) :
    (Finset.univ.filter fun i : Fin 256 => p i = true).card =
      ((List.range 256).filter fun k => if hk : k < 256 then p ⟨k, hk⟩ else false).length := by
  have h1 : (Finset.univ.filter fun i : Fin 256 => p i = true).card =
      ((List.finRange 256).filter p).length := by
    rw [Finset.card_filter, Fin.sum_univ_def]
    induction (List.finRange 256) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hpa : p a <;> simp [ih, Nat.add_comm]
  rw [h1]
  have h2 : ((List.finRange 256).filter p).map Fin.val =
      (List.range 256).filter fun k => if hk : k < 256 then p ⟨k, hk⟩ else false := by
    rw [← finRange_map_val 256, List.filter_map]
    congr 1
  rw [← List.length_map (f := Fin.val), h2]

private theorem fin256_forall_of_range (P : Fin 256 → Prop) [DecidablePred P]
    (h : (List.range 256).all (fun k => if hk : k < 256 then decide (P ⟨k, hk⟩) else true) = true) :
    ∀ i : Fin 256, P i := by
  intro i
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simp only [i.isLt, ↓reduceDIte] at hi
  exact of_decide_eq_true hi

private theorem countMaskStatus_eq_range (m : Hinge3CalibrationMode)
    (cm : Hinge3ClauseAccountingMode) (st : VerdictStatus) :
    countMaskStatus m cm st =
      ((List.range 256).filter fun k =>
        if hk : k < 256 then maskStatusOpt m cm ⟨k, hk⟩ == some st else false).length := by
  have hEq : countMaskStatus m cm st =
      (Finset.univ.filter fun i : Fin 256 => (maskStatusOpt m cm i == some st) = true).card := by
    unfold countMaskStatus
    congr 1; ext i; simp
  rw [hEq, fin256_card_eq_range]

private theorem countMaskRejected_eq_range (cm : Hinge3ClauseAccountingMode) :
    countMaskRejected cm =
      ((List.range 256).filter fun k =>
        if hk : k < 256 then !h3ModeSurvives cm ⟨k, hk⟩ else false).length := by
  have hEq : countMaskRejected cm =
      (Finset.univ.filter fun i : Fin 256 => (!h3ModeSurvives cm i) = true).card := rfl
  rw [hEq, fin256_card_eq_range]

private def maskIsIncMin (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode)
    (i : Fin 256) : Bool :=
  maskStatusOpt m cm i == some .commissionedAgentFavored &&
  (List.range 256).all fun k =>
    if hk : k < 256 then
      let j : Fin 256 := ⟨k, hk⟩
      if j != i && h3GridSubmask j i then
        maskStatusOpt m cm j != some .commissionedAgentFavored
      else true
    else true

private theorem h3IsInclusionMinimalFlip_iff_maskIsIncMin
    (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) (i : Fin 256) :
    h3IsInclusionMinimalFlip m cm i ↔ maskIsIncMin m cm i = true := by
  unfold h3IsInclusionMinimalFlip maskIsIncMin
  simp only [outcome_toOption_fst_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, fun k hk => ?_⟩
    have hlt : k < 256 := List.mem_range.mp hk
    simp only [hlt, ↓reduceDIte]
    split_ifs with hcond
    · exact bne_iff_ne.mpr (hmin ⟨k, hlt⟩ (bne_iff_ne.mp hcond.1) hcond.2)
    · rfl
  · rintro ⟨hi, hall⟩
    refine ⟨hi, fun j hne hsub => ?_⟩
    have hj := hall j.val (List.mem_range.mpr j.isLt)
    simp only [j.isLt, ↓reduceDIte] at hj
    have hcond : ((⟨j.val, j.isLt⟩ : Fin 256) != i) = true ∧
        h3GridSubmask ⟨j.val, j.isLt⟩ i = true :=
      ⟨bne_iff_ne.mpr hne, hsub⟩
    rw [ite_eq_left hcond] at hj
    exact bne_iff_ne.mp hj

private theorem incMin_card_eq_range (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) :
    (Finset.univ.filter fun i : Fin 256 => h3IsInclusionMinimalFlip m cm i).card =
      ((List.range 256).filter fun k =>
        if hk : k < 256 then maskIsIncMin m cm ⟨k, hk⟩ else false).length := by
  have hEq : (Finset.univ.filter fun i : Fin 256 => h3IsInclusionMinimalFlip m cm i) =
      (Finset.univ.filter fun i : Fin 256 => maskIsIncMin m cm i = true) := by
    ext i
    simp [h3IsInclusionMinimalFlip_iff_maskIsIncMin]
  rw [hEq, fin256_card_eq_range]

/-- **Part I.1 (`h3_global_clause_sensitivity_exact`):**
Complete kernel-proved characterization of the 256-mask Hinge 3 joint sensitivity
grid under `.globalClause` accounting and Stage 1 monotone copy-star aggregation
across all three calibration modes, explicitly distinguishing minimum Hamming
weight flipping masks from complete inclusion-minimal flipping masks:
1. Exact algebraic survival law: a mask `i : Fin 256` compiles cleanly under
   `.globalClause` if and only if bits `(3, 4, 5)` (`Mark 13:32`, `Matt 24:36`,
   `John 14:28`) are all equal and bits `(6, 7)` (`Rev 5`, `Pliny`) are not
   `(1, 0)`, yielding exactly `48 = 8 * 2 * 3` surviving and `208`
   double-charge-rejected masks across every calibration mode.
2. Exact `(creatorFavored, commissionedAgentFavored, tied, rejected)` counts,
   minimum Hamming-weight flipping masks, and complete inclusion-minimal
   flipping masks:
   - `.standard`: `(24, 24, 0, 208)`, minimum Hamming weight = `3`,
     minimum-weight flipping masks `{7, 131}` (2 masks), complete
     inclusion-minimal flipping masks `{7, 59, 61, 62, 131, 185, 186, 197, 198, 252}` (10 masks).
   - `.instrumentalCreation`: `(20, 28, 0, 208)`, minimum Hamming weight = `3`,
     minimum-weight flipping masks `{7, 131, 133, 134}` (4 masks), complete
     inclusion-minimal flipping masks `{7, 59, 61, 62, 131, 133, 134, 185, 186, 188, 248}` (11 masks).
   - `.instrumentalAndBroadCult`: `(11, 37, 0, 208)`, minimum Hamming weight = `2`,
     minimum-weight flipping masks `{3, 5, 6, 129, 130}` (5 masks), complete
     inclusion-minimal flipping masks `{3, 5, 6, 57, 58, 60, 129, 130, 184}` (9 masks). -/
theorem h3_global_clause_sensitivity_exact :
    -- 1. Exact algebraic survival characterization & 48 / 208 partition
    (∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
      (h3GridOutcome m .globalClause (h3GridReadings i)).isOk = true ↔
        (i.val.testBit 3 = i.val.testBit 4 ∧ i.val.testBit 4 = i.val.testBit 5) ∧
        ¬ (i.val.testBit 6 = true ∧ i.val.testBit 7 = false)) ∧
    ((Finset.univ.filter fun i : Fin 256 => h3GlobalClauseSurvives i = true).card = 48 ∧
      (Finset.univ.filter fun i : Fin 256 => h3GlobalClauseSurvives i = false).card = 208) ∧
    -- 2. Exact verdict counts, minimum-weight flip masks, and inclusion-minimal flip masks under .standard
    (countStatus .standard .globalClause .creatorFavored = 24 ∧
      countStatus .standard .globalClause .commissionedAgentFavored = 24 ∧
      countStatus .standard .globalClause .tied = 0 ∧
      countRejected .standard .globalClause = 208 ∧
      (∀ i : Fin 256,
        (h3GridOutcome .standard .globalClause (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored → 3 ≤ h3GridPopcount i) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .standard .globalClause (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
        {⟨7, by decide⟩, ⟨131, by decide⟩} ∧
      (Finset.univ.filter fun i : Fin 256 => h3IsInclusionMinimalFlip .standard .globalClause i) =
        {⟨7, by decide⟩, ⟨59, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨131, by decide⟩,
         ⟨185, by decide⟩, ⟨186, by decide⟩, ⟨197, by decide⟩, ⟨198, by decide⟩, ⟨252, by decide⟩}) ∧
    -- 3. Exact verdict counts, minimum-weight flip masks, and inclusion-minimal flip masks under .instrumentalCreation
    (countStatus .instrumentalCreation .globalClause .creatorFavored = 20 ∧
      countStatus .instrumentalCreation .globalClause .commissionedAgentFavored = 28 ∧
      countStatus .instrumentalCreation .globalClause .tied = 0 ∧
      countRejected .instrumentalCreation .globalClause = 208 ∧
      (∀ i : Fin 256,
        (h3GridOutcome .instrumentalCreation .globalClause (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored → 3 ≤ h3GridPopcount i) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .instrumentalCreation .globalClause (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
        {⟨7, by decide⟩, ⟨131, by decide⟩, ⟨133, by decide⟩, ⟨134, by decide⟩} ∧
      (Finset.univ.filter fun i : Fin 256 => h3IsInclusionMinimalFlip .instrumentalCreation .globalClause i) =
        {⟨7, by decide⟩, ⟨59, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨131, by decide⟩,
         ⟨133, by decide⟩, ⟨134, by decide⟩, ⟨185, by decide⟩, ⟨186, by decide⟩, ⟨188, by decide⟩,
         ⟨248, by decide⟩}) ∧
    -- 4. Exact verdict counts, minimum-weight flip masks, and inclusion-minimal flip masks under .instrumentalAndBroadCult
    (countStatus .instrumentalAndBroadCult .globalClause .creatorFavored = 11 ∧
      countStatus .instrumentalAndBroadCult .globalClause .commissionedAgentFavored = 37 ∧
      countStatus .instrumentalAndBroadCult .globalClause .tied = 0 ∧
      countRejected .instrumentalAndBroadCult .globalClause = 208 ∧
      (∀ i : Fin 256,
        (h3GridOutcome .instrumentalAndBroadCult .globalClause (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored → 2 ≤ h3GridPopcount i) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .instrumentalAndBroadCult .globalClause (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 2) =
        {⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨129, by decide⟩, ⟨130, by decide⟩} ∧
      (Finset.univ.filter fun i : Fin 256 => h3IsInclusionMinimalFlip .instrumentalAndBroadCult .globalClause i) =
        {⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨57, by decide⟩, ⟨58, by decide⟩,
         ⟨60, by decide⟩, ⟨129, by decide⟩, ⟨130, by decide⟩, ⟨184, by decide⟩}) := by
  have hSurvIff : ∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
      (h3GridOutcome m .globalClause (h3GridReadings i)).isOk = true ↔
        (i.val.testBit 3 = i.val.testBit 4 ∧ i.val.testBit 4 = i.val.testBit 5) ∧
        ¬ (i.val.testBit 6 = true ∧ i.val.testBit 7 = false) := by
    intro m i
    have h := h3GridOutcome_exact m .globalClause i false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hAlg : h3GlobalClauseSurvives i = true ↔
        (i.val.testBit 3 = i.val.testBit 4 ∧ i.val.testBit 4 = i.val.testBit 5) ∧
        ¬ (i.val.testBit 6 = true ∧ i.val.testBit 7 = false) := by
      unfold h3GlobalClauseSurvives
      cases i.val.testBit 3 <;> cases i.val.testBit 4 <;> cases i.val.testBit 5 <;>
        cases i.val.testBit 6 <;> cases i.val.testBit 7 <;> decide
    rw [← hAlg]
    cases hs : h3GlobalClauseSurvives i with
    | true =>
      rw [ite_eq_right (by simp [h3ModeSurvives, hs])] at h
      rw [h]; simp [Except.isOk, Except.toBool]
    | false =>
      rw [ite_eq_left (by simp [h3ModeSurvives, hs])] at h
      rcases h with ⟨_, _, _, _, hErr⟩
      rw [hErr]; simp [Except.isOk, Except.toBool]
  have hCardSurv : (Finset.univ.filter fun i : Fin 256 => h3GlobalClauseSurvives i = true).card = 48 := by
    rw [fin256_card_eq_range]; decide +kernel
  have hCardRej : (Finset.univ.filter fun i : Fin 256 => h3GlobalClauseSurvives i = false).card = 208 := by
    have hEq : (Finset.univ.filter fun i : Fin 256 => h3GlobalClauseSurvives i = false) =
        (Finset.univ.filter fun i : Fin 256 => (!h3GlobalClauseSurvives i) = true) := by
      ext i; simp
    rw [hEq, fin256_card_eq_range]; decide +kernel
  refine ⟨hSurvIff, ⟨hCardSurv, hCardRej⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countRejected_eq_mask, countMaskRejected_eq_range]; decide +kernel
    · intro i hi
      rw [outcome_toOption_fst_eq] at hi
      exact fin256_forall_of_range
        (fun j => maskStatusOpt .standard .globalClause j = some .commissionedAgentFavored → 3 ≤ h3GridPopcount j)
        (by decide +kernel) i hi
    · have hEq : (Finset.univ.filter fun i : Fin 256 =>
          maskStatusOpt .standard .globalClause i = some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
          {⟨7, by decide⟩, ⟨131, by decide⟩} := by
        apply Finset.ext
        refine fin256_forall_of_range _ ?_
        have hCheck : (List.range 256).all (fun k =>
            if hk : k < 256 then
              let i : Fin 256 := ⟨k, hk⟩
              decide ((maskStatusOpt .standard .globalClause i = some .commissionedAgentFavored ∧ h3GridPopcount i = 3) ↔
                (i = ⟨7, by decide⟩ ∨ i = ⟨131, by decide⟩))
            else true) = true := by decide +kernel
        simpa [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton] using hCheck
      convert hEq using 2 with i
      rw [outcome_toOption_fst_eq]
    · apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h3IsInclusionMinimalFlip_iff_maskIsIncMin,
        Finset.mem_insert, Finset.mem_singleton]
      exact fin256_forall_of_range (fun j : Fin 256 =>
          maskIsIncMin .standard .globalClause j = true ↔
            j = ⟨7, by decide⟩ ∨ j = ⟨59, by decide⟩ ∨ j = ⟨61, by decide⟩ ∨ j = ⟨62, by decide⟩ ∨
            j = ⟨131, by decide⟩ ∨ j = ⟨185, by decide⟩ ∨ j = ⟨186, by decide⟩ ∨ j = ⟨197, by decide⟩ ∨
            j = ⟨198, by decide⟩ ∨ j = ⟨252, by decide⟩)
        (by decide +kernel) i
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countRejected_eq_mask, countMaskRejected_eq_range]; decide +kernel
    · intro i hi
      rw [outcome_toOption_fst_eq] at hi
      exact fin256_forall_of_range
        (fun j => maskStatusOpt .instrumentalCreation .globalClause j = some .commissionedAgentFavored → 3 ≤ h3GridPopcount j)
        (by decide +kernel) i hi
    · have hEq : (Finset.univ.filter fun i : Fin 256 =>
          maskStatusOpt .instrumentalCreation .globalClause i = some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
          {⟨7, by decide⟩, ⟨131, by decide⟩, ⟨133, by decide⟩, ⟨134, by decide⟩} := by
        apply Finset.ext
        refine fin256_forall_of_range _ ?_
        have hCheck : (List.range 256).all (fun k =>
            if hk : k < 256 then
              let i : Fin 256 := ⟨k, hk⟩
              decide ((maskStatusOpt .instrumentalCreation .globalClause i = some .commissionedAgentFavored ∧ h3GridPopcount i = 3) ↔
                (i = ⟨7, by decide⟩ ∨ i = ⟨131, by decide⟩ ∨ i = ⟨133, by decide⟩ ∨ i = ⟨134, by decide⟩))
            else true) = true := by decide +kernel
        simpa [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton] using hCheck
      convert hEq using 2 with i
      rw [outcome_toOption_fst_eq]
    · apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h3IsInclusionMinimalFlip_iff_maskIsIncMin,
        Finset.mem_insert, Finset.mem_singleton]
      exact fin256_forall_of_range (fun j : Fin 256 =>
          maskIsIncMin .instrumentalCreation .globalClause j = true ↔
            j = ⟨7, by decide⟩ ∨ j = ⟨59, by decide⟩ ∨ j = ⟨61, by decide⟩ ∨ j = ⟨62, by decide⟩ ∨
            j = ⟨131, by decide⟩ ∨ j = ⟨133, by decide⟩ ∨ j = ⟨134, by decide⟩ ∨ j = ⟨185, by decide⟩ ∨
            j = ⟨186, by decide⟩ ∨ j = ⟨188, by decide⟩ ∨ j = ⟨248, by decide⟩)
        (by decide +kernel) i
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countRejected_eq_mask, countMaskRejected_eq_range]; decide +kernel
    · intro i hi
      rw [outcome_toOption_fst_eq] at hi
      exact fin256_forall_of_range
        (fun j => maskStatusOpt .instrumentalAndBroadCult .globalClause j = some .commissionedAgentFavored → 2 ≤ h3GridPopcount j)
        (by decide +kernel) i hi
    · have hEq : (Finset.univ.filter fun i : Fin 256 =>
          maskStatusOpt .instrumentalAndBroadCult .globalClause i = some .commissionedAgentFavored ∧ h3GridPopcount i = 2) =
          {⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨129, by decide⟩, ⟨130, by decide⟩} := by
        apply Finset.ext
        refine fin256_forall_of_range _ ?_
        have hCheck : (List.range 256).all (fun k =>
            if hk : k < 256 then
              let i : Fin 256 := ⟨k, hk⟩
              decide ((maskStatusOpt .instrumentalAndBroadCult .globalClause i = some .commissionedAgentFavored ∧ h3GridPopcount i = 2) ↔
                (i = ⟨3, by decide⟩ ∨ i = ⟨5, by decide⟩ ∨ i = ⟨6, by decide⟩ ∨ i = ⟨129, by decide⟩ ∨ i = ⟨130, by decide⟩))
            else true) = true := by decide +kernel
        simpa [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton] using hCheck
      convert hEq using 2 with i
      rw [outcome_toOption_fst_eq]
    · apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h3IsInclusionMinimalFlip_iff_maskIsIncMin,
        Finset.mem_insert, Finset.mem_singleton]
      exact fin256_forall_of_range (fun j : Fin 256 =>
          maskIsIncMin .instrumentalAndBroadCult .globalClause j = true ↔
            j = ⟨3, by decide⟩ ∨ j = ⟨5, by decide⟩ ∨ j = ⟨6, by decide⟩ ∨ j = ⟨57, by decide⟩ ∨
            j = ⟨58, by decide⟩ ∨ j = ⟨60, by decide⟩ ∨ j = ⟨129, by decide⟩ ∨ j = ⟨130, by decide⟩ ∨
            j = ⟨184, by decide⟩)
        (by decide +kernel) i

/-- **Part I.2 (`h3_grid_reversal_invariance`):**
For EVERY calibration mode `m`, EVERY clause-accounting mode `cm`, and EVERY
mask `i : Fin 256`, reversing the reading list yields the IDENTICAL compiled
outcome (`h3GridOutcome`, including `isOk`, `VerdictStatus`, and exact rational
`hinge3PosteriorOdds`). -/
theorem h3_grid_reversal_invariance :
    ∀ (m : Hinge3CalibrationMode) (cm : Hinge3ClauseAccountingMode) (i : Fin 256),
      h3GridOutcome m cm (h3GridReadings i) =
        h3GridOutcome m cm (h3GridReadings i).reverse ∧
      (h3GridOutcome m cm (h3GridReadings i)).isOk =
        (h3GridOutcome m cm (h3GridReadings i).reverse).isOk ∧
      (h3GridOutcome m cm (h3GridReadings i)).toOption =
        (h3GridOutcome m cm (h3GridReadings i).reverse).toOption := by
  intro m cm i
  have hFwd := h3GridOutcome_exact m cm i false
  have hRev := h3GridOutcome_exact m cm i true
  simp only [Bool.false_eq_true, ↓reduceIte] at hFwd hRev
  have hEq : h3GridOutcome m cm (h3GridReadings i) =
      h3GridOutcome m cm (h3GridReadings i).reverse := by
    by_cases hRej : h3ModeSurvives cm i = false
    · rw [ite_eq_left hRej] at hFwd hRev
      rcases hFwd with ⟨cd1, ad1, rfl, rfl, h1⟩
      rcases hRev with ⟨cd2, ad2, rfl, rfl, h2⟩
      exact h1.trans h2.symm
    · rw [ite_eq_right hRej] at hFwd hRev
      exact hFwd.trans hRev.symm
  exact ⟨hEq, congrArg Except.isOk hEq, congrArg Except.toOption hEq⟩

private theorem compileCertified_ok_implies_compileProfile {pid lbl : String} {rs : List String}
    {dossiers : List PhilologicalDossier} {m : Hinge3CalibrationMode}
    {cm : Hinge3ClauseAccountingMode} {p : InterpretationProfile}
    (h : compileCertifiedProfileFromReadings pid lbl rs dossiers m cm = .ok p) :
    compileProfileFromReadings pid lbl rs dossiers neutralCalibrationBase m true cm = .ok p := by
  unfold compileCertifiedProfileFromReadings at h
  dsimp only at h
  cases h1 : dossiers.isEmpty with
  | true => simp [h1] at h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · exact h

private theorem fin256_filter_eq_toFinset (p : Fin 256 → Bool) (xs : List (Fin 256))
    (h : (List.range 256).all (fun k =>
      if hk : k < 256 then
        let i : Fin 256 := ⟨k, hk⟩
        p i == xs.contains i
      else true) = true) :
    (Finset.univ.filter fun i : Fin 256 => p i = true) = xs.toFinset := by
  apply Finset.ext
  intro i
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simp only [i.isLt, ↓reduceDIte, beq_iff_eq] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, ← List.contains_iff_mem]
  exact ⟨fun hp => hi ▸ hp, fun hx => hi.symm ▸ hx⟩

/-- **Part I.3 (`h3_passage_specific_sensitivity_exact`):**
Complete kernel-proved characterization of the 256-mask Hinge 3 joint sensitivity
grid under pericope-aware `.passageSpecific` accounting (matching parallel
Synoptic accounts `Mark 13:32` and `Matt 24:36` via `synopticSourcePericopeKey`)
and Stage 1 monotone copy-star aggregation across all three calibration modes,
explicitly publishing complete `Finset` equalities for BOTH minimum
Hamming-weight flipping masks and inclusion-minimal flipping masks:
1. Exact pericope-coherence survival law: a grid mask compiles cleanly under
   `.passageSpecific` iff `testBit 3 = testBit 4` (exactly `128` surviving
   pericope-coherent masks, each compiling to a profile satisfying
   `profileReadingsConsistent p = true`, and exactly `128` rejected split-Olivet
   masks where `Mark 13:32` and `Matt 24:36` contradict each other).
2. Conservative extension on compiled outcome: on all `48` globally admissible
   masks, `.passageSpecific` reproduces `.globalClause` identically on
   `VerdictStatus` and exact rational `hinge3PosteriorOdds` (while the compiled
   `InterpretationProfile` records differ in their stored
   `hinge3ClauseAccountingMode` field).
3. Exact `(creatorFavored, commissionedAgentFavored, tied, rejected)` counts,
   exact explicit minimum Hamming-weight flipping sets, and exact explicit
   complete inclusion-minimal flipping sets:
   - `.standard`: `(72, 56, 0, 128)`, minimum Hamming weight = `3`,
     minimum-weight flipping set `{7, 131}` (2 masks), complete
     inclusion-minimal flipping set (`19` masks, including weight-4 witness
     `i = 27` and weight-6 witness `i = 252`).
   - `.instrumentalCreation`: `(51, 77, 0, 128)`, minimum Hamming weight = `3`,
     exact explicit `10`-mask minimum-weight flipping set, and exact explicit
     `17`-mask inclusion-minimal flipping set (including weight-4 witness
     `i = 27` and weight-5 witness `i = 248`).
   - `.instrumentalAndBroadCult`: `(29, 99, 0, 128)`, minimum Hamming weight = `2`,
     exact explicit `8`-mask minimum-weight flipping set, and exact explicit
     `12`-mask inclusion-minimal flipping set (including weight-3 witness
     `i = 152`). -/
theorem h3_passage_specific_sensitivity_exact :
    -- 1. Exact pericope-coherence survival characterization, 128 / 128 partition, and consistency on surviving masks
    ((∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
        (h3GridOutcome m .passageSpecific (h3GridReadings i)).isOk = true ↔
          i.val.testBit 3 = i.val.testBit 4) ∧
      ((Finset.univ.filter fun i : Fin 256 => h3PassageSpecificSurvives i = true).card = 128 ∧
        (Finset.univ.filter fun i : Fin 256 => h3PassageSpecificSurvives i = false).card = 128) ∧
      (∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
        h3PassageSpecificSurvives i = true →
          ∃ p : InterpretationProfile,
            compileCertifiedProfileFromReadings "test" "test" (h3GridReadings i)
              standardPhilologyDossiers m .passageSpecific = .ok p ∧
            profileReadingsConsistent p = true)) ∧
    -- 2. Exact conservative extension on verdict and odds across all 48 globally admissible masks
    (∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
      h3GlobalClauseSurvives i = true →
        h3GridOutcome m .passageSpecific (h3GridReadings i) =
          h3GridOutcome m .globalClause (h3GridReadings i)) ∧
    -- 3. Exact counts, minimum-weight flip set, and complete inclusion-minimal flip set under .standard
    (countStatus .standard .passageSpecific .creatorFavored = 72 ∧
      countStatus .standard .passageSpecific .commissionedAgentFavored = 56 ∧
      countStatus .standard .passageSpecific .tied = 0 ∧
      countRejected .standard .passageSpecific = 128 ∧
      (∀ i : Fin 256,
        (h3GridOutcome .standard .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored → 3 ≤ h3GridPopcount i) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .standard .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
        ({7, 131} : Finset (Fin 256)) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        h3IsInclusionMinimalFlip .standard .passageSpecific i) =
        ({7, 27, 61, 62, 93, 94, 99, 131, 157, 158, 165, 166,
          185, 186, 197, 198, 217, 218, 252} : Finset (Fin 256)) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        h3IsInclusionMinimalFlip .standard .passageSpecific i).card = 19 ∧
      (h3IsInclusionMinimalFlip .standard .passageSpecific ⟨27, by decide⟩ ∧
        h3GridPopcount ⟨27, by decide⟩ = 4)) ∧
    -- 4. Exact counts, minimum-weight flip set, and complete inclusion-minimal flip set under .instrumentalCreation
    (countStatus .instrumentalCreation .passageSpecific .creatorFavored = 51 ∧
      countStatus .instrumentalCreation .passageSpecific .commissionedAgentFavored = 77 ∧
      countStatus .instrumentalCreation .passageSpecific .tied = 0 ∧
      countRejected .instrumentalCreation .passageSpecific = 128 ∧
      (∀ i : Fin 256,
        (h3GridOutcome .instrumentalCreation .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored → 3 ≤ h3GridPopcount i) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .instrumentalCreation .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
        ({7, 35, 37, 38, 131, 133, 134, 161, 162, 164} : Finset (Fin 256)) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .instrumentalCreation .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 3).card = 10 ∧
      (Finset.univ.filter fun i : Fin 256 =>
        h3IsInclusionMinimalFlip .instrumentalCreation .passageSpecific i) =
        ({7, 27, 29, 30, 35, 37, 38, 131, 133, 134, 153, 154, 156,
          161, 162, 164, 248} : Finset (Fin 256)) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        h3IsInclusionMinimalFlip .instrumentalCreation .passageSpecific i).card = 17 ∧
      (h3IsInclusionMinimalFlip .instrumentalCreation .passageSpecific ⟨27, by decide⟩ ∧
        h3GridPopcount ⟨27, by decide⟩ = 4 ∧
        h3IsInclusionMinimalFlip .instrumentalCreation .passageSpecific ⟨248, by decide⟩ ∧
        h3GridPopcount ⟨248, by decide⟩ = 5)) ∧
    -- 5. Exact counts, minimum-weight flip set, and complete inclusion-minimal flip set under .instrumentalAndBroadCult
    (countStatus .instrumentalAndBroadCult .passageSpecific .creatorFavored = 29 ∧
      countStatus .instrumentalAndBroadCult .passageSpecific .commissionedAgentFavored = 99 ∧
      countStatus .instrumentalAndBroadCult .passageSpecific .tied = 0 ∧
      countRejected .instrumentalAndBroadCult .passageSpecific = 128 ∧
      (∀ i : Fin 256,
        (h3GridOutcome .instrumentalAndBroadCult .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored → 2 ≤ h3GridPopcount i) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .instrumentalAndBroadCult .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 2) =
        ({3, 5, 6, 33, 34, 36, 129, 130} : Finset (Fin 256)) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        (h3GridOutcome .instrumentalAndBroadCult .passageSpecific (h3GridReadings i)).toOption.map Prod.fst =
          some .commissionedAgentFavored ∧ h3GridPopcount i = 2).card = 8 ∧
      (Finset.univ.filter fun i : Fin 256 =>
        h3IsInclusionMinimalFlip .instrumentalAndBroadCult .passageSpecific i) =
        ({3, 5, 6, 25, 26, 28, 33, 34, 36, 129, 130, 152} : Finset (Fin 256)) ∧
      (Finset.univ.filter fun i : Fin 256 =>
        h3IsInclusionMinimalFlip .instrumentalAndBroadCult .passageSpecific i).card = 12 ∧
      (h3IsInclusionMinimalFlip .instrumentalAndBroadCult .passageSpecific ⟨152, by decide⟩ ∧
        h3GridPopcount ⟨152, by decide⟩ = 3)) := by
  have hSurvIff : ∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
      (h3GridOutcome m .passageSpecific (h3GridReadings i)).isOk = true ↔
        i.val.testBit 3 = i.val.testBit 4 := by
    intro m i
    have h := h3GridOutcome_exact m .passageSpecific i false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hAlg : h3PassageSpecificSurvives i = true ↔ i.val.testBit 3 = i.val.testBit 4 := by
      unfold h3PassageSpecificSurvives
      cases i.val.testBit 3 <;> cases i.val.testBit 4 <;> decide
    rw [← hAlg]
    cases hs : h3PassageSpecificSurvives i with
    | true =>
      rw [ite_eq_right (by simp [h3ModeSurvives, hs])] at h
      rw [h]; simp [Except.isOk, Except.toBool]
    | false =>
      rw [ite_eq_left (by simp [h3ModeSurvives, hs])] at h
      rcases h with ⟨_, _, _, _, hErr⟩
      rw [hErr]; simp [Except.isOk, Except.toBool]
  have hCardSurv : (Finset.univ.filter fun i : Fin 256 => h3PassageSpecificSurvives i = true).card = 128 := by
    rw [fin256_card_eq_range]; decide +kernel
  have hCardRej : (Finset.univ.filter fun i : Fin 256 => h3PassageSpecificSurvives i = false).card = 128 := by
    have hEq : (Finset.univ.filter fun i : Fin 256 => h3PassageSpecificSurvives i = false) =
        (Finset.univ.filter fun i : Fin 256 => (!h3PassageSpecificSurvives i) = true) := by
      ext i; simp
    rw [hEq, fin256_card_eq_range]; decide +kernel
  have hSurvOk : ∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
      h3PassageSpecificSurvives i = true →
        ∃ p : InterpretationProfile,
          compileCertifiedProfileFromReadings "test" "test" (h3GridReadings i)
            standardPhilologyDossiers m .passageSpecific = .ok p ∧
          profileReadingsConsistent p = true := by
    intro m i hSurv
    have hProf := grid_compile_exact_profile i false m .passageSpecific
    simp only [Bool.false_eq_true, ↓reduceIte] at hProf
    rw [ite_eq_right (by simp [h3ModeSurvives, hSurv])] at hProf
    rcases hProf with ⟨p, hOk, _⟩
    exact ⟨p, hOk, (compileProfileFromReadings_ok_consistent
      (compileCertified_ok_implies_compileProfile hOk)).1⟩
  have hConsExt : ∀ m : Hinge3CalibrationMode, ∀ i : Fin 256,
      h3GlobalClauseSurvives i = true →
        h3GridOutcome m .passageSpecific (h3GridReadings i) =
          h3GridOutcome m .globalClause (h3GridReadings i) := by
    intro m i hSurv
    have hPSurv : h3PassageSpecificSurvives i = true := by
      unfold h3GlobalClauseSurvives at hSurv
      unfold h3PassageSpecificSurvives
      simp only [Bool.and_eq_true] at hSurv
      exact hSurv.1.1
    have hP := h3GridOutcome_exact m .passageSpecific i false
    have hG := h3GridOutcome_exact m .globalClause i false
    simp only [Bool.false_eq_true, ↓reduceIte] at hP hG
    rw [ite_eq_right (by simp [h3ModeSurvives, hPSurv])] at hP
    rw [ite_eq_right (by simp [h3ModeSurvives, hSurv])] at hG
    exact hP.trans hG.symm
  refine ⟨⟨hSurvIff, ⟨hCardSurv, hCardRej⟩, hSurvOk⟩, hConsExt, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countRejected_eq_mask, countMaskRejected_eq_range]; decide +kernel
    · intro i hi
      rw [outcome_toOption_fst_eq] at hi
      exact fin256_forall_of_range
        (fun j => maskStatusOpt .standard .passageSpecific j = some .commissionedAgentFavored → 3 ≤ h3GridPopcount j)
        (by decide +kernel) i hi
    · have hEq := fin256_filter_eq_toFinset
        (fun i => maskStatusOpt .standard .passageSpecific i == some .commissionedAgentFavored &&
          h3GridPopcount i == 3)
        [7, 131] (by decide +kernel)
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] at hEq
      convert hEq using 2 with i
      rw [outcome_toOption_fst_eq]; simp
    · have hEq := fin256_filter_eq_toFinset
        (fun i => maskIsIncMin .standard .passageSpecific i)
        [7, 27, 61, 62, 93, 94, 99, 131, 157, 158, 165, 166,
         185, 186, 197, 198, 217, 218, 252] (by decide +kernel)
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] at hEq
      convert hEq using 2 with i
      exact h3IsInclusionMinimalFlip_iff_maskIsIncMin .standard .passageSpecific i
    · rw [incMin_card_eq_range]; decide +kernel
    · exact ⟨(h3IsInclusionMinimalFlip_iff_maskIsIncMin .standard .passageSpecific ⟨27, by decide⟩).mpr
        (by decide +kernel), by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countRejected_eq_mask, countMaskRejected_eq_range]; decide +kernel
    · intro i hi
      rw [outcome_toOption_fst_eq] at hi
      exact fin256_forall_of_range
        (fun j => maskStatusOpt .instrumentalCreation .passageSpecific j = some .commissionedAgentFavored → 3 ≤ h3GridPopcount j)
        (by decide +kernel) i hi
    · have hEq := fin256_filter_eq_toFinset
        (fun i => maskStatusOpt .instrumentalCreation .passageSpecific i == some .commissionedAgentFavored &&
          h3GridPopcount i == 3)
        [7, 35, 37, 38, 131, 133, 134, 161, 162, 164] (by decide +kernel)
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] at hEq
      convert hEq using 2 with i
      rw [outcome_toOption_fst_eq]; simp
    · have hEq : (Finset.univ.filter fun i : Fin 256 =>
          maskStatusOpt .instrumentalCreation .passageSpecific i = some .commissionedAgentFavored ∧ h3GridPopcount i = 3).card = 10 := by
        have hB : (Finset.univ.filter fun i : Fin 256 =>
            maskStatusOpt .instrumentalCreation .passageSpecific i = some .commissionedAgentFavored ∧ h3GridPopcount i = 3) =
            (Finset.univ.filter fun i : Fin 256 =>
              (maskStatusOpt .instrumentalCreation .passageSpecific i == some .commissionedAgentFavored &&
               h3GridPopcount i == 3) = true) := by
          ext i; simp
        rw [hB, fin256_card_eq_range]; decide +kernel
      convert hEq using 3 with i
      rw [outcome_toOption_fst_eq]
    · have hEq := fin256_filter_eq_toFinset
        (fun i => maskIsIncMin .instrumentalCreation .passageSpecific i)
        [7, 27, 29, 30, 35, 37, 38, 131, 133, 134, 153, 154, 156,
         161, 162, 164, 248] (by decide +kernel)
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] at hEq
      convert hEq using 2 with i
      exact h3IsInclusionMinimalFlip_iff_maskIsIncMin .instrumentalCreation .passageSpecific i
    · rw [incMin_card_eq_range]; decide +kernel
    · exact ⟨(h3IsInclusionMinimalFlip_iff_maskIsIncMin .instrumentalCreation .passageSpecific ⟨27, by decide⟩).mpr
        (by decide +kernel), by decide,
        (h3IsInclusionMinimalFlip_iff_maskIsIncMin .instrumentalCreation .passageSpecific ⟨248, by decide⟩).mpr
        (by decide +kernel), by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countStatus_eq_mask, countMaskStatus_eq_range]; decide +kernel
    · rw [countRejected_eq_mask, countMaskRejected_eq_range]; decide +kernel
    · intro i hi
      rw [outcome_toOption_fst_eq] at hi
      exact fin256_forall_of_range
        (fun j => maskStatusOpt .instrumentalAndBroadCult .passageSpecific j = some .commissionedAgentFavored → 2 ≤ h3GridPopcount j)
        (by decide +kernel) i hi
    · have hEq := fin256_filter_eq_toFinset
        (fun i => maskStatusOpt .instrumentalAndBroadCult .passageSpecific i == some .commissionedAgentFavored &&
          h3GridPopcount i == 2)
        [3, 5, 6, 33, 34, 36, 129, 130] (by decide +kernel)
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] at hEq
      convert hEq using 2 with i
      rw [outcome_toOption_fst_eq]; simp
    · have hEq : (Finset.univ.filter fun i : Fin 256 =>
          maskStatusOpt .instrumentalAndBroadCult .passageSpecific i = some .commissionedAgentFavored ∧ h3GridPopcount i = 2).card = 8 := by
        have hB : (Finset.univ.filter fun i : Fin 256 =>
            maskStatusOpt .instrumentalAndBroadCult .passageSpecific i = some .commissionedAgentFavored ∧ h3GridPopcount i = 2) =
            (Finset.univ.filter fun i : Fin 256 =>
              (maskStatusOpt .instrumentalAndBroadCult .passageSpecific i == some .commissionedAgentFavored &&
               h3GridPopcount i == 2) = true) := by
          ext i; simp
        rw [hB, fin256_card_eq_range]; decide +kernel
      convert hEq using 3 with i
      rw [outcome_toOption_fst_eq]
    · have hEq := fin256_filter_eq_toFinset
        (fun i => maskIsIncMin .instrumentalAndBroadCult .passageSpecific i)
        [3, 5, 6, 25, 26, 28, 33, 34, 36, 129, 130, 152] (by decide +kernel)
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] at hEq
      convert hEq using 2 with i
      exact h3IsInclusionMinimalFlip_iff_maskIsIncMin .instrumentalAndBroadCult .passageSpecific i
    · rw [incMin_card_eq_range]; decide +kernel
    · exact ⟨(h3IsInclusionMinimalFlip_iff_maskIsIncMin .instrumentalAndBroadCult .passageSpecific ⟨152, by decide⟩).mpr
        (by decide +kernel), by decide⟩

instance : Fintype Hinge3CalibrationMode where
  elems := {.standard, .instrumentalCreation, .instrumentalAndBroadCult}
  complete := fun x => by cases x <;> simp

instance : Fintype Hinge3ClauseAccountingMode where
  elems := {.globalClause, .passageSpecific}
  complete := fun x => by cases x <;> simp

/-- **Part I.4 (`h3_robust_preference_regions`):**
Exact monotonicity across calibration modes, exact robust preference cores
across all 6 `(calibration × accounting)` regimes under Stage 1 monotone
copy-star aggregation, and explicit boundary witnesses proving that BOTH
`Hinge3CalibrationMode` and `Hinge3ClauseAccountingMode` are strictly
load-bearing:
1. Monotonicity: `.instrumentalAndBroadCult` Creator-favored masks form a
   subset of `.instrumentalCreation` Creator-favored masks, which in turn form
   a subset of `.standard` Creator-favored masks under both accounting modes.
2. Robust cores across all 6 regimes: exact `11` masks remain `.creatorFavored`
   across all 6 regimes (including `i = 0` baseline and `i = 56` all-3-contested
   Agent sayings paired with all 5 Creator witnesses), and exact `24` masks
   remain `.commissionedAgentFavored` across all 6 regimes (including `i = 7`
   and `i = 131`).
3. Calibration-sensitive boundaries: `i = 133` flips strictly
   `.creatorFavored -> .commissionedAgentFavored` from `.standard` to
   `.instrumentalCreation`, and `i = 3` (`{Col 1, John 1}`) flips strictly
   `.creatorFavored -> .commissionedAgentFavored` from `.instrumentalCreation`
   to `.instrumentalAndBroadCult` under BOTH accounting modes.
4. Clause-accounting-sensitive boundaries: `i = 32` (mixed `KKA`: `Mark 13:32`
   and `Matt 24:36` coherent Kenosis on `"synoptic:olivet_hour_saying"` paired
   with distinct pericope `John 14:28` Ontological Subordination) is rejected
   under `.globalClause` across all 3 calibration modes while compiling cleanly
   to `.creatorFavored` under `.passageSpecific` across all 3 calibration modes;
   `i = 27` (`{Col 1, John 1, Mark 13:32, Matt 24:36}`, mixed `AAK`) is
   rejected under `.globalClause` while compiling cleanly to
   `.commissionedAgentFavored` under `.passageSpecific` across all 3 modes. -/
theorem h3_robust_preference_regions :
    -- 1. Nested monotonicity across calibration modes
    (∀ cm : Hinge3ClauseAccountingMode, ∀ i : Fin 256,
      ((h3GridOutcome .instrumentalAndBroadCult cm (h3GridReadings i)).toOption.map Prod.fst = some .creatorFavored →
        (h3GridOutcome .instrumentalCreation cm (h3GridReadings i)).toOption.map Prod.fst = some .creatorFavored) ∧
      ((h3GridOutcome .instrumentalCreation cm (h3GridReadings i)).toOption.map Prod.fst = some .creatorFavored →
        (h3GridOutcome .standard cm (h3GridReadings i)).toOption.map Prod.fst = some .creatorFavored)) ∧
    -- 2. Exact 11-mask Creator-robust core and 24-mask Agent-robust core across all 6 regimes
    ((Finset.univ.filter fun i : Fin 256 =>
        ∀ m : Hinge3CalibrationMode, ∀ cm : Hinge3ClauseAccountingMode,
          (h3GridOutcome m cm (h3GridReadings i)).toOption.map Prod.fst = some VerdictStatus.creatorFavored).card = 11 ∧
      (Finset.univ.filter fun i : Fin 256 =>
        ∀ m : Hinge3CalibrationMode, ∀ cm : Hinge3ClauseAccountingMode,
          (h3GridOutcome m cm (h3GridReadings i)).toOption.map Prod.fst = some VerdictStatus.commissionedAgentFavored).card = 24) ∧
    -- Explicit all-6-regime robust Creator witnesses (i = 0, i = 56)
    (∀ m : Hinge3CalibrationMode, ∀ cm : Hinge3ClauseAccountingMode,
      (h3GridOutcome m cm (h3GridReadings ⟨0, by decide⟩)).toOption.map Prod.fst = some .creatorFavored ∧
      (h3GridOutcome m cm (h3GridReadings ⟨56, by decide⟩)).toOption.map Prod.fst = some .creatorFavored) ∧
    -- Explicit all-6-regime robust Agent witnesses (i = 7, i = 131)
    (∀ m : Hinge3CalibrationMode, ∀ cm : Hinge3ClauseAccountingMode,
      (h3GridOutcome m cm (h3GridReadings ⟨7, by decide⟩)).toOption.map Prod.fst = some .commissionedAgentFavored ∧
      (h3GridOutcome m cm (h3GridReadings ⟨131, by decide⟩)).toOption.map Prod.fst = some .commissionedAgentFavored) ∧
    -- 3. Explicit calibration-mode boundary flips under BOTH accounting modes
    (∀ cm : Hinge3ClauseAccountingMode,
      (h3GridOutcome .standard cm (h3GridReadings ⟨133, by decide⟩)).toOption.map Prod.fst = some .creatorFavored ∧
      (h3GridOutcome .instrumentalCreation cm (h3GridReadings ⟨133, by decide⟩)).toOption.map Prod.fst = some .commissionedAgentFavored ∧
      (h3GridOutcome .standard cm (h3GridReadings ⟨3, by decide⟩)).toOption.map Prod.fst = some .creatorFavored ∧
      (h3GridOutcome .instrumentalCreation cm (h3GridReadings ⟨3, by decide⟩)).toOption.map Prod.fst = some .creatorFavored ∧
      (h3GridOutcome .instrumentalAndBroadCult cm (h3GridReadings ⟨3, by decide⟩)).toOption.map Prod.fst = some .commissionedAgentFavored) ∧
    -- 4. Explicit clause-accounting boundary flips across ALL 3 calibration modes
    (∀ m : Hinge3CalibrationMode,
      (h3GridOutcome m .globalClause (h3GridReadings ⟨32, by decide⟩)).isOk = false ∧
      (h3GridOutcome m .passageSpecific (h3GridReadings ⟨32, by decide⟩)).toOption.map Prod.fst = some .creatorFavored ∧
      (h3GridOutcome m .globalClause (h3GridReadings ⟨27, by decide⟩)).isOk = false ∧
      (h3GridOutcome m .passageSpecific (h3GridReadings ⟨27, by decide⟩)).toOption.map Prod.fst = some .commissionedAgentFavored) := by
  have hMonoMask : ∀ cm : Hinge3ClauseAccountingMode, ∀ i : Fin 256,
      (maskStatusOpt .instrumentalAndBroadCult cm i = some .creatorFavored →
        maskStatusOpt .instrumentalCreation cm i = some .creatorFavored) ∧
      (maskStatusOpt .instrumentalCreation cm i = some .creatorFavored →
        maskStatusOpt .standard cm i = some .creatorFavored) := by
    intro cm
    cases cm
    · exact fin256_forall_of_range _ (by decide +kernel)
    · exact fin256_forall_of_range _ (by decide +kernel)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro cm i
    simp only [outcome_toOption_fst_eq]
    exact hMonoMask cm i
  · have hC : (Finset.univ.filter fun i : Fin 256 =>
        ∀ m : Hinge3CalibrationMode, ∀ cm : Hinge3ClauseAccountingMode,
          maskStatusOpt m cm i = some VerdictStatus.creatorFavored).card = 11 := by
      have hBool : (Finset.univ.filter fun i : Fin 256 =>
          ([Hinge3CalibrationMode.standard, .instrumentalCreation, .instrumentalAndBroadCult].all fun m =>
            [Hinge3ClauseAccountingMode.globalClause, .passageSpecific].all fun cm =>
              maskStatusOpt m cm i == some VerdictStatus.creatorFavored) = true).card = 11 := by
        rw [fin256_card_eq_range]; decide +kernel
      rw [← hBool]
      congr 1
    rw [← hC]
    congr 1
    ext i
    simp [outcome_toOption_fst_eq]
  · have hA : (Finset.univ.filter fun i : Fin 256 =>
        ∀ m : Hinge3CalibrationMode, ∀ cm : Hinge3ClauseAccountingMode,
          maskStatusOpt m cm i = some VerdictStatus.commissionedAgentFavored).card = 24 := by
      have hBool : (Finset.univ.filter fun i : Fin 256 =>
          ([Hinge3CalibrationMode.standard, .instrumentalCreation, .instrumentalAndBroadCult].all fun m =>
            [Hinge3ClauseAccountingMode.globalClause, .passageSpecific].all fun cm =>
              maskStatusOpt m cm i == some VerdictStatus.commissionedAgentFavored) = true).card = 24 := by
        rw [fin256_card_eq_range]; decide +kernel
      rw [← hBool]
      congr 1
    rw [← hA]
    congr 1
    ext i
    simp [outcome_toOption_fst_eq]
  · intro m cm
    rw [outcome_toOption_fst_eq, outcome_toOption_fst_eq]
    cases m <;> cases cm <;> decide +kernel
  · intro m cm
    rw [outcome_toOption_fst_eq, outcome_toOption_fst_eq]
    cases m <;> cases cm <;> decide +kernel
  · intro cm
    simp only [outcome_toOption_fst_eq]
    cases cm <;> decide +kernel
  · intro m
    have h32G : (h3GridOutcome m .globalClause (h3GridReadings ⟨32, by decide⟩)).isOk = false := by
      have h := (h3_global_clause_sensitivity_exact.1 m ⟨32, by decide⟩)
      cases hOk : (h3GridOutcome m .globalClause (h3GridReadings ⟨32, by decide⟩)).isOk with
      | false => rfl
      | true =>
        have hBad := h.mp hOk
        have hFalse : ¬ ((Nat.testBit 32 3 = Nat.testBit 32 4 ∧ Nat.testBit 32 4 = Nat.testBit 32 5) ∧
            ¬ (Nat.testBit 32 6 = true ∧ Nat.testBit 32 7 = false)) := by decide
        exact (hFalse hBad).elim
    have h27G : (h3GridOutcome m .globalClause (h3GridReadings ⟨27, by decide⟩)).isOk = false := by
      have h := (h3_global_clause_sensitivity_exact.1 m ⟨27, by decide⟩)
      cases hOk : (h3GridOutcome m .globalClause (h3GridReadings ⟨27, by decide⟩)).isOk with
      | false => rfl
      | true =>
        have hBad := h.mp hOk
        have hFalse : ¬ ((Nat.testBit 27 3 = Nat.testBit 27 4 ∧ Nat.testBit 27 4 = Nat.testBit 27 5) ∧
            ¬ (Nat.testBit 27 6 = true ∧ Nat.testBit 27 7 = false)) := by decide
        exact (hFalse hBad).elim
    refine ⟨h32G, ?_, h27G, ?_⟩
    · rw [outcome_toOption_fst_eq]; cases m <;> decide +kernel
    · rw [outcome_toOption_fst_eq]; cases m <;> decide +kernel

private theorem h3WeightedProjsOf_eq_fast (m : Hinge3CalibrationMode) (rs : List String)
    (hRaw : ∀ r ∈ rs, r ∈ gridRawStrings)
    (hExpUniv : ∀ r ∈ fastExpand rs, r ∈ gridUniverse) :
    h3WeightedProjsOf m rs =
      (((fastExpand rs).flatMap fastProjOfReading).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection m) := by
  unfold h3WeightedProjsOf
  dsimp only
  rw [expandReadings_eq_fast rs (fun r hr => gridRaw_sub_alignedRaw (hRaw r hr))]
  rw [flatMap_eq_of_mem_eq projectEntries fastProjOfReading (fastExpand rs)
    (fun s hs => projectEntries_eq_fast_on_univ (hExpUniv s hs))]

/-- Continuous real extension of `baselineRestorativeReadings` posterior odds
under `.instrumentalAndBroadCult` and Stage 1 monotone copy-star aggregation:
`(13 / 3456) * (13 - 10 * c)^2 * (13 - 9 * c)^2`. -/
noncomputable def h3BroadBaselineOddsReal (c : ℝ) : ℝ :=
  (13 / 3456 : ℝ) * (13 - 10 * c) ^ 2 * (13 - 9 * c) ^ 2

/-- Exact algebraic cross-stream copying threshold
`c* = (247 - √(169 + 360 * √(3456 / 13))) / 180 ∈ (9405 / 10000, 9406 / 10000)`
at which `baselineRestorativeReadings` posterior odds under
`.instrumentalAndBroadCult` and monotone copy-star aggregation cross `1`. -/
noncomputable def h3BroadBaselineCrossoverRate : ℝ :=
  (247 - Real.sqrt (169 + 360 * Real.sqrt (3456 / 13))) / 180

/-- **Part I.5 (`h3_cross_stream_copy_sensitivity`):**
Exact rational and continuous-threshold sensitivity of
`aggregateHinge3PrerogativeBFWithCrossStream` and compiled posterior odds across
the full interval `cCross ∈ [0, 1]` under Stage 1 monotone copy-star aggregation
for `baselineRestorativeReadings` (`+3` bits, posterior odds `= bf / 8`) and
`commissionedAgentRivalReadings` (`0` bits, posterior odds `= bf`) under both
`.standard` and `.instrumentalAndBroadCult`:
1. Under `.standard`, `baselineRestorativeReadings` satisfies the exact closed
   form `bf(c) = 13 * (13 - 12 * c)^4` and stays strictly Creator-favored
   (`≥ 13 / 8 > 1`) across the ENTIRE interval `0 ≤ c ≤ 1`, from `371293 / 8`
   at `c = 0` down to the pure-copy floor `13 / 8` at `c = 1`.
2. Under `.instrumentalAndBroadCult`, `baselineRestorativeReadings` satisfies
   the exact closed form `bf(c) = (13 / 432) * (13 - 10 * c)^2 * (13 - 9 * c)^2`,
   stays strictly Creator-favored through `c = 1 / 2` (`3757 / 216 > 17.39`)
   and even `c = 9 / 10` (`31213 / 21600 > 1.44`), and crosses `1` at the
   unique algebraic threshold `c* = h3BroadBaselineCrossoverRate`
   (`9405 / 10000 < c* < 9406 / 10000`, `13 * (13 - 10 * c*)^2 * (13 - 9 * c*)^2 = 3456`),
   with `1 < bf(c) / 8 ↔ c < c*` and `bf(c) / 8 < 1 ↔ c* < c` for every
   rational `c ∈ [0, 1]`.
3. Under both `.standard` and `.instrumentalAndBroadCult`,
   `commissionedAgentRivalReadings` yields identical ratios and stays strictly
   Commissioned-Agent-favored (`≤ 21 / 988 < 1`) across the ENTIRE interval
   `0 ≤ c ≤ 1`. -/
theorem h3_cross_stream_copy_sensitivity :
    let baseStd := fun c => aggregateHinge3PrerogativeBFWithCrossStream c
      (h3WeightedProjsOf .standard baselineRestorativeReadings)
    let baseIBC := fun c => aggregateHinge3PrerogativeBFWithCrossStream c
      (h3WeightedProjsOf .instrumentalAndBroadCult baselineRestorativeReadings)
    let agStd := fun c => aggregateHinge3PrerogativeBFWithCrossStream c
      (h3WeightedProjsOf .standard commissionedAgentRivalReadings)
    let agIBC := fun c => aggregateHinge3PrerogativeBFWithCrossStream c
      (h3WeightedProjsOf .instrumentalAndBroadCult commissionedAgentRivalReadings)
    let cStar := h3BroadBaselineCrossoverRate
    -- 1. Baseline restorative (+3 bits -> posterior odds = bf / 8) under .standard: Creator across ALL c ∈ [0, 1]
    ((∀ c : Rat, baseStd c = 13 * (13 - 12 * c) ^ 4) ∧
      (∀ c : Rat, 0 ≤ c → c ≤ 1 → 13 / 8 ≤ baseStd c / 8 ∧ 1 < baseStd c / 8) ∧
      baseStd 0 = 371293 ∧ baseStd 0 / 8 = 371293 / 8 ∧
      baseStd defaultCrossStreamCommonSourceRate =
        10774471051662244044102796332023723655639733154388930771430988548342869427650253 /
          29777227182523189633577969836100472355562235702285660062381066635506250000 ∧
      baseStd (1 / 10) = 157525693 / 625 ∧ baseStd (1 / 10) / 8 = 157525693 / 5000 ∧
      baseStd (1 / 4) = 130000 ∧ baseStd (1 / 4) / 8 = 16250 ∧
      baseStd (1 / 2) = 31213 ∧ baseStd (1 / 2) / 8 = 31213 / 8 ∧
      baseStd 1 = 13 ∧ baseStd 1 / 8 = 13 / 8) ∧
    -- 2. Baseline restorative (+3 bits) under .instrumentalAndBroadCult: exact polynomial law & unique crossover c*
    ((∀ c : Rat, baseIBC c = (13 / 432) * (13 - 10 * c) ^ 2 * (13 - 9 * c) ^ 2) ∧
      (∀ c : Rat, ((baseIBC c / 8 : Rat) : ℝ) = h3BroadBaselineOddsReal (c : ℝ)) ∧
      (0 ≤ cStar ∧ cStar ≤ 1 ∧
        h3BroadBaselineOddsReal cStar = 1 ∧
        13 * (13 - 10 * cStar) ^ 2 * (13 - 9 * cStar) ^ 2 = 3456 ∧
        9405 / 10000 < cStar ∧ cStar < 9406 / 10000 ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 → (h3BroadBaselineOddsReal x = 1 ↔ x = cStar)) ∧
        (∀ c : Rat, 0 ≤ c → c ≤ 1 →
          ((c : ℝ) < cStar ↔ 1 < baseIBC c / 8) ∧
          (cStar < (c : ℝ) ↔ baseIBC c / 8 < 1))) ∧
      baseIBC 0 = 371293 / 432 ∧ baseIBC 0 / 8 = 371293 / 3456 ∧
      baseIBC defaultCrossStreamCommonSourceRate =
        249585140308745566212172365972870399513936196903637161259680906691529255338717437 /
          296381079771264412916098935610262109487170489370845814585696222921851648000000 ∧
      baseIBC (1 / 10) = 190333 / 300 ∧ baseIBC (1 / 10) / 8 = 190333 / 2400 ∧
      baseIBC (1 / 4) = 1177813 / 3072 ∧ baseIBC (1 / 4) / 8 = 1177813 / 24576 ∧
      baseIBC (1 / 2) = 3757 / 27 ∧ baseIBC (1 / 2) / 8 = 3757 / 216 ∧
      baseIBC (9 / 10) = 31213 / 2700 ∧ baseIBC (9 / 10) / 8 = 31213 / 21600 ∧ 1 < baseIBC (9 / 10) / 8 ∧
      baseIBC (19 / 20) = 5045677 / 691200 ∧ baseIBC (19 / 20) / 8 = 5045677 / 5529600 ∧ baseIBC (19 / 20) / 8 < 1 ∧
      baseIBC 1 = 13 / 3 ∧ baseIBC 1 / 8 = 13 / 24 ∧ baseIBC 1 / 8 < 1) ∧
    -- 3. Commissioned-agent rival (0 bits): identical across both calibrations, Agent across ALL c ∈ [0, 1]
    ((∀ c : Rat, agIBC c = agStd c) ∧
      (∀ c : Rat, 0 ≤ c → c ≤ 1 → agStd c ≤ 21 / 988 ∧ agStd c < 1) ∧
      agStd 0 = 1086939 / 27265901455 ∧
      agStd defaultCrossStreamCommonSourceRate =
        3057315909574472805350040817971053197733270360201213432147052535517402632500000 /
          75203631084674299097997018473144811678507973744953255215170401105340275270972634507 ∧
      agStd (1 / 10) = 559125 / 10475257403 ∧
      agStd (1 / 4) = 6816 / 78552175 ∧
      agStd (1 / 2) = 1086939 / 4651129054 ∧
      agStd 1 = 21 / 988) := by
  dsimp only
  have hBaseRaw : ∀ r ∈ baselineRestorativeReadings, r ∈ gridRawStrings := fun r hr =>
    List.mem_append_left _ hr
  have hBaseExp : ∀ r ∈ fastExpand baselineRestorativeReadings, r ∈ gridUniverse := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
      (fastExpand baselineRestorativeReadings).all (gridUniverse.contains ·) = true) r hr)
  have hAgRaw : ∀ r ∈ commissionedAgentRivalReadings, r ∈ gridRawStrings := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
      commissionedAgentRivalReadings.all (gridRawStrings.contains ·) = true) r hr)
  have hAgExp : ∀ r ∈ fastExpand commissionedAgentRivalReadings, r ∈ gridUniverse := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
      (fastExpand commissionedAgentRivalReadings).all (gridUniverse.contains ·) = true) r hr)
  rw [h3WeightedProjsOf_eq_fast .standard baselineRestorativeReadings hBaseRaw hBaseExp,
      h3WeightedProjsOf_eq_fast .instrumentalAndBroadCult baselineRestorativeReadings hBaseRaw hBaseExp,
      h3WeightedProjsOf_eq_fast .standard commissionedAgentRivalReadings hAgRaw hAgExp,
      h3WeightedProjsOf_eq_fast .instrumentalAndBroadCult commissionedAgentRivalReadings hAgRaw hAgExp]
  have hFiveStreamEq :
      publicStreamFactors ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
        isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) = List.replicate 5 13 := by
    decide +kernel
  have hAudit1 := hinge3_cross_stream_rate_and_nt_five_stream_audit.1
  have hAuditStream :
      ∀ c : Rat,
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        if c = 0 then (List.replicate 5 (13 : Rat)).prod else discountedStreamLR c (List.replicate 5 13) := by
    intro c
    unfold aggregateHinge3PrerogativeBFWithCrossStream
    change (if c = 0 then (publicStreamFactors _).prod else discountedStreamLR c (publicStreamFactors _)) = _
    rw [hFiveStreamEq]
  have hAuditMatch :
      ∀ c : Rat,
        (if c = 0 then (List.replicate 5 (13 : Rat)).prod else discountedStreamLR c (List.replicate 5 13)) =
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((fastDedup ["R.GA.MATT28.19.SHARED_DIVINE_NAME",
            "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.COL1.CREATOR_SUPREMACY",
            "R.ER.HEB1.ONTOLOGICAL_RADIANCE", "R.HIS.PLINY.DIVINE_WORSHIP"]).flatMap fun rid =>
            (projectEntries rid).filter isWeightedHinge3Projection) := by
    intro c
    have hFive2 :
        publicStreamFactors ((fastDedup ["R.GA.MATT28.19.SHARED_DIVINE_NAME",
          "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.COL1.CREATOR_SUPREMACY",
          "R.ER.HEB1.ONTOLOGICAL_RADIANCE", "R.HIS.PLINY.DIVINE_WORSHIP"]).flatMap fun rid =>
          (projectEntries rid).filter isWeightedHinge3Projection) = List.replicate 5 13 := by
      decide +kernel
    unfold aggregateHinge3PrerogativeBFWithCrossStream
    change _ = (if c = 0 then (publicStreamFactors _).prod else discountedStreamLR c (publicStreamFactors _))
    rw [hFive2]
  have hAgProjsEq :
      (((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
        isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult) =
      (((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
        isWeightedHinge3Projection).map (reweightHinge3Projection .standard) := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have hStdClosed : ∀ c : Rat,
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        13 * (13 - 12 * c) ^ 4 := by
      intro c
      rw [hAuditStream c]
      by_cases hc : c = 0
      · subst hc; norm_num
      · rw [ite_eq_right hc]
        have hRed : discountedStreamLR c (List.replicate 5 13) =
            singleAuthorJointLR c (List.replicate 5 13) := by
          unfold discountedStreamLR discountedStreamWithModel
          have hStep : (List.replicate 5 (13 : Rat)).any (fun f => decide (f ≤ 0)) = false ∧
              (List.replicate 5 (13 : Rat)).filter (fun f => decide (1 < f)) = List.replicate 5 13 ∧
              (List.replicate 5 (13 : Rat)).filter (fun f => decide (0 < f ∧ f < 1)) = [] := by
            decide +kernel
          rw [hStep.1, hStep.2.1, hStep.2.2]
          simp [discountedSameDirectionWithModel]
        rw [hRed, singleAuthorJointLR_replicate (by norm_num) (by decide)]
        ring
    have hStdBound : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
        13 / 8 ≤
          aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) / 8 ∧
        1 <
          aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) / 8 := by
      intro c _ hc1
      rw [hStdClosed c]
      have hBase : (1 : Rat) ≤ 13 - 12 * c := by linarith
      have hPow : (1 : Rat) ≤ (13 - 12 * c) ^ 4 := one_le_pow₀ hBase
      constructor <;> linarith
    have hMatch0 :
        aggregateHinge3PrerogativeBFWithCrossStream 0
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) = 371293 := by
      rw [hAuditStream 0, hAuditMatch 0]
      exact hAudit1.1
    have hMatchDef :
        aggregateHinge3PrerogativeBFWithCrossStream defaultCrossStreamCommonSourceRate
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        10774471051662244044102796332023723655639733154388930771430988548342869427650253 /
          29777227182523189633577969836100472355562235702285660062381066635506250000 := by
      rw [hAuditStream defaultCrossStreamCommonSourceRate,
          hAuditMatch defaultCrossStreamCommonSourceRate]
      exact hAudit1.2.1
    have hMatch1 :
        aggregateHinge3PrerogativeBFWithCrossStream 1
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) = 13 := by
      rw [hAuditStream 1, hAuditMatch 1]
      exact hAudit1.2.2.2.2
    exact ⟨hStdClosed, hStdBound,
      hMatch0, by rw [hMatch0],
      hMatchDef,
      by rw [hStdClosed]; norm_num, by rw [hStdClosed]; norm_num,
      by rw [hStdClosed]; norm_num, by rw [hStdClosed]; norm_num,
      by rw [hStdClosed]; norm_num, by rw [hStdClosed]; norm_num,
      hMatch1, by rw [hMatch1]⟩
  · have hIBCStream :
        publicStreamFactors ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
          isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) =
        [13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] := by
      decide +kernel
    have hIBCEq : ∀ c : Rat,
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) =
        if c = 0 then ([13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] : List Rat).prod
        else discountedStreamLR c [13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] := by
      intro c
      unfold aggregateHinge3PrerogativeBFWithCrossStream
      change (if c = 0 then (publicStreamFactors _).prod else discountedStreamLR c (publicStreamFactors _)) = _
      rw [hIBCStream]
    have hIBCClosed : ∀ c : Rat,
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) =
        (13 / 432) * (13 - 10 * c) ^ 2 * (13 - 9 * c) ^ 2 := by
      intro c
      rw [hIBCEq c]
      by_cases hc : c = 0
      · subst hc; norm_num
      · rw [ite_eq_right hc]
        have hFilt : ([13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] : List Rat).any (fun f => decide (f ≤ 0)) = false ∧
            ([13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] : List Rat).filter (fun f => decide (1 < f)) =
              [13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] ∧
            ([13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] : List Rat).filter (fun f => decide (0 < f ∧ f < 1)) = [] ∧
            extractMax ([13 / 3, 13 / 3, 13 / 3, 13 / 4, 13 / 4] : List Rat) =
              some (13 / 3, [13 / 3, 13 / 3, 13 / 4, 13 / 4]) := by
          decide +kernel
        unfold discountedStreamLR discountedStreamWithModel
        rw [hFilt.1, hFilt.2.1, hFilt.2.2.1]
        simp only [Bool.false_eq_true, ↓reduceIte, discountedSameDirectionWithModel,
          singleAuthorJointLR, empiricalJointLR, monotoneCopyStarLR,
          hFilt.1, hFilt.2.1, hFilt.2.2.1, sameSideCopyStar, hFilt.2.2.2,
          extractMax, List.map_nil, List.map_cons, List.prod_cons, List.prod_nil,
          div_one, mul_one]
        ring
    have hIBCCast : ∀ c : Rat,
        ((aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) / 8 : Rat) : ℝ) =
        h3BroadBaselineOddsReal (c : ℝ) := by
      intro c
      rw [hIBCClosed c]
      unfold h3BroadBaselineOddsReal
      push_cast
      ring
    -- Exact algebraic analysis of h3BroadBaselineCrossoverRate
    set R : ℝ := Real.sqrt (3456 / 13)
    set S : ℝ := Real.sqrt (169 + 360 * R)
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hRsq : R ^ 2 = 3456 / 13 := Real.sq_sqrt (by norm_num)
    have hSpos : 0 < 169 + 360 * R := by linarith
    have hSsq : S ^ 2 = 169 + 360 * R := Real.sq_sqrt hSpos.le
    have hRlo : (12 : ℝ) ≤ R := by
      have h : Real.sqrt 144 ≤ R := Real.sqrt_le_sqrt (by norm_num)
      have h12 : Real.sqrt 144 = 12 := by
        rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hRhi : R ≤ 169 := by
      have h : R ≤ Real.sqrt (169 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      rw [Real.sqrt_sq (by norm_num)] at h
      exact h
    have hSlo : (67 : ℝ) ≤ S := by
      have h : Real.sqrt (67 ^ 2) ≤ S := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_sq (by norm_num)] at h
      exact h
    have hShi : S ≤ 247 := by
      have h : S ≤ Real.sqrt (247 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_sq (by norm_num)] at h
      exact h
    have hcStar0 : 0 ≤ h3BroadBaselineCrossoverRate := by
      change 0 ≤ (247 - S) / 180; linarith
    have hcStar1 : h3BroadBaselineCrossoverRate ≤ 1 := by
      change (247 - S) / 180 ≤ 1; linarith
    have hcStarProd :
        (13 - 10 * h3BroadBaselineCrossoverRate) * (13 - 9 * h3BroadBaselineCrossoverRate) = R := by
      change (13 - 10 * ((247 - S) / 180)) * (13 - 9 * ((247 - S) / 180)) = R
      have hAlg : (13 - 10 * ((247 - S) / 180)) * (13 - 9 * ((247 - S) / 180)) =
          (S ^ 2 - 169) / 360 := by ring
      rw [hAlg, hSsq]
      ring
    have hcStarEq : h3BroadBaselineOddsReal h3BroadBaselineCrossoverRate = 1 := by
      unfold h3BroadBaselineOddsReal
      have hSq : (13 - 10 * h3BroadBaselineCrossoverRate) ^ 2 *
          (13 - 9 * h3BroadBaselineCrossoverRate) ^ 2 =
          ((13 - 10 * h3BroadBaselineCrossoverRate) * (13 - 9 * h3BroadBaselineCrossoverRate)) ^ 2 := by ring
      rw [mul_assoc, hSq, hcStarProd, hRsq]
      norm_num
    have hcStarPoly :
        13 * (13 - 10 * h3BroadBaselineCrossoverRate) ^ 2 *
          (13 - 9 * h3BroadBaselineCrossoverRate) ^ 2 = 3456 := by
      have h := hcStarEq
      unfold h3BroadBaselineOddsReal at h
      linarith
    have hStrictAnti : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x < y →
        h3BroadBaselineOddsReal y < h3BroadBaselineOddsReal x := by
      intro x y hx0 hy1 hxy
      unfold h3BroadBaselineOddsReal
      have h10y : 0 < 13 - 10 * y := by linarith
      have h10x : 13 - 10 * y < 13 - 10 * x := by linarith
      have h9y : 0 < 13 - 9 * y := by linarith
      have h9x : 13 - 9 * y < 13 - 9 * x := by linarith
      have hsq10 : (13 - 10 * y) ^ 2 < (13 - 10 * x) ^ 2 := by nlinarith
      have hsq9 : (13 - 9 * y) ^ 2 < (13 - 9 * x) ^ 2 := by nlinarith
      have hsq10_pos : 0 < (13 - 10 * y) ^ 2 := by positivity
      have hsq9_pos : 0 < (13 - 9 * y) ^ 2 := by positivity
      nlinarith
    have hLoVal : (1 : ℝ) < h3BroadBaselineOddsReal (9405 / 10000) := by
      unfold h3BroadBaselineOddsReal; norm_num
    have hHiVal : h3BroadBaselineOddsReal (9406 / 10000) < 1 := by
      unfold h3BroadBaselineOddsReal; norm_num
    have hcStarLo : (9405 / 10000 : ℝ) < h3BroadBaselineCrossoverRate := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h := hStrictAnti _ _ hcStar0 (by norm_num) hlt
        rw [hcStarEq] at h; linarith
      · rw [← heq, hcStarEq] at hLoVal; linarith
    have hcStarHi : h3BroadBaselineCrossoverRate < (9406 / 10000 : ℝ) := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h := hStrictAnti _ _ (by norm_num) hcStar1 hlt
        rw [hcStarEq] at h; linarith
      · rw [heq, hcStarEq] at hHiVal; linarith
    have hcStarUniq : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (h3BroadBaselineOddsReal x = 1 ↔ x = h3BroadBaselineCrossoverRate) := by
      intro x hx0 hx1
      constructor
      · intro hEq
        rcases lt_trichotomy x h3BroadBaselineCrossoverRate with hlt | heq | hgt
        · have h := hStrictAnti x _ hx0 hcStar1 hlt; linarith
        · exact heq
        · have h := hStrictAnti _ x hcStar0 hx1 hgt; linarith
      · intro hEq; rw [hEq, hcStarEq]
    have hSignLaw : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
        ((c : ℝ) < h3BroadBaselineCrossoverRate ↔
          1 < aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) / 8) ∧
        (h3BroadBaselineCrossoverRate < (c : ℝ) ↔
          aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) / 8 < 1) := by
      intro c hc0 hc1
      have hc0R : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
      have hc1R : (c : ℝ) ≤ 1 := by exact_mod_cast hc1
      have hGtIff : (1 : ℝ) < h3BroadBaselineOddsReal (c : ℝ) ↔
          (1 : Rat) < aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) / 8 := by
        rw [← hIBCCast c]
        exact_mod_cast Iff.rfl
      have hLtIff : h3BroadBaselineOddsReal (c : ℝ) < 1 ↔
          aggregateHinge3PrerogativeBFWithCrossStream c
            ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
              isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) / 8 < 1 := by
        rw [← hIBCCast c]
        exact_mod_cast Iff.rfl
      rw [← hGtIff, ← hLtIff]
      refine ⟨⟨fun hlt => by rw [← hcStarEq]; exact hStrictAnti _ _ hc0R hcStar1 hlt,
               fun hgt => by
                 by_contra hge; push Not at hge
                 rcases lt_or_eq_of_le hge with hlt | heq
                 · have h := hStrictAnti _ _ hcStar0 hc1R hlt; linarith
                 · rw [← heq, hcStarEq] at hgt; linarith⟩,
              ⟨fun hgt => by rw [← hcStarEq]; exact hStrictAnti _ _ hcStar0 hc1R hgt,
               fun hlt => by
                 by_contra hle; push Not at hle
                 rcases lt_or_eq_of_le hle with hlt' | heq
                 · have h := hStrictAnti _ _ hc0R hcStar1 hlt'; linarith
                 · rw [heq, hcStarEq] at hlt; linarith⟩⟩
    have hIDef :
        aggregateHinge3PrerogativeBFWithCrossStream defaultCrossStreamCommonSourceRate
          ((((fastExpand baselineRestorativeReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .instrumentalAndBroadCult)) =
        249585140308745566212172365972870399513936196903637161259680906691529255338717437 /
          296381079771264412916098935610262109487170489370845814585696222921851648000000 := by
      rw [hIBCClosed]; decide +kernel
    exact ⟨hIBCClosed, hIBCCast,
      ⟨hcStar0, hcStar1, hcStarEq, hcStarPoly, hcStarLo, hcStarHi, hcStarUniq, hSignLaw⟩,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num,
      hIDef,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num,
      by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num, by rw [hIBCClosed]; norm_num⟩
  · have hAgStream :
        publicStreamFactors ((((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
          isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        [3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13] := by
      decide +kernel
    have hAgEq : ∀ c : Rat,
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        let fs : List Rat := [3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13]
        if c = 0 then fs.prod else discountedStreamLR c fs := by
      intro c
      unfold aggregateHinge3PrerogativeBFWithCrossStream
      change (if c = 0 then (publicStreamFactors _).prod else discountedStreamLR c (publicStreamFactors _)) = _
      rw [hAgStream]
    have hAgClosed : ∀ c : Rat,
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        1 / ((988 / 21) *
          ((1 - c) * (13 / 3) + c) * ((1 - c) * (13 / 6) + c) *
          ((1 - c) * (50245 / 1917) + c) * ((1 - c) * (13 / 6) + c)) := by
      intro c
      rw [hAgEq c]
      by_cases hc : c = 0
      · subst hc; norm_num
      · rw [ite_eq_right hc]
        have hFilt : ([3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13] : List Rat).any (fun f => decide (f ≤ 0)) = false ∧
            ([3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13] : List Rat).filter (fun f => decide (1 < f)) = [] ∧
            ([3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13] : List Rat).filter (fun f => decide (0 < f ∧ f < 1)) =
              [3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13] ∧
            ([3 / 13, 21 / 988, 6 / 13, 1917 / 50245, 6 / 13] : List Rat).map (1 / ·) =
              [13 / 3, 988 / 21, 13 / 6, 50245 / 1917, 13 / 6] ∧
            ([13 / 3, 988 / 21, 13 / 6, 50245 / 1917, 13 / 6] : List Rat).any (fun f => decide (f ≤ 0)) = false ∧
            ([13 / 3, 988 / 21, 13 / 6, 50245 / 1917, 13 / 6] : List Rat).filter (fun f => decide (1 < f)) =
              [13 / 3, 988 / 21, 13 / 6, 50245 / 1917, 13 / 6] ∧
            ([13 / 3, 988 / 21, 13 / 6, 50245 / 1917, 13 / 6] : List Rat).filter (fun f => decide (0 < f ∧ f < 1)) = [] ∧
            extractMax ([13 / 3, 988 / 21, 13 / 6, 50245 / 1917, 13 / 6] : List Rat) =
              some (988 / 21, [13 / 3, 50245 / 1917, 13 / 6, 13 / 6]) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [extractMax] <;> norm_num
        unfold discountedStreamLR discountedStreamWithModel
        rw [hFilt.1, hFilt.2.1, hFilt.2.2.1]
        simp only [Bool.false_eq_true, ↓reduceIte, discountedSameDirectionWithModel,
          hFilt.2.2.2.1, singleAuthorJointLR, empiricalJointLR, monotoneCopyStarLR,
          hFilt.2.2.2.2.1, hFilt.2.2.2.2.2.1, hFilt.2.2.2.2.2.2.1, sameSideCopyStar,
          hFilt.2.2.2.2.2.2.2, extractMax, List.map_nil, List.map_cons, List.prod_cons,
          List.prod_nil, div_one, one_mul, mul_one]
        ring
    have hAgBound : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) ≤ 21 / 988 ∧
        aggregateHinge3PrerogativeBFWithCrossStream c
          ((((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) < 1 := by
      intro c _ hc1
      rw [hAgClosed c]
      have hf1 : (1 : Rat) ≤ (1 - c) * (13 / 3) + c := by linarith
      have hf2 : (1 : Rat) ≤ (1 - c) * (13 / 6) + c := by linarith
      have hf3 : (1 : Rat) ≤ (1 - c) * (50245 / 1917) + c := by linarith
      have hDen : (988 / 21 : Rat) ≤ (988 / 21) *
          ((1 - c) * (13 / 3) + c) * ((1 - c) * (13 / 6) + c) *
          ((1 - c) * (50245 / 1917) + c) * ((1 - c) * (13 / 6) + c) := by
        have h12 : (1 : Rat) ≤ ((1 - c) * (13 / 3) + c) * ((1 - c) * (13 / 6) + c) := by nlinarith
        have h34 : (1 : Rat) ≤ ((1 - c) * (50245 / 1917) + c) * ((1 - c) * (13 / 6) + c) := by nlinarith
        have h1234 : (1 : Rat) ≤ (((1 - c) * (13 / 3) + c) * ((1 - c) * (13 / 6) + c)) *
            (((1 - c) * (50245 / 1917) + c) * ((1 - c) * (13 / 6) + c)) := by nlinarith
        linarith
      have hLe : 1 / ((988 / 21 : Rat) *
          ((1 - c) * (13 / 3) + c) * ((1 - c) * (13 / 6) + c) *
          ((1 - c) * (50245 / 1917) + c) * ((1 - c) * (13 / 6) + c)) ≤ 21 / 988 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      exact ⟨hLe, lt_of_le_of_lt hLe (by norm_num)⟩
    have hADef :
        aggregateHinge3PrerogativeBFWithCrossStream defaultCrossStreamCommonSourceRate
          ((((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
            isWeightedHinge3Projection).map (reweightHinge3Projection .standard)) =
        3057315909574472805350040817971053197733270360201213432147052535517402632500000 /
          75203631084674299097997018473144811678507973744953255215170401105340275270972634507 := by
      rw [hAgClosed]; decide +kernel
    refine ⟨fun c => by rw [hAgProjsEq], hAgBound,
      by rw [hAgClosed]; norm_num,
      hADef,
      by rw [hAgClosed]; norm_num,
      by rw [hAgClosed]; norm_num,
      by rw [hAgClosed]; norm_num,
      by rw [hAgClosed]; norm_num⟩

end PartIHinge3JointSensitivity

/-! ## Part II: Unified 5-Layer Shared Realization and Minimal Inconsistent Subsets -/

section PartIIUnifiedSharedModel

private theorem commissionedAgentRival_compiles_certified :
    compileCertifiedProfileFromReadings
      "commissionedAgentRival"
      "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
      commissionedAgentRivalReadings standardPhilologyDossiers .standard .globalClause =
    .ok commissionedAgentRival ∧
    commissionedAgentRival.profileId = "commissionedAgentRival" ∧
    commissionedAgentRival.profileLabel =
      "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)" := by
  have hRaw : ∀ r ∈ commissionedAgentRivalReadings, r ∈ alignedRawStrings := fun r hr =>
    gridRaw_sub_alignedRaw (List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
      commissionedAgentRivalReadings.all (gridRawStrings.contains ·) = true) r hr))
  have hExpUniv : ∀ r ∈ fastExpand commissionedAgentRivalReadings, r ∈ alignedUniverse := fun r hr =>
    gridUniverse_sub_alignedUniverse (List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
      (fastExpand commissionedAgentRivalReadings).all (gridUniverse.contains ·) = true) r hr))
  have hCont : declaresAllContestedHinge3Passages (fastExpand commissionedAgentRivalReadings) = true := by
    decide +kernel
  have hSrc : ∀ pr ∈ ((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
      isHinge3PassageProjection, pr.sourceReadingId ∈ gridSourceCheckStrings := fun pr hpr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
      (((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
        isHinge3PassageProjection).all (fun q => gridSourceCheckStrings.contains q.sourceReadingId) = true) pr hpr)
  have hEp : (((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter fun pr =>
      pr.strength == .supports &&
      (pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
       pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")) = [] := by
    decide +kernel
  have hFast :
      compileCertifiedProfileFromReadings
        "commissionedAgentRival"
        "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
        commissionedAgentRivalReadings standardPhilologyDossiers .standard .globalClause =
      publicCompileTail
        "commissionedAgentRival"
        "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
        (fastExpand commissionedAgentRivalReadings)
        ((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading)
        fastSourceId .standard .globalClause :=
    compileCertified_eq_fast
      "commissionedAgentRival"
      "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
      "R.OT.EXOD.3.14.ASEITY" "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
      commissionedAgentRivalReadings.tail.tail
      hRaw hExpUniv hCont hSrc hEp .standard .globalClause
  have hTailOk :
      ∃ p : InterpretationProfile,
        publicCompileTail
          "commissionedAgentRival"
          "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
          (fastExpand commissionedAgentRivalReadings)
          ((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading)
          fastSourceId .standard .globalClause = .ok p ∧
        p.profileId = "commissionedAgentRival" ∧
        p.profileLabel = "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)" := by
    let res := publicCompileTail
      "commissionedAgentRival"
      "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
      (fastExpand commissionedAgentRivalReadings)
      ((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading)
      fastSourceId .standard .globalClause
    have hChk : (match res with
      | .ok p =>
        p.profileId == "commissionedAgentRival" &&
        p.profileLabel == "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
      | .error _ => false) = true := by decide +kernel
    cases hEq : res with
    | error e => rw [hEq] at hChk; cases hChk
    | ok p =>
      rw [hEq] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      exact ⟨p, hEq, hChk.1, hChk.2⟩
  rcases hTailOk with ⟨p, hp, hPid, hPlbl⟩
  have hCertOk :
      compileCertifiedProfileFromReadings
        "commissionedAgentRival"
        "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
        commissionedAgentRivalReadings standardPhilologyDossiers .standard .globalClause = .ok p :=
    hFast.trans hp
  have hCompOk := compileCertified_ok_implies_compileProfile hCertOk
  have hRivalEq : commissionedAgentRival = p := by
    unfold commissionedAgentRival
    change (match compileProfileFromReadings
        "commissionedAgentRival"
        "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
        commissionedAgentRivalReadings standardPhilologyDossiers neutralCalibrationBase
        .standard true .globalClause with | .ok q => q | .error _ => neutralCalibrationBase) = p
    rw [hCompOk]
  rw [hRivalEq]
  exact ⟨hCertOk, hPid, hPlbl⟩

/-- Concrete kernel-certified `CertifiedProfile` witness for
`commissionedAgentRival`, compiled through `compileCertifiedProfileFromReadings`
under `standardPhilologyDossiers`. -/
def commissionedAgentCertifiedProfile : CertifiedProfile where
  profile := commissionedAgentRival
  rawReadings := commissionedAgentRivalReadings
  dossiers := standardPhilologyDossiers
  h3Mode := .standard
  clauseMode := .globalClause
  certified := by
    have h := commissionedAgentRival_compiles_certified
    rw [h.2.1, h.2.2]
    exact h.1

/-- Raw reading list for the 8-profile certified lattice indexed by
`(a, c, d) : Bool × Bool × Bool`, varying Hinges 1, 3, and 4 independently:
- `a = true`: `"R.OT.EXOD.3.14.ASEITY"` (`.sourceKeepsPledge`);
  `a = false`: `"R.PREMX.H1.PRIMITIVE_GROUND"` (`.localAgentKeepsPledge`);
- `c = true`: Creator-side baseline Hinge 3 readings (`.creatorFavored`);
  `c = false`: `commissionedAgentRivalReadings` Hinge 3 readings (`.commissionedAgentFavored`);
- `d = true`: `"R.PREMX.H4.SCALAR_MARGIN"` (`.almostSureReconciliation`,
  `hinge4Dynamics = .uniformCap 1 2`);
  `d = false`: `"R.GA.MATT12.32.IRREVOCABLE_REFUSAL"` (`.hardeningBreaksOpenFuture`,
  `hinge4Dynamics = .hardeningAfter 3`). -/
def alignedLatticeReadings (a c d : Bool) : List String :=
  let base := if c then baselineRestorativeReadings else commissionedAgentRivalReadings
  base.map fun r =>
    if !a && r == "R.OT.EXOD.3.14.ASEITY" then "R.PREMX.H1.PRIMITIVE_GROUND"
    else if !d && r == "R.PREMX.H4.SCALAR_MARGIN" then "R.GA.MATT12.32.IRREVOCABLE_REFUSAL"
    else r

/-- Profile ID for each vertex `(a, c, d)` of the 8-profile certified lattice. -/
def alignedLatticeProfileId (a c d : Bool) : String :=
  s!"aligned_h1_{a}_h3_{c}_h4_{d}"

/-- Profile label for each vertex `(a, c, d)` of the 8-profile certified lattice. -/
def alignedLatticeProfileLabel (a c d : Bool) : String :=
  s!"Aligned certified lattice profile (H1={a}, H3={c}, H4={d})"

private def alignedLatticeProfile (a c d : Bool) : InterpretationProfile :=
  match publicCompileTail
      (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
      (fastExpand (alignedLatticeReadings a c d))
      ((fastExpand (alignedLatticeReadings a c d)).flatMap fastProjOfReading)
      fastSourceId .standard .globalClause with
  | .ok p => p
  | .error _ => neutralCalibrationBase

private theorem alignedLatticeProfile_spec (a c d : Bool) :
    compileCertifiedProfileFromReadings
      (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
      (alignedLatticeReadings a c d) standardPhilologyDossiers .standard .globalClause =
        .ok (alignedLatticeProfile a c d) ∧
    (alignedLatticeProfile a c d).profileId = alignedLatticeProfileId a c d ∧
    (alignedLatticeProfile a c d).profileLabel = alignedLatticeProfileLabel a c d ∧
    (evalHinge1 (alignedLatticeProfile a c d)).status =
      (if a then .sourceKeepsPledge else .localAgentKeepsPledge) ∧
    (evalHinge3 (alignedLatticeProfile a c d)).status =
      (if c then .creatorFavored else .commissionedAgentFavored) ∧
    (evalHinge4 (alignedLatticeProfile a c d)).status =
      (if d then .almostSureReconciliation else .hardeningBreaksOpenFuture) ∧
    (alignedLatticeProfile a c d).hinge4Dynamics =
      (if d then .uniformCap 1 2 else .hardeningAfter 3) := by
  have hCons :
      alignedLatticeReadings a c d =
        (if a then "R.OT.EXOD.3.14.ASEITY" else "R.PREMX.H1.PRIMITIVE_GROUND") ::
        "R.OT.PS.22.1-2.UNANSWERED_ADDRESS" ::
        (alignedLatticeReadings a c d).tail.tail := by
    cases a <;> cases c <;> cases d <;> rfl
  have hRaw : ∀ r ∈ alignedLatticeReadings a c d, r ∈ alignedRawStrings := by
    intro r hr
    cases a <;> cases c <;> cases d <;>
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
        (alignedLatticeReadings _ _ _).all (alignedRawStrings.contains ·) = true) r hr)
  have hExpUniv : ∀ r ∈ fastExpand (alignedLatticeReadings a c d), r ∈ alignedUniverse := by
    intro r hr
    cases a <;> cases c <;> cases d <;>
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
        (fastExpand (alignedLatticeReadings _ _ _)).all (alignedUniverse.contains ·) = true) r hr)
  have hCont : declaresAllContestedHinge3Passages (fastExpand (alignedLatticeReadings a c d)) = true := by
    cases a <;> cases c <;> cases d <;> decide +kernel
  have hSrc : ∀ pr ∈ ((fastExpand (alignedLatticeReadings a c d)).flatMap fastProjOfReading).filter
      isHinge3PassageProjection, pr.sourceReadingId ∈ gridSourceCheckStrings := by
    intro pr hpr
    cases a <;> cases c <;> cases d <;>
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
        (((fastExpand (alignedLatticeReadings _ _ _)).flatMap fastProjOfReading).filter
          isHinge3PassageProjection).all (fun q => gridSourceCheckStrings.contains q.sourceReadingId) = true) pr hpr)
  have hEp : (((fastExpand (alignedLatticeReadings a c d)).flatMap fastProjOfReading).filter fun pr =>
      pr.strength == .supports &&
      (pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX" ||
       pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES")) = [] := by
    cases a <;> cases c <;> cases d <;> decide +kernel
  have hFast :
      compileCertifiedProfileFromReadings
        (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
        (alignedLatticeReadings a c d) standardPhilologyDossiers .standard .globalClause =
      publicCompileTail
        (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
        (fastExpand (alignedLatticeReadings a c d))
        ((fastExpand (alignedLatticeReadings a c d)).flatMap fastProjOfReading)
        fastSourceId .standard .globalClause := by
    have hCE := compileCertified_eq_fast
      (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
      (if a then "R.OT.EXOD.3.14.ASEITY" else "R.PREMX.H1.PRIMITIVE_GROUND")
      "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
      (alignedLatticeReadings a c d).tail.tail
      (by intro r hr; rw [← hCons] at hr; exact hRaw r hr)
      (by intro r hr; rw [← hCons] at hr; exact hExpUniv r hr)
      (by rw [← hCons]; exact hCont)
      (by intro pr hpr; rw [← hCons] at hpr; exact hSrc pr hpr)
      (by rw [← hCons]; exact hEp)
      .standard .globalClause
    rw [← hCons] at hCE
    exact hCE
  have hChk : (match publicCompileTail
      (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
      (fastExpand (alignedLatticeReadings a c d))
      ((fastExpand (alignedLatticeReadings a c d)).flatMap fastProjOfReading)
      fastSourceId .standard .globalClause with
    | .ok p =>
      p.profileId == alignedLatticeProfileId a c d &&
      p.profileLabel == alignedLatticeProfileLabel a c d &&
      (evalHinge1 p).status == (if a then .sourceKeepsPledge else .localAgentKeepsPledge) &&
      (evalHinge3 p).status == (if c then .creatorFavored else .commissionedAgentFavored) &&
      (evalHinge4 p).status == (if d then .almostSureReconciliation else .hardeningBreaksOpenFuture) &&
      p.hinge4Dynamics == (if d then .uniformCap 1 2 else .hardeningAfter 3)
    | .error _ => false) = true := by
    cases a <;> cases c <;> cases d <;> decide +kernel
  generalize hRes : publicCompileTail
    (alignedLatticeProfileId a c d) (alignedLatticeProfileLabel a c d)
    (fastExpand (alignedLatticeReadings a c d))
    ((fastExpand (alignedLatticeReadings a c d)).flatMap fastProjOfReading)
    fastSourceId .standard .globalClause = res at hFast hChk
  cases res with
  | error e => cases hChk
  | ok p =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    have hProfEq : alignedLatticeProfile a c d = p := by
      unfold alignedLatticeProfile
      rw [hRes]
    rw [hProfEq]
    exact ⟨hFast, hChk.1.1.1.1.1, hChk.1.1.1.1.2, hChk.1.1.1.2, hChk.1.1.2, hChk.1.2, hChk.2⟩

/-- Eight-vertex kernel-certified `CertifiedProfile` lattice indexed by
`(a, c, d) : Bool × Bool × Bool`, compiled directly through
`compileCertifiedProfileFromReadings` under `standardPhilologyDossiers` so
Hinges 1, 3, and 4 all vary in exact lockstep with the 16 aligned `Cosmos`
worlds. -/
def alignedCertifiedProfile (a c d : Bool) : CertifiedProfile where
  profile := alignedLatticeProfile a c d
  rawReadings := alignedLatticeReadings a c d
  dossiers := standardPhilologyDossiers
  h3Mode := .standard
  clauseMode := .globalClause
  certified := by
    have h := alignedLatticeProfile_spec a c d
    rw [h.2.1, h.2.2.1]
    exact h.1

/-- Alignment predicate locking a `Cosmos` Hinge 3 speaker mode (`SourceSpeaker`
vs. `CommissionedSpeaker`) biconditionally to an `InterpretationProfile`'s
evaluated Hinge 3 verdict (`.creatorFavored` vs. `.commissionedAgentFavored`). -/
def H3ProfileAligned (C : Cosmos) (prof : InterpretationProfile) : Prop :=
  (SourceSpeaker C ↔ (evalHinge3 prof).status = .creatorFavored) ∧
  (CommissionedSpeaker C ↔ (evalHinge3 prof).status = .commissionedAgentFavored)

/-- Multi-hinge cross-layer alignment predicate locking a `Cosmos` across ALL
THREE compiled Hinges (`H1`, `H3`, `H4`) biconditionally to an
`InterpretationProfile`'s evaluated verdicts:
1. Hinge 1: `SourcePromiseOwner C ↔ (evalHinge1 prof).status = .sourceKeepsPledge`
   and `LocalAgentPromiseOwner C ↔ (evalHinge1 prof).status = .localAgentKeepsPledge`.
2. Hinge 3: `H3ProfileAligned C prof`.
3. Hinge 4: `VoluntarilyReconciledFinality C ↔ (evalHinge4 prof).status = .almostSureReconciliation`
   and `¬ VoluntarilyReconciledFinality C ↔ (evalHinge4 prof).status = .hardeningBreaksOpenFuture`. -/
def MultiHingeProfileAligned (C : Cosmos) (prof : InterpretationProfile) : Prop :=
  (SourcePromiseOwner C ↔ (evalHinge1 prof).status = .sourceKeepsPledge) ∧
  (LocalAgentPromiseOwner C ↔ (evalHinge1 prof).status = .localAgentKeepsPledge) ∧
  H3ProfileAligned C prof ∧
  (VoluntarilyReconciledFinality C ↔ (evalHinge4 prof).status = .almostSureReconciliation) ∧
  (¬ VoluntarilyReconciledFinality C ↔
    (evalHinge4 prof).status = .hardeningBreaksOpenFuture)

/-- Unified 5-layer shared realization simultaneously carrying:
1. the aligned 4-bit hinge choice coordinates (`choices`),
2. the single-carrier `Cosmos` realizing the 10-rung ladder and chained forcing (`cosmos`),
3. a kernel-certified compiled reading profile (`certProfile`),
4. an operational response system (`opSystem`),
5. a creator moral arena (`moralArena`), and
6. a Hinge 4 finality hazard schedule (`finalityHazard`). -/
structure UnifiedSharedModel where
  choices : AlignedHingeChoices
  cosmos : Cosmos
  certProfile : CertifiedProfile
  opSystem : OperationalResponseSystem
  moralArena : CreatorMoralArena
  finalityHazard : ℕ → ℝ

/-- Geometric half-life finality hazard (`h(t) = 1 / 2` for all `t : ℕ`),
satisfying `0 ≤ h(t) ≤ 1`, the exact certified per-step resistance cap
`1 - h(t) = 1 / 2 ≤ 1 / 2` under `.uniformCap 1 2`, and exact survival
`surv geometricHalfHazard T = (1 / 2) ^ T → 0`. -/
noncomputable def geometricHalfHazard : ℕ → ℝ := fun _ => 1 / 2

/-- Five-layer cross-domain coherence predicate on `M : UnifiedSharedModel`:
1. Attribute ladder + chained forcing aligned to `M.choices`;
2. Certified philological/reading evaluation + `MultiHingeProfileAligned`
   (simultaneously coupling Hinges 1, 3, and 4 between `M.cosmos` and
   `M.certProfile.profile`);
3. Policy-coupled operational-to-moral correspondence:
   `M.moralArena.policy = M.cosmos.policy` directly couples Layer 1 to Layer 3,
   alongside admissible 6-engine `M.opSystem`, `ExecutionLevelRealization`,
   `FreeTruthfulEndorsement`, `ValueBridge`, `CovenantLoveCreator`, and
   `FiveStructuralInvariants` (across the 16 aligned worlds, `M.cosmos.policy`
   equals `covenantPolicy`, locking `M.moralArena.policy` and all six engines);
4. Public-observation `ObsEq` archive quotient (`16 -> 16 -> 8`, seeing only
   bit `d` at `n ≥ 11` and leaving `a, b, c` invisible), paired separately with
   the non-public `CommissionRecord` speaker equality
   `M.cosmos.commission.agent = M.cosmos.commission.issuer` tracking bit `c`;
5. Valid `[0, 1]`-bounded, unconditionally cap-compliant finality hazard dynamics
   (`0 ≤ M.finalityHazard t ≤ 1` for all `t`, and unconditionally whenever the
   certified profile sets `hinge4Dynamics = .uniformCap num den` with `0 < den`,
   every step obeys the certified per-step stay cap
   `1 - M.finalityHazard t ≤ (num : ℝ) / (den : ℝ)`), coupled biconditionally
   to Hinge 4 (`surv → 0` when reconciled, permanent `> 1 / 2` refusal floor
   when non-reconciled). -/
def UnifiedModelCoherent (M : UnifiedSharedModel) : Prop :=
  -- Layer 1: Attribute ladder + chained forcing
  (CoherentChainedPremises M.cosmos ∧ AllTen M.cosmos ∧
    M.cosmos = realizeAlignedChained M.choices) ∧
  -- Layer 2: Certified profile + multi-hinge (H1, H3, H4) alignment
  ((evaluateCertifiedProfile M.certProfile).isPhilologicallyAdmissible = true ∧
    (evaluateCertifiedProfile M.certProfile).isReadingConsistent = true ∧
    MultiHingeProfileAligned M.cosmos M.certProfile.profile) ∧
  -- Layer 3: Policy-coupled execution-level operational-to-moral correspondence
  (M.moralArena.policy = M.cosmos.policy ∧
    AdmissibleSystem M.opSystem ∧
    (∀ i : Fin 6, EngineReq i M.opSystem) ∧
    ExecutionLevelRealization M.opSystem M.moralArena ∧
    FreeTruthfulEndorsement M.moralArena ∧
    ValueBridge M.moralArena ∧
    CovenantLoveCreator M.moralArena ∧
    FiveStructuralInvariants M.moralArena) ∧
  -- Layer 4: Public-observation ObsEq archive quotient (16 -> 16 -> 8) + private CommissionRecord bit
  ((∀ n : ℕ, alignedCompatibleCount M.choices n = if n ≤ 10 then 16 else 8) ∧
    (SourceSpeaker M.cosmos ↔ M.choices.2.2.1 = true) ∧
    ((M.cosmos.commission.agent = M.cosmos.commission.issuer) ↔ M.choices.2.2.1 = true)) ∧
  -- Layer 5: Valid [0, 1]-bounded, unconditionally cap-compliant finality hazard dynamics coupled to Hinge 4
  ((∀ t : ℕ, 0 ≤ M.finalityHazard t ∧ M.finalityHazard t ≤ 1) ∧
    (∀ num den : ℕ, M.certProfile.profile.hinge4Dynamics = .uniformCap num den →
      0 < den → ∀ t : ℕ, 1 - M.finalityHazard t ≤ (num : ℝ) / (den : ℝ)) ∧
    (VoluntarilyReconciledFinality M.cosmos ↔
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → surv M.finalityHazard T < ε) ∧
    (¬ VoluntarilyReconciledFinality M.cosmos ↔
      ∀ T : ℕ, 1 / 2 < surv M.finalityHazard T))

/-- Canonical 5-layer unified model realizing every 4-bit aligned choice tuple
`p = (a, b, c, d) : AlignedHingeChoices`, pairing `realizeAlignedChained p`
with the matching `(a, c, d)` certified profile from `alignedCertifiedProfile`,
policy-coupled operational/moral realization (`covenantPolicy`), and `[0, 1]`-
bounded, cap-compliant finality hazard (`geometricHalfHazard` vs. `coercedHazard`). -/
noncomputable def canonicalUnifiedModel (p : AlignedHingeChoices) : UnifiedSharedModel where
  choices := p
  cosmos := realizeAlignedChained p
  certProfile := alignedCertifiedProfile p.1 p.2.2.1 p.2.2.2
  opSystem := canonicalResponseSystem
  moralArena := fixedArena covenantPolicy
  finalityHazard := if p.2.2.2 then geometricHalfHazard else coercedHazard

private theorem agentRival_evalHinge3_agent :
    (evalHinge3 commissionedAgentRival).status = .commissionedAgentFavored := by
  have hCert := commissionedAgentRival_compiles_certified.1
  have hFast :
      compileCertifiedProfileFromReadings
        "commissionedAgentRival"
        "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
        commissionedAgentRivalReadings standardPhilologyDossiers .standard .globalClause =
      publicCompileTail
        "commissionedAgentRival"
        "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
        (fastExpand commissionedAgentRivalReadings)
        ((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading)
        fastSourceId .standard .globalClause :=
    compileCertified_eq_fast
      "commissionedAgentRival"
      "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
      "R.OT.EXOD.3.14.ASEITY" "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
      commissionedAgentRivalReadings.tail.tail
      (fun r hr => gridRaw_sub_alignedRaw (List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
        commissionedAgentRivalReadings.all (gridRawStrings.contains ·) = true) r hr)))
      (fun r hr => gridUniverse_sub_alignedUniverse (List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
        (fastExpand commissionedAgentRivalReadings).all (gridUniverse.contains ·) = true) r hr)))
      (by decide +kernel)
      (fun pr hpr => List.contains_iff_mem.mp (List.all_eq_true.mp (by decide +kernel :
        (((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading).filter
          isHinge3PassageProjection).all (fun q => gridSourceCheckStrings.contains q.sourceReadingId) = true) pr hpr))
      (by decide +kernel)
      .standard .globalClause
  have hOkTail := hFast.symm.trans hCert
  have hEvalTail :
      (match publicCompileTail
          "commissionedAgentRival"
          "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)"
          (fastExpand commissionedAgentRivalReadings)
          ((fastExpand commissionedAgentRivalReadings).flatMap fastProjOfReading)
          fastSourceId .standard .globalClause with
        | .ok p => (evalHinge3 p).status == .commissionedAgentFavored
        | .error _ => false) = true := by
    decide +kernel
  rw [hOkTail] at hEvalTail
  exact beq_iff_eq.mp hEvalTail

private theorem canonicalResponseSystem_execution_realization :
    ExecutionLevelRealization canonicalResponseSystem (fixedArena covenantPolicy) ∧
    FreeTruthfulEndorsement (fixedArena covenantPolicy) ∧
    ValueBridge (fixedArena covenantPolicy) ∧
    CovenantLoveCreator (fixedArena covenantPolicy) ∧
    FiveStructuralInvariants (fixedArena covenantPolicy) := by
  have hAll64 :
      ∀ m : Fin 6 → Bool,
        ExecutionLevelRealization (patternSystem m) (moralArenaForPattern m) ∧
        FreeTruthfulEndorsement (moralArenaForPattern m) ∧
        (ValueBridge (moralArenaForPattern m) ↔ ∀ i : Fin 6, m i = true) ∧
        (CovenantLoveCreator (moralArenaForPattern m) ↔ ∀ i : Fin 6, m i = true) := by
    have h := execution_level_all_64_patterns_realized
    repeat obtain ⟨_, h⟩ := h
    exact h
  have h64 := hAll64 (fun _ => true)
  have hReal : ExecutionLevelRealization canonicalResponseSystem (fixedArena covenantPolicy) :=
    h64.1
  have hEnd : FreeTruthfulEndorsement (fixedArena covenantPolicy) := h64.2.1
  have hVB : ValueBridge (fixedArena covenantPolicy) := h64.2.2.1.mpr (fun _ => rfl)
  have hCov : CovenantLoveCreator (fixedArena covenantPolicy) := h64.2.2.2.mpr (fun _ => rfl)
  have hInv : FiveStructuralInvariants (fixedArena covenantPolicy) :=
    (value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff
      (fixedArena covenantPolicy)).2.1.mp hVB
  exact ⟨hReal, hEnd, hVB, hCov, hInv⟩

/-- **Part II.1 (`unified_shared_model_all_16_aligned_realized`):**
Complete 16-world 5-layer unified compatibility theorem:
1. All `16 = 2^4` aligned hinge choices `p : AlignedHingeChoices` are realized
   by `canonicalUnifiedModel p` satisfying `UnifiedModelCoherent` (simultaneously
   coupling Hinges 1, 3, and 4 to the 8-profile certified lattice
   `alignedCertifiedProfile`, locking `M.moralArena.policy = M.cosmos.policy`,
   and enforcing `[0, 1]`-bounded finality hazards).
2. All `16` models are pairwise distinct on `cosmos`.
3. Public-observation vs. `CommissionRecord` quotient distinction:
   - `ObsEq n` (the **public-observation** archive quotient) sees ONLY bit `d`
     at horizons `n ≥ 11` (`11 ≤ n → p.2.2.2 = q.2.2.2`), leaving `a, b, c`
     invisible and yielding exact public fiber counts `16 -> 16 -> 8`
     (`16` for `n ≤ 10`, `8` for `n ≥ 11`).
   - Additionally disclosing the non-public `CommissionRecord` equality
     `C.commission.agent = C.commission.issuer` splits bit `c` across EVERY
     horizon `n` (`p.2.2.1 = q.2.2.1 ∧ (11 ≤ n → p.2.2.2 = q.2.2.2)`).
4. Every coherent `M : UnifiedSharedModel` satisfies `0 ≤ surv M.finalityHazard T ≤ 1`
   for every `T : ℕ` (eliminating negative survival probabilities), and
   unconditionally whenever its certified profile sets `.uniformCap num den`
   (`0 < den`), every step obeys `1 - M.finalityHazard t ≤ num / den` and every
   horizon obeys `surv M.finalityHazard T ≤ (num / den) ^ T` (realized tightly
   on `d = true` by `geometricHalfHazard` with `surv geometricHalfHazard T = (1 / 2) ^ T`,
   while `d = false` compiles `"R.GA.MATT12.32.IRREVOCABLE_REFUSAL"` to
   `.hardeningAfter 3` with `.hardeningBreaksOpenFuture`). -/
theorem unified_shared_model_all_16_aligned_realized :
    Fintype.card AlignedHingeChoices = 16 ∧
    (∀ p : AlignedHingeChoices, UnifiedModelCoherent (canonicalUnifiedModel p)) ∧
    Function.Injective (fun p : AlignedHingeChoices => (canonicalUnifiedModel p).cosmos) ∧
    (∀ p q : AlignedHingeChoices, ∀ n : ℕ,
      ObsEq n (canonicalUnifiedModel p).cosmos (canonicalUnifiedModel q).cosmos ↔
        (11 ≤ n → p.2.2.2 = q.2.2.2)) ∧
    (∀ p q : AlignedHingeChoices, ∀ n : ℕ,
      (ObsEq n (canonicalUnifiedModel p).cosmos (canonicalUnifiedModel q).cosmos ∧
        (((canonicalUnifiedModel p).cosmos.commission.agent =
            (canonicalUnifiedModel p).cosmos.commission.issuer) ↔
          ((canonicalUnifiedModel q).cosmos.commission.agent =
            (canonicalUnifiedModel q).cosmos.commission.issuer))) ↔
        (p.2.2.1 = q.2.2.1 ∧ (11 ≤ n → p.2.2.2 = q.2.2.2))) ∧
    (∀ p : AlignedHingeChoices, ∀ n : ℕ,
      alignedCompatibleCount p n = if n ≤ 10 then 16 else 8) ∧
    (∀ M : UnifiedSharedModel, UnifiedModelCoherent M →
      M.cosmos = realizeAlignedChained M.choices ∧
      (evaluateCertifiedProfile M.certProfile).isReadingConsistent = true ∧
      MultiHingeProfileAligned M.cosmos M.certProfile.profile ∧
      M.moralArena.policy = M.cosmos.policy ∧
      AdmissibleSystem M.opSystem ∧
      CovenantLoveCreator M.moralArena ∧
      (∀ T : ℕ, 0 ≤ surv M.finalityHazard T ∧ surv M.finalityHazard T ≤ 1) ∧
      (∀ num den : ℕ, M.certProfile.profile.hinge4Dynamics = .uniformCap num den →
        0 < den →
          (∀ t : ℕ, 1 - M.finalityHazard t ≤ (num : ℝ) / (den : ℝ)) ∧
          (∀ T : ℕ, surv M.finalityHazard T ≤ ((num : ℝ) / (den : ℝ)) ^ T)) ∧
      (VoluntarilyReconciledFinality M.cosmos →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → surv M.finalityHazard T < ε)) := by
  have h16 := aligned_16_world_family_complete
  have hDich := endogenous_coercion_vs_respite_dichotomy
  have hCan := all_six_engines_jointly_satisfiable
  have hOpMoral := canonicalResponseSystem_execution_realization
  have hGeomValid : ∀ t : ℕ, 0 ≤ geometricHalfHazard t ∧ geometricHalfHazard t ≤ 1 := by
    intro t
    unfold geometricHalfHazard
    norm_num
  have hGeomSurv : ∀ T : ℕ, surv geometricHalfHazard T = (1 / 2 : ℝ) ^ T := by
    intro T
    induction T with
    | zero =>
      unfold surv
      simp
    | succ k ih =>
      unfold surv
      rw [Finset.prod_range_succ]
      change surv geometricHalfHazard k * (1 - geometricHalfHazard k) = (1 / 2 : ℝ) ^ (k + 1)
      rw [ih]
      unfold geometricHalfHazard
      ring
  have hCoercedValid : ∀ t : ℕ, 0 ≤ coercedHazard t ∧ coercedHazard t ≤ 1 := by
    intro t
    unfold coercedHazard
    have hpow : ((1 / 2 : ℝ) ^ t) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by positivity, by linarith⟩
  have hGeomAS : ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → surv geometricHalfHazard T < ε :=
    hDich.2.2.2.2 geometricHalfHazard fun t => by
      refine ⟨?_, (hGeomValid t).2⟩
      unfold respiteHazard geometricHalfHazard
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hGeomNotFloor : ¬ ∀ T : ℕ, 1 / 2 < surv geometricHalfHazard T := by
    intro hFl
    have h1 := hFl 1
    rw [hGeomSurv 1] at h1
    norm_num at h1
  have hCommBit : ∀ p : AlignedHingeChoices,
      ((canonicalUnifiedModel p).cosmos.commission.agent =
        (canonicalUnifiedModel p).cosmos.commission.issuer) ↔ p.2.2.1 = true := by
    rintro ⟨a, b, c, d⟩
    cases c with
    | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | false =>
      have hComm : CommissionedSpeaker (alignedChainedCosmos a b false d) :=
        (h16.1 a b false d).2.2.2.2.2.2.1
      refine ⟨fun hEq => ?_, fun hF => (Bool.false_ne_true hF).elim⟩
      exfalso
      exact hComm.1 (hComm.2.2.1.symm.trans (hEq.trans hComm.2.1))
  have hSurvBounds : ∀ h : ℕ → ℝ, (∀ t : ℕ, 0 ≤ h t ∧ h t ≤ 1) →
      ∀ T : ℕ, 0 ≤ surv h T ∧ surv h T ≤ 1 := by
    intro h hh T
    induction T with
    | zero =>
      unfold surv
      simp
    | succ k ih =>
      unfold surv
      rw [Finset.prod_range_succ]
      change 0 ≤ surv h k * (1 - h k) ∧ surv h k * (1 - h k) ≤ 1
      have h0 : 0 ≤ 1 - h k := by linarith [(hh k).2]
      have h1 : 1 - h k ≤ 1 := by linarith [(hh k).1]
      exact ⟨mul_nonneg ih.1 h0, by nlinarith⟩
  have hSurvCapBound : ∀ (h : ℕ → ℝ) (cap : ℝ),
      (∀ t : ℕ, 0 ≤ h t ∧ h t ≤ 1) →
      (∀ t : ℕ, 1 - h t ≤ cap) →
      ∀ T : ℕ, surv h T ≤ cap ^ T := by
    intro h cap hh hCap T
    have hCapNonneg : 0 ≤ cap := by
      have h0 := (hh 0).2
      have hc0 := hCap 0
      linarith
    induction T with
    | zero =>
      unfold surv
      simp
    | succ k ih =>
      unfold surv
      rw [Finset.prod_range_succ, pow_succ]
      change surv h k * (1 - h k) ≤ cap ^ k * cap
      have hSurvNonneg : 0 ≤ surv h k := (hSurvBounds h hh k).1
      have hStepNonneg : 0 ≤ 1 - h k := by linarith [(hh k).2]
      exact mul_le_mul ih (hCap k) hStepNonneg (pow_nonneg hCapNonneg k)
  refine ⟨by decide, ?_, h16.2.1, ?_, ?_, h16.2.2.2.1, ?_⟩
  · rintro ⟨a, b, c, d⟩
    have hWorld := h16.1 a b c d
    dsimp only at hWorld
    have hCertPasses := evaluateCertifiedProfile_passes (canonicalUnifiedModel (a, b, c, d)).certProfile
    have hSpec := alignedLatticeProfile_spec a c d
    have hH1Align :
        (SourcePromiseOwner (canonicalUnifiedModel (a, b, c, d)).cosmos ↔
          (evalHinge1 (canonicalUnifiedModel (a, b, c, d)).certProfile.profile).status = .sourceKeepsPledge) ∧
        (LocalAgentPromiseOwner (canonicalUnifiedModel (a, b, c, d)).cosmos ↔
          (evalHinge1 (canonicalUnifiedModel (a, b, c, d)).certProfile.profile).status = .localAgentKeepsPledge) := by
      have hEval1 := hSpec.2.2.2.1
      cases a with
      | true =>
        have hSrcOwn : SourcePromiseOwner (alignedChainedCosmos true b c d) := hWorld.2.2.2.2.1
        have hNotLoc : ¬ LocalAgentPromiseOwner (alignedChainedCosmos true b c d) :=
          fun hL => hL.1 hSrcOwn.1
        simp only [↓reduceIte] at hEval1
        refine ⟨⟨fun _ => hEval1, fun _ => hSrcOwn⟩,
          ⟨fun hL => (hNotLoc hL).elim, fun hEq => by
            change (evalHinge1 (alignedLatticeProfile true c d)).status = _ at hEq
            rw [hEval1] at hEq; cases hEq⟩⟩
      | false =>
        have hLocOwn : LocalAgentPromiseOwner (alignedChainedCosmos false b c d) := hWorld.2.2.2.2.1
        have hNotSrc : ¬ SourcePromiseOwner (alignedChainedCosmos false b c d) :=
          fun hS => hLocOwn.1 hS.1
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval1
        refine ⟨⟨fun hS => (hNotSrc hS).elim, fun hEq => by
            change (evalHinge1 (alignedLatticeProfile false c d)).status = _ at hEq
            rw [hEval1] at hEq; cases hEq⟩,
          ⟨fun _ => hEval1, fun _ => hLocOwn⟩⟩
    have hSrcNotComm : ∀ C : Cosmos, SourceSpeaker C → ¬ CommissionedSpeaker C :=
      fun C hS hC => hC.1 hS.1
    have hH3Align : H3ProfileAligned (canonicalUnifiedModel (a, b, c, d)).cosmos
        (canonicalUnifiedModel (a, b, c, d)).certProfile.profile ∧
        (SourceSpeaker (canonicalUnifiedModel (a, b, c, d)).cosmos ↔ c = true) := by
      have hEval3 := hSpec.2.2.2.2.1
      cases c with
      | true =>
        have hSrc : SourceSpeaker (alignedChainedCosmos a b true d) := hWorld.2.2.2.2.2.2.1
        have hNotComm : ¬ CommissionedSpeaker (alignedChainedCosmos a b true d) :=
          hSrcNotComm _ hSrc
        simp only [↓reduceIte] at hEval3
        refine ⟨⟨⟨fun _ => hEval3, fun _ => hSrc⟩,
          ⟨fun hC => (hNotComm hC).elim, fun hEq => by
            change (evalHinge3 (alignedLatticeProfile a true d)).status = _ at hEq
            rw [hEval3] at hEq; cases hEq⟩⟩,
          ⟨fun _ => rfl, fun _ => hSrc⟩⟩
      | false =>
        have hComm : CommissionedSpeaker (alignedChainedCosmos a b false d) := hWorld.2.2.2.2.2.2.1
        have hNotSrc : ¬ SourceSpeaker (alignedChainedCosmos a b false d) :=
          fun hS => hComm.1 hS.1
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval3
        refine ⟨⟨⟨fun hS => (hNotSrc hS).elim, fun hEq => by
            change (evalHinge3 (alignedLatticeProfile a false d)).status = _ at hEq
            rw [hEval3] at hEq; cases hEq⟩,
          ⟨fun _ => hEval3, fun _ => hComm⟩⟩,
          ⟨fun hS => (hNotSrc hS).elim, fun hF => (Bool.false_ne_true hF).elim⟩⟩
    have hH4Align :
        (VoluntarilyReconciledFinality (canonicalUnifiedModel (a, b, c, d)).cosmos ↔
          (evalHinge4 (canonicalUnifiedModel (a, b, c, d)).certProfile.profile).status =
            .almostSureReconciliation) ∧
        (¬ VoluntarilyReconciledFinality (canonicalUnifiedModel (a, b, c, d)).cosmos ↔
          (evalHinge4 (canonicalUnifiedModel (a, b, c, d)).certProfile.profile).status =
            .hardeningBreaksOpenFuture) := by
      have hEval4 := hSpec.2.2.2.2.2.1
      cases d with
      | true =>
        have hRec : VoluntarilyReconciledFinality (alignedChainedCosmos a b c true) :=
          hWorld.2.2.2.2.2.2.2
        simp only [↓reduceIte] at hEval4
        refine ⟨⟨fun _ => hEval4, fun _ => hRec⟩,
          ⟨fun hN => (hN hRec).elim, fun hEq => by
            change (evalHinge4 (alignedLatticeProfile a c true)).status = _ at hEq
            rw [hEval4] at hEq; cases hEq⟩⟩
      | false =>
        have hNotRec : ¬ VoluntarilyReconciledFinality (alignedChainedCosmos a b c false) :=
          hWorld.2.2.2.2.2.2.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval4
        refine ⟨⟨fun hR => (hNotRec hR).elim, fun hEq => by
            change (evalHinge4 (alignedLatticeProfile a c false)).status = _ at hEq
            rw [hEval4] at hEq; cases hEq⟩,
          ⟨fun _ => hEval4, fun _ => hNotRec⟩⟩
    have hFinAlign :
        (∀ t : ℕ, 0 ≤ (canonicalUnifiedModel (a, b, c, d)).finalityHazard t ∧
          (canonicalUnifiedModel (a, b, c, d)).finalityHazard t ≤ 1) ∧
        (∀ num den : ℕ, (canonicalUnifiedModel (a, b, c, d)).certProfile.profile.hinge4Dynamics =
          .uniformCap num den → 0 < den →
          ∀ t : ℕ, 1 - (canonicalUnifiedModel (a, b, c, d)).finalityHazard t ≤ (num : ℝ) / (den : ℝ)) ∧
        (VoluntarilyReconciledFinality (canonicalUnifiedModel (a, b, c, d)).cosmos ↔
          ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
            surv (canonicalUnifiedModel (a, b, c, d)).finalityHazard T < ε) ∧
        (¬ VoluntarilyReconciledFinality (canonicalUnifiedModel (a, b, c, d)).cosmos ↔
          ∀ T : ℕ, 1 / 2 < surv (canonicalUnifiedModel (a, b, c, d)).finalityHazard T) := by
      have hDyn := hSpec.2.2.2.2.2.2
      cases d with
      | true =>
        have hRec : VoluntarilyReconciledFinality (alignedChainedCosmos a b c true) :=
          hWorld.2.2.2.2.2.2.2
        simp only [↓reduceIte] at hDyn
        refine ⟨hGeomValid, ?_, ⟨fun _ => hGeomAS, fun _ => hRec⟩,
          ⟨fun hN => (hN hRec).elim, fun hFl => (hGeomNotFloor hFl).elim⟩⟩
        intro num den hCapEq _ t
        change (alignedLatticeProfile a c true).hinge4Dynamics = .uniformCap num den at hCapEq
        rw [hDyn] at hCapEq
        cases hCapEq
        change 1 - geometricHalfHazard t ≤ (1 : ℝ) / (2 : ℝ)
        unfold geometricHalfHazard
        norm_num
      | false =>
        have hNotRec : ¬ VoluntarilyReconciledFinality (alignedChainedCosmos a b c false) :=
          hWorld.2.2.2.2.2.2.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hDyn
        refine ⟨hCoercedValid, ?_,
          ⟨fun hR => (hNotRec hR).elim, fun hAS => (hDich.2.1 hAS).elim⟩,
          ⟨fun _ T => (hDich.1 T).1, fun _ => hNotRec⟩⟩
        intro num den hCapEq
        change (alignedLatticeProfile a c false).hinge4Dynamics = .uniformCap num den at hCapEq
        rw [hDyn] at hCapEq
        cases hCapEq
    exact ⟨⟨hWorld.1, hWorld.2.1, rfl⟩,
      ⟨hCertPasses.1, hCertPasses.2.1, ⟨hH1Align.1, hH1Align.2, hH3Align.1, hH4Align.1, hH4Align.2⟩⟩,
      ⟨rfl, hCan.1, hCan.2.1, hOpMoral.1, hOpMoral.2.1, hOpMoral.2.2.1, hOpMoral.2.2.2.1, hOpMoral.2.2.2.2⟩,
      ⟨h16.2.2.2.1 (a, b, c, d), hH3Align.2, hCommBit (a, b, c, d)⟩,
      hFinAlign⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ n
    exact h16.2.2.1 a b c d a' b' c' d' n
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ n
    rw [hCommBit (a, b, c, d), hCommBit (a', b', c', d')]
    dsimp only [canonicalUnifiedModel, realizeAlignedChained]
    rw [h16.2.2.1 a b c d a' b' c' d' n]
    cases c <;> cases c' <;> simp
  · intro M hM
    exact ⟨hM.1.2.2, hM.2.1.2.1, hM.2.1.2.2, hM.2.2.1.1, hM.2.2.1.2.1,
      hM.2.2.1.2.2.2.2.2.2.1, hSurvBounds M.finalityHazard hM.2.2.2.2.1,
      fun num den hDyn hDen =>
        ⟨hM.2.2.2.2.2.1 num den hDyn hDen,
          hSurvCapBound M.finalityHazard ((num : ℝ) / (den : ℝ)) hM.2.2.2.2.1
            (hM.2.2.2.2.2.1 num den hDyn hDen)⟩,
      hM.2.2.2.2.2.2.1.mp⟩

/-- **Part II.2 (`unified_minimal_inconsistent_subsets`):**
Four explicit minimal inconsistent cross-layer subsets (each proved UNSAT in
full, and every single-premise deletion proved satisfiable by a concrete
witness, covering every proper subset at the displayed premise boundary over
each MIS's carrier type):
1. **MIS-1 (H3 Profile vs. Cosmos Speaker Clash, carrier `(Cosmos, InterpretationProfile)`):**
   `{SourceSpeaker C, (evalHinge3 prof).status = .commissionedAgentFavored,
   H3ProfileAligned C prof}` is UNSAT; every 2-element subset is satisfiable
   (at finer sub-clause granularity, the contradiction uses only the forward
   direction of the first biconditional inside `H3ProfileAligned`).
2. **MIS-2 (Chained Reserve Alignment vs. Canonical Two-Date Forecast, carrier `Cosmos`):**
   `{CoherentChainedPremises C, FitsTwoDateForecast C}` is UNSAT; both
   singletons are satisfiable (`alignedChainedCosmos` vs. `canonicalCosmos`).
3. **MIS-3 (Execution-Level Realization + Failed Engine vs. Covenant Policy,
   carrier `(OperationalResponseSystem, CreatorMoralArena)`):**
   For every `j : Fin 6`, `{ExecutionLevelRealization S c, ¬ EngineReq j S,
   c = fixedArena covenantPolicy}` is UNSAT; every 2-element subset is
   satisfiable on the `(S, c)` carrier (noting that the failed-engine deletion
   witnesses live on `(S, c)` and do not extend to full `UnifiedModelCoherent`
   models, which require all six operational engines).
4. **MIS-4 (Voluntary Refusal vs. Pointwise Universal Reconciliation,
   carrier `AdmissiblePaths`, external to `UnifiedSharedModel`'s scalar
   `finalityHazard : ℕ → ℝ`):**
   - Exact 2-element MIS: `{AlwaysAdmissibleRefusal P, PointwiseUniversalWelcome P}`
     is UNSAT while both singletons are satisfiable (`Set.univ`,
     `eventuallyWelcomingPaths`).
   - Exact 3-element MIS (prefix-closed open refusal vs. pointwise universality):
     `{PrefixClosedPaths P, OpenRefusalAtEveryPrefix P, PointwiseUniversalWelcome P}`
     is UNSAT while every 2-element subset is satisfiable
     (`eventuallyWelcomingPaths`, `Set.univ`, and `{fun _ => true}`). -/
theorem unified_minimal_inconsistent_subsets :
    -- MIS-1: H3 Profile vs. Cosmos Speaker Clash
    ((∀ (C : Cosmos) (prof : InterpretationProfile),
        ¬ (SourceSpeaker C ∧ (evalHinge3 prof).status = .commissionedAgentFavored ∧
          H3ProfileAligned C prof)) ∧
      (∃ C prof, SourceSpeaker C ∧ (evalHinge3 prof).status = .commissionedAgentFavored) ∧
      (∃ C prof, SourceSpeaker C ∧ H3ProfileAligned C prof) ∧
      (∃ C prof, (evalHinge3 prof).status = .commissionedAgentFavored ∧ H3ProfileAligned C prof)) ∧
    -- MIS-2: Chained Reserve Alignment vs. Canonical Two-Date Forecast
    ((∀ C : Cosmos, ¬ (CoherentChainedPremises C ∧ FitsTwoDateForecast C)) ∧
      (∃ C : Cosmos, CoherentChainedPremises C) ∧
      (∃ C : Cosmos, FitsTwoDateForecast C)) ∧
    -- MIS-3: Execution-Level Realization + Failed Engine vs. Covenant Policy
    (∀ j : Fin 6,
      (∀ (S : OperationalResponseSystem) (c : CreatorMoralArena),
        ¬ (ExecutionLevelRealization S c ∧ ¬ EngineReq j S ∧ c = fixedArena covenantPolicy)) ∧
      (∃ S c, ExecutionLevelRealization S c ∧ ¬ EngineReq j S) ∧
      (∃ S c, ExecutionLevelRealization S c ∧ c = fixedArena covenantPolicy) ∧
      (∃ S c, ¬ EngineReq j S ∧ c = fixedArena covenantPolicy)) ∧
    -- MIS-4: Always-Admissible Refusal and Prefix-Closed Open Refusal vs. Pointwise Universality
    (((∀ P : AdmissiblePaths, ¬ (AlwaysAdmissibleRefusal P ∧ PointwiseUniversalWelcome P)) ∧
        (∃ P : AdmissiblePaths, AlwaysAdmissibleRefusal P) ∧
        (∃ P : AdmissiblePaths, PointwiseUniversalWelcome P)) ∧
      ((∀ P : AdmissiblePaths,
          ¬ (PrefixClosedPaths P ∧ OpenRefusalAtEveryPrefix P ∧ PointwiseUniversalWelcome P)) ∧
        (∃ P : AdmissiblePaths, OpenRefusalAtEveryPrefix P ∧ PointwiseUniversalWelcome P) ∧
        (∃ P : AdmissiblePaths, PrefixClosedPaths P ∧ OpenRefusalAtEveryPrefix P) ∧
        (∃ P : AdmissiblePaths, PrefixClosedPaths P ∧ PointwiseUniversalWelcome P))) := by
  have h16 := unified_shared_model_all_16_aligned_realized.2.1
  have hTrue := h16 (true, true, true, true)
  have hFalse := h16 (true, true, false, true)
  have hBound := almost_sure_vs_pointwise_universality_boundary
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- MIS-1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro C prof ⟨hSrc, hAg, hAlign⟩
      have hCr := hAlign.1.mp hSrc
      rw [hCr] at hAg
      cases hAg
    · exact ⟨alignedChainedCosmos true true true true, commissionedAgentCertifiedProfile.profile,
        hTrue.2.2.2.1.2.1.mpr rfl, agentRival_evalHinge3_agent⟩
    · exact ⟨(canonicalUnifiedModel (true, true, true, true)).cosmos,
        (canonicalUnifiedModel (true, true, true, true)).certProfile.profile,
        hTrue.2.2.2.1.2.1.mpr rfl, hTrue.2.1.2.2.2.2.1⟩
    · exact ⟨(canonicalUnifiedModel (true, true, false, true)).cosmos,
        (canonicalUnifiedModel (true, true, false, true)).certProfile.profile,
        (alignedLatticeProfile_spec true false true).2.2.2.2.1, hFalse.2.1.2.2.2.2.1⟩
  · -- MIS-2
    refine ⟨?_, ?_, ?_⟩
    · rintro C ⟨hCh, hFit⟩
      exact (coherent_chained_forces_half_reserve_and_excludes_32_family.1 C hCh).2.2.2.2 hFit
    · exact ⟨alignedChainedCosmos true true true true, hTrue.1.1⟩
    · exact ⟨canonicalCosmos, ⟨canonicalCosmos_allTen, rfl, rfl⟩⟩
  · -- MIS-3
    intro j
    let m : Fin 6 → Bool := fun i => decide (i ≠ j)
    have hPatEng := (six_engine_all_64_truth_patterns.2 m).2.2.1 j
    have hNotJ : ¬ EngineReq j (patternSystem m) := by
      intro hReq
      have hTrueM := hPatEng.mp hReq
      simp [m] at hTrueM
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro S c ⟨hReal, hFail, rfl⟩
      exact execution_level_realization_blocks_any_failed_engine.1 S ⟨j, hFail⟩ hReal
    · have hAll64 :
          ∀ pat : Fin 6 → Bool,
            ExecutionLevelRealization (patternSystem pat) (moralArenaForPattern pat) ∧
            FreeTruthfulEndorsement (moralArenaForPattern pat) ∧
            (ValueBridge (moralArenaForPattern pat) ↔ ∀ i : Fin 6, pat i = true) ∧
            (CovenantLoveCreator (moralArenaForPattern pat) ↔ ∀ i : Fin 6, pat i = true) := by
        have h := execution_level_all_64_patterns_realized
        repeat obtain ⟨_, h⟩ := h
        exact h
      exact ⟨patternSystem m, moralArenaForPattern m, (hAll64 m).1, hNotJ⟩
    · exact ⟨canonicalResponseSystem, fixedArena covenantPolicy,
        canonicalResponseSystem_execution_realization.1, rfl⟩
    · exact ⟨patternSystem m, fixedArena covenantPolicy, hNotJ, rfl⟩
  · -- MIS-4a and MIS-4b
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro P ⟨hRef, hPW⟩
      exact (hBound.1.2.2.1 P hRef).1 hPW
    · exact ⟨Set.univ, hBound.1.2.2.2.1⟩
    · exact ⟨eventuallyWelcomingPaths, hBound.2.2.1⟩
    · rintro P ⟨hCl, hOpen, hPW⟩
      have hRef := (hBound.2.1 P hCl).1.mp hOpen
      exact (hBound.1.2.2.1 P hRef).1 hPW
    · exact ⟨eventuallyWelcomingPaths, hBound.2.2.2.1, hBound.2.2.1⟩
    · exact ⟨Set.univ, hBound.1.2.2.2.2.2.1, hBound.1.2.2.2.2.1⟩
    · let allWelcome : AdmissiblePaths := {fun _ : ℕ => true}
      refine ⟨allWelcome, ?_, ?_⟩
      · intro ω hPref
        change ω = fun _ : ℕ => true
        funext t
        obtain ⟨η, hη, hEq⟩ := hPref (t + 1)
        have hηEq : η = fun _ : ℕ => true := hη
        have ht := hEq t (Nat.lt_succ_self t)
        rw [hηEq] at ht
        exact ht.symm
      · intro ω hω
        have hEq : ω = fun _ : ℕ => true := hω
        exact ⟨0, by rw [hEq]⟩

end PartIIUnifiedSharedModel

/-! ## Part III: Pruned Transfer Atlas (`XFER.H3UR.*`), Master Synthesis Theorem, Witness, and Audit Gate -/

/-- Four verified cross-layer `ConstraintTransfer` records prefixed `"XFER.H3UR."`,
spanning all four `TransferKind` modes (`.forbids`, `.prices`, `.shapes`,
`.leavesOpen`), each reaching its imported upstream `DDF.*` theorem in one
direct pruned hop, crediting strictly what its verified source theorem supplies,
and using canonical spine endpoints matching the actual formal domain:
- `MIS_FORBIDS_CLASH`: `.r4_regulatoryTarget -> .r8_moralObligation` (closed-loop
  regulatory execution engines constraining moral covenant realization);
- `CROSS_STREAM_PRICES_ODDS` and `SCOPE_SHAPES_ADMISSIBLE_GRID`:
  `.informationalQuantumSubstrate -> .r9_ultimateTelos` (informational copying
  channels and MDL clause-accounting codes constraining comparative Hinge 3
  foundational-subject hypotheses, matching `DDF.UnifiedReality.HingesAndCalibration.ScopeSensitiveMDLHinge3`);
- `UNIFIED_LEAVES_16_OPEN`: `.layer0Ground -> .r9_ultimateTelos` (metaphysical
  grounding and single-carrier cosmos structure leaving all 16 aligned
  whole-history hinge configurations open). -/
def hinge3UnifiedRealizationTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames
      "XFER.H3UR.MIS_FORBIDS_CLASH"
      .r4_regulatoryTarget
      .r8_moralObligation
      ``DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice.execution_level_realization_blocks_any_failed_engine
      ``unified_minimal_inconsistent_subsets
      .forbids
      ["Combining ExecutionLevelRealization S (fixedArena covenantPolicy) with any failed operational engine j : Fin 6 on S (MIS-3 contradiction)"]
      "Supplies the MIS-3 contradiction forbidding ExecutionLevelRealization S (fixedArena covenantPolicy) whenever any engine j : Fin 6 fails; unified_minimal_inconsistent_subsets pairs MIS-3 with its proper-subset witnesses and with MIS-1, MIS-2, and MIS-4 from separate upstream sources."
      "Proper subsets on the (S, c) carrier (including failed-engine systems paired with moralArenaForPattern m) and all 16 fully coherent aligned worlds."
      "OperationalResponseSystem and CreatorMoralArena pairs under ExecutionLevelRealization (MIS-3 carrier within unified_minimal_inconsistent_subsets)."
  , ConstraintTransfer.ofNames
      "XFER.H3UR.CROSS_STREAM_PRICES_ODDS"
      .informationalQuantumSubstrate
      .r9_ultimateTelos
      ``DDF.Kernel.hinge3_cross_stream_rate_and_nt_five_stream_audit
      ``h3_cross_stream_copy_sensitivity
      .prices
      ["Treating standard baseline five-stream odds as dropping below 13/8 under monotone copy-star, or treating broad calibration odds as staying above 1 past the exact crossover c* in (9405/10000, 9406/10000)"]
      "Supplies the exact five-stream standard baseline Bayes factors at c = 0 (371293), defaultCrossStreamCommonSourceRate, and c = 1 (13), which h3_cross_stream_copy_sensitivity extends across all c in [0, 1] for standard, broad calibration (unique algebraic crossover c*), and commissionedAgentRivalReadings."
      "Empirical choice between narrow Hurtado and broad Segal-Boyarin cult calibration and the exact historical cross-stream copying rate in [0, 1]."
      "Compiled Hinge 3 copy-discounted witness streams under aggregateHinge3PrerogativeBFWithCrossStream with Stage 1 monotone copy-star aggregation."
  , ConstraintTransfer.ofNames
      "XFER.H3UR.SCOPE_SHAPES_ADMISSIBLE_GRID"
      .informationalQuantumSubstrate
      .r9_ultimateTelos
      ``DDF.Kernel.compileProfileFromReadings_ok_consistent
      ``h3_passage_specific_sensitivity_exact
      .shapes
      ["Treating global-clause double-charge rejections (208/256 masks) as reading-level inconsistency on the 80 cross-pericope coherent masks admissible under pericope-aware passage-specific accounting"]
      "Certifies profileReadingsConsistent p = true once certified compilation succeeds on each of the 128 pericope-coherent .passageSpecific grid masks (testBit 3 = testBit 4), where h3_passage_specific_sensitivity_exact proves 128 split-Olivet rejections (testBit 3 != testBit 4), exact explicit minimum-weight and inclusion-minimal flip Finsets, and identical compiled verdict and rational posterior odds (h3GridOutcome) with .globalClause on all 48 globally admissible masks (while stored hinge3ClauseAccountingMode fields differ)."
      "Choice between global-side and pericope-aware passage-scoped clause accounting on the 80 cross-pericope mixed masks."
      "Eight-pair Hinge 3 reading grid compiled through compileCertifiedProfileFromReadings under standardPhilologyDossiers."
  , ConstraintTransfer.ofNames
      "XFER.H3UR.UNIFIED_LEAVES_16_OPEN"
      .layer0Ground
      .r9_ultimateTelos
      ``DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality.aligned_16_world_family_complete
      ``unified_shared_model_all_16_aligned_realized
      .leavesOpen
      ["Claiming that coupling the 10-rung ladder, 8-profile certified lattice, policy-coupled 6-engine execution, and [0, 1]-bounded cap-compliant finality hazards eliminates the 16-world aligned hinge family"]
      "Supplies the 16-world aligned Cosmos family, cosmos injectivity, and exact ObsEq public-observation equivalence and 16 -> 16 -> 8 public archive fiber counts (distinct from disclosing the non-public CommissionRecord equality, which splits bit c at every horizon), lifted by canonicalUnifiedModel into 5-layer coherent UnifiedSharedModel witnesses."
      "All 16 independent combinations of Hinges 1..4 inside the unified 5-layer coherent model."
      "Five-layer UnifiedSharedModel instances over AlignedHingeChoices."
  ]

/-- Executable catalog verification for `hinge3UnifiedRealizationTransfers`:
unique `"XFER.H3UR."`-prefixed IDs, exact count `4`, and all four
`TransferKind` constructors covered. -/
theorem hinge3UnifiedRealizationTransfers_catalog_ok :
    ConstraintTransfer.CatalogOk "XFER.H3UR." 4 hinge3UnifiedRealizationTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Auto-generated constructor injectivity and sizeOf lemmas bundled with the
master synthesis so `masterCoverExempt := []` remains empty while preserving
universe monomorphism. -/
private def AutoGeneratedStructureLemmas : Prop :=
  type_of% @UnifiedSharedModel.mk.inj ∧
  type_of% @UnifiedSharedModel.mk.injEq ∧
  type_of% @UnifiedSharedModel.mk.sizeOf_spec

/-- Universe-monomorphic (`levelParams = []`) master results bundle covering
100% of public theorems of this frontier module with zero exemptions. -/
def Hinge3ClauseScopeAndUnifiedRealizationResults : Prop :=
  type_of% h3_global_clause_sensitivity_exact ∧
  type_of% h3_grid_reversal_invariance ∧
  type_of% h3_passage_specific_sensitivity_exact ∧
  type_of% h3_robust_preference_regions ∧
  type_of% h3_cross_stream_copy_sensitivity ∧
  type_of% unified_shared_model_all_16_aligned_realized ∧
  type_of% unified_minimal_inconsistent_subsets ∧
  type_of% hinge3UnifiedRealizationTransfers_catalog_ok ∧
  AutoGeneratedStructureLemmas

/-- **Master Synthesis Theorem (`levelParams = []`):**
Unites the kernel-proved 256-mask Hinge 3 clause-scope sensitivity grid
(global-clause vs. passage-specific accounting under Stage 1 monotone
copy-star, exact reversal invariance, minimum-weight vs. inclusion-minimal flip
sets, robust preference cores and boundary witnesses, and full-interval
cross-stream dependence sensitivity with exact algebraic crossover `c*`), the
complete 16-world 5-layer unified shared realization coupling Hinges 1, 3, and 4
across the 8-profile certified lattice with policy coupling and `[0, 1]`-bounded
finality hazards, the four minimal inconsistent cross-layer subsets, and the
verified `XFER.H3UR.*` transfer catalog with 100% public theorem coverage and
zero exemptions. -/
theorem hinge3_clause_scope_and_unified_realization_master :
    Hinge3ClauseScopeAndUnifiedRealizationResults :=
  ⟨h3_global_clause_sensitivity_exact,
   h3_grid_reversal_invariance,
   h3_passage_specific_sensitivity_exact,
   h3_robust_preference_regions,
   h3_cross_stream_copy_sensitivity,
   unified_shared_model_all_16_aligned_realized,
   unified_minimal_inconsistent_subsets,
   hinge3UnifiedRealizationTransfers_catalog_ok,
   ⟨@UnifiedSharedModel.mk.inj,
    @UnifiedSharedModel.mk.injEq,
    @UnifiedSharedModel.mk.sizeOf_spec⟩⟩

-- Constructive non-vacuous witness exercising Parts I, II, and III directly
-- through `hinge3_clause_scope_and_unified_realization_master`.
#ddf_witness hinge3_clause_scope_and_unified_realization_master :
    ((h3GridOutcome .standard .globalClause (h3GridReadings ⟨0, by decide⟩)).toOption.map Prod.fst =
        some .creatorFavored ∧
      (h3GridOutcome .standard .globalClause (h3GridReadings ⟨32, by decide⟩)).isOk = false ∧
      (h3GridOutcome .standard .passageSpecific (h3GridReadings ⟨32, by decide⟩)).toOption.map Prod.fst =
        some .creatorFavored ∧
      h3GridOutcome .standard .passageSpecific (h3GridReadings ⟨32, by decide⟩) =
        h3GridOutcome .standard .passageSpecific (h3GridReadings ⟨32, by decide⟩).reverse) ∧
    (UnifiedModelCoherent (canonicalUnifiedModel (true, true, true, true)) ∧
      UnifiedModelCoherent (canonicalUnifiedModel (false, false, false, false)) ∧
      UnifiedModelCoherent (canonicalUnifiedModel (false, true, true, false)) ∧
      ¬ (CoherentChainedPremises canonicalCosmos ∧ FitsTwoDateForecast canonicalCosmos) ∧
      ¬ ExecutionLevelRealization (patternSystem (fun i => decide (i ≠ 0)))
          (fixedArena covenantPolicy)) ∧
    hinge3UnifiedRealizationTransfers.length = 4 := by
  obtain ⟨_, hRev, _, hRob, _, hUnif, hMIS, hCat, _⟩ :=
    hinge3_clause_scope_and_unified_realization_master
  refine ⟨⟨(hRob.2.2.1 .standard .globalClause).1,
      (hRob.2.2.2.2.2 .standard).1,
      (hRob.2.2.2.2.2 .standard).2.1,
      (hRev .standard .passageSpecific ⟨32, by decide⟩).1⟩,
    ⟨hUnif.2.1 (true, true, true, true),
      hUnif.2.1 (false, false, false, false),
      hUnif.2.1 (false, true, true, false),
      hMIS.2.1.1 canonicalCosmos,
      fun hR => (hMIS.2.2.1 0).1 _ _ ⟨hR, by
        have hPat := (six_engine_all_64_truth_patterns.2 (fun i : Fin 6 => decide (i ≠ 0))).2.2.1 0
        intro h0
        have hT := hPat.mp h0
        simp at hT, rfl⟩⟩,
    hCat.2.1⟩

private def hinge3UnifiedRealizationCouplings : List (Lean.Name × Lean.Name) :=
  [ (``DDF.Kernel.evaluateCertifiedProfile_passes, ``unified_shared_model_all_16_aligned_realized)
  , (``DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality.endogenous_coercion_vs_respite_dichotomy,
     ``unified_shared_model_all_16_aligned_realized)
  , (``DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality.coherent_chained_forces_half_reserve_and_excludes_32_family,
     ``unified_minimal_inconsistent_subsets)
  , (``DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality.almost_sure_vs_pointwise_universality_boundary,
     ``unified_minimal_inconsistent_subsets)
  , (``DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice.execution_level_all_64_patterns_realized,
     ``unified_minimal_inconsistent_subsets) ]

end DDF.UnifiedReality.HingesAndCalibration.Hinge3ClauseScopeAndUnifiedRealization

open DDF.UnifiedReality.HingesAndCalibration.Hinge3ClauseScopeAndUnifiedRealization in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
#ddf_audit_frontier_module
  ({ label := "Hinge 3 Clause-Scope Sensitivity and Unified 5-Layer Realization"
     master := some ``hinge3_clause_scope_and_unified_realization_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     bridgeIdPrefix := "XFER.H3UR."
     expectedTransferCount := some 4
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     checkStructureFieldsLive := [``UnifiedSharedModel]
     extraCouplings := hinge3UnifiedRealizationCouplings } : ModuleAuditConfig).withTransfers
       hinge3UnifiedRealizationTransfers
