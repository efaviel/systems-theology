/-
  DDF.Audit

  Programmatic, recursive kernel-level axiom and inventory auditor for the
  entire DDF-Lean formal verification suite.

  Inspects every owned module (`DDF` and `DDF.*`) in the compiled Lean
  environment, including private helpers, typeclass instances, Duper-reconstructed
  proofs in `DDF.AdversarialChecks`, and all `DDF.FormalTests.*` suites:
    1. Enforces exact owned-module inventory and per-layer module counts so no
       module can silently drop out of the build or remain unreachable.
    2. Rejects every project-owned global `axiom` declaration (even unused).
    3. Rejects proof placeholders anywhere in the transitive axiom closure of any
       owned declaration.
    4. Rejects every axiom outside Lean's three standard logical foundations
       `{propext, Classical.choice, Quot.sound}`.
    5. Fails compilation (`run_cmd`) and returns exit code 1 at runtime
       (`runRuntimeAudit`) on any defect.
-/

import Lean
import DDF
import DDF.AdversarialChecks
import DDF.FormalTests

/-!
# Whole-Repository Compile-Time and Runtime Formal Audit

`DDF.Audit` is the final verification gate of the entire `ddf-lean` build.
Because it imports `DDF` (every domain, source, and kernel umbrella),
`DDF.AdversarialChecks`, and `DDF.FormalTests`, elaborating this file guarantees
that **every single owned module in the repository is reachable and compiled**
and then runs a programmatic `run_cmd` metaprogram directly over the live Lean
`Environment`.

## What `DDF.Audit` Verifies at Compile Time

1. **Exact Conclusion Inventory:** verifies `DDF.Kernel.allConclusions.length = 594`
   directly against `DDF.Kernel.allConclusions_exact_count`.
2. **Exact Module Reachability, Module-Name Inventory, and Per-Layer Counts:**
   checks every module name rooted at `DDF` against both `expectedLayerCounts`
   and the exact deterministic module-name list `expectedOwnedModules` (930
   owned modules during compile-time elaboration before `DDF.Audit` itself is
   finalized, and 931 owned modules including `DDF.Audit` during
   `runRuntimeAudit`). Adding, dropping, or substituting a module within the
   same layer without updating the expected inventory fails the build.
3. **Zero Custom Global Axioms:** scans every declaration (`data.constNames`),
   including private helpers (`env.setExporting false`), and flags any
   project-owned `.axiomInfo` constant even if nothing references it.
4. **Zero Proof Placeholders and Standard Foundations Only (Shared Tarjan SCC +
   Permanent Differential Check):** runs the canonical linear-time O(V + E)
   Tarjan SCC transitive axiom engine (`DDF.Meta.TarjanAxiomAudit`, shared
   identically with `lake exe ddf_audit` in `Main.lean` for zero disagreements)
   over every owned declaration, and additionally runs a permanent differential
   cross-check (`checkLeanCollectAxiomsSubset`) verifying that
   `Lean.collectAxioms` reports zero forbidden axioms AND that
   `Lean.collectAxioms ⊆ Tarjan` across every single owned declaration (zero
   axioms missed by Tarjan SCC).
5. **Axiom Profile Accounting:** partitions all audited declarations into pure
   constructive logic (`pureLogicDecls`), propositional/quotient-only
   (`propQuotOnlyDecls`), and classical choice (`classicalDecls`) for transparent
   reporting in `reportAndCheck`.
-/

namespace DDF.Audit

open Lean
open DDF.Meta.TarjanAxiomAudit (allowedAxioms LayerStats TarjanAuditSummary
  auditEnvironmentTarjan checkLeanCollectAxiomsSubset)

-- Compile-time check reusing the registry proof to pin the exact conclusion inventory (594 entries).
example : DDF.Kernel.allConclusions.length = 594 := DDF.Kernel.allConclusions_exact_count

/-- Pin each Chapter 5 identifier to its theorem independently of the global count. -/
example : DDF.Kernel.agencyConclusions.map (fun k => (k.id, k.leanDeclaration)) =
    [("K.MND.062", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.tracking_variance_frontier),
     ("K.PER.051", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.intervention_separation),
     ("K.PER.052", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.willing_execution_separation),
     ("K.MND.063", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.bifurcation),
     ("K.MND.064", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.origin_underdetermination),
     ("K.HNG.050", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.single_order_transfer),
     ("K.HNG.051", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.infinity_order_transfer),
     ("K.HNG.052", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.settlement_countermodels),
     ("K.PER.053", ``DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace.assent_countermodels)] := by rfl

/-- Classify whether a Lean module name belongs to the project-owned DDF
library (`DDF` itself or any descendant `DDF.*`). External dependencies such as
`Init`, `Std`, `Lean`, and `Mathlib` are excluded from the owned-module count,
though any axioms they introduce are still caught via transitive `collectAxioms`. -/
def isOwnedModule (modName : Name) : Bool :=
  modName == `DDF || modName.getRoot == `DDF

/-- Map an owned DDF module name to its architectural layer label for exact
per-layer module, declaration, and theorem accounting. -/
def layerOfModule (modName : Name) : String :=
  match modName.components with
  | [`DDF, `Foundations, _] => "Foundations"
  | [`DDF, `Physics, _] => "Physics"
  | [`DDF, `MindAndLanguage, _] => "MindAndLanguage"
  | [`DDF, `CorruptionAndFormation, _] => "CorruptionAndFormation"
  | [`DDF, `History, _] => "History"
  | [`DDF, `Biology, _] => "Biology"
  | [`DDF, `Economics, _] => "Economics"
  | [`DDF, `LawAndEthics, _] => "LawAndEthics"
  | [`DDF, `Epistemics, _] => "Epistemics"
  | [`DDF, `Theology, _] => "Theology"
  | [`DDF, `Interop, _] => "Interop"
  | [`DDF, `Groundings, _] => "Groundings"
  | [`DDF, `DeepReality, _] => "DeepReality"
  | [`DDF, `Hinges, _] => "Hinges"
  | [`DDF, `FrontierDiscovery, _] => "FrontierDiscovery"
  | [`DDF, `Reality, _] => "Reality"
  | [`DDF, `Meta, _] => "Meta"
  | [`DDF, `Rivals, _] => "Rivals"
  | [`DDF, `Extensions, _] => "Extensions"
  | `DDF :: `UnifiedReality :: _ :: _ => "UnifiedReality"
  | [`DDF, `Sources, _] => "Sources"
  | `DDF :: `Kernel :: _ :: _ => "Kernel"
  | [`DDF, `FormalTests, _] => "FormalTests"
  | [`DDF, `TwelveLives] => "Integration"
  | [`DDF, `AdversarialChecks] => "AdversarialChecks"
  | [`DDF, `Audit] => "Audit"
  | [`DDF] | [`DDF, `Foundations] | [`DDF, `Physics] | [`DDF, `MindAndLanguage]
  | [`DDF, `CorruptionAndFormation] | [`DDF, `History] | [`DDF, `Biology]
  | [`DDF, `Economics] | [`DDF, `LawAndEthics] | [`DDF, `Epistemics]
  | [`DDF, `Theology] | [`DDF, `Interop] | [`DDF, `Groundings]
  | [`DDF, `DeepReality] | [`DDF, `Hinges] | [`DDF, `FrontierDiscovery]
  | [`DDF, `Reality] | [`DDF, `Meta] | [`DDF, `Rivals] | [`DDF, `Extensions]
  | [`DDF, `UnifiedReality] | [`DDF, `Sources] | [`DDF, `Kernel]
  | [`DDF, `Domains]
  | [`DDF, `FormalTests] => "Umbrellas"
  | _ => "Domains"

/-- Exact expected module counts for every architectural layer in the repository.
Pass `includeSelf = false` during compile-time `run_cmd` (930 imported owned
modules before `DDF.Audit` itself finishes compiling) and `includeSelf = true`
during `runRuntimeAudit` (931 total owned modules including `DDF.Audit`). -/
def expectedLayerCounts (includeSelf : Bool) : List (String × Nat) :=
  [ ("Foundations", 23)
  , ("Physics", 9)
  , ("MindAndLanguage", 8)
  , ("CorruptionAndFormation", 8)
  , ("History", 9)
  , ("Biology", 8)
  , ("Economics", 8)
  , ("LawAndEthics", 8)
  , ("Epistemics", 8)
  , ("Theology", 8)
  , ("Interop", 12)
  , ("Groundings", 16)
  , ("DeepReality", 28)
  , ("Hinges", 4)
  , ("FrontierDiscovery", 109)
  , ("Reality", 27)
  , ("Meta", 6)
  , ("Rivals", 21)
  , ("Extensions", 16)
  , ("UnifiedReality", 414)
  , ("Sources", 39)
  , ("Kernel", 85)
  , ("Domains", 19)
  , ("Integration", 1)
  , ("AdversarialChecks", 1)
  , ("FormalTests", 10)
  , ("Audit", if includeSelf then 1 else 0)
  , ("Umbrellas", 25)
  ]

/-- Sum of all expected layer counts (930 when `includeSelf = false`, 931 when `includeSelf = true`). -/
def expectedTotalModules (includeSelf : Bool) : Nat :=
  (expectedLayerCounts includeSelf).foldl (fun acc (_, n) => acc + n) 0

/-- Chunked deterministic inventory of the 930 owned `DDF` modules imported by
`DDF.Audit` (split into small sublists to avoid deep `List.cons` recursion). -/
private def expectedOwnedModulesBaseChunks : List (List Name) :=
  [
    [ `DDF
    , `DDF.AdversarialChecks
    , `DDF.Biology
    , `DDF.Biology.BioethicsEmbodiedVulnerabilityAndCare
    , `DDF.Biology.DevelopmentalMorphogenesisAndCanalization
    , `DDF.Biology.EcosystemTrophicNetworksAndResilience
    , `DDF.Biology.EvolutionaryPopulationGenetics
    , `DDF.Biology.GeneRegulatoryNetworksAndHomeostasis
    , `DDF.Biology.ImmunologySelfVsNonSelfRecognition
    , `DDF.Biology.NeuralCodingAndPlasticity
    , `DDF.Biology.SymbiosisMutualismAndParasitism
    , `DDF.BiologyAndOrigins
    , `DDF.ChristologyAndGrace
    , `DDF.CitiesEcologyDigitalCare
    , `DDF.CorruptionAndFormation
    , `DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
    , `DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
    , `DDF.CorruptionAndFormation.HumanDevelopmentalStages
    , `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
    , `DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics
    , `DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
    , `DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture
    , `DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
    , `DDF.CorruptionAndPrivation
    , `DDF.CovenantAndCanon
    , `DDF.DeepReality
    , `DDF.DeepReality.ActiveInferenceAndFreeEnergyBound
    , `DDF.DeepReality.AlgorithmicGameTheoryPriceOfAnarchy
    , `DDF.DeepReality.BGVGeodesicIncompleteness
    , `DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
    ]
  , [ `DDF.DeepReality.CategoryTheoryMonadsAndEffects
    , `DDF.DeepReality.ComputationalComplexityAndVerificationGaps
    , `DDF.DeepReality.ConvexOptimizationAndDuality
    , `DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure
    , `DDF.DeepReality.EpidemiologyContagionAndInformationSpread
    , `DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS
    , `DDF.DeepReality.FormalGovernanceProtocolVerification
    , `DDF.DeepReality.FormalProofsOfNonRedundancyMaster
    , `DDF.DeepReality.FormalVerificationTemporalLogicLTL
    , `DDF.DeepReality.GeneralRelativityCausalStructure
    , `DDF.DeepReality.GraphLaplaciansAndTrustNetworks
    , `DDF.DeepReality.MontagueCompositionalLinguistics
    , `DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics
    , `DDF.DeepReality.NetworkRobustnessAndPercolation
    , `DDF.DeepReality.NonEquilibriumFluctuationTheorems
    , `DDF.DeepReality.OptimalControlAndBellmanOptimality
    , `DDF.DeepReality.PlanetaryBoundariesAndSustainability
    , `DDF.DeepReality.QuantumErrorCorrectionAndStabilizers
    , `DDF.DeepReality.RenormalizationAndMultiscaleEmergence
    , `DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence
    , `DDF.DeepReality.ShannonSourceChannelSeparation
    , `DDF.DeepReality.StochasticProcessesMarkovErgodicity
    , `DDF.DeepReality.UnifiedMathematicalFoundationsIndex
    , `DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs
    , `DDF.Domains
    , `DDF.Economics
    , `DDF.Economics.AdverseSelectionSignalingAndTrustMarkets
    , `DDF.Economics.CommonsGovernanceAndPolycentricRules
    , `DDF.Economics.DebtUsuryAndJubileeResetDynamics
    , `DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
    ]
  , [ `DDF.Economics.MechanismDesignAndIncentiveCompatibility
    , `DDF.Economics.MonetaryStabilityInflationAndCantillonEffects
    , `DDF.Economics.PrincipalAgentMoralHazardAndMonitoring
    , `DDF.Economics.PublicGoodsSubsidiesAndTakeUpFriction
    , `DDF.EconomicsLawAndPeoples
    , `DDF.Epistemics
    , `DDF.Epistemics.CausalExplanationVsCorrelationAndPrediction
    , `DDF.Epistemics.DecisionTheoryExpectedUtilityAndPascalianBounds
    , `DDF.Epistemics.FormalFallaciesAndCognitiveBiases
    , `DDF.Epistemics.InferenceToBestExplanationAndConsilience
    , `DDF.Epistemics.MeasurementTheoryScalesAndInvariance
    , `DDF.Epistemics.PopperFalsificationAndDuhemQuine
    , `DDF.Epistemics.ScientificModelsIdealizationAndApproximation
    , `DDF.Epistemics.TestimonyTrustAndSocialEpistemology
    , `DDF.Epistemology
    , `DDF.Extensions
    , `DDF.Extensions.AIAlignmentAndGoodhartTaxonomy
    , `DDF.Extensions.AestheticsTruthAndManipulation
    , `DDF.Extensions.AlgorithmicRecourseAndDueProcess
    , `DDF.Extensions.AttachmentAndTraumaDynamics
    , `DDF.Extensions.CaregiverEconomicsAndTimePoverty
    , `DDF.Extensions.EpistemicEchoChambersAndPropaganda
    , `DDF.Extensions.EschatologicalConvergenceModels
    , `DDF.Extensions.EvolutionaryReliabilityAndEAAN
    , `DDF.Extensions.FineTuningAndMeasureProblems
    , `DDF.Extensions.GameTheoryOfTrustAndBetrayal
    , `DDF.Extensions.HermeneuticsAndGenreTyping
    , `DDF.Extensions.HistoricalTestimonyAndChainOfWitness
    , `DDF.Extensions.IntergenerationalObligationsAndEcology
    , `DDF.Extensions.PedagogyAndAuthenticMastery
    ]
  , [ `DDF.Extensions.PluralismAndCivicCoexistence
    , `DDF.Extensions.ProportionalJusticeAndRestorativeGame
    , `DDF.FormalTests
    , `DDF.FormalTests.ClaimGraphRevisedGovernanceModel
    , `DDF.FormalTests.CountermodelZooPracticalRules
    , `DDF.FormalTests.DuperFoundationsSuite
    , `DDF.FormalTests.DuperHistoryAndInteropSuite
    , `DDF.FormalTests.DuperMindAndCorruptionSuite
    , `DDF.FormalTests.DuperPhysicsAndQuantumSuite
    , `DDF.FormalTests.DuperRealitySuite
    , `DDF.FormalTests.DuperTwentyRivalsSuite
    , `DDF.FormalTests.ObserverOrderAndAccess
    , `DDF.FormalTests.QuantumHistoryChecks
    , `DDF.FormationAndCRM
    , `DDF.Foundations
    , `DDF.Foundations.AgencyChoiceAndIncentives
    , `DDF.Foundations.BinaryChannelAndBayesDecision
    , `DDF.Foundations.BudgetedExclusionAndProtection
    , `DDF.Foundations.CausalGraphsAndProvenance
    , `DDF.Foundations.CoalitionRigidity
    , `DDF.Foundations.DiscreteAffineDynamics
    , `DDF.Foundations.DynamicalSystemsAndControl
    , `DDF.Foundations.FiniteIncidenceComplex
    , `DDF.Foundations.FiniteProbabilityAndTilting
    , `DDF.Foundations.FrechetCouplingAndCommonShock
    , `DDF.Foundations.InformationAndCoding
    , `DDF.Foundations.ModalAndOntology
    , `DDF.Foundations.NonFungibleMatchingAndPhase
    , `DDF.Foundations.OrderAndLattices
    , `DDF.Foundations.ProbabilityAndBayesianInference
    ]
  , [ `DDF.Foundations.ResourceAllocationAndFairness
    , `DDF.Foundations.ResponsePlansAndClockFamilies
    , `DDF.Foundations.StatisticalPowerAndEvidence
    , `DDF.Foundations.StoppingTimeAndRenewal
    , `DDF.Foundations.UnifiedProbabilityAndCslibPhaseSoundness
    , `DDF.Foundations.ViabilityKernel
    , `DDF.Foundations.WeightedGraphLaplaciansAndFlows
    , `DDF.Foundations.WeightedSpectralAndBlockRayleigh
    , `DDF.FrontierDiscovery
    , `DDF.FrontierDiscovery.AccessibilityCBAInversionAndDualHorizonPedagogy
    , `DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold
    , `DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits
    , `DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
    , `DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM
    , `DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw
    , `DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
    , `DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow
    , `DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
    , `DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
    , `DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
    , `DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality
    , `DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
    , `DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk
    , `DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum
    , `DDF.FrontierDiscovery.CollatzSyracuseContractionAndParityVectors
    , `DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria
    , `DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation
    , `DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds
    , `DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy
    , `DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
    , `DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
    , `DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
    ]
  , [ `DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility
    , `DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring
    , `DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure
    , `DDF.FrontierDiscovery.EndogenousCapacityMillstoneDebtAndHousingTransition
    , `DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation
    , `DDF.FrontierDiscovery.EpistemicAntiPromotionAndJurisdictionBarriers
    , `DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition
    , `DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
    , `DDF.FrontierDiscovery.ErdosStrausAndEgyptianFractionObstructions
    , `DDF.FrontierDiscovery.EzekielCausalOrderAndWholeLifeNonRecency
    , `DDF.FrontierDiscovery.FeedbackRefinementAndRepairFeasibilityCountermodels
    , `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
    , `DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
    , `DDF.FrontierDiscovery.FormalEthicsDeonticParadoxesChisholmResolution
    , `DDF.FrontierDiscovery.FourPolicyTurns
    , `DDF.FrontierDiscovery.GeneralDPDeterrenceAndPartialVestingEscrow
    , `DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence
    , `DDF.FrontierDiscovery.GisinMassarCloningVsPointerBroadcasting
    , `DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
    , `DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds
    , `DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
    , `DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
    , `DDF.FrontierDiscovery.InfiniteHorizonMoralAggregationAndRamseyParadoxes
    , `DDF.FrontierDiscovery.InformationEscalationLadderSeparation
    , `DDF.FrontierDiscovery.InformationGeometryFisherMetricAndCramerRao
    , `DDF.FrontierDiscovery.InteriorBosonicEPNIAndDirichletToNeumannInversion
    , `DDF.FrontierDiscovery.IsolationOverfittingAndOpenSystemReception
    , `DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
    , `DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence
    , `DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal
    , `DDF.FrontierDiscovery.MechanismDesignMyersonRevenueEquivalence
    ]
  , [ `DDF.FrontierDiscovery.MindAttributionCrueltyFluidCompensationAndSomaticBasin
    , `DDF.FrontierDiscovery.MisspecifiedBayesianKLMinimizerConcentration
    , `DDF.FrontierDiscovery.MosaicHomomorphismAndFiduciaryDelegationBoundaries
    , `DDF.FrontierDiscovery.MultiContextFormationAndOODGeneralization
    , `DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary
    , `DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
    , `DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds
    , `DDF.FrontierDiscovery.NonCooperativeNashExistenceSpernerBrouwer
    , `DDF.FrontierDiscovery.NonLinearDynamicsBifurcationChaosAndSharkovsky
    , `DDF.FrontierDiscovery.NonOffsettingTrialArchitectureAndMeasurementInvariance
    , `DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma
    , `DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
    , `DDF.FrontierDiscovery.OpenSourceGameTheoryPartialTransparency
    , `DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
    , `DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality
    , `DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure
    , `DDF.FrontierDiscovery.PartialOrderNonValorizationAndConsummatedAuthorship
    , `DDF.FrontierDiscovery.PersonalFidelityVsImpersonalAggregation
    , `DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse
    , `DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR
    , `DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
    , `DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism
    , `DDF.FrontierDiscovery.QuantumErrorCorrectionKnillLaflammeConditions
    , `DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
    , `DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
    , `DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
    , `DDF.FrontierDiscovery.RamseyDiagonalAndSidonSetExtremalBounds
    , `DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma
    , `DDF.FrontierDiscovery.RetrainingContaminationCapabilityLatticeAndPermanentAccusation
    , `DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation
    ]
  , [ `DDF.FrontierDiscovery.ScalableOversightDebateAndVerificationGames
    , `DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
    , `DDF.FrontierDiscovery.SelfReferentialAgentsLobianCooperation
    , `DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
    , `DDF.FrontierDiscovery.SocialChoiceArrowUltrafilterTheorem
    , `DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
    , `DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
    , `DDF.FrontierDiscovery.StatisticalLearningPACAndVCBounds
    , `DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
    , `DDF.FrontierDiscovery.StochasticDominanceAndRiskAverseWelfare
    , `DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
    , `DDF.FrontierDiscovery.ThermalDetailedBalanceEigenDissipationFloor
    , `DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction
    , `DDF.FrontierDiscovery.TopologicalFixedPointBrouwerAndBanachContraction
    , `DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck
    , `DDF.FrontierDiscovery.TriProbeHubbleSplitAndCPLEarlyInvariance
    , `DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap
    , `DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
    , `DDF.FrontierDiscovery.UncertaintyRobustClinicalAndLearningBounds
    , `DDF.FrontierDiscovery.UnifiedFrontierNoveltyDiscoverySynthesis
    , `DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds
    , `DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel
    , `DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness
    , `DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
    , `DDF.FrontierDiscovery.ViralFalsehoodIllusoryTruthAndSelfDiagnosis
    , `DDF.Groundings
    , `DDF.Groundings.CslibFormalLanguagesAndAutomataBridge
    , `DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge
    , `DDF.Groundings.CslibTransitionSystemsAndProcessBridge
    , `DDF.Groundings.FoundationGodelIncompletenessBridge
    ]
  , [ `DDF.Groundings.FoundationModalProvabilityBridge
    , `DDF.Groundings.MathlibComputabilityHaltingBridge
    , `DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge
    , `DDF.Groundings.MathlibModelTheorySemanticsBridge
    , `DDF.Groundings.MathlibSpectralTheoremQuantumBridge
    , `DDF.Groundings.PhyslibClassicalMechanicsBridge
    , `DDF.Groundings.PhyslibCosmologyFLRWBridge
    , `DDF.Groundings.PhyslibQuantumMechanicsBridge
    , `DDF.Groundings.PhyslibRelativityCausalityBridge
    , `DDF.Groundings.PhyslibStatisticalMechanicsBridge
    , `DDF.Groundings.QuantumInfoEntanglementMeasurementBridge
    , `DDF.Groundings.QuantumInfoEntropyDPIBridge
    , `DDF.Hinges
    , `DDF.Hinges.CreatorVsCommissionedAgentHinge
    , `DDF.Hinges.EvidentialHorrorAndHiddennessHinge
    , `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
    , `DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
    , `DDF.History
    , `DDF.History.AncientNearEasternCovenantLawAndJubileeComparison
    , `DDF.History.ArchaeologyChronologyAndStratigraphy
    , `DDF.History.CanonFormationAndTextualTransmission
    , `DDF.History.ComparativeInstitutionalEvolutionAndCivilizationalResilience
    , `DDF.History.EarlyChurchCreedalAnchoringAndMultiStreamWitness
    , `DDF.History.GenealogyDemographyAndHumanOrigins
    , `DDF.History.HistoricalInferenceAndBayesianTestimony
    , `DDF.History.HistoricalSystemsEngine
    , `DDF.History.SecondTempleJudaismMonotheismAndApocalypticContext
    , `DDF.HouseholdsAndEducation
    , `DDF.IdentityAndFinality
    , `DDF.Interop
    ]
  , [ `DDF.Interop.AlgorithmicInformationAndMDL
    , `DDF.Interop.BenzmuellerModalUltrafilter
    , `DDF.Interop.CategoryTheoreticWorldviewFunctors
    , `DDF.Interop.CausalDoCalculusAndIdentifiability
    , `DDF.Interop.ContinuousLyapunovDynamics
    , `DDF.Interop.FanoAndChannelCapacity
    , `DDF.Interop.FixedPointSelfReferenceAndLimits
    , `DDF.Interop.HigherOrderModalLogicQuantifiers
    , `DDF.Interop.MathlibKLDataProcessing
    , `DDF.Interop.MeasureTheoreticFineTuning
    , `DDF.Interop.StochasticMartingaleEpistemics
    , `DDF.Interop.SubgamePerfectInstitutionGames
    , `DDF.Kernel
    , `DDF.Kernel.AppliedCalibrationFoundations
    , `DDF.Kernel.BlindDiscoveryMathBridges
    , `DDF.Kernel.BlindDiscoveryPremises
    , `DDF.Kernel.ChristianTraditionsHistoricalMatrix
    , `DDF.Kernel.Compiler
    , `DDF.Kernel.TextLogic.Passages
    , `DDF.Kernel.TextLogic.Profiles
    , `DDF.Kernel.TextLogic.Speech
    , `DDF.Kernel.TextLogic.Snapshot
    , `DDF.Kernel.TextLogic.Validation
    , `DDF.Kernel.TextLogic.Corpus.Schema
    , `DDF.Kernel.TextLogic.Corpus.Part00
    , `DDF.Kernel.TextLogic.Corpus.Part01
    , `DDF.Kernel.TextLogic.Corpus.Part02
    , `DDF.Kernel.TextLogic.Corpus.Part03
    , `DDF.Kernel.TextLogic.Corpus.Part04
    , `DDF.Kernel.TextLogic.Corpus.Part05
    , `DDF.Kernel.TextLogic.Corpus.Part06
    , `DDF.Kernel.TextLogic.Corpus.Part07
    , `DDF.Kernel.TextLogic.Corpus.Part08
    , `DDF.Kernel.TextLogic.Corpus.Part09
    , `DDF.Kernel.TextLogic.Corpus.Part10
    , `DDF.Kernel.TextLogic.Corpus.Part11
    , `DDF.Kernel.TextLogic.Corpus.Part12
    , `DDF.Kernel.TextLogic.Corpus.Part13
    , `DDF.Kernel.TextLogic.Corpus.Part14
    , `DDF.Kernel.TextLogic.Corpus.Part15
    , `DDF.Kernel.TextLogic.Corpus.Part16
    , `DDF.Kernel.TextLogic.Corpus.Part17
    , `DDF.Kernel.TextLogic.Corpus.Part18
    , `DDF.Kernel.TextLogic.Corpus.Part19
    , `DDF.Kernel.TextLogic.Corpus.Part20
    , `DDF.Kernel.TextLogic.Corpus.Part21
    , `DDF.Kernel.TextLogic.Corpus.Part22
    , `DDF.Kernel.TextLogic.Corpus.Part23
    , `DDF.Kernel.TextLogic.Corpus.Trials
    , `DDF.Kernel.TextLogic.Corpus.Index
    , `DDF.Kernel.TextLogic.Corpus
    , `DDF.Kernel.TextLogic.Consequences
    , `DDF.Kernel.TextLogic.Agency
    , `DDF.Kernel.TextLogicBridge
    , `DDF.Kernel.TextLogic.VerdictVisibility
    , `DDF.Kernel.ConclusionSchema
    , `DDF.Kernel.ConclusionsDeepFoundationsAndGroundings
    , `DDF.Kernel.ConclusionsEpistemicsAndEconomics
    , `DDF.Kernel.ConclusionsExtensionsAndKernelFoundations
    , `DDF.Kernel.ConclusionsFoundationsAndScience
    , `DDF.Kernel.ConclusionsFrontierExpansion
    , `DDF.Kernel.ConclusionsHingesAndArena
    , `DDF.Kernel.ConclusionsHistoryChristologyAndFinality
    , `DDF.Kernel.ConclusionsMindPersonAndInstitutions
    , `DDF.Kernel.EmpiricalCalibrationExtended
    , `DDF.Kernel.EmpiricalCalibrationFoundations
    , `DDF.Kernel.EnvAuditor
    ]
  , [ `DDF.Kernel.EpistemicFoundations
    , `DDF.Kernel.EqualizedRivalSteelmanFoundations
    , `DDF.Kernel.ExpandedTextualCorpusSynthesis
    , `DDF.Kernel.JointScopeSensitivity
    , `DDF.Kernel.ForwardPremiseCompiler
    , `DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
    , `DDF.Kernel.HingeClosureFoundations
    , `DDF.Kernel.LogicEngine
    , `DDF.Kernel.LogosOneRealityBridge
    , `DDF.Kernel.LxxQumranMorphologyBridge
    , `DDF.Kernel.MeaningExtractionEngine
    , `DDF.Kernel.MultiStreamTestimonyAndInformationBridges
    , `DDF.Kernel.MultiStudyMetaCalibration
    , `DDF.Kernel.PhilologicalTightening
    , `DDF.Kernel.PhilologyChristologyAndGround
    , `DDF.Kernel.PhilologyEcclesiologyCreationAndEthics
    , `DDF.Kernel.PhilologyFinalityAndSuffering
    , `DDF.Kernel.PhilologyHardTextsAndQumran
    , `DDF.Kernel.PhilologyLattice
    , `DDF.Kernel.PhilologyPersonhoodLawAndWitness
    , `DDF.Kernel.PhilologySchema
    , `DDF.Kernel.PhilologySoteriologyAndCovenant
    , `DDF.Kernel.PhilologyEdenAndWilderness
  , `DDF.Philology.PhilologyAgencyAndGrace
    , `DDF.Kernel.ReadingBridge
    , `DDF.Kernel.RegistryVerification
    , `DDF.Kernel.Registry
    , `DDF.Kernel.RenderHelpers
    , `DDF.Kernel.TemporalCovenantAndDivergence
    , `DDF.Kernel.TenEnginesScriptureIntegration
    , `DDF.Kernel.TreebankMorphologyBridge
    , `DDF.Kernel.TwoStageHermeneuticsAndTensions
    , `DDF.LawAndEthics
    , `DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards
    ]
  , [ `DDF.LawAndEthics.ContractConsentCoercionAndDuress
    , `DDF.LawAndEthics.DueProcessFairHearingAndRecusal
    , `DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism
    , `DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors
    , `DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits
    , `DDF.LawAndEthics.ProportionalityNecessityAndSelfDefense
    , `DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence
    , `DDF.MathematicsAndInformation
    , `DDF.Meta
    , `DDF.Meta.CompleteDisputeDecisionCatalog
    , `DDF.Meta.KernelHygieneAndVacuityAudit
    , `DDF.Meta.ModalCollapseMasterTaxonomy
    , `DDF.Meta.SafeguardingFormalVerificationSuite
    , `DDF.Meta.TarjanAxiomAudit
    , `DDF.Meta.WorldviewParetoFrontier
    , `DDF.Metaphysics
    , `DDF.MindAIAndLanguage
    , `DDF.MindAndLanguage
    , `DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
    , `DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception
    , `DDF.MindAndLanguage.EmbodiedHabitAndWillFormation
    , `DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
    , `DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity
    , `DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant
    , `DDF.MindAndLanguage.PredictiveMindAndAttention
    , `DDF.MindAndLanguage.SemanticsReferenceAndTruth
    , `DDF.PersonhoodAndNormativity
    , `DDF.Physics
    , `DDF.Physics.InformationThermodynamicsAndLife
    , `DDF.Physics.NoetherSymmetryAndConservation
    ]
  , [ `DDF.Physics.PhysicalLawContingencyAndFineTuning
    , `DDF.Physics.QuantumCore
    , `DDF.Physics.QuantumDecoherenceAndMeasurement
    , `DDF.Physics.QuantumEntanglementAndBellInequality
    , `DDF.Physics.QuantumStatesAndObservables
    , `DDF.Physics.SpacetimeCausalityAndRelativity
    , `DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
    , `DDF.PhysicsAndCosmology
    , `DDF.PracticalRules
    , `DDF.Reality
    , `DDF.Reality.AseityCoverage
    , `DDF.Reality.AxiomOfPurposeModelTheory
    , `DDF.Reality.CanonicalPurposeTower
    , `DDF.Reality.DisputeResolutionEngine
    , `DDF.Reality.FullnessAndGift
    , `DDF.Reality.GoodPrivationAndSuffering
    , `DDF.Reality.GroundAndContingency
    , `DDF.Reality.GroundingObservations
    , `DDF.Reality.GroundingIncidence
    , `DDF.Reality.GroundingReconstruction
    , `DDF.Reality.GroundingWeights
    , `DDF.Reality.HumanBecomingAndDevelopment
    , `DDF.Reality.InstitutionsPowerAndAccountability
    , `DDF.Reality.InverseDivinitySolver
    , `DDF.Reality.JusticeRedressAndFinality
    , `DDF.Reality.LayeredCategories
    , `DDF.Reality.MindModelAndArtificialAgency
    , `DDF.Reality.PublicTranslationAndDiscernmentGates
    , `DDF.Reality.ReductArenaAndClauseGrammar
    , `DDF.Reality.SilhouetteIdentifiability
    , `DDF.Reality.SourceDiscrimination
    , `DDF.Reality.SupernaturalInterfacesAndBudget
    , `DDF.Reality.SwitchSeparation
    , `DDF.Reality.TimeCausationAndPersistence
    , `DDF.Reality.TruthEncounterAndEpistemicLight
    , `DDF.Reality.TypedBridgeConstitution
    , `DDF.Reality.WorldviewComparisonEngine
    , `DDF.Rivals
    ]
  , [ `DDF.Rivals.AugustinianReformedECT
    , `DDF.Rivals.AxiarchicImpersonalism
    , `DDF.Rivals.ClassicalThomisticSimplicity
    , `DDF.Rivals.CognitiveDebunkingOfReligion
    , `DDF.Rivals.ConditionalImmortalitySteelman
    , `DDF.Rivals.DeismAndNonIntervention
    , `DDF.Rivals.ExistentialismAndAbsurdism
    , `DDF.Rivals.IslamicClassicalKalamAndTawhid
    , `DDF.Rivals.KantianDeontologyAndMoralPostulates
    , `DDF.Rivals.MolinismAndMiddleKnowledge
    , `DDF.Rivals.NaturalisticMoralRealism
    , `DDF.Rivals.NonDualismAndAnatta
    , `DDF.Rivals.OpenAndProcessTheism
    , `DDF.Rivals.PanentheismAndCosmicMind
    , `DDF.Rivals.RawlsianContractualismAndScanlon
    , `DDF.Rivals.ReductivePhysicalism
    , `DDF.Rivals.SimulationAndComputationalism
    , `DDF.Rivals.StoicVirtueAndDeterminism
    , `DDF.Rivals.TheravadaKarmaAndRebirth
    , `DDF.Rivals.TotalUtilitarianismAndLongtermism
    , `DDF.Rivals.UniversalReconciliationSteelman
    , `DDF.Sources
    , `DDF.Sources.ArchiveLiteratureApplied
    , `DDF.Sources.ArchiveLiteratureHumanities
    , `DDF.Sources.ArchiveLiteratureScience
    , `DDF.Sources.ArchiveScriptureNT
    , `DDF.Sources.ArchiveScriptureOT
    , `DDF.Sources.Empirical
    , `DDF.Sources.EmpiricalAgency
    , `DDF.Sources.EmpiricalExtended
    , `DDF.Sources.EmpiricalHingeCalibrationTables
    ]
  , [ `DDF.Sources.EmpiricalMultiStudyPools
    , `DDF.Sources.EmpiricalPublishedTables
    , `DDF.Sources.FastCheck
    , `DDF.Sources.Historical
    , `DDF.Sources.HistoricalAgency
    , `DDF.Sources.HistoricalComparativeCompletion
    , `DDF.Sources.HistoricalExtended
    , `DDF.Sources.PhilologyRuledOutReadings
    , `DDF.Sources.Premises
    , `DDF.Sources.PremisesExtended
    , `DDF.Sources.Schema
    , `DDF.Sources.ScriptureCanonicalCompletion
    , `DDF.Sources.ScriptureCatholicRevExtended
    , `DDF.Sources.ScriptureEpistlesRev
    , `DDF.Sources.ScriptureExpEpistlesRev
    , `DDF.Sources.ScriptureAgency
    , `DDF.Sources.ScriptureExpJohnActs
    , `DDF.Sources.ScriptureExpMajorProphets
    , `DDF.Sources.ScriptureExpMinorProphets
    , `DDF.Sources.ScriptureExpOTHistory
    , `DDF.Sources.ScriptureExpSynoptics
    , `DDF.Sources.ScriptureExpTorah
    , `DDF.Sources.ScriptureExpWisdomPsalms
    , `DDF.Sources.ScriptureGospelsActs
    , `DDF.Sources.ScriptureJohnActsExtended
    , `DDF.Sources.ScriptureOT
    , `DDF.Sources.ScriptureOTTorahHistory
    , `DDF.Sources.ScriptureOTWisdomProphets
    , `DDF.Sources.ScripturePaulineExtended
    , `DDF.Sources.ScriptureSynopticsExtended
    , `DDF.SufferingAndHiddenness
    , `DDF.Theology
    ]
  , [ `DDF.Theology.AtonementModelsComparativeTaxonomy
    , `DDF.Theology.ClassicalAttributesCoherence
    , `DDF.Theology.GraceFreedomAndNonCoercivePersuasion
    , `DDF.Theology.IncarnationTwoNaturesLogicalConsistency
    , `DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment
    , `DDF.Theology.NewCreationResurrectionAndContinuity
    , `DDF.Theology.PrayerPetitionAndProvidentialInteraction
    , `DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy
    , `DDF.TwelveLives
    , `DDF.UnifiedReality
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckAlgebra.GapSwap
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Cover
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Coverage
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Exact
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Moments
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Ordered
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Separation
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Tables
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Certificates
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Collisions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.DeckProof
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.EdgeMomentDef
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.EdgeMoments
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Histograms
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Tables
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealCards
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealRigidity
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealSquare
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealSwitch
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.Separation
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.SmallWitness
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.DeckBridge
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Rigidity
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.SignedFaces
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Size
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Subdivided
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Tails
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Transport
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldAsymptotic
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldConnected
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldFive
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldLimit
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldLocal
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldLogRate
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldRate
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldRatio
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldRows
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldStars
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldSwitch
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.Guard
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.Rank
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Graph
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Order
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Separation
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Unmarked
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.FiveCardReversal
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.RepeatedReports
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.CombinatorialGovernanceAndEpistemicLimits
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.CommonCube
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.Density
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.LightPeeling
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.TripleConcentration
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.DeckGraphs.LongPathScore
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.DeckGraphs.SignedCone
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.Cone
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.CubeBoundary
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.EveryCore
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.FiberFlow
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.HoleScore
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.QuarterLimit
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.SingletonOrdering
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeDigits
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.Transfer
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.CasePromotion
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.CliqueCenters
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ConeResidualScores
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.HeavyLink
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ModelBridge
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.PairCliqueFive
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.PoolCenters
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ResidualCases
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RobustKernel
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedDegree
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedRealization
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedStars
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.SatelliteOrder
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.Score10
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.Score11
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.Score12Original
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Branching
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Certificate
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Columns
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Cut
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Embedding
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.FactoredTables
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Flow
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Masks
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Orbit
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Tables
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Tree
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCExact.Catalogue
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCHeavyAudit.HeavyTriples
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientCaps
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientLeaves
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientScores
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Case00
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Case01
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Claim00
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Claim01
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.ClawTerminal
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.ClawTight
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment02
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment03
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment04
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment05
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment06
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment07
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment08
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment09
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment10
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment11
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment12
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.KernelProbe
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Packed
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Pieces
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Run00
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Run01
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Semantic
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Signed
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.SignedCore
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Subjects
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Survivors
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Transfer04
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Transfer09
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ChargeCount
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ExceptionalCounts
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ExceptionalModels
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.FiberCounting
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.LocalCharge
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.MixedArea
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ModelRealization
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.OrderedCover
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.PairDegree
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.PrefixHalf
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ProfileExclusions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.Profiles
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.Quarter
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.QuarterBound
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.RankedCleanup
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.RowRealization
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.TripleGraph
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonSlice
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.Core
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CubeAvoid
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkMatching
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkPeeling
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.MatchingDegree
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustPromotion
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustScore
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.Verify
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCUpper.NinePetal
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Head
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Preserve
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.SmallBudget
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.SmallCodes
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.SmallTransfer
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.Budget
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.ChargeBound
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapDefinitions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapEven
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapPolynomial
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GreedyPath
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongCharge
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongDefinitions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongLower
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongUpper
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongVerified
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianAscent
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianExceptions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianExtra
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianGain
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianSingle
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.PackedBound
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.PineappleStep
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallInterpolation
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallNumbers
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallRows
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallValues
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.CheckedRank
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteBox
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteRange
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteRows
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongBound
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongRank
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.PackedSum
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Pair
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Quartic
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.RankChoice
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.ReplayBase
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Scan
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.SmallCut
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.SmallHead
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Terminal11
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.WeightedDeletion
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ascent
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Bernstein
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Blocks
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.EndpointCore
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Endpoints
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Geometry
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.LongPoly
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.LongSlope
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Median
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianBridge
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianGeometry
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianPacked
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianScalar
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianShape
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianTransfer
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianVerified
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Pair
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedMiddle
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedOuter
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedRank
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Shapes
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.ZeroPositions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Interval
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Junction
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LargeHead
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongAscent
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianFactors
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianIdentity
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianQuartic
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianReplay
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianRows
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianTests
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.QuarticIdentity
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.RankBridge
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.SmallGapBounds
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.AllOrders
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Assembly
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Checked
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Finite
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FirstCaps
    ]
  , [ `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FirstGap
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FixedVolume
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Kemeny
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.LargeOrder
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Preserving
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.RawSlope
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.SharpMoves
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.Direct
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.Exceptions
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.ShortScores
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.SmallFour
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.SmallShape
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit
    , `DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
    , `DDF.UnifiedReality.CrossLayerSpine.CorruptionToInstitutionsAndSafeguarding
    , `DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings
    , `DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
    , `DDF.UnifiedReality.CrossLayerSpine.DevelopmentToSinAndCorruption
    , `DDF.UnifiedReality.CrossLayerSpine.GrandUnifiedRealityTheorem
    , `DDF.UnifiedReality.CrossLayerSpine.HistoryTestimonyAndWorldviewSelection
    , `DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage
    , `DDF.UnifiedReality.CrossLayerSpine.MindToDevelopmentAndHabit
    , `DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection
    , `DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
    , `DDF.UnifiedReality.CrossLayerSpine.PhysicsToLifeAndInformation
    , `DDF.UnifiedReality.CrossLayerSpine.PhysicsToTheologyConstraints
    ]
  , [ `DDF.UnifiedReality.CrossLayerSpine.RedemptionRedressAndFinality
    , `DDF.UnifiedReality.CrossLayerSpine.StrandedIslandsMultiHop
    , `DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems
    , `DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge
    , `DDF.UnifiedReality.DomainSynthesisBridges.CombinatoricsAndProofPowerBridge
    , `DDF.UnifiedReality.DomainSynthesisBridges.MasterGrandSynthesisBridge
    , `DDF.UnifiedReality.DomainSynthesisBridges.MetaphysicsEmergenceAndFinalityBridge
    , `DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge
    , `DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge
    , `DDF.UnifiedReality.HingesAndCalibration.AllFiveHingesScopeSensitiveMDLParity
    , `DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer
    , `DDF.UnifiedReality.HingesAndCalibration.EpistemicTierSeparationAndSynkatabasisBoundary
    , `DDF.UnifiedReality.HingesAndCalibration.GeneralizedHingeIdentificationAndFinality
    , `DDF.UnifiedReality.HingesAndCalibration.Hinge3ClauseScopeAndUnifiedRealization
    , `DDF.UnifiedReality.HingesAndCalibration.Hinge3WeightSweepFrontier
    , `DDF.UnifiedReality.HingesAndCalibration.HistoricalCustodyGaloisAndMDL
    , `DDF.UnifiedReality.HingesAndCalibration.PhilologyLatticeAndTranslation
    , `DDF.UnifiedReality.HingesAndCalibration.RelativeEvidence
    , `DDF.UnifiedReality.HingesAndCalibration.RobustInterviews
    , `DDF.UnifiedReality.HingesAndCalibration.ScopeSensitiveMDLHinge3
    , `DDF.UnifiedReality.HingesAndCalibration.SharedLexiconExileFilterAndBereavementCalibration
    , `DDF.UnifiedReality.HingesAndCalibration.TailRiskAumannDisagreementAndFisherPersuasion
    , `DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee
    , `DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
    , `DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
    , `DDF.UnifiedReality.JusticeAndInstitutions.DisclosureDelayPartialIdentification
    , `DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency
    , `DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration
    , `DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice
    , `DDF.UnifiedReality.JusticeAndInstitutions.FederatedCovenantNetworksVsExtractiveEmpires
    , `DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
    , `DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax
    , `DDF.UnifiedReality.JusticeAndInstitutions.InstitutionalBraessAndSpectralFloquet
    , `DDF.UnifiedReality.JusticeAndInstitutions.JubileeHodgeAndExtraNos
    , `DDF.UnifiedReality.JusticeAndInstitutions.LinearJusticePrivacyDueProcess
    ]
  , [ `DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
    , `DDF.UnifiedReality.JusticeAndInstitutions.ObservableProxy
    , `DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress
    , `DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain
    , `DDF.UnifiedReality.JusticeAndInstitutions.TheodicyArenaAndSixEngineIndependence
    , `DDF.UnifiedReality.JusticeAndInstitutions.UnifiedCrossHingeMinimaxJusticeAndHumility
    , `DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
    , `DDF.UnifiedReality.MetaphysicsAndTheology.AtonementSuretyAndChristologyHinge
    , `DDF.UnifiedReality.MetaphysicsAndTheology.ComparativeTraditionsMatrix
    , `DDF.UnifiedReality.MetaphysicsAndTheology.CompleteAttributeLadderAndSixEngineUnification
    , `DDF.UnifiedReality.MetaphysicsAndTheology.ContingencyCollapseTrilemmaAndElectiveAgency
    , `DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls
    , `DDF.UnifiedReality.MetaphysicsAndTheology.FourFinalRivalsAndUniversalInvariance
    , `DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
    , `DDF.UnifiedReality.MetaphysicsAndTheology.GLAseityAutopoiesisHodgeCantillon
    , `DDF.UnifiedReality.MetaphysicsAndTheology.GLCooperationAutopoiesisAndAseity
    , `DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy
    , `DDF.UnifiedReality.MetaphysicsAndTheology.InfiniteSustainerAndSentienceLattice
    , `DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy
    , `DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification
    , `DDF.UnifiedReality.MetaphysicsAndTheology.OrthogonalTraditionsAxis
    , `DDF.UnifiedReality.MetaphysicsAndTheology.RedressDeismIncidenceAndWillAnchor
    , `DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals
    , `DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor
    , `DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence
    , `DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions
    , `DDF.UnifiedReality.MetaphysicsAndTheology.TheologyIncidenceAtonementCosmic
    , `DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship
    , `DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage
    , `DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace
    , `DDF.UnifiedReality.MindBioAndFormation.EmpiricalClinicalERPAttachmentCalibration
    , `DDF.UnifiedReality.MindBioAndFormation.FlourishingSabbathHealingAndAntiBypassing
    , `DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands
    , `DDF.UnifiedReality.MindBioAndFormation.GaussianDPTradeoffAndOversightWalls
    ]
  , [ `DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding
    , `DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis
    , `DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning
    , `DDF.UnifiedReality.MindBioAndFormation.InterventionCodes
    , `DDF.UnifiedReality.MindBioAndFormation.LanguageMetaphorDriftAndFiniteMinds
    , `DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality
    , `DDF.UnifiedReality.MindBioAndFormation.PositiveFlourishingCovenantJoyAndSabbath
    , `DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift
    , `DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling
    , `DDF.UnifiedReality.MindBioAndFormation.WholeHumanHouseholdAndChurchLifecycle
    , `DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
    , `DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI
    , `DDF.UnifiedReality.QuantumAndRelativity.CurvedSpacetimeBernalSanchezProvidence
    , `DDF.UnifiedReality.QuantumAndRelativity.OneHistoryQuantumContinuity
    , `DDF.UnifiedReality.QuantumAndRelativity.JointRecordCuts
    , `DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
    , `DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelEnvelope
    , `DDF.UnifiedReality.QuantumAndRelativity.PairedRecordResponse
    , `DDF.UnifiedReality.QuantumAndRelativity.CalibratedParity
    , `DDF.UnifiedReality.QuantumAndRelativity.HiddenDirection
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelSharpness
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelRows
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelRowBound
    , `DDF.UnifiedReality.QuantumAndRelativity.SevenRows
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelTrade
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelInterval
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelStability
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelCertificate
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelCounter
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelProbe
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelCells
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelSeparation
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelOrdinary
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelTriple
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelRestore
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelRate
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelBalanced
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelSparse
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelProjection
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelMemory
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelObservable
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelReflection
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelInversion
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelBoundary
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelFourBit
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelDual
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelThreeCover
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelThreeExact
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelCriterion
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelFrame
    , `DDF.UnifiedReality.QuantumAndRelativity.PanelInstability
    , `DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast
    , `DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumAIOversight
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
    , `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
    , `DDF.UnifiedReality.QuantumAndRelativity.RaychaudhuriFocusingAndCovariantHorizonEntropy
    , `DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
    , `DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation
    , `DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
    , `DDF.WholeAccount
    ]
  ]

/-- Deterministic exact list of every owned `DDF` module expected in the
compiled environment (930 modules when `includeSelf = false` during compile-time
elaboration, 931 modules including `DDF.Audit` when `includeSelf = true` during
runtime audit). Enforcing exact module names prevents same-layer module
substitution where replacing one module by another leaves counts unchanged. -/
def expectedOwnedModules (includeSelf : Bool) : List Name :=
  let base := expectedOwnedModulesBaseChunks.flatten
  if includeSelf then `DDF.Audit :: base else base

/-- Aggregate result of auditing every owned module and declaration in a Lean `Environment`. -/
structure AuditSummary where
  /-- Total number of owned `DDF` / `DDF.*` modules discovered in the environment header. -/
  ownedModules : Nat := 0
  /-- Every owned module name discovered in the environment header (checked against `expectedOwnedModules`). -/
  observedModules : Array Name := #[]
  /-- Total number of declarations inspected across all owned modules. -/
  totalDecls : Nat := 0
  /-- Total number of proved theorems (`thmInfo`) verified across all owned modules. -/
  totalTheorems : Nat := 0
  /-- Declarations whose transitive axiom closure is completely empty (pure constructive core logic). -/
  pureLogicDecls : Nat := 0
  /-- Declarations relying only on `propext` and/or `Quot.sound`, without `Classical.choice`. -/
  propQuotOnlyDecls : Nat := 0
  /-- Declarations whose transitive axiom closure includes `Classical.choice`. -/
  classicalDecls : Nat := 0
  /-- Any project-owned global `axiom` declarations found (`(moduleName, declName)`): must be empty. -/
  customAxioms : Array (Name × Name) := #[]
  /-- Any owned declarations depending on an axiom outside `allowedAxioms` (`(moduleName, declName, badAxioms)`): must be empty. -/
  unexpectedAxioms : Array (Name × Name × Array Name) := #[]
  /-- Ordered per-layer breakdown of modules, declarations, and theorems. -/
  byLayer : List (String × LayerStats) := []

/-- Convert a shared `TarjanAuditSummary` into an `AuditSummary`. -/
private def summaryOfTarjan (t : TarjanAuditSummary) : AuditSummary :=
  { ownedModules := t.ownedModules
    observedModules := t.observedModules
    totalDecls := t.totalDecls
    totalTheorems := t.totalTheorems
    pureLogicDecls := t.pureLogicDecls
    propQuotOnlyDecls := t.propQuotOnlyDecls
    classicalDecls := t.classicalDecls
    customAxioms := t.customAxioms
    unexpectedAxioms := t.unexpectedAxioms
    byLayer := t.byLayer }

/-- Run the canonical O(V + E) Tarjan SCC transitive axiom engine (shared
identically with `Main.lean`) across every owned module in `env`, retaining the
memoized per-declaration axiom map for differential cross-checking. -/
def auditEnvironmentTarjanRaw (env : Environment) : TarjanAuditSummary :=
  auditEnvironmentTarjan env isOwnedModule layerOfModule ((expectedLayerCounts true).map Prod.fst)

/-- Inspect every declaration defined in every owned module of `env`.
Delegates directly to the canonical shared Tarjan SCC engine
(`DDF.Meta.TarjanAxiomAudit.auditEnvironmentTarjan`, identical to `Main.lean`)
with `env.setExporting false` so private helpers are audited alongside public
declarations with zero disagreements between compile-time and runtime auditors. -/
def auditEnvironment (env : Environment) : AuditSummary :=
  summaryOfTarjan (auditEnvironmentTarjanRaw env)

/-- Compare observed owned-module totals, per-layer counts, and exact module
names in `summary` against `expectedLayerCounts includeSelf` and
`expectedOwnedModules includeSelf`, returning a non-empty array of error
messages if any module is missing, extra, misplaced, or substituted within the
same layer. -/
def checkInventoryMismatches (summary : AuditSummary) (includeSelf : Bool) : Array String := Id.run do
  let mut errs : Array String := #[]
  let expectedTotal := expectedTotalModules includeSelf
  if summary.ownedModules != expectedTotal then
    errs := errs.push s!"expected exactly {expectedTotal} owned modules, found {summary.ownedModules}"
  for (layer, expCount) in expectedLayerCounts includeSelf do
    let found := match summary.byLayer.find? (fun p => p.1 == layer) with
      | some (_, st) => st.modules
      | none => 0
    if found != expCount then
      errs := errs.push s!"layer {layer}: expected {expCount} modules, found {found}"
  let expectedMods := expectedOwnedModules includeSelf
  let expectedSet : Std.HashSet Name := expectedMods.foldl (init := {}) fun s m => s.insert m
  let observedSet : Std.HashSet Name := summary.observedModules.foldl (init := {}) fun s m => s.insert m
  if expectedSet.size != expectedTotal then
    errs := errs.push s!"internal inventory error: expectedOwnedModules has {expectedSet.size} unique entries vs expectedTotal {expectedTotal}"
  let mut missing : Array Name := #[]
  for m in expectedMods do
    if !observedSet.contains m then
      missing := missing.push m
  let mut unexpected : Array Name := #[]
  for m in summary.observedModules do
    if !expectedSet.contains m then
      unexpected := unexpected.push m
  if !missing.isEmpty then
    let missingList := String.intercalate ", " (missing.toList.map toString)
    errs := errs.push s!"missing expected owned module(s) ({missing.size}): {missingList}"
  if !unexpected.isEmpty then
    let unexpectedList := String.intercalate ", " (unexpected.toList.map toString)
    errs := errs.push s!"unexpected owned module(s) ({unexpected.size}): {unexpectedList}"
  return errs

/-- Print a full human-readable audit report and verify every gate (exact module
inventory, non-zero theorem count, zero custom global axioms, zero unexpected
axioms or proof placeholders), returning `true` iff every gate passes. -/
def reportAndCheck (summary : AuditSummary) (includeSelf : Bool := true) : IO Bool := do
  IO.println "DDF-Lean Programmatic Recursive Kernel Audit (Lean 4.36.0)"
  IO.println s!"  Owned modules audited:        {summary.ownedModules}"
  IO.println s!"  Owned declarations audited:   {summary.totalDecls}"
  IO.println s!"  Owned theorems verified:      {summary.totalTheorems}"
  IO.println s!"  Axiom profile (declarations): pure={summary.pureLogicDecls}, propext/Quot={summary.propQuotOnlyDecls}, Classical={summary.classicalDecls}"
  IO.println "  Layer breakdown:"
  for (layer, st) in summary.byLayer do
    if st.modules > 0 then
      IO.println s!"    - {layer}: {st.modules} modules, {st.declarations} decls, {st.theorems} theorems"
  let mut ok := true
  let invErrs := checkInventoryMismatches summary includeSelf
  if !invErrs.isEmpty then
    IO.eprintln "AUDIT FAILURE: module inventory mismatch:"
    for e in invErrs do
      IO.eprintln s!"  - {e}"
    ok := false
  if summary.totalTheorems == 0 then
    IO.eprintln "AUDIT FAILURE: zero theorems audited."
    ok := false
  if !summary.customAxioms.isEmpty then
    IO.eprintln s!"AUDIT FAILURE: {summary.customAxioms.size} custom global axiom declaration(s) found:"
    for (m, d) in summary.customAxioms do
      IO.eprintln s!"  - [{m}] {d}"
    ok := false
  if !summary.unexpectedAxioms.isEmpty then
    IO.eprintln s!"AUDIT FAILURE: {summary.unexpectedAxioms.size} declaration(s) depend on forbidden axioms:"
    for (m, d, axs) in summary.unexpectedAxioms[:25] do
      IO.eprintln s!"  - [{m}] {d} -> {axs}"
    ok := false
  if ok then
    IO.println "  Axiom gate:                   PASS (0 proof placeholders, 0 custom axioms, standard foundations only)"
  return ok

-- Compile-time elaboration gate: executes automatically during `lake build`
-- over the live Lean environment. Throws an elaboration error (failing the
-- build) if any owned module is missing or extra (`includeSelf = false` expects
-- 930 imported owned modules), if any project assumptions are declared, if any
-- declaration depends transitively on a proof placeholder or unapproved axiom
-- under EITHER the canonical shared Tarjan SCC engine OR `Lean.collectAxioms`,
-- if Tarjan SCC ever misses an axiom reported by `Lean.collectAxioms`,
-- or if any kernel hygiene / Stage 1 philology isolation violation exists.
run_cmd do
  let env ← getEnv
  let tarjanRaw := auditEnvironmentTarjanRaw env
  let summary := summaryOfTarjan tarjanRaw
  let invErrs := checkInventoryMismatches summary false
  if !invErrs.isEmpty then
    throwError "DDF.Audit compile-time inventory gate failed: {invErrs}."
  if !summary.customAxioms.isEmpty then
    throwError "DDF.Audit compile-time gate failed: custom global axioms found: {summary.customAxioms}."
  if !summary.unexpectedAxioms.isEmpty then
    throwError "DDF.Audit compile-time gate failed: forbidden axioms found in {summary.unexpectedAxioms.size} declarations, first: {summary.unexpectedAxioms[0]!}."
  let diff := checkLeanCollectAxiomsSubset env isOwnedModule tarjanRaw
  if diff.declarationsChecked != summary.totalDecls then
    throwError "DDF.Audit differential gate failed: checked {diff.declarationsChecked} decls vs Tarjan {summary.totalDecls}."
  if !diff.missingFromTarjan.isEmpty then
    throwError "DDF.Audit differential gate failed: Tarjan cache missing {diff.missingFromTarjan.size} declaration(s), first: {diff.missingFromTarjan[0]!}."
  if !diff.leanForbiddenAxioms.isEmpty then
    throwError "DDF.Audit differential gate failed: Lean.collectAxioms found forbidden axioms in {diff.leanForbiddenAxioms.size} declarations, first: {diff.leanForbiddenAxioms[0]!}."
  if !diff.tarjanUnderReports.isEmpty then
    throwError "DDF.Audit differential gate failed: Tarjan SCC missed axioms reported by Lean.collectAxioms in {diff.tarjanUnderReports.size} declarations, first: {diff.tarjanUnderReports[0]!}."
  if !tarjanRaw.unresolvedNames.isEmpty then
    throwError "DDF.Audit compile-time gate failed: {tarjanRaw.unresolvedNames.size} unresolved declaration lookup(s), first: {tarjanRaw.unresolvedNames[0]!}."
  let hygiene := DDF.Meta.KernelHygieneAndVacuityAudit.auditKernelHygieneAndIsolation env (requireFullStage1Roster := true)
  if !hygiene.hygieneViolations.isEmpty then
    throwError "DDF.Audit compile-time kernel hygiene gate failed ({hygiene.hygieneViolations.size} violations), first: {hygiene.hygieneViolations[0]!}."
  if !hygiene.stage1IsolationViolations.isEmpty then
    throwError "DDF.Audit compile-time Stage 1 philology isolation gate failed: {hygiene.stage1IsolationViolations}."
  if hygiene.stage1PhilologyModulesChecked == 0 then
    throwError "DDF.Audit compile-time Stage 1 philology isolation gate failed: 0 Philology* modules audited."
  for c in DDF.Kernel.allConclusions do
    DDF.Meta.KernelHygieneAndVacuityAudit.checkNonVacuousDecl c.leanDeclaration

/-- Standalone runtime audit entry point (loads all 931 compiled modules
including `DDF.Audit` itself, prints the full layer-by-layer breakdown plus
Tarjan cache completeness, `DDF.Audit` `Lean.collectAxioms` differential closure,
kernel hygiene, and Stage 1 philology isolation results, and returns exit code
`0` on PASS or `1` on any defect). -/
def runRuntimeAudit : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules
    #[{ module := `DDF }, { module := `DDF.AdversarialChecks }, { module := `DDF.FormalTests }, { module := `DDF.Audit }]
    {} (loadExts := false)
  let tarjanRaw := auditEnvironmentTarjanRaw env
  let summary := summaryOfTarjan tarjanRaw
  let mut passed ← reportAndCheck summary true
  let mut missingCache : Array (Name × Name) := #[]
  let mut auditModDecls : Nat := 0
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  for i in [:modNames.size] do
    let modName := modNames[i]!
    if isOwnedModule modName then
      if let some md := modData[i]? then
        for decl in md.constNames do
          if modName == `DDF.Audit then
            auditModDecls := auditModDecls + 1
          if (tarjanRaw.declAxioms.get? decl).isNone then
            missingCache := missingCache.push (modName, decl)
  if !missingCache.isEmpty then
    IO.eprintln s!"  Tarjan cache gate:            FAIL ({missingCache.size} owned decls missing from Tarjan cache, first: {missingCache[0]!})"
    passed := false
  else
    IO.println s!"  Tarjan cache gate:            PASS (all {summary.totalDecls} owned declarations present in Tarjan cache)"
  let auditDiff := checkLeanCollectAxiomsSubset env (fun m => m == `DDF.Audit) tarjanRaw
  if auditDiff.declarationsChecked != auditModDecls ||
      !auditDiff.missingFromTarjan.isEmpty ||
      !auditDiff.leanForbiddenAxioms.isEmpty ||
      !auditDiff.tarjanUnderReports.isEmpty then
    IO.eprintln s!"  DDF.Audit differential gate:  FAIL (checked={auditDiff.declarationsChecked}/{auditModDecls}, missing={auditDiff.missingFromTarjan.size}, forbidden={auditDiff.leanForbiddenAxioms.size}, underReports={auditDiff.tarjanUnderReports.size})"
    passed := false
  else
    IO.println s!"  DDF.Audit differential gate:  PASS ({auditDiff.declarationsChecked}/{auditModDecls} DDF.Audit decls cross-checked with Lean.collectAxioms; 0 missing, 0 forbidden, 0 under-reports)"
  if !tarjanRaw.unresolvedNames.isEmpty then
    IO.eprintln s!"  Tarjan unresolved gate:       FAIL ({tarjanRaw.unresolvedNames.size} unresolved lookup(s), first: {tarjanRaw.unresolvedNames[0]!})"
    passed := false
  let hygiene := DDF.Meta.KernelHygieneAndVacuityAudit.auditKernelHygieneAndIsolation env (requireFullStage1Roster := true)
  IO.println s!"  Kernel hygiene modules:       {hygiene.modulesChecked}"
  IO.println s!"  Stage 1 philology modules:    {hygiene.stage1PhilologyModulesChecked}"
  if !hygiene.hygieneViolations.isEmpty then
    IO.println s!"  Kernel hygiene gate:          FAIL ({hygiene.hygieneViolations.size} violations)"
    for v in hygiene.hygieneViolations.take 20 do
      IO.println s!"    - {v}"
    passed := false
  else
    IO.println "  Kernel hygiene gate:          PASS (0 import all, 0 csimp, 0 unsafe, 0 extern, 0 implemented_by, 0 illicit init, 0 trojan unicode)"
  if !hygiene.stage1IsolationViolations.isEmpty || hygiene.stage1PhilologyModulesChecked == 0 then
    IO.println s!"  Stage 1 isolation gate:       FAIL ({hygiene.stage1IsolationViolations.size} violations)"
    for v in hygiene.stage1IsolationViolations.take 20 do
      IO.println s!"    - {v}"
    passed := false
  else
    IO.println "  Stage 1 isolation gate:       PASS (0 downstream theology/hinge/rival/unified imports in Philology*)"
  return if passed then 0 else 1

end DDF.Audit
