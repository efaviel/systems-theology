import Lean.Data.Name
import DDF.Sources.Schema

/-!
# Kernel Conclusion and Computed Verdict Schema

Standalone output schema for the DDF formal kernel. Every JSON and Markdown
report produced by `lake exe ddf_compile` renders records defined in this file,
so anyone inspecting compiled outputs can look up the exact meaning of every
domain code, verdict kind, binding role, epistemic provenance track, status
code, and sensitivity row here.

Architectural guarantees encoded by these types:
- **Verified Lean witnesses:** every `ConclusionEntry` points to a real
  compiled Lean declaration (`leanDeclaration : Lean.Name`), checked against
  the Lean environment at compile time and by `DDF.Kernel.EnvAuditor`.
- **Direct evidence vs. parallels:** `BindingKind` separates primary evidence
  that directly supplies a hypothesis, quantitative bound, or textual datum
  from illuminating contextual parallels (`thematicParallel`).
- **Epistemic transparency:** `ConclusionRole` separates substantive
  mathematical/logical theorems from dataset-table threshold checks and kernel
  meta invariants, while `ClaimProvenance` tags every conclusion and verdict
  with one of seven explicit epistemic tracks.
- **Fail-closed executable verdicts:** `VerdictStatus` and `ComputedVerdict`
  represent not only substantive outcomes across every philosophical Hinge and
  applied axis, but also explicit domain errors, missing forecasts, profile
  contradictions, and Stage 1 philology rejections (`witnessTheorem = none`).
-/

namespace DDF.Kernel

/-! ## Reality Domains -/

/-- Twelve reality domains partitioning the standalone DDF formal kernel.
Each conclusion belongs to exactly one primary domain, identified in reports by
its three-letter `RealityDomain.code`. -/
inductive RealityDomain where
  /-- Metaphysical grounding, well-founded dependence chains, aseity, and modal creation (`ONT`). -/
  | ontologyAndGround
  /-- Physical law, thermodynamics, cosmology, and boundary physics (`PHY`). -/
  | physicsAndCosmology
  /-- Logic, computability, probability, information theory, and decision mathematics (`MAT`). -/
  | mathematicsAndInformation
  /-- Evolutionary biology, origins, sentience, and pre-human ecological history (`BIO`). -/
  | biologyAndOrigins
  /-- Consciousness, semantics, alignment, proxy failure, and AI moral standing (`MND`). -/
  | mindLanguageAndAI
  /-- Personal dignity, non-fungible moral debt, allocation floors, and victim redress (`PER`). -/
  | personhoodAndRedress
  /-- Governance, anti-capture architecture, disclosure routes, and abuse safeguarding (`INS`). -/
  | institutionsAndSafeguarding
  /-- Historical witnesses, textual transmission, copy-dependence, and canon testimony (`HIS`). -/
  | historyAndCanon
  /-- Incarnational Christology, divine prerogatives, and restorative grace (`CHR`). -/
  | christologyAndGrace
  /-- Evidential horrors, divine hiddenness, lament, and post-mortem resolution (`SUF`). -/
  | sufferingAndHiddenness
  /-- Numerical personal continuity, post-mortem identity, and final destiny models (`FIN`). -/
  | identityAndFinality
  /-- Exact decision boundaries governing the five core open Hinges (`HNG`). -/
  | governingHinges
  deriving DecidableEq, Repr, Inhabited

/-- Canonical ordered list of all twelve `RealityDomain` values used for
deterministic report generation and coverage audits. -/
def allDomains : List RealityDomain :=
  [ .ontologyAndGround
  , .physicsAndCosmology
  , .mathematicsAndInformation
  , .biologyAndOrigins
  , .mindLanguageAndAI
  , .personhoodAndRedress
  , .institutionsAndSafeguarding
  , .historyAndCanon
  , .christologyAndGrace
  , .sufferingAndHiddenness
  , .identityAndFinality
  , .governingHinges
  ]

/-- Stable three-letter domain prefix (e.g., `"ONT"`, `"HNG"`) used in
conclusion IDs and machine-readable JSON output. -/
def RealityDomain.code : RealityDomain → String
  | .ontologyAndGround => "ONT"
  | .physicsAndCosmology => "PHY"
  | .mathematicsAndInformation => "MAT"
  | .biologyAndOrigins => "BIO"
  | .mindLanguageAndAI => "MND"
  | .personhoodAndRedress => "PER"
  | .institutionsAndSafeguarding => "INS"
  | .historyAndCanon => "HIS"
  | .christologyAndGrace => "CHR"
  | .sufferingAndHiddenness => "SUF"
  | .identityAndFinality => "FIN"
  | .governingHinges => "HNG"

/-- Full human-readable domain heading for Markdown reports and tables. -/
def RealityDomain.label : RealityDomain → String
  | .ontologyAndGround => "Ontology and Ground"
  | .physicsAndCosmology => "Physics and Cosmology"
  | .mathematicsAndInformation => "Mathematics and Information"
  | .biologyAndOrigins => "Biology and Origins"
  | .mindLanguageAndAI => "Mind, Language, and AI"
  | .personhoodAndRedress => "Personhood, Debt, and Redress"
  | .institutionsAndSafeguarding => "Institutions and Safeguarding"
  | .historyAndCanon => "History, Canon, and Testimony"
  | .christologyAndGrace => "Christology and Grace"
  | .sufferingAndHiddenness => "Suffering and Hiddenness"
  | .identityAndFinality => "Personal Identity and Finality"
  | .governingHinges => "Governing Hinges"

/-! ## Verdict Kinds, Source Bindings, Roles, and Epistemic Provenance -/

/-- Formal logical form of a compiled kernel conclusion, telling readers what
kind of mathematical claim the witness theorem proves. -/
inductive VerdictKind where
  /-- Standard deductive implication proved from stated hypotheses inside Lean. -/
  | deductiveTheorem
  /-- Constructive countermodel or impossibility boundary showing what fails when a hypothesis is weakened. -/
  | countermodelBoundary
  /-- Sharp necessary-and-sufficient or phase-boundary result isolating an open Hinge. -/
  | exactHinge
  /-- Explicit numerical or rational threshold check evaluated over calibrated parameters. -/
  | computableThreshold
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for a `VerdictKind`. -/
def VerdictKind.label : VerdictKind → String
  | .deductiveTheorem => "Deductive Theorem"
  | .countermodelBoundary => "Countermodel Boundary"
  | .exactHinge => "Exact Hinge"
  | .computableThreshold => "Computable Threshold"

/-- Typed evidentiary role separating empirical/textual evidence from explicit
formal premises and illuminating thematic parallels. -/
inductive BindingKind where
  /-- Explicit formal hypothesis, axiom-of-purpose postulate, or mathematical modeling premise. -/
  | formalPremise
  /-- Empirical study supplying a quantitative `RationalInterval` that calibrates the theorem. -/
  | empiricalCalibration
  /-- Primary ancient text or historical witness supplying direct textual/historical data. -/
  | textualWitness
  /-- Contextual or conceptual parallel shown for orientation only; NOT required by the proof. -/
  | thematicParallel
  deriving DecidableEq, Repr, Inhabited

/-- Snake-case JSON key for a `BindingKind`. -/
def BindingKind.code : BindingKind → String
  | .formalPremise => "formal_premise"
  | .empiricalCalibration => "empirical_calibration"
  | .textualWitness => "textual_witness"
  | .thematicParallel => "thematic_parallel"

/-- Human-readable label for a `BindingKind`. -/
def BindingKind.label : BindingKind → String
  | .formalPremise => "Formal Premise"
  | .empiricalCalibration => "Empirical Calibration"
  | .textualWitness => "Textual Witness"
  | .thematicParallel => "Thematic Parallel"

/-- True strictly for empirical calibration studies and primary textual witnesses;
formal modeling premises and thematic parallels are tracked separately so pure
premises are never reported as empirical direct evidence. -/
def BindingKind.isDirectEvidence : BindingKind → Bool
  | .empiricalCalibration => true
  | .textualWitness => true
  | .formalPremise => false
  | .thematicParallel => false

/-- True for explicit formal/modeling premise bindings. -/
def BindingKind.isFormalPremise : BindingKind → Bool
  | .formalPremise => true
  | _ => false

/-- True for any proof-bearing binding (empirical, textual, or formal premise),
excluding contextual parallels. -/
def BindingKind.isProofBearing : BindingKind → Bool
  | .thematicParallel => false
  | _ => true

/-- Pointer tying a registered primary source (and any relevant rival reading IDs)
into a formal kernel conclusion, tagged with an explicit `BindingKind` so direct
evidence stays cleanly separated from thematic parallels. -/
structure SourceBinding where
  /-- Registered `SourceRecord.id` in `DDF.Sources.allDeepSources` (verified at compile time). -/
  sourceId : String
  /-- Optional list of registered `ReadingOption.readingId` entries governing how this source enters the result. -/
  readingIds : List String
  /-- Short human-readable explanation of the exact role this source plays in the conclusion. -/
  role : String
  /-- Evidentiary category (`formalPremise`, `empiricalCalibration`, `textualWitness`, or `thematicParallel`). -/
  kind : BindingKind := .formalPremise
  deriving DecidableEq, Repr, Inhabited

/-- Three-way epistemic role separating substantive domain results from
table-threshold verification checks and kernel self-audit theorems. -/
inductive ConclusionRole where
  /-- Substantive mathematical, philosophical, empirical, or comparative theorem in a reality domain. -/
  | substantiveResult
  /-- Concrete threshold or consistency check over registered empirical/textual source tables. -/
  | recordCheck
  /-- Internal infrastructure, soundness, non-circularity, or inventory meta-theorem about the kernel itself. -/
  | kernelMeta
  deriving DecidableEq, Repr, Inhabited

/-- Snake-case JSON key for a `ConclusionRole`. -/
def ConclusionRole.code : ConclusionRole → String
  | .substantiveResult => "substantive_result"
  | .recordCheck => "record_check"
  | .kernelMeta => "kernel_meta"

/-- Human-readable label for a `ConclusionRole`. -/
def ConclusionRole.label : ConclusionRole → String
  | .substantiveResult => "Substantive Result"
  | .recordCheck => "Record Check"
  | .kernelMeta => "Kernel Meta / Infrastructure"

/-- Eight epistemic provenance tracks labeling the kind of justification backing
a conclusion or computed verdict, so mathematical theorems, cross-layer
structural constraints, empirical measurements, normative postulates, and
faith-level commitments stay transparent. -/
inductive ClaimProvenance where
  /-- Pure mathematics, logic, probability, or decision theory shared across all rational frameworks. -/
  | sharedMathematics
  /-- Cross-layer constraint transfer proving how one discipline's verified law forbids, prices, or shapes models at another layer. -/
  | crossLayerConstraint
  /-- Result calibrated by published scientific, clinical, or statistical measurements. -/
  | empiricalMeasurement
  /-- Result resting on an explicitly declared ethical, legal, or governance norm (e.g., bearer floors or safeguarding). -/
  | normativePostulate
  /-- Result involving an explicit Axiom-of-Purpose or metaphysical commitment. -/
  | axiomOfPurpose
  /-- Result grounded in historical, archaeological, or patristic witness evaluation. -/
  | historicalTestimony
  /-- Result grounded in original-language grammar, morphology, lexicography, or textual criticism. -/
  | corpusPhilology
  /-- Result conditional on a future-oriented promissory or eschatological horizon (e.g., post-mortem redress or finality). -/
  | promissoryConstraint
  deriving DecidableEq, Repr, Inhabited

/-- Snake-case JSON key for a `ClaimProvenance` track. -/
def ClaimProvenance.code : ClaimProvenance → String
  | .sharedMathematics => "shared_mathematics"
  | .crossLayerConstraint => "cross_layer_constraint"
  | .empiricalMeasurement => "empirical_measurement"
  | .normativePostulate => "normative_postulate"
  | .axiomOfPurpose => "axiom_of_purpose"
  | .historicalTestimony => "historical_testimony"
  | .corpusPhilology => "corpus_philology"
  | .promissoryConstraint => "promissory_constraint"

/-- Human-readable label for a `ClaimProvenance` track. -/
def ClaimProvenance.label : ClaimProvenance → String
  | .sharedMathematics => "Shared Mathematics"
  | .crossLayerConstraint => "Cross-Layer Constraint"
  | .empiricalMeasurement => "Empirical Measurement"
  | .normativePostulate => "Normative Postulate"
  | .axiomOfPurpose => "Axiom of Purpose"
  | .historicalTestimony => "Historical Testimony"
  | .corpusPhilology => "Corpus Philology"
  | .promissoryConstraint => "Promissory Constraint"

/-- Default provenance classification derived from a conclusion's `RealityDomain`
and its direct source bindings whenever `ConclusionEntry.provenance?` is `none`. -/
def inferClaimProvenance (domain : RealityDomain) (bindings : List SourceBinding) : ClaimProvenance :=
  let hasEmpirical := bindings.any fun b => b.kind == .empiricalCalibration
  let hasTextual := bindings.any fun b => b.kind == .textualWitness
  match domain with
  | .mathematicsAndInformation | .physicsAndCosmology =>
    if hasEmpirical then .empiricalMeasurement else .sharedMathematics
  | .biologyAndOrigins | .mindLanguageAndAI =>
    if hasEmpirical then .empiricalMeasurement else .sharedMathematics
  | .personhoodAndRedress | .institutionsAndSafeguarding =>
    if hasEmpirical then .empiricalMeasurement else .normativePostulate
  | .historyAndCanon =>
    if hasTextual then .corpusPhilology else .historicalTestimony
  | .christologyAndGrace =>
    if hasTextual then .historicalTestimony else .axiomOfPurpose
  | .sufferingAndHiddenness =>
    if hasEmpirical then .empiricalMeasurement else .promissoryConstraint
  | .identityAndFinality =>
    if hasTextual then .corpusPhilology else .promissoryConstraint
  | .ontologyAndGround | .governingHinges => .axiomOfPurpose

/-! ## Registered Kernel Conclusions -/

/-- First-class standalone conclusion compiled from the DDF Lean kernel.
Each entry binds a human-readable summary and boundary disclosure directly to
its compiled `leanDeclaration`. `role` separates substantive results from
record checks and kernel meta proofs (`isKernelMeta` is retained for backward
compatibility and maps to `.kernelMeta` via `effectiveRole`). -/
structure ConclusionEntry where
  /-- Globally unique conclusion identifier (e.g., `K.ONT.001`, `K.HNG.004`). -/
  id : String
  /-- Primary `RealityDomain` under which this conclusion is classified. -/
  domain : RealityDomain
  /-- Concise human-readable title of the verified result. -/
  title : String
  /-- Logical form of the result (`deductiveTheorem`, `countermodelBoundary`, `exactHinge`, or `computableThreshold`). -/
  verdictKind : VerdictKind
  /-- Fully qualified Lean declaration name verified in the compiled environment with zero proof placeholders and standard axioms only. -/
  leanDeclaration : Lean.Name
  /-- Upstream `ConclusionEntry.id` prerequisites forming an acyclic conclusion dependency DAG. -/
  dependsOn : List String
  /-- Typed primary sources and readings entering (or paralleling) this conclusion. -/
  sourceBindings : List SourceBinding
  /-- Plain-language restatement of the formal mathematical or logical theorem proved. -/
  formalStatement : String
  /-- Explicit scope boundary noting what the theorem does NOT claim and where countermodels begin. -/
  boundaryNote : String
  /-- Candidate `ReadingOption.readingId` values whose adoption would alter a premise, witness, or criterion for applying this result. -/
  flipsUnderReadings : List String
  /-- Legacy flag marking kernel infrastructure/meta theorems (normalized via `effectiveRole`). -/
  isKernelMeta : Bool := false
  /-- Epistemic role (`substantiveResult`, `recordCheck`, or `kernelMeta`). -/
  role : ConclusionRole := .substantiveResult
  /-- Optional explicit override for the conclusion's `ClaimProvenance`; if `none`, computed by `inferClaimProvenance`. -/
  provenance? : Option ClaimProvenance := none
  deriving DecidableEq, Repr, Inhabited

/-- Resolve the canonical `ConclusionRole`, honoring the legacy `isKernelMeta` flag. -/
def ConclusionEntry.effectiveRole (e : ConclusionEntry) : ConclusionRole :=
  if e.isKernelMeta then .kernelMeta else e.role

/-- Resolve the canonical `ClaimProvenance`, using `provenance?` if provided or
falling back to `inferClaimProvenance`. -/
def ConclusionEntry.effectiveProvenance (e : ConclusionEntry) : ClaimProvenance :=
  e.provenance?.getD (inferClaimProvenance e.domain e.sourceBindings)

/-! ## Executable LogicEngine Verdict Statuses and Output Bundles -/

/-- Typed verdict status produced by the executable `LogicEngine` across every
evaluated axis, including domain-validation errors, missing forecasts, profile
contradictions, and Stage 1 philology gates. Readers of JSON/Markdown outputs
can look up every emitted status string (`VerdictStatus.code`) below. -/
inductive VerdictStatus where
  -- Hinge 1: Personal Fidelity vs Axiarchic Selector
  /-- Ultimate personal source directly owns and performs the cross-death promissory pledge. -/
  | sourceKeepsPledge
  /-- An impersonal axiarchic selector relies on a distinct local faithful agent to perform the pledge. -/
  | localAgentKeepsPledge
  /-- Axiarchic or silent ground selects values/worlds without supplying any cross-death pledge performer. -/
  | selectionWithoutPledgePerformance
  -- Hinge 2: Evidential Horror and Hiddenness (Adverse Channel)
  /-- On mortal observations alone, diagnostic sensitivity preserves an unoffset evidential margin against the hypothesis. -/
  | mortalMarginPreserved
  /-- A modeled post-mortem or restorative resolution factor numerically offsets the observed mortal injury cost. -/
  | resolutionOffsetsCost
  /-- Even after modeled resolution, an adverse resolved-history penalty persists on the ledger. -/
  | resolvedHistoryPenaltyPersists
  /-- Domain-validation failure: a supplied Hinge 2 likelihood ratio lies outside its mathematically valid domain. -/
  | invalidLikelihoodRatio
  -- Hinge 3: Creator vs Commissioned Agent
  /-- Combined copy-discounted prerogative evidence and MDL coding lengths favor the Creator self-revelation model. -/
  | creatorFavored
  /-- Creator and Commissioned-Agent models reach an exact net parity (tie) under the supplied weights and coding bits. -/
  | tied
  /-- Combined copy-discounted evidence and MDL coding lengths favor the Commissioned-Agent model. -/
  | commissionedAgentFavored
  /-- Domain-validation failure: a supplied Hinge 3 Bayes/evidence factor is non-positive or invalid. -/
  | invalidEvidenceFactor
  -- Hinge 4: Free Refusal vs Restorative Grace (Neutral Multi-Branch)
  /-- Single-disclosure model with two terminal outcomes (reconciliation or fixed non-reconciliation). -/
  | singleDisclosureTwoOutcome
  /-- Single-disclosure model with three distinct outcomes (reconciliation, voluntary cessation, or persistent refusal). -/
  | singleDisclosureThreeOutcome
  /-- Repeated uncoerced opportunity with a strict uniform resistance cap drives non-assent probability to zero (almost-sure reconciliation). -/
  | almostSureReconciliation
  /-- Voluntary conditional finality permits terminal cessation for settled, uncoerced refusal without endless torment. -/
  | voluntaryConditionalCessationPossible
  /-- Voluntary conditional cessation branch coupled with a non-zero risk of cumulative hardening. -/
  | voluntaryCessationWithHardeningRisk
  /-- Model permits involuntary cessation without the bearer's voluntary consent, triggering a vulnerability flag. -/
  | involuntaryCessationVulnerability
  /-- Cumulative moral hardening drives future assent probability to zero, closing the open future. -/
  | hardeningBreaksOpenFuture
  /-- Pareto-incomparable autonomous choices sustain open-ended deliberation without forced convergence or collapse. -/
  | endlessDeliberationPossible
  /-- No strict `< 1` uniform cap bounds per-step resistance, so almost-sure convergence does not follow. -/
  | noStrictResistanceCap
  /-- Domain-validation failure: the resistance-cap parameter or denominator is undefined or out of range. -/
  | undefinedResistanceCap
  -- Hinge 5: Pre-Human Animal Pain and Lawful Reserve (Adverse Channel)
  /-- Reserve weight is represented symbolically as an interval rather than collapsing to a point value. -/
  | symbolicReserveInterval
  /-- Strictly positive non-selective lawful reserve `w > 0` keeps the posterior floor bounded strictly above zero across deep time. -/
  | boundedAboveZeroByReserve
  /-- With zero non-selective reserve (`w = 0`), pure selective prevention decays exponentially toward zero over deep-time predation. -/
  | selectivePreventionCollapsesTowardZero
  /-- Selective-prevention per-epoch cap is not strictly below 1, so exponential collapse does not follow. -/
  | noStrictSelectiveDecay
  /-- Domain-validation failure: the reserve weight `w` falls outside `[0, 1]`. -/
  | invalidReserveWeight
  /-- Domain-validation failure: the selective-prevention cap lies outside its valid probability interval. -/
  | invalidSelectiveCap
  -- Safeguarding
  /-- Static paper-compliance rules alone admit formal countermodels (gatekeeping capture, mediation traps, omission vacuums). -/
  | staticComplianceExposesCountermodels
  /-- Strengthened safeguarding suite (independent external route, strict interim cutoff, non-mediation bypass) blocks all registered countermodels. -/
  | strengthenedSuiteSatisfied
  -- Allocation and Non-Fungible Redress
  /-- Pure aggregate-sum maximization can leave an individual injured bearer unrepaired to boost anonymous totals. -/
  | aggregateMaximumCanLeaveBearerUnrepaired
  /-- Enforcing non-fungible per-bearer floors guarantees directed redress for each affected bearer. -/
  | bearerFloorPreservesRedress
  -- Cross-Layer Physical Constraints & Marked-Sign Channel
  /-- Cross-layer physical, quantum, and informational laws actively constrain admissible higher-layer models while marked-sign forecasts remain absent. -/
  | crossLayerConstraintActive
  /-- Supplied marked-sign / scoped empirical likelihood ratio exceeds 1 (supports the specified hypothesis against its comparison law). -/
  | channelSupported
  /-- Supplied marked-sign / scoped empirical likelihood ratio equals 1 (neutral between the compared laws). -/
  | channelNeutral
  /-- Supplied marked-sign / scoped empirical likelihood ratio lies in [0, 1) (adverse to the specified hypothesis, including 0 refutation). -/
  | channelAdverse
  -- Ontology, Modal Creation, Personal Identity, Testimony, and AI Standing
  /-- Well-founded dependence chains terminate in an ungrounded, self-existent root. -/
  | wellFoundedSelfExistentGround
  /-- Contingent facts remain open to brute physical roots or non-terminating regress models. -/
  | bruteOrInfiniteRegressOpen
  /-- Grounding preserves genuine contingent creative alternatives (level L0, avoiding modal collapse). -/
  | creativeFreedomL0
  /-- Strong necessity/simplicity premises collapse all contingent truths into necessary ones (global modal collapse L4). -/
  | globalModalCollapseL4
  /-- Post-mortem or cross-gap identity preserves strict numerical continuity of the original bearer. -/
  | numericalBearerContinuity
  /-- A merely qualitative replica duplicates traits without restoring the original injured bearer, failing personal redress. -/
  | qualitativeReplicaFailsRedress
  /-- Shared literary/scribal ancestry (latent copy mixture) strictly discounts the joint likelihood ratio of agreeing witnesses. -/
  | latentCopyReducesJointLR
  /-- Genuinely independent witness streams multiply their likelihood ratios cleanly. -/
  | independentWitnessProduct
  /-- Behavioral and functional proxies leave AI or unresponsive-patient phenomenal moral standing open and underdetermined. -/
  | openUnderdeterminedStanding
  /-- Behavioral-sufficiency grading is formally refuted by behaviorally identical twins with divergent internal standing. -/
  | behavioralSufficiencyRefutedByTwins
  -- Missing Forecast, Profile Consistency, Philological Admissibility, and Neutral State
  /-- Required quantitative forecast or calibration input was not supplied by the active profile. -/
  | forecastMissing
  /-- Active readings do not commit to a decisive side on this axis; neutral state preserved without default bias. -/
  | undetermined
  /-- Gate failure: the profile activates mutually contradictory readings on the same axis. -/
  | inconsistentProfile
  /-- Stage 1 philology gate failure: the profile includes a reading ruled out (or unreviewed) by original-language philology. -/
  | philologicallyRuledOutProfile
  deriving DecidableEq, Repr, Inhabited

/-- Canonical PascalCase string identifier emitted for each `VerdictStatus` in
compiled JSON and Markdown reports. -/
def VerdictStatus.code : VerdictStatus → String
  | .sourceKeepsPledge => "SourceKeepsPledge"
  | .localAgentKeepsPledge => "LocalAgentKeepsPledge"
  | .selectionWithoutPledgePerformance => "SelectionWithoutPledgePerformance"
  | .mortalMarginPreserved => "MortalMarginPreserved"
  | .resolutionOffsetsCost => "ResolutionOffsetsCost"
  | .resolvedHistoryPenaltyPersists => "ResolvedHistoryPenaltyPersists"
  | .invalidLikelihoodRatio => "InvalidLikelihoodRatio"
  | .creatorFavored => "CreatorFavored"
  | .tied => "Tied"
  | .commissionedAgentFavored => "CommissionedAgentFavored"
  | .invalidEvidenceFactor => "InvalidEvidenceFactor"
  | .singleDisclosureTwoOutcome => "SingleDisclosureTwoOutcome"
  | .singleDisclosureThreeOutcome => "SingleDisclosureThreeOutcome"
  | .almostSureReconciliation => "AlmostSureReconciliation"
  | .voluntaryConditionalCessationPossible => "VoluntaryConditionalCessationPossible"
  | .voluntaryCessationWithHardeningRisk => "VoluntaryCessationWithHardeningRisk"
  | .involuntaryCessationVulnerability => "InvoluntaryCessationVulnerability"
  | .hardeningBreaksOpenFuture => "HardeningBreaksOpenFuture"
  | .endlessDeliberationPossible => "EndlessDeliberationPossible"
  | .noStrictResistanceCap => "NoStrictResistanceCap"
  | .undefinedResistanceCap => "UndefinedResistanceCap"
  | .symbolicReserveInterval => "SymbolicReserveInterval"
  | .boundedAboveZeroByReserve => "BoundedAboveZeroByReserve"
  | .selectivePreventionCollapsesTowardZero => "SelectivePreventionCollapsesTowardZero"
  | .noStrictSelectiveDecay => "NoStrictSelectiveDecay"
  | .invalidReserveWeight => "InvalidReserveWeight"
  | .invalidSelectiveCap => "InvalidSelectiveCap"
  | .staticComplianceExposesCountermodels => "StaticComplianceExposesCountermodels"
  | .strengthenedSuiteSatisfied => "StrengthenedSuiteSatisfied"
  | .aggregateMaximumCanLeaveBearerUnrepaired => "AggregateMaximumCanLeaveBearerUnrepaired"
  | .bearerFloorPreservesRedress => "BearerFloorPreservesRedress"
  | .crossLayerConstraintActive => "CrossLayerConstraintActive"
  | .channelSupported => "ChannelSupported"
  | .channelNeutral => "ChannelNeutral"
  | .channelAdverse => "ChannelAdverse"
  | .wellFoundedSelfExistentGround => "WellFoundedSelfExistentGround"
  | .bruteOrInfiniteRegressOpen => "BruteOrInfiniteRegressOpen"
  | .creativeFreedomL0 => "CreativeFreedomL0"
  | .globalModalCollapseL4 => "GlobalModalCollapseL4"
  | .numericalBearerContinuity => "NumericalBearerContinuity"
  | .qualitativeReplicaFailsRedress => "QualitativeReplicaFailsRedress"
  | .latentCopyReducesJointLR => "LatentCopyReducesJointLR"
  | .independentWitnessProduct => "IndependentWitnessProduct"
  | .openUnderdeterminedStanding => "OpenUnderdeterminedStanding"
  | .behavioralSufficiencyRefutedByTwins => "BehavioralSufficiencyRefutedByTwins"
  | .forecastMissing => "ForecastMissing"
  | .undetermined => "Undetermined"
  | .inconsistentProfile => "InconsistentProfile"
  | .philologicallyRuledOutProfile => "PhilologicallyRuledOutProfile"

/-- Outcome produced by the executable `LogicEngine` for a single named axis
under a given `InterpretationProfile`. When a branch fails domain validation,
lacks a required forecast, or encounters an invalid profile, `witnessTheorem`
is strictly `none` so unmet preconditions are never paired with a theorem. -/
structure ComputedVerdict where
  /-- Name of the evaluated axis (e.g., `"Hinge1_PersonalFidelity"`, `"Safeguarding"`). -/
  axis : String
  /-- Typed `VerdictStatus` computed for this axis under the profile's parameters. -/
  status : VerdictStatus
  /-- Exact rational or symbolic numeric summary (ratios, bits, bounds, or `"n/a"`). -/
  numericSummary : String
  /-- Plain-language explanation of why this status follows from the active profile inputs. -/
  explanation : String
  /-- Compiled Lean theorem witnessing this branch, or `none` for error/missing/undetermined states. -/
  witnessTheorem : Option Lean.Name
  /-- Epistemic provenance track classifying the kind of justification behind this verdict. -/
  provenance : ClaimProvenance := .sharedMathematics
  deriving DecidableEq, Repr, Inhabited

/-- Complete evaluation bundle for one named worldview or interpretive reading profile. -/
structure ProfileEvaluation where
  /-- Stable machine-readable identifier of the evaluated profile. -/
  profileId : String
  /-- Human-readable label describing the worldview or reading bundle. -/
  profileLabel : String
  /-- Expanded list of active reading IDs (declared readings plus bridge-projected premises). -/
  activeReadings : List String
  /-- `true` iff every textual/historical reading in `activeReadings` passes the Stage 1 philology gate. -/
  isPhilologicallyAdmissible : Bool
  /-- `true` iff `activeReadings` contains no mutually contradictory premise commitments on any axis. -/
  isReadingConsistent : Bool
  /-- Axis-by-axis list of `ComputedVerdict` outputs produced by `LogicEngine`. -/
  verdicts : List ComputedVerdict
  deriving DecidableEq, Repr, Inhabited

/-- Sensitivity analysis row documenting what changes when a single parameter or
reading is perturbed away from a baseline profile. Separating `affectedAxes`
(qualitative `VerdictStatus` flips) from `changedNumericAxes` (pure numerical
shifts where the qualitative status holds steady) reveals which conclusions are
robust and which sit near a decision boundary. -/
structure SensitivityRow where
  /-- Unique identifier for this single-factor perturbation experiment. -/
  perturbationId : String
  /-- Name of the parameter or reading toggled in this perturbation. -/
  changedParameter : String
  /-- Baseline value of `changedParameter` prior to perturbation. -/
  fromValue : String
  /-- Perturbed value of `changedParameter` tested in this run. -/
  toValue : String
  /-- Axes whose qualitative `VerdictStatus` flipped under the perturbation. -/
  affectedAxes : List String
  /-- Axes whose `numericSummary` changed while their qualitative `VerdictStatus` stayed identical. -/
  changedNumericAxes : List String
  /-- Axes completely unaffected (both status and numeric summary unchanged). -/
  invariantAxes : List String
  /-- Concise narrative takeaway explaining the perturbation's effect. -/
  summary : String
  deriving DecidableEq, Repr, Inhabited

end DDF.Kernel
