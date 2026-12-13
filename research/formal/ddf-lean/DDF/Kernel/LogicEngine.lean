import DDF.Sources
import DDF.Kernel.ConclusionSchema
import DDF.Kernel.PhilologyLattice
import DDF.Kernel.PhilologyChristologyAndGround
import DDF.Kernel.PhilologyFinalityAndSuffering
import DDF.Kernel.PhilologyPersonhoodLawAndWitness
import DDF.Kernel.PhilologySoteriologyAndCovenant
import DDF.Kernel.PhilologyEdenAndWilderness
import DDF.Philology.PhilologyAgencyAndGrace
import DDF.Kernel.PhilologyEcclesiologyCreationAndEthics
import DDF.Kernel.PhilologyHardTextsAndQumran
import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
import DDF.Kernel.ReadingBridge
import DDF.Kernel.EpistemicFoundations
import DDF.Kernel.EmpiricalCalibrationFoundations
import DDF.Kernel.MultiStreamTestimonyAndInformationBridges
import DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma
import DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
import DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure
import DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring
import DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
import DDF.Reality.GroundAndContingency
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Foundations.ModalAndOntology
import DDF.Meta.ModalCollapseMasterTaxonomy
import DDF.Theology.NewCreationResurrectionAndContinuity
import DDF.Reality.MindModelAndArtificialAgency

/-!
# Executable DDF Kernel Logic Engine and Reading-Driven Profile Compiler

This is the central executable decision engine of the formal kernel. Given a
chosen list of reading IDs (mixing primary Scripture, historical, empirical, and
formal premise readings) and optional Stage 1 philology dossiers, this module:

1. **Compiles an `InterpretationProfile` in two deterministic passes
   (`compileProfileFromReadings`):**
   - Rejects any philologically ruled-out raw or projected reading.
   - Enforces the Stage 1 reviewed-and-admissible textual gate
     (`unreviewedTextReadings`) whenever a non-empty dossier list is supplied.
   - Rejects same-passage Hinge 3 conflicts (`hasSamePassageHinge3Conflict`), so
     a profile cannot simultaneously activate two opposing readings of the same
     source text.
   - Runs Pass 1 (`applyIndependentReading`) for independent axis choices, Pass 2
     (`applyRelationalReading`) for relational thresholds, symmetric Hinge 3 MDL
     bit accounting (`computeSymmetricHinge3ExtraBits`), and always-on
     copy-discounted Bayesian aggregation (`aggregateHinge3PrerogativeBF`).
   - Enforces the both-sided anti-free-lunch lock and full reading-to-parameter
     consistency (`profileReadingsConsistent`).
2. **Evaluates 13 non-competitive reality axes into machine-checked `ComputedVerdict` records:**
   - The five philosophical Hinges (`evalHinge1`..`evalHinge5`),
   - Practical governance and ethics (`evalSafeguarding`, `evalAllocation`),
   - Expanded ontological, epistemic, and AI axes (`evalOntologyGround`,
     `evalModalCreation`, `evalPersonalIdentity`, `evalTestimonyDependence`,
     `evalAIStanding`),
   - Cross-layer physical constraints and marked-sign channel (`evalSignsAndCosmology`).
3. **Guarantees strict domain validation and genuine neutrality:**
   - Every likelihood ratio, Bayes factor, probability reserve weight, selective
     cap, and cap denominator is validated before emitting any domain witness
     theorem.
   - `neutralCalibrationBase` starts every qualitative/calibrated axis at
     `.undetermined` (`witnessTheorem = none`), Hinge 3 at `.tied` (odds `1`),
     and Signs and Cosmology at `.forecastMissing` so zero conclusions are
     pre-loaded before readings are supplied.
4. **Builds 7 declarative standard profiles and a 22-perturbation sensitivity
   matrix:**
   - Every standard profile compiles end-to-end from primary readings alone and
     explicitly declares all three contested Hinge 3 limitation sayings
     (`Mark 13:32`, `Matt 24:36`, `John 14:28`). In particular,
     `baselineRestorativeDDF` ships at `~45,229.49 : 1` (raw prerogative BF
     `~361,835.94 : 1` under the monotone copy-star aggregator) with an explicit
     `+3`-bit two-natures coding charge rather than a silent `0`-bit figure.
   - Certified end-to-end by soundness theorems and the full symmetric grid
     theorem (`hinge3_consistent_four_cell_table`).
-/

namespace DDF.Kernel

open DDF.Sources (formatRat)
open DDF.Kernel.PhilologyLattice
open DDF.Kernel.ReadingBridge
open DDF.Kernel.EmpiricalCalibrationFoundations
  (ai_emergent_misalignment_and_sleeper_persistence_bound bodien2024_behavioral_denial_false_negative_floor
   honore1968_synoptic_copy_discount_bound safeguarding_iicsa_ferguson_protection_threshold)
open DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

/-- The engine reads all three empirical registries through the calibration lookup. -/
abbrev lookupEmpiricalBound := lookupHingeEmpiricalBound

/-! ## Input Enums and Profile Schema -/

/-- Hinge 1 input axis: who owns and performs the cross-death pledge to restore
an injured bearer (personal cosmic source vs. local impersonal agent vs.
agentless axiarchic selection)? -/
inductive Hinge1OwnerMode where
  /-- The ultimate personal cosmic source itself owns the pledge and restores
  the injured bearer across death (`.sourceKeepsPledge`). -/
  | personalSource
  /-- A local finite or impersonal agent owns and performs the pledge inside an
  impersonal cosmos, yielding the same observed archive (`.localAgentKeepsPledge`). -/
  | localImpersonalAgent
  /-- An axiarchic value selector singles out a restored continuation with no
  cross-death performing agent who discharges the speaker's pledge
  (`.selectionWithoutPledgePerformance`). -/
  | noCrossDeathRestorer
  /-- No Hinge 1 owner reading has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Hinge 2 input axis: how evidential horror and divine hiddenness are queried
on mortal data vs. an explicit observed-resolution scenario. -/
inductive Hinge2Mode where
  /-- Default mortal-data mode governed by `postmortem_preserves_likelihood_ratio`:
  unobserved post-mortem consolation integrates out and leaves mortal odds
  unchanged (emits `.forecastMissing` at break-even `1`, or `.mortalMarginPreserved`). -/
  | mortalMarginal
  /-- Explicit adverse mortal-cost scenario testing whether a declared mortal
  likelihood ratio `< 1` persists unchanged under unobserved post-mortem repair
  (`.resolvedHistoryPenaltyPersists`). -/
  | adverseMortal
  /-- Explicit observed-resolution query where BOTH cost and resolution are
  observed on the same record, applying `resolution_offsets_cost_iff` to the
  product `hinge2ObservedCostRatio * hinge2ResolutionFactor` (never applicable
  to unobserved post-mortem repair). -/
  | observedResolutionQuery
  /-- No Hinge 2 horror/hiddenness reading has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Hinge 5 input axis: how pre-human deep-time animal suffering is modeled
under lawful-order reserve mixtures vs. zero-reserve selective prevention. -/
inductive Hinge5Mode where
  /-- Primary falsifiable regime: a positive lawful-order reserve weight `w ∈ (0, 1]`
  is paid once across nature/history (`log2(1/w)` bits), preventing geometric
  collapse to zero on deep-time suffering while keeping marked signs testable. -/
  | selectiveDomainLawful
  /-- Global reserve baseline: places a collapse-immune floor `w` everywhere,
  which simultaneously caps positive sighting Bayes factors toward `1` as `w -> 1`. -/
  | globalReserveBaseline
  /-- Pure selective-prevention hypothesis (`w = 0`): with no lawful-order
  reserve and per-episode cap `q < 1`, the likelihood ratio collapses
  geometrically toward `0` as suffering episodes accumulate. -/
  | selectivePreventionZero
  /-- No Hinge 5 animal-pain or reserve reading has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Optional Hinge 3 class-weight sensitivity mode used by `compileProfileFromReadings`
so all four consistent cells of the Hinge 3 decision grid and both corporate
worship extensions compile end-to-end through the exact same profile compiler
without hand-assembled stream products. -/
inductive Hinge3CalibrationMode where
  /-- Default empirical Laplace weights (`soleCosmicCreator = 13`, Hurtado
  narrow `corporateCulticLatreia = 13`, `11Q13` transfer `= 13/2`). -/
  | standard
  /-- Reweights `Col 1`, `John 1`, and `Heb 1` from sole cosmic creator (`13`)
  down to `.instrumentalCreationAgency` (`13/3`, `2/12` mediators) to evaluate
  Cells 3 and 4 of the symmetric grid. -/
  | instrumentalCreation
  /-- Applies `.instrumentalCreation` AND additionally reweights `Rev 5` and
  `Pliny` from narrow cult (`13`) down to Segal-Boyarin broad maximal veneration
  (`13/4`, `3/12` mediators) to test the Cell 4 broad-worship boundary (`~0.94`). -/
  | instrumentalAndBroadCult
  deriving DecidableEq, Repr, Inhabited

/-- Machine-readable code for `Hinge3CalibrationMode`. -/
def Hinge3CalibrationMode.code : Hinge3CalibrationMode → String
  | .standard => "standard"
  | .instrumentalCreation => "instrumental_creation"
  | .instrumentalAndBroadCult => "instrumental_and_broad_cult"

/-- Clause accounting scope mode controlling whether Hinge 3 anti-double-charge
blocking applies globally across a side's contested passages (`.globalClause`,
default) or per specific passage (`.passageSpecific`). -/
inductive Hinge3ClauseAccountingMode where
  /-- Default global side clause: activating any Creator incarnation/two-natures
  clause blocks scoring any contested limitation saying on the Agent side, and
  activating any Agent cultic-exception clause blocks scoring any contested
  corporate-worship witness on the Creator side. -/
  | globalClause
  /-- Passage-specific clause accounting: a passage-scoped clause
  (`scope = .passage src`) blocks double-charging only on that matching passage
  `src`, while global-side clauses (`scope = .globalSide`) still block all
  contested passages on that side. -/
  | passageSpecific
  deriving DecidableEq, Repr, Inhabited

/-- Machine-readable code for `Hinge3ClauseAccountingMode`. -/
def Hinge3ClauseAccountingMode.code : Hinge3ClauseAccountingMode → String
  | .globalClause => "global_clause"
  | .passageSpecific => "passage_specific"

/-- MDL codebook family governing Hinge 3 specification bit lengths.
Exported explicitly on compiled profiles and decision cells so readers can
distinguish flat two-bit clause accounting (`15` vs `12` bits) from scope-
sensitive ordered-hierarchy or named-subset codebooks
(`ScopeSensitiveMDLHinge3` / `AllFiveHingesScopeSensitiveMDLParity`). -/
inductive Hinge3CodeFamily where
  | flatTwoBitSwitch
  | orderedHierarchy
  | namedSubset
  deriving DecidableEq, Repr, Inhabited

/-- Machine-readable code for `Hinge3CodeFamily`. -/
def Hinge3CodeFamily.code : Hinge3CodeFamily → String
  | .flatTwoBitSwitch => "flat_two_bit_switch"
  | .orderedHierarchy => "ordered_hierarchy"
  | .namedSubset => "named_subset"

/-- Hinge 4 seal-assessment policy governing whether a permitted finality seal
must be strictly voluntary (competent, informed, uncoerced) or unrestricted. -/
inductive FinalitySealPolicy where
  /-- Seals are valid only when chosen freely with competence and adequate
  disclosure (`cessation_iff_voluntary_seal`). -/
  | voluntaryOnly
  /-- Seals are allowed without a voluntariness restriction, admitting an
  involuntary cessation countermodel whenever `hinge4PermitsSeal = true`. -/
  | unrestrictedSeals
  /-- No finality seal policy has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Hinge 4 resistance and finality dynamics modeling how creaturely responses
evolve under single adequate disclosure or repeated non-coercive invitations. -/
inductive ResistanceDynamics where
  /-- Neutral equal-footing single-disclosure model with two exhaustive outcomes
  (receive vs. competent final refusal, parameterized by unobservable `r ∈ [0, 1]`). -/
  | singleDisclosureTwoOutcome
  /-- Neutral equal-footing single-disclosure model with three outcomes
  (receive, competent final refusal, or unresolved state). -/
  | singleDisclosureThreeOutcome
  /-- Repeated-invitation model with uniform per-step stay-chance upper cap
  `capNum / capDen` (`capDen > 0` required). When `capNum < capDen` and seals
  are disabled, endless deliberation reaches probability zero (universal
  restoration); when `capNum >= capDen`, unsettled deliberation can have
  probability one. -/
  | uniformCap (capNum capDen : Nat)
  /-- Repeated-invitation cumulative hardening model where declining `threshold`
  times closes future assent even without an explicit seal (modeling ECT /
  irreversible hardening risk). -/
  | hardeningAfter (threshold : Nat)
  /-- Repeated-invitation unbounded autonomy model where oscillating decline and
  deliberation replies sustain endless unresolved deliberation without seals. -/
  | unboundedOscillation
  /-- No finality resistance dynamics has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Domain-validity check on `ResistanceDynamics`: rejects `.undetermined` and
any `.uniformCap` with zero denominator (`capDen = 0`). -/
def ResistanceDynamics.isValid : ResistanceDynamics → Bool
  | .singleDisclosureTwoOutcome => true
  | .singleDisclosureThreeOutcome => true
  | .uniformCap _ den => den != 0
  | .hardeningAfter _ => true
  | .unboundedOscillation => true
  | .undetermined => false

/-- Institutional safeguarding governance tier evaluated by `evalSafeguarding`. -/
inductive SafeguardingMode where
  /-- Only the 12 static checklist checks are enforced, which admits paper-
  compliance countermodels (silent refusal of participation and indefinite
  freezes despite timely reviews). -/
  | staticTwelveOnly
  /-- Full strengthened suite adding responsive participation, restoration of
  cleared privileges, and bounded review deadlines (eliminating the static
  countermodels). -/
  | strengthenedSuite
  /-- No safeguarding mode has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Distributive allocation rule evaluated by `evalAllocation`. -/
inductive AllocationRule where
  /-- Pure anonymous aggregate-welfare maximization, which cannot distinguish
  redressing the injured victim from paying an equal transfer to a bystander. -/
  | aggregateSumOnly
  /-- Non-fungible bearer-floor-preserving allocation (Hall-marriage feasibility),
  requiring the injured bearer's floor to be met before maximizing remaining welfare. -/
  | bearerFloorPreserving
  /-- No allocation rule has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Ontological grounding hypothesis evaluated by `evalOntologyGround`. -/
inductive OntologyGroundMode where
  /-- Well-founded sustenance relation guaranteeing every contingent entity
  traces back to a self-existent ungrounded ground (`contingent_reaches_ground`). -/
  | wellFoundedGround
  /-- Drops well-foundedness, leaving infinite grounding regress or a brute
  unexplained root open (`endless_regress_without_ground`). -/
  | bruteOrRegress
  /-- No ontology grounding mode has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Modal-creation hypothesis evaluated by `evalModalCreation`. -/
inductive ModalCreationMode where
  /-- Creative freedom at Level L0 preserving genuinely distinct accessible
  creations and the empty-creation option (escaping global modal collapse). -/
  | creativeFreedomL0
  /-- Strict global modal collapse at Level L4 where modal accessibility
  collapses to identity, rendering actual creation strictly necessary. -/
  | globalCollapseL4
  /-- No modal creation mode has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Personal identity continuity model evaluated by `evalPersonalIdentity`. -/
inductive IdentityContinuityMode where
  /-- Split-free, fusion-free numerical continuity preserving the unique original
  bearer across death (`Passage.split_prevents_return`). -/
  | numericalContinuity
  /-- Qualitative replica / copy model where compensating a fresh lookalike copy
  fails the victim-delivery condition (`Witness.copy_delivery_condition_iff`). -/
  | qualitativeReplica
  /-- No personal identity continuity mode has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Historical testimony dependence model evaluated by `evalTestimonyDependence`. -/
inductive TestimonyDependenceMode where
  /-- Explicit latent shared-source copying mixture (`c > 0`, calibrated via
  Honore 1968), strictly bounding unanimous witness inflation below naive
  independent multiplication. -/
  | latentCopyMix
  /-- Idealized independent witnesses (`c = 0`), where full multiplicative
  likelihood-ratio compounding holds only when zero shared-source copying occurs. -/
  | independentWitnesses
  /-- No testimony dependence mode has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Moral standing and AI epistemology rule evaluated by `evalAIStanding`. -/
inductive AIStandingMode where
  /-- Open underdetermined standing: identical public input-output transcripts
  cannot settle phenomenal valence or moral standing (supported by `public_twins`
  and Bodien 2024 covert cognitive-motor dissociation). -/
  | openStanding
  /-- Claims external behavioral transcripts alone suffice for moral standing,
  which is directly refuted by public-twin models with opposite inner valence. -/
  | behavioralSufficiency
  /-- No AI standing criterion has been declared (`.undetermined`). -/
  | undetermined
  deriving DecidableEq, Repr, Inhabited

/-- Complete executable state vector compiled from a list of reading IDs and
fed into all 13 kernel evaluators (`profileEvaluators`). Every numeric parameter
is an exact rational or integer with explicit domain validation inside its
corresponding evaluator. -/
structure InterpretationProfile where
  /-- Unique machine identifier for this profile (for example `"baselineRestorativeDDF"`).
  Used in reports, manifests, and uniqueness theorems (`standardProfiles_ids_unique`). -/
  profileId : String
  /-- Human-readable title displayed in scorecards and generated reports. -/
  profileLabel : String
  /-- Expanded, deduplicated list of active primary and projected premise reading
  IDs checked against all profile fields by `profileReadingsConsistent`. -/
  activeReadings : List String
  /-- Hinge 1 owner mode (`personalSource`, `localImpersonalAgent`,
  `noCrossDeathRestorer`, or `undetermined`). Changing this switches `evalHinge1`
  among the three provenance verdicts without altering observed archives. -/
  hinge1Owner : Hinge1OwnerMode
  /-- Hinge 2 evaluation regime (`mortalMarginal`, `adverseMortal`,
  `observedResolutionQuery`, or `undetermined`). Defaults to `.undetermined` in
  `neutralCalibrationBase`; switching to `.observedResolutionQuery` enables
  multiplicative offset evaluation (`hinge2CombinedFactor`). -/
  hinge2Mode : Hinge2Mode := .undetermined
  /-- Explicit flag distinguishing an intentionally supplied neutral mortal
  likelihood ratio (`= 1`) from an unsupplied forecast (so a measured neutral
  `1` is never misreported as `.forecastMissing`). -/
  hinge2MortalForecastSupplied : Bool := false
  /-- Hinge 2 mortal observed-cost likelihood ratio `P(cost | H) / P(cost | R)`.
  Dimensionless rational; valid domain: strictly positive (`> 0`, else
  `.invalidLikelihoodRatio`). Values `< 1` represent an evidential penalty from
  observed horror. -/
  hinge2ObservedCostRatio : Rat
  /-- Hinge 2 sighting likelihood ratio `P(sighting | H) / P(sighting | R)` for
  hiddenness analysis. Dimensionless rational; valid domain: nonnegative (`>= 0`,
  else `.invalidLikelihoodRatio`). `= 1` tags a neutral sighting (neutral miss),
  `> 1` tags a diagnostic sighting (costly miss), `< 1` tags an adverse sighting. -/
  hinge2SightingRatio : Rat
  /-- Hinge 2 observed-resolution step likelihood ratio used ONLY when
  `hinge2Mode = .observedResolutionQuery`. Dimensionless rational; valid domain:
  nonnegative (`>= 0`, else `.invalidLikelihoodRatio`). Crossing
  `hinge2ObservedCostRatio * hinge2ResolutionFactor >= 1` flips the verdict to
  `.resolutionOffsetsCost`. -/
  hinge2ResolutionFactor : Rat
  /-- Hinge 3 signed MDL bit premium `specBits(Creator) - specBits(Agent)` in
  bits (`Int`, unrestricted domain; typical values `0`, `+3`, `-3`). Enters
  posterior odds as `2^(-hinge3ExtraBits)`: `+3` divides odds by `8`, `0` leaves
  odds unchanged, and `-3` multiplies odds by `8`. -/
  hinge3ExtraBits : Int
  /-- Hinge 3 cosmological Bayes factor comparing Creator vs. Commissioned Agent
  (both personal-creator hypotheses). Dimensionless rational; valid domain:
  strictly positive (`> 0`, else `.invalidEvidenceFactor`). Defaults to `1`
  because cosmology is non-discriminating between two Creator-positing hypotheses. -/
  hinge3CosmoBF : Rat
  /-- Hinge 3 miracle/sign Bayes factor comparing Creator vs. Commissioned Agent.
  Dimensionless rational; valid domain: strictly positive (`> 0`, else
  `.invalidEvidenceFactor`). Defaults to `1` because commissioned envoys can
  perform delegated miracles. -/
  hinge3MiracleBF : Rat
  /-- Hinge 3 aggregated prerogative-evidence Bayes factor (`Creator / Agent`)
  compiled from copy-discounted witness streams by `aggregateHinge3PrerogativeBF`.
  Dimensionless rational; valid domain: strictly positive (`> 0`, else
  `.invalidEvidenceFactor`). Changing this scales `hinge3PosteriorOdds` linearly
  and flips `evalHinge3` when posterior odds cross `1`. -/
  hinge3PrerogativeBF : Rat
  /-- Hinge 4 seal assessment policy (`voluntaryOnly`, `unrestrictedSeals`, or
  `undetermined`). Only distinguishes verdicts when `hinge4PermitsSeal = true`
  and repeated-invitation dynamics are active; `.unrestrictedSeals` then triggers
  `.involuntaryCessationVulnerability`. -/
  hinge4SealPolicy : FinalitySealPolicy
  /-- Hinge 4 resistance/finality dynamics (single-disclosure 2/3-outcome,
  `uniformCap num den`, `hardeningAfter limit`, `unboundedOscillation`, or
  `undetermined`). Valid domain: `isValid = true` (zero denominator in
  `uniformCap` emits `.undefinedResistanceCap`). Changing this selects among the
  distinct finality branches in `evalHinge4`. -/
  hinge4Dynamics : ResistanceDynamics
  /-- Hinge 4 boolean flag indicating whether invitations permit a final seal.
  When `false`, cessation is blocked under either seal policy; when `true`,
  voluntary cessation becomes possible under `.voluntaryOnly` and involuntary
  cessation risk opens under `.unrestrictedSeals`. -/
  hinge4PermitsSeal : Bool
  /-- Hinge 5 animal-pain modeling regime (`selectiveDomainLawful`,
  `globalReserveBaseline`, `selectivePreventionZero`, or `undetermined`).
  Switching to `.selectivePreventionZero` with `w = 0` and `q < 1` drives the
  verdict to `.selectivePreventionCollapsesTowardZero`. -/
  hinge5Mode : Hinge5Mode := .undetermined
  /-- Hinge 5 lawful-order mixture reserve weight `w` (dimensionless probability
  in `[0, 1]`; outside `[0, 1]` emits `.invalidReserveWeight`). Any `w ∈ (0, 1]`
  under a reserve mode yields a positive collapse-immune floor `w` while paying
  a real finite penalty of `log2(1/w)` bits when `w < 1`. -/
  hinge5ReserveWeight : Rat
  /-- Hinge 5 per-episode selective-prevention likelihood-ratio cap `q`.
  Dimensionless rational; valid domain: nonnegative (`>= 0`, else
  `.invalidSelectiveCap`). With `w = 0`, `q < 1` causes geometric collapse `q^n -> 0`,
  whereas `q >= 1` yields `.noStrictSelectiveDecay`. -/
  hinge5SelectiveCap : Rat
  /-- Hinge 5 illustrative number of deep-time animal suffering episodes `n : Nat`
  (any natural number). Raising `n` tightens the upper bound `w + (1 - w) * q^n`
  toward `w` when `q < 1` without changing the floor `w`. -/
  hinge5AnimalEpisodes : Nat
  /-- Safeguarding tier evaluated by `evalSafeguarding` (`staticTwelveOnly`,
  `strengthenedSuite`, or `undetermined`). Changing from `.strengthenedSuite` to
  `.staticTwelveOnly` exposes silent-refusal and indefinite-freeze countermodels. -/
  safeguarding : SafeguardingMode
  /-- Allocation rule evaluated by `evalAllocation` (`aggregateSumOnly`,
  `bearerFloorPreserving`, or `undetermined`). Changing from `.bearerFloorPreserving`
  to `.aggregateSumOnly` allows bystander-transfer optima that leave victims unrepaired. -/
  allocation : AllocationRule
  /-- Ontological grounding mode evaluated by `evalOntologyGround`
  (`wellFoundedGround`, `bruteOrRegress`, or `undetermined`). -/
  ontologyGround : OntologyGroundMode := .undetermined
  /-- Modal-creation mode evaluated by `evalModalCreation`
  (`creativeFreedomL0`, `globalCollapseL4`, or `undetermined`). -/
  modalCreation : ModalCreationMode := .undetermined
  /-- Personal identity continuity mode evaluated by `evalPersonalIdentity`
  (`numericalContinuity`, `qualitativeReplica`, or `undetermined`). -/
  identityContinuity : IdentityContinuityMode := .undetermined
  /-- Testimony dependence mode evaluated by `evalTestimonyDependence`
  (`latentCopyMix`, `independentWitnesses`, or `undetermined`). -/
  testimonyDependence : TestimonyDependenceMode := .undetermined
  /-- AI moral standing mode evaluated by `evalAIStanding`
  (`openStanding`, `behavioralSufficiency`, or `undetermined`). -/
  aiStanding : AIStandingMode := .undetermined
  /-- Optional pre-registered scoped cosmological Bayes factor against
  non-theistic rivals (`none` = Layer 0 conservative non-competition, `BF = 1`).
  When `some cbf`, requires `cbf > 0` (else `.invalidEvidenceFactor`). -/
  cosmoForecastBF : Option Rat := none
  /-- Optional pre-registered marked-sign Bayes factor against non-theistic
  rivals (`none` = `.forecastMissing`, never silently defaulting to a tie or
  affirmative evidence). When `some sbf`, requires `sbf >= 0` (else `.invalidEvidenceFactor`). -/
  signChannelBF : Option Rat := none
  /-- Explicit Hinge 3 class-weight calibration mode recorded at compile time so
  numerical provenance attestation and JSON exports can reconstruct the exact
  prerogative Bayes factor from `activeReadings`. -/
  hinge3CalibrationMode : Hinge3CalibrationMode := .standard
  /-- Explicit Hinge 3 clause-accounting scope mode recorded at compile time so
  recompilation attestation reproduces `.globalClause` vs. `.passageSpecific`
  double-charge accounting identically. -/
  hinge3ClauseAccountingMode : Hinge3ClauseAccountingMode := .globalClause
  /-- Explicit Hinge 3 MDL code family governing gross and net bit charges. -/
  hinge3CodeFamily : Hinge3CodeFamily := .flatTwoBitSwitch
  /-- Gross Creator-side MDL specification length in bits (`12` base, `15` with two-natures clause). -/
  hinge3CreatorGrossBits : Nat := 12
  /-- Gross Agent-side MDL specification length in bits (`12` base, `15` with cultic-exception clause). -/
  hinge3AgentGrossBits : Nat := 12
  /-- Fail-closed UNSAT or invalid compilation sentinel marker flag. When `true`,
  `p.isUnsatOrInvalid` returns `true`, `profileDomainsValid` returns `false`,
  `evaluateProfile` emits `.inconsistentProfile`, and all 13 direct single-axis
  evaluators fail closed to `.inconsistentProfile` with `witnessTheorem = none`. -/
  isUnsatOrInvalidFlag : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- True iff every non-Hinge-3 numerical domain constraint on `p` holds
(Hinge 2 cost/sighting/resolution ratios, Hinge 4 resistance cap denominator,
Hinge 5 reserve/cap bounds and `selectivePreventionZero -> w = 0`, and optional
nonnegative cosmology/sign likelihood ratios). -/
def InterpretationProfile.nonHinge3DomainsValid (p : InterpretationProfile) : Bool :=
  decide (0 < p.hinge2ObservedCostRatio) &&
  decide (0 ≤ p.hinge2SightingRatio) &&
  decide (0 ≤ p.hinge2ResolutionFactor) &&
  (p.hinge4Dynamics == .undetermined || p.hinge4Dynamics.isValid) &&
  decide (0 ≤ p.hinge5ReserveWeight ∧ p.hinge5ReserveWeight ≤ 1) &&
  decide (0 ≤ p.hinge5SelectiveCap) &&
  !(p.hinge5Mode == .selectivePreventionZero && p.hinge5ReserveWeight != 0) &&
  (match p.cosmoForecastBF with | none => true | some cbf => decide (0 ≤ cbf)) &&
  (match p.signChannelBF with | none => true | some sbf => decide (0 ≤ sbf))

/-- Effective fail-closed invalidation predicate checked by `evalHinge3` and
exported under the canonical projection `p.isUnsatOrInvalid`: returns `true`
whenever EITHER `p.isUnsatOrInvalidFlag` is set OR any non-Hinge-3 numerical
domain bound is violated (`!p.nonHinge3DomainsValid`). Combined with
`evalHinge3`'s strict positivity checks on `hinge3CosmoBF`, `hinge3MiracleBF`,
and `hinge3PrerogativeBF`, this guarantees `evalHinge3` fails closed with
`witnessTheorem = none` on EVERY domain-invalid profile while preserving exact
definitional reduction on parametric `hinge3PrerogativeBF` sensitivity curves. -/
def InterpretationProfile.isUnsatOrInvalid (p : InterpretationProfile) : Bool :=
  p.isUnsatOrInvalidFlag || !p.nonHinge3DomainsValid

/-- Shared numerical domain validator enforced by compilation, profile
consistency checks, and all 13 direct axis evaluators: rejects the UNSAT
sentinel flag, non-positive Hinge 2 cost ratios, negative Hinge 2 sighting or
resolution factors, non-positive Hinge 3 Bayes factors, invalid Hinge 4
uniform-cap denominators (`0`), out-of-range Hinge 5 reserve/cap inputs,
contradictory `selectivePreventionZero` with `w ≠ 0`, and negative cosmology or
sign channel likelihood ratios. -/
def profileDomainsValid (p : InterpretationProfile) : Bool :=
  !p.isUnsatOrInvalidFlag &&
  decide (0 < p.hinge2ObservedCostRatio) &&
  decide (0 ≤ p.hinge2SightingRatio) &&
  decide (0 ≤ p.hinge2ResolutionFactor) &&
  decide (0 < p.hinge3CosmoBF) &&
  decide (0 < p.hinge3MiracleBF) &&
  decide (0 < p.hinge3PrerogativeBF) &&
  (p.hinge4Dynamics == .undetermined || p.hinge4Dynamics.isValid) &&
  decide (0 ≤ p.hinge5ReserveWeight ∧ p.hinge5ReserveWeight ≤ 1) &&
  decide (0 ≤ p.hinge5SelectiveCap) &&
  !(p.hinge5Mode == .selectivePreventionZero && p.hinge5ReserveWeight != 0) &&
  (match p.cosmoForecastBF with | none => true | some cbf => decide (0 ≤ cbf)) &&
  (match p.signChannelBF with | none => true | some sbf => decide (0 ≤ sbf))

private theorem isUnsatOrInvalidFlag_false_of_profileDomainsValid
    {p : InterpretationProfile} (h : profileDomainsValid p = true) :
    p.isUnsatOrInvalidFlag = false := by
  unfold profileDomainsValid at h
  cases hf : p.isUnsatOrInvalidFlag with
  | false => rfl
  | true => simp [hf] at h

/-! ## Core Arithmetic Helpers and 13 Axis Evaluators -/

/-- Exact rational power `q^n` used to evaluate geometric selective-prevention
decay `q^n` on Hinge 5. -/
def ratPow (q : Rat) (n : Nat) : Rat := q ^ n

/-- Exact rational power of two `2^k` for signed integer bit shifts `k : Int`
(positive `k` multiplies by `2^k`; negative `k` divides by `2^(-k)`). -/
def signedTwoPow (k : Int) : Rat := (2 : Rat) ^ k

/-- Combined observed-resolution Hinge 2 Bayes factor
`hinge2ObservedCostRatio * hinge2ResolutionFactor`, valid only under an explicit
`.observedResolutionQuery` where both cost and resolution are observed. Break-even
is `>= 1`. -/
def hinge2CombinedFactor (p : InterpretationProfile) : Rat :=
  p.hinge2ObservedCostRatio * p.hinge2ResolutionFactor

/-- Exact Creator-vs-Commissioned-Agent posterior odds on Hinge 3:
`hinge3CosmoBF * hinge3MiracleBF * hinge3PrerogativeBF * 2^(-hinge3ExtraBits)`.
`hinge3ExtraBits` equals `specBits(Creator) - specBits(Agent)`, so a `+3`-bit
two-natures clause divides raw evidence by `8`, `0` bits applies parity, and
`-3` bits multiplies raw evidence by `8`. Requires all three evidence factors
strictly positive; `> 1` favors Creator, `= 1` ties, `< 1` favors Agent. -/
def hinge3PosteriorOdds (p : InterpretationProfile) : Rat :=
  p.hinge3CosmoBF * p.hinge3MiracleBF * p.hinge3PrerogativeBF * signedTwoPow (-p.hinge3ExtraBits)

/-- Helper constructing a `ComputedVerdict` and appending any related Lean
theorem names cleanly to the explanation text. -/
private def verdict (axis : String) (status : VerdictStatus)
    (numericSummary explanation : String) (witnessTheorem : Option Lean.Name)
    (related : List Lean.Name := [])
    (provenance : ClaimProvenance := .sharedMathematics) : ComputedVerdict where
  axis := axis
  status := status
  numericSummary := numericSummary
  explanation := match related with
    | [] => explanation
    | refs => explanation ++ " See " ++ String.intercalate ", " (refs.map toString) ++ "."
  witnessTheorem := witnessTheorem
  provenance := provenance

/-- Fail-closed verdict emitted by individual axis evaluators whenever a profile
carries the `isUnsatOrInvalid` sentinel (preventing an UNSAT or rejected
forward-compiled profile from being misread as `.undetermined` or `.tied`). -/
private def unsatOrInvalidVerdict (axis : String)
    (provenance : ClaimProvenance := .sharedMathematics) : ComputedVerdict :=
  verdict axis .inconsistentProfile
    "Profile failed domain validation (including UNSAT forward-compilation sentinel)."
    "Out-of-domain or UNSAT profile rejected fail-closed; domain witness omitted."
    none [] provenance

open DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge in
/-- Evaluate Hinge 1 (Personal Source vs. Local Impersonal Restorer vs.
Agentless Axiarchic Selector): maps `p.hinge1Owner` to its typed provenance
verdict and witness theorem (`fair_menu_axiarchy_vs_personal_fidelity` or
`Agentless.delivery_without_performance`), or `.undetermined` with `none` if
undeclared. -/
def evalHinge1 (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Hinge 1" .axiomOfPurpose
  else
  match p.hinge1Owner with
  | .undetermined =>
    verdict "Hinge 1" .undetermined "No Hinge 1 owner reading active."
      "No personal-source or axiarchic-selector reading has been declared on Hinge 1."
      none [] .axiomOfPurpose
  | .personalSource =>
    verdict "Hinge 1" .sourceKeepsPledge "Pledge and performance belong to the source."
      "The source restores the injured bearer after death. Provenance odds depend on the record, the trace and relative code lengths."
      (some ``Example.FairMenu.fair_menu_axiarchy_vs_personal_fidelity)
      [``Example.selection_before_and_after_death, ``sourceOdds_eq] .axiomOfPurpose
  | .localImpersonalAgent =>
    verdict "Hinge 1" .localAgentKeepsPledge "The local speaker owns the pledge."
      "A local restorer can deliver the same repair and keep the pledge. Both readings yield the same observed archive."
      (some ``Example.FairMenu.fair_menu_axiarchy_vs_personal_fidelity)
      [``archive_never_identifies_source_pledge] .axiomOfPurpose
  | .noCrossDeathRestorer =>
    verdict "Hinge 1" .selectionWithoutPledgePerformance "Restored continuation selected, no performing agent."
      "The selector singles out the restored bearer. Receipt occurs in that continuation while the speaker still owes the pledge."
      (some ``Example.Agentless.delivery_without_performance)
      [``Example.Agentless.selector_alone_maximizes] .axiomOfPurpose

open DDF.Hinges.EvidentialHorrorAndHiddennessHinge in
open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness in
/-- Evaluate Hinge 2 (Evidential Horror and Divine Hiddenness):
- Validates `hinge2ObservedCostRatio > 0`, `hinge2SightingRatio >= 0` (and
  `hinge2ResolutionFactor >= 0` in `.observedResolutionQuery`), returning
  `.invalidLikelihoodRatio` (`witnessTheorem = none`) on any domain violation.
- Classifies the sighting ratio as neutral (`= 1`), diagnostic (`> 1`, costly
  miss), or adverse (`< 1`, favorable miss).
- Under `.mortalMarginal` and `.adverseMortal`, enforces
  `MortalStudy.postmortem_preserves_likelihood_ratio`: unobserved post-mortem
  repair never alters mortal odds (emitting `.forecastMissing` when the mortal
  ratio is still break-even `1`, `.resolvedHistoryPenaltyPersists` when `< 1` in
  adverse mode, or `.mortalMarginPreserved` otherwise).
- Under `.observedResolutionQuery`, applies `resolution_offsets_cost_iff` to
  `hinge2CombinedFactor p`. -/
def evalHinge2 (p : InterpretationProfile) : ComputedVerdict :=
  if p.isUnsatOrInvalidFlag then
    unsatOrInvalidVerdict "Hinge 2" .empiricalMeasurement
  else
  let sightingTag :=
    if p.hinge2SightingRatio = 1 then "neutral sighting (neutral miss)"
    else if 1 < p.hinge2SightingRatio then "diagnostic sighting (costly miss)"
    else "adverse sighting (favorable miss)"
  let sightingNote :=
    if p.hinge2SightingRatio = 1 then "A neutral sighting entails a neutral miss under positive rival support."
    else if 1 < p.hinge2SightingRatio then "A sighting favors the hypothesis, so a supported miss costs it evidence."
    else "A sighting counts against the hypothesis, so a supported miss favors it."
  match p.hinge2Mode with
  | .undetermined =>
    if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 2" .empiricalMeasurement
    else
      verdict "Hinge 2" .undetermined "No Hinge 2 horror/hiddenness reading active."
        "No Hinge 2 mortal-marginal, adverse-mortal, or observed-resolution reading has been declared."
        none [] .empiricalMeasurement
  | .mortalMarginal =>
    if p.hinge2ObservedCostRatio ≤ 0 || p.hinge2SightingRatio < 0 then
      verdict "Hinge 2" .invalidLikelihoodRatio
        s!"mortal cost ratio = {formatRat p.hinge2ObservedCostRatio}, sighting = {formatRat p.hinge2SightingRatio}"
        "Mortal cost ratio must be strictly positive and sighting likelihood ratio must be nonnegative."
        none [] .empiricalMeasurement
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 2" .empiricalMeasurement
    else if !p.hinge2MortalForecastSupplied && p.hinge2ObservedCostRatio = 1 then
      verdict "Hinge 2" .forecastMissing
        s!"mortal ratio = ForecastMissing (unobserved post-mortem repair preserves mortal odds); sighting = {formatRat p.hinge2SightingRatio} [{sightingTag}]"
        ("Adverse evidence channel: unobserved post-mortem restoration leaves mortal likelihood ratios unchanged " ++
         "(postmortem_preserves_likelihood_ratio). Trauma trajectory shares and UK conferencing ROI are retired from scored Hinge 2; " ++
         "no frozen differential mortal belief-demographics forecast is supplied in this profile yet. " ++ sightingNote)
        none [] .empiricalMeasurement
    else
      verdict "Hinge 2" .mortalMarginPreserved
        s!"mortal ratio = {formatRat p.hinge2ObservedCostRatio} (preserved unchanged under unobserved post-mortem repair); sighting = {formatRat p.hinge2SightingRatio} [{sightingTag}]"
        (s!"Adverse evidence channel: the declared mortal cost ratio is {formatRat p.hinge2ObservedCostRatio}. " ++
         "Unobserved post-mortem restoration integrates out to the exact same mortal likelihood ratio; it cannot offset mortal cost on mortal data alone. " ++
         sightingNote)
        (some ``MortalStudy.postmortem_preserves_likelihood_ratio)
          [``DelayInjuryForecast.resolved_history_evidential_penalty,
           ``DetectionForecast.free_miss_iff_worthless_sighting]
        .empiricalMeasurement
  | .adverseMortal =>
    if p.hinge2ObservedCostRatio ≤ 0 || p.hinge2SightingRatio < 0 then
      verdict "Hinge 2" .invalidLikelihoodRatio
        s!"mortal cost ratio = {formatRat p.hinge2ObservedCostRatio}, sighting = {formatRat p.hinge2SightingRatio}"
        "Mortal cost ratio must be strictly positive and sighting likelihood ratio must be nonnegative."
        none [] .empiricalMeasurement
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 2" .empiricalMeasurement
    else if p.hinge2ObservedCostRatio < 1 then
      verdict "Hinge 2" .resolvedHistoryPenaltyPersists
        s!"adverse mortal ratio = {formatRat p.hinge2ObservedCostRatio} < 1 (unobserved post-mortem repair cannot offset mortal cost); sighting = {formatRat p.hinge2SightingRatio} [{sightingTag}]"
        (s!"Adverse evidence channel: declared mortal cost ratio {formatRat p.hinge2ObservedCostRatio} remains strictly below break-even one, " ++
         "and unobserved post-mortem restoration preserves that penalty on mortal data. " ++ sightingNote)
        (some ``MortalStudy.postmortem_preserves_likelihood_ratio)
          [``DelayInjuryForecast.resolved_history_evidential_penalty,
           ``DetectionForecast.free_miss_iff_worthless_sighting]
        .empiricalMeasurement
    else
      verdict "Hinge 2" .mortalMarginPreserved
        s!"mortal ratio = {formatRat p.hinge2ObservedCostRatio} >= 1; sighting = {formatRat p.hinge2SightingRatio} [{sightingTag}]"
        (s!"Declared mortal ratio {formatRat p.hinge2ObservedCostRatio} is preserved unchanged under unobserved post-mortem repair. " ++ sightingNote)
        (some ``MortalStudy.postmortem_preserves_likelihood_ratio)
          [``DetectionForecast.free_miss_iff_worthless_sighting]
        .empiricalMeasurement
  | .observedResolutionQuery =>
    if p.hinge2ObservedCostRatio ≤ 0 || p.hinge2ResolutionFactor < 0 || p.hinge2SightingRatio < 0 then
      verdict "Hinge 2" .invalidLikelihoodRatio
        s!"cost ratio = {formatRat p.hinge2ObservedCostRatio}, observed resolution = {formatRat p.hinge2ResolutionFactor}, sighting = {formatRat p.hinge2SightingRatio}"
        "Observed cost ratio must be strictly positive, and both observed resolution and sighting likelihood ratios must be nonnegative."
        none [] .empiricalMeasurement
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 2" .empiricalMeasurement
    else
      let combined := hinge2CombinedFactor p
      let numbers :=
        s!"[Observed-Resolution Query] {formatRat p.hinge2ObservedCostRatio} × {formatRat p.hinge2ResolutionFactor} = {formatRat combined}, " ++
        s!"sighting ratio = {formatRat p.hinge2SightingRatio} [{sightingTag}]"
      if 1 ≤ combined then
        let resolution :=
          if combined = 1 then "Observed resolution exactly offsets the observed cost."
          else "Observed resolution strictly more than offsets the observed cost."
        verdict "Hinge 2" .resolutionOffsetsCost numbers
          (s!"Observed-resolution query only (not applicable to unobserved post-mortem repair): cost ratio = {formatRat p.hinge2ObservedCostRatio}. " ++
           resolution ++ " " ++ sightingNote)
          (some ``resolution_offsets_cost_iff)
            [``DetectionForecast.free_miss_iff_worthless_sighting,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.sightingBF_le_of_miss_floor]
          .empiricalMeasurement
      else
        verdict "Hinge 2" .resolvedHistoryPenaltyPersists numbers
          (s!"Observed-resolution query: cost ratio = {formatRat p.hinge2ObservedCostRatio}. The joint observation remains below break-even one. " ++
           sightingNote)
          (some ``resolution_offsets_cost_iff)
            [``DelayInjuryForecast.resolved_history_evidential_penalty,
             ``DetectionForecast.free_miss_iff_worthless_sighting,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.sightingBF_le_of_miss_floor]
          .empiricalMeasurement

open DDF.Hinges.CreatorVsCommissionedAgentHinge in
/-- Evaluate Hinge 3 (Uncreated Creator vs. Commissioned Agent on historical
texts): validates all three Bayes factors strictly positive, computes
`hinge3PosteriorOdds p`, and returns `.creatorFavored` (`> 1`), `.tied` (`= 1`),
or `.commissionedAgentFavored` (`< 1`) with an explicit scope note reminding
readers that both compared hypotheses posit a personal creator (non-theistic
rivals are tested separately on the Signs and Cosmology axis). -/
def evalHinge3 (p : InterpretationProfile) : ComputedVerdict :=
  if p.isUnsatOrInvalid then
    unsatOrInvalidVerdict "Hinge 3" .historicalTestimony
  else if p.hinge3CosmoBF ≤ 0 || p.hinge3MiracleBF ≤ 0 || p.hinge3PrerogativeBF ≤ 0 then
    verdict "Hinge 3" .invalidEvidenceFactor
      s!"factors = ({formatRat p.hinge3CosmoBF}, {formatRat p.hinge3MiracleBF}, {formatRat p.hinge3PrerogativeBF}), d = {p.hinge3ExtraBits}"
      "This inquiry requires three strictly positive likelihood ratios."
      none [] .historicalTestimony
  else
    let odds := hinge3PosteriorOdds p
    let numbers :=
      s!"Creator/agent odds = {formatRat p.hinge3CosmoBF} × {formatRat p.hinge3MiracleBF}" ++
      s!" × {formatRat p.hinge3PrerogativeBF} × 2^({-p.hinge3ExtraBits}) = {formatRat odds}"
    let scopeNote := " These odds compare two hypotheses that both posit a personal creator on historical texts (not naturalism; cosmology and sign channels are evaluated separately on the Signs and Cosmology axis)."
    if 1 < odds then
      verdict "Hinge 3" .creatorFavored numbers
        ("The combined evidence factor exceeds the relative coding threshold, putting the Creator ahead." ++ scopeNote)
        (some ``signed_discriminating_evidence) [``signedOdds_eq] .historicalTestimony
    else if odds = 1 then
      verdict "Hinge 3" .tied numbers
        ("The combined evidence factor exactly balances the relative coding threshold." ++ scopeNote)
        (some ``signed_tie_iff) [``signedOdds_eq] .historicalTestimony
    else
      verdict "Hinge 3" .commissionedAgentFavored numbers
        ("The commissioned agent has the larger posterior weight." ++ scopeNote)
        (some ``signed_agent_leads_iff) [``signedOdds_eq] .historicalTestimony

/-- Compact display tag for `ResistanceDynamics` used in verdicts and sensitivity rows. -/
private def ResistanceDynamics.setting : ResistanceDynamics → String
  | .singleDisclosureTwoOutcome => "singleDisclosureTwoOutcome"
  | .singleDisclosureThreeOutcome => "singleDisclosureThreeOutcome"
  | .uniformCap num den => s!"uniformCap {num}/{den} (illustrative)"
  | .hardeningAfter limit => s!"hardeningAfter {limit} (illustrative)"
  | .unboundedOscillation => "unboundedOscillation"
  | .undetermined => "undetermined"

/-- Plain-English consequence sentence appended to seal-permitted Hinge 4 verdicts. -/
private def ResistanceDynamics.consequence : ResistanceDynamics → String
  | .singleDisclosureTwoOutcome =>
    "Neutral single-disclosure candidate (two exhaustive outcomes: receive vs. competent final refusal, parameterized by unobservable r in [0, 1])."
  | .singleDisclosureThreeOutcome =>
    "Neutral single-disclosure candidate (three outcomes: receive, competent final refusal, or unresolved state)."
  | .uniformCap num den =>
    if den = 0 then "A cap requires a positive denominator."
    else if num < den then "Under repeated invitations, a uniform cap strictly below one drives endless deliberation to probability zero (exact boundary, assuming ∀ t, 0 < stayChance μ life t: summability of 1 - stayChance)."
    else "The supplied cap at or above one allows resistance with probability one."
  | .hardeningAfter limit => s!"Illustrative hardening after {limit} declines can close future assent without a seal (Lally habit days retired from scored Hinge 4)."
  | .unboundedOscillation => "Oscillating replies can sustain endless deliberation."
  | .undetermined => "No finality resistance dynamics declared."

/-- Compact display tag for `FinalitySealPolicy` used in verdicts and sensitivity rows. -/
private def FinalitySealPolicy.setting : FinalitySealPolicy → String
  | .voluntaryOnly => "voluntaryOnly"
  | .unrestrictedSeals => "unrestrictedSeals"
  | .undetermined => "undetermined"

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge in
/-- Evaluate Hinge 4 (Free Refusal vs. Restorative Grace / Open Finality):
- Handles neutral single-disclosure 2-outcome and 3-outcome independence
  boundaries first (`single_disclosure_universal_requires_extra_premise`).
- Rejects zero-denominator caps (`.undefinedResistanceCap`).
- When `hinge4PermitsSeal = false`, cessation is impossible under either policy,
  separating almost-sure reconciliation (`uniformCap` with `num < den`), uncapped
  deliberation (`num >= den`), cumulative hardening (`hardeningAfter`), and
  endless deliberation (`unboundedOscillation`).
- When `hinge4PermitsSeal = true`, distinguishes `.unrestrictedSeals`
  (`.involuntaryCessationVulnerability`) from `.voluntaryOnly`
  (`.voluntaryConditionalCessationPossible` or `.voluntaryCessationWithHardeningRisk`). -/
def evalHinge4 (p : InterpretationProfile) : ComputedVerdict :=
  if p.isUnsatOrInvalidFlag then
    unsatOrInvalidVerdict "Hinge 4" .promissoryConstraint
  else
  let numbers := s!"policy = {p.hinge4SealPolicy.setting}, permits seal = {p.hinge4PermitsSeal}, dynamics = {p.hinge4Dynamics.setting}"
  match p.hinge4Dynamics with
  | .undetermined =>
    if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 4" .promissoryConstraint
    else
      verdict "Hinge 4" .undetermined numbers
        "No Hinge 4 finality dynamics reading has been declared." none [] .promissoryConstraint
  | .singleDisclosureTwoOutcome =>
    if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 4" .promissoryConstraint
    else
      verdict "Hinge 4" .singleDisclosureTwoOutcome numbers
        ("Independence boundary (neutral equal footing): single adequate disclosure with two exhaustive outcomes (receive vs. competent final refusal, " ++
         "parameterized by unobservable refusal probability r in [0, 1]). Universal reception holds iff r = 0; finite mortal records cannot identify r.")
        (some ``single_disclosure_universal_requires_extra_premise)
        [``same_prefix_opposite_tail_twins] .promissoryConstraint
  | .singleDisclosureThreeOutcome =>
    if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 4" .promissoryConstraint
    else
      verdict "Hinge 4" .singleDisclosureThreeOutcome numbers
        ("Independence boundary (neutral equal footing): single adequate disclosure with three outcomes (receive, competent final refusal, or unresolved state). " ++
         "Universal reception requires both refusalProb = 0 and unresolvedProb = 0; finite mortal records cannot identify post-mortem transition masses.")
        (some ``single_disclosure_universal_requires_extra_premise)
        [``same_prefix_opposite_tail_twins] .promissoryConstraint
  | dyn =>
    if !dyn.isValid then
      verdict "Hinge 4" .undefinedResistanceCap numbers
        "A cap requires a positive denominator." none [] .promissoryConstraint
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 4" .promissoryConstraint
    else if !p.hinge4PermitsSeal then
      -- When every invitation disables seals, cessation is impossible under either assessment policy.
      match dyn with
      | .uniformCap num den =>
        if num < den then
          verdict "Hinge 4" .almostSureReconciliation numbers
            ("Independence boundary (illustrative repeated-invitation cap; Sampson-Laub offending share retired from scored Hinge 4): " ++
             "invitations disable seals and the strict cap drives endless deliberation to zero, yielding reconciliation with probability one. " ++
             "Exact criterion: assuming ∀ t, 0 < stayChance μ life t, positive endless deliberation iff sum (1 - stayChance) converges; any finite mortal prefix admits opposite tails.")
            (some ``almost_sure_reconciliation_without_seal)
            [``ceased_iff_free_seal, ``endless_deliberation_pos_iff_summable_hazard, ``same_prefix_opposite_tail_twins]
            .promissoryConstraint
        else
          verdict "Hinge 4" .noStrictResistanceCap numbers
            "Invitations disable seals, ruling out cessation. At or above one, the cap allows a process that remains unsettled with probability one."
            (some ``uncapped_deliberation_can_be_certain) [``ceased_iff_free_seal] .promissoryConstraint
      | .hardeningAfter limit =>
        verdict "Hinge 4" .hardeningBreaksOpenFuture numbers
          s!"Invitations disable seals, ruling out cessation. Illustrative hardening after {limit} declines can still close future assent without a seal (Lally habit median retired from scored Hinge 4)."
          (some ``hardening_breaks_binding_iff_seal) [``same_prefix_opposite_tail_twins] .promissoryConstraint
      | .unboundedOscillation =>
        verdict "Hinge 4" .endlessDeliberationPossible numbers
          "Invitations disable seals, ruling out cessation. Oscillating replies can sustain endless deliberation."
          (some ``oscillating_countermodel) [``same_prefix_opposite_tail_twins] .promissoryConstraint
      | _ =>
        verdict "Hinge 4" .undetermined numbers
          "No Hinge 4 finality dynamics reading has been declared." none [] .promissoryConstraint
    else
      -- Seals are permitted on invitations: seal policy now distinguishes voluntary vs involuntary risk.
      match p.hinge4SealPolicy with
      | .undetermined =>
        verdict "Hinge 4" .undetermined numbers
          "Seals are permitted, but no voluntary vs unrestricted seal assessment policy has been declared." none [] .promissoryConstraint
      | .unrestrictedSeals =>
        verdict "Hinge 4" .involuntaryCessationVulnerability numbers
          ("Seals are permitted and unrestricted, admitting an involuntary cessation countermodel. " ++ dyn.consequence)
          (some ``core_admits_involuntary_cessation) [] .promissoryConstraint
      | .voluntaryOnly =>
        match dyn with
        | .hardeningAfter limit =>
          verdict "Hinge 4" .voluntaryCessationWithHardeningRisk numbers
            s!"Voluntary cessation is possible when freely sealed with competence and information. Illustrative hardening after {limit} declines can also close future assent without a seal."
            (some ``hardening_breaks_binding_iff_seal) [``cessation_iff_voluntary_seal] .promissoryConstraint
        | _ =>
          verdict "Hinge 4" .voluntaryConditionalCessationPossible numbers
            ("A permitted seal can lead to cessation when freely chosen with competence and information. " ++ dyn.consequence)
            (some ``cessation_iff_voluntary_seal) [``same_prefix_opposite_tail_twins] .promissoryConstraint

-- Exact O(1) cached registry readouts used in the active safeguarding, synoptic
-- copying, and AI/CMD verdict strings (Crook 2014 retired from scored Hinge 5).
-- Proved identically equal to live `DDF.Sources` registry lookups by
-- `logicEngine_cached_bounds_eq_live` and `logicEngine_all_13_empirical_bounds_resolve`.
private def leIicsaNoAct : Rat := 47 / 100
private def leAuDelay : Rat := 239 / 10
private def leFergMax : Rat := 89 / 1000
private def leHonoreMt : Rat := 3760 / 8630
private def leHonoreLk : Rat := 2891 / 8630
private def leHonoreJohnHi : Rat := 15 / 100
private def leBodienCmd : Rat := 60 / 241
private def leCogitateChall : Rat := 2 / 2
private def leBetleyMisalign : Rat := 20 / 100
private def leFarquharAUROC : Rat := 790 / 1000

open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness in
/-- Evaluate Hinge 5 (Pre-Human Deep-Time Animal Suffering and Lawful-Order
Reserve): validates `w ∈ [0, 1]` and `q >= 0`, computes the illustrative bound
`[w, w + (1 - w) * q^n]`, and distinguishes:
- Positive reserve (`0 < w` in a reserve mode): emits `.symbolicReserveInterval`
  (avoids collapse to zero while honestly noting the finite `log2(1/w)`-bit cost),
- Zero reserve (`w = 0`, `q < 1`): emits `.selectivePreventionCollapsesTowardZero`
  (`selective_prevention_tends_to_zero`),
- Zero reserve (`w = 0`, `q >= 1`): emits `.noStrictSelectiveDecay`. -/
def evalHinge5 (p : InterpretationProfile) : ComputedVerdict :=
  if p.isUnsatOrInvalidFlag then
    unsatOrInvalidVerdict "Hinge 5" .axiomOfPurpose
  else
  match p.hinge5Mode with
  | .undetermined =>
    if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 5" .axiomOfPurpose
    else
      verdict "Hinge 5" .undetermined "No Hinge 5 animal-pain or reserve reading active."
        "No Hinge 5 lawful-order reserve or selective-prevention reading has been declared."
        none [] .axiomOfPurpose
  | mode =>
    let w := p.hinge5ReserveWeight
    let q := p.hinge5SelectiveCap
    let n := p.hinge5AnimalEpisodes
    if w < 0 || 1 < w then
      verdict "Hinge 5" .invalidReserveWeight
        s!"reserve w = {formatRat w}, cap q = {formatRat q}, episodes n = {n}"
        "A reserve mixture weight must lie in [0, 1]." none [] .axiomOfPurpose
    else if mode == .selectivePreventionZero && w != 0 then
      verdict "Hinge 5" .invalidReserveWeight
        s!"inconsistent Hinge 5 inputs: mode = selectivePreventionZero requires reserve w = 0, got w = {formatRat w} (q = {formatRat q}, n = {n})"
        "Inconsistent Hinge 5 parameters: selectivePreventionZero requires reserve weight w = 0. Set w = 0 for selective prevention, or choose selectiveDomainLawful / globalReserveBaseline for a positive reserve floor w > 0; domain witness omitted."
        none [] .axiomOfPurpose
    else if q < 0 then
      verdict "Hinge 5" .invalidSelectiveCap
        s!"reserve w = {formatRat w}, cap q = {formatRat q}, episodes n = {n}"
        "A selective likelihood-ratio cap must be nonnegative." none [] .axiomOfPurpose
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Hinge 5" .axiomOfPurpose
    else
      let selectiveDecay := ratPow q n
      let upperBound := w + (1 - w) * selectiveDecay
      let regimeTag :=
        match mode with
        | .selectiveDomainLawful => "Selective-Domain Lawful Order (primary, falsifiable on signs; w paid once across nature/history)"
        | .globalReserveBaseline => "Global Reserve Baseline (collapse-immune floor w everywhere; caps sighting BFs as w -> 1)"
        | .selectivePreventionZero => "Selective Prevention (w = 0)"
        | .undetermined => "undetermined"
      let numbers :=
        s!"BF = w + (1-w)*r in [w, w + (1-w)*q^n]; illustrative instance (w={formatRat w}, q={formatRat q}, n={n}) -> [{formatRat w}, {formatRat upperBound}] (q^n={formatRat selectiveDecay}) [{regimeTag}]"
      if 0 < w && mode != .selectivePreventionZero then
        verdict "Hinge 5" .symbolicReserveInterval numbers
          ("Adverse resistant-reality channel: positive lawful-order weight w in (0, 1] avoids collapse to zero on deep-time animal suffering, " ++
           "but w < 1 still imposes a real finite penalty (log2(1/w) bits) rather than positive clearance. " ++
           "Squid sensitization (21/80), Silurian predation (3/5), and 55 fossil pupae are retired from scored Hinge 5; parameters shown are illustrative only.")
          (some ``PainPanel.reserve_blocks_collapse)
            [``reserved_weight_floor,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.reserve_exp_squeeze_and_detectability_tradeoff,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.reserve_refutes_divergent_cap,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.reserve_to_one_pushes_sightingBF_to_one]
          .axiomOfPurpose
      else if q < 1 then
        verdict "Hinge 5" .selectivePreventionCollapsesTowardZero numbers
          "Adverse resistant-reality channel: with reserve weight w = 0 and selective cap q < 1, the selective likelihood ratio tends to zero as episodes accumulate."
          (some ``PainPanel.selective_prevention_tends_to_zero)
            [``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.divergent_sum_collapses_to_zero,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.positive_floor_iff_summable_interventions,
             ``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.harmonic_rare_interventions_collapse_to_zero]
          .axiomOfPurpose
      else
        verdict "Hinge 5" .noStrictSelectiveDecay numbers
          "With reserve equal to zero and a cap at or above one, there is no shrinking geometric upper bound."
          (some ``PainPanel.selective_prevention_bound) [] .axiomOfPurpose

/-- Evaluate the cross-layer physical constraints and marked-sign channel.
When `signChannelBF = none`, emits `.forecastMissing` on the marked-sign side
while noting that verified physical constraints (quantum channel contraction,
monogamy, entropy export, and regime validity ceilings) actively restrict
admissible higher-layer models. Accepts `0` as a valid finite likelihood ratio
(zero candidate support vs. positive comparison support -> `.channelAdverse`)
and uses channel-neutral statuses (`.channelSupported`, `.channelNeutral`,
`.channelAdverse`) instead of reusing Hinge 3 Creator/Agent labels. -/
def evalSignsAndCosmology (p : InterpretationProfile) : ComputedVerdict :=
  if p.isUnsatOrInvalidFlag then
    unsatOrInvalidVerdict "Signs and Cosmology" .crossLayerConstraint
  else
  let classify (r : Rat) : VerdictStatus :=
    if 1 < r then .channelSupported
    else if r = 1 then .channelNeutral
    else .channelAdverse
  match p.cosmoForecastBF, p.signChannelBF with
  | none, none =>
    if !profileDomainsValid p then
      unsatOrInvalidVerdict "Signs and Cosmology" .crossLayerConstraint
    else
      verdict "Signs and Cosmology" .forecastMissing
        "physical constraints active (channel contraction, monogamy, entropy export, regime ceilings); marked signs = ForecastMissing"
        ("Verified physical and quantum-information laws actively constrain admissible higher-layer models across the stack, " ++
         "while no frozen marked-sign or scoped cosmological predictive likelihood ratio is supplied in this profile yet.")
        none [] .crossLayerConstraint
  | some cbf, none =>
    if cbf < 0 then
      verdict "Signs and Cosmology" .invalidEvidenceFactor
        s!"cosmoLR = {formatRat cbf}, signLR = ForecastMissing"
        "Declared cosmological likelihood ratio must be nonnegative (0 allowed for zero-support refutation)."
        none [] .empiricalMeasurement
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Signs and Cosmology" .crossLayerConstraint
    else
      verdict "Signs and Cosmology" .forecastMissing
        s!"scoped cosmoLR = {formatRat cbf} ({(classify cbf).code}), marked signs = ForecastMissing"
        "A scoped cosmological likelihood ratio is supplied alongside active physical constraints, while the marked-sign channel remains ForecastMissing until frozen forecasts are supplied."
        none [] .empiricalMeasurement
  | none, some sbf =>
    if sbf < 0 then
      verdict "Signs and Cosmology" .invalidEvidenceFactor
        s!"cosmoLR = unmeasured, signLR = {formatRat sbf}"
        "Declared marked-sign likelihood ratio must be nonnegative (0 allowed for zero-support refutation)."
        none [] .historicalTestimony
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Signs and Cosmology" .crossLayerConstraint
    else
      verdict "Signs and Cosmology" (classify sbf)
        s!"physical constraints active, declared signLR = {formatRat sbf}"
        "Declared risk-bearing marked-sign likelihood ratio evaluated alongside active physical constraints."
        none [] .historicalTestimony
  | some cbf, some sbf =>
    if cbf < 0 || sbf < 0 then
      verdict "Signs and Cosmology" .invalidEvidenceFactor
        s!"cosmoLR = {formatRat cbf}, signLR = {formatRat sbf}"
        "Both declared cosmological and marked-sign likelihood ratios must be nonnegative."
        none [] .historicalTestimony
    else if !profileDomainsValid p then
      unsatOrInvalidVerdict "Signs and Cosmology" .crossLayerConstraint
    else
      let prod := cbf * sbf
      verdict "Signs and Cosmology" (classify prod)
        s!"scoped cosmoLR × signLR = {formatRat cbf} × {formatRat sbf} = {formatRat prod}"
        "Combined declared scoped cosmological and marked-sign likelihood ratios (assuming explicit joint independence)."
        none [] .historicalTestimony

open DDF.Meta.SafeguardingFormalVerificationSuite in
/-- Evaluate institutional Safeguarding against live IICSA, Australian Royal
Commission delay, and Ferguson 2016 false-report empirical anchors: distinguishes
`.staticTwelveOnly` (exposing silent-refusal and indefinite-freeze paper-
compliance countermodels) from `.strengthenedSuite` (`reference_satisfies_strengthened`). -/
def evalSafeguarding (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Safeguarding"
  else
  let iicsaNoAct := leIicsaNoAct
  let auDelay := leAuDelay
  let fergMax := leFergMax
  let protectOdds := (1 - fergMax) / fergMax
  let empTag :=
    s!"IICSA inaction={formatRat iicsaNoAct}, AU delay={formatRat auDelay}yr, " ++
    s!"Ferguson upper 95%CI={formatRat fergMax} (non-false/false odds={formatRat protectOdds} > 10)"
  match p.safeguarding with
  | .undetermined =>
    verdict "Safeguarding" .undetermined
      s!"undetermined ({empTag})"
      "No safeguarding tier reading has been declared."
      none
  | .staticTwelveOnly =>
    verdict "Safeguarding" .staticComplianceExposesCountermodels
      s!"12 static checks ({empTag})"
      ("A desk can pass every check while ignoring requested contact and withholding cleared privileges. " ++
       "Even timely reviews can leave a restriction in force indefinitely.")
      (some ``silentRefusal_countermodel)
        [``timely_reviews_can_still_freeze,
         ``DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.silentRefusal_paper_compliance_vacuum,
         ``DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.timely_reviews_indefinite_freeze_vacuum]
  | .strengthenedSuite =>
    verdict "Safeguarding" .strengthenedSuiteSatisfied
      s!"12 static checks plus participation, restoration and bounded review ({empTag})"
      ("The reference protocol responds to participation choices, grants cleared privileges, " ++
       "and lifts restrictions by any specified positive deadline.")
      (some ``reference_satisfies_strengthened)
        [``safeguarding_iicsa_ferguson_protection_threshold,
         ``DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.paper_compliance_vacuum_and_bellman_due_process_synthesis,
         ``DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.iicsa_ferguson_bellman_86x_dominance]

open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary in
/-- Evaluate distributive Allocation: separates anonymous `.aggregateSumOnly`
(where paying a bystander achieves the same total welfare while leaving the
injured bearer unrepaired) from `.bearerFloorPreserving` (Hall-marriage
non-fungible recipient matching). -/
def evalAllocation (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Allocation"
  else
  match p.allocation with
  | .undetermined =>
    verdict "Allocation" .undetermined "No allocation rule reading active."
      "No bearer-floor or aggregate-sum allocation reading has been declared."
      none
  | .aggregateSumOnly =>
    verdict "Allocation" .aggregateMaximumCanLeaveBearerUnrepaired "Both unit transfers gain one in total."
      "A transfer to the bystander maximizes total welfare in the swap example. The anonymous total cannot identify who received redress."
      (some ``bystander_is_unrepaired_maximum)
        [``total_cannot_recognize_redress,
         ``DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.combined_repair_feasible_iff_hall_sum]
  | .bearerFloorPreserving =>
    verdict "Allocation" .bearerFloorPreservesRedress "The injured bearer's floor is one unit above baseline."
      ("The floor selects the redressing transfer. On a funded finite menu, welfare can be maximized " ++
       "among allocations that match every demand to a distinct eligible unit.")
      (some ``constrained_swap_iff_redress)
        [``feasible_iff_hall,
         ``constrained_welfare_attained,
         ``DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.typed_moral_repair_split_and_hall_deficiency,
         ``DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.single_authorization_defect_refutes_validRelease_under_feasible_stock,
         ``DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.external_stock_does_not_waive_victim_claim]

open DDF.Reality.GroundAndContingency in
/-- Evaluate Ontology Ground: distinguishes well-founded sustenance reaching a
self-existent ground (`contingent_reaches_ground`) from dropping well-foundedness
(`endless_regress_without_ground`). -/
def evalOntologyGround (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Ontology Ground"
  else
  match p.ontologyGround with
  | .undetermined =>
    verdict "Ontology Ground" .undetermined "No ontology grounding reading active."
      "No well-founded ground or brute-regress reading has been declared."
      none
  | .wellFoundedGround =>
    verdict "Ontology Ground" .wellFoundedSelfExistentGround "Well-founded sustenance reaches a self-existent ground."
      "Under well-founded grounding adequacy, every contingent entity traces along a sustaining path to an ungrounded ground."
      (some ``contingent_reaches_ground)
  | .bruteOrRegress =>
    verdict "Ontology Ground" .bruteOrInfiniteRegressOpen "Infinite regress or brute root remains open."
      "Dropping well-foundedness admits an adequate infinite grounding regress with no self-existent root."
      (some ``endless_regress_without_ground)

open DDF.Meta.ModalCollapseMasterTaxonomy DDF.Foundations.ModalAndOntology in
/-- Evaluate Modal Creation: distinguishes Level L0 creative freedom across
distinct accessible worlds (`implication_iff`) from Level L4 global modal
collapse (`KripkeFrame.collapse_iff`). -/
def evalModalCreation (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Modal Creation"
  else
  match p.modalCreation with
  | .undetermined =>
    verdict "Modal Creation" .undetermined "No modal creation reading active."
      "No creative-freedom L0 or modal-collapse L4 reading has been declared."
      none
  | .creativeFreedomL0 =>
    verdict "Modal Creation" .creativeFreedomL0 "Full creative freedom L0 (distinct accessible creations and empty option)."
      "Escaping modal collapse L4 preserves genuinely contingent creative alternatives across accessible worlds."
      (some ``implication_iff)
  | .globalCollapseL4 =>
    verdict "Modal Creation" .globalModalCollapseL4 "Global modal collapse L4 (accessibility collapses into equality)."
      "Global collapse characterizes accessibility along equality, fixing actual creation necessarily."
      (some ``KripkeFrame.collapse_iff)

open DDF.Theology.NewCreationResurrectionAndContinuity in
/-- Evaluate Personal Identity Continuity: distinguishes split-free numerical
bearer return (`Passage.split_prevents_return` and recycled-matter Hall escapes)
from qualitative replication (`Witness.copy_delivery_condition_iff`), which fails
to pay redress to the original victim. -/
def evalPersonalIdentity (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Personal Identity"
  else
  match p.identityContinuity with
  | .undetermined =>
    verdict "Personal Identity" .undetermined "No personal identity continuity reading active."
      "No numerical-continuity or qualitative-replica reading has been declared."
      none
  | .numericalContinuity =>
    verdict "Personal Identity" .numericalBearerContinuity "Split-free, fusion-free numerical bearer matching."
      "Warranted return across death preserves the unique original bearer and rejects split or merged successors."
      (some ``Passage.split_prevents_return)
        [``DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma.embodied_gap_matter_coupled_escape_classification,
         ``DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma.hall_obstruction_forces_nonmaterial_escape]
  | .qualitativeReplica =>
    verdict "Personal Identity" .qualitativeReplicaFailsRedress "Qualitative replica fails the victim-delivery condition."
      "Delivering compensation to a fresh qualitative copy leaves the original victim's redress unpaid."
      (some ``Witness.copy_delivery_condition_iff)
        [``DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma.embodied_gap_trilemma_impossibility]

open DDF.Kernel.EpistemicFoundations in
/-- Evaluate Testimony Dependence against Honore 1968's Synoptic verbatim copy
rates (`cMt = 3760/8630`, `cLk = 2891/8630`, `John <= 15/100`): demonstrates
how shared-source copying strictly bounds unanimous witness inflation below the
naive independent-witness product (`copied_joint_lr_strictly_below_independent`). -/
def evalTestimonyDependence (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "Testimony Dependence"
  else
  let cMt := leHonoreMt
  let cLk := leHonoreLk
  let johnHi := leHonoreJohnHi
  let sampleLR := copiedJointLR cMt (4 / 5) (1 / 5)
  match p.testimonyDependence with
  | .undetermined =>
    verdict "Testimony Dependence" .undetermined
      s!"undetermined (Honore 1968 cMt={formatRat cMt}, cLk={formatRat cLk}, John<={formatRat johnHi})"
      "No testimony-dependence mode reading has been declared."
      none
  | .latentCopyMix =>
    verdict "Testimony Dependence" .latentCopyReducesJointLR
      s!"Honore 1968 verbatim cMt={formatRat cMt}, cLk={formatRat cLk}, John<={formatRat johnHi}; at (p=4/5,q=1/5) discounted 2-report LR={formatRat sampleLR} < 16"
      "Shared source copying bounds unanimous witness inflation below the naive independent-witness product."
      (some ``copied_joint_lr_strictly_below_independent)
        [``honore1968_synoptic_copy_discount_bound,
         ``DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.zero_personal_error_maximizes_correlation_to_one,
         ``DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.common_shock_anchoring_and_correlation_backfire,
         ``DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.dual_operator_fear_separation]
  | .independentWitnesses =>
    verdict "Testimony Dependence" .independentWitnessProduct
      s!"Independent-witness product applies only at c = 0 (at p=4/5, q=1/5 gives 16 vs Honore-discounted {formatRat sampleLR})."
      "Full multiplicative witness strength holds only when latent shared-source copying probability is zero."
      (some ``copied_joint_lr_strictly_below_independent)
        [``honore1968_synoptic_copy_discount_bound,
         ``DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.unanchored_zero_shock_recovers_independence,
         ``DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.single_anchored_reviewer_breaches_shock_floor]

open DDF.Reality.MindModelAndArtificialAgency in
/-- Evaluate AI Standing against live empirical bounds (Bodien 2024 covert CMD
`60/241`, COGITATE 2025 adversarial collaboration `2/2`, Betley 2026 emergent
misalignment `20/100`, Farquhar 2024 semantic-entropy AUROC `790/1000`):
contrasts `.openStanding` (`public_twins`) with `.behavioralSufficiency`
(refuted by twin models with matching public traces and opposite inner valence). -/
def evalAIStanding (p : InterpretationProfile) : ComputedVerdict :=
  if !profileDomainsValid p then
    unsatOrInvalidVerdict "AI Standing"
  else
  let cmdRate := leBodienCmd
  let cogChall := leCogitateChall
  let betleyRate := leBetleyMisalign
  let farSE := leFarquharAUROC
  let empTag :=
    s!"Bodien CMD={formatRat cmdRate}, Cogitate challenged={formatRat cogChall}, " ++
    s!"Betley misalign={formatRat betleyRate}, Farquhar AUROC={formatRat farSE}"
  match p.aiStanding with
  | .undetermined =>
    verdict "AI Standing" .undetermined
      s!"undetermined ({empTag})"
      "No AI standing criterion reading has been declared."
      none
  | .openStanding =>
    verdict "AI Standing" .openUnderdeterminedStanding
      s!"Public performance twins underdetermine standing ({empTag})."
      "Identical observable input-output transcripts leave experiential valence and moral standing underdetermined."
      (some ``public_twins) [``bodien2024_behavioral_denial_false_negative_floor, ``ai_emergent_misalignment_and_sleeper_persistence_bound]
  | .behavioralSufficiency =>
    verdict "AI Standing" .behavioralSufficiencyRefutedByTwins
      s!"Behavioral sufficiency refuted by twins and covert CMD ({empTag})."
      "Equating external behavioral transcripts with standing is refuted by models with matching traces and opposite valence."
      (some ``public_twins) [``bodien2024_behavioral_denial_false_negative_floor]

/-- Canonical ordered list of all 13 non-competitive profile evaluators run by
`evaluateProfile` and perturbed by `profileSensitivityMatrix` (5 open Hinges,
Safeguarding, Allocation, Ontology Ground, Modal Creation, Personal Identity,
Testimony Dependence, AI Standing, and Signs and Cosmology). -/
private def profileEvaluators : List (InterpretationProfile → ComputedVerdict) :=
  [evalHinge1, evalHinge2, evalHinge3, evalHinge4, evalHinge5,
   evalSafeguarding, evalAllocation,
   evalOntologyGround, evalModalCreation, evalPersonalIdentity,
   evalTestimonyDependence, evalAIStanding, evalSignsAndCosmology]

/-! ## Quantitative Copy-Discounted Hinge 3 Evidence Aggregation

Combines weighted Hinge 3 prerogative-evidence readings (`isWeightedHinge3Projection`)
without letting copied Synoptic parallels, repeated sayings from a single author,
or cross-stream vocabulary sharing masquerade as fully independent witnesses.
The aggregation pipeline has three explicit layers:
1. **Within a parallel Synoptic pericope** (for example `Mark 13:32` and
   `Matt 24:36`): combined via `.sharedPericopeStar` using Honore 1968's
   triple-tradition verbatim share (`376/863`).
2. **Across distinct passages inside one stream** (`synoptic`, `johannine`,
   `pauline`, `hebrews_catholic`, `revelation`, `ot`, `second_temple`,
   `patristic`): combined via `.singleVoiceCommonShock` using that stream's
   measured SBLGNT content-bigram overlap rate (`hinge3StreamCopyRate`).
3. **Across distinct streams**: combined once via `aggregateHinge3PrerogativeBF`
   using `defaultCrossStreamCommonSourceRate` (measured SBLGNT 4-gram excess
   over the Hellenistic Greek control).
-/

/-- Statistical dependence mechanism used to combine multiple same-direction
evidence factors inside a pericope or textual stream. -/
inductive StreamDependenceModel where
  /-- Zero shared copying (`c = 0`): factors multiply directly (`factors.prod`),
  used for genuinely independent external witnesses (for example Pliny or the
  hostile Alexamenos graffito). -/
  | independent
  /-- Single-author / single-tradition direct LR-level monotone copy-star
  mixture (`singleAuthorJointLR`, delegating to `empiricalJointLR`): roots a
  same-side star at the strongest witness `w_max` and discounts each remaining
  witness `w` by the linear LR-level mixture `(1 - c) * w + c * 1` (for two
  equal witnesses `[w, w]`, `c * w + (1 - c) * w^2`). Prevents a single
  prolific author from compounding arbitrarily high odds. Distinct from the
  generative shared-voice marginal probability ratio `sharedVoiceMarginalLR`
  (compared in `Hinge3EmpiricalAndMDLCalibration.copyStar_vs_sharedVoiceMarginal_crossover`). -/
  | singleVoiceCommonShock
  /-- Rooted star-graph copying model (`copiedJointLR` / `starThreeLR` /
  `rootedStarLR`) for parallel Synoptic accounts copying one shared pericope
  (for example Matthew copying Mark's Olivet hour saying). -/
  | sharedPericopeStar
  deriving DecidableEq, Repr

/-- Map a stream label to its intra-stream dependence model. For `"synoptic"`,
this applies across distinct passages AFTER parallel accounts of the same
pericope have been collapsed under `.sharedPericopeStar`. -/
def hinge3StreamModel : String → StreamDependenceModel
  | "synoptic" | "johannine" | "pauline" | "hebrews_catholic" | "catholic_epistles"
  | "revelation" | "ot" | "second_temple" | "patristic" => .singleVoiceCommonShock
  | _ => .independent

/-- Look up the measured intra-stream copy rate `c` for a textual stream
(content-bigram overlap across distinct passages; `"synoptic_parallel"` uses the
verbatim share `376/863` for parallel accounts of the same pericope). -/
def hinge3StreamCopyRate : String → Rat := empiricalIntraStreamCopyRate

/-- Canonical symmetric `p + q = 1` unit-scale conversion from a positive
likelihood ratio `lr = p / q` to an effective Creator affirmation rate
`p = lr / (1 + lr)`. Fixing `p + q = 1` selects one explicit, reciprocal-
symmetric convention (`lr <-> 1/lr` swaps `p <-> q`) from the one-parameter
family `(p, p / lr)` sharing the same single-witness ratio `lr`; note that
smaller baseline affirmation rates `(α * p, α * q)` with `0 < α < 1` experience
strictly stronger copy discounting under `copiedJointLR` at the same copying
rate `c > 0`. -/
private def effProbP (lr : Rat) : Rat := lr / (1 + lr)

/-- Companion unit-scale effective Agent affirmation rate `q = 1 / (1 + lr)`
satisfying `effProbP lr + effProbQ lr = 1` and `effProbP lr / effProbQ lr = lr`. -/
private def effProbQ (lr : Rat) : Rat := 1 / (1 + lr)

/-- Marginal likelihood-ratio contribution of one dependent spoke attached to a
copied pericope root at copying probability `c`: reduces to `1` as `c -> 1`
(pure verbatim copy adds zero new evidence) and recovers `lr` as `c -> 0`. -/
private def starBranchFactor (c lr : Rat) : Rat :=
  let p := effProbP lr
  let q := effProbQ lr
  (c + (1 - c) * p) / (c + (1 - c) * q)

/-- Extract the canonical extremal root (maximum for Creator factors `> 1`,
minimum for Agent factors `< 1`) and the remaining factors in O(n), ensuring
exact permutation invariance and reciprocal symmetry under `lr <-> 1/lr`. -/
private def extractExtremum (pickMax : Bool) : List Rat → Option (Rat × List Rat)
  | [] => none
  | x :: xs =>
    match extractExtremum pickMax xs with
    | none => some (x, [])
    | some (best, rest) =>
      let takeX := if pickMax then decide (best ≤ x) else decide (x ≤ best)
      if takeX then some (x, best :: rest) else some (best, x :: rest)

open DDF.Foundations.FrechetCouplingAndCommonShock

/-- Direct LR-level monotone copy-star mixture for distinct passages from one
voice or stream at copy-discount parameter `c`: delegates directly to the
axiomatically verified `Hinge3EmpiricalAndMDLCalibration.empiricalJointLR`
(exact order-invariant LR-level copy-star rooted at the strongest witness with
neutral-witness invariance, strict monotonicity on corroborating evidence,
literal falsification respect, and Creator/Agent reciprocal symmetry; distinct
from the generative shared-voice marginal probability ratio
`sharedVoiceMarginalLR`). -/
def singleAuthorJointLR (c : Rat) (ws : List Rat) : Rat :=
  empiricalJointLR c ws

/-- Exact permutation invariance of `singleAuthorJointLR`. -/
theorem singleAuthorJointLR_perm (c : Rat) {ws ws' : List Rat} (h : ws.Perm ws') :
    singleAuthorJointLR c ws = singleAuthorJointLR c ws' :=
  empiricalJointLR_perm c h

/-- Exact neutral-witness invariance of `singleAuthorJointLR`. -/
theorem singleAuthorJointLR_neutral_invariance (c : Rat) (ws : List Rat) :
    singleAuthorJointLR c (1 :: ws) = singleAuthorJointLR c ws :=
  empiricalJointLR_neutral_invariance c ws

/-- Monotonicity of `singleAuthorJointLR` on supporting evidence (`w ≥ 1`, positive `ws`). -/
theorem singleAuthorJointLR_monotone_support {c w : Rat} {ws : List Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 1 ≤ w) (hPos : ∀ x ∈ ws, 0 < x) :
    singleAuthorJointLR c ws ≤ singleAuthorJointLR c (w :: ws) :=
  empiricalJointLR_monotone_support hc0 hc1 hw hPos

/-- Strict monotonicity of `singleAuthorJointLR` when `0 ≤ c < 1`, `1 < w`,
and all entries of `ws` are positive. -/
theorem singleAuthorJointLR_strictMono_support {c w : Rat} {ws : List Rat}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 1 < w) (hPos : ∀ x ∈ ws, 0 < x) :
    singleAuthorJointLR c ws < singleAuthorJointLR c (w :: ws) :=
  empiricalJointLR_strictMono_support hc0 hc1 hw hPos

/-- Closed-form power reduction for `singleAuthorJointLR` when all `n > 0`
readings carry the same supporting factor `w > 1`. -/
theorem singleAuthorJointLR_replicate {c w : Rat} {n : Nat} (hw : 1 < w) (hn : 0 < n) :
    singleAuthorJointLR c (List.replicate n w) = w * ((1 - c) * w + c) ^ (n - 1) :=
  empiricalJointLR_replicate hw hn

/-- Copy-star sandwich on identical supporting witnesses (`w > 1`, `0 ≤ c ≤ 1`):
always bounded below by the single witness `w` (pure copy `c = 1`) and above
by the independent product `w ^ n` (`c = 0`). -/
theorem singleAuthorJointLR_copy_star_sandwich {c w : Rat} {n : Nat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 1 < w) (hn : 0 < n) :
    w ≤ singleAuthorJointLR c (List.replicate n w) ∧
    singleAuthorJointLR c (List.replicate n w) ≤ w ^ n := by
  rw [singleAuthorJointLR_replicate hw hn]
  have hBaseLo : (1 : Rat) ≤ (1 - c) * w + c := by nlinarith
  have hBaseHi : (1 - c) * w + c ≤ w := by nlinarith
  have hPowLo : (1 : Rat) ≤ ((1 - c) * w + c) ^ (n - 1) := one_le_pow₀ hBaseLo
  have hPowHi : ((1 - c) * w + c) ^ (n - 1) ≤ w ^ (n - 1) :=
    pow_le_pow_left₀ (by linarith) hBaseHi (n - 1)
  refine ⟨by nlinarith, ?_⟩
  have hExp : w * w ^ (n - 1) = w ^ n := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ']
  calc
    w * ((1 - c) * w + c) ^ (n - 1) ≤ w * w ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hPowHi (by linarith)
    _ = w ^ n := hExp

/-- Combine parallel pericope accounts with unequal weights by rooting the star
at the extremal reading and discounting every remaining parallel via `starBranchFactor`. -/
private def rootedStarLR (c : Rat) (creatorSide : Bool) (factors : List Rat) : Rat :=
  match extractExtremum creatorSide factors with
  | none => 1
  | some (root, rest) => rest.foldl (fun acc f => acc * starBranchFactor c f) root

/-- Combine same-direction factors under the specified dependence mechanism at
copy rate `c`. Singletons always contribute their exact original factor;
Agent-side (`creatorSide = false`) `.singleVoiceCommonShock` applies reciprocal
inversion so Creator and Agent discounting remain exactly symmetric. -/
def discountedSameDirectionWithModel (model : StreamDependenceModel) (c : Rat)
    (creatorSide : Bool) (factors : List Rat) : Rat :=
  match factors with
  | [] => 1
  | [lr] => lr
  | _ =>
    match model with
    | .independent => factors.prod
    | .singleVoiceCommonShock =>
      if creatorSide then singleAuthorJointLR c factors
      else 1 / singleAuthorJointLR c (factors.map (1 / ·))
    | .sharedPericopeStar =>
      match factors with
      | [a, b] =>
        if a = b then EpistemicFoundations.copiedJointLR c (effProbP a) (effProbQ a)
        else rootedStarLR c creatorSide factors
      | [a, b, d] =>
        if a = b ∧ b = d then
          MultiStreamTestimonyAndInformationBridges.starThreeLR c c (effProbP a) (effProbQ a)
        else rootedStarLR c creatorSide factors
      | _ => rootedStarLR c creatorSide factors

/-- Convenience wrapper applying `.singleVoiceCommonShock` for one direction. -/
def discountedSameDirectionLR (c : Rat) (creatorSide : Bool) (factors : List Rat) : Rat :=
  discountedSameDirectionWithModel .singleVoiceCommonShock c creatorSide factors

/-- Combine Creator (`> 1`) and Agent (`0 < f < 1`) evidence separately under
the same dependence mechanism, then multiply their directional factors so
opposing readings partially offset rather than corrupting same-side discounting.
Neutral readings (`= 1`) contribute `1`. Enforces strict positivity at the
aggregation boundary: if any input factor is non-positive (`f <= 0`), returns
`0` instead of silently dropping invalid factors. -/
def discountedStreamWithModel (model : StreamDependenceModel) (c : Rat) (factors : List Rat) : Rat :=
  if factors.any (fun f => decide (f ≤ 0)) then 0
  else
    let creatorFs := factors.filter fun f => decide (1 < f)
    let agentFs := factors.filter fun f => decide (0 < f ∧ f < 1)
    discountedSameDirectionWithModel model c true creatorFs *
      discountedSameDirectionWithModel model c false agentFs

/-- Checked bidirectional stream aggregator rejecting any non-positive input
factor (`f <= 0`) or out-of-range copy rate (`c < 0` or `c > 1`) with an
explicit `.error` diagnostic. -/
def discountedStreamWithModelChecked (model : StreamDependenceModel) (c : Rat)
    (factors : List Rat) : Except String Rat :=
  if c < 0 || 1 < c then
    .error s!"Copy-dependence rate c = {formatRat c} must lie in [0, 1]."
  else if factors.any (fun f => decide (f ≤ 0)) then
    .error "All Hinge 3 copy-discounted evidence factors must be strictly positive (> 0)."
  else
    .ok (discountedStreamWithModel model c factors)

/-- Copy-discounted bidirectional stream aggregation under `.singleVoiceCommonShock`. -/
def discountedStreamLR (c : Rat) (factors : List Rat) : Rat :=
  discountedStreamWithModel .singleVoiceCommonShock c factors

/-- Sanity check confirming exact order invariance and Creator/Agent reciprocal
symmetry (`5` vs. `1/5`) on unequal weights `[2, 3]` under monotone copy-star. -/
example :
    discountedStreamLR (1 / 3) [2, 3] = 5 ∧
    discountedStreamLR (1 / 3) [3, 2] = 5 ∧
    discountedStreamLR (1 / 3) [1 / 2, 1 / 3] = 1 / 5 ∧
    discountedStreamLR (1 / 3) [1 / 3, 1 / 2] = 1 / 5 := by
  decide +kernel

/-- True when a projection targets one of the two weighted Hinge 3 prerogative
evidence outcomes (`PREROGATIVE_CLEARS_PENALTY` or `COMMISSIONED_AGENT_SUFFICES`). -/
def isHinge3EvidenceTarget (tgt : String) : Bool :=
  tgt == "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" ||
  tgt == "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"

/-- True when a projection targets one of the two Hinge 3 MDL clause bit-charge
outcomes (`INCARNATION_PENALTY_BITS` for Creator's two-natures clause, or
`CREATOR_SHORTER_BITS` for Agent's cultic-exception clause). -/
def isHinge3ClauseTarget (tgt : String) : Bool :=
  tgt == "R.PREM.H3.INCARNATION_PENALTY_BITS" ||
  tgt == "R.PREM.H3.CREATOR_SHORTER_BITS"

/-- True when a `ReadingBridge` entry supplies weighted quantitative Bayesian
evidence (`.supports`) on Hinge 3 rather than a hard entailment or constraint. -/
def isWeightedHinge3Projection (pr : PrimaryReadingProjection) : Bool :=
  pr.strength == .supports && isHinge3EvidenceTarget pr.targetPremiseReadingId

/-- True when a `ReadingBridge` entry interprets a primary passage on Hinge 3
(either weighted prerogative/subordination evidence or an MDL clause reading),
used to reject activating two conflicting readings of the same source passage. -/
def isHinge3PassageProjection (pr : PrimaryReadingProjection) : Bool :=
  pr.strength == .supports &&
  (isHinge3EvidenceTarget pr.targetPremiseReadingId || isHinge3ClauseTarget pr.targetPremiseReadingId)

/-- Hypothesis side charged by an explicit Hinge 3 MDL clause. -/
inductive Hinge3ClauseSide where
  | creator
  | agent
  deriving DecidableEq, Repr, Inhabited

/-- Passage scope of an explicit Hinge 3 MDL clause (`globalSide` for formal
premises or global historical objections, or `passage sourceId` for passage-
level kenotic/cultic-exception readings). -/
inductive Hinge3ClauseScope where
  | globalSide
  | passage (sourceId : String)
  deriving DecidableEq, Repr, Inhabited

/-- One normalized Hinge 3 MDL clause declaration carrying its originating
reading ID, side, scope, and gross bit charge. -/
structure Hinge3ClauseEntry where
  readingId : String
  side : Hinge3ClauseSide
  scope : Hinge3ClauseScope
  grossBits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Contested limitation/subordination readings scored as unmitigated Agent-side
likelihood penalties against the Creator (`Mark 13:32`, `Matt 24:36`,
`Matt 28:18`, `John 14:28`). Activating ANY of these while a Creator
two-natures MDL clause is active double-charges the Creator. -/
def creatorContestedLimitationAgentReadings : List String :=
  [ "R.SYN.MARK.13.32.AGENT"
  , "R.SYN.MATT.24.36.AGENT"
  , "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE"
  , "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"
  ]

/-- Contested early corporate-worship witnesses scored as unmitigated Creator-side
likelihood penalties against the Commissioned Agent. Activating ANY of these
while an Agent cultic-exception MDL clause is active double-charges the Agent. -/
def agentContestedWorshipCreatorReadings : List String :=
  [ "R.ER.REV5.JOINT_COSMIC_WORSHIP"
  , "R.HIS.PLINY.DIVINE_WORSHIP"
  , "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"
  , "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"
  , "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"
  , "R.HISC.POLYCARP.WORSHIP_BOUNDARY"
  ]

/-- Fast O(bucket) lookup resolving a `readingId` back to its underlying primary
`sourceId` via `DDF.Sources.readingBucket`, used by `normalizeHinge3ClausesWithProjs`
(`.passageSpecific` mode) and `samePassageConflictOn` to resolve source passages. -/
private def readingSourceIdFast (rid : String) : Option String :=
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

/-- Unified Hinge 3 MDL clause-accounting record produced BEFORE scoring from
primary readings, formal premises (`R.PREM.H3.*`), and supplied calibration and
clause-accounting modes. -/
structure Hinge3NormalizedAccounting where
  codeFamily : Hinge3CodeFamily := .flatTwoBitSwitch
  calibrationMode : Hinge3CalibrationMode := .standard
  clauseAccountingMode : Hinge3ClauseAccountingMode := .globalClause
  clauses : List Hinge3ClauseEntry
  creatorClauseActive : Bool
  agentClauseActive : Bool
  creatorGrossBits : Nat
  agentGrossBits : Nat
  netExtraBits : Int
  hasExplicitNeutralBitsPremise : Bool
  creatorDoubleChargedPassages : List String
  agentDoubleChargedPassages : List String
  hasNeutralBitsConflict : Bool
  hasDoubleCharge : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Fast kernel-safe ASCII byte prefix check avoiding Lean 4.36 `String.startsWith`
kernel reduction overhead on `String.Slice` iterators. -/
private def hasAsciiPrefix (s p : String) : Bool :=
  let rec go : List UInt8 → List UInt8 → Bool
    | _, [] => true
    | [], _ :: _ => false
    | a :: as, b :: bs => Nat.beq a.toNat b.toNat && go as bs
  go s.toByteArray.data.toList p.toByteArray.data.toList

/-- Kernel-fast wrapper over `ReadingBridge.projectEntries` that short-circuits
raw formal premises (`R.PREM.*`) via byte-prefix matching before invoking
`projectEntries` (avoiding `String.startsWith` kernel reduction on `R.PREM.*`). -/
private def projectEntriesFast (rid : String) : List PrimaryReadingProjection :=
  if hasAsciiPrefix rid "R.PREM." then []
  else projectEntries rid

/-- Order-preserving string list deduplication. -/
private def dedupStrings (xs : List String) : List String :=
  xs.foldl (init := []) fun acc x => if acc.contains x then acc else acc ++ [x]

/-- Derive the passage-level `Hinge3ClauseScope` directly from the authoritative
reading registry (`readingSourceIdFast`), failing closed to `.globalSide` if a
reading ever lacks a registered `sourceId` (preventing hardcoded `sourceId`
typos from bypassing `.passageSpecific` anti-double-charging). -/
private def passageScopeOfReading (rid : String) : Hinge3ClauseScope :=
  match readingSourceIdFast rid with
  | some sid => .passage sid
  | none => .globalSide

/-- Normalize one reading ID (either a direct formal premise `R.PREM.H3.*` or a
primary `.supports` clause projection) into its explicit `Hinge3ClauseEntry`
record(s) with side, passage scope, and gross bit charge. Passage-level clause
scopes are always derived directly from `readingSourceIdFast` via
`passageScopeOfReading`. -/
def clauseEntriesOfReading (rid : String) : List Hinge3ClauseEntry :=
  match rid with
  | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
    [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
  | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
    [{ readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }]
  | "R.SYN.MARK.13.32.KENOSIS"
  | "R.SYN.MATT.24.36.KENOSIS"
  | "R.JA.JOHN14.ECONOMIC_SUBORDINATION" =>
    [{ readingId := rid, side := .creator, scope := passageScopeOfReading rid, grossBits := 3 }]
  | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
  | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
    [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
  | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
  | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
  | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
  | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
  | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
  | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
    [{ readingId := rid, side := .agent, scope := passageScopeOfReading rid, grossBits := 3 }]
  | _ =>
    (projectEntries rid).filterMap fun pr =>
      if pr.strength == .supports && pr.targetPremiseReadingId == "R.PREM.H3.INCARNATION_PENALTY_BITS" then
        some { readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }
      else if pr.strength == .supports && pr.targetPremiseReadingId == "R.PREM.H3.CREATOR_SHORTER_BITS" then
        some { readingId := rid, side := .agent, scope := .globalSide, grossBits := 3 }
      else
        none

/-- Fast projection-aware helper equivalent to `clauseEntriesOfReading` using
already-fetched `allProjs` so non-clause readings never re-scan `projectEntries`. -/
private def clauseEntriesFromUniqueAndProjs (uniqueRids : List String)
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
      [{ readingId := rid, side := .creator, scope := passageScopeOfReading rid, grossBits := 3 }]
    | "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
    | "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" =>
      [{ readingId := rid, side := .creator, scope := .globalSide, grossBits := 3 }]
    | "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
    | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
    | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
    | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
    | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
    | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" =>
      [{ readingId := rid, side := .agent, scope := passageScopeOfReading rid, grossBits := 3 }]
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

/-- Map a primary source ID to its canonical Synoptic pericope key so parallel
accounts of the same saying (`Mark 13:32` `"SRC.NT.SYN.MARK.13.32"` and
`Matt 24:36` `"SRC.NT.SYN.MATT.24.36"`) share `"synoptic:olivet_hour_saying"`,
matching `synopticPericopeKey` across Mark 2, Mark 14, and Matt 28. Any other
source ID returns itself unchanged. -/
def synopticSourcePericopeKey (sourceId : String) : String :=
  match sourceId with
  | "SRC.NT.SYN.MARK.13.32" | "SRC.NT.SYN.MATT.24.36"
  | "SRC.NT.MARK.13.32" | "SRC.NT.MATT.24.36" =>
    "synoptic:olivet_hour_saying"
  | "SRC.NT.MARK.2.5-12" => "synoptic:mark2_paralytic"
  | "SRC.NT.MARK.14.61-64" => "synoptic:mark14_sanhedrin"
  | "SRC.NT.MATT.28.18-20" => "synoptic:matt28_commission"
  | _ => sourceId

/-- Fast unified Hinge 3 clause normalizer reusing already-fetched `allProjs`.
Supports both `.globalClause` (default global side-level anti-double-charge)
and `.passageSpecific` (pericope-scoped anti-double-charge matching parallel
Synoptic accounts via `synopticSourcePericopeKey`, allowing mixed contested
sayings across distinct pericopes while blocking same-pericope, same-passage,
and global-side double charges). -/
private def normalizeHinge3ClausesWithProjs (uniqueRids : List String)
    (allProjs : List PrimaryReadingProjection)
    (mode : Hinge3CalibrationMode := .standard)
    (clauseMode : Hinge3ClauseAccountingMode := .globalClause) : Hinge3NormalizedAccounting :=
  let clauses := clauseEntriesFromUniqueAndProjs uniqueRids allProjs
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
              match readingSourceIdFast rid with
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
              match readingSourceIdFast rid with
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

/-- Normalize all primary readings, formal `R.PREM.H3.*` clause premises, and
calibration/clause-accounting modes into ONE unified `Hinge3NormalizedAccounting`
record BEFORE scoring. Guarantees that equivalent primary and formal-premise
declarations yield the exact same gross/net charge and double-charge rejection
across BOTH Creator and Agent sides. -/
def normalizeHinge3Clauses (rids : List String)
    (mode : Hinge3CalibrationMode := .standard)
    (clauseMode : Hinge3ClauseAccountingMode := .globalClause) : Hinge3NormalizedAccounting :=
  let uniqueRids := dedupStrings rids
  normalizeHinge3ClausesWithProjs uniqueRids (uniqueRids.flatMap projectEntriesFast) mode clauseMode

/-- True when `rids` activates the Creator's two-natures/kenotic clause via
either a primary reading or direct formal premise `R.PREM.H3.INCARNATION_PENALTY_BITS`. -/
def hasCreatorClauseReading (rids : List String) : Bool :=
  (normalizeHinge3Clauses rids).creatorClauseActive

/-- True when `rids` activates the Agent's cultic-exception clause via either
a primary reading or direct formal premise `R.PREM.H3.CREATOR_SHORTER_BITS`. -/
def hasAgentClauseReading (rids : List String) : Bool :=
  (normalizeHinge3Clauses rids).agentClauseActive

/-- Symmetric MDL bit charge computed directly from the unified normalized
clause record as `extraBits creatorSpec agentSpec` (`creatorGrossBits - agentGrossBits`):
- Creator buys kenotic clause only: `15 - 12 = +3` bits (divides odds by `8`).
- Agent buys cultic-exception clause only: `12 - 15 = -3` bits (multiplies odds by `8`).
- Both sides buy their respective 3-bit clause: `15 - 15 = 0` bits (exact cancellation).
- Neither side buys a clause: `12 - 12 = 0` bits (equal baseline length). -/
def computeSymmetricHinge3ExtraBits (rids : List String) : Int :=
  (normalizeHinge3Clauses rids).netExtraBits

/-- Group parallel Synoptic accounts of the same shared pericope (for example
`Mark 13:32` and `Matt 24:36` both map to `"synoptic:olivet_hour_saying"`) so
they are discounted by verbatim copy share before cross-passage Synoptic
aggregation. Any unlisted reading receives its own unique key. -/
def synopticPericopeKey (readingId : String) : String :=
  match readingId with
  | "R.SYN.MARK.13.32.KENOSIS" | "R.SYN.MARK.13.32.AGENT"
  | "R.SYN.MATT.24.36.KENOSIS" | "R.SYN.MATT.24.36.AGENT" =>
    "synoptic:olivet_hour_saying"
  | "R.GA.MARK2.DIVINE_PREROGATIVE" => "synoptic:mark2_paralytic"
  | "R.GA.MARK14.62.DIVINE_ENTHRONEMENT" => "synoptic:mark14_sanhedrin"
  | "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE" | "R.GA.MATT28.19.SHARED_DIVINE_NAME" =>
    "synoptic:matt28_commission"
  | _ =>
    if hasAsciiPrefix readingId "R.SYN.MARK.13.32." || hasAsciiPrefix readingId "R.SYN.MATT.24.36." then
      "synoptic:olivet_hour_saying"
    else if hasAsciiPrefix readingId "R.GA.MARK2." then "synoptic:mark2_paralytic"
    else if hasAsciiPrefix readingId "R.GA.MARK14.62." then "synoptic:mark14_sanhedrin"
    else if hasAsciiPrefix readingId "R.GA.MATT28." then "synoptic:matt28_commission"
    else readingId

/-- Collapse parallel Synoptic accounts sharing a pericope key under
`.sharedPericopeStar` at verbatim copy rate `c`, returning one net factor per
distinct Synoptic pericope. -/
private def synopticPericopeFactors (c : Rat) (projs : List PrimaryReadingProjection) : List Rat :=
  let keys := dedupStrings (projs.map fun pr => synopticPericopeKey pr.sourceReadingId)
  keys.map fun key =>
    let accounts := projs.filter fun pr => synopticPericopeKey pr.sourceReadingId == key
    discountedStreamWithModel .sharedPericopeStar c (accounts.map (·.likelihoodFactor))

/-- Partition active weighted Hinge 3 projections by `witnessStream`, collapse
Synoptic parallel pericopes first, and compute each stream's net copy-discounted
likelihood ratio under its registered intra-stream copy rate. -/
def hinge3StreamFactors (projs : List PrimaryReadingProjection) : List Rat :=
  let streams := dedupStrings (projs.map (·.witnessStream))
  streams.map fun stream =>
    let group := projs.filter fun pr => pr.witnessStream == stream
    let c := hinge3StreamCopyRate stream
    let factors := if stream == "synoptic" then synopticPericopeFactors (empiricalIntraStreamCopyRate "synoptic_parallel") group
                   else group.map (·.likelihoodFactor)
    discountedStreamWithModel (hinge3StreamModel stream) c factors

/-- Default cross-stream common-source overlap rate (`empiricalCrossStreamRate_4gramExcess`,
roughly `0.7%`, measured SBLGNT 4-gram excess over Hellenistic Greek control). -/
def defaultCrossStreamCommonSourceRate : Rat := empiricalCrossStreamRate_4gramExcess

/-- Apply cross-stream common-source discounting `cCross` once across the net
per-stream factors produced by `hinge3StreamFactors`. At `cCross = 0` streams
multiply directly; at `cCross > 0` each direction shares a cross-stream shock. -/
def aggregateHinge3PrerogativeBFWithCrossStream (cCross : Rat)
    (projs : List PrimaryReadingProjection) : Rat :=
  let streamFactors := hinge3StreamFactors projs
  if cCross = 0 then streamFactors.prod
  else discountedStreamLR cCross streamFactors

/-- Top-level Hinge 3 prerogative Bayes-factor aggregator invoked by
`compileProfileFromReadings` using `defaultCrossStreamCommonSourceRate`. -/
def aggregateHinge3PrerogativeBF (projs : List PrimaryReadingProjection) : Rat :=
  aggregateHinge3PrerogativeBFWithCrossStream defaultCrossStreamCommonSourceRate projs

/-- Extract all deduplicated weighted Hinge 3 prerogative-evidence projections
from `rids` for Bayesian stream aggregation (using bucketed `projectEntries`). -/
def weightedHinge3ProjectionsOf (rids : List String) : List PrimaryReadingProjection :=
  let uniqueRids := dedupStrings rids
  uniqueRids.flatMap fun rid =>
    (projectEntriesFast rid).filter isWeightedHinge3Projection

/-- Extract all Hinge 3 passage projections (both weighted evidence and MDL
clause readings) from `rids` for same-passage conflict checking (using bucketed `projectEntries`). -/
private def hinge3PassageProjectionsOf (rids : List String) : List PrimaryReadingProjection :=
  let uniqueRids := dedupStrings rids
  uniqueRids.flatMap fun rid =>
    (projectEntriesFast rid).filter isHinge3PassageProjection

/-- Reject activating two distinct projections in `projs` that interpret the
same underlying primary source passage (`sourceId`). -/
private def samePassageConflictOn (projs : List PrimaryReadingProjection) : Bool :=
  if projs.length ≤ 1 then false
  else
    let srcIds := projs.filterMap fun pr => readingSourceIdFast pr.sourceReadingId
    !(DDF.Sources.listNoDups srcIds)

/-- Reject activating two distinct weighted Hinge 3 readings that interpret the
same underlying primary source passage (`sourceId`), while allowing mixed
Creator and Agent evidence across distinct passages. -/
private def hasSamePassageHinge3Conflict (projs : List PrimaryReadingProjection) : Bool :=
  samePassageConflictOn projs

/-- True when `rids` activates copy-dependence modeling either via an explicit
`R.PREM.EPIST.LATENT_COPY_MIX` premise or via a `.constrains` primary-source
reading (such as Honore 1968 Triple Tradition copy dependence or P66/P75). -/
private def hasCopyDependenceConstraint (rids : List String) : Bool :=
  rids.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
  rids.any fun rid =>
    (projectEntries rid).any fun pr =>
      pr.strength == .constrains && pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX"

/-- Reweight Hinge 3 projections under an explicit class-calibration sensitivity
mode so all four consistent cells and both cult extensions compile end-to-end
through `compileProfileFromReadings`. -/
def reweightHinge3Projection (mode : Hinge3CalibrationMode) (pr : PrimaryReadingProjection) :
    PrimaryReadingProjection :=
  match mode with
  | .standard => pr
  | .instrumentalCreation =>
    if pr.sourceReadingId == "R.ER.COL1.CREATOR_SUPREMACY" ||
       pr.sourceReadingId == "R.GA.JOHN1.CREATOR_LOGOS" ||
       pr.sourceReadingId == "R.ER.HEB1.ONTOLOGICAL_RADIANCE" then
      { pr with likelihoodFactor := empiricalClassLR .instrumentalCreationAgency }
    else pr
  | .instrumentalAndBroadCult =>
    if pr.sourceReadingId == "R.ER.COL1.CREATOR_SUPREMACY" ||
       pr.sourceReadingId == "R.GA.JOHN1.CREATOR_LOGOS" ||
       pr.sourceReadingId == "R.ER.HEB1.ONTOLOGICAL_RADIANCE" then
      { pr with likelihoodFactor := empiricalClassLR .instrumentalCreationAgency }
    else if pr.sourceReadingId == "R.ER.REV5.JOINT_COSMIC_WORSHIP" ||
            pr.sourceReadingId == "R.HIS.PLINY.DIVINE_WORSHIP" then
      { pr with likelihoodFactor := empiricalClassLR_segalBoyarin .corporateCulticLatreia }
    else pr

/-! ## Reading-Driven Profile Compilation and Consistency Validation -/

/-- Match one executable premise reading ID against a profile's actual fields. -/
def readingMatchesPremise (p : InterpretationProfile) (rid : String) : Bool :=
  match rid with
  | "R.PREM.H1.PERSONAL_OWNER" => p.hinge1Owner == .personalSource
  | "R.PREM.H1.LOCAL_RESTORER" => p.hinge1Owner == .localImpersonalAgent
  | "R.PREM.H1.NO_RESTORER" => p.hinge1Owner == .noCrossDeathRestorer
  | "R.PREM.H2.SENSITIVE_NOSEEUM" => p.hinge2Mode != .undetermined && p.hinge2SightingRatio != 1
  | "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" => p.hinge2Mode != .undetermined && p.hinge2SightingRatio == 1
  | "R.PREM.H2.RESOLUTION_OFFSETS_COST" =>
    p.hinge2Mode == .mortalMarginal ||
    (p.hinge2Mode == .observedResolutionQuery && decide (1 ≤ hinge2CombinedFactor p))
  | "R.PREM.H2.ADVERSE_RESOLVED_COST" =>
    (p.hinge2Mode == .adverseMortal && decide (p.hinge2ObservedCostRatio < 1)) ||
    (p.hinge2Mode == .observedResolutionQuery && decide (hinge2CombinedFactor p < 1))
  | "R.PREM.H3.NEUTRAL_BITS" => p.hinge3ExtraBits == 0
  | "R.PREM.H3.INCARNATION_PENALTY_BITS" => 0 < p.hinge3ExtraBits
  | "R.PREM.H3.CREATOR_SHORTER_BITS" => p.hinge3ExtraBits < 0
  | "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" => decide (1 < hinge3PosteriorOdds p)
  | "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" => decide (hinge3PosteriorOdds p ≤ 1)
  | "R.PREM.H4.VOLUNTARY_ONLY" => p.hinge4SealPolicy == .voluntaryOnly
  | "R.PREM.H4.UNRESTRICTED_SEAL" => p.hinge4SealPolicy == .unrestrictedSeals
  | "R.PREM.H4.SINGLE_DISCLOSURE_TWO_OUTCOME" =>
    p.hinge4Dynamics == .singleDisclosureTwoOutcome
  | "R.PREM.H4.SINGLE_DISCLOSURE_THREE_OUTCOME" =>
    p.hinge4Dynamics == .singleDisclosureThreeOutcome
  | "R.PREM.H4.UNIFORM_CAP" =>
    !p.hinge4PermitsSeal && (match p.hinge4Dynamics with | .uniformCap _ _ => true | _ => false)
  | "R.PREM.H4.CONDITIONAL_SEAL" =>
    p.hinge4PermitsSeal && (match p.hinge4Dynamics with | .uniformCap _ _ => true | _ => false)
  | "R.PREM.H4.HARDENING" =>
    !p.hinge4PermitsSeal && (match p.hinge4Dynamics with | .hardeningAfter _ => true | _ => false)
  | "R.PREM.H4.OSCILLATION" =>
    !p.hinge4PermitsSeal && (match p.hinge4Dynamics with | .unboundedOscillation => true | _ => false)
  | "R.PREM.H5.POSITIVE_RESERVE" =>
    (p.hinge5Mode == .selectiveDomainLawful || p.hinge5Mode == .globalReserveBaseline) &&
    decide (0 < p.hinge5ReserveWeight ∧ p.hinge5ReserveWeight ≤ 1)
  | "R.PREM.H5.ZERO_RESERVE" =>
    p.hinge5Mode == .selectivePreventionZero && p.hinge5ReserveWeight == 0
  | "R.PREM.SAFE.STRENGTHENED" => p.safeguarding == .strengthenedSuite
  | "R.PREM.SAFE.STATIC_TWELVE" => p.safeguarding == .staticTwelveOnly
  | "R.PREM.ALLOC.BEARER_FLOOR" => p.allocation == .bearerFloorPreserving
  | "R.PREM.ALLOC.AGGREGATE_SUM" => p.allocation == .aggregateSumOnly
  | "R.PREM.ONT.WELLFOUNDED_GROUND" => p.ontologyGround == .wellFoundedGround
  | "R.PREM.ONT.BRUTE_OR_REGRESS" => p.ontologyGround == .bruteOrRegress
  | "R.PREM.ONT.CREATIVE_FREEDOM_L0" => p.modalCreation == .creativeFreedomL0
  | "R.PREM.ONT.GLOBAL_COLLAPSE_L4" => p.modalCreation == .globalCollapseL4
  | "R.PREM.ONT.NUMERICAL_CONTINUITY" => p.identityContinuity == .numericalContinuity
  | "R.PREM.ONT.QUALITATIVE_REPLICA" => p.identityContinuity == .qualitativeReplica
  | "R.PREM.EPIST.LATENT_COPY_MIX" => p.testimonyDependence == .latentCopyMix
  | "R.PREM.EPIST.INDEPENDENT_WITNESSES" => p.testimonyDependence == .independentWitnesses
  | "R.PREM.AI.OPEN_STANDING" => p.aiStanding == .openStanding
  | "R.PREM.AI.BEHAVIORAL_SUFFICIENCY" => p.aiStanding == .behavioralSufficiency
  | _ => true

/-- Check a reading ID (either an executable `R.PREM.*` reading or a
primary-source reading bridged via `ReadingBridge.projectEntries`) against `p`'s
actual fields, honoring `BridgeStrength`:
- `.entails` and `.constrains` enforce their target premise directly;
- `.supports` weighted Hinge 3 prerogative-evidence projections enter Bayesian
  odds aggregation (requiring strictly positive prerogative BF rather than
  forcing every individual passage to match the net posterior sign across
  streams);
- `.supports` independent-stream testimony readings (such as Honore's Johannine
  separate-stream reading or Tacitus) coexist cleanly with `.latentCopyMix`
  whenever a `.constrains` copy-dependence bound (or explicit
  `R.PREM.EPIST.LATENT_COPY_MIX`) is active;
- all other `.supports` projections enforce their target premise directly. -/
def readingMatchesProfile (p : InterpretationProfile) (rid : String) : Bool :=
  readingMatchesPremise p rid &&
  (projectEntries rid).all fun pr =>
    match pr.strength with
    | .entails => readingMatchesPremise p pr.targetPremiseReadingId
    | .constrains => readingMatchesPremise p pr.targetPremiseReadingId
    | .supports =>
      if isHinge3EvidenceTarget pr.targetPremiseReadingId then
        decide (0 < p.hinge3PrerogativeBF)
      else if isHinge3ClauseTarget pr.targetPremiseReadingId then
        p.hinge3ExtraBits == computeSymmetricHinge3ExtraBits p.activeReadings
      else if pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES" &&
          p.testimonyDependence == .latentCopyMix &&
          hasCopyDependenceConstraint p.activeReadings then
        true
      else
        readingMatchesPremise p pr.targetPremiseReadingId

/-- Explicit mutual-exclusion family IDs for opposing reviewed readings of the
same textual crux (preserving compatible multi-facet readings of one source,
such as Honore 1968 Triple Tradition plus Johannine separate stream). -/
def mutuallyExclusiveReadingFamily (rid : String) : Option String :=
  match rid with
  | "R.ER.ROM9.CHRIST_AS_GOD"
  | "R.ER.ROM9.FATHER_DOXOLOGY"
  | "R.ER.ROM9.SPLIT_ACCLAMATION" => some "FAMILY.ROM.9.5.DOXOLOGY"
  | "R.ER.2THESS1.CONDITIONAL_EXTINCTION"
  | "R.ER.2THESS1.ETERNAL_EXCLUSION"
  | "R.ER.2THESS1.AGE_LONG_PURIFICATION" => some "FAMILY.2THESS.1.9.DESTRUCTION"
  | "R.ER.1COR8.SHEMA_INCLUSION"
  | "R.ER.1COR8.SUBORDINATE_AGENT" => some "FAMILY.1COR.8.6.SHEMA"
  | "R.ER.TITUS2.SHARP_SINGLE_REFERENT"
  | "R.ER.TITUS2.DUAL_REFERENT_GLORY"
  | "R.ER.TITUS2.CHRIST_AS_GLORY" => some "FAMILY.TITUS.2.13.SHARP"
  | "R.ER.HEB10.IRREVERSIBLE_APOSTASY"
  | "R.ER.HEB10.MEANS_OF_PERSEVERANCE" => some "FAMILY.HEB.10.26.WARNING"
  | "R.ER.2PET3.RENEWAL_EXPOSURE"
  | "R.ER.2PET3.COSMIC_DISSOLUTION" => some "FAMILY.2PET.3.10.COSMOS"
  | "R.ER.JUDE7.IRREVERSIBLE_EXTINCTION_TYPE"
  | "R.ER.JUDE7.ONGOING_PENALTY_TYPE" => some "FAMILY.JUDE.7.FIRE"
  | "R.SYN.MARK.13.32.KENOSIS"
  | "R.SYN.MARK.13.32.AGENT" => some "FAMILY.MARK.13.32.HOUR"
  | "R.SYN.MATT.24.36.KENOSIS"
  | "R.SYN.MATT.24.36.AGENT" => some "FAMILY.MATT.24.36.HOUR"
  | "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
  | "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" => some "FAMILY.JOHN.14.28.SUBORDINATION"
  | "R.ER.REV5.JOINT_COSMIC_WORSHIP"
  | "R.ER.REV5.AGENT_CULTIC_EXCEPTION" => some "FAMILY.REV.5.WORSHIP"
  | "R.HIS.PLINY.DIVINE_WORSHIP"
  | "R.HIS.PLINY.EXALTED_AGENT"
  | "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION" => some "FAMILY.PLINY.10.96.WORSHIP"
  | "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"
  | "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION" => some "FAMILY.ALEXAMENOS.WORSHIP"
  | "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"
  | "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION" => some "FAMILY.KEFAR_OTHNAY.WORSHIP"
  | "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"
  | "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION" => some "FAMILY.MELITO.WORSHIP"
  | "R.HISC.POLYCARP.WORSHIP_BOUNDARY"
  | "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" => some "FAMILY.POLYCARP.WORSHIP"
  | _ => none

/-- True iff `rids` activates two distinct readings belonging to the same
mutually exclusive textual family (e.g., `ROM9.CHRIST_AS_GOD` alongside
`ROM9.SPLIT_ACCLAMATION`, or opposing `2THESS1` finality readings). -/
def hasMutualExclusionFamilyConflict (rids : List String) : Bool :=
  let uniqueRids := dedupStrings rids
  let fams := uniqueRids.filterMap mutuallyExclusiveReadingFamily
  !(DDF.Sources.listNoDups fams)

/-- Precomputed projection check equivalent to `readingMatchesProfile`'s bridge
loop without re-scanning `primaryToPremiseBridge` or recomputing
`computeSymmetricHinge3ExtraBits` / `hasCopyDependenceConstraint` per reading. -/
private def projectionMatchesProfile (p : InterpretationProfile) (netH3Bits : Int)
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

/-- Core consistency predicate parameterized by precomputed projections,
normalized Hinge 3 clause accounting, and pre-verified BF match so
`compileProfileFromReadings` avoids recomputing `projectEntriesFast`,
`normalizeHinge3Clauses`, and exact 48-digit `aggregateHinge3PrerogativeBF` a
second time after `finalizeHinge3Fields` already built them. -/
private def profileReadingsConsistentCore (p : InterpretationProfile)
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
  !samePassageConflictOn h3PassageProjs &&
  !samePassageConflictOn epSuppProjs &&
  !hasMutualExclusionFamilyConflict uniqueRids &&
  !h3Acct.hasDoubleCharge &&
  !h3Acct.hasNeutralBitsConflict &&
  bfMatches &&
  uniqueRids.all (readingMatchesPremise p) &&
  allProjs.all (projectionMatchesProfile p h3Acct.netExtraBits copyConstrained)

/-- True iff every reading in `p.activeReadings` agrees with `p`'s actual
evaluated parameters (respecting `BridgeStrength`), all numerical fields pass
`profileDomainsValid`, no weighted Hinge 3 prerogative BF has been tampered away
from its copy-discounted stream aggregate, no Hinge 3 clause is double-charged,
no mutually exclusive reading family collides, and no two distinct active Hinge 3
or `.supports` TestimonyDependence readings interpret the same primary source. -/
def profileReadingsConsistent (p : InterpretationProfile) : Bool :=
  let uniqueRids := dedupStrings p.activeReadings
  let allProjs := uniqueRids.flatMap projectEntriesFast
  let h3PassageProjs := allProjs.filter isHinge3PassageProjection
  let rawWeightedH3 := allProjs.filter isWeightedHinge3Projection
  let h3Projs := rawWeightedH3.map (reweightHinge3Projection p.hinge3CalibrationMode)
  let h3Acct := normalizeHinge3ClausesWithProjs uniqueRids allProjs p.hinge3CalibrationMode
    p.hinge3ClauseAccountingMode
  let bfMatches := h3Projs.isEmpty || p.hinge3PrerogativeBF == aggregateHinge3PrerogativeBF h3Projs
  profileReadingsConsistentCore p uniqueRids allProjs h3PassageProjs h3Projs h3Acct bfMatches

/-- Expand raw reading IDs for compilation using `BridgeStrength`:
- `.entails` and `.constrains` append their target premise;
- `.supports` weighted Hinge 3 prerogative-evidence projections aggregate
  quantitatively in `aggregateHinge3PrerogativeBF` so opposing evidence from
  distinct passages combines cleanly without false contradiction errors;
- `.supports` Hinge 3 MDL clause projections drive `computeSymmetricHinge3ExtraBits`
  symmetrically (`Creator spec length - Agent spec length`), allowing both sides
  to buy their 3-bit clause with exact cancellation (`15 - 15 = 0`) while still
  rejecting unilateral free-lunch `NEUTRAL_BITS`;
- when copy-dependence modeling (`R.PREM.EPIST.LATENT_COPY_MIX`) is active via
  a `.constrains` bound (such as Honore 1968 Triple Tradition) or explicit
  premise, `.supports` independent-stream witnesses (such as Honore's Johannine
  separate stream or Tacitus) retain their primary reading without injecting a
  conflicting global `R.PREM.EPIST.INDEPENDENT_WITNESSES` (`c = 0`) premise;
- all other `.supports` entries append their target premise directly. -/
def expandReadingsForCompilation (rids : List String) : List String :=
  let entries := rids.flatMap projectEntriesFast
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
  dedupStrings (rids ++ projected)

/-- Pass 1 of reading compilation: apply independent non-relational axis settings
so relational thresholds (Hinge 2 observed-cost/resolution and Hinge 3 coding
bits) see Pass 1 parameters regardless of input order. On Hinge 4, empty or
neutral compilation leaves both `hinge4Dynamics` and `hinge4SealPolicy` strictly
`.undetermined`; compiling an explicit Hinge 4 dynamics premise (`UNIFORM_CAP`,
`CONDITIONAL_SEAL`, `HARDENING`, or `OSCILLATION`) defaults `hinge4SealPolicy`
to `.voluntaryOnly` unless `R.PREM.H4.UNRESTRICTED_SEAL` is explicitly supplied. -/
def applyIndependentReading (p : InterpretationProfile) (rid : String) : InterpretationProfile :=
  match rid with
  | "R.PREM.H1.PERSONAL_OWNER" => { p with hinge1Owner := .personalSource }
  | "R.PREM.H1.LOCAL_RESTORER" => { p with hinge1Owner := .localImpersonalAgent }
  | "R.PREM.H1.NO_RESTORER" => { p with hinge1Owner := .noCrossDeathRestorer }
  | "R.PREM.H2.SENSITIVE_NOSEEUM" =>
    { p with
      hinge2Mode := if p.hinge2Mode == .undetermined then .mortalMarginal else p.hinge2Mode
      hinge2SightingRatio := 2 }
  | "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" =>
    { p with
      hinge2Mode := if p.hinge2Mode == .undetermined then .mortalMarginal else p.hinge2Mode
      hinge2SightingRatio := 1 }
  | "R.PREM.H3.NEUTRAL_BITS" =>
    { p with hinge3ExtraBits := mdlExtraBits_creatorTwoNatures_vs_agentCulticExceptionMinimal }
  | "R.PREM.H3.INCARNATION_PENALTY_BITS" =>
    { p with hinge3ExtraBits := mdlExtraBits_creatorTwoNatures_vs_agentStrict }
  | "R.PREM.H3.CREATOR_SHORTER_BITS" =>
    { p with hinge3ExtraBits := mdlExtraBits_creatorTwoNatures_vs_agentSuperAngelicCulticException }
  | "R.PREM.H4.VOLUNTARY_ONLY" => { p with hinge4SealPolicy := .voluntaryOnly }
  | "R.PREM.H4.UNRESTRICTED_SEAL" => { p with hinge4SealPolicy := .unrestrictedSeals }
  | "R.PREM.H4.SINGLE_DISCLOSURE_TWO_OUTCOME" =>
    { p with
      hinge4Dynamics := .singleDisclosureTwoOutcome
      hinge4PermitsSeal := false
      hinge4SealPolicy := if p.hinge4SealPolicy == .undetermined then .voluntaryOnly else p.hinge4SealPolicy }
  | "R.PREM.H4.SINGLE_DISCLOSURE_THREE_OUTCOME" =>
    { p with
      hinge4Dynamics := .singleDisclosureThreeOutcome
      hinge4PermitsSeal := false
      hinge4SealPolicy := if p.hinge4SealPolicy == .undetermined then .voluntaryOnly else p.hinge4SealPolicy }
  | "R.PREM.H4.UNIFORM_CAP" =>
    { p with
      hinge4Dynamics := .uniformCap 1 2
      hinge4PermitsSeal := false
      hinge4SealPolicy := if p.hinge4SealPolicy == .undetermined then .voluntaryOnly else p.hinge4SealPolicy }
  | "R.PREM.H4.CONDITIONAL_SEAL" =>
    { p with
      hinge4Dynamics := .uniformCap 1 2
      hinge4PermitsSeal := true
      hinge4SealPolicy := if p.hinge4SealPolicy == .undetermined then .voluntaryOnly else p.hinge4SealPolicy }
  | "R.PREM.H4.HARDENING" =>
    { p with
      hinge4Dynamics := .hardeningAfter 3
      hinge4PermitsSeal := false
      hinge4SealPolicy := if p.hinge4SealPolicy == .undetermined then .voluntaryOnly else p.hinge4SealPolicy }
  | "R.PREM.H4.OSCILLATION" =>
    { p with
      hinge4Dynamics := .unboundedOscillation
      hinge4PermitsSeal := false
      hinge4SealPolicy := if p.hinge4SealPolicy == .undetermined then .voluntaryOnly else p.hinge4SealPolicy }
  | "R.PREM.H5.POSITIVE_RESERVE" =>
    { p with
      hinge5Mode := .selectiveDomainLawful
      hinge5ReserveWeight := 1 / 2
      hinge5SelectiveCap := 1 / 2
      hinge5AnimalEpisodes := 10 }
  | "R.PREM.H5.ZERO_RESERVE" =>
    { p with
      hinge5Mode := .selectivePreventionZero
      hinge5ReserveWeight := 0
      hinge5SelectiveCap := 1 / 2
      hinge5AnimalEpisodes := 10 }
  | "R.PREM.SAFE.STRENGTHENED" => { p with safeguarding := .strengthenedSuite }
  | "R.PREM.SAFE.STATIC_TWELVE" => { p with safeguarding := .staticTwelveOnly }
  | "R.PREM.ALLOC.BEARER_FLOOR" => { p with allocation := .bearerFloorPreserving }
  | "R.PREM.ALLOC.AGGREGATE_SUM" => { p with allocation := .aggregateSumOnly }
  | "R.PREM.ONT.WELLFOUNDED_GROUND" => { p with ontologyGround := .wellFoundedGround }
  | "R.PREM.ONT.BRUTE_OR_REGRESS" => { p with ontologyGround := .bruteOrRegress }
  | "R.PREM.ONT.CREATIVE_FREEDOM_L0" => { p with modalCreation := .creativeFreedomL0 }
  | "R.PREM.ONT.GLOBAL_COLLAPSE_L4" => { p with modalCreation := .globalCollapseL4 }
  | "R.PREM.ONT.NUMERICAL_CONTINUITY" => { p with identityContinuity := .numericalContinuity }
  | "R.PREM.ONT.QUALITATIVE_REPLICA" => { p with identityContinuity := .qualitativeReplica }
  | "R.PREM.EPIST.LATENT_COPY_MIX" => { p with testimonyDependence := .latentCopyMix }
  | "R.PREM.EPIST.INDEPENDENT_WITNESSES" => { p with testimonyDependence := .independentWitnesses }
  | "R.PREM.AI.OPEN_STANDING" => { p with aiStanding := .openStanding }
  | "R.PREM.AI.BEHAVIORAL_SUFFICIENCY" => { p with aiStanding := .behavioralSufficiency }
  | _ => p

/-- Pass 2 of reading compilation. Unobserved post-mortem consolation readings
default Hinge 2 to `.mortalMarginal` (governed by `postmortem_preserves_likelihood_ratio`),
never injecting retired trauma-trajectory shares or UK conferencing ROI.
Explicit `.observedResolutionQuery` profiles preserve their declared ratios. -/
def applyRelationalReading (p : InterpretationProfile) (rid : String) : InterpretationProfile :=
  match rid with
  | "R.PREM.H2.RESOLUTION_OFFSETS_COST" =>
    if p.hinge2Mode == .observedResolutionQuery then p
    else { p with hinge2Mode := .mortalMarginal }
  | "R.PREM.H2.ADVERSE_RESOLVED_COST" =>
    if p.hinge2Mode == .observedResolutionQuery then p
    else
      let cost := if p.hinge2ObservedCostRatio = 1 then 1 / 2 else p.hinge2ObservedCostRatio
      { p with hinge2Mode := .adverseMortal, hinge2ObservedCostRatio := cost }
  | "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" =>
    { p with hinge3PrerogativeBF := empiricalClassLR .soleCosmicCreator }
  | "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" =>
    { p with hinge3PrerogativeBF := empiricalClassLR .subordinationOrLimitation }
  | _ => p

/-- Genuinely neutral calibration skeleton prior to reading-driven compilation.
Every qualitative and calibrated axis (including Hinge 2 and Hinge 5) starts
strictly `.undetermined` (`witnessTheorem = none`), Hinge 3 ratios start at
exact break-even `1` with `0` extra coding bits (`.tied`), and the Signs and
Cosmology channel starts with both forecasts `none` (`.forecastMissing`), so
zero theological, empirical, or decorative inputs are smuggled in before readings
are supplied. -/
def neutralCalibrationBase : InterpretationProfile where
  profileId := "neutralCalibrationBase"
  profileLabel := "Genuinely neutral calibration skeleton prior to reading compilation"
  activeReadings := []
  hinge1Owner := .undetermined
  hinge2Mode := .undetermined
  hinge2ObservedCostRatio := 1
  hinge2SightingRatio := 1
  hinge2ResolutionFactor := 1
  hinge3ExtraBits := 0
  hinge3CosmoBF := 1
  hinge3MiracleBF := 1
  hinge3PrerogativeBF := 1
  hinge4SealPolicy := .undetermined
  hinge4Dynamics := .undetermined
  hinge4PermitsSeal := false
  hinge5Mode := .undetermined
  hinge5ReserveWeight := 0
  hinge5SelectiveCap := 1
  hinge5AnimalEpisodes := 0
  safeguarding := .undetermined
  allocation := .undetermined
  ontologyGround := .undetermined
  modalCreation := .undetermined
  identityContinuity := .undetermined
  testimonyDependence := .undetermined
  aiStanding := .undetermined
  cosmoForecastBF := none
  signChannelBF := none

/-- Canonical fail-closed UNSAT or invalid compilation sentinel rejected by
`profileDomainsValid`, `evaluateProfile`, and all 13 individual axis evaluators
(`evalHinge1`..`evalAIStanding` and `evalSignsAndCosmology`), always emitting
`.inconsistentProfile` with `witnessTheorem = none`. -/
def invalidProfileSentinel (profileId : String := "invalid_profile")
    (profileLabel : String := "Invalid or UNSAT compiled profile sentinel") :
    InterpretationProfile :=
  { neutralCalibrationBase with
    profileId := profileId
    profileLabel := profileLabel
    isUnsatOrInvalidFlag := true
    hinge3PrerogativeBF := -1 }

/-- True iff `rid` is a registered reading ID in `DDF.Sources.allReadings`
(checked in O(bucket) via `DDF.Sources.hasReadingIdFast`) OR a registered
non-text formal premise / empirical reading (`isNonTextPremiseOrEmpirical`,
which includes the seven non-text registries plus `builtinExecutablePremiseIds`).
Enforced independently of any caller-supplied `dossiers` list so custom dossiers
can never smuggle unregistered IDs (such as `"R.GA.NONEXISTENT"`) past
compilation or `evaluateProfile`. -/
def isRegisteredReadingId (rid : String) : Bool :=
  DDF.Sources.hasReadingIdFast rid || isNonTextPremiseOrEmpirical rid

/-- Stage 1 reviewed-and-admissible textual + strict global registry gate
helper: fails closed even when `dossiers` is empty or custom-supplied, rejecting
every reading in `expanded` that is unregistered (`!isRegisteredReadingId rid`),
an unregistered non-text premise/empirical namespace ID
(`isNonTextRegistryNamespace` without registry membership), or a textual/
historical reading absent from `dossiers`. Precomputes `reviewedReadingIds` once
per call for fast kernel reduction. -/
private def unreviewedTextReadings (dossiers : List PhilologicalDossier)
    (expanded : List String) : List String :=
  let nonExempt := expanded.filter fun rid => !isNonTextPremiseOrEmpirical rid
  if nonExempt.isEmpty then []
  else
    let revIds := reviewedReadingIds dossiers
    nonExempt.filter fun rid =>
      !isRegisteredReadingId rid || isNonTextRegistryNamespace rid || !revIds.contains rid

/-- Finalize Hinge 3 numeric and provenance fields after Pass 2 from the unified
normalized clause record `h3Acct` and copy-discounted projections `h3Projs`. -/
private def finalizeHinge3Fields (pass2Base : InterpretationProfile)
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

/-- Master list of all Stage 1 original-language philology dossiers assembled
directly from the six isolated Stage 1 dossier modules (equal by `rfl` to
`PhilologicalTightening.allPhilologyDossiers`) so `compileSpec` compiles every
standard profile through the live Stage 1 philology gate. -/
def standardPhilologyDossiers : List PhilologicalDossier :=
  philologyChristologyGroundDossiers ++
  philologyFinalitySufferingDossiers ++
  philologyPersonhoodLawWitnessDossiers ++
  philologySoteriologyCovenantDossiers ++ edenDossiers ++ agencyDossiers ++
  philologyEcclesiologyCreationEthicsDossiers ++
  philologyHardTextsAndQumranDossiers

/-- Fixed list of contested Hinge 3 subordination/limitation passages
(`Mark 13:32`, `Matt 24:36`, `John 14:15-28`) that every complete Hinge 3
worldview profile must explicitly declare a reading for, closing the silent
`0`-bit omission loophole. -/
def contestedHinge3Passages : List (String × List String) :=
  [ ("SRC.NT.SYN.MARK.13.32", ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MARK.13.32.AGENT"])
  , ("SRC.NT.SYN.MATT.24.36", ["R.SYN.MATT.24.36.KENOSIS", "R.SYN.MATT.24.36.AGENT"])
  , ("SRC.NT.JA.JOHN.14.15-28", ["R.JA.JOHN14.ECONOMIC_SUBORDINATION", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"])
  ]

/-- True iff `readings` explicitly declares at least one reading for every passage
on `contestedHinge3Passages`. -/
def declaresAllContestedHinge3Passages (readings : List String) : Bool :=
  contestedHinge3Passages.all fun (_, opts) =>
    opts.any fun rid => readings.contains rid

/-- True iff `expanded` activates a Creator incarnation/two-natures MDL clause
(via EITHER a primary reading OR direct formal premise `R.PREM.H3.INCARNATION_PENALTY_BITS`)
while simultaneously scoring ANY contested limitation saying (`Mark 13:32`,
`Matt 24:36`, or `John 14:28`) as an unmitigated Agent-side penalty. -/
def doubleChargesCreatorClause (expanded : List String) : Bool :=
  !(normalizeHinge3Clauses expanded).creatorDoubleChargedPassages.isEmpty

/-- True iff `expanded` activates an Agent cultic-exception MDL clause (via
EITHER a primary reading OR direct formal premise `R.PREM.H3.CREATOR_SHORTER_BITS`)
while simultaneously scoring ANY contested corporate-worship witness (`Rev 5`,
`Pliny`, `Alexamenos`, `Kefar Othnay`, `Melito`, or `Polycarp`) as an
unmitigated Creator-side worship penalty. -/
def doubleChargesAgentClause (expanded : List String) : Bool :=
  !(normalizeHinge3Clauses expanded).agentDoubleChargedPassages.isEmpty

/-- True iff `expanded` double-charges EITHER the Creator or the Agent side on
any contested Hinge 3 passage. -/
def doubleChargesHinge3Clause (expanded : List String) : Bool :=
  (normalizeHinge3Clauses expanded).hasDoubleCharge

/-- Fast O(1) prefix-gated check for whether `rid` is ruled out by the
irrevocable `standardPhilologyDossiers` veto floor: short-circuits in O(1)
outside `{R.PHIL.*, R.ER.ROM8.15.INFANTILE_DADDY_GLOSS,
R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING}` and is proved
identically equal to `isRuledOutReading standardPhilologyDossiers rid` for
every string `rid` by `isStandardRuledOutFast_eq_live`. -/
def isStandardRuledOutFast (rid : String) : Bool :=
  if rid == "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS" ||
     rid == "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING" then
    true
  else if hasAsciiPrefix rid "R.PHIL." then
    (ruledOutReadingIds standardPhilologyDossiers).contains rid
  else
    false

set_option maxRecDepth 65536 in
private theorem standardRuledOut_structure :
    (ruledOutReadingIds standardPhilologyDossiers).contains "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS" = true ∧
    (ruledOutReadingIds standardPhilologyDossiers).contains "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING" = true ∧
    (ruledOutReadingIds standardPhilologyDossiers).all (fun s =>
      s == "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS" ||
      s == "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING" ||
      hasAsciiPrefix s "R.PHIL.") = true := by
  decide +kernel

/-- Exact equivalence certifying that `isStandardRuledOutFast` agrees with the
live `isRuledOutReading standardPhilologyDossiers` lookup for every string. -/
theorem isStandardRuledOutFast_eq_live (rid : String) :
    isStandardRuledOutFast rid = isRuledOutReading standardPhilologyDossiers rid := by
  unfold isStandardRuledOutFast isRuledOutReading
  by_cases h1 : rid == "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS"
  · have heq : rid = "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS" := beq_iff_eq.mp h1
    subst heq
    rw [standardRuledOut_structure.1]
    simp
  · by_cases h2 : rid == "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
    · have heq : rid = "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING" := beq_iff_eq.mp h2
      subst heq
      rw [standardRuledOut_structure.2.1]
      simp
    · have h1f : (rid == "R.ER.ROM8.15.INFANTILE_DADDY_GLOSS") = false := Bool.eq_false_iff.mpr h1
      have h2f : (rid == "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING") = false := Bool.eq_false_iff.mpr h2
      simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases hp : hasAsciiPrefix rid "R.PHIL." with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        cases hc : (ruledOutReadingIds standardPhilologyDossiers).contains rid with
        | false => rfl
        | true =>
          exfalso
          have hAll := List.all_eq_true.mp standardRuledOut_structure.2.2 rid (List.contains_iff_mem.mp hc)
          simp [h1f, h2f, hp] at hAll

/-- Two-pass reading-driven profile compiler translating a chosen list of
reading IDs (mixing primary Scripture, Historical, Empirical, and Formal Premise
IDs) into a verified `InterpretationProfile`:
1. **Raw philology gate:** Rejects any raw reading classified as
   `linguisticallyRuledOut` in either the irrevocable `standardPhilologyDossiers`
   floor or caller-supplied `dossiers`.
2. **Strength-aware bridge expansion:** Expands readings via
   `expandReadingsForCompilation` honoring `.entails`, `.constrains`, and
   `.supports`.
3. **Expanded philology gate:** Rejects any projected reading that lands on a
   `linguisticallyRuledOut` entry.
4. **Stage 1 reviewed-and-admissible textual + strict registry gate (`unreviewedTextReadings`):**
   Fails closed even on empty `dossiers`, rejecting every unreviewed textual
   reading and every unregistered `R.PREM.*` / `R.EMP.*` identifier.
5. **Same-passage & mutual-exclusion family conflict rejection:** Rejects
   activating two distinct Hinge 3 readings of the same source passage or two
   readings from the same mutually exclusive family (e.g., `ROM9`, `2THESS1`).
6. **Mandatory contested-sayings declaration (`declaresAllContestedHinge3Passages`):**
   Whenever `requireContestedHinge3 = true` (the default) and any Hinge 3 primary
   reading (evidence or clause) is active, rejects profiles that stay silent on
   `Mark 13:32`, `Matt 24:36`, or `John 14:28`.
7. **Unified Hinge 3 clause normalization, both-sided anti-double-charge guard,
   and anti-free-lunch lock:** Normalizes primary readings, formal premises, and
   calibration into one `Hinge3NormalizedAccounting` record BEFORE scoring;
   rejects Creator-side or Agent-side double-charging across EVERY contested
   passage and rejects unilateral `R.PREM.H3.NEUTRAL_BITS` free-lunch attempts.
8. **Two-pass compilation + positivity + copy-discounted Hinge 3:** Runs Pass 1,
   Pass 2, validates positivity of every weighted projection, and finalizes
   exact symmetric MDL gross/net bit accounting and copy-discounted odds.
9. **Global consistency & numerical domain validation (`profileReadingsConsistent`):**
   Rejects any contradictory raw/projected reading pair or invalid numeric field. -/
def compileProfileFromReadings (profileId profileLabel : String)
    (readings : List String) (dossiers : List PhilologicalDossier)
    (base : InterpretationProfile := neutralCalibrationBase)
    (h3Mode : Hinge3CalibrationMode := .standard)
    (requireContestedHinge3 : Bool := true)
    (clauseMode : Hinge3ClauseAccountingMode := .globalClause) :
    Except String InterpretationProfile :=
  let rawRuledOut :=
    match readings with
    | [r] =>
      if isStandardRuledOutFast r || isRuledOutReading dossiers r then [r] else []
    | _ =>
      let roIds := ruledOutReadingIds dossiers
      readings.filter (fun r => isStandardRuledOutFast r || roIds.contains r)
  if !rawRuledOut.isEmpty then
    .error s!"Profile `{profileId}` activates philologically ruled-out reading(s): {String.intercalate ", " rawRuledOut}."
  else
    let expanded := expandReadingsForCompilation readings
    let addedOnly := expanded.filter (fun rid => !readings.contains rid)
    let expRuledOut :=
      if addedOnly.isEmpty then []
      else
        let roIds := ruledOutReadingIds dossiers
        addedOnly.filter (fun r => isStandardRuledOutFast r || roIds.contains r)
    if !expRuledOut.isEmpty then
      .error s!"Profile `{profileId}` projects to philologically ruled-out reading(s): {String.intercalate ", " expRuledOut}."
    else
      let unreviewedText := unreviewedTextReadings dossiers expanded
      if !unreviewedText.isEmpty then
        .error s!"Profile `{profileId}` activates unreviewed or unregistered reading(s): {String.intercalate ", " unreviewedText}."
      else
        let expProjs := expanded.flatMap projectEntriesFast
        let h3PassageProjs := expProjs.filter isHinge3PassageProjection
        if hasSamePassageHinge3Conflict h3PassageProjs then
          .error s!"Profile `{profileId}` activates conflicting Hinge 3 readings of the same source passage."
        else if hasMutualExclusionFamilyConflict expanded then
          .error s!"Profile `{profileId}` activates mutually exclusive readings of the same textual family."
        else
          let rawH3Projs := expProjs.filter isWeightedHinge3Projection
          if requireContestedHinge3 && !h3PassageProjs.isEmpty && !declaresAllContestedHinge3Passages expanded then
            .error s!"Profile `{profileId}` scores Hinge 3 primary readings without declaring Mark 13:32, Matt 24:36, and John 14:28."
          else
            let h3Acct := normalizeHinge3ClausesWithProjs expanded expProjs h3Mode clauseMode
            if h3Acct.hasDoubleCharge then
              .error s!"Profile `{profileId}` double-charges a Hinge 3 MDL clause across contested passages (creator={String.intercalate ", " h3Acct.creatorDoubleChargedPassages}; agent={String.intercalate ", " h3Acct.agentDoubleChargedPassages})."
            else if h3Acct.hasNeutralBitsConflict then
              .error s!"Profile `{profileId}` violates Hinge 3 anti-free-lunch lock: R.PREM.H3.NEUTRAL_BITS (0 bits) conflicts with active clause charge ({h3Acct.netExtraBits} bits)."
            else
              let h3Projs := rawH3Projs.map (reweightHinge3Projection h3Mode)
              if h3Projs.any (fun pr => decide (pr.likelihoodFactor ≤ 0)) then
                .error s!"Profile `{profileId}` supplies a non-positive Hinge 3 likelihood factor."
              else
                let seed : InterpretationProfile :=
                  { base with profileId := profileId, profileLabel := profileLabel, activeReadings := expanded }
                let pass1 := expanded.foldl applyIndependentReading seed
                let pass2Base := expanded.foldl applyRelationalReading pass1
                let pass2 := finalizeHinge3Fields pass2Base h3Acct h3Projs
                if !profileReadingsConsistentCore pass2 expanded expProjs h3PassageProjs h3Projs h3Acct true then
                  .error s!"Profile `{profileId}` contains conflicting readings or out-of-domain parameters."
                else
                  .ok pass2

private theorem dedupStrings_fold_nodup (acc xs : List String) (hAcc : acc.Nodup) :
    (xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases hc : acc.contains y with
    | true => exact ih acc hAcc
    | false =>
      apply ih (acc ++ [y])
      refine List.nodup_append.mpr ⟨hAcc, List.nodup_singleton y, ?_⟩
      intro a ha b hb hab
      have hby : b = y := List.mem_singleton.mp hb
      subst hby; subst hab
      have hct : acc.contains a = true := List.contains_iff_mem.mpr ha
      rw [hc] at hct; exact nomatch hct

private theorem dedupStrings_nodup (xs : List String) : (dedupStrings xs).Nodup :=
  dedupStrings_fold_nodup [] xs List.nodup_nil

private theorem dedupStep_eq_append {acc xs : List String}
    (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ acc) :
    xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc = acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    have hyNotAcc : y ∉ acc := hdisj y List.mem_cons_self
    have hNotCont : acc.contains y = false := by
      cases hc : acc.contains y with
      | false => rfl
      | true => exact False.elim (hyNotAcc (List.contains_iff_mem.mp hc))
    simp only [List.foldl_cons, hNotCont, Bool.false_eq_true, ↓reduceIte]
    rw [ih (List.nodup_cons.mp hnd).2]
    · simp [List.append_assoc]
    · intro x hx hIn
      rcases List.mem_append.mp hIn with hAcc | hY
      · exact hdisj x (List.mem_cons_of_mem _ hx) hAcc
      · have hxy : x = y := List.mem_singleton.mp hY
        subst hxy
        exact (List.nodup_cons.mp hnd).1 hx

private theorem dedupStrings_idempotent (xs : List String) :
    dedupStrings (dedupStrings xs) = dedupStrings xs := by
  exact (dedupStep_eq_append (acc := []) (dedupStrings_nodup xs) (fun _ _ h => nomatch h)).trans
    (List.nil_append _)

/-- Both compilation passes preserve `profileId`, `profileLabel`, and `activeReadings` unchanged. -/
private theorem compilerPasses_fields (rids : List String) (seed : InterpretationProfile) :
    (rids.foldl applyRelationalReading (rids.foldl applyIndependentReading seed)).profileId = seed.profileId ∧
    (rids.foldl applyRelationalReading (rids.foldl applyIndependentReading seed)).profileLabel = seed.profileLabel ∧
    (rids.foldl applyRelationalReading (rids.foldl applyIndependentReading seed)).activeReadings = seed.activeReadings := by
  have pass {α : Type} (proj : InterpretationProfile → α) (step : InterpretationProfile → String → InterpretationProfile)
      (keep : ∀ p rid, proj (step p rid) = proj p) (p : InterpretationProfile) :
      proj (rids.foldl step p) = proj p := by
    induction rids generalizing p with
    | nil => rfl
    | cons rid rids ih => exact (ih (step p rid)).trans (keep p rid)
  refine ⟨?_, ?_, ?_⟩
  · exact (pass (·.profileId) applyRelationalReading (by intro p rid; unfold applyRelationalReading; split <;> first | rfl | (split <;> rfl)) _).trans
      (pass (·.profileId) applyIndependentReading (by intro p rid; unfold applyIndependentReading; split <;> rfl) seed)
  · exact (pass (·.profileLabel) applyRelationalReading (by intro p rid; unfold applyRelationalReading; split <;> first | rfl | (split <;> rfl)) _).trans
      (pass (·.profileLabel) applyIndependentReading (by intro p rid; unfold applyIndependentReading; split <;> rfl) seed)
  · exact (pass (·.activeReadings) applyRelationalReading (by intro p rid; unfold applyRelationalReading; split <;> first | rfl | (split <;> rfl)) _).trans
      (pass (·.activeReadings) applyIndependentReading (by intro p rid; unfold applyIndependentReading; split <;> rfl) seed)

private theorem if_err_eq_ok {c : Bool} {msg : String}
    {x : Except String InterpretationProfile} {p : InterpretationProfile}
    (h : (if c = true then .error msg else x) = .ok p) :
    c = false ∧ x = .ok p := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

/-- Compiler soundness guarantee: whenever `compileProfileFromReadings` returns
`.ok p`, `p` is guaranteed to satisfy `profileReadingsConsistent p = true` and
preserve the requested `profileId`. -/
theorem compileProfileFromReadings_ok_consistent {pid lbl : String} {rids : List String}
    {dossiers : List PhilologicalDossier} {base p : InterpretationProfile}
    {h3Mode : Hinge3CalibrationMode} {reqH3 : Bool}
    {clauseMode : Hinge3ClauseAccountingMode}
    (h : compileProfileFromReadings pid lbl rids dossiers base h3Mode reqH3 clauseMode = .ok p) :
    profileReadingsConsistent p = true ∧ p.profileId = pid := by
  unfold compileProfileFromReadings at h
  dsimp only at h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨hCons, hOk⟩ := if_err_eq_ok h
  cases hOk
  have hFields := compilerPasses_fields (expandReadingsForCompilation rids)
    { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }
  have hCore : profileReadingsConsistentCore
      (finalizeHinge3Fields
        ((expandReadingsForCompilation rids).foldl applyRelationalReading
          ((expandReadingsForCompilation rids).foldl applyIndependentReading
            { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }))
        (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
          ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
        ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
          (reweightHinge3Projection h3Mode)))
      (expandReadingsForCompilation rids)
      ((expandReadingsForCompilation rids).flatMap projectEntriesFast)
      (((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isHinge3PassageProjection)
      ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))
      (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
        ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
      true = true := by
    revert hCons
    cases profileReadingsConsistentCore _ _ _ _ _ _ true <;> decide
  refine ⟨?_, hFields.1⟩
  unfold profileReadingsConsistent
  have hAct : (finalizeHinge3Fields
      ((expandReadingsForCompilation rids).foldl applyRelationalReading
        ((expandReadingsForCompilation rids).foldl applyIndependentReading
          { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }))
      (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
        ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
      ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).activeReadings = expandReadingsForCompilation rids := hFields.2.2
  have hDedup : dedupStrings (expandReadingsForCompilation rids) = expandReadingsForCompilation rids := by
    unfold expandReadingsForCompilation
    exact dedupStrings_idempotent _
  have hMode : (finalizeHinge3Fields
      ((expandReadingsForCompilation rids).foldl applyRelationalReading
        ((expandReadingsForCompilation rids).foldl applyIndependentReading
          { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }))
      (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
        ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
      ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).hinge3CalibrationMode = h3Mode := rfl
  have hClauseMode : (finalizeHinge3Fields
      ((expandReadingsForCompilation rids).foldl applyRelationalReading
        ((expandReadingsForCompilation rids).foldl applyIndependentReading
          { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }))
      (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
        ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
      ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).hinge3ClauseAccountingMode = clauseMode := rfl
  have hBf :
      ((((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
          (reweightHinge3Projection h3Mode)).isEmpty) ||
        ((finalizeHinge3Fields
          ((expandReadingsForCompilation rids).foldl applyRelationalReading
            ((expandReadingsForCompilation rids).foldl applyIndependentReading
              { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }))
          (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
            ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
          ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
            (reweightHinge3Projection h3Mode))).hinge3PrerogativeBF ==
          aggregateHinge3PrerogativeBF
            ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
              (reweightHinge3Projection h3Mode)))) = true := by
    unfold finalizeHinge3Fields
    cases hEmpty : ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter
        isWeightedHinge3Projection).map (reweightHinge3Projection h3Mode)).isEmpty with
    | true => simp
    | false => simp
  dsimp only
  rw [hAct, hDedup, hMode, hClauseMode, hBf]
  exact hCore

/-- Certified profile compiler separating reading-derived profiles from ad-hoc
numeric simulations:
1. Requires a non-empty Stage 1 `dossiers` catalog (defaults to `standardPhilologyDossiers`).
2. Starts strictly from `neutralCalibrationBase` (zero unattested base overrides).
3. Enforces contested-passage coverage (`Mark 13:32`, `Matt 24:36`, `John 14:28`)
   across EVERY score-producing Hinge 3 route, including direct formal premises
   (`R.PREM.H3.PREROGATIVE_CLEARS_PENALTY`, `COMMISSIONED_AGENT_SUFFICES`,
   `INCARNATION_PENALTY_BITS`, `CREATOR_SHORTER_BITS`) and primary clauses.
4. Enforces strict reading-registry membership (`isRegisteredReadingId`),
   numerical domain validation, anti-double-charging under `clauseMode`, and
   Stage 1 philological review. -/
def compileCertifiedProfileFromReadings (profileId profileLabel : String)
    (readings : List String)
    (dossiers : List PhilologicalDossier := standardPhilologyDossiers)
    (h3Mode : Hinge3CalibrationMode := .standard)
    (clauseMode : Hinge3ClauseAccountingMode := .globalClause) :
    Except String InterpretationProfile :=
  if dossiers.isEmpty then
    .error s!"Certified profile `{profileId}` requires a non-empty Stage 1 philology dossier catalog."
  else
    let expanded := expandReadingsForCompilation readings
    let h3Acct := normalizeHinge3Clauses expanded h3Mode clauseMode
    let scoresHinge3 :=
      !(hinge3PassageProjectionsOf expanded).isEmpty ||
      expanded.contains "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" ||
      expanded.contains "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" ||
      h3Acct.creatorClauseActive ||
      h3Acct.agentClauseActive
    if scoresHinge3 && !declaresAllContestedHinge3Passages expanded then
      .error s!"Certified profile `{profileId}` scores Hinge 3 without declaring all three contested sayings (Mark 13:32, Matt 24:36, John 14:28)."
    else
      compileProfileFromReadings profileId profileLabel readings dossiers
        neutralCalibrationBase h3Mode true clauseMode

/-- Numerical provenance and certification attestation: when
`requireContestedHinge3 = true` (the default enforced by `evaluateProfile`),
returns `true` iff `dossiers` is non-empty AND recompiling `p.activeReadings`
strictly through `compileCertifiedProfileFromReadings` (under
`p.hinge3CalibrationMode` and `p.hinge3ClauseAccountingMode`) reproduces `p`
identically (catching both numeric tampering and uncertified Hinge 3 shortcuts
such as raw `R.PREM.H3.*` premises omitting `Mark 13:32`, `Matt 24:36`, and
`John 14:28`). When `requireContestedHinge3 = false` (exploratory mode), checks
relaxed recompilation through `compileProfileFromReadings`. -/
def profileNumericallyAttested (p : InterpretationProfile)
    (dossiers : List PhilologicalDossier := standardPhilologyDossiers)
    (requireContestedHinge3 : Bool := true) : Bool :=
  if dossiers.isEmpty then false
  else
    let recompiled? :=
      if requireContestedHinge3 then
        compileCertifiedProfileFromReadings p.profileId p.profileLabel p.activeReadings
          dossiers p.hinge3CalibrationMode p.hinge3ClauseAccountingMode
      else
        compileProfileFromReadings p.profileId p.profileLabel p.activeReadings
          dossiers neutralCalibrationBase p.hinge3CalibrationMode false
          p.hinge3ClauseAccountingMode
    match recompiled? with
    | .ok recompiled => recompiled == p
    | .error _ => false

/-- Strict Stage 1 reviewed-and-admissible check aligned identically with
`PhilologyLattice.profileReadingsReviewedWithExempt isNonTextPremiseOrEmpirical`
and `compileProfileFromReadings`: rejects any unregistered reading ID
(`!isRegisteredReadingId`, independently of any custom dossier), any reading
ruled out by the irrevocable `standardPhilologyDossiers` veto floor (even if a
caller passes a replacement dossier), any `linguisticallyRuledOut` reading in
caller-supplied `dossiers`, any unregistered `R.PREM.*` / `R.EMP.*` identifier,
and any unreviewed textual/historical reading. -/
private def profileReviewedAndAdmissibleStrict (dossiers : List PhilologicalDossier)
    (activeReadings : List String) : Bool :=
  activeReadings.all isRegisteredReadingId &&
  activeReadings.all (fun rid => !isStandardRuledOutFast rid) &&
  profileReadingsReviewedWithExempt isNonTextPremiseOrEmpirical dossiers activeReadings

/-- Evaluate one `InterpretationProfile` against Stage 1 philology dossiers
(defaulting to `standardPhilologyDossiers`) across all 13 `profileEvaluators`,
short-circuiting with `.philologicallyRuledOutProfile` or `.inconsistentProfile`
(`witnessTheorem = none`) if either the Stage 1 review/registry gate or the
reading-parameter consistency + strict certified numerical recompilation
attestation gate fails. -/
def evaluateProfile (p : InterpretationProfile)
    (dossiers : List PhilologicalDossier := standardPhilologyDossiers) :
    ProfileEvaluation :=
  let admissible := profileReviewedAndAdmissibleStrict dossiers p.activeReadings
  let consistent := profileReadingsConsistent p && profileNumericallyAttested p dossiers
  let verdicts :=
    if !admissible then
      [verdict "Profile" .philologicallyRuledOutProfile
        "Rejected by original-language philology and registry review gate"
        "One or more active readings are linguistically ruled out, unreviewed in Stage 1 dossiers, or unregistered; domain witnesses omitted."
        none]
    else if !consistent then
      [verdict "Profile" .inconsistentProfile
        "Active readings disagree with evaluated fields, fail certified numerical attestation, or violate domain bounds"
        "Supplied reading labels conflict with the profile parameters, certified numerical provenance, or domain bounds; domain witnesses omitted."
        none]
    else
      profileEvaluators.map fun evaluate => evaluate p
  { profileId := p.profileId
    profileLabel := p.profileLabel
    activeReadings := p.activeReadings
    isPhilologicallyAdmissible := admissible
    isReadingConsistent := consistent
    verdicts := verdicts }

/-- Certified profile wrapper carrying a kernel-checked witness proving that
`profile` compiled strictly through `compileCertifiedProfileFromReadings` under
non-empty `dossiers`, `neutralCalibrationBase`, `h3Mode`, and `clauseMode`. -/
structure CertifiedProfile where
  profile : InterpretationProfile
  rawReadings : List String
  dossiers : List PhilologicalDossier
  h3Mode : Hinge3CalibrationMode := .standard
  clauseMode : Hinge3ClauseAccountingMode := .globalClause
  certified :
    compileCertifiedProfileFromReadings profile.profileId profile.profileLabel
      rawReadings dossiers h3Mode clauseMode = .ok profile

/-- Evaluate a kernel-certified `CertifiedProfile` through the full strict
`evaluateProfile` gate. Guaranteed by `evaluateCertifiedProfile_passes` to
satisfy `isPhilologicallyAdmissible = true`, `isReadingConsistent = true`, and
`verdicts.length = 13`. -/
def evaluateCertifiedProfile (cp : CertifiedProfile) : ProfileEvaluation :=
  evaluateProfile cp.profile cp.dossiers

/-- Explicitly separated exploratory evaluation result for partial-Hinge-3 or
sensitivity probing: permits relaxed `requireContestedHinge3 = false`
recompilation while tagging strict certification status (`isCertified`) and
attaching an explicit warning notice whenever `!isCertified`. -/
structure ExploratoryProfileEvaluation where
  evaluation : ProfileEvaluation
  isCertified : Bool
  exploratoryNotice : String
  deriving DecidableEq, Repr, Inhabited

/-- Explicitly separated exploratory evaluator: checks Stage 1 philology +
registry membership + reading consistency + relaxed recompilation
(`requireContestedHinge3 = false`) while tagging strict certification via
`profileNumericallyAttested p dossiers true` and emitting a visible warning
whenever `!isCertified`. -/
def evaluateExploratoryProfile (p : InterpretationProfile)
    (dossiers : List PhilologicalDossier := standardPhilologyDossiers) :
    ExploratoryProfileEvaluation :=
  let admissible := profileReviewedAndAdmissibleStrict dossiers p.activeReadings
  let certified := admissible && profileReadingsConsistent p &&
    profileNumericallyAttested p dossiers true
  let exploratoryConsistent := profileReadingsConsistent p &&
    profileNumericallyAttested p dossiers false
  let verdicts :=
    if !admissible then
      [verdict "Profile" .philologicallyRuledOutProfile
        "Rejected by original-language philology and registry review gate"
        "One or more active readings are linguistically ruled out, unreviewed in Stage 1 dossiers, or unregistered; domain witnesses omitted."
        none]
    else if !exploratoryConsistent then
      [verdict "Profile" .inconsistentProfile
        "Active readings disagree with evaluated fields, fail exploratory numerical attestation, or violate domain bounds"
        "Supplied reading labels conflict with the profile parameters, numerical provenance, or domain bounds; domain witnesses omitted."
        none]
    else
      profileEvaluators.map fun evaluate => evaluate p
  let eval : ProfileEvaluation :=
    { profileId := p.profileId
      profileLabel := p.profileLabel
      activeReadings := p.activeReadings
      isPhilologicallyAdmissible := admissible
      isReadingConsistent := exploratoryConsistent
      verdicts := verdicts }
  let notice :=
    if certified then
      "CERTIFIED: profile passes strict contested-passage coverage and certified numerical attestation."
    else
      "EXPLORATORY (UNCERTIFIED): evaluated under relaxed requireContestedHinge3=false; omits mandatory contested Hinge 3 sayings or fails strict certified attestation."
  { evaluation := eval
    isCertified := certified
    exploratoryNotice := notice }

/-! ## General Soundness, Admissibility, and Idempotence of Certified Compilation -/

private theorem dedupStrings_fold_mem (acc xs : List String) (x : String) :
    x ∈ xs.foldl (fun a y => if a.contains y then a else a ++ [y]) acc ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases hc : acc.contains y with
    | true =>
      simp only [↓reduceIte]
      rw [ih acc]
      constructor
      · rintro (hAcc | hYs)
        · exact Or.inl hAcc
        · exact Or.inr (List.mem_cons_of_mem _ hYs)
      · rintro (hAcc | hY)
        · exact Or.inl hAcc
        · rcases List.mem_cons.mp hY with rfl | hYs
          · exact Or.inl (List.contains_iff_mem.mp hc)
          · exact Or.inr hYs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [y])]
      simp only [List.mem_append, List.mem_cons]
      tauto

private theorem mem_dedupStrings {xs : List String} {x : String} :
    x ∈ dedupStrings xs ↔ x ∈ xs := by
  unfold dedupStrings
  rw [dedupStrings_fold_mem]
  simp

private theorem dedupStep_eq_self_of_subset {acc ys : List String}
    (hsub : ∀ y ∈ ys, y ∈ acc) :
    ys.foldl (fun a x => if a.contains x then a else a ++ [x]) acc = acc := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : acc.contains y = true := List.contains_iff_mem.mpr (hsub y List.mem_cons_self)
    simp only [List.foldl_cons, hy, ↓reduceIte]
    exact ih fun z hz => hsub z (List.mem_cons_of_mem _ hz)

private theorem dedupStrings_append_of_nodup_subset {xs ys : List String}
    (hnd : xs.Nodup) (hsub : ∀ y ∈ ys, y ∈ xs) :
    dedupStrings (xs ++ ys) = xs := by
  unfold dedupStrings
  rw [List.foldl_append]
  have hxs : xs.foldl (fun a x => if a.contains x then a else a ++ [x]) [] = xs :=
    (dedupStep_eq_append hnd (fun _ _ h => List.not_mem_nil h)).trans (List.nil_append _)
  rw [hxs]
  exact dedupStep_eq_self_of_subset hsub

set_option maxRecDepth 16384 in
private theorem primaryToPremiseBridge_targets_have_prem_prefix :
    ReadingBridge.primaryToPremiseBridge.all
      (fun pr => hasAsciiPrefix pr.targetPremiseReadingId "R.PREM.") = true := by
  decide +kernel

private theorem projectEntriesFast_target_has_prem_prefix {rid : String}
    {pr : PrimaryReadingProjection} (h : pr ∈ projectEntriesFast rid) :
    hasAsciiPrefix pr.targetPremiseReadingId "R.PREM." = true := by
  unfold projectEntriesFast at h
  cases hp : hasAsciiPrefix rid "R.PREM." with
  | true => simp [hp] at h
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    rw [ReadingBridge.projectEntries_eq_filter] at h
    have hMem : pr ∈ ReadingBridge.primaryToPremiseBridge := (List.mem_filter.mp h).1
    exact List.all_eq_true.mp primaryToPremiseBridge_targets_have_prem_prefix pr hMem

private theorem projectEntriesFast_nil_of_prem_prefix {rid : String}
    (h : hasAsciiPrefix rid "R.PREM." = true) :
    projectEntriesFast rid = [] := by
  simp [projectEntriesFast, h]

/-- Unconditional idempotence of `expandReadingsForCompilation`: re-expanding an
already expanded reading list produces the exact same list, because every
projected premise carries the `"R.PREM."` prefix (mapping to `[]` under
`projectEntriesFast`) and any newly added `LATENT_COPY_MIX` only narrows
`.supports -> INDEPENDENT_WITNESSES` projections. -/
theorem expandReadingsForCompilation_idempotent (rids : List String) :
    expandReadingsForCompilation (expandReadingsForCompilation rids) =
      expandReadingsForCompilation rids := by
  set expanded := expandReadingsForCompilation rids with hExpDef
  have hNd : expanded.Nodup := by
    rw [hExpDef]; unfold expandReadingsForCompilation; exact dedupStrings_nodup _
  -- Helper predicate characterizing the projection filter used inside `expandReadingsForCompilation`.
  let projFn (cc : Bool) (pr : PrimaryReadingProjection) : Option String :=
    match pr.strength with
    | .entails => some pr.targetPremiseReadingId
    | .constrains => some pr.targetPremiseReadingId
    | .supports =>
      if isHinge3EvidenceTarget pr.targetPremiseReadingId ||
         isHinge3ClauseTarget pr.targetPremiseReadingId then none
      else if cc && pr.targetPremiseReadingId == "R.PREM.EPIST.INDEPENDENT_WITNESSES" then none
      else some pr.targetPremiseReadingId
  let entries1 := rids.flatMap projectEntriesFast
  let cc1 := rids.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
    entries1.any fun pr =>
      pr.strength == .constrains && pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX"
  let projected1 := entries1.filterMap (projFn cc1)
  have hExpEq : expanded = dedupStrings (rids ++ projected1) := rfl
  let entries2 := expanded.flatMap projectEntriesFast
  let cc2 := expanded.contains "R.PREM.EPIST.LATENT_COPY_MIX" ||
    entries2.any fun pr =>
      pr.strength == .constrains && pr.targetPremiseReadingId == "R.PREM.EPIST.LATENT_COPY_MIX"
  let projected2 := entries2.filterMap (projFn cc2)
  change dedupStrings (expanded ++ projected2) = expanded
  apply dedupStrings_append_of_nodup_subset hNd
  intro y hy
  obtain ⟨pr, hPrMem2, hProj2⟩ := List.mem_filterMap.mp hy
  obtain ⟨x, hxExp, hPrX⟩ := List.mem_flatMap.mp hPrMem2
  have hxMem : x ∈ rids ∨ x ∈ projected1 := by
    rw [hExpEq, mem_dedupStrings, List.mem_append] at hxExp
    exact hxExp
  have hxRids : x ∈ rids := by
    rcases hxMem with hIn | hProj1
    · exact hIn
    · obtain ⟨pr0, hPr0Entries, hPr0Eq⟩ := List.mem_filterMap.mp hProj1
      obtain ⟨r0, _, hPr0Fast⟩ := List.mem_flatMap.mp hPr0Entries
      have hTargetEq : x = pr0.targetPremiseReadingId := by
        dsimp only [projFn] at hPr0Eq
        cases hStr0 : pr0.strength with
        | entails =>
          rw [hStr0] at hPr0Eq
          exact (Option.some.inj hPr0Eq).symm
        | constrains =>
          rw [hStr0] at hPr0Eq
          exact (Option.some.inj hPr0Eq).symm
        | supports =>
          rw [hStr0] at hPr0Eq
          dsimp only at hPr0Eq
          split_ifs at hPr0Eq
          exact (Option.some.inj hPr0Eq).symm
      have hPfx : hasAsciiPrefix x "R.PREM." = true := by
        rw [hTargetEq]
        exact projectEntriesFast_target_has_prem_prefix hPr0Fast
      rw [projectEntriesFast_nil_of_prem_prefix hPfx] at hPrX
      exact nomatch hPrX
  have hPrMem1 : pr ∈ entries1 := List.mem_flatMap.mpr ⟨x, hxRids, hPrX⟩
  have hCcMono : cc1 = true → cc2 = true := by
    intro h1
    dsimp only [cc1] at h1
    dsimp only [cc2]
    rcases Bool.or_eq_true_iff.mp h1 with hCont | hAny
    · apply Bool.or_eq_true_iff.mpr; left
      apply List.contains_iff_mem.mpr
      rw [hExpEq, mem_dedupStrings]
      exact List.mem_append_left _ (List.contains_iff_mem.mp hCont)
    · apply Bool.or_eq_true_iff.mpr; right
      obtain ⟨prA, hPrA1, hPredA⟩ := List.any_eq_true.mp hAny
      obtain ⟨rA, hrA, hPrAFast⟩ := List.mem_flatMap.mp hPrA1
      refine List.any_eq_true.mpr ⟨prA, ?_, hPredA⟩
      refine List.mem_flatMap.mpr ⟨rA, ?_, hPrAFast⟩
      rw [hExpEq, mem_dedupStrings]
      exact List.mem_append_left _ hrA
  have hProj1Eq : projFn cc1 pr = some y := by
    cases h1 : cc1 with
    | true =>
      have h2 : cc2 = true := hCcMono h1
      rw [h2] at hProj2
      exact hProj2
    | false =>
      cases h2 : cc2 with
      | false =>
        rw [h2] at hProj2
        exact hProj2
      | true =>
        rw [h2] at hProj2
        dsimp only [projFn] at hProj2 ⊢
        cases hStr : pr.strength with
        | entails =>
          rw [hStr] at hProj2
          exact hProj2
        | constrains =>
          rw [hStr] at hProj2
          exact hProj2
        | supports =>
          rw [hStr] at hProj2
          dsimp only at hProj2 ⊢
          split_ifs at hProj2 with hH3 hInd
          simp only [hH3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hProj2
  rw [hExpEq, mem_dedupStrings]
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨pr, hPrMem1, hProj1Eq⟩)

private theorem mem_constrained_or_admissible_of_reviewed_not_ruledOut
    {dossiers : List PhilologicalDossier} {rid : String}
    (hRev : rid ∈ reviewedReadingIds dossiers)
    (hNotRo : rid ∉ ruledOutReadingIds dossiers) :
    rid ∈ constrainedReadingIds dossiers ∨ rid ∈ admissibleReadingIds dossiers := by
  unfold reviewedReadingIds at hRev
  obtain ⟨d, hd, hvMem⟩ := List.mem_flatMap.mp hRev
  obtain ⟨v, hv, hvEq⟩ := List.mem_filterMap.mp hvMem
  cases hSt : v.status with
  | unreviewed =>
    simp [hSt] at hvEq
  | linguisticallyRuledOut =>
    simp [hSt] at hvEq
    exfalso
    apply hNotRo
    unfold ruledOutReadingIds
    exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨v, hv, by simp [hSt, hvEq]⟩⟩
  | linguisticallyConstrained =>
    simp [hSt] at hvEq
    left
    unfold constrainedReadingIds readingIdsWithStatus
    exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨v, hv, by simp [hSt, hvEq]⟩⟩
  | linguisticallyAdmissible =>
    simp [hSt] at hvEq
    right
    unfold admissibleReadingIds readingIdsWithStatus
    exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨v, hv, by simp [hSt, hvEq]⟩⟩

/-- Admissibility soundness guarantee: whenever `compileProfileFromReadings`
returns `.ok p`, EVERY active reading in `p.activeReadings` satisfies
`profileReviewedAndAdmissibleStrict dossiers p.activeReadings = true` (strict
registry membership, zero ruled-out readings, and explicit Stage 1 review). -/
theorem compileProfileFromReadings_ok_admissible {pid lbl : String} {rids : List String}
    {dossiers : List PhilologicalDossier} {base p : InterpretationProfile}
    {h3Mode : Hinge3CalibrationMode} {reqH3 : Bool}
    {clauseMode : Hinge3ClauseAccountingMode}
    (h : compileProfileFromReadings pid lbl rids dossiers base h3Mode reqH3 clauseMode = .ok p) :
    profileReviewedAndAdmissibleStrict dossiers p.activeReadings = true := by
  unfold compileProfileFromReadings at h
  dsimp only at h
  obtain ⟨hRawEmpty, h⟩ := if_err_eq_ok h
  obtain ⟨hExpEmpty, h⟩ := if_err_eq_ok h
  obtain ⟨hUnrevEmpty, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, hOk⟩ := if_err_eq_ok h
  cases hOk
  have hAct : (finalizeHinge3Fields
      ((expandReadingsForCompilation rids).foldl applyRelationalReading
        ((expandReadingsForCompilation rids).foldl applyIndependentReading
          { base with profileId := pid, profileLabel := lbl, activeReadings := expandReadingsForCompilation rids }))
      (normalizeHinge3ClausesWithProjs (expandReadingsForCompilation rids)
        ((expandReadingsForCompilation rids).flatMap projectEntriesFast) h3Mode clauseMode)
      ((((expandReadingsForCompilation rids).flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).activeReadings = expandReadingsForCompilation rids :=
    (compilerPasses_fields (expandReadingsForCompilation rids) _).2.2
  rw [hAct]
  set expanded := expandReadingsForCompilation rids
  have hNotRoRaw : ∀ r ∈ rids,
      isStandardRuledOutFast r = false ∧
      (ruledOutReadingIds dossiers).contains r = false := by
    intro r hr
    cases hOr : (isStandardRuledOutFast r || (ruledOutReadingIds dossiers).contains r) with
    | false => exact Bool.or_eq_false_iff.mp hOr
    | true =>
      exfalso
      cases rids with
      | nil => cases hr
      | cons a tl =>
        cases tl with
        | nil =>
          have hra : r = a := List.mem_singleton.mp hr
          subst hra
          simp only [isRuledOutReading, hOr, ↓reduceIte, List.isEmpty_cons, Bool.not_false] at hRawEmpty
          exact nomatch hRawEmpty
        | cons b tl2 =>
          have hIn : r ∈ (a :: b :: tl2).filter (fun x =>
              isStandardRuledOutFast x || (ruledOutReadingIds dossiers).contains x) :=
            List.mem_filter.mpr ⟨hr, hOr⟩
          cases hFilt : (a :: b :: tl2).filter (fun x =>
              isStandardRuledOutFast x || (ruledOutReadingIds dossiers).contains x) with
          | nil => rw [hFilt] at hIn; cases hIn
          | cons _ _ =>
            simp only [hFilt, List.isEmpty_cons, Bool.not_false] at hRawEmpty
            exact nomatch hRawEmpty
  have hNotRoExp : ∀ r ∈ expanded,
      isStandardRuledOutFast r = false ∧
      (ruledOutReadingIds dossiers).contains r = false := by
    intro r hr
    by_cases hInRids : r ∈ rids
    · exact hNotRoRaw r hInRids
    · have hNotCont : rids.contains r = false := by
        cases hc : rids.contains r with
        | false => rfl
        | true => exact False.elim (hInRids (List.contains_iff_mem.mp hc))
      have hInAdded : r ∈ expanded.filter (fun rid => !rids.contains rid) :=
        List.mem_filter.mpr ⟨hr, by rw [hNotCont]; rfl⟩
      cases hOr : (isStandardRuledOutFast r || (ruledOutReadingIds dossiers).contains r) with
      | false => exact Bool.or_eq_false_iff.mp hOr
      | true =>
        exfalso
        cases hAdd : expanded.filter (fun rid => !rids.contains rid) with
        | nil => rw [hAdd] at hInAdded; cases hInAdded
        | cons _ _ =>
          simp only [hAdd, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hExpEmpty
          have hInFilt : r ∈ (expanded.filter (fun rid => !rids.contains rid)).filter (fun x =>
              isStandardRuledOutFast x || (ruledOutReadingIds dossiers).contains x) :=
            List.mem_filter.mpr ⟨hInAdded, hOr⟩
          rw [hAdd] at hInFilt
          cases hF : (_ :: _).filter (fun x =>
              isStandardRuledOutFast x || (ruledOutReadingIds dossiers).contains x) with
          | nil => rw [hF] at hInFilt; cases hInFilt
          | cons _ _ =>
            simp only [hF, List.isEmpty_cons, Bool.not_false] at hExpEmpty
            exact nomatch hExpEmpty
  have hUnrevNil : unreviewedTextReadings dossiers expanded = [] := by
    cases hu : unreviewedTextReadings dossiers expanded with
    | nil => rfl
    | cons _ _ => simp [hu] at hUnrevEmpty
  have hNonExemptProps : ∀ r ∈ expanded, isNonTextPremiseOrEmpirical r = false →
      isRegisteredReadingId r = true ∧ isNonTextRegistryNamespace r = false ∧
      (reviewedReadingIds dossiers).contains r = true := by
    intro r hr hNT
    unfold unreviewedTextReadings at hUnrevNil
    have hInNE : r ∈ expanded.filter (fun rid => !isNonTextPremiseOrEmpirical rid) :=
      List.mem_filter.mpr ⟨hr, by rw [hNT]; rfl⟩
    cases hNE : expanded.filter (fun rid => !isNonTextPremiseOrEmpirical rid) with
    | nil => rw [hNE] at hInNE; cases hInNE
    | cons _ _ =>
      simp only [hNE, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hUnrevNil
      have hPredFalse : (!isRegisteredReadingId r || isNonTextRegistryNamespace r ||
          !(reviewedReadingIds dossiers).contains r) = false := by
        cases hp : (!isRegisteredReadingId r || isNonTextRegistryNamespace r ||
            !(reviewedReadingIds dossiers).contains r) with
        | false => rfl
        | true =>
          have hMem : r ∈ (expanded.filter (fun rid => !isNonTextPremiseOrEmpirical rid)).filter
              (fun rid => !isRegisteredReadingId rid || isNonTextRegistryNamespace rid ||
                !(reviewedReadingIds dossiers).contains rid) :=
            List.mem_filter.mpr ⟨hInNE, hp⟩
          rw [hNE] at hMem
          rw [hUnrevNil] at hMem
          cases hMem
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hPredFalse
      exact ⟨hPredFalse.1.1, hPredFalse.1.2, hPredFalse.2⟩
  unfold profileReviewedAndAdmissibleStrict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun r hr => ?_
    cases hNT : isNonTextPremiseOrEmpirical r with
    | true => simp [isRegisteredReadingId, hNT]
    | false => exact (hNonExemptProps r hr hNT).1
  · refine List.all_eq_true.mpr fun r hr => ?_
    rw [(hNotRoExp r hr).1]
    rfl
  · refine List.all_eq_true.mpr fun r hr => ?_
    have hRoFalse := (hNotRoExp r hr).2
    simp only [hRoFalse, Bool.false_eq_true, ↓reduceIte]
    cases hNT : isNonTextPremiseOrEmpirical r with
    | true => simp
    | false =>
      obtain ⟨_, hNsFalse, hRevTrue⟩ := hNonExemptProps r hr hNT
      simp only [hNsFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hNotRoMem : r ∉ ruledOutReadingIds dossiers := fun hMem => by
        have hc := List.contains_iff_mem.mpr hMem
        rw [hRoFalse] at hc; exact nomatch hc
      have hConOrAdm := mem_constrained_or_admissible_of_reviewed_not_ruledOut
        (List.contains_iff_mem.mp hRevTrue) hNotRoMem
      unfold dossierOracleWithTables
      simp only [hRoFalse, Bool.false_eq_true, ↓reduceIte]
      rcases hConOrAdm with hCon | hAdm
      · have hConT : (constrainedReadingIds dossiers).contains r = true :=
          List.contains_iff_mem.mpr hCon
        simp only [hConT, ↓reduceIte]
      · have hAdmT : (admissibleReadingIds dossiers).contains r = true :=
          List.contains_iff_mem.mpr hAdm
        cases hConB : (constrainedReadingIds dossiers).contains r with
        | true => simp only [↓reduceIte]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hAdmT]

/-- Idempotence of `compileProfileFromReadings`: recompiling `p.activeReadings`
from the same `base`, `dossiers`, `h3Mode`, `reqH3`, and `clauseMode` reproduces
`p` identically. -/
theorem compileProfileFromReadings_idempotent {pid lbl : String} {rids : List String}
    {dossiers : List PhilologicalDossier} {base p : InterpretationProfile}
    {h3Mode : Hinge3CalibrationMode} {reqH3 : Bool}
    {clauseMode : Hinge3ClauseAccountingMode}
    (h : compileProfileFromReadings pid lbl rids dossiers base h3Mode reqH3 clauseMode = .ok p) :
    compileProfileFromReadings p.profileId p.profileLabel p.activeReadings
      dossiers base h3Mode reqH3 clauseMode = .ok p := by
  have hAdm := compileProfileFromReadings_ok_admissible h
  unfold compileProfileFromReadings at h
  dsimp only at h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨_, h⟩ := if_err_eq_ok h
  obtain ⟨hUnrev, h⟩ := if_err_eq_ok h
  obtain ⟨hSamePass, h⟩ := if_err_eq_ok h
  obtain ⟨hMutEx, h⟩ := if_err_eq_ok h
  obtain ⟨hReqCont, h⟩ := if_err_eq_ok h
  obtain ⟨hDouble, h⟩ := if_err_eq_ok h
  obtain ⟨hNeutral, h⟩ := if_err_eq_ok h
  obtain ⟨hPos, h⟩ := if_err_eq_ok h
  obtain ⟨hCons, hOk⟩ := if_err_eq_ok h
  cases hOk
  set expanded := expandReadingsForCompilation rids
  have hFields := compilerPasses_fields expanded
    { base with profileId := pid, profileLabel := lbl, activeReadings := expanded }
  have hId : (finalizeHinge3Fields
      (expanded.foldl applyRelationalReading (expanded.foldl applyIndependentReading
        { base with profileId := pid, profileLabel := lbl, activeReadings := expanded }))
      (normalizeHinge3ClausesWithProjs expanded (expanded.flatMap projectEntriesFast) h3Mode clauseMode)
      (((expanded.flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).profileId = pid := hFields.1
  have hLbl : (finalizeHinge3Fields
      (expanded.foldl applyRelationalReading (expanded.foldl applyIndependentReading
        { base with profileId := pid, profileLabel := lbl, activeReadings := expanded }))
      (normalizeHinge3ClausesWithProjs expanded (expanded.flatMap projectEntriesFast) h3Mode clauseMode)
      (((expanded.flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).profileLabel = lbl := hFields.2.1
  have hAct : (finalizeHinge3Fields
      (expanded.foldl applyRelationalReading (expanded.foldl applyIndependentReading
        { base with profileId := pid, profileLabel := lbl, activeReadings := expanded }))
      (normalizeHinge3ClausesWithProjs expanded (expanded.flatMap projectEntriesFast) h3Mode clauseMode)
      (((expanded.flatMap projectEntriesFast).filter isWeightedHinge3Projection).map
        (reweightHinge3Projection h3Mode))).activeReadings = expanded := hFields.2.2
  rw [hAct] at hAdm
  have hNotStdRoExp : ∀ r ∈ expanded, isStandardRuledOutFast r = false := by
    intro r hr
    unfold profileReviewedAndAdmissibleStrict at hAdm
    have hStd := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hAdm).1).2
    have hEntry := List.all_eq_true.mp hStd r hr
    cases h : isStandardRuledOutFast r <;> simp [h] at hEntry ⊢
  have hNotRoExp : ∀ r ∈ expanded, (ruledOutReadingIds dossiers).contains r = false := by
    intro r hr
    unfold profileReviewedAndAdmissibleStrict at hAdm
    have hRevAdm := (Bool.and_eq_true_iff.mp hAdm).2
    have hEntry := List.all_eq_true.mp hRevAdm r hr
    cases hRo : (ruledOutReadingIds dossiers).contains r with
    | false => rfl
    | true =>
      rw [hRo] at hEntry
      simp only [↓reduceIte] at hEntry
      exact nomatch hEntry
  have hRawExpEmpty :
      (match expanded with
       | [r] =>
         if isStandardRuledOutFast r || isRuledOutReading dossiers r then [r] else []
       | _ =>
         let roIds := ruledOutReadingIds dossiers
         expanded.filter (fun r => isStandardRuledOutFast r || roIds.contains r)).isEmpty = true := by
    cases hE : expanded with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil =>
        have haStd : isStandardRuledOutFast a = false := by
          apply hNotStdRoExp a; rw [hE]; exact List.mem_cons_self
        have ha : (ruledOutReadingIds dossiers).contains a = false := by
          apply hNotRoExp a; rw [hE]; exact List.mem_cons_self
        dsimp only
        rw [isRuledOutReading, haStd, ha]
        rfl
      | cons b tl2 =>
        have hFiltNil : (a :: b :: tl2).filter (fun x =>
            isStandardRuledOutFast x || (ruledOutReadingIds dossiers).contains x) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hxStd : isStandardRuledOutFast x = false := by
            apply hNotStdRoExp x; rw [hE]; exact hx
          have hxFalse : (ruledOutReadingIds dossiers).contains x = false := by
            apply hNotRoExp x; rw [hE]; exact hx
          rw [hxStd, hxFalse]
          decide
        dsimp only
        rw [hFiltNil]
        rfl
  have hIdemp : expandReadingsForCompilation expanded = expanded :=
    expandReadingsForCompilation_idempotent rids
  have hAddedNil : expanded.filter (fun rid => !expanded.contains rid) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rw [List.contains_iff_mem.mpr hx]
    decide
  rw [hId, hLbl, hAct]
  unfold compileProfileFromReadings
  dsimp only
  simp only [hRawExpEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hIdemp, hAddedNil, List.isEmpty_nil, hUnrev, hSamePass, hMutEx, hReqCont,
    hDouble, hNeutral, hPos, hCons]

/-- Idempotence of certified compilation: any profile produced by
`compileCertifiedProfileFromReadings` recompiles identically through
`compileCertifiedProfileFromReadings` on its `activeReadings` and therefore
always passes `profileNumericallyAttested p dossiers true = true`. -/
theorem compileCertifiedProfileFromReadings_idempotent {pid lbl : String} {rids : List String}
    {dossiers : List PhilologicalDossier} {p : InterpretationProfile}
    {h3Mode : Hinge3CalibrationMode} {clauseMode : Hinge3ClauseAccountingMode}
    (h : compileCertifiedProfileFromReadings pid lbl rids dossiers h3Mode clauseMode = .ok p) :
    compileCertifiedProfileFromReadings p.profileId p.profileLabel p.activeReadings
      dossiers p.hinge3CalibrationMode p.hinge3ClauseAccountingMode = .ok p ∧
    profileNumericallyAttested p dossiers true = true := by
  unfold compileCertifiedProfileFromReadings at h
  dsimp only at h
  obtain ⟨hDossNonEmpty, h⟩ := if_err_eq_ok h
  obtain ⟨hContestedOk, hComp⟩ := if_err_eq_ok h
  have hIdempComp := compileProfileFromReadings_idempotent hComp
  have hCompCopy := hComp
  unfold compileProfileFromReadings at hCompCopy
  dsimp only at hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hCompCopy⟩ := if_err_eq_ok hCompCopy
  obtain ⟨_, hOk⟩ := if_err_eq_ok hCompCopy
  have hAct : p.activeReadings = expandReadingsForCompilation rids := by
    cases hOk
    exact (compilerPasses_fields (expandReadingsForCompilation rids) _).2.2
  have hMode : p.hinge3CalibrationMode = h3Mode := by
    cases hOk; rfl
  have hClauseMode : p.hinge3ClauseAccountingMode = clauseMode := by
    cases hOk; rfl
  have hCertIdemp :
      compileCertifiedProfileFromReadings p.profileId p.profileLabel p.activeReadings
        dossiers p.hinge3CalibrationMode p.hinge3ClauseAccountingMode = .ok p := by
    unfold compileCertifiedProfileFromReadings
    dsimp only
    rw [hMode, hClauseMode, hAct, expandReadingsForCompilation_idempotent rids]
    simp only [hDossNonEmpty, Bool.false_eq_true, ↓reduceIte, hContestedOk]
    rw [← hAct]
    exact hIdempComp
  refine ⟨hCertIdemp, ?_⟩
  unfold profileNumericallyAttested
  simp [hDossNonEmpty, hCertIdemp]

/-- Master Certified Evaluation Theorem: EVERY `cp : CertifiedProfile` (for ANY
non-empty `cp.dossiers`, any `h3Mode`, and any `clauseMode`) ALWAYS passes
`evaluateCertifiedProfile cp` with `isPhilologicallyAdmissible = true`,
`isReadingConsistent = true`, and all 13 evaluated axis verdicts. -/
theorem evaluateCertifiedProfile_passes (cp : CertifiedProfile) :
    (evaluateCertifiedProfile cp).isPhilologicallyAdmissible = true ∧
    (evaluateCertifiedProfile cp).isReadingConsistent = true ∧
    (evaluateCertifiedProfile cp).verdicts.length = 13 := by
  have hCert := cp.certified
  have hAtt := (compileCertifiedProfileFromReadings_idempotent hCert).2
  unfold compileCertifiedProfileFromReadings at hCert
  dsimp only at hCert
  obtain ⟨_, hCert⟩ := if_err_eq_ok hCert
  obtain ⟨_, hComp⟩ := if_err_eq_ok hCert
  have hAdm := compileProfileFromReadings_ok_admissible hComp
  have hCons := (compileProfileFromReadings_ok_consistent hComp).1
  unfold evaluateCertifiedProfile evaluateProfile
  simp only [hAdm, hCons, hAtt, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, rfl⟩

/-! ## The Seven Standard Declarative Profiles

Every standard profile is defined purely by its primary-source reading list
(`StandardProfileSpec`) and compiled end-to-end from `neutralCalibrationBase`
through `compileProfileFromReadings` (verified by `standardProfileSpecs_compile_ok`).

Crucial anti-inflation design on Hinge 3:
- All 7 standard profiles are verified by `standardProfiles_declare_contested_hinge3_sayings`
  to declare an explicit reading for EVERY contested subordination/limitation
  saying (`Mark 13:32`, `Matt 24:36`, `John 14:28`), and NONE may use the
  silent `R.PREM.H3.NEUTRAL_BITS` loophole.
- Consequently, `baselineRestorativeDDF` explicitly activates the Creator
  kenotic/economic readings (`creatorContestedHinge3Readings`), paying the full
  `+3`-bit two-natures coding penalty (`÷ 8`) alongside `Rev 5` and `Pliny`
  corporate worship. That yields shipped posterior odds of `~45,229.49 : 1`
  (raw prerogative BF `~361,835.94 : 1` under the monotone copy-star aggregator)
  rather than an inflated silent `0`-bit figure!
-/

/-- Declarative specification of a standard worldview/reading profile defined
solely by its declared primary-source and premise reading list (never hand-coded
parameter overrides). -/
structure StandardProfileSpec where
  /-- Unique profile identifier. -/
  profileId : String
  /-- Human-readable label shown in reports. -/
  profileLabel : String
  /-- Raw primary-source and premise reading IDs passed to `compileProfileFromReadings`. -/
  declaredReadings : List String
  deriving DecidableEq, Repr, Inhabited

/-- Shared core primary-source readings bridged live through `ReadingBridge`
across Ontology Ground (`Gen 1:1-3`), Modal Creation (Al-Ghazali willed
beginning), Personal Identity (`1 Cor 15`), Testimony Dependence (Honore 1968
`.constrains` copy-discounting), and AI Standing (Bodien 2024 CMD `.constrains`). -/
private def sharedCoreAxisReadings : List String :=
  [ "R.OT.GEN.1.1-3.EX_NIHILO"
  , "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"
  , "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"
  , "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE"
  , "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"
  ]

/-- Explicit Creator-side Hinge 3 cell readings (Cell 1 + `Rev 5` + `Pliny`):
declares all three contested subordination/limitation sayings under the
kenotic/economic reading (paying the explicit `+3`-bit two-natures coding charge)
alongside `Rev 5` and `Pliny` corporate worship, compiling to `~45,229.49 : 1`
posterior odds under the monotone copy-star aggregator. -/
private def creatorContestedHinge3Readings : List String :=
  [ "R.SYN.MARK.13.32.KENOSIS"
  , "R.SYN.MATT.24.36.KENOSIS"
  , "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
  , "R.ER.REV5.JOINT_COSMIC_WORSHIP"
  , "R.HIS.PLINY.DIVINE_WORSHIP"
  ]

/-- Standard Profile 1 readings (`baselineRestorativeDDF`): personal source on
Hinge 1, mortal-marginal Hinge 2, Creator Cell 1 + worship (`+3` bits,
`~45,229.49 : 1`) on Hinge 3, universal restorative `uniformCap 1/2` (`permitsSeal = false`)
on Hinge 4, positive lawful-order reserve (`1/2`) on Hinge 5, strengthened
safeguarding, and bearer-floor allocation. -/
def baselineRestorativeReadings : List String :=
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
  ] ++ creatorContestedHinge3Readings ++ sharedCoreAxisReadings

/-- Standard Profile 2 readings (`conditionalistHardeningDDF`): keeps baseline
except replacing the explicit scalar margin with `Matt 10:28` voluntary
conditional cessation (`hinge4PermitsSeal = true`, `.voluntaryOnly`). -/
def conditionalistHardeningReadings : List String :=
  [ "R.OT.EXOD.3.14.ASEITY"
  , "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
  , "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
  , "R.ER.COL1.CREATOR_SUPREMACY"
  , "R.GA.JOHN1.CREATOR_LOGOS"
  , "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
  , "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
  , "R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"
  , "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"
  , "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
  , "R.OT.GEN.1.26-28.SHARED_IMAGE"
  ] ++ creatorContestedHinge3Readings ++ sharedCoreAxisReadings

/-- Standard Profile 3 readings (`commissionedAgentRival`): reads `Col 1`,
`John 1`, `Heb 1`, `Mark 13:32`, `Matt 24:36`, `John 14`, and `Pliny` on the
commissioned-agent side at neutral `0`-bit coding (without double-charging the
Creator a `+3`-bit incarnation clause while scoring all three contested sayings
on the Agent side), flipping Hinge 3 cleanly to `.commissionedAgentFavored`. -/
def commissionedAgentRivalReadings : List String :=
  [ "R.OT.EXOD.3.14.ASEITY"
  , "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
  , "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
  , "R.ER.COL1.WISDOM_FIRST_AGENT"
  , "R.GA.JOHN1.COMMISSIONED_AGENT"
  , "R.ER.HEB1.APPOINTED_EXALTED_HEIR"
  , "R.SYN.MARK.13.32.AGENT"
  , "R.SYN.MATT.24.36.AGENT"
  , "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"
  , "R.HIS.PLINY.EXALTED_AGENT"
  , "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
  , "R.PREMX.H4.SCALAR_MARGIN"
  , "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"
  , "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
  , "R.OT.GEN.1.26-28.SHARED_IMAGE"
  ] ++ sharedCoreAxisReadings

/-- Standard Profile 4 readings (`axiarchicImpersonalRival`): replaces `Exod 3:14`
personal aseity with `R.PREMX.H1.PRIMITIVE_GROUND`, flipping Hinge 1 to
`.localAgentKeepsPledge` while keeping all other axes aligned for controlled contrast. -/
def axiarchicImpersonalRivalReadings : List String :=
  [ "R.PREMX.H1.PRIMITIVE_GROUND"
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
  ] ++ creatorContestedHinge3Readings ++ sharedCoreAxisReadings

/-- Standard Profile 5 readings (`selectivePreventionCollapse`): replaces
positive lawful-order reserve on Hinge 5 with zero-reserve selective prevention
(`R.EMP.BENTON.SELECTIVE_PREVENTION_COLLAPSE`), flipping Hinge 5 to
`.selectivePreventionCollapsesTowardZero`. -/
def selectivePreventionCollapseReadings : List String :=
  [ "R.OT.EXOD.3.14.ASEITY"
  , "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
  , "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
  , "R.ER.COL1.CREATOR_SUPREMACY"
  , "R.GA.JOHN1.CREATOR_LOGOS"
  , "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
  , "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
  , "R.PREMX.H4.SCALAR_MARGIN"
  , "R.EMP.BENTON.SELECTIVE_PREVENTION_COLLAPSE"
  , "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"
  , "R.OT.GEN.1.26-28.SHARED_IMAGE"
  ] ++ creatorContestedHinge3Readings ++ sharedCoreAxisReadings

/-- Standard Profile 6 readings (`staticComplianceGovernance`): replaces
strengthened safeguarding with the universal-confrontation static-check reading
(`R.GA.MATT18.15.UNIVERSAL_CONFRONTATION_MISREADING`), flipping Safeguarding to
`.staticComplianceExposesCountermodels`. -/
def staticComplianceGovernanceReadings : List String :=
  [ "R.OT.EXOD.3.14.ASEITY"
  , "R.OT.PS.22.1-2.UNANSWERED_ADDRESS"
  , "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS"
  , "R.ER.COL1.CREATOR_SUPREMACY"
  , "R.GA.JOHN1.CREATOR_LOGOS"
  , "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
  , "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
  , "R.PREMX.H4.SCALAR_MARGIN"
  , "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"
  , "R.GA.MATT18.15.UNIVERSAL_CONFRONTATION_MISREADING"
  , "R.OT.GEN.1.26-28.SHARED_IMAGE"
  ] ++ creatorContestedHinge3Readings ++ sharedCoreAxisReadings

/-- Standard Profile 7 readings (`aggregateUtilitarianAllocation`): replaces
`Gen 1:26-28` shared-image bearer floors with Bentham/Mill anonymous aggregate
utility (`R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST`), flipping Allocation to
`.aggregateMaximumCanLeaveBearerUnrepaired`. -/
def aggregateUtilitarianAllocationReadings : List String :=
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
  , "R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST"
  ] ++ creatorContestedHinge3Readings ++ sharedCoreAxisReadings

/-- Ordered list of all 7 declarative standard profile specifications. -/
def standardProfileSpecs : List StandardProfileSpec :=
  [ ⟨"baselineRestorativeDDF", "Restorative DDF", baselineRestorativeReadings⟩
  , ⟨"conditionalistHardeningDDF", "DDF Conditionalist Voluntary-Cessation Profile", conditionalistHardeningReadings⟩
  , ⟨"commissionedAgentRival", "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)", commissionedAgentRivalReadings⟩
  , ⟨"axiarchicImpersonalRival", "Local-restorer scenario with a separate personal-creator comparison", axiarchicImpersonalRivalReadings⟩
  , ⟨"selectivePreventionCollapse", "Selective prevention with zero reserve", selectivePreventionCollapseReadings⟩
  , ⟨"staticComplianceGovernance", "Safeguarding under the twelve static checks", staticComplianceGovernanceReadings⟩
  , ⟨"aggregateUtilitarianAllocation", "Allocation by anonymous total welfare", aggregateUtilitarianAllocationReadings⟩
  ]

/-- Compile a `StandardProfileSpec` from `neutralCalibrationBase` directly
through the live Stage 1 `standardPhilologyDossiers` gate and mandatory
contested-sayings + anti-double-charge checks (the fallback branch is proved
unreachable for all 7 standard specs by `standardProfileSpecs_compile_ok`). -/
private def compileSpec (spec : StandardProfileSpec) : InterpretationProfile :=
  match compileProfileFromReadings spec.profileId spec.profileLabel spec.declaredReadings
      standardPhilologyDossiers neutralCalibrationBase with
  | .ok p => p
  | .error _ => neutralCalibrationBase

/-- Any `StandardProfileSpec` whose compilation succeeds produces a consistent
profile with matching `profileId`. -/
theorem compileSpec_consistent_of_ok (spec : StandardProfileSpec)
    (h : (compileProfileFromReadings spec.profileId spec.profileLabel spec.declaredReadings
      standardPhilologyDossiers neutralCalibrationBase).isOk) :
    profileReadingsConsistent (compileSpec spec) = true ∧ (compileSpec spec).profileId = spec.profileId := by
  unfold compileSpec
  cases hc : compileProfileFromReadings spec.profileId spec.profileLabel spec.declaredReadings
      standardPhilologyDossiers neutralCalibrationBase with
  | error e => rw [hc] at h; cases h
  | ok p => exact compileProfileFromReadings_ok_consistent hc

/-- Shipped baseline restorative DDF profile compiled directly from
`baselineRestorativeReadings` (`hinge3ExtraBits = +3`, explicit contested sayings
declared, compiled Hinge 3 posterior odds `~45,229.49 : 1`). -/
def baselineRestorativeDDF : InterpretationProfile :=
  compileSpec ⟨"baselineRestorativeDDF", "Restorative DDF", baselineRestorativeReadings⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
/-- Exact closed-form reduction of `baselineRestorativeDDF` proving every
compiled field (including `hinge3ExtraBits = 3` and exact monotone copy-star
`hinge3PrerogativeBF = 10774471051662244044102796332023723655639733154388930771430988548342869427650253 / 29777227182523189633577969836100472355562235702285660062381066635506250000`,
giving `~45,229.49 : 1` after dividing by `2^3 = 8`), so downstream perturbation
proofs avoid re-running the compiler repeatedly. -/
theorem baselineRestorativeDDF_eq_calibrated :
    baselineRestorativeDDF =
      { profileId := "baselineRestorativeDDF"
        profileLabel := "Restorative DDF"
        activeReadings := expandReadingsForCompilation baselineRestorativeReadings
        hinge1Owner := .personalSource
        hinge2Mode := .mortalMarginal
        hinge2ObservedCostRatio := 1
        hinge2SightingRatio := 2
        hinge2ResolutionFactor := 1
        hinge3ExtraBits := 3
        hinge3CosmoBF := 1
        hinge3MiracleBF := 1
        hinge3PrerogativeBF :=
          10774471051662244044102796332023723655639733154388930771430988548342869427650253 /
            29777227182523189633577969836100472355562235702285660062381066635506250000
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
        signChannelBF := none
        hinge3CalibrationMode := .standard
        hinge3CodeFamily := .flatTwoBitSwitch
        hinge3CreatorGrossBits := 15
        hinge3AgentGrossBits := 12 } := by
  decide +kernel

/-- Compiled Standard Profile 2: DDF with voluntary conditional cessation on Hinge 4. -/
def conditionalistHardeningDDF : InterpretationProfile :=
  compileSpec ⟨"conditionalistHardeningDDF", "DDF Conditionalist Voluntary-Cessation Profile", conditionalistHardeningReadings⟩

/-- Compiled Standard Profile 3: Commissioned-agent rival flipping Hinge 3 to Agent
without double-charging the Creator a `+3`-bit incarnation clause. -/
def commissionedAgentRival : InterpretationProfile :=
  compileSpec ⟨"commissionedAgentRival", "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)", commissionedAgentRivalReadings⟩

/-- Compiled Standard Profile 4: Axiarchic / local-restorer rival flipping Hinge 1. -/
def axiarchicImpersonalRival : InterpretationProfile :=
  compileSpec ⟨"axiarchicImpersonalRival", "Local-restorer scenario with a separate personal-creator comparison", axiarchicImpersonalRivalReadings⟩

/-- Compiled Standard Profile 5: Zero-reserve selective prevention flipping Hinge 5. -/
def selectivePreventionCollapse : InterpretationProfile :=
  compileSpec ⟨"selectivePreventionCollapse", "Selective prevention with zero reserve", selectivePreventionCollapseReadings⟩

/-- Compiled Standard Profile 6: Twelve static safeguarding checks exposing countermodels. -/
def staticComplianceGovernance : InterpretationProfile :=
  compileSpec ⟨"staticComplianceGovernance", "Safeguarding under the twelve static checks", staticComplianceGovernanceReadings⟩

/-- Compiled Standard Profile 7: Anonymous aggregate-welfare utilitarian allocation. -/
def aggregateUtilitarianAllocation : InterpretationProfile :=
  compileSpec ⟨"aggregateUtilitarianAllocation", "Allocation by anonymous total welfare", aggregateUtilitarianAllocationReadings⟩

/-- All 7 compiled standard profiles in canonical reporting order. -/
def standardProfiles : List InterpretationProfile :=
  [baselineRestorativeDDF, conditionalistHardeningDDF, commissionedAgentRival,
   axiarchicImpersonalRival, selectivePreventionCollapse, staticComplianceGovernance,
   aggregateUtilitarianAllocation]

/-- Evaluate all 7 standard profiles against Stage 1 philology dossiers
(defaulting to `standardPhilologyDossiers`). -/
def evaluateAllStandardProfiles
    (dossiers : List PhilologicalDossier := standardPhilologyDossiers) : List ProfileEvaluation :=
  standardProfiles.map (fun p => evaluateProfile p dossiers)

private def Hinge1OwnerMode.setting : Hinge1OwnerMode → String
  | .personalSource => "personalSource"
  | .localImpersonalAgent => "localImpersonalAgent"
  | .noCrossDeathRestorer => "noCrossDeathRestorer"
  | .undetermined => "undetermined"

private def SafeguardingMode.setting : SafeguardingMode → String
  | .staticTwelveOnly => "staticTwelveOnly"
  | .strengthenedSuite => "strengthenedSuite"
  | .undetermined => "undetermined"

private def AllocationRule.setting : AllocationRule → String
  | .aggregateSumOnly => "aggregateSumOnly"
  | .bearerFloorPreserving => "bearerFloorPreserving"
  | .undetermined => "undetermined"

private def OntologyGroundMode.setting : OntologyGroundMode → String
  | .wellFoundedGround => "wellFoundedGround"
  | .bruteOrRegress => "bruteOrRegress"
  | .undetermined => "undetermined"

private def ModalCreationMode.setting : ModalCreationMode → String
  | .creativeFreedomL0 => "creativeFreedomL0"
  | .globalCollapseL4 => "globalCollapseL4"
  | .undetermined => "undetermined"

private def IdentityContinuityMode.setting : IdentityContinuityMode → String
  | .numericalContinuity => "numericalContinuity"
  | .qualitativeReplica => "qualitativeReplica"
  | .undetermined => "undetermined"

private def TestimonyDependenceMode.setting : TestimonyDependenceMode → String
  | .latentCopyMix => "latentCopyMix"
  | .independentWitnesses => "independentWitnesses"
  | .undetermined => "undetermined"

private def AIStandingMode.setting : AIStandingMode → String
  | .openStanding => "openStanding"
  | .behavioralSufficiency => "behavioralSufficiency"
  | .undetermined => "undetermined"

/-- Run the same evaluators on baseline and modified profiles, separating
status flips from quantitative/diagnostic readout shifts. -/
private def sensitivityRow (base : InterpretationProfile) (id parameter : String) (setting : InterpretationProfile → String)
    (modified : InterpretationProfile)
    (pairs : List (ComputedVerdict × ComputedVerdict) :=
      profileEvaluators.map fun evaluate => (evaluate base, evaluate modified)) : SensitivityRow :=
  let (statusChanged, statusSame) := pairs.partition fun (before, after) => before.status != after.status
  let (numericOnly, fullyInvariant) := statusSame.partition fun (before, after) =>
    before.numericSummary != after.numericSummary
  let summary :=
    if statusChanged.isEmpty && numericOnly.isEmpty then
      s!"All {fullyInvariant.length} axes retain their baseline status and quantitative readout."
    else if statusChanged.isEmpty then
      "All statuses agree. Quantitative readout changes on: " ++
      String.intercalate "; " (numericOnly.map fun (b, a) =>
        s!"{b.axis} ({b.numericSummary} -> {a.numericSummary})") ++ "."
    else
      String.intercalate " " (statusChanged.map fun (before, after) =>
        s!"{before.axis} changes from {before.status.code} to {after.status.code}.")
  { perturbationId := id
    changedParameter := parameter
    fromValue := setting base
    toValue := setting modified
    affectedAxes := statusChanged.map fun pair => pair.1.axis
    changedNumericAxes := numericOnly.map fun pair => pair.1.axis
    invariantAxes := fullyInvariant.map fun pair => pair.1.axis
    summary := summary }

private def sensitivityRowWithBase (base : InterpretationProfile) (baseVerdicts : List ComputedVerdict)
    (id parameter : String) (setting : InterpretationProfile → String)
    (modified : InterpretationProfile) : SensitivityRow :=
  sensitivityRow base id parameter setting modified
    (baseVerdicts.zip (profileEvaluators.map fun evaluate => evaluate modified))

private theorem sensitivityRowWithBase_eq (base modified : InterpretationProfile) (id parameter : String)
    (setting : InterpretationProfile → String) :
    sensitivityRowWithBase base (profileEvaluators.map fun evaluate => evaluate base)
      id parameter setting modified = sensitivityRow base id parameter setting modified := by
  unfold sensitivityRowWithBase
  rw [List.zip_map']

/-- Build the 22-perturbation single-axis sensitivity matrix around `base`
(precomputing baseline verdicts once for speed). -/
private def profileSensitivityMatrix (base : InterpretationProfile) : List SensitivityRow :=
  let baseVerdicts := profileEvaluators.map fun evaluate => evaluate base
  let row := sensitivityRowWithBase base baseVerdicts
  [row "local-owner" "hinge1Owner" (fun p => p.hinge1Owner.setting)
      { base with hinge1Owner := .localImpersonalAgent },
   row "agentless-selector" "hinge1Owner" (fun p => p.hinge1Owner.setting)
      { base with hinge1Owner := .noCrossDeathRestorer },
   row "adverse-mortal-cost" "hinge2ObservedCostRatio" (fun p => formatRat p.hinge2ObservedCostRatio)
      { base with hinge2Mode := .adverseMortal, hinge2ObservedCostRatio := 1 / 2 },
   row "neutral-sighting" "hinge2SightingRatio" (fun p => formatRat p.hinge2SightingRatio)
      { base with hinge2SightingRatio := 1 },
   row "nineteen-extra-bits" "hinge3ExtraBits" (fun p => toString p.hinge3ExtraBits)
      { base with hinge3ExtraBits := 19 },
   row "subordination-counter-evidence" "hinge3PrerogativeBF" (fun p => formatRat p.hinge3PrerogativeBF)
      { base with hinge3PrerogativeBF := empiricalClassLR .subordinationOrLimitation },
   row "neutral-prerogative" "hinge3PrerogativeBF" (fun p => formatRat p.hinge3PrerogativeBF)
      { base with hinge3PrerogativeBF := 1 },
   row "unrestricted-seals-disabled" "hinge4SealPolicy" (fun p => p.hinge4SealPolicy.setting)
      { base with hinge4SealPolicy := .unrestrictedSeals },
   row "unrestricted-seals-enabled" "hinge4SealPolicy+permitsSeal"
      (fun p => s!"{p.hinge4SealPolicy.setting}, permits={p.hinge4PermitsSeal}")
      { base with hinge4SealPolicy := .unrestrictedSeals, hinge4PermitsSeal := true },
   row "permit-voluntary-seal" "hinge4PermitsSeal" (fun p => toString p.hinge4PermitsSeal)
      { base with hinge4PermitsSeal := true },
   row "hardening" "hinge4Dynamics" (fun p => p.hinge4Dynamics.setting)
      { base with hinge4Dynamics := .hardeningAfter 3 },
   row "oscillation" "hinge4Dynamics" (fun p => p.hinge4Dynamics.setting)
      { base with hinge4Dynamics := .unboundedOscillation },
   row "single-disclosure-two-outcome" "hinge4Dynamics" (fun p => p.hinge4Dynamics.setting)
      { base with hinge4Dynamics := .singleDisclosureTwoOutcome },
   row "zero-reserve" "hinge5ReserveWeight" (fun p => formatRat p.hinge5ReserveWeight)
      { base with hinge5Mode := .selectivePreventionZero, hinge5ReserveWeight := 0 },
   row "longer-pain-panel" "hinge5AnimalEpisodes" (fun p => toString p.hinge5AnimalEpisodes)
      { base with hinge5AnimalEpisodes := 20 },
   row "static-checks" "safeguarding" (fun p => p.safeguarding.setting)
      { base with safeguarding := .staticTwelveOnly },
   row "anonymous-sum" "allocation" (fun p => p.allocation.setting)
      { base with allocation := .aggregateSumOnly },
   row "infinite-regress" "ontologyGround" (fun p => p.ontologyGround.setting)
      { base with ontologyGround := .bruteOrRegress },
   row "modal-collapse-l4" "modalCreation" (fun p => p.modalCreation.setting)
      { base with modalCreation := .globalCollapseL4 },
   row "qualitative-replica" "identityContinuity" (fun p => p.identityContinuity.setting)
      { base with identityContinuity := .qualitativeReplica },
   row "independent-witnesses" "testimonyDependence" (fun p => p.testimonyDependence.setting)
      { base with testimonyDependence := .independentWitnesses },
   row "behavioral-sufficiency" "aiStanding" (fun p => p.aiStanding.setting)
      { base with aiStanding := .behavioralSufficiency }]

/-- Compute the 22-row perturbation sensitivity matrix around `baselineRestorativeDDF`. -/
def computeSensitivityMatrix : List SensitivityRow :=
  profileSensitivityMatrix baselineRestorativeDDF

/-! ## Soundness and Boundary Theorems

Every evaluator verdict in `LogicEngine` is formally tied back to the underlying
domain mathematics, probability theory, and comparative worldview theorems below.
-/

open DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example in
/-- Hinge 1 soundness: switching `.personalSource` to `.localImpersonalAgent`
changes the engine verdict while preserving the exact same observed archive. -/
theorem hinge1_shared_record_distinct_performers (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true) :
    (evalHinge1 { p with hinge1Owner := .personalSource }).status ≠
      (evalHinge1 { p with hinge1Owner := .localImpersonalAgent }).status ∧
    FairMenu.record personal .restored = FairMenu.record impersonal .restored ∧
    FairMenu.KeepsPledge personal .restored none ∧
      FairMenu.KeepsPledge impersonal .restored (some true) := by
  obtain ⟨_, _, common, localKept, sourceKept, _⟩ := FairMenu.fair_menu_axiarchy_vs_personal_fidelity
  have hDom1 : profileDomainsValid { p with hinge1Owner := .personalSource } = true := hValid
  have hDom2 : profileDomainsValid { p with hinge1Owner := .localImpersonalAgent } = true := hValid
  exact ⟨by simp [evalHinge1, hDom1, hDom2, verdict], common.symm, sourceKept, localKept⟩

open MeasureTheory DDF.Hinges.EvidentialHorrorAndHiddennessHinge in
/-- Hinge 2 soundness: under an explicit `.observedResolutionQuery`, `evalHinge2`
returns `.resolutionOffsetsCost` iff the true measure-theoretic joint likelihood
ratio `likelihoodRatio G N (cost ∩ resolved)` reaches at least `1`. -/
theorem hinge2_resolution_verdict_iff (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (hCal : p.hinge2Mode = .observedResolutionQuery)
    (hCostPos : 0 < p.hinge2ObservedCostRatio)
    (hResNonneg : 0 ≤ p.hinge2ResolutionFactor)
    (hSightNonneg : 0 ≤ p.hinge2SightingRatio)
    {Ω : Type*} [MeasurableSpace Ω]
    (G N : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure N] (cost resolved : Observation Ω)
    (live : 0 < G.real cost.event) (support : 0 < N.real (cost.event ∩ resolved.event))
    (penalty : N.real cost.event / G.real cost.event = (p.hinge2ObservedCostRatio⁻¹ : ℝ))
    (resolution : stepRatio G N cost.event resolved.event = (p.hinge2ResolutionFactor : ℝ)) :
    (evalHinge2 p).status = .resolutionOffsetsCost ↔
      1 ≤ likelihoodRatio G N (cost.event ∩ resolved.event) support := by
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  have hInv : ¬(p.hinge2ObservedCostRatio ≤ 0 || p.hinge2ResolutionFactor < 0 || p.hinge2SightingRatio < 0) = true := by
    simp [not_le.mpr hCostPos, not_lt.mpr hResNonneg, not_lt.mpr hSightNonneg]
  have offset : (evalHinge2 p).status = .resolutionOffsetsCost ↔ 1 ≤ hinge2CombinedFactor p := by
    unfold evalHinge2
    rw [hFlag, hCal]
    simp only [Bool.false_eq_true, ↓reduceIte, hInv, hValid, Bool.not_true]
    by_cases h : 1 ≤ hinge2CombinedFactor p <;> simp [verdict, h]
  have threshold : 1 ≤ hinge2CombinedFactor p ↔ p.hinge2ObservedCostRatio⁻¹ ≤ p.hinge2ResolutionFactor := by
    unfold hinge2CombinedFactor
    have hCostPos' : (0 : Rat) < p.hinge2ObservedCostRatio := hCostPos
    constructor
    · intro h
      have h1 : p.hinge2ObservedCostRatio⁻¹ * 1 ≤ p.hinge2ObservedCostRatio⁻¹ * (p.hinge2ObservedCostRatio * p.hinge2ResolutionFactor) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hCostPos'.le)
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hCostPos'.ne', one_mul] at h1
      exact h1
    · intro h
      have h1 : p.hinge2ObservedCostRatio * p.hinge2ObservedCostRatio⁻¹ ≤ p.hinge2ObservedCostRatio * p.hinge2ResolutionFactor :=
        mul_le_mul_of_nonneg_left h hCostPos'.le
      rw [mul_inv_cancel₀ hCostPos'.ne'] at h1
      exact h1
  rw [offset, threshold, resolution_offsets_cost_iff G N cost resolved live support, penalty, resolution]
  norm_cast

open DDF.Hinges.CreatorVsCommissionedAgentHinge in
/-- Hinge 3 formula soundness: for any non-sentinel profile (`hValid`),
`evalHinge3 p` never emits `.inconsistentProfile` and the executable rational
`hinge3PosteriorOdds p` casts identically to the real-valued theoretical
`signedOdds I L D`. -/
theorem evalHinge3_odds_matches_formula (p : InterpretationProfile)
    (hValid : p.isUnsatOrInvalid = false) {ι : Type*}
    (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι)
    (bits : p.hinge3ExtraBits = (L.creatorBits : Int) - L.agentBits)
    (cosmo : (p.hinge3CosmoBF : ℝ) = BF_cosmo I)
    (miracle : (p.hinge3MiracleBF : ℝ) = BF_miracle I)
    (prerogative : (p.hinge3PrerogativeBF : ℝ) = prerogativeBF I D) :
    (evalHinge3 p).status ≠ .inconsistentProfile ∧
    (hinge3PosteriorOdds p : ℝ) = signedOdds I L D := by
  refine ⟨?_, ?_⟩
  · unfold evalHinge3
    rw [hValid]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [verdict]
  · rw [signedOdds_eq]
    simp only [hinge3PosteriorOdds, signedTwoPow, Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat,
      cosmo, miracle, prerogative, bits, neg_sub, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast, mul_div_assoc]

/-- Hinge 3 trichotomy soundness: for any non-sentinel profile (`hValid`) with
strictly positive evidence factors, `evalHinge3` partitions posterior odds
cleanly into `> 1` (`.creatorFavored`), `= 1` (`.tied`), and `< 1`
(`.commissionedAgentFavored`). -/
theorem evalHinge3_status_iff (p : InterpretationProfile)
    (hValid : p.isUnsatOrInvalid = false)
    (hCosmo : 0 < p.hinge3CosmoBF) (hMiracle : 0 < p.hinge3MiracleBF)
    (hPrerog : 0 < p.hinge3PrerogativeBF) :
    ((evalHinge3 p).status = .creatorFavored ↔ 1 < hinge3PosteriorOdds p) ∧
    ((evalHinge3 p).status = .tied ↔ hinge3PosteriorOdds p = 1) ∧
    ((evalHinge3 p).status = .commissionedAgentFavored ↔ hinge3PosteriorOdds p < 1) := by
  have hOk : ¬(p.hinge3CosmoBF ≤ 0 || p.hinge3MiracleBF ≤ 0 || p.hinge3PrerogativeBF ≤ 0) = true := by
    simp [not_le.mpr hCosmo, not_le.mpr hMiracle, not_le.mpr hPrerog]
  unfold evalHinge3
  rw [hValid]
  simp only [Bool.false_eq_true, ↓reduceIte, hOk]
  rcases lt_trichotomy (hinge3PosteriorOdds p) 1 with low | tie | high
  · simp [verdict, low, low.ne, not_lt_of_ge low.le]
  · simp [verdict, tie]
  · simp [verdict, high, high.ne', not_lt_of_ge high.le]

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge in
/-- Hinge 4 soundness (unrestricted seals): permitting unrestricted seals in a
repeated-invitation dynamics triggers `.involuntaryCessationVulnerability` and
exhibits an actual involuntary-cessation countermodel. -/
theorem hinge4_unrestricted_seal_triggers_vulnerability (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (validDyn : p.hinge4Dynamics.isValid = true)
    (hRepeated : p.hinge4Dynamics ≠ .singleDisclosureTwoOutcome ∧
      p.hinge4Dynamics ≠ .singleDisclosureThreeOutcome)
    (permits : p.hinge4PermitsSeal = true)
    (policy : p.hinge4SealPolicy = .unrestrictedSeals) :
    (evalHinge4 p).status = .involuntaryCessationVulnerability ∧
    ∃ aw : AssessedWorld Bool, SharedCore aw.world ∧ ConditionalCessation aw.world ∧
      ¬ VoluntarySelfSealing aw := by
  obtain ⟨aw, core, ceased, involuntary, _⟩ := core_admits_involuntary_cessation
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  refine ⟨?_, aw, core, ceased, involuntary⟩
  cases hDyn : p.hinge4Dynamics with
  | undetermined =>
    simp [hDyn, ResistanceDynamics.isValid] at validDyn
  | singleDisclosureTwoOutcome =>
    exact (hRepeated.1 hDyn).elim
  | singleDisclosureThreeOutcome =>
    exact (hRepeated.2 hDyn).elim
  | uniformCap num den =>
    rw [hDyn] at validDyn
    simp [evalHinge4, hFlag, hValid, verdict, hDyn, validDyn, permits, policy]
  | hardeningAfter limit =>
    simp [evalHinge4, hFlag, hValid, verdict, hDyn, ResistanceDynamics.isValid, permits, policy]
  | unboundedOscillation =>
    simp [evalHinge4, hFlag, hValid, verdict, hDyn, ResistanceDynamics.isValid, permits, policy]

open MeasureTheory DDF.Hinges.FreeRefusalVsRestorativeGraceHinge in
/-- Hinge 4 soundness (disabled seals + strict uniform cap): guarantees
`.almostSureReconciliation` and zero probability of remaining unreconciled. -/
theorem hinge4_disabled_seals_block_cessation_under_either_policy (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    {num den : Nat} (dynamics : p.hinge4Dynamics = .uniformCap num den)
    (closed : p.hinge4PermitsSeal = false) (strict : num < den)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (life : Ω → Life) (meas : ∀ t, MeasurableSet (openAt life t))
    (cap : ∀ t, stayChance μ life t ≤ (num : ℝ) / den)
    (permits : ∀ ω t, ((life ω).invitation t).permitsSeal = p.hinge4PermitsSeal) :
    (evalHinge4 p).status = .almostSureReconciliation ∧
      μ.real {ω | ¬ Reconciled (life ω)} = 0 := by
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  have denPosNat : 0 < den := Nat.zero_lt_of_lt strict
  have denNeZero : (den != 0) = true := by simp [Nat.ne_of_gt denPosNat]
  have denPos : (0 : ℝ) < den := by exact_mod_cast denPosNat
  have capped : (num : ℝ) / den < 1 := (div_lt_one denPos).2 (by exact_mod_cast strict)
  exact ⟨by simp [evalHinge4, hFlag, hValid, verdict, dynamics, ResistanceDynamics.isValid, denNeZero, closed, strict],
    almost_sure_reconciliation_without_seal μ life meas capped cap (fun ω t => (permits ω t).trans closed)⟩

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge in
/-- Hinge 4 soundness (hardening without seals): triggers `.hardeningBreaksOpenFuture`
and proves open futures fail to stay available past `threshold`. -/
theorem hinge4_hardening_closes_open_future (p : InterpretationProfile) (threshold : Nat)
    (hValid : profileDomainsValid p = true)
    (closed : p.hinge4PermitsSeal = false)
    (dynamics : p.hinge4Dynamics = .hardeningAfter threshold) :
    (evalHinge4 p).status = .hardeningBreaksOpenFuture ∧
      ¬ OpenFuturesStayAvailable (HardensAfter threshold) := by
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  refine ⟨by simp [evalHinge4, hFlag, hValid, verdict, dynamics, ResistanceDynamics.isValid, closed], ?_⟩
  cases threshold with
  | zero =>
    intro staysOpen
    have steady : HardensAfter 0 steadyRefuser := fun _ _ => by simp [steadyRefuser]
    obtain ⟨k, hard, _, u, _, joined⟩ :=
      staysOpen steadyRefuser 0 steady (steadyRefuser_open 1) steadyRefuser_clear
    exact never_assents_never_joins (fun t => hard t (Nat.zero_le _)) u joined
  | succ limit => exact (hardening_breaks_binding_iff_seal limit).2.2.2.2.2.2

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge in
/-- Hinge 4 soundness (oscillation without seals): triggers
`.endlessDeliberationPossible` and constructs an explicit oscillating `Life`. -/
theorem hinge4_oscillation_without_seals (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (closed : p.hinge4PermitsSeal = false)
    (dynamics : p.hinge4Dynamics = .unboundedOscillation) :
    (evalHinge4 p).status = .endlessDeliberationPossible ∧
    ∃ l : Life, (∀ t, (l.invitation t).permitsSeal = false) ∧ Unsettled l ∧
      ∀ n, l.reply (2 * n) = some .decline ∧ l.reply (2 * n + 1) = some .deliberate := by
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  exact ⟨by simp [evalHinge4, hFlag, hValid, verdict, dynamics, ResistanceDynamics.isValid, closed],
    course false 0 none, fun _ => rfl, deliberation_witness false 0, oscillating_replies false 0⟩

open MeasureTheory Filter DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness in
/-- Hinge 5 soundness (positive reserve): verifies `.symbolicReserveInterval`,
exact lower floor `w`, and non-convergence to zero as animal-pain episodes grow. -/
theorem hinge5_positive_reserve_prevents_collapse (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (hCal : p.hinge5Mode = .selectiveDomainLawful ∨ p.hinge5Mode = .globalReserveBaseline)
    (positive : 0 < p.hinge5ReserveWeight) (leOne : p.hinge5ReserveWeight ≤ 1)
    (capNonneg : 0 ≤ p.hinge5SelectiveCap)
    {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : Nat}
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other]
    (w : unitInterval) (weight : (w : ℝ) = (p.hinge5ReserveWeight : ℝ))
    (support : ∀ n, 0 < biology.real (panel.history n)) :
    (evalHinge5 p).status = .symbolicReserveInterval ∧
    (p.hinge5ReserveWeight : ℝ) ≤ likelihoodRatio (reservedForecast biology other w) biology
      (panel.history p.hinge5AnimalEpisodes) (support _) ∧
    ¬ Tendsto (fun n => likelihoodRatio (reservedForecast biology other w) biology (panel.history n)
      (support n)) atTop (nhds 0) := by
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  have posReal : 0 < (p.hinge5ReserveWeight : ℝ) := by exact_mod_cast positive
  have hRange : ¬(p.hinge5ReserveWeight < 0 || 1 < p.hinge5ReserveWeight) = true := by
    simp [not_lt.mpr positive.le, not_lt.mpr leOne]
  have hCap : ¬(p.hinge5SelectiveCap < 0) := not_lt.mpr capNonneg
  refine ⟨?_, ?_, ?_⟩
  · rcases hCal with hS | hG
    · unfold evalHinge5; simp [hFlag, hValid, hS, hRange, hCap, positive, verdict]
    · unfold evalHinge5; simp [hFlag, hValid, hG, hRange, hCap, positive, verdict]
  · simpa only [weight] using reserved_weight_floor biology other w _ (support p.hinge5AnimalEpisodes)
  · exact panel.reserve_blocks_collapse biology other w (by simpa only [weight] using posReal) support

open MeasureTheory Filter DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness in
/-- Hinge 5 soundness (zero reserve): verifies `.selectivePreventionCollapsesTowardZero`,
the geometric upper bound `q^n`, and asymptotic convergence to `0`. -/
theorem hinge5_selective_bound_and_limit (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (hCal : p.hinge5Mode = .selectivePreventionZero)
    (off : p.hinge5ReserveWeight = 0)
    (nonneg : 0 ≤ p.hinge5SelectiveCap) (strict : p.hinge5SelectiveCap < 1)
    {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : Nat} (panel : PainPanel Ω Site firstHuman)
    (design biology : Measure Ω) [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (support : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ (p.hinge5SelectiveCap : ℝ)) :
    (evalHinge5 p).status = .selectivePreventionCollapsesTowardZero ∧
    likelihoodRatio design biology (panel.history p.hinge5AnimalEpisodes) (support _) ≤
      (ratPow p.hinge5SelectiveCap p.hinge5AnimalEpisodes : ℝ) ∧
    Tendsto (fun n => likelihoodRatio design biology (panel.history n) (support n)) atTop (nhds 0) := by
  have hFlag : p.isUnsatOrInvalidFlag = false := isUnsatOrInvalidFlag_false_of_profileDomainsValid hValid
  have hc : 0 ≤ (p.hinge5SelectiveCap : ℝ) := by exact_mod_cast nonneg
  have below : (p.hinge5SelectiveCap : ℝ) < 1 := by exact_mod_cast strict
  have hCap : ¬(p.hinge5SelectiveCap < 0) := not_lt.mpr nonneg
  have hZeroNotGt : ¬((1 : Rat) < 0) := by norm_num
  refine ⟨by unfold evalHinge5; simp [hFlag, hValid, hCal, off, hZeroNotGt, hCap, strict, verdict], ?_,
    panel.selective_prevention_tends_to_zero design biology hc below support cap⟩
  simpa only [ratPow, Rat.cast_pow] using panel.selective_prevention_bound design biology hc
    (support p.hinge5AnimalEpisodes) (fun i _ live => cap i live)

open DDF.Meta.SafeguardingFormalVerificationSuite in
/-- Safeguarding soundness: `.staticTwelveOnly` triggers
`.staticComplianceExposesCountermodels` backed by `silentRefusal` and the
indefinite timely-review freeze countermodel. -/
theorem safeguarding_static_exposes_countermodels (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (mode : p.safeguarding = .staticTwelveOnly) (deadline : Nat) :
    (evalSafeguarding p).status = .staticComplianceExposesCountermodels ∧
    AllTwelve silentRefusal ∧ (∀ step d, ¬ StrengthenedSuite silentRefusal step d) ∧
    ∃ step : RestrictionRule, (∀ c t, (step c t).review = (referenceRestriction deadline c t).review) ∧
      ¬ StrengthenedSuite referenceProtocol step deadline := by
  exact ⟨by simp [evalSafeguarding, hValid, verdict, mode], silentRefusal_countermodel.1,
    silentRefusal_countermodel.2.2.2, _, timely_reviews_can_still_freeze deadline⟩

open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary in
/-- Allocation soundness: `.bearerFloorPreserving` excludes the bystander-
transfer optimum that maximizes anonymous total welfare without repairing the victim. -/
theorem allocation_floor_excludes_bystander (p : InterpretationProfile)
    (hValid : profileDomainsValid p = true)
    (mode : p.allocation = .bearerFloorPreserving) (level : ℝ) :
    (evalAllocation p).status = .bearerFloorPreservesRedress ∧
    Maximizes Finset.univ (fun r : Bool => ∑ person : Bool, unitOutcome level r person) true ∧
    ¬ Maximizes (Finset.univ.filter fun r : Bool => level + 1 ≤ unitOutcome level r false)
      (fun r => ∑ person : Bool, unitOutcome level r person) true := by
  obtain ⟨maximum, unrepaired⟩ := bystander_is_unrepaired_maximum level
  exact ⟨by simp [evalAllocation, hValid, verdict, mode], maximum,
    fun constrained => unrepaired ((constrained_swap_iff_redress level true).mp constrained)⟩

set_option maxRecDepth 32768 in
/-- Compiling an empty reading list from `neutralCalibrationBase` leaves all 11
profile-parameterized qualitative and calibrated axes (including Hinge 2 and
Hinge 5, both with `witnessTheorem = none`) strictly `.undetermined`, Hinge 3
exactly `.tied` with posterior odds `1`, and Signs/Cosmology at `.forecastMissing`
with `witnessTheorem = none`, certifying neutrality across all 13 evaluated axes. -/
theorem neutralCalibrationBase_truly_neutral :
    (match compileProfileFromReadings "neutral_empty" "Empty reading list" [] [] with
      | .ok p =>
        (evalHinge1 p).status == .undetermined &&
        (evalHinge2 p).status == .undetermined &&
        (evalHinge2 p).witnessTheorem.isNone &&
        (evalHinge3 p).status == .tied &&
        decide (hinge3PosteriorOdds p = 1) &&
        (evalHinge4 p).status == .undetermined &&
        (evalHinge5 p).status == .undetermined &&
        (evalHinge5 p).witnessTheorem.isNone &&
        (evalSafeguarding p).status == .undetermined &&
        (evalAllocation p).status == .undetermined &&
        (evalOntologyGround p).status == .undetermined &&
        (evalModalCreation p).status == .undetermined &&
        (evalPersonalIdentity p).status == .undetermined &&
        (evalTestimonyDependence p).status == .undetermined &&
        (evalAIStanding p).status == .undetermined &&
        (evalSignsAndCosmology p).status == .forecastMissing &&
        (evalSignsAndCosmology p).witnessTheorem.isNone
      | .error _ => false) = true := by
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Every one of the seven standard profile specifications compiles cleanly
through `compileProfileFromReadings` under the live `standardPhilologyDossiers`
gate (`154` dossiers), mandatory contested-sayings check, and anti-double-charge
guard without hitting the fallback path. -/
theorem standardProfileSpecs_compile_ok :
    standardProfileSpecs.all (fun spec =>
      match compileProfileFromReadings spec.profileId spec.profileLabel spec.declaredReadings
          standardPhilologyDossiers neutralCalibrationBase with
      | .ok _ => true
      | .error _ => false) = true := by
  decide +kernel

private theorem standardSpec_consistent (spec : StandardProfileSpec) (hs : spec ∈ standardProfileSpecs) :
    profileReadingsConsistent (compileSpec spec) = true ∧ (compileSpec spec).profileId = spec.profileId := by
  have h := List.all_eq_true.mp standardProfileSpecs_compile_ok spec hs
  apply compileSpec_consistent_of_ok spec
  cases hc : compileProfileFromReadings spec.profileId spec.profileLabel spec.declaredReadings
      standardPhilologyDossiers neutralCalibrationBase with
  | error e => rw [hc] at h; cases h
  | ok p => rfl

theorem standardProfiles_ids_unique : (standardProfiles.map InterpretationProfile.profileId).Nodup := by
  have ids : standardProfiles.map InterpretationProfile.profileId = standardProfileSpecs.map StandardProfileSpec.profileId := by
    change (standardProfileSpecs.map compileSpec).map InterpretationProfile.profileId = _
    rw [List.map_map]
    exact List.map_congr_left fun spec hs => (standardSpec_consistent spec hs).2
  rw [ids]
  decide

/-- Every standard profile compiled from its declared reading list satisfies
full reading-to-parameter consistency. -/
theorem standardProfiles_reading_consistent :
    standardProfiles.all profileReadingsConsistent = true := by
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ standardProfileSpecs.map compileSpec at hp
  obtain ⟨spec, hs, rfl⟩ := List.mem_map.mp hp
  exact (standardSpec_consistent spec hs).1

set_option maxRecDepth 32768 in
/-- Every one of the seven standard profiles explicitly declares a reading for
every passage on `contestedHinge3Passages` (`Mark 13:32`, `Matt 24:36`,
`John 14:28`), and zero standard profiles rely on the silent
`R.PREM.H3.NEUTRAL_BITS` loophole. -/
theorem standardProfiles_declare_contested_hinge3_sayings :
    standardProfileSpecs.all (fun spec =>
      declaresAllContestedHinge3Passages spec.declaredReadings &&
      !spec.declaredReadings.contains "R.PREM.H3.NEUTRAL_BITS") = true := by
  decide +kernel

set_option maxRecDepth 32768 in
/-- The direct agent reading scores 1/13. The creator reading pays three bits
and retains odds of 13/8 in either compilation order. -/
theorem hinge3_commissioned_alone_and_penalty_plus_prerogative :
    (match compileProfileFromReadings "h3_agent_alone" ""
        ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"] [] with
      | .ok p => (evalHinge3 p).status == .commissionedAgentFavored && decide (hinge3PosteriorOdds p = 1 / 13)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_pen_clr_fwd" ""
        ["R.PREM.H3.INCARNATION_PENALTY_BITS", "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"] [] with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 13 / 8)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_pen_clr_rev" ""
        ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY", "R.PREM.H3.INCARNATION_PENALTY_BITS"] [] with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 13 / 8)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_creator_shorter" ""
        ["R.PREM.H3.CREATOR_SHORTER_BITS", "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"] [] with
      | .ok p => decide (p.hinge3ExtraBits = -3) && decide (hinge3PosteriorOdds p = 8 / 13) &&
          (evalHinge3 p).status == .commissionedAgentFavored
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_conflict" ""
        ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY", "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"] [] with
      | .ok _ => false
      | .error _ => true) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Check individual, within-stream, between-stream, and mixed readings on
isolated passage subsets (`requireContestedHinge3 := false`) under the live
154-dossier Stage 1 philology gate.
The final comparison keeps the evidence fixed while increasing the bit charge. -/
theorem hinge3_weighted_mixed_and_copy_discounted :
    (match compileProfileFromReadings "h3_single_col1" "" ["R.ER.COL1.CREATOR_SUPREMACY"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 13)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_two_indep" ""
        ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 392244175949381759939 / 2335990453371871450)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_two_johannine" ""
        ["R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN5.DIVINE_PREROGATIVE"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p =>
        (evalHinge3 p).status == .creatorFavored &&
        decide (hinge3PosteriorOdds p = 1937 / 28) &&
        decide (13 < hinge3PosteriorOdds p ∧ hinge3PosteriorOdds p < 169)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_mixed_2v1" ""
        ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.PHIL2.ADAM_EXALTATION"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 434759202200749820329 / 5606377088092491480)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_mixed_2v2" ""
        ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS",
         "R.ER.PHIL2.ADAM_EXALTATION", "R.ER.HEB1.APPOINTED_EXALTED_HEIR"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 33443015553903832333 / 934396181348748580)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_same_passage_conflict" ""
        ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok _ => false
      | .error _ => true) = true ∧
    (match compileProfileFromReadings "h3_fixed13_boundary" ""
        ["R.PREM.H3.INCARNATION_PENALTY_BITS", "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"] [] with
      | .ok p =>
        decide (p.hinge3PrerogativeBF = 13) &&
        (evalHinge3 p).status == .creatorFavored &&
        (evalHinge3 { p with hinge3ExtraBits := 4 }).status == .commissionedAgentFavored &&
        decide (hinge3PosteriorOdds { p with hinge3ExtraBits := 4 } = 13 / 16)
      | .error _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 32768 in
/-- Under unobserved post-mortem consolation (`R.PREM.H2.RESOLUTION_OFFSETS_COST`),
Hinge 2 defaults to mortal marginalization (`.forecastMissing` when no mortal
belief-demographics forecast is supplied, or `.mortalMarginPreserved` preserving
any declared mortal cost ratio unchanged). Only an explicit
`.observedResolutionQuery` applies `resolution_offsets_cost_iff`. Conflicting
Hinge 2 readings are rejected cleanly. -/
theorem hinge2_fixed_factor_no_backward_solving :
    (match compileProfileFromReadings "h2_mortal_default" "" ["R.PREM.H2.RESOLUTION_OFFSETS_COST"] [] with
      | .ok p =>
        p.hinge2Mode == .mortalMarginal &&
        (evalHinge2 p).status == .forecastMissing &&
        (evalHinge2 p).witnessTheorem.isNone
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h2_mortal_preserved" "" ["R.PREM.H2.RESOLUTION_OFFSETS_COST"] []
        { neutralCalibrationBase with hinge2ObservedCostRatio := 1 / 3 } with
      | .ok p =>
        (evalHinge2 p).status == .mortalMarginPreserved &&
        decide (p.hinge2ObservedCostRatio = 1 / 3)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h2_observed_query_offset" "" ["R.PREM.H2.RESOLUTION_OFFSETS_COST"] []
        { neutralCalibrationBase with
          hinge2Mode := .observedResolutionQuery
          hinge2ObservedCostRatio := 1 / 2
          hinge2ResolutionFactor := 3 } with
      | .ok p =>
        (evalHinge2 p).status == .resolutionOffsetsCost &&
        decide (hinge2CombinedFactor p = 3 / 2)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h2_observed_query_insufficient_fails" "" ["R.PREM.H2.RESOLUTION_OFFSETS_COST"] []
        { neutralCalibrationBase with
          hinge2Mode := .observedResolutionQuery
          hinge2ObservedCostRatio := 1 / 10
          hinge2ResolutionFactor := 3 } with
      | .ok _ => false
      | .error _ => true) = true ∧
    (match compileProfileFromReadings "h2_adverse_mortal" "" ["R.PREM.H2.ADVERSE_RESOLVED_COST"] [] with
      | .ok p =>
        p.hinge2Mode == .adverseMortal &&
        (evalHinge2 p).status == .resolvedHistoryPenaltyPersists &&
        decide (p.hinge2ObservedCostRatio = 1 / 2)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h2_adverse_five_fails" "" ["R.PREM.H2.ADVERSE_RESOLVED_COST"] []
        { neutralCalibrationBase with hinge2ObservedCostRatio := 5 } with
      | .ok _ => false
      | .error _ => true) = true ∧
    (match compileProfileFromReadings "h2_conflict_both" ""
        ["R.PREM.H2.RESOLUTION_OFFSETS_COST", "R.PREM.H2.ADVERSE_RESOLVED_COST"] [] with
      | .ok _ => false
      | .error _ => true) = true ∧
    (match compileProfileFromReadings "h2_sighting_conflict" ""
        ["R.PREM.H2.SENSITIVE_NOSEEUM", "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS"] [] with
      | .ok _ => false
      | .error _ => true) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- The Synoptic, Johannine, and patristic streams use their registered rates.
An external witness can coexist with a bound on literary copying under the live
154-dossier Stage 1 philology gate. -/
theorem per_stream_copy_discounting_and_honore_coexistence :
    decide (hinge3StreamCopyRate "johannine" < hinge3StreamCopyRate "synoptic") = true ∧
    decide (hinge3StreamCopyRate "patristic" = 116 / 1057) = true ∧
    decide (hinge3StreamCopyRate "independent" = 0) = true ∧
    (match compileProfileFromReadings "h3_syn_pair" ""
        ["R.GA.MARK2.DIVINE_PREROGATIVE", "R.GA.MARK14.62.DIVINE_ENTHRONEMENT"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p =>
        (evalHinge3 p).status == .creatorFavored &&
        decide (hinge3PosteriorOdds p = 669019 / 57468) &&
        decide (13 / 2 < hinge3PosteriorOdds p ∧ hinge3PosteriorOdds p < 1937 / 28)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_syn_plus_tacitus" ""
        ["R.GA.MARK2.DIVINE_PREROGATIVE", "R.GA.MARK14.62.DIVINE_ENTHRONEMENT",
         "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p =>
        (evalHinge3 p).status == .creatorFavored &&
        decide (hinge3PosteriorOdds p = 669019 / 57468)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_hostile_indep" ""
        ["R.HIS.PLINY.DIVINE_WORSHIP", "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 169)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h3_patristic_disc" ""
        ["R.HIS.IGNATIUS_EPH.INCARNATE_GOD", "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored && decide (hinge3PosteriorOdds p = 24011 / 906)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "honore_both_fwd" ""
        ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM"] [] with
      | .ok p => (evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "honore_both_rev" ""
        ["R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM", "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE"] [] with
      | .ok p => (evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "honore_tacitus_coexist" ""
        ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"] standardPhilologyDossiers with
      | .ok p => (evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "honore_tacitus_self_conflict" ""
        ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE",
         "R.HIS.TACITUS.SECONDARY_CHRISTIAN_HEARSAY",
         "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"] standardPhilologyDossiers with
      | .ok _ => false
      | .error _ => true) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Full-profile Hinge 3 compiler helper running through the live
`standardPhilologyDossiers` gate (`154` dossiers), mandatory contested-sayings
declaration (`requireContestedHinge3 := true`), and anti-double-charge guard. -/
private def compiledHinge3OutcomeWithMode (mode : Hinge3CalibrationMode) (readings : List String) :
    Option (Int × Rat × Rat × VerdictStatus) :=
  match compileProfileFromReadings "hinge3" "" readings standardPhilologyDossiers neutralCalibrationBase mode true with
  | .ok p => some (p.hinge3ExtraBits, p.hinge3PrerogativeBF, hinge3PosteriorOdds p, (evalHinge3 p).status)
  | .error _ => none

private def compiledHinge3Outcome (readings : List String) : Option (Int × Rat × Rat × VerdictStatus) :=
  compiledHinge3OutcomeWithMode .standard readings

/-- Isolated single-stream / partial-passage Hinge 3 micro-probe helper
(`requireContestedHinge3 := false`) used solely for stream-discounting unit
tests that inspect one isolated stream before assembling a full Hinge 3 profile. -/
private def compiledHinge3StreamProbe (readings : List String) : Option (Int × Rat × Rat × VerdictStatus) :=
  match compileProfileFromReadings "hinge3_probe" "" readings standardPhilologyDossiers neutralCalibrationBase .standard false with
  | .ok p => some (p.hinge3ExtraBits, p.hinge3PrerogativeBF, hinge3PosteriorOdds p, (evalHinge3 p).status)
  | .error _ => none

set_option maxRecDepth 32768 in
/-- Parallel accounts of the hour saying share a pericope. Distinct sayings
use the Mark-Matthew content overlap under monotone copy-star discounting and
retain their own evidence classes. -/
theorem hinge3_synoptic_parallel_and_distinct_passages :
    let c := hinge3StreamCopyRate "synoptic"
    let net := fun ids => aggregateHinge3PrerogativeBF (weightedHinge3ProjectionsOf ids)
    let hour := ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT"]
    let hourBF := EpistemicFoundations.copiedJointLR (empiricalIntraStreamCopyRate "synoptic_parallel") (1 / 14) (13 / 14)
    net hour = hourBF ∧ hourBF = 1917 / 50245 ∧
    net (hour ++ ["R.GA.MARK2.DELEGATED_AGENCY"]) = 1 / singleAuthorJointLR c [1 / hourBF, 13 / 6] ∧
    net ["R.GA.MARK2.DIVINE_PREROGATIVE", "R.GA.MARK14.62.DIVINE_ENTHRONEMENT",
         "R.GA.MATT28.19.SHARED_DIVINE_NAME"] = singleAuthorJointLR c [13 / 2, 13 / 6, 13] ∧
    singleAuthorJointLR c [13 / 2, 13 / 6, 13] = 30303215605 / 275214252 ∧
    singleAuthorJointLR c (List.replicate 3 2) = 129154592 / 22934521 ∧
    (2 < (129154592 / 22934521 : Rat) ∧ (129154592 / 22934521 : Rat) < 8) ∧
    net ["R.GA.MARK2.DIVINE_PREROGATIVE"] = 13 / 2 ∧ net ["R.SYN.MARK.13.32.AGENT"] = 1 / 13 ∧
    ∀ n, 0 < n → 2 ≤ singleAuthorJointLR c (List.replicate n 2) ∧
      singleAuthorJointLR c (List.replicate n 2) ≤ 2 ^ n := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by norm_num, by decide +kernel, by decide +kernel,
    fun n hn => singleAuthorJointLR_copy_star_sandwich (by decide +kernel) (by decide +kernel)
      (by norm_num) hn⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- Monotone Copy-Star Stacking Regression: under the monotone copy-star aggregator,
adding strictly pro-Creator evidence ALWAYS strictly increases the Bayes factor
and NEVER reverses a `.creatorFavored` verdict:
1. Stacking the 6 Johannine witnesses increases strictly at every step
   (`13 < 1937/28 < 288613/784 < 22748765273/3161088`),
2. Stacking `John 1 -> John 1 + John 20:28 -> John 1 + John 20:28 + 2 John`
   increases strictly (`13 < 299/12 < 6877/144`),
3. Appending pro-Creator `R.GA.MARK14.62.DIVINE_ENTHRONEMENT` (`LR = 13/6 > 1`)
   to the canonical kenotic-plus-worship audit base profile strictly increases
   `hinge3PrerogativeBF` and preserves `.creatorFavored`. -/
theorem single_author_monotone_stacking_strictly_increases :
    let readings := ["R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN5.DIVINE_PREROGATIVE",
      "R.GA.JOHN8.58.DIVINE_SELF_IDENTIFICATION", "R.GA.JOHN10.30.SHARED_DIVINE_IDENTITY",
      "R.GA.JOHN20.28.DIVINE_ADDRESS", "R.CC.2JOHN.INCARNATIONAL_SAFEGUARDING_BOUNDARY"]
    let stack1 := ["R.GA.JOHN1.CREATOR_LOGOS"]
    let stack2 := stack1 ++ ["R.GA.JOHN20.28.DIVINE_ADDRESS"]
    let stack3 := stack2 ++ ["R.CC.2JOHN.INCARNATIONAL_SAFEGUARDING_BOUNDARY"]
    let paranoidBase :=
      [ "R.SYN.MARK.13.32.KENOSIS"
      , "R.SYN.MATT.24.36.KENOSIS"
      , "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
      , "R.GA.MATT28.19.SHARED_DIVINE_NAME"
      , "R.ER.PHIL2.PREEXISTENT_IDENTITY"
      , "R.OT.PROV.8.22-31.CREATED_WISDOM"
      , "R.GA.JOHN20.28.REPRESENTATIVE_TITLE" ]
    (weightedHinge3ProjectionsOf readings).map (·.witnessStream) = List.replicate 6 "johannine" ∧
    compiledHinge3StreamProbe (readings.take 2) = some (0, 1937 / 28, 1937 / 28, .creatorFavored) ∧
    compiledHinge3StreamProbe (readings.take 3) = some (0, 288613 / 784, 288613 / 784, .creatorFavored) ∧
    compiledHinge3StreamProbe ("R.HIS.NICAEA.HELLENISTIC_ESCALATION" :: readings) =
      some (3, 22748765273 / 3161088, 22748765273 / 25288704, .creatorFavored) ∧
    (13 < (1937 / 28 : Rat) ∧ (1937 / 28 : Rat) < 288613 / 784 ∧
      (288613 / 784 : Rat) < 22748765273 / 3161088) ∧
    compiledHinge3StreamProbe stack1 = some (0, 13, 13, .creatorFavored) ∧
    compiledHinge3StreamProbe stack2 = some (0, 299 / 12, 299 / 12, .creatorFavored) ∧
    compiledHinge3StreamProbe stack3 = some (0, 6877 / 144, 6877 / 144, .creatorFavored) ∧
    (13 < (299 / 12 : Rat) ∧ (299 / 12 : Rat) < 6877 / 144) ∧
    (match compileProfileFromReadings "paranoid_base" "" paranoidBase standardPhilologyDossiers,
           compileProfileFromReadings "paranoid_plus_mk14" ""
             (paranoidBase ++ ["R.GA.MARK14.62.DIVINE_ENTHRONEMENT"]) standardPhilologyDossiers with
      | .ok pBase, .ok pPlus =>
        (evalHinge3 pBase).status == .creatorFavored &&
        (evalHinge3 pPlus).status == .creatorFavored &&
        decide (pBase.hinge3PrerogativeBF < pPlus.hinge3PrerogativeBF)
      | _, _ => false) = true := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Apply the same MDL alternatives to each standard reading set. The five-stream
comparisons then substitute a throne reading for one sole-creator reading. -/
theorem hinge3_equal_bits_symmetry_and_five_stream_clearance :
    let neutral := "R.PREM.H3.NEUTRAL_BITS"
    let penalty := "R.HIS.NICAEA.HELLENISTIC_ESCALATION"
    let creators3 := ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE"]
    let agents3 := ["R.ER.COL1.WISDOM_FIRST_AGENT", "R.GA.JOHN1.COMMISSIONED_AGENT", "R.ER.HEB1.APPOINTED_EXALTED_HEIR"]
    let four := ["R.GA.MATT28.19.SHARED_DIVINE_NAME", "R.GA.JOHN1.CREATOR_LOGOS",
      "R.ER.COL1.CREATOR_SUPREMACY", "R.HIS.PLINY.DIVINE_WORSHIP"]
    let five := four ++ ["R.ER.HEB1.ONTOLOGICAL_RADIANCE"]
    let fiveOT := four ++ ["R.OT.DAN.7.13-14.HEAVENLY_PREROGATIVE"]
    let bf3C : Rat :=
      11835037966631504328920610519605617329517 / 5456851398244521523024822075325102500
    let bf3A : Rat :=
      606178235324991419472014520824685672000 / 24438336000335521263522101989825573702297
    let bf5 : Rat :=
      10774471051662244044102796332023723655639733154388930771430988548342869427650253 /
        29777227182523189633577969836100472355562235702285660062381066635506250000
    let bf5OT : Rat :=
      18520322919946634293653007466158440469158858513335853056364710437805372494815503 /
        306280051020238521945373404028462001371497281509223932070205256822350000000
    compiledHinge3StreamProbe (neutral :: creators3) =
      some (0, bf3C, bf3C, .creatorFavored) ∧
    compiledHinge3StreamProbe (neutral :: agents3) =
      some (0, bf3A, bf3A, .commissionedAgentFavored) ∧
    compiledHinge3StreamProbe (penalty :: creators3) =
      some (3, bf3C, bf3C / 8, .creatorFavored) ∧
    compiledHinge3StreamProbe (penalty :: agents3) =
      some (3, bf3A, bf3A / 8, .commissionedAgentFavored) ∧
    compiledHinge3Outcome baselineRestorativeReadings =
      some (3, bf5, bf5 / 8, .creatorFavored) ∧
    (weightedHinge3ProjectionsOf five).map (·.witnessStream) =
      ["synoptic", "johannine", "pauline", "independent", "hebrews_catholic"] ∧
    compiledHinge3StreamProbe (penalty :: five) =
      some (3, bf5, bf5 / 8, .creatorFavored) ∧
    (weightedHinge3ProjectionsOf fiveOT).map (·.witnessStream) =
      ["synoptic", "johannine", "pauline", "independent", "ot"] ∧
    compiledHinge3StreamProbe (penalty :: fiveOT) =
      some (3, bf5OT, bf5OT / 8, .creatorFavored) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Five weight-two streams under monotone copy-star follow `2 * (2 - c)^4`
bounded on `[0, 1]` between `2` and `32` with exact 4-bit crossover
`c* = 2 - 8^(1/4) ≈ 0.3182`: every `c ≤ 3/10` strictly clears 4 bits (`> 16`)
and every `c ≥ 1/3` strictly falls below `16`. -/
theorem hinge3_five_stream_weight_two_four_bit_bracket (c : Rat) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    singleAuthorJointLR c (List.replicate 5 2) = 2 * (2 - c) ^ 4 ∧
    (2 ≤ singleAuthorJointLR c (List.replicate 5 2) ∧ singleAuthorJointLR c (List.replicate 5 2) ≤ 32) ∧
    (c ≤ 3 / 10 → 16 < singleAuthorJointLR c (List.replicate 5 2)) ∧
    (1 / 3 ≤ c → singleAuthorJointLR c (List.replicate 5 2) < 16) := by
  have hForm : singleAuthorJointLR c (List.replicate 5 2) = 2 * (2 - c) ^ 4 := by
    rw [singleAuthorJointLR_replicate (by norm_num) (by decide)]
    ring
  have hSand := singleAuthorJointLR_copy_star_sandwich (c := c) (w := 2) (n := 5) hc0 hc1
    (by norm_num) (by decide)
  have hPow32 : (2 : Rat) ^ 5 = 32 := by norm_num
  rw [hPow32] at hSand
  refine ⟨hForm, hSand, fun hLo => ?_, fun hHi => ?_⟩
  · rw [hForm]
    have h1 : (17 / 10 : Rat) ≤ 2 - c := by linarith
    have hPow : (17 / 10 : Rat) ^ 4 ≤ (2 - c) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have hNum : (16 : Rat) < 2 * (17 / 10) ^ 4 := by norm_num
    linarith
  · rw [hForm]
    have h1 : 2 - c ≤ (5 / 3 : Rat) := by linarith
    have h0 : (0 : Rat) ≤ 2 - c := by linarith
    have hPow : (2 - c) ^ 4 ≤ (5 / 3 : Rat) ^ 4 := pow_le_pow_left₀ h0 h1 4
    have hNum : 2 * (5 / 3 : Rat) ^ 4 < 16 := by norm_num
    linarith

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
/-- Both five-stream bundles have five factors of thirteen from zero-mediator
classes (`corporateCulticLatreia` and `soleCosmicCreator`). Compare their
independent product (`371,293`), measured 4-gram overlap (`~361,835.94`),
monotone copy-star 4-bit crossover bracket (`199/200 < c* < 249/250`), and
pure-copy floor (`13`). -/
theorem hinge3_cross_stream_rate_and_nt_five_stream_audit :
    let bundle (fifth : String) :=
      weightedHinge3ProjectionsOf ["R.GA.MATT28.19.SHARED_DIVINE_NAME",
        "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.COL1.CREATOR_SUPREMACY",
        "R.ER.HEB1.ONTOLOGICAL_RADIANCE", fifth]
    let bf5Exact : Rat :=
      10774471051662244044102796332023723655639733154388930771430988548342869427650253 /
        29777227182523189633577969836100472355562235702285660062381066635506250000
    let audit (projs : List PrimaryReadingProjection) :=
      let bf := fun c => aggregateHinge3PrerogativeBFWithCrossStream c projs
      bf 0 = 371293 ∧ bf defaultCrossStreamCommonSourceRate = bf5Exact ∧
        16 < bf (199 / 200) ∧ bf (249 / 250) < 16 ∧ bf 1 = 13
    audit (bundle "R.HIS.PLINY.DIVINE_WORSHIP") ∧ audit (bundle "R.ER.REV5.JOINT_COSMIC_WORSHIP") := by
  intro bundle bf5Exact audit
  have check (projs : List PrimaryReadingProjection)
      (h : hinge3StreamFactors projs = List.replicate 5 13) : audit projs := by
    simp only [audit, aggregateHinge3PrerogativeBFWithCrossStream, h]; decide +kernel
  constructor <;> apply check <;> dsimp only [bundle] <;> decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 65536 in
/-- Master end-to-end compiled symmetric Hinge 3 decision-grid theorem. Every
single full-profile row below runs through the live `compileProfileFromReadings`
compiler under the full `standardPhilologyDossiers` (`154` dossiers), mandatory
contested-sayings declaration (`requireContestedHinge3 := true`), monotone
copy-star aggregation, and anti-double-charge guard:
1. **Anti-free-lunch, anti-silent-omission, and anti-double-charge locks:**
   - Unilateral clause readings cannot compile at `0` bits;
   - Silent omission of the contested sayings (`creationBase` alone) is rejected
     by the compiler (`= none`);
   - Double-charging the Creator (`R.HIS.NICAEA.HELLENISTIC_ESCALATION` added to
     `commissionedAgentRivalReadings`) is rejected (`= none`), while the clean
     `commissionedAgentRivalReadings` compiles at `0` bits on the Agent side.
2. **Full 2x2 base grid (`sole creator vs. instrumental` x `kenotic +3 bits vs.
   4-saying raw dependence 0 bits`):**
   - Cell 1 (Sole Creator + Kenotic `+3` bits): `~271.11 : 1` Creator favored.
   - Cell 2 (Sole Creator + 4-saying Raw Dependence `0` bits, including `Matt 28:18`):
     `~0.70 : 1` Commissioned Agent favored (vs. `~6.41 : 1` Creator on the
     3-saying panel without `Matt 28:18`).
   - Cell 3 (Instrumental + Kenotic `+3` bits): `~10.06 : 1` Creator favored.
   - Cell 4 (Instrumental + 4-saying Raw Dependence `0` bits): `~0.026 : 1` Agent favored.
3. **Corporate worship extensions (`+ Rev 5`, `+ Pliny`):**
   - Shipped baseline Cell 1 + worship (`+3` bits): direct stream-list identity
     certifies that the compiler's own shipped Cell 1 creation+worship
     projections produce `hinge3StreamFactors = List.replicate 5 13` (linking
     the compiled 5 streams directly to `(p = 13/14, q = 1/14, n = 5)` in
     `sharedVoiceMarginalLR`, where `(13/14) / (1/14) = 13`, and identifying
     `aggregateHinge3PrerogativeBFWithCrossStream c` with
     `empiricalJointLR c (List.replicate 5 13)` for every `c : Rat`).
   - Full-range dependence bracket `[13/8, 371293/8]` (`1.625` to `46,411.625 : 1`
     across every `c ∈ [0, 1]`), paired with the three-rate empirical sensitivity
     comparison across all three registered SBLGNT cross-stream overlap rates
     (measured on NT Greek and applied uniformly across the 5 streams, including
     Pliny):
     * `5-gram excess` (`~0.22%`): generative shared-voice in `(549, 550)`
       (`~549.00 : 1`) and copy-star in `(46039, 46040)` (`~46,039.81 : 1`).
     * `4-gram excess` (default, `~0.70%`): generative shared-voice in `(173, 174)`
       (`~173.23 : 1`) and copy-star in `(45229, 45230)` (`~45,229.49 : 1`).
     * `content bigram` (`~9.28%`): generative shared-voice in `(13, 14)`
       (`~13.44 : 1`) and copy-star in `(32442, 32443)` (`~32,442.50 : 1`).
     All six values strictly exceed `1` (Creator favored across every measured
     empirical rate under both dependence models).
   - Cell 4 + Hurtado narrow worship: `~4.36 : 1` Creator favored.
   - Cell 4 + Segal-Boyarin broad veneration: `~0.27 : 1` Agent favored.
4. **Symmetric Agent-buys-its-clause column (`15` vs. `12` bits via
   `R.ER.REV5.AGENT_CULTIC_EXCEPTION` + `R.HIS.PLINY.AGENT_CULTIC_EXCEPTION`),**
   computed directly by `computeSymmetricHinge3ExtraBits` (`extraBits creatorSpec
   agentSpec`):
   - Both kenotic rows cancel (`15 - 15 = 0` bits -> `~2,168.84 : 1` and `~80.50 : 1`),
   - Both 4-saying dependence rows shift to `-3` bits (`12 - 15 = -3` -> `~5.61 : 1`
     Creator and `~0.21 : 1` Agent favored). -/
theorem hinge3_consistent_four_cell_table :
    let creationBase := ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE"]
    let kenoticReadings := ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]
    let depReadings := ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT",
      "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    let worshipExt := ["R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.HIS.PLINY.DIVINE_WORSHIP"]
    let agentCulticExt := ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"]
    -- 1. Anti-free-lunch, anti-silent-omission, and anti-double-charge locks.
    compiledHinge3StreamProbe ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ ["R.SYN.MARK.13.32.KENOSIS"]) = none ∧
    compiledHinge3StreamProbe ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ ["R.SYN.MATT.24.36.KENOSIS"]) = none ∧
    compiledHinge3StreamProbe ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ ["R.JA.JOHN14.ECONOMIC_SUBORDINATION"]) = none ∧
    compiledHinge3StreamProbe ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ ["R.ER.REV5.AGENT_CULTIC_EXCEPTION"]) = none ∧
    compiledHinge3Outcome creationBase = none ∧
    compiledHinge3Outcome ("R.HIS.NICAEA.HELLENISTIC_ESCALATION" :: commissionedAgentRivalReadings) = none ∧
    (match compiledHinge3Outcome commissionedAgentRivalReadings with
      | some (bits, _, odds, st) =>
        bits == 0 && st == .commissionedAgentFavored && decide (odds < 1 / 100)
      | none => false) = true ∧
    -- 2. Cell 1 (Sole Creator, Kenotic + 3 bits): compiled ~271.11 : 1 Creator favored.
    compiledHinge3Outcome (creationBase ++ kenoticReadings) =
      some (3, 11835037966631504328920610519605617329517 / 5456851398244521523024822075325102500,
        11835037966631504328920610519605617329517 / 43654811185956172184198576602600820000, .creatorFavored) ∧
    -- 3. Cell 1 + Worship (Shipped Baseline: Sole Creator, Kenotic + 3 bits + Rev 5 + Pliny):
    --    direct monotone copy-star upper curve (~45,229.49 : 1) paired with the conservative
    --    generative shared-voice probability model (~173.23 : 1 at the 0.7% verbatim floor) and
    --    exact full-range [13/8, 371293/8] dependence bracket across c in [0, 1].
    (match compiledHinge3Outcome (creationBase ++ kenoticReadings ++ worshipExt) with
      | some (bits, _, odds, st) =>
        bits == 3 && st == .creatorFavored && decide (45229 < odds ∧ odds < 45230)
      | none => false) = true ∧
    (let svBaseline := sharedVoiceMarginalLR empiricalCrossStreamRate_4gramExcess (13 / 14) (1 / 14) 5 / 8
     let svMin := sharedVoiceMarginalLR 1 (13 / 14) (1 / 14) 5 / 8
     let svMax := sharedVoiceMarginalLR 0 (13 / 14) (1 / 14) 5 / 8
     173 < svBaseline ∧ svBaseline < 174 ∧
     svMin = 13 / 8 ∧ svMax = 371293 / 8 ∧
     svMin ≤ svBaseline ∧ svBaseline < 45229 ∧ (45230 : Rat) ≤ svMax) ∧
    -- 3a. Direct stream-list identity: the compiler's own shipped Cell 1 + worship projection
    --     list produces List.replicate 5 13 (linking the compiled 5 streams directly to
    --     (13/14, 1/14, 5) in sharedVoiceMarginalLR and empiricalJointLR c (List.replicate 5 13)).
    (let shippedReadings := creationBase ++ kenoticReadings ++ worshipExt
     let shippedProjs :=
       ((expandReadingsForCompilation shippedReadings).flatMap projectEntriesFast).filter
         isWeightedHinge3Projection
     shippedProjs = weightedHinge3ProjectionsOf shippedReadings ∧
     hinge3StreamFactors shippedProjs = List.replicate 5 13 ∧
     (13 / 14 : Rat) / (1 / 14) = 13 ∧
     ∀ c : Rat,
       aggregateHinge3PrerogativeBFWithCrossStream c shippedProjs =
         empiricalJointLR c (List.replicate 5 13)) ∧
    -- 3b. Three-rate empirical dependence sensitivity across all three registered SBLGNT
    --     cross-stream overlap rates (measured on NT Greek and applied uniformly across the
    --     5 streams, including Pliny): all six net 3-bit odds strictly exceed 1 (Creator favored).
    (let sv5 := sharedVoiceMarginalLR empiricalCrossStreamRate_5gramExcess (13 / 14) (1 / 14) 5 / 8
     let cs5 := empiricalJointLR empiricalCrossStreamRate_5gramExcess (List.replicate 5 13) / 8
     let sv4 := sharedVoiceMarginalLR empiricalCrossStreamRate_4gramExcess (13 / 14) (1 / 14) 5 / 8
     let cs4 := empiricalJointLR empiricalCrossStreamRate_4gramExcess (List.replicate 5 13) / 8
     let sv2 := sharedVoiceMarginalLR empiricalCrossStreamRate_content2gram (13 / 14) (1 / 14) 5 / 8
     let cs2 := empiricalJointLR empiricalCrossStreamRate_content2gram (List.replicate 5 13) / 8
     (549 < sv5 ∧ sv5 < 550) ∧ (46039 < cs5 ∧ cs5 < 46040) ∧
     (173 < sv4 ∧ sv4 < 174) ∧ (45229 < cs4 ∧ cs4 < 45230) ∧
     (13 < sv2 ∧ sv2 < 14) ∧ (32442 < cs2 ∧ cs2 < 32443) ∧
     (1 < sv5 ∧ 1 < cs5 ∧ 1 < sv4 ∧ 1 < cs4 ∧ 1 < sv2 ∧ 1 < cs2) ∧
     (sv2 < sv4 ∧ sv4 < sv5 ∧ cs2 < cs4 ∧ cs4 < cs5) ∧
     (sv5 < cs5 ∧ sv4 < cs4 ∧ sv2 < cs2)) ∧
    -- 4. Cell 2 (Sole Creator, 4-Saying Raw Dependence + 0 bits, including Matt 28:18): compiled ~0.70 : 1 Agent favored.
    compiledHinge3Outcome ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadings) =
      some (0, 277000212036737429929451439 / 395028471534156734847900250,
        277000212036737429929451439 / 395028471534156734847900250, .commissionedAgentFavored) ∧
    -- 5. Cell 3 (Instrumental, Kenotic + 3 bits): compiled ~10.06 : 1 Creator favored.
    (match compiledHinge3OutcomeWithMode .instrumentalCreation (creationBase ++ kenoticReadings) with
      | some (bits, _, odds, st) =>
        bits == 3 && st == .creatorFavored &&
        decide (odds = 17079235049633289427621838520588340113277 / 1697299058909975974521640658309119881600) &&
        decide (10 < odds ∧ odds < 11)
      | none => false) = true ∧
    -- 6. Cell 4 (Instrumental, 4-Saying Raw Dependence + 0 bits): compiled ~0.026 : 1 Agent favored.
    (match compiledHinge3OutcomeWithMode .instrumentalCreation ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadings) with
      | some (bits, _, odds, st) =>
        bits == 0 && st == .commissionedAgentFavored &&
        decide (odds = 36973194213542662788910161 / 1415499036121247581789312157) &&
        decide (1 / 50 < odds ∧ odds < 1 / 30)
      | none => false) = true ∧
    -- 7. Five-stream narrow corporate worship extension (+ Rev 5, + Pliny): compiled ~4.36 Creator favored.
    (match compiledHinge3OutcomeWithMode .instrumentalCreation ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadings ++ worshipExt) with
      | some (bits, _, odds, st) =>
        bits == 0 && st == .creatorFavored && decide (4 < odds ∧ odds < 5)
      | none => false) = true ∧
    -- 8. Five-stream Segal-Boyarin broad worship extension (+ Rev 5, + Pliny): compiled ~0.27 Agent favored.
    (match compiledHinge3OutcomeWithMode .instrumentalAndBroadCult ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadings ++ worshipExt) with
      | some (bits, _, odds, st) =>
        bits == 0 && st == .commissionedAgentFavored && decide (1 / 4 < odds ∧ odds < 3 / 10)
      | none => false) = true ∧
    -- 9. Symmetric Agent-buys-its-clause column across all four cells (15 - 15 = 0 bits; 12 - 15 = -3 bits):
    (match compiledHinge3Outcome (creationBase ++ kenoticReadings ++ agentCulticExt) with
      | some (bits, _, odds, st) =>
        bits == 0 && st == .creatorFavored && decide (2168 < odds ∧ odds < 2169)
      | none => false) = true ∧
    (match compiledHinge3Outcome (creationBase ++ depReadings ++ agentCulticExt) with
      | some (bits, _, odds, st) =>
        bits == -3 && st == .creatorFavored && decide (5 < odds ∧ odds < 6)
      | none => false) = true ∧
    (match compiledHinge3OutcomeWithMode .instrumentalCreation (creationBase ++ kenoticReadings ++ agentCulticExt) with
      | some (bits, _, odds, st) =>
        bits == 0 && st == .creatorFavored && decide (80 < odds ∧ odds < 81)
      | none => false) = true ∧
    (match compiledHinge3OutcomeWithMode .instrumentalCreation (creationBase ++ depReadings ++ agentCulticExt) with
      | some (bits, _, odds, st) =>
        bits == -3 && st == .commissionedAgentFavored && decide (1 / 5 < odds ∧ odds < 1 / 4)
      | none => false) = true := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    by norm_num [sharedVoiceMarginalLR, empiricalCrossStreamRate_4gramExcess],
    ?_,
    ?_,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · have hProjs :
        ((expandReadingsForCompilation (["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS",
          "R.ER.HEB1.ONTOLOGICAL_RADIANCE"] ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
          "R.JA.JOHN14.ECONOMIC_SUBORDINATION"] ++ ["R.ER.REV5.JOINT_COSMIC_WORSHIP",
          "R.HIS.PLINY.DIVINE_WORSHIP"])).flatMap projectEntriesFast).filter
          isWeightedHinge3Projection =
        weightedHinge3ProjectionsOf (["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS",
          "R.ER.HEB1.ONTOLOGICAL_RADIANCE"] ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
          "R.JA.JOHN14.ECONOMIC_SUBORDINATION"] ++ ["R.ER.REV5.JOINT_COSMIC_WORSHIP",
          "R.HIS.PLINY.DIVINE_WORSHIP"]) := by
      decide +kernel
    have hFac :
        hinge3StreamFactors
          (((expandReadingsForCompilation (["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS",
            "R.ER.HEB1.ONTOLOGICAL_RADIANCE"] ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
            "R.JA.JOHN14.ECONOMIC_SUBORDINATION"] ++ ["R.ER.REV5.JOINT_COSMIC_WORSHIP",
            "R.HIS.PLINY.DIVINE_WORSHIP"])).flatMap projectEntriesFast).filter
            isWeightedHinge3Projection) =
        List.replicate 5 13 := by
      decide +kernel
    refine ⟨hProjs, hFac, by norm_num, fun c => ?_⟩
    unfold aggregateHinge3PrerogativeBFWithCrossStream
    rw [hFac]
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte]
      rw [empiricalJointLR_zero_copy (fun w hw => by rw [List.eq_of_mem_replicate hw]; norm_num)]
    · simp only [hc, ↓reduceIte]
      unfold discountedStreamLR discountedStreamWithModel discountedSameDirectionWithModel singleAuthorJointLR
      have h1 : (List.replicate 5 (13 : Rat)).any (fun f => decide (f ≤ 0)) = false := by decide
      have h2 : (List.replicate 5 (13 : Rat)).filter (fun f => decide (1 < f)) = [13, 13, 13, 13, 13] := by decide
      have h3 : (List.replicate 5 (13 : Rat)).filter (fun f => decide (0 < f ∧ f < 1)) = [] := by decide
      rw [h1, h2, h3]
      simp [List.replicate]
  · have hCopyForm (c : Rat) : empiricalJointLR c (List.replicate 5 13) = 13 * (13 - 12 * c) ^ 4 := by
      rw [empiricalJointLR_replicate (by norm_num) (by decide)]
      ring
    simp only [hCopyForm]
    norm_num [sharedVoiceMarginalLR, empiricalCrossStreamRate_5gramExcess,
      empiricalCrossStreamRate_4gramExcess, empiricalCrossStreamRate_content2gram]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
/-- Primary-source Scripture readings drive the executable Hinge 3 verdict via
`ReadingBridge` on an isolated single-passage probe (`requireContestedHinge3 := false`)
under the live 154-dossier Stage 1 philology gate: Colossians 1:15-20
`CREATOR_SUPREMACY` compiles to `.creatorFavored`, `WISDOM_FIRST_AGENT` compiles
to `.commissionedAgentFavored`, and activating both simultaneously is rejected. -/
theorem primary_scripture_col1_flips_hinge3_verdict :
    (match compileProfileFromReadings "col1_creator" "" ["R.ER.COL1.CREATOR_SUPREMACY"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .creatorFavored
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "col1_agent" "" ["R.ER.COL1.WISDOM_FIRST_AGENT"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok p => (evalHinge3 p).status == .commissionedAgentFavored
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "col1_conflict" ""
        ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"] standardPhilologyDossiers
        neutralCalibrationBase .standard false with
      | .ok _ => false
      | .error _ => true) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 32768 in
/-- Frontier readings select their verdicts. The two sighting readings distinguish
    diagnostic from neutral sightings at the same break-even cost. -/
theorem frontier_mechanisms_reading_bridge_flips :
    (match compileProfileFromReadings "identity" ""
        ["R.PREMX.BIO.EMBODIED_NONDUPLICATE_CONTINUITY"] [] with
      | .ok p => (evalPersonalIdentity p).status == .numericalBearerContinuity
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "allocation" ""
        ["R.PREMX.GOV.HALL_NONFUNGIBLE_RECIPIENT_MATCH"] [] with
      | .ok p => (evalAllocation p).status == .bearerFloorPreservesRedress
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "independent_route" ""
        ["R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE"] [] with
      | .ok p => (evalSafeguarding p).status == .strengthenedSuiteSatisfied
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "discretionary_cutoff" ""
        ["R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY"] [] with
      | .ok p => (evalSafeguarding p).status == .staticComplianceExposesCountermodels
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "amplification" ""
        ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"] [] with
      | .ok p => (evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "deep_time" ""
        ["R.PREMX.BIO.DEEP_TIME_REPAIR_EPISTEMICALLY_OPEN"] [] with
      | .ok p => (evalHinge5 p).status == .symbolicReserveInterval
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "matched_forecasts" ""
        ["R.PREMX.H2.MATCHED_FORECASTS"] [] with
      | .ok p => (evalHinge2 p).status == .forecastMissing && decide (p.hinge2SightingRatio = 2)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "mortal_marginal" ""
        ["R.PREMX.H2.MORTAL_MARGINAL"] [] with
      | .ok p => (evalHinge2 p).status == .forecastMissing && decide (p.hinge2SightingRatio = 1)
      | .error _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Primary Scripture, empirical, and ethical readings drive executable verdicts
across all unified Hinge 4 branches (including neutral single-disclosure
candidates alongside repeated-invitation branches), Hinge 5 symbolic reserve vs.
zero-reserve collapse, and Allocation under the live Stage 1 philology gate. -/
theorem primary_readings_flip_hinge4_hinge5_and_allocation :
    (match compileProfileFromReadings "h4_rom5" "" ["R.ER.ROM5.UNIVERSAL_SYMMETRY"] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .undetermined
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_reception" "" ["R.ER.ROM5.FAITH_RECEPTION"] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .undetermined
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_margin" ""
        ["R.ER.ROM5.UNIVERSAL_SYMMETRY", "R.PREM.H4.UNIFORM_CAP"] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .almostSureReconciliation
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_matt10" "" ["R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .voluntaryConditionalCessationPossible
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_ect" "" ["R.GA.MATT25.46.ECT"] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .hardeningBreaksOpenFuture
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_heb6" "" ["R.CR.HEB6.IRREVERSIBLE_HARDENING_SEAL"] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .hardeningBreaksOpenFuture
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_osc" "" ["R.PREMX.H4.AUTONOMY_MAXIMAL"] [] with
      | .ok p => (evalHinge4 p).status == .endlessDeliberationPossible
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_single2" "" ["R.PREM.H4.SINGLE_DISCLOSURE_TWO_OUTCOME"] [] with
      | .ok p => (evalHinge4 p).status == .singleDisclosureTwoOutcome
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h4_single3" "" ["R.PREM.H4.SINGLE_DISCLOSURE_THREE_OUTCOME"] [] with
      | .ok p => (evalHinge4 p).status == .singleDisclosureThreeOutcome
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h5_reserve" "" ["R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"] [] with
      | .ok p => (evalHinge5 p).status == .symbolicReserveInterval
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "h5_parasitoid" "" ["R.EMPX.VANDEKAMP.PREHUMAN_PARASITOID_EXPLOITATION"] [] with
      | .ok p => (evalHinge5 p).status == .selectivePreventionCollapsesTowardZero
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "alloc_gen1" "" ["R.OT.GEN.1.26-28.SHARED_IMAGE"] standardPhilologyDossiers with
      | .ok p => (evalAllocation p).status == .bearerFloorPreservesRedress
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "alloc_util" "" ["R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST"] standardPhilologyDossiers with
      | .ok p => (evalAllocation p).status == .aggregateMaximumCanLeaveBearerUnrepaired
      | .error _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 32768 in
/-- Domain-validation boundary regression tests: out-of-range inputs and
contradictory reading bundles are rejected with `witnessTheorem = none`. -/
theorem domain_validation_and_consistency_guards :
    (evalHinge2 { baselineRestorativeDDF with hinge2SightingRatio := -1 }).status = .invalidLikelihoodRatio ∧
    (evalHinge2 { baselineRestorativeDDF with hinge2Mode := .observedResolutionQuery, hinge2ResolutionFactor := -1 }).witnessTheorem = none ∧
    (evalHinge3 { baselineRestorativeDDF with hinge3MiracleBF := 0 }).status = .invalidEvidenceFactor ∧
    (evalHinge3 { baselineRestorativeDDF with hinge3PrerogativeBF := 8, hinge3ExtraBits := 3 }).status = .tied ∧
    (evalHinge4 { baselineRestorativeDDF with hinge4Dynamics := .uniformCap 1 0, hinge4PermitsSeal := true }).status = .undefinedResistanceCap ∧
    (evalHinge4 { baselineRestorativeDDF with hinge4SealPolicy := .unrestrictedSeals, hinge4PermitsSeal := false }).status = .almostSureReconciliation ∧
    (evalHinge5 { baselineRestorativeDDF with hinge5ReserveWeight := 2 }).status = .invalidReserveWeight ∧
    (evalHinge5 { baselineRestorativeDDF with hinge5Mode := .selectivePreventionZero, hinge5ReserveWeight := 0, hinge5SelectiveCap := -1 }).status = .invalidSelectiveCap ∧
    (evalSignsAndCosmology baselineRestorativeDDF).status = .forecastMissing ∧
    profileReadingsConsistent { baselineRestorativeDDF with activeReadings := ["R.PREM.H1.NO_RESTORER"] } = false := by
  rewrite [baselineRestorativeDDF_eq_calibrated]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Primary Scripture, historical, and empirical readings drive executable verdicts
across the five expanded axes under the live Stage 1 philology gate: Ontology
Ground (Gen 1:1-3 ex nihilo vs BGV bounce), Modal Creation (Al-Ghazali vs strict
simplicity), Personal Identity (1 Cor 15 somatic continuity vs bereavement
baseline), Testimony Dependence (P66/P75 copy bound vs Tacitus independent
witness), and AI Standing (Bodien 2024 CMD vs reflex-threshold caution). -/
theorem expanded_axes_primary_reading_flips :
    (match compileProfileFromReadings "ont_gen1" "" ["R.OT.GEN.1.1-3.EX_NIHILO"] standardPhilologyDossiers with
      | .ok p => (evalOntologyGround p).status == .wellFoundedSelfExistentGround
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "ont_bounce" "" ["R.EMP.BGV.QUANTUM_BOUNCE"] [] with
      | .ok p => (evalOntologyGround p).status == .bruteOrInfiniteRegressOpen
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "mod_ghazali" "" ["R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"] standardPhilologyDossiers with
      | .ok p => (evalModalCreation p).status == .creativeFreedomL0
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "mod_simple" "" ["R.HISX.AQUINAS.ST.STRICT_SIMPLICITY"] standardPhilologyDossiers with
      | .ok p => (evalModalCreation p).status == .globalModalCollapseL4
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "id_1cor15" "" ["R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"] standardPhilologyDossiers with
      | .ok p => (evalPersonalIdentity p).status == .numericalBearerContinuity
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "id_elsaesser" "" ["R.EMP.ELSAESSER.BEREAVEMENT_BASELINE"] [] with
      | .ok p => (evalPersonalIdentity p).status == .qualitativeReplicaFailsRedress
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "test_p66" "" ["R.HIS.P66P75.COPY_DEPENDENCE_BOUND"] standardPhilologyDossiers with
      | .ok p => (evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "test_tacitus" "" ["R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"] standardPhilologyDossiers with
      | .ok p => (evalTestimonyDependence p).status == .independentWitnessProduct
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "ai_bodien" "" ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"] [] with
      | .ok p => (evalAIStanding p).status == .openUnderdeterminedStanding
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "ai_reflex" "" ["R.EMP.NOCICEPTION.REFLEX_THRESHOLD_CAUTION"] [] with
      | .ok p => (evalAIStanding p).status == .behavioralSufficiencyRefutedByTwins
      | .error _ => false) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- The ten active direct empirical queries used for safeguarding, synoptic
copying, and AI/CMD verdict readouts (Crook 2014 squid survival bounds are
retired from scored Hinge 5). -/
def logicEngineEmpiricalBoundQueries : List (String × String) :=
  [ ("SRC.EMP.SAFEGUARDING.IICSA", "no_action_taken_given_contemporaneous_disclosure")
  , ("SRC.EMP.DISCLOSURE.DELAY", "mean_institutional_disclosure_delay_years")
  , ("SRC.EMPX.FERGUSON.FALSE.REPORT.2016", "confirmed_false_sexual_assault_report_rate_95ci")
  , ("SRC.EMPX.HONORE.SYNOPTIC.1968", "matt_mark_triple_verbatim_share")
  , ("SRC.EMPX.HONORE.SYNOPTIC.1968", "mark_luke_triple_verbatim_share")
  , ("SRC.EMPX.HONORE.SYNOPTIC.1968", "john_synoptic_overlap_share")
  , ("SRC.EMPX.BODIEN.CMD.2024", "cmd_rate_no_observable_command_response")
  , ("SRC.EMPX.COGITATE.CONSCIOUSNESS.2025", "theories_substantively_challenged_share")
  , ("SRC.EMPX.BETLEY.MISALIGNMENT.2026", "gpt4o_insecure_selected_8q_misalignment_rate")
  , ("SRC.EMPX.FARQUHAR.HALLUCINATION.2024", "sentence_length_mean_auroc_semantic_entropy_30combos")
  ]

set_option maxRecDepth 32768 in
/-- Every cached verdict readout equals the field selected from its source interval. -/
theorem logicEngine_cached_bounds_eq_live :
    leIicsaNoAct = empPoint "SRC.EMP.SAFEGUARDING.IICSA" "no_action_taken_given_contemporaneous_disclosure" ∧
    leAuDelay = empPoint "SRC.EMP.DISCLOSURE.DELAY" "mean_institutional_disclosure_delay_years" ∧
    leFergMax = empUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016" "confirmed_false_sexual_assault_report_rate_95ci" ∧
    leHonoreMt = empPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "matt_mark_triple_verbatim_share" ∧
    leHonoreLk = empPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_luke_triple_verbatim_share" ∧
    leHonoreJohnHi = empUpper "SRC.EMPX.HONORE.SYNOPTIC.1968" "john_synoptic_overlap_share" ∧
    leBodienCmd = empPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response" ∧
    leCogitateChall = empPoint "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025" "theories_substantively_challenged_share" ∧
    leBetleyMisalign = empPoint "SRC.EMPX.BETLEY.MISALIGNMENT.2026" "gpt4o_insecure_selected_8q_misalignment_rate" ∧
    leFarquharAUROC = empPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_semantic_entropy_30combos" := by
  decide +kernel

private theorem lookupEmpiricalBound_resolves_in_allDeepSources {srcId lbl : String}
    {iv : DDF.Sources.RationalInterval}
    (h : lookupEmpiricalBound srcId lbl = some iv) :
    ∃ rec ∈ DDF.Sources.allDeepSources, ∃ e,
      rec.id = srcId ∧ rec.payload = .empirical e ∧ (lbl, iv) ∈ e.quantitativeBounds :=
  DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.lookupHingeEmpiricalBound_provenance h

/-- Kernel-checked verification that all 10 active `(sourceId, boundLabel)`
empirical bound queries called by `LogicEngine` resolve to `some iv` (with
`iv.point = some _` so `empPoint` and `empUpper` never fall back to `0`) inside
`DDF.Sources.allDeepSources`. -/
theorem logicEngine_all_10_empirical_bounds_resolve :
    logicEngineEmpiricalBoundQueries.length = 10 ∧
    (logicEngineEmpiricalBoundQueries.all fun p =>
      match lookupEmpiricalBound p.1 p.2 with
      | some iv => iv.point.isSome
      | none => false) = true ∧
    (∀ p ∈ logicEngineEmpiricalBoundQueries,
      ∃ rec ∈ DDF.Sources.allDeepSources, ∃ e iv,
        rec.id = p.1 ∧ rec.payload = .empirical e ∧ (p.2, iv) ∈ e.quantitativeBounds) := by
  have hCheck :
      logicEngineEmpiricalBoundQueries.length = 10 ∧
      (logicEngineEmpiricalBoundQueries.all fun p =>
        match lookupEmpiricalBound p.1 p.2 with
        | some iv => iv.point.isSome
        | none => false) = true := by
    decide +kernel
  refine ⟨hCheck.1, hCheck.2, fun p hp => ?_⟩
  have hAll := List.all_eq_true.mp hCheck.2 p hp
  cases hLk : lookupEmpiricalBound p.1 p.2 with
  | none => simp [hLk] at hAll
  | some iv =>
    obtain ⟨rec, hRecMem, e, hId, hPay, hBnd⟩ := lookupEmpiricalBound_resolves_in_allDeepSources hLk
    exact ⟨rec, hRecMem, e, iv, hId, hPay, hBnd⟩

/-- Backward-compatible theorem alias retained for registered conclusion
`K.MAT.073` (which proves the exact 10 active empirical bound queries after
Crook 2014's 3 retired Hinge 5 bounds were removed from scored Hinge 5). -/
theorem logicEngine_all_13_empirical_bounds_resolve :
    logicEngineEmpiricalBoundQueries.length = 10 ∧
    (logicEngineEmpiricalBoundQueries.all fun p =>
      match lookupEmpiricalBound p.1 p.2 with
      | some iv => iv.point.isSome
      | none => false) = true ∧
    (∀ p ∈ logicEngineEmpiricalBoundQueries,
      ∃ rec ∈ DDF.Sources.allDeepSources, ∃ e iv,
        rec.id = p.1 ∧ rec.payload = .empirical e ∧ (p.2, iv) ∈ e.quantitativeBounds) :=
  logicEngine_all_10_empirical_bounds_resolve

set_option maxRecDepth 32768 in
/-- Exact status-change and numeric-change vector across all 22 sensitivity perturbations. -/
theorem sensitivityMatrix_exact_effects :
    computeSensitivityMatrix.map (fun r => (r.affectedAxes, r.changedNumericAxes)) =
      [(["Hinge 1"], []), (["Hinge 1"], []), (["Hinge 2"], []), ([], ["Hinge 2"]),
       (["Hinge 3"], []), (["Hinge 3"], []), (["Hinge 3"], []), ([], ["Hinge 4"]),
       (["Hinge 4"], []), (["Hinge 4"], []), (["Hinge 4"], []), (["Hinge 4"], []),
       (["Hinge 4"], []),
       (["Hinge 5"], []), ([], ["Hinge 5"]), (["Safeguarding"], []), (["Allocation"], []),
       (["Ontology Ground"], []), (["Modal Creation"], []), (["Personal Identity"], []),
       (["Testimony Dependence"], []), (["AI Standing"], [])] := by
  rewrite [computeSensitivityMatrix, baselineRestorativeDDF_eq_calibrated]
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
/-- Partition completeness theorem: for every one of the 22 rows in
`computeSensitivityMatrix`, the disjoint union of `affectedAxes`,
`changedNumericAxes`, and `invariantAxes` is an exact permutation of all 13
evaluated kernel axes (so no perturbation ever drops or duplicates an axis). -/
theorem sensitivityMatrix_partitions_all_axes :
    ∀ row ∈ computeSensitivityMatrix,
      (row.affectedAxes ++ row.changedNumericAxes ++ row.invariantAxes).Perm
        ((evaluateProfile baselineRestorativeDDF).verdicts.map ComputedVerdict.axis) := by
  have consistent : profileReadingsConsistent baselineRestorativeDDF = true :=
    List.all_eq_true.mp standardProfiles_reading_consistent _ List.mem_cons_self
  have admissible :
      profileReviewedAndAdmissibleStrict standardPhilologyDossiers baselineRestorativeDDF.activeReadings = true := by
    rewrite [baselineRestorativeDDF_eq_calibrated]
    decide +kernel
  have attested :
      profileNumericallyAttested baselineRestorativeDDF standardPhilologyDossiers = true := by
    rewrite [baselineRestorativeDDF_eq_calibrated]
    decide +kernel
  have axes : (evaluateProfile baselineRestorativeDDF).verdicts.map ComputedVerdict.axis =
      ["Hinge 1", "Hinge 2", "Hinge 3", "Hinge 4", "Hinge 5", "Safeguarding", "Allocation",
       "Ontology Ground", "Modal Creation", "Personal Identity", "Testimony Dependence",
       "AI Standing", "Signs and Cosmology"] := calc
    _ = (profileEvaluators.map fun evaluate => evaluate baselineRestorativeDDF).map ComputedVerdict.axis := by
      simp only [evaluateProfile, admissible, consistent, attested, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
    _ = _ := by rewrite [baselineRestorativeDDF_eq_calibrated]; decide +kernel
  rewrite [axes, computeSensitivityMatrix, baselineRestorativeDDF_eq_calibrated]
  decide +kernel

/-! ## Kernel Hardening Regression Theorems (Kernel-Verified) -/

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Unified Clause-Accounting & Anti-Double-Charge Regression: closes BOTH
per-passage mixed-clause bypasses (`KAA`, `KKA`) AND formal-premise bypasses
(`R.PREM.H3.INCARNATION_PENALTY_BITS` + Agent limitation sayings) AND the
symmetric Agent-side bypass (`Rev 5 AGENT_CULTIC_EXCEPTION` + `Pliny DIVINE_WORSHIP`
or `R.PREM.H3.CREATOR_SHORTER_BITS` + `Pliny DIVINE_WORSHIP`), while preserving
legitimate mixed readings across non-double-charged passages (e.g., clean Cell 2
at ~6.41:1 and balanced 15-vs-15 clauses). -/
theorem w17_hinge3_unified_clause_and_double_charge_blocked :
    let creationBase :=
      ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE"]
    let threeAgent :=
      ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    let threeKenotic :=
      ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]
    -- 1. Clean 3-passage raw dependence compiles at 0 bits (~6.41:1 Creator).
    (match compileProfileFromReadings "w17_clean_aaa" "" (creationBase ++ threeAgent) standardPhilologyDossiers with
      | .ok p => p.hinge3ExtraBits == 0 && (evalHinge3 p).status == .creatorFavored
      | .error _ => false) = true ∧
    -- 2. Formal-premise bypass is REJECTED (same as Nicaea primary clause).
    (compileProfileFromReadings "w17_rt1_formal_bypass" ""
      (creationBase ++ threeAgent ++ ["R.PREM.H3.INCARNATION_PENALTY_BITS"])
      standardPhilologyDossiers).isOk = false ∧
    (compileProfileFromReadings "w17_rt1_nicaea_equiv" ""
      (creationBase ++ threeAgent ++ ["R.HIS.NICAEA.HELLENISTIC_ESCALATION"])
      standardPhilologyDossiers).isOk = false ∧
    -- 3. Per-passage mixed-clause bypasses (KAA, KKA) are REJECTED.
    (compileProfileFromReadings "w17_fable_kaa" ""
      (creationBase ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"])
      standardPhilologyDossiers).isOk = false ∧
    (compileProfileFromReadings "w17_fable_kka" ""
      (creationBase ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"])
      standardPhilologyDossiers).isOk = false ∧
    -- 4. Symmetric Agent-side double-charge bypasses (primary and formal) are REJECTED.
    (compileProfileFromReadings "w17_agent_double_primary" ""
      (creationBase ++ threeAgent ++ ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.HIS.PLINY.DIVINE_WORSHIP"])
      standardPhilologyDossiers).isOk = false ∧
    (compileProfileFromReadings "w17_agent_double_formal" ""
      (creationBase ++ threeAgent ++ ["R.PREM.H3.CREATOR_SHORTER_BITS", "R.HIS.PLINY.DIVINE_WORSHIP"])
      standardPhilologyDossiers).isOk = false ∧
    -- 5. Legitimate balanced clauses (both sides buy 3-bit clause -> 15 vs 15 = 0 net bits) SUCCEED.
    (match compileProfileFromReadings "w17_balanced_control" ""
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ threeKenotic ++
        ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"])
      standardPhilologyDossiers with
      | .ok p =>
        p.hinge3CreatorGrossBits == 15 && p.hinge3AgentGrossBits == 15 &&
        p.hinge3ExtraBits == 0 && (evalHinge3 p).status == .creatorFavored
      | .error _ => false) = true := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 32768 in
/-- Hinge 5 Zero-Reserve Consistency Regression: enforces `selectivePreventionZero -> w = 0`.
Setting `mode = selectivePreventionZero` with `w = 1/2`, `q = 1/2`, `n = 2`
NEVER emits `SelectivePreventionCollapsesTowardZero` with a `[1/2, 5/8]` floor;
it returns `.invalidReserveWeight` with `witnessTheorem = none` and fails
`profileDomainsValid` and compilation. -/
theorem w17_hinge5_zero_reserve_contradiction_rejected :
    let bad := { neutralCalibrationBase with
      hinge5Mode := .selectivePreventionZero
      hinge5ReserveWeight := 1 / 2
      hinge5SelectiveCap := 1 / 2
      hinge5AnimalEpisodes := 2 }
    (evalHinge5 bad).status = .invalidReserveWeight ∧
    (evalHinge5 bad).witnessTheorem = none ∧
    profileDomainsValid bad = false ∧
    (compileProfileFromReadings "w17_bad_h5" "" [] [] bad).isOk = false := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Philology & Registry Review-Gate Regression: closes all three review-gate
bypass edge cases from `ReadingBoundaryChecks.differing_review_gates`:
1. Unreviewed `"R.GA.NONEXISTENT"` is rejected by `compileProfileFromReadings`
   under BOTH `standardPhilologyDossiers` AND `[]`, AND gets
   `isPhilologicallyAdmissible = false` in `evaluateProfile`.
2. Real ruled-out `"R.PHIL.CG011.R1"` is rejected even when `dossiers := []`.
3. Unregistered premise and empirical fixture IDs (such as `"R.PREM.NOT_A_REAL_SETTING"`
   and unregistered test-fixture prefixes) are all rejected under `standardPhilologyDossiers`.
4. `compileCertifiedProfileFromReadings` rejects empty dossiers unconditionally. -/
theorem w17_philology_and_registry_gates_closed :
    let unknownText := ["R.GA.NONEXISTENT"]
    let uncheckedProfile := { neutralCalibrationBase with activeReadings := unknownText }
    (compileProfileFromReadings "probe" "probe" unknownText standardPhilologyDossiers).isOk = false ∧
    (compileProfileFromReadings "probe" "probe" unknownText []).isOk = false ∧
    (compileProfileFromReadings "probe" "probe" ["R.PHIL.CG011.R1"] []).isOk = false ∧
    (evaluateProfile uncheckedProfile standardPhilologyDossiers).isPhilologicallyAdmissible = false ∧
    (compileProfileFromReadings "probe" "probe" ["R.PREM.NOT_A_REAL_SETTING"] standardPhilologyDossiers).isOk = false ∧
    (compileProfileFromReadings "probe" "probe" ["R.PREM.W16.FIXTURE"] standardPhilologyDossiers).isOk = false ∧
    (compileProfileFromReadings "probe" "probe" ["R.EMP.W16.FIXTURE"] standardPhilologyDossiers).isOk = false ∧
    (compileCertifiedProfileFromReadings "empty_doss" "" [] []).isOk = false := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- Numerical Provenance Attestation & Domain-Guard Regression: numerical provenance
attestation, domain validation, copy-discount positivity, mutual-exclusion family
conflicts, and certified H3 contested-passage coverage across EVERY score-producing route. -/
theorem w17_numerical_attestation_and_p1_guards :
    let tampered := { baselineRestorativeDDF with hinge3PrerogativeBF := 1 }
    let fakeDossier : PhilologicalDossier :=
      { (default : PhilologicalDossier) with
        dossierId := "PHIL.TEST.FAKE_PREM"
        readingVerdicts :=
          [ { readingId? := some "R.PREM.NOT_A_REAL_SETTING"
              readingLabel := "Fake premise"
              status := .linguisticallyAdmissible
              grammaticalReason := "Adversarial custom-dossier test" } ] }
    profileReadingsConsistent tampered = false ∧
    profileNumericallyAttested tampered = false ∧
    (evaluateProfile tampered standardPhilologyDossiers).isReadingConsistent = false ∧
    profileNumericallyAttested baselineRestorativeDDF = true ∧
    (compileProfileFromReadings "neg_h2_res" "" [] []
      { neutralCalibrationBase with hinge2ResolutionFactor := -1 }).isOk = false ∧
    discountedStreamLR 0 [0, -2, 4] = 0 ∧
    (discountedStreamWithModelChecked .singleVoiceCommonShock 0 [0, -2, 4]).isOk = false ∧
    (compileProfileFromReadings "rom9_conflict" ""
      ["R.ER.ROM9.CHRIST_AS_GOD", "R.ER.ROM9.SPLIT_ACCLAMATION"]
      standardPhilologyDossiers neutralCalibrationBase .standard false).isOk = false ∧
    (compileProfileFromReadings "2thess1_conflict" ""
      ["R.ER.2THESS1.CONDITIONAL_EXTINCTION", "R.ER.2THESS1.ETERNAL_EXCLUSION"]
      standardPhilologyDossiers).isOk = false ∧
    (compileCertifiedProfileFromReadings "cert_lone_prem" "" ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]).isOk = false ∧
    (compileCertifiedProfileFromReadings "cert_lone_kenosis" "" ["R.SYN.MARK.13.32.KENOSIS"]).isOk = false ∧
    (compileCertifiedProfileFromReadings "cert_lone_rev5" "" ["R.ER.REV5.AGENT_CULTIC_EXCEPTION"]).isOk = false ∧
    -- Cross-model audit regressions for opposing-clause stacking, tampering, and custom dossiers:
    -- (a) Stacking R.PREM.H3.COMMISSIONED_AGENT_SUFFICES onto kenotic readings is rejected.
    (compileCertifiedProfileFromReadings "kenotic_stack_agent_prem" ""
      ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
       "R.JA.JOHN14.ECONOMIC_SUBORDINATION", "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]).isOk = false ∧
    (compileProfileFromReadings "agent_clause_stack_creator_prem" ""
      ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
      standardPhilologyDossiers neutralCalibrationBase .standard false).isOk = false ∧
    -- (b) Tampering hinge3PrerogativeBF := 2 on a compiled H4-only profile fails evaluateProfile directly.
    (match compileCertifiedProfileFromReadings "h4_only" "H4 Only" ["R.PREMX.H4.SCALAR_MARGIN"] with
      | .ok p =>
        let pTampered := { p with hinge3PrerogativeBF := 2 }
        let ev := evaluateProfile pTampered standardPhilologyDossiers
        !ev.isReadingConsistent &&
        ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile]
      | .error _ => false) = true ∧
    -- (c) Custom dossier marking fake R.PREM.NOT_A_REAL_SETTING admissible still fails certified compilation and evaluateProfile.
    (compileCertifiedProfileFromReadings "fake_prem_custom" "" ["R.PREM.NOT_A_REAL_SETTING"] [fakeDossier]).isOk = false ∧
    (evaluateProfile { neutralCalibrationBase with activeReadings := ["R.PREM.NOT_A_REAL_SETTING"] }
      [fakeDossier]).isPhilologicallyAdmissible = false := by
  dsimp only
  rw [baselineRestorativeDDF_eq_calibrated]
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## Certification, Sentinel-First, and Registry-Gate Hardening Theorems (Kernel-Verified) -/

/-- All 13 individual axis evaluators fail closed on `invalidProfileSentinel`,
returning `.inconsistentProfile` with `witnessTheorem = none` (never leaking
`.undetermined` or `.tied` on a failed/UNSAT sentinel). -/
theorem invalidProfileSentinel_all_13_evaluators_inconsistent (pid lbl : String) :
    let s := invalidProfileSentinel pid lbl
    profileDomainsValid s = false ∧
    (evalHinge1 s).status = .inconsistentProfile ∧ (evalHinge1 s).witnessTheorem = none ∧
    (evalHinge2 s).status = .inconsistentProfile ∧ (evalHinge2 s).witnessTheorem = none ∧
    (evalHinge3 s).status = .inconsistentProfile ∧ (evalHinge3 s).witnessTheorem = none ∧
    (evalHinge4 s).status = .inconsistentProfile ∧ (evalHinge4 s).witnessTheorem = none ∧
    (evalHinge5 s).status = .inconsistentProfile ∧ (evalHinge5 s).witnessTheorem = none ∧
    (evalSafeguarding s).status = .inconsistentProfile ∧ (evalSafeguarding s).witnessTheorem = none ∧
    (evalAllocation s).status = .inconsistentProfile ∧ (evalAllocation s).witnessTheorem = none ∧
    (evalOntologyGround s).status = .inconsistentProfile ∧ (evalOntologyGround s).witnessTheorem = none ∧
    (evalModalCreation s).status = .inconsistentProfile ∧ (evalModalCreation s).witnessTheorem = none ∧
    (evalPersonalIdentity s).status = .inconsistentProfile ∧ (evalPersonalIdentity s).witnessTheorem = none ∧
    (evalTestimonyDependence s).status = .inconsistentProfile ∧ (evalTestimonyDependence s).witnessTheorem = none ∧
    (evalAIStanding s).status = .inconsistentProfile ∧ (evalAIStanding s).witnessTheorem = none ∧
    (evalSignsAndCosmology s).status = .inconsistentProfile ∧ (evalSignsAndCosmology s).witnessTheorem = none := by
  dsimp only [invalidProfileSentinel]
  refine ⟨rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Every expanded active reading across all 7 standard profiles is registered
in `DDF.Sources.allReadings` (`DDF.Sources.hasReadingIdFast = true`). -/
theorem standardProfiles_all_readings_registered :
    standardProfileSpecs.all (fun spec =>
      (expandReadingsForCompilation spec.declaredReadings).all DDF.Sources.hasReadingIdFast) = true := by
  decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Concrete `CertifiedProfile` witness for `baselineRestorativeDDF`. -/
def baselineRestorativeCertifiedProfile : CertifiedProfile where
  profile := baselineRestorativeDDF
  rawReadings := baselineRestorativeReadings
  dossiers := standardPhilologyDossiers
  h3Mode := .standard
  clauseMode := .globalClause
  certified := by
    rw [baselineRestorativeDDF_eq_calibrated]
    decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Certification & Registry-Gate Hardening Regression Theorem:
1. Directly refutes `ProfileBoundaryReview.opposite_verdicts`: raw uncertified
   `["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]` and
   `["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]` are REJECTED by `evaluateProfile`
   (`isReadingConsistent = false`, `verdicts.map status = [.inconsistentProfile]`),
   while `evaluateExploratoryProfile` explicitly flags `isCertified = false`.
2. Directly refutes `ProfileBoundaryReview.unregistered_with_custom_dossier`:
   `["R.GA.NONEXISTENT"]` with a caller-supplied custom dossier `[fake]` is
   REJECTED by `compileProfileFromReadings`, `compileCertifiedProfileFromReadings`,
   `evaluateProfile` (`isPhilologicallyAdmissible = false`), and
   `evaluateExploratoryProfile` (`evaluation.isPhilologicallyAdmissible = false`).
3. Verifies `Hinge3ClauseAccountingMode`: `.globalClause` (default) rejects
   mixed contested sayings (`KAA`, `KKA`, `AAK`); `.passageSpecific` also
   rejects split-Olivet `KAA` (since `Mark 13:32` and `Matt 24:36` share
   `"synoptic:olivet_hour_saying"` via `synopticSourcePericopeKey`), while
   compiling cross-pericope `KKA` and `AAK` cleanly through `evaluateProfile`,
   and STILL rejects both global-side double charges
   (`R.HIS.NICAEA.HELLENISTIC_ESCALATION`) and same-passage conflicts
   (`MARK.13.32.KENOSIS` + `MARK.13.32.AGENT`).
4. Verifies `baselineRestorativeCertifiedProfile` passes `evaluateCertifiedProfile`. -/
theorem astra_wave1_certification_and_registry_gates_closed :
    let fakeTextDossier : PhilologicalDossier :=
      { (default : PhilologicalDossier) with
        dossierId := "PHIL.TEST.NONEXISTENT"
        readingVerdicts :=
          [ { readingId? := some "R.GA.NONEXISTENT"
              readingLabel := "Artificial"
              status := .linguisticallyAdmissible
              grammaticalReason := "Unregistered textual test" } ] }
    let creationBase :=
      ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE"]
    let mixedKAA :=
      creationBase ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    let mixedKKA :=
      creationBase ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    let mixedAAK :=
      creationBase ++ ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]
    -- 1. Raw H3 premises rejected by strict evaluateProfile and flagged uncertified in exploratory mode.
    (match compileProfileFromReadings "raw_creator" "" ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
        standardPhilologyDossiers neutralCalibrationBase .standard false with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        let exp := evaluateExploratoryProfile p standardPhilologyDossiers
        !ev.isReadingConsistent &&
        ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile] &&
        !exp.isCertified && exp.evaluation.isReadingConsistent &&
        (exp.evaluation.verdicts[2]?).any (fun v => v.status == .creatorFavored)
      | .error _ => false) = true ∧
    (match compileProfileFromReadings "raw_agent" "" ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
        standardPhilologyDossiers neutralCalibrationBase .standard false with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        let exp := evaluateExploratoryProfile p standardPhilologyDossiers
        !ev.isReadingConsistent &&
        ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile] &&
        !exp.isCertified && exp.evaluation.isReadingConsistent &&
        (exp.evaluation.verdicts[2]?).any (fun v => v.status == .commissionedAgentFavored)
      | .error _ => false) = true ∧
    -- 2. Custom dossier cannot smuggle unregistered "R.GA.NONEXISTENT" into compiler or evaluateProfile.
    (compileProfileFromReadings "x" "x" ["R.GA.NONEXISTENT"] [fakeTextDossier]).isOk = false ∧
    (compileCertifiedProfileFromReadings "x" "x" ["R.GA.NONEXISTENT"] [fakeTextDossier]).isOk = false ∧
    (evaluateProfile { neutralCalibrationBase with activeReadings := ["R.GA.NONEXISTENT"] }
      [fakeTextDossier]).isPhilologicallyAdmissible = false ∧
    (evaluateExploratoryProfile { neutralCalibrationBase with activeReadings := ["R.GA.NONEXISTENT"] }
      [fakeTextDossier]).evaluation.isPhilologicallyAdmissible = false ∧
    -- 3. Hinge3ClauseAccountingMode: .globalClause rejects KAA/KKA/AAK; .passageSpecific rejects split-Olivet KAA
    --    while compiling & certifying cross-pericope KKA and AAK cleanly.
    (compileCertifiedProfileFromReadings "global_kaa" "" mixedKAA standardPhilologyDossiers .standard .globalClause).isOk = false ∧
    (compileCertifiedProfileFromReadings "global_kka" "" mixedKKA standardPhilologyDossiers .standard .globalClause).isOk = false ∧
    (compileCertifiedProfileFromReadings "global_aak" "" mixedAAK standardPhilologyDossiers .standard .globalClause).isOk = false ∧
    (compileCertifiedProfileFromReadings "ps_kaa" "" mixedKAA standardPhilologyDossiers .standard .passageSpecific).isOk = false ∧
    (match compileCertifiedProfileFromReadings "ps_kka" "" mixedKKA standardPhilologyDossiers .standard .passageSpecific with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        p.hinge3ClauseAccountingMode == .passageSpecific &&
        p.hinge3ExtraBits == 3 &&
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent
      | .error _ => false) = true ∧
    (match compileCertifiedProfileFromReadings "ps_aak" "" mixedAAK standardPhilologyDossiers .standard .passageSpecific with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        p.hinge3ClauseAccountingMode == .passageSpecific &&
        p.hinge3ExtraBits == 3 &&
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent
      | .error _ => false) = true ∧
    -- Even under .passageSpecific, global-side clauses and same-passage conflicts remain rejected.
    (compileCertifiedProfileFromReadings "ps_global_nicaea" ""
      ("R.HIS.NICAEA.HELLENISTIC_ESCALATION" :: mixedKKA)
      standardPhilologyDossiers .standard .passageSpecific).isOk = false ∧
    (compileCertifiedProfileFromReadings "ps_same_passage" ""
      ("R.SYN.MARK.13.32.AGENT" :: mixedKKA)
      standardPhilologyDossiers .standard .passageSpecific).isOk = false ∧
    -- 4. CertifiedProfile evaluation passes for baselineRestorativeCertifiedProfile.
    (evaluateCertifiedProfile baselineRestorativeCertifiedProfile).isPhilologicallyAdmissible = true ∧
    (evaluateCertifiedProfile baselineRestorativeCertifiedProfile).isReadingConsistent = true := by
  dsimp only
  repeat' apply And.intro
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (evaluateCertifiedProfile_passes baselineRestorativeCertifiedProfile).1
  · exact (evaluateCertifiedProfile_passes baselineRestorativeCertifiedProfile).2.1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Irrevocable Veto Floor, Sentinel-First Guard, Passage Clause Scopes, and Matt 28:18 Guard Regression Theorem:
1. **Irrevocable standard veto floor:** a caller-supplied replacement
   dossier marking `"R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"`
   `.linguisticallyAdmissible` is STILL rejected by `compileProfileFromReadings`,
   `compileCertifiedProfileFromReadings`, `evaluateProfile`, and
   `evaluateExploratoryProfile`.
2. **`evalHinge3` sentinel-first guard:** mutating `invalidProfileSentinel`
   with positive `hinge3PrerogativeBF` (`1`, `13`, or via `applyRelationalReading`)
   STILL returns `.inconsistentProfile` with `witnessTheorem = none`.
3. **Registry-derived passage clause scopes:** all 9 passage-level
   clause readings match their authoritative `readingSourceIdFast` `sourceId`,
   and `.passageSpecific` anti-double-charging blocks Pliny, Kefar Othnay,
   Melito, and Polycarp when paired with their opposing worship readings.
4. **`Matt 28:18` double-charge guard:** pairing Creator kenosis
   with `R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE` is flagged as a double charge
   and rejected by `compileProfileFromReadings`. -/
theorem astra_wave1_catches_a1_a2_a6_and_matt28_guard :
    let luke17Misread := "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
    let unvetoDossier : PhilologicalDossier :=
      { (default : PhilologicalDossier) with
        dossierId := "PHIL.TEST.UNVETO_LUKE17"
        readingVerdicts :=
          [ { readingId? := some luke17Misread
              readingLabel := "Forged un-veto"
              status := .linguisticallyAdmissible
              grammaticalReason := "Adversarial replacement dossier test" } ] }
    let s := invalidProfileSentinel "bad" "bad"
    let s1 := { s with hinge3PrerogativeBF := 1 }
    let s13 := { s with hinge3PrerogativeBF := 13 }
    let sRel := applyRelationalReading s "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
    let passageClauses : List String :=
      [ "R.SYN.MARK.13.32.KENOSIS"
      , "R.SYN.MATT.24.36.KENOSIS"
      , "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
      , "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
      , "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
      , "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION"
      , "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"
      , "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"
      , "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" ]
    -- Catch A1: replacement dossier cannot un-veto Luke 17 misreading.
    (compileProfileFromReadings "unveto_raw" "" [luke17Misread] [unvetoDossier]).isOk = false ∧
    (compileCertifiedProfileFromReadings "unveto_cert" "" [luke17Misread] [unvetoDossier]).isOk = false ∧
    (evaluateProfile { neutralCalibrationBase with activeReadings := [luke17Misread] }
      [unvetoDossier]).isPhilologicallyAdmissible = false ∧
    (evaluateExploratoryProfile { neutralCalibrationBase with activeReadings := [luke17Misread] }
      [unvetoDossier]).evaluation.isPhilologicallyAdmissible = false ∧
    -- Catch A2: sentinel guard precedes factor checks in evalHinge3.
    (evalHinge3 s1).status = .inconsistentProfile ∧ (evalHinge3 s1).witnessTheorem = none ∧
    (evalHinge3 s13).status = .inconsistentProfile ∧ (evalHinge3 s13).witnessTheorem = none ∧
    (evalHinge3 sRel).status = .inconsistentProfile ∧ (evalHinge3 sRel).witnessTheorem = none ∧
    -- Catch A6: all 9 passage clauses derive exact registry sourceId and trigger .passageSpecific double-charge.
    passageClauses.all (fun rid =>
      match clauseEntriesOfReading rid, readingSourceIdFast rid with
      | [entry], some sid => entry.scope == .passage sid
      | _, _ => false) = true ∧
    (normalizeHinge3Clauses ["R.HIS.PLINY.DIVINE_WORSHIP", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge = true ∧
    (normalizeHinge3Clauses ["R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS", "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge = true ∧
    (normalizeHinge3Clauses ["R.HISC.MELITO.PRENICENE_CREATOR_LITURGY", "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge = true ∧
    (normalizeHinge3Clauses ["R.HISC.POLYCARP.WORSHIP_BOUNDARY", "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge = true ∧
    -- Finding 2.1: Matt 28:18 conferred rule paired with Creator kenosis triggers double-charge guard.
    (normalizeHinge3Clauses ["R.SYN.MARK.13.32.KENOSIS", "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE"]
      .standard .globalClause).hasDoubleCharge = true ∧
    (compileProfileFromReadings "matt28_kenosis_double" ""
      ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE",
       "R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ECONOMIC_SUBORDINATION",
       "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE"]
      standardPhilologyDossiers).isOk = false := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Universal domain-invalidation witness guard: for EVERY `InterpretationProfile`
violating `profileDomainsValid` (`profileDomainsValid p = false`), all 13 direct
axis evaluators refuse to emit a theorem witness (`witnessTheorem = none`). -/
theorem domain_invalid_blocks_all_13_evaluators_witness (p : InterpretationProfile)
    (hInv : profileDomainsValid p = false) :
    (evalHinge1 p).witnessTheorem = none ∧
    (evalHinge2 p).witnessTheorem = none ∧
    (evalHinge3 p).witnessTheorem = none ∧
    (evalHinge4 p).witnessTheorem = none ∧
    (evalHinge5 p).witnessTheorem = none ∧
    (evalSafeguarding p).witnessTheorem = none ∧
    (evalAllocation p).witnessTheorem = none ∧
    (evalOntologyGround p).witnessTheorem = none ∧
    (evalModalCreation p).witnessTheorem = none ∧
    (evalPersonalIdentity p).witnessTheorem = none ∧
    (evalTestimonyDependence p).witnessTheorem = none ∧
    (evalAIStanding p).witnessTheorem = none ∧
    (evalSignsAndCosmology p).witnessTheorem = none := by
  have hH3 : (evalHinge3 p).witnessTheorem = none := by
    unfold evalHinge3
    cases hUnsat : p.isUnsatOrInvalid with
    | true => simp [unsatOrInvalidVerdict, verdict]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold InterpretationProfile.isUnsatOrInvalid InterpretationProfile.nonHinge3DomainsValid at hUnsat
      unfold profileDomainsValid at hInv
      have hH3Bad : (decide (p.hinge3CosmoBF ≤ 0) || decide (p.hinge3MiracleBF ≤ 0) ||
          decide (p.hinge3PrerogativeBF ≤ 0)) = true := by
        by_contra hNotBad
        have hFalse : (decide (p.hinge3CosmoBF ≤ 0) || decide (p.hinge3MiracleBF ≤ 0) ||
            decide (p.hinge3PrerogativeBF ≤ 0)) = false := Bool.eq_false_iff.mpr hNotBad
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hFalse
        rcases hFalse with ⟨⟨hC, hM⟩, hP⟩
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hUnsat
        rcases hUnsat with ⟨hFlag, ⟨⟨⟨⟨⟨⟨⟨⟨h2c, h2s⟩, h2r⟩, h4⟩, h5w⟩, h5c⟩, h5z⟩, hc⟩, hs⟩⟩
        have hTrue :
            (!p.isUnsatOrInvalidFlag &&
              decide (0 < p.hinge2ObservedCostRatio) &&
              decide (0 ≤ p.hinge2SightingRatio) &&
              decide (0 ≤ p.hinge2ResolutionFactor) &&
              decide (0 < p.hinge3CosmoBF) &&
              decide (0 < p.hinge3MiracleBF) &&
              decide (0 < p.hinge3PrerogativeBF) &&
              (p.hinge4Dynamics == .undetermined || p.hinge4Dynamics.isValid) &&
              decide (0 ≤ p.hinge5ReserveWeight ∧ p.hinge5ReserveWeight ≤ 1) &&
              decide (0 ≤ p.hinge5SelectiveCap) &&
              !(p.hinge5Mode == .selectivePreventionZero && p.hinge5ReserveWeight != 0) &&
              (match p.cosmoForecastBF with | none => true | some cbf => decide (0 ≤ cbf)) &&
              (match p.signChannelBF with | none => true | some sbf => decide (0 ≤ sbf))) = true := by
          simp [hFlag, h2c, h2s, h2r, hC, hM, hP, h4, h5w, h5c, h5z, hc, hs]
        rw [hTrue] at hInv
        exact nomatch hInv
      rw [hH3Bad]
      simp [verdict]
  refine ⟨?_, ?_, hH3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalHinge1, hInv, unsatOrInvalidVerdict, verdict]
  · unfold evalHinge2
    cases p.isUnsatOrInvalidFlag with
    | true => simp [unsatOrInvalidVerdict, verdict]
    | false =>
      cases p.hinge2Mode <;> simp [hInv, unsatOrInvalidVerdict, verdict] <;> split_ifs <;> rfl
  · unfold evalHinge4
    cases p.isUnsatOrInvalidFlag with
    | true => simp [unsatOrInvalidVerdict, verdict]
    | false =>
      cases p.hinge4Dynamics <;> simp [hInv, unsatOrInvalidVerdict, verdict] <;> split_ifs <;> rfl
  · unfold evalHinge5
    cases p.isUnsatOrInvalidFlag with
    | true => simp [unsatOrInvalidVerdict, verdict]
    | false =>
      cases p.hinge5Mode <;> simp [hInv, unsatOrInvalidVerdict, verdict] <;> split_ifs <;> rfl
  · simp [evalSafeguarding, hInv, unsatOrInvalidVerdict, verdict]
  · simp [evalAllocation, hInv, unsatOrInvalidVerdict, verdict]
  · simp [evalOntologyGround, hInv, unsatOrInvalidVerdict, verdict]
  · simp [evalModalCreation, hInv, unsatOrInvalidVerdict, verdict]
  · simp [evalPersonalIdentity, hInv, unsatOrInvalidVerdict, verdict]
  · simp [evalTestimonyDependence, hInv, unsatOrInvalidVerdict, verdict]
  · simp [evalAIStanding, hInv, unsatOrInvalidVerdict, verdict]
  · unfold evalSignsAndCosmology
    cases p.isUnsatOrInvalidFlag with
    | true => simp [unsatOrInvalidVerdict, verdict]
    | false =>
      cases p.cosmoForecastBF <;> cases p.signChannelBF <;>
        simp [hInv, unsatOrInvalidVerdict, verdict] <;> split_ifs <;> rfl

set_option maxRecDepth 32768 in
/-- Domain-Invalid Direct-Evaluator Guard Regression Theorem: an unflagged, domain-invalid profile
(Hinge 5 reserve `2`, Hinge 3 prerogative BF `2`) is blocked with
`witnessTheorem = none` by BOTH direct `evalHinge3` AND full `evaluateProfile`,
while standard valid profiles `baselineRestorativeDDF` and
`commissionedAgentRival` preserve `isUnsatOrInvalid = false`. -/
theorem astra_v2_domain_invalid_direct_evaluators_blocked :
    let bad := { neutralCalibrationBase with
      hinge5ReserveWeight := 2
      hinge3PrerogativeBF := 2 }
    let ev := evaluateProfile bad standardPhilologyDossiers
    profileDomainsValid bad = false ∧
    bad.isUnsatOrInvalid = true ∧
    (evalHinge3 bad).status = .inconsistentProfile ∧
    (evalHinge3 bad).witnessTheorem = none ∧
    ev.isReadingConsistent = false ∧
    ev.verdicts.map ComputedVerdict.status = [.inconsistentProfile] ∧
    baselineRestorativeDDF.isUnsatOrInvalid = false ∧
    commissionedAgentRival.isUnsatOrInvalid = false := by
  dsimp only
  rw [baselineRestorativeDDF_eq_calibrated]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- Synoptic pericope-key matching regression theorem for `.passageSpecific`
mode:
1. `synopticSourcePericopeKey` maps both `Mark 13:32` (`"SRC.NT.SYN.MARK.13.32"`)
   and `Matt 24:36` (`"SRC.NT.SYN.MATT.24.36"`) to `"synoptic:olivet_hour_saying"`
   (matching `synopticPericopeKey` on `Mark 13:32`, `Matt 24:36`, `Mark 2`,
   `Mark 14`, and `Matt 28`, while leaving non-Synoptic sources such as
   `"SRC.NT.JA.JOHN.14.15-28"` distinct).
2. In `.passageSpecific` mode, activating the Creator kenotic clause on
   `Mark 13:32` also covers its parallel Synoptic witness `Matt 24:36` (and
   vice versa), flagging `hasDoubleCharge = true` and rejecting certified
   compilation whenever `Mark 13:32` and `Matt 24:36` are split into
   contradictory kenotic vs. agent readings.
3. Distinct pericopes (`Olivet` vs. `John 14:28`) remain separable in
   `.passageSpecific` mode (`hasDoubleCharge = false` and certified compilation
   succeeds for coherent-Olivet cross-pericope profiles). -/
theorem passageSpecific_matches_by_synopticPericopeKey :
    let creationBase :=
      ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE"]
    let splitMarkKenMattAgent :=
      creationBase ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]
    let splitMarkAgentMattKen :=
      creationBase ++ ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]
    let crossPericopeKKA :=
      creationBase ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    let crossPericopeAAK :=
      creationBase ++ ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]
    -- 1. Source pericope keys align with synopticPericopeKey and keep John 14 distinct.
    synopticSourcePericopeKey "SRC.NT.SYN.MARK.13.32" = "synoptic:olivet_hour_saying" ∧
    synopticSourcePericopeKey "SRC.NT.SYN.MATT.24.36" = "synoptic:olivet_hour_saying" ∧
    synopticSourcePericopeKey "SRC.NT.MARK.13.32" = "synoptic:olivet_hour_saying" ∧
    synopticSourcePericopeKey "SRC.NT.MATT.24.36" = "synoptic:olivet_hour_saying" ∧
    synopticSourcePericopeKey "SRC.NT.MARK.2.5-12" = synopticPericopeKey "R.GA.MARK2.DIVINE_PREROGATIVE" ∧
    synopticSourcePericopeKey "SRC.NT.MARK.14.61-64" = synopticPericopeKey "R.GA.MARK14.62.DIVINE_ENTHRONEMENT" ∧
    synopticSourcePericopeKey "SRC.NT.MATT.28.18-20" = synopticPericopeKey "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE" ∧
    synopticSourcePericopeKey "SRC.NT.JA.JOHN.14.15-28" = "SRC.NT.JA.JOHN.14.15-28" ∧
    -- 2. Direct normalizer blocks both directions of split Olivet hour readings in .passageSpecific mode.
    (normalizeHinge3Clauses ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.AGENT"]
      .standard .passageSpecific).hasDoubleCharge = true ∧
    (normalizeHinge3Clauses ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.AGENT"]
      .standard .passageSpecific).creatorDoubleChargedPassages = ["R.SYN.MATT.24.36.AGENT"] ∧
    (normalizeHinge3Clauses ["R.SYN.MATT.24.36.KENOSIS", "R.SYN.MARK.13.32.AGENT"]
      .standard .passageSpecific).hasDoubleCharge = true ∧
    (normalizeHinge3Clauses ["R.SYN.MATT.24.36.KENOSIS", "R.SYN.MARK.13.32.AGENT"]
      .standard .passageSpecific).creatorDoubleChargedPassages = ["R.SYN.MARK.13.32.AGENT"] ∧
    -- 3. Certified compiler rejects both split-Olivet profiles under .passageSpecific.
    (compileCertifiedProfileFromReadings "ps_split_km" "" splitMarkKenMattAgent
      standardPhilologyDossiers .standard .passageSpecific).isOk = false ∧
    (compileCertifiedProfileFromReadings "ps_split_mk" "" splitMarkAgentMattKen
      standardPhilologyDossiers .standard .passageSpecific).isOk = false ∧
    -- 4. Distinct pericopes (Olivet vs. John 14:28) still pass cleanly under .passageSpecific.
    (normalizeHinge3Clauses crossPericopeKKA .standard .passageSpecific).hasDoubleCharge = false ∧
    (compileCertifiedProfileFromReadings "ps_cross_kka" "" crossPericopeKKA
      standardPhilologyDossiers .standard .passageSpecific).isOk = true ∧
    (normalizeHinge3Clauses crossPericopeAAK .standard .passageSpecific).hasDoubleCharge = false ∧
    (compileCertifiedProfileFromReadings "ps_cross_aak" "" crossPericopeAAK
      standardPhilologyDossiers .standard .passageSpecific).isOk = true := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

end DDF.Kernel
