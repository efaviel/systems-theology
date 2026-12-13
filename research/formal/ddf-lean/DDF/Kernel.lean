-- Layer 1: Core Output Schemas and Stage 1 Philological Lattice
import DDF.Kernel.ConclusionSchema
import DDF.Kernel.PhilologySchema
import DDF.Kernel.PhilologyLattice
-- Layer 2: Original-Language Corpus Ingestion and Bottom-Up Semantic Compilation
import DDF.Kernel.MeaningExtractionEngine
import DDF.Kernel.TreebankMorphologyBridge
import DDF.Kernel.LxxQumranMorphologyBridge
import DDF.Kernel.ForwardPremiseCompiler
import DDF.Kernel.TemporalCovenantAndDivergence
import DDF.Kernel.BlindDiscoveryMathBridges
import DDF.Kernel.BlindDiscoveryPremises
-- Layer 3: Reading Projection Bridge, Kernel Epistemology, and Hinge Foundations
import DDF.Kernel.ReadingBridge
import DDF.Kernel.EpistemicFoundations
import DDF.Kernel.HingeClosureFoundations
-- Layer 4: Rival Countermodel Foundations and One-Reality Bridge
import DDF.Kernel.EqualizedRivalSteelmanFoundations
import DDF.Kernel.LogosOneRealityBridge
-- Layer 5: Empirical, Multi-Study, Testimony, and Hinge 3 Calibrations
import DDF.Kernel.EmpiricalCalibrationFoundations
import DDF.Kernel.EmpiricalCalibrationExtended
import DDF.Kernel.AppliedCalibrationFoundations
import DDF.Kernel.MultiStreamTestimonyAndInformationBridges
import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
import DDF.Kernel.MultiStudyMetaCalibration
import DDF.Kernel.ExpandedTextualCorpusSynthesis
import DDF.Kernel.JointScopeSensitivity
-- Layer 6: Executable Logic Engine, Historical Matrix, and Two-Stage Hermeneutics
import DDF.Kernel.LogicEngine
import DDF.Kernel.ChristianTraditionsHistoricalMatrix
import DDF.Kernel.TenEnginesScriptureIntegration
import DDF.Kernel.TwoStageHermeneuticsAndTensions
-- Layer 7: Deterministic Renderers and Runtime Environment Auditor
import DDF.Kernel.RenderHelpers
import DDF.Kernel.EnvAuditor
-- Layer 8A: Compiled Conclusion Registries (8 Domain Modules)
import DDF.Kernel.ConclusionsFoundationsAndScience
import DDF.Kernel.ConclusionsMindPersonAndInstitutions
import DDF.Kernel.ConclusionsHistoryChristologyAndFinality
import DDF.Kernel.ConclusionsHingesAndArena
import DDF.Kernel.ConclusionsEpistemicsAndEconomics
import DDF.Kernel.ConclusionsDeepFoundationsAndGroundings
import DDF.Kernel.ConclusionsExtensionsAndKernelFoundations
import DDF.Kernel.ConclusionsFrontierExpansion
-- Layer 8B: Stage 1 Original-Language Philological Dossier Registries (6 Thematic Modules)
import DDF.Kernel.PhilologyChristologyAndGround
import DDF.Kernel.PhilologyFinalityAndSuffering
import DDF.Kernel.PhilologyPersonhoodLawAndWitness
import DDF.Kernel.PhilologySoteriologyAndCovenant
import DDF.Kernel.PhilologyEdenAndWilderness
import DDF.Kernel.PhilologyEcclesiologyCreationAndEthics
import DDF.Kernel.PhilologyHardTextsAndQumran
-- Layer 9: Compile-Time Registry Verification, Philological Tightening, and Executable Compiler
import DDF.Kernel.RegistryVerification
import DDF.Kernel.PhilologicalTightening
import DDF.Kernel.TextLogicBridge
import DDF.Kernel.TextLogic.VerdictVisibility
import DDF.Kernel.Compiler

/-!
# DDF Standalone Kernel Umbrella

Top-level umbrella uniting all **45 modules** of the standalone DDF
Source-to-Conclusion Kernel in dependency order. Every module flows strictly
upward from raw schemas and isolated Stage 1 original-language review through
mathematical/empirical foundations, executable profile compilation, registered
conclusions, and compile-time/runtime verification.

## How the 45 Kernel Modules Fit Together (Bottom-Up Dependency Architecture)

### 1. Core Output Schemas and Stage 1 Philology Lattice (3 modules)
- `ConclusionSchema`: defines `RealityDomain` (12 non-competitive domains),
  `VerdictKind`, `BindingKind`, `ConclusionRole`, `ClaimProvenance`,
  `ConclusionEntry`, `VerdictStatus`, `ComputedVerdict`, `ProfileEvaluation`,
  and `SensitivityRow`.
- `PhilologySchema`: defines the Stage 1 `PhilologicalStatus` tiers and
  `PhilologicalDossier` structure, isolated from downstream Hinges and theology.
- `PhilologyLattice`: proves the Galois connection (`admissibleRestrict` /
  `admissibleExpand`), flip-partition soundness, and fail-closed textual
  certification gate (`profileTextReadingsReviewedAndAdmissible`).

### 2. Original-Language Corpus Ingestion and Bottom-Up Extraction (7 modules)
- `MeaningExtractionEngine`: commentary-free mathematical framework for
  extracting textual invariants from original-language clauses.
- `TreebankMorphologyBridge`: deterministic morphological bridge ingested from
  OSHB WLC 4.20 (Hebrew/Aramaic OT) and MorphGNT SBLGNT (Greek NT).
- `LxxQumranMorphologyBridge`: Septuagint (Rahlfs 1935 LXX), MT, Qumran, and NT
  comparative morphology bridge.
- `ForwardPremiseCompiler`: bottom-up clause AST compiler translating checked
  morphological spans into explicit candidate premises.
- `TemporalCovenantAndDivergence`: 6-era temporal-covenantal logic, 66-book AST
  index, and MT/LXX/Qumran textual divergence tracker.
- `BlindDiscoveryMathBridges`: standalone cross-domain mathematical bridges and
  exact-hinge theorems supporting corpus discovery.
- `BlindDiscoveryPremises`: reproducible whole-canon morphological audits across
  31,140 verses and 444,339 original-language tokens.

### 3. Reading Projection Bridge, Kernel Epistemology, and Hinges (3 modules)
- `ReadingBridge`: explicit, kernel-checked table of 401 projections mapping
  primary-source `ReadingOption` IDs to executable `LogicEngine` formal
  premises, including weighted Hinge 3 streams and symmetric MDL coding costs.
- `EpistemicFoundations`: kernel meta-mathematics proving DAG non-circularity,
  defeasibility, and sound evidence aggregation.
- `HingeClosureFoundations`: sharp decision-theoretic and statistical boundaries
  isolating all five governing philosophical Hinges.

### 4. Rival Countermodel Foundations and One-Reality Bridge (2 modules)
- `EqualizedRivalSteelmanFoundations`: constructive realizations and honest
  structural obstructions for steelmanned rival models (retained strictly as
  non-competitive countermodels).
- `LogosOneRealityBridge`: bidirectional bridge connecting bottom-up extracted
  textual invariants, shared mathematics, typed teleology, and diagnostic
  tensions inside a single reality.

### 5. Empirical, Testimony, Meta-Study, and Hinge 3 Calibrations (7 modules)
- `EmpiricalCalibrationFoundations`: links primary `RationalInterval` datasets
  in `DDF.Sources.Empirical` and `EmpiricalExtended` into formal bounds.
- `EmpiricalCalibrationExtended`: links published empirical tables into
  calibrated kernel thresholds.
- `AppliedCalibrationFoundations`: clinical, economic, neurocognitive, and
  institutional safeguarding quantitative calibrations.
- `MultiStreamTestimonyAndInformationBridges`: unifies multi-stream testimony
  copy-dependence discounting and information-thermodynamic links.
- `Hinge3EmpiricalAndMDLCalibration`: empirical mediator-matrix likelihood
  ratios and MDL description-length bits for Creator vs. Commissioned-Agent
  models.
- `MultiStudyMetaCalibration`: pooled multi-study empirical calibrations
  preserving original scales, denominators, and outcome directions.
- `ExpandedTextualCorpusSynthesis`: clause-level morphology and witness
  synthesis across the expanded Scripture corpus.

### 6. Executable Logic Engine, Historical Matrix, and Hermeneutics (4 modules)
- `LogicEngine`: executable reading-driven profile compiler producing typed
  `ComputedVerdict` bundles across 13 non-competitive reality axes under strict
  domain, consistency, and Stage 1 philology gates.
- `ChristianTraditionsHistoricalMatrix`: historically ordered matrix comparing
  major Christian traditions on dated witnesses and propositions.
- `TenEnginesScriptureIntegration`: links ten formal analytical engines to
  registered Scripture readings and convergence endpoints.
- `TwoStageHermeneuticsAndTensions`: formalizes lexicographic Stage 1 priority,
  computed outcomes, and anti-double-counting discipline.

### 7. Renderers and Runtime Environment Auditor (2 modules)
- `RenderHelpers`: deterministic JSON and Markdown renderers for sources,
  archive entries, conclusions, philology dossiers, profiles, sensitivity rows,
  and cross-layer constraint transfers.
- `EnvAuditor`: runtime environment checker verifying every `leanDeclaration`
  and `formalWitnessTheorem` signature, proof DAG, and standard-axiom closure
  inside `lake exe ddf_compile`.

### 8. Conclusion Registries (8 modules) and Philology Dossiers (6 modules)
- Conclusion registries register every compiled `ConclusionEntry` across all
  12 non-competitive `RealityDomain` partitions.
- Philology registries register all 89 Stage 1 original-language
  `PhilologicalDossier` records.

### 9. Master Verification and Executable Compiler (3 modules)
- `RegistryVerification`: assembles `allConclusions` and proves compile-time ID
  uniqueness, source/reading resolution, DAG acyclicity, and
  `primaryToPremiseBridge_valid`.
- `PhilologicalTightening`: assembles all 89 dossiers, verifies reference
  resolution via O(1) prefix buckets, proves zero Hinge families are ruled out,
  and certifies all standard profiles pass the Stage 1 philology gate.
- `Compiler`: top-level executable entry point invoked by `lake exe ddf_compile`
  to audit the environment and emit deterministic JSON and Markdown artifacts.
-/
