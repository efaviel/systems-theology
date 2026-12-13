import DDF.Sources.Schema
import DDF.Kernel.ConclusionSchema
import DDF.Kernel.PhilologySchema
import DDF.Kernel.MeaningExtractionEngine
import DDF.Kernel.TreebankMorphologyBridge
import DDF.Kernel.LxxQumranMorphologyBridge
import DDF.Kernel.ForwardPremiseCompiler
import DDF.Kernel.TemporalCovenantAndDivergence
import DDF.Kernel.BlindDiscoveryPremises
import DDF.Kernel.ReadingBridge
import DDF.Kernel.LogosOneRealityBridge
import DDF.Kernel.ChristianTraditionsHistoricalMatrix
import DDF.Kernel.TenEnginesScriptureIntegration
import DDF.Kernel.TwoStageHermeneuticsAndTensions
import DDF.Reality.ReductArenaAndClauseGrammar
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.UnifiedReality.CrossLayerSpine.PhysicsToTheologyConstraints
import DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection

/-!
# Deterministic Renderers for Compiled Kernel Outputs

Pure rendering utilities turning verified Deep Tier-1 primary sources, separate
repository reference archive entries, interpretive readings, primary-to-premise
reading projections, audited kernel conclusions (with typed `BindingKind`,
explicit three-way `ConclusionRole` separation into substantive results, record
and table checks, and kernel infrastructure/meta checks, machine-extracted Lean
kernel type signatures, real Lean proof dependency edges, and philologically
partitioned reading flips), multi-profile logic-engine verdicts, cross-layer
constraint transfers, bidirectional one-reality bridge diagnostics, and
sensitivity matrices into deterministic Markdown and JSON files.
Zero em dashes and zero book or manuscript couplings.
-/

namespace DDF.Kernel.Render

open DDF.Sources
open DDF.Kernel.ReadingBridge
open DDF.Kernel.MeaningExtraction
open DDF.Kernel.TreebankMorphology
open DDF.Kernel.LxxQumranMorphology
open DDF.Kernel.ForwardPremiseCompiler
open DDF.Kernel.TemporalCovenant
open DDF.Kernel.BlindDiscovery
open DDF.Kernel.LogosOneRealityBridge
open DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery

/-- Runtime-audited metadata for one compiled kernel conclusion, populated from
Lean's compiled `Environment` by `ddf_compile`. -/
structure AuditedConclusion where
  entry : ConclusionEntry
  moduleName : String
  axiomProfile : String
  usedAxioms : List String
  isTheorem : Bool
  leanTypeSignature : String
  verifiedLeanProofDeps : List String
  liveFlips : List String
  philologicallyClosedFlips : List String
  verifiedStructuralDeps : List String := []
  unreviewedFlips : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- Runtime-audited metadata for one original-language philology dossier,
including its witness theorem's live Lean kernel type signature. -/
structure AuditedPhilologyDossier where
  dossier : PhilologicalDossier
  witnessModuleName : String
  witnessTypeSignature : String
  witnessAxiomProfile : String
  deriving DecidableEq, Repr, Inhabited

/-- Runtime-audited metadata for a named witness theorem referenced by the
Stage 3 worldview arena, Christian traditions historical matrix, or
bidirectional ten-engine bridge. -/
structure AuditedNamedWitness where
  name : Lean.Name
  moduleName : String
  leanTypeSignature : String
  axiomProfile : String
  usedAxioms : List String
  deriving DecidableEq, Repr, Inhabited

/-- Honest, uninflated summary metrics separating Deep Tier-1 primary anchors
from the separate repository bibliography archive, separating direct-evidence
bindings from thematic parallels, separating substantive domain conclusions
from kernel infrastructure/meta proofs, and separating registered vs unlinked
philological exclusions. -/
structure CompileStats where
  leanVersion : String
  deepSources : Nat
  scriptureSources : Nat
  empiricalSources : Nat
  empiricalWithBounds : Nat
  historicalSources : Nat
  premiseSources : Nat
  distinctBoundSources : Nat
  distinctDirectEvidenceSources : Nat
  distinctThematicOnlySources : Nat
  distinctPhilologyBoundSources : Nat
  distinctTotalKernelSources : Nat
  directEvidenceBindingCount : Nat
  formalPremiseBindingCount : Nat
  thematicParallelBindingCount : Nat
  archiveSources : Nat
  archiveScriptureSources : Nat
  archiveLiteratureSources : Nat
  totalReadings : Nat
  contestedReadings : Nat
  distinctBoundReadings : Nat
  primaryBridgeCount : Nat
  totalConclusions : Nat
  substantiveConclusions : Nat
  recordCheckConclusions : Nat
  domainConclusions : Nat
  kernelMetaConclusions : Nat
  distinctPrimaryTheorems : Nat
  pureLogicConclusions : Nat
  propQuotConclusions : Nat
  classicalConclusions : Nat
  declaredConceptualEdges : Nat
  verifiedLeanProofEdges : Nat
  verifiedStructuralEdges : Nat := 0
  profileCount : Nat
  sensitivityCount : Nat
  philologyDossiers : Nat
  philologyRuledOut : Nat
  philologyRegisteredRuledOut : Nat
  philologyUnlinkedRuledOut : Nat
  philologyConstrained : Nat
  philologyAdmissible : Nat
  philologicallyClosedFlipsTotal : Nat
  philologyUnreviewedFlipsTotal : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Escape a string as a JSON literal body (without surrounding quotes). -/
def jsonEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c

def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

def jsonStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonStr) ++ "]"

/-- Escape Markdown table pipe characters and newlines. -/
def mdCell (s : String) : String :=
  (s.replace "|" "\\|").replace "\n" " "

private def ratToDecimal2 (r : Rat) : String :=
  let neg := r < 0
  let absR := if neg then -r else r
  let denInt : Int := Int.ofNat absR.den
  let scaled : Int := (absR.num * 100 + Int.ofNat (absR.den / 2)) / denInt
  let whole := scaled / 100
  let frac := (scaled % 100).natAbs
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  (if neg then "-" else "") ++ s!"{whole}.{fracStr}"

private structure Hinge3ThreeRateRow where
  rateId : String
  rateLabel : String
  isDefault : Bool
  overlapRate : Rat
  generativeSharedVoiceOdds : Rat
  copyStarOdds : Rat

private def hinge3ThreeRateScopeNote : String :=
  "Measured on NT Greek (SBLGNT) and applied uniformly across all 5 streams (including Pliny)."

private def mkHinge3ThreeRateRow (rateId rateLabel : String) (isDefault : Bool) (c : Rat) :
    Hinge3ThreeRateRow where
  rateId := rateId
  rateLabel := rateLabel
  isDefault := isDefault
  overlapRate := c
  generativeSharedVoiceOdds :=
    DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8
  copyStarOdds :=
    DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalJointLR c (List.replicate 5 13) / 8

private def hinge3ThreeRateRows : List Hinge3ThreeRateRow :=
  [ mkHinge3ThreeRateRow "5gram_excess" "5-gram excess" false
      DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalCrossStreamRate_5gramExcess,
    mkHinge3ThreeRateRow "4gram_excess" "4-gram excess (default)" true
      DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalCrossStreamRate_4gramExcess,
    mkHinge3ThreeRateRow "content_bigram" "content bigram" false
      DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalCrossStreamRate_content2gram ]

private def conclusionsUsingSource (conclusions : List AuditedConclusion) (srcId : String) : List String :=
  (conclusions.filter fun ac => ac.entry.sourceBindings.any fun b => b.sourceId == srcId).map
    fun ac => ac.entry.id

private def readingsForSource (readings : List ReadingOption) (srcId : String) : List ReadingOption :=
  readings.filter fun r => r.sourceId == srcId

private def renderSourcePayloadMd (p : SourcePayload) : String :=
  match p with
  | .scripture a =>
    let termsMd := String.intercalate "\n" <| a.keyTerms.map fun t =>
      s!"  - `{t.headword}` (*{t.transliteration}*, {t.morphology}): {String.intercalate "; " t.glossRange}"
    let witsMd := String.intercalate "\n" <| a.witnesses.map fun w =>
      s!"  - **{w.editionOrManuscript}** ({w.stability}): {w.variantNote}"
    s!"- **Passage:** {a.bookName} {a.passage} ({a.testament}, {a.language.label})\n" ++
    s!"- **Genre & Scope:** {a.genre}; {a.addresseeScope}\n" ++
    s!"- **Original Text:** {a.originalText}\n" ++
    s!"- **Transliteration:** *{a.transliteration}*\n" ++
    s!"- **Key Lexical Terms:**\n{termsMd}\n" ++
    s!"- **Textual Witnesses:**\n{witsMd}"
  | .empirical a =>
    let boundsMd :=
      if a.quantitativeBounds.isEmpty then
        "  - (qualitative or structural empirical study; no rational interval attached)"
      else
        String.intercalate "\n" <| a.quantitativeBounds.map fun (label, iv) =>
          s!"  - **{label}:** {iv.render}"
    s!"- **Citation:** {a.citation}\n" ++
    s!"- **Identifier:** `{a.identifier}`\n" ++
    s!"- **Study Design:** {a.studyDesign}\n" ++
    s!"- **Sample / Scope:** {a.sampleOrScope}\n" ++
    s!"- **Typed Quantitative Bounds (kernel-verified):**\n{boundsMd}"
  | .historical a =>
    s!"- **Witness:** {a.witness} ({a.dateRange}, {a.language.label})\n" ++
    s!"- **Original Excerpt:** {a.originalExcerpt}\n" ++
    s!"- **Transliteration:** *{a.transliteration}*\n" ++
    s!"- **Transmission Notes:** {a.transmissionNotes}"
  | .premise a =>
    s!"- **Domain:** {a.domain}\n" ++
    s!"- **Formal Role:** {a.formalRole}\n" ++
    s!"- **Mathematical Statement:** {a.mathematicalStatement}\n" ++
    s!"- **Contestability Note:** {a.contestabilityNote}"
  | .archiveScripture a =>
    s!"- **Archive Category:** {a.category}\n" ++
    s!"- **Canonical Citation:** {a.citation}\n" ++
    s!"- **Reference Apparatus:** `{a.identifier}`\n" ++
    s!"- **Archive Note:** {a.notes}"
  | .archiveLiterature a =>
    s!"- **Archive Category:** {a.category}\n" ++
    s!"- **Bibliographic Citation:** {a.citation}\n" ++
    s!"- **Identifier:** `{a.identifier}`\n" ++
    s!"- **Archive Note:** {a.notes}"

/-- Render `kernel/sources.md`: Deep Tier-1 primary source atlas followed by the
clearly separated Repository Reference Archive. -/
def renderSourcesMd (stats : CompileStats) (sources : List SourceRecord)
    (readings : List ReadingOption) (conclusions : List AuditedConclusion) : String :=
  let header :=
    "# DDF Kernel Primary Source Atlas and Reference Archive\n\n" ++
    "Generated directly by `lake exe ddf_compile` from verified Lean 4 source registries.\n\n" ++
    "## How to Read Source and Reading Tags\n\n" ++
    "Every input entering the kernel has a structured ID prefix so you can tell at a glance what kind of evidence it is:\n\n" ++
    "| Prefix | Meaning | Role in the Kernel |\n" ++
    "| :-- | :-- | :-- |\n" ++
    "| `SRC.OT.*`, `SRC.NT.*`, `SRC.SE1.*`..`SRC.SE8.*` | Original-language Scripture anchor (Hebrew, Aramaic, Greek) | Supplies raw text, grammar, and witnesses before interpretation |\n" ++
    "| `SRC.EMP.*`, `SRC.EMPX.*`, `SRC.EMPP.*`, `SRC.EMPM.*` | Published empirical or clinical study | Supplies kernel-checked rational bounds (never silent worldview Bayes factors) |\n" ++
    "| `SRC.HIS.*`, `SRC.HISX.*`, `SRC.HISC.*` | Historical, epigraphic, or patristic primary witness | Supplies dated historical context (such as Pliny, Polycarp, Alexamenos, Kefar Othnay) |\n" ++
    "| `SRC.PREM.*`, `SRC.PREMX.*` | Explicit philosophical, logical, or probabilistic modeling premise | Makes every non-textual assumption visible instead of hiding it in prose |\n" ++
    "| `R.*` | Candidate interpretive reading of a primary source | Separates raw text from contested interpretations; textual `R.*` readings must pass Stage 1 philology review |\n\n" ++
    "## Tier Summary (Uninflated)\n\n" ++
    s!"- **Deep Tier-1 Primary Anchors:** {stats.deepSources} " ++
      s!"(Original-Language Scripture with full Hebrew/Aramaic/Greek text: {stats.scriptureSources}; " ++
      s!"Empirical Studies: {stats.empiricalSources}, of which {stats.empiricalWithBounds} carry kernel-checked rational intervals; " ++
      s!"Historical/Patristic Witnesses: {stats.historicalSources}; " ++
      s!"Explicit Formal Premises: {stats.premiseSources})\n" ++
    s!"- **Distinct Primary Sources Bound in Kernel:** {stats.distinctTotalKernelSources} total " ++
      s!"(Conclusion Direct Evidence [Formal Premise / Empirical Calibration / Textual Witness]: {stats.distinctDirectEvidenceSources}; " ++
      s!"Conclusion Thematic-Parallel Only: {stats.distinctThematicOnlySources}; " ++
      s!"Original-Language Philology Dossiers: {stats.distinctPhilologyBoundSources})\n" ++
    s!"- **Typed Conclusion Source-Binding Edges:** {stats.directEvidenceBindingCount} direct evidence / {stats.thematicParallelBindingCount} thematic parallel\n" ++
    s!"- **Interpretive Readings Registered:** {stats.totalReadings} (Contested: {stats.contestedReadings}; Actively Bound/Flipped: {stats.distinctBoundReadings}; Primary-to-Premise Reading Bridge Entries: {stats.primaryBridgeCount})\n" ++
    s!"- **Separate Repository Reference Archive (not counted as Deep Tier-1):** {stats.archiveSources} " ++
      s!"(Canonical Scripture references: {stats.archiveScriptureSources}; Bibliographic literature citations: {stats.archiveLiteratureSources})\n" ++
    s!"- **Lean Toolchain:** {stats.leanVersion}\n\n"
  let renderSection (title : String) (k : SourceKind) (isArchive : Bool := false) : String :=
    let items := sources.filter fun s => s.kind == k
    let body := String.intercalate "\n\n" <| items.map fun s =>
      if isArchive then
        s!"### `{s.id}`: {s.title}\n\n{renderSourcePayloadMd s.payload}"
      else
        let rds := readingsForSource readings s.id
        let rdsMd :=
          if rds.isEmpty then
            "- **Registered Readings:** (structural baseline source)"
          else
            "- **Registered Interpretive Readings:**\n" ++
              String.intercalate "\n" (rds.map fun r =>
                let tag := if r.isContested then "CONTESTED" else "BASELINE"
                s!"  - `{r.readingId}` [{tag}] **{r.label}** (`{r.formalParameterTag}`): {r.originalBasis}")
        let usedBy := conclusionsUsingSource conclusions s.id
        let usedMd :=
          if usedBy.isEmpty then "(registered primary anchor; not yet bound by a conclusion)"
          else String.intercalate ", " (usedBy.map fun cid => s!"`{cid}`")
        s!"### `{s.id}`: {s.title}\n\n{renderSourcePayloadMd s.payload}\n{rdsMd}\n- **Referenced by Kernel Conclusions:** {usedMd}"
    s!"## {title} ({items.length})\n\n{body}\n"
  header ++
  renderSection "1. Deep Tier-1 Biblical Anchors (Original Hebrew, Aramaic, and Greek)" .scripture ++ "\n" ++
  renderSection "2. Deep Tier-1 Empirical and Scientific Studies" .empirical ++ "\n" ++
  renderSection "3. Deep Tier-1 Historical, Archaeological, and Patristic Witnesses" .historical ++ "\n" ++
  renderSection "4. Deep Tier-1 Explicit Philosophical and Probabilistic Modeling Premises" .formalPremise ++ "\n" ++
  renderSection "5A. Separate Repository Archive: Normalized Canonical Scripture References" .archiveScripture true ++ "\n" ++
  renderSection "5B. Separate Repository Archive: Bibliographic Literature Citations" .archiveLiterature true

/-- Render `kernel/conclusions.md`: complete compiled conclusions catalog with
live kernel-extracted Lean type signatures, verified Lean proof dependencies,
philologically partitioned flips, multi-profile evaluations, and sensitivity matrix. -/
def renderConclusionsMd (stats : CompileStats) (conclusions : List AuditedConclusion)
    (profiles : List ProfileEvaluation) (sensitivity : List SensitivityRow) : String :=
  let h3ThreeRateMdRows := String.intercalate "\n" <| hinge3ThreeRateRows.map fun row =>
    let bothFavored :=
      if decide (1 < row.generativeSharedVoiceOdds) && decide (1 < row.copyStarOdds) then "true" else "false"
    s!"| {mdCell row.rateLabel} | `{ratToDecimal2 (row.overlapRate * 100)}%` | `{ratToDecimal2 row.generativeSharedVoiceOdds} : 1` | `{ratToDecimal2 row.copyStarOdds} : 1` | `{bothFavored}` |"
  let svMinRateDec := match hinge3ThreeRateRows.getLast? with
    | some r => ratToDecimal2 r.generativeSharedVoiceOdds
    | none => "0.00"
  let csMaxRateDec := match hinge3ThreeRateRows.head? with
    | some r => ratToDecimal2 r.copyStarOdds
    | none => "0.00"
  let header :=
    "# DDF Kernel Computed Conclusions Catalog\n\n" ++
    "Generated directly by `lake exe ddf_compile` from the standalone Lean 4 kernel. " ++
    "Every declaration below was verified live against the compiled Lean environment as a genuine theorem (`thmInfo`) with zero `sorryAx` and zero custom axioms, and its exact Lean kernel type signature is printed beside the prose summary.\n\n" ++
    "## Compilation Summary\n\n" ++
    "| Metric | Verified Count |\n" ++
    "| :-- | --: |\n" ++
    s!"| Lean Toolchain | `{stats.leanVersion}` |\n" ++
    s!"| Compiled Kernel Conclusions (Distinct Primary Theorems) | {stats.totalConclusions} ({stats.distinctPrimaryTheorems} distinct: {stats.substantiveConclusions} substantive results, {stats.recordCheckConclusions} record/table checks, {stats.kernelMetaConclusions} kernel meta/infrastructure) |\n" ++
    s!"| Axiom Profile Breakdown | pure={stats.pureLogicConclusions}, propext/Quot={stats.propQuotConclusions}, Classical={stats.classicalConclusions} |\n" ++
    s!"| Kernel-Extracted Proof Dependencies / Structural Edges / Declared Conceptual Edges | {stats.verifiedLeanProofEdges} / {stats.verifiedStructuralEdges} / {stats.declaredConceptualEdges} |\n" ++
    s!"| Deep Tier-1 Primary Source Anchors | {stats.deepSources} (Scripture={stats.scriptureSources}, Empirical={stats.empiricalSources} [{stats.empiricalWithBounds} with intervals], Historical={stats.historicalSources}, Premises={stats.premiseSources}) |\n" ++
    s!"| Distinct Primary Sources Bound (Typed) | {stats.distinctTotalKernelSources} total across kernel ({stats.distinctDirectEvidenceSources} direct-evidence conclusion sources, {stats.distinctThematicOnlySources} thematic-parallel-only conclusion sources, {stats.distinctPhilologyBoundSources} philology-dossier sources) |\n" ++
    s!"| Typed Conclusion Source-Binding Edges | {stats.directEvidenceBindingCount} empirical/textual / {stats.formalPremiseBindingCount} formal premise / {stats.thematicParallelBindingCount} thematic parallel |\n" ++
    s!"| Separate Repository Reference Archive | {stats.archiveSources} (Scripture refs={stats.archiveScriptureSources}, Literature refs={stats.archiveLiteratureSources}) |\n" ++
    s!"| Interpretive Readings Registered / Primary-to-Premise Bridge | {stats.totalReadings} ({stats.contestedReadings} contested, {stats.distinctBoundReadings} bound/flipped, {stats.primaryBridgeCount} bridged to executable premises) |\n" ++
    s!"| Evaluated Reading Profiles | {stats.profileCount} (compiled directly from reading lists) |\n" ++
    s!"| Single-Parameter Sensitivity Perturbations | {stats.sensitivityCount} |\n" ++
    s!"| Original-Language Philology Dossiers | {stats.philologyDossiers} (ruled out={stats.philologyRuledOut} [registered={stats.philologyRegisteredRuledOut}, unlinked={stats.philologyUnlinkedRuledOut}], constrained={stats.philologyConstrained}, admissible={stats.philologyAdmissible}; active philologically closed flips={stats.philologicallyClosedFlipsTotal}; unreviewed flips={stats.philologyUnreviewedFlipsTotal}) |\n\n" ++
    "## Plain-English Reader Guide: Inputs, Axes, and What Every Output Status Means\n\n" ++
    "If you are reading this catalog for the first time, here is how inputs flow into outputs:\n\n" ++
    "1. **Inputs (`Active Reading / Premise Tags`):** Each worldview profile is compiled from an explicit list of `R.*` reading tags rather than hand-typed numbers. Textual readings (`R.OT.*`, `R.NT.*`, `R.ER.*`, `R.GA.*`, `R.SYN.*`, `R.JA.*`, `R.HIS.*`) must first pass Stage 1 original-language philology review (`philology.md`); non-textual modeling premises (`R.PREM.*`) and empirical calibrations (`R.EMP.*`) must belong to the registered `DDF.Sources` catalogs.\n" ++
    "2. **Exact Arithmetic and Full Dependence Bracket (Why Fractions Look Large):** Lean computes every probability ratio using exact rational numbers (`Rat`) with zero floating-point rounding drift. On the Hinge 3 baseline (five sole-creator witness streams at `13` each under `+3` net MDL bits dividing raw odds by `2^3 = 8`), `fiveStream_threeBit_fullRange_dependence_and_stress_table` and `hinge3_consistent_four_cell_table` certify BOTH dependence models across every `c ∈ [0, 1]` inside the exact full-range bracket **`[13/8, 371293/8]`** (`1.625` to `46,411.625` to 1): at the measured `0.7%` verbatim-overlap floor, the conservative **generative shared-voice probability model** (`sharedVoiceMarginalLR / 8`, which derives directly from an explicit shared-voice mixture) evaluates to approximately **173.2 to 1**, while the direct LR-level copy-star upper curve (`empiricalJointLR / 8`) evaluates to approximately **45,229 to 1**. Because `0.7%` measures shared wording only (a lower-bound floor on cross-stream tradition dependence), the certified skeptical dependence ladder spans every tier up to total collapse (`25%` -> `5.25` shared-voice / `16,250` copy-star, `50%` -> `2.83` / `3,901.6`, `75%` -> `2.03` / `416`, `90%` -> `1.76` / `38.07`, and `100%` single-voice collapse -> `13/8 = 1.625 > 1` in both models), proving the direction (`> 1`) never flips even though magnitude depends strongly on `c`.\n" ++
    "3. **What the 13 Evaluated Axes Measure:**\n" ++
    "   - **Hinge 1 (Personal Fidelity vs. Axiarchy):** Whether cross-death redress is owned by a personal Creator, a local restorer, or an impersonal order (paired with the parameterized Inverse Order Solver).\n" ++
    "   - **Hinge 2 (Evidential Horror & Hiddenness):** Whether a frozen mortal likelihood forecast exists for suffering/hiddenness. When no frozen forecast is supplied, the engine honestly returns **`ForecastMissing`** rather than inventing a score.\n" ++
    "   - **Hinge 3 (Creator vs. Commissioned Agent):** Historical/textual odds for Jesus's identity using symmetric MDL gross-vs-net accounting (`12` base bits per side; `+3` gross bits for Creator kenosis and `+3` gross bits for Agent cultic-exception, yielding net `+3`, `0`, or `-3` bits depending on which sides buy a clause).\n" ++
    "   - **Hinge 4 (Free Refusal vs. Restorative Grace):** Finality dynamics under voluntary-only vs. unrestricted sealing. Finite mortal records cannot settle infinite-horizon tails (`same_prefix_opposite_tail_twins`).\n" ++
    "   - **Hinge 5 (Pre-Human Animal Pain & Reserve):** Returns a **`SymbolicReserveInterval`** `[w, w + (1-w)*q^n]` instead of a single fabricated point number (and collapses toward `0` when reserve weight `w = 0`).\n" ++
    "   - **Safeguarding & Allocation:** Formal institutional safety invariants (12 static checks plus participation, restoration, and bounded review) and non-fungible victim-floor allocation.\n" ++
    "   - **Ontology Ground, Modal Creation, Personal Identity, Testimony Dependence, AI Standing:** Structural deductions from explicit premises (well-founded ground, creative freedom L0, split-free continuity, copy-discounted Synoptic testimony, and behavioral underdetermination of inner standing).\n" ++
    "   - **Signs and Cosmology:** Reports active cross-layer physical constraints (channel contraction, entanglement monogamy, entropy export, regime cutoffs) and returns **`ForecastMissing`** on marked signs until frozen predictive forecasts are supplied.\n" ++
    "4. **Common Status Codes at a Glance:**\n" ++
    "   - **`ForecastMissing`**: No pre-registered, frozen quantitative forecast exists on this channel, so the kernel refuses to fabricate a Bayes factor.\n" ++
    "   - **`SymbolicReserveInterval`**: The output is a proved mathematical interval parameterized by reserve weight `w`, cap `q`, and episodes `n`, rather than a point guess.\n" ++
    "   - **`CreatorFavored` / `CommissionedAgentFavored`**: Exact Hinge 3 posterior odds are strictly above `1` (Creator) or strictly below `1` (Agent).\n" ++
    "   - **`SourceKeepsPledge` / `LocalAgentKeepsPledge`**: Identifies which party owns cross-death restoration in Hinge 1.\n" ++
    "   - **`AlmostSureReconciliation` / `VoluntaryConditionalCessationPossible` / `HardeningBreaksOpenFuture` / `EndlessDeliberationPossible`**: The four formally separated Hinge 4 finality regimes.\n" ++
    "   - **`StrengthenedSuiteSatisfied` / `BearerFloorPreservesRedress`**: Institutional safeguarding and individual victim-floor protections hold.\n" ++
    "   - **`LatentCopyReducesJointLR` / `OpenUnderdeterminedStanding`**: Shared-source copying reduces testimony weight below independence; outward behavior alone does not settle inner conscious standing.\n\n" ++
    "### Hinge 3 Three-Rate Empirical Overlap Sensitivity (5 Streams, +3 Net MDL Bits)\n\n" ++
    s!"Comparing both dependence models across all three registered SBLGNT cross-stream overlap rates (measured on NT Greek and applied uniformly across all 5 streams, including Pliny; verified in `hinge3_consistent_four_cell_table`). Creator remains strictly favored (`> 1`) across all six cells, spanning **`{svMinRateDec} : 1`** to **`{csMaxRateDec} : 1`**:\n\n" ++
    "| Empirical NT Overlap Rate | Measured Share (`c`) | Generative Shared-Voice Odds (`÷ 8`) | Copy-Star Odds (`÷ 8`) | Creator Favored (`> 1`) |\n" ++
    "| :-- | --: | --: | --: | :-: |\n" ++ h3ThreeRateMdRows ++ "\n\n"

  let profilesMd :=
    "## Live Computed Profile Evaluations\n\n" ++
    "These verdicts are computed directly by `DDF.Kernel.LogicEngine` across competing interpretive, exegetical, and probabilistic profiles. Every profile is checked for both original-language philological admissibility and reading-to-parameter consistency.\n\n" ++
    String.intercalate "\n\n" (profiles.map fun pe =>
      let actRds :=
        if pe.activeReadings.isEmpty then "(none)"
        else String.intercalate ", " (pe.activeReadings.map fun r => s!"`{r}`")
      let rows := String.intercalate "\n" <| pe.verdicts.map fun v =>
        let wit := match v.witnessTheorem with
          | some nm => s!"`{nm}`"
          | none => "(domain validation guard)"
        s!"| {mdCell v.axis} | **{mdCell v.status.code}** | {mdCell v.numericSummary} | {wit} |"
      s!"### Profile `{pe.profileId}`: {pe.profileLabel}\n\n" ++
      s!"- **Philologically Admissible:** `{pe.isPhilologicallyAdmissible}` | **Reading-Parameter Consistent:** `{pe.isReadingConsistent}`\n" ++
      s!"- **Active Reading / Premise Tags:** {actRds}\n\n" ++
      "| Axis | Computed Status | Quantitative / Structural Readout | Formal Witness Theorem |\n" ++
      "| :-- | :-- | :-- | :-- |\n" ++ rows
    ) ++ "\n\n"

  let sensRows := String.intercalate "\n" <| sensitivity.map fun s =>
    let aff := if s.affectedAxes.isEmpty then "(none)" else String.intercalate ", " s.affectedAxes
    let numAff := if s.changedNumericAxes.isEmpty then "(none)" else String.intercalate ", " s.changedNumericAxes
    s!"| `{mdCell s.perturbationId}` | {mdCell s.changedParameter} | `{mdCell s.fromValue}` -> `{mdCell s.toValue}` | {mdCell aff} | {mdCell numAff} | {mdCell s.summary} |"
  let sensMd :=
    "## Single-Parameter Sensitivity Matrix\n\n" ++
    "Each row changes one baseline input. Changed Status Axes and Changed Quantitative Readout Axes are tracked separately so shifts in numerical bounds (such as panel decay rates or sighting diagnostics) remain visible even when a categorical status stays unchanged.\n\n" ++
    "| Perturbation | Parameter Changed | Shift | Changed Status Axes | Changed Quantitative Axes | Computed Impact |\n" ++
    "| :-- | :-- | :-- | :-- | :-- | :-- |\n" ++ sensRows ++ "\n\n"

  let lorRows := String.intercalate "\n" <| oneRealityBridgeCatalog.map fun entry =>
    s!"| `{mdCell entry.id}` | {mdCell entry.direction.label} | `{mdCell entry.tier.code}` | {mdCell entry.alignment.label} | {mdCell entry.realityOrMathAnchor} | {mdCell entry.divinityOrTextClaim} | {mdCell entry.bridgeAssumption} | `{entry.leanTheoremRef}` |"
  let lorMd :=
    "## Bidirectional One-Reality Bridge, Inverse Eliminations, and Active Diagnostic Tensions\n\n" ++
    "Derived directly from `DDF.Kernel.LogosOneRealityBridge` (`logos_one_reality_joint_coherence`, `reality_to_divinity_inverse_eliminations`, `active_tensions_formal_diagnostics`, `one_reality_bridge_catalog_audit`). " ++
    "Connects bottom-up SAT-extracted textual invariants and cross-domain mathematical theorems with the ten-stratum `GrandUnifiedRealityModel` across four non-conflated teleology tiers (`T1_PHYSICAL_INFO`, `T2_BIOLOGICAL_HOMEOSTASIS`, `T3_COGNITIVE_FORMATION`, `T4_PERSONAL_COVENANT`). " ++
    "Every row declares its explicit modeling bridge assumption and exposes active misalignments and open hinges rather than hiding them.\n\n" ++
    "| Entry ID | Direction | Teleology Tier | Alignment Status | Reality / Math Anchor | Divinity / Text Claim | Explicit Bridge Assumption | Proved Lean Theorem |\n" ++
    "| :-- | :-- | :-: | :-- | :-- | :-- | :-- | :-- |\n" ++ lorRows ++ "\n\n"

  let domainSections := String.intercalate "\n" <| allDomains.map fun dom =>
    let domItems := conclusions.filter fun ac => ac.entry.domain == dom
    if domItems.isEmpty then ""
    else
      let itemsMd := String.intercalate "\n\n" <| domItems.map fun ac =>
        let e := ac.entry
        let proofDepsMd :=
          if ac.verifiedLeanProofDeps.isEmpty then "(no registered upstream theorem in Lean proof term)"
          else String.intercalate ", " (ac.verifiedLeanProofDeps.map fun d => s!"`{d}`")
        let structDepsMd :=
          if ac.verifiedStructuralDeps.isEmpty then ""
          else s!"\n- **Kernel-Extracted Structural/Definition Dependencies:** {String.intercalate ", " (ac.verifiedStructuralDeps.map fun d => s!"`{d}`")}"
        let conceptualDepsMd :=
          if e.dependsOn.isEmpty then "(root conclusion)"
          else String.intercalate ", " (e.dependsOn.map fun d => s!"`{d}`")
        let srcMd := String.intercalate "\n" <| e.sourceBindings.map fun b =>
          let rTag :=
            if b.readingIds.isEmpty then ""
            else s!" [readings: {String.intercalate ", " (b.readingIds.map fun r => s!"`{r}`")}]"
          s!"  - `{b.sourceId}` [**{b.kind.label}**]{rTag}: {b.role}"
        let liveFlipMd :=
          if ac.liveFlips.isEmpty then "No reviewed live reading-dependent flip is open for this entry."
          else String.intercalate ", " (ac.liveFlips.map fun r => s!"`{r}`")
        let closedFlipMd :=
          if ac.philologicallyClosedFlips.isEmpty then ""
          else s!"\n- **Philologically Closed Flips (Ruled Out by Original Language):** {String.intercalate ", " (ac.philologicallyClosedFlips.map fun r => s!"`{r}`")}"
        let unrevFlipMd :=
          if ac.unreviewedFlips.isEmpty then ""
          else s!"\n- **Unreviewed Candidate Flips (Absent from Stage 1 Dossiers):** {String.intercalate ", " (ac.unreviewedFlips.map fun r => s!"`{r}`")}"
        let axList :=
          if ac.usedAxioms.isEmpty then "none (pure logic)"
          else String.intercalate ", " ac.usedAxioms
        let roleTag := match e.effectiveRole with
          | .substantiveResult => ""
          | .recordCheck => " [Record / Table Check]"
          | .kernelMeta => " [Kernel Meta / Infrastructure]"
        s!"### `{e.id}`: {e.title}{roleTag}\n\n" ++
        s!"- **Conclusion Role:** {e.effectiveRole.label}\n" ++
        s!"- **Verdict Kind:** {e.verdictKind.label}\n" ++
        s!"- **Verified Lean Theorem:** `{e.leanDeclaration}` (module `{ac.moduleName}`)\n" ++
        s!"- **Verified Lean Type Signature:** `{ac.leanTypeSignature}`\n" ++
        s!"- **Audited Axiom Profile:** `{ac.axiomProfile}` ({axList})\n" ++
        s!"- **Kernel-Extracted Lean Proof Dependencies:** {proofDepsMd}{structDepsMd}\n" ++
        s!"- **Declared Conceptual Dependencies:** {conceptualDepsMd}\n" ++
        s!"- **Formal Conclusion:** {e.formalStatement}\n" ++
        s!"- **Formal Boundary / Scope:** {e.boundaryNote}\n" ++
        s!"- **Live Flips Under Readings:** {liveFlipMd}{closedFlipMd}{unrevFlipMd}\n" ++
        s!"- **Primary Source Bindings:**\n{srcMd}"
      s!"## Domain `{dom.code}`: {dom.label} ({domItems.length})\n\n{itemsMd}\n"

  header ++ profilesMd ++ sensMd ++ lorMd ++ domainSections

/-- Render `kernel/README.md`: standalone entry guide for the compiled kernel
with strictly uninflated Deep Tier-1 vs Reference Archive counts. -/
def renderReadmeMd (stats : CompileStats) : String :=
  "# DDF formal results\n\n" ++
  "The [Lean project](../formal/ddf-lean/) generates these files. " ++
  "Use the Markdown files to read the statements and the JSON file to query them.\n\n" ++
  "## Generated Artifacts\n\n" ++
  s!"1. `conclusions.md`: Full catalog of **{stats.totalConclusions}** kernel-verified conclusions ({stats.substantiveConclusions} substantive results, {stats.recordCheckConclusions} record/table checks, and {stats.kernelMetaConclusions} kernel meta/infrastructure proofs; {stats.distinctPrimaryTheorems} distinct primary Lean theorems, each printed with its live Lean kernel type signature and kernel-extracted proof dependencies) across all 12 reality domains, live multi-profile evaluations ({stats.profileCount} reading-compiled profiles across 13 non-competitive axes), bidirectional one-reality bridge diagnostics, and the {stats.sensitivityCount}-row single-parameter sensitivity matrix.\n" ++
  s!"2. `sources.md`: Full atlas of **{stats.deepSources}** Deep Tier-1 primary source anchors ({stats.scriptureSources} original-language Hebrew/Aramaic/Greek Scripture anchors with full text, {stats.empiricalSources} empirical studies of which {stats.empiricalWithBounds} carry kernel-checked rational intervals, {stats.historicalSources} historical/patristic witnesses, and {stats.premiseSources} explicit modeling premises; **{stats.distinctTotalKernelSources}** distinct sources bound across the kernel: **{stats.distinctDirectEvidenceSources}** direct-evidence conclusion sources, **{stats.distinctThematicOnlySources}** thematic-parallel-only conclusion sources, and **{stats.distinctPhilologyBoundSources}** philology-dossier sources), plus **{stats.totalReadings}** interpretive readings ({stats.contestedReadings} contested, {stats.distinctBoundReadings} bound/flipped, **{stats.primaryBridgeCount}** bridged directly to executable premises) and a clearly separated **{stats.archiveSources}**-entry Repository Reference Archive ({stats.archiveScriptureSources} normalized Scripture references and {stats.archiveLiteratureSources} bibliographic literature citations).\n" ++
  s!"3. `philology.md`: Deep original-language Hebrew, Aramaic, and Koine Greek philological tightening atlas (**{stats.philologyDossiers}** dossiers auditing **{stats.philologyRuledOut + stats.philologyConstrained + stats.philologyAdmissible}** candidate readings: **{stats.philologyRuledOut}** linguistically ruled out [{stats.philologyRegisteredRuledOut} registered {if stats.philologyRegisteredRuledOut == 1 then "reading" else "readings"}, {stats.philologyUnlinkedRuledOut} unlinked claims], **{stats.philologyConstrained}** linguistically constrained, **{stats.philologyAdmissible}** linguistically admissible; **{stats.philologicallyClosedFlipsTotal}** conclusion reading flips actively closed by the philology gate), each printed with its witness theorem's live Lean type signature.\n" ++
  "4. `meaning-extraction.md`: Live corpus-wide original-language Meaning Extraction Engine audit across all Deep Tier-1 sources, readings, and philology dossiers, enforcing 5-layer grammar/context separation, strict commentator-prestige invariance (Layer X quarantine), zero-silent-leap bridge conservation, automated commentary-smuggling detection, and the 32-passage cross-corpus hard-text extraction benchmark.\n" ++
  "5. `conclusions.json`: Machine-readable graph of all Deep Tier-1 sources, separate archive references, readings, primary-to-premise reading projections, cross-layer constraint transfers (`constraintTransfers`), bidirectional one-reality bridge catalog (`oneRealityBridgeCatalog`), philology dossiers, corpus-wide meaning extraction summary, audited conclusions (with typed binding kinds, 3-way conclusion roles, live Lean type signatures, proof dependencies, and philologically partitioned flips), axiom profiles, profile evaluations, and sensitivity perturbations.\n\n" ++
  "## How Inputs Become Outputs (Plain-English Pipeline)\n\n" ++
  "1. **Primary Inputs (`formal/ddf-lean/DDF/Sources/`):** Raw Hebrew, Aramaic, Greek, Latin, Arabic, historical, and empirical records plus explicit modeling premises and multi-sided `R.*` interpretive reading options.\n" ++
  s!"2. **Stage 1 Language Filter (`DDF/Kernel/Philology*`):** {stats.philologyDossiers} original-language philology dossiers classify candidate readings as *Linguistically Ruled Out*, *Linguistically Constrained*, or *Linguistically Admissible* BEFORE any Hinge or profile runs. Unreviewed textual readings are rejected.\n" ++
  "3. **Formal Mathematics & Hinges (`DDF/Foundations/`, `DDF/Reality/`, `DDF/Hinges/`):** Machine-checked theorems separate what pure math proves, what requires normative/metaphysical postulates (`N`, `R`, `C`), and what remains formally open (`ForecastMissing` or `SymbolicReserveInterval`).\n" ++
  "4. **Executable Compiler (`DDF/Kernel/LogicEngine.lean` + `Compiler.lean`):** Compiles reading lists into 13-axis profile verdicts, audits all theorems against Lean's live kernel (`0 sorry`, `0 custom axioms`), and emits every file in this `kernel/` directory.\n\n" ++
  "## Which File Should I Open First?\n\n" ++
  "- **Want the interactive visual version?** Follow the [explorer guide](../explorer/README.md) to browse the results locally.\n" ++
  "- **Want to see profile verdicts, Hinge odds, and the registered theorems?** Open `conclusions.md` (includes a plain-English Reader Guide at the top).\n" ++
  "- **Want to check raw Hebrew/Greek texts or why a reading was ruled out?** Open `philology.md` and `sources.md`.\n" ++
  "- **Want to inspect corpus morphology and the SAT solver?** Open `meaning-extraction.md`.\n\n" ++
  "## Rebuilding\n\nRun from the research directory.\n\n" ++
  "```bash\n" ++
  "npm run compile:kernel\n" ++
  "```\n"

private def renderSourcePayloadJson (p : SourcePayload) : String :=
  match p with
  | .scripture a =>
    let termsJson := "[" ++ String.intercalate ", " (a.keyTerms.map fun t =>
      "{" ++
      "\"headword\": " ++ jsonStr t.headword ++ ", " ++
      "\"transliteration\": " ++ jsonStr t.transliteration ++ ", " ++
      "\"morphology\": " ++ jsonStr t.morphology ++ ", " ++
      "\"glossRange\": " ++ jsonStrList t.glossRange ++
      "}") ++ "]"
    let witsJson := "[" ++ String.intercalate ", " (a.witnesses.map fun w =>
      "{" ++
      "\"editionOrManuscript\": " ++ jsonStr w.editionOrManuscript ++ ", " ++
      "\"variantNote\": " ++ jsonStr w.variantNote ++ ", " ++
      "\"stability\": " ++ jsonStr w.stability ++
      "}") ++ "]"
    "{" ++
    "\"testament\": " ++ jsonStr a.testament ++ ", " ++
    "\"bookName\": " ++ jsonStr a.bookName ++ ", " ++
    "\"passage\": " ++ jsonStr a.passage ++ ", " ++
    "\"language\": " ++ jsonStr a.language.label ++ ", " ++
    "\"originalText\": " ++ jsonStr a.originalText ++ ", " ++
    "\"transliteration\": " ++ jsonStr a.transliteration ++ ", " ++
    "\"genre\": " ++ jsonStr a.genre ++ ", " ++
    "\"addresseeScope\": " ++ jsonStr a.addresseeScope ++ ", " ++
    "\"keyTerms\": " ++ termsJson ++ ", " ++
    "\"witnesses\": " ++ witsJson ++
    "}"
  | .empirical a =>
    let boundsJson := "[" ++ String.intercalate ", " (a.quantitativeBounds.map fun (lbl, iv) =>
      let ptJson := match iv.point with | none => "null" | some q => jsonStr (formatRat q)
      "{" ++
      "\"label\": " ++ jsonStr lbl ++ ", " ++
      "\"lower\": " ++ jsonStr (formatRat iv.lower) ++ ", " ++
      "\"point\": " ++ ptJson ++ ", " ++
      "\"upper\": " ++ jsonStr (formatRat iv.upper) ++ ", " ++
      "\"unit\": " ++ jsonStr iv.unit ++ ", " ++
      "\"rendered\": " ++ jsonStr iv.render ++
      "}") ++ "]"
    "{" ++
    "\"citation\": " ++ jsonStr a.citation ++ ", " ++
    "\"identifier\": " ++ jsonStr a.identifier ++ ", " ++
    "\"studyDesign\": " ++ jsonStr a.studyDesign ++ ", " ++
    "\"sampleOrScope\": " ++ jsonStr a.sampleOrScope ++ ", " ++
    "\"quantitativeBounds\": " ++ boundsJson ++
    "}"
  | .historical a =>
    "{" ++
    "\"witness\": " ++ jsonStr a.witness ++ ", " ++
    "\"dateRange\": " ++ jsonStr a.dateRange ++ ", " ++
    "\"language\": " ++ jsonStr a.language.label ++ ", " ++
    "\"originalExcerpt\": " ++ jsonStr a.originalExcerpt ++ ", " ++
    "\"transliteration\": " ++ jsonStr a.transliteration ++ ", " ++
    "\"transmissionNotes\": " ++ jsonStr a.transmissionNotes ++
    "}"
  | .premise a =>
    "{" ++
    "\"domain\": " ++ jsonStr a.domain ++ ", " ++
    "\"formalRole\": " ++ jsonStr a.formalRole ++ ", " ++
    "\"mathematicalStatement\": " ++ jsonStr a.mathematicalStatement ++ ", " ++
    "\"contestabilityNote\": " ++ jsonStr a.contestabilityNote ++
    "}"
  | .archiveScripture a | .archiveLiterature a =>
    "{" ++
    "\"category\": " ++ jsonStr a.category ++ ", " ++
    "\"citation\": " ++ jsonStr a.citation ++ ", " ++
    "\"identifier\": " ++ jsonStr a.identifier ++ ", " ++
    "\"notes\": " ++ jsonStr a.notes ++
    "}"

/-- Render `kernel/philology.md`: deep Hebrew, Aramaic, and Koine Greek
philological tightening atlas with witness Lean signatures and accurate labels. -/
def renderPhilologyMd (stats : CompileStats) (dossiers : List AuditedPhilologyDossier) : String :=
  let totalVerdicts := stats.philologyRuledOut + stats.philologyConstrained + stats.philologyAdmissible
  let header :=
    "# DDF Kernel Original-Language Philology & Friction-Tightening Atlas\n\n" ++
    "Generated directly by `lake exe ddf_compile` from verified Lean 4 philological dossiers. Every witness theorem below was verified live against the compiled Lean environment.\n\n" ++
    "## How to Read Stage 1 Philology Verdicts\n\n" ++
    "Stage 1 philology is strictly isolated in the Lean import graph from theology, Hinges, and worldview scoring (`verify_lean.sh` enforces this automatically). Every dossier classifies candidate readings of a passage into three auditable tiers:\n\n" ++
    "- **Linguistically Ruled Out:** Incompatible with verified original-language grammar, lexical range, or manuscript text. Blocked from entering any profile.\n" ++
    "- **Linguistically Constrained:** Grammatically possible only under a minority textual variant, contested punctuation, or an explicit extra modeling clause (such as a 3-bit kenotic or cultic-exception clause).\n" ++
    "- **Linguistically Admissible:** Genuinely sustained by the original text and allowed to feed open Hinges or explicit `inTension` conflict diagnostics.\n\n" ++
    s!"- **Total Philological Dossiers:** {stats.philologyDossiers}\n" ++
    s!"- **Total Candidate Readings Audited:** {totalVerdicts} " ++
      s!"(**{stats.philologyRuledOut}** Linguistically Ruled Out [{stats.philologyRegisteredRuledOut} registered {if stats.philologyRegisteredRuledOut == 1 then "reading" else "readings"}, {stats.philologyUnlinkedRuledOut} unlinked claims], " ++
      s!"**{stats.philologyConstrained}** Linguistically Constrained, " ++
      s!"**{stats.philologyAdmissible}** Linguistically Admissible)\n" ++
    s!"- **Lean Toolchain:** {stats.leanVersion}\n\n"
  let body := String.intercalate "\n\n" <| dossiers.map fun ad =>
    let d := ad.dossier
    let srcs := String.intercalate ", " (d.sourceIds.map fun s => s!"`{s}`")
    let rows := String.intercalate "\n" <| d.readingVerdicts.map fun v =>
      let rid := match v.readingId? with | some r => s!"`{r}`" | none => "(unlinked reading)"
      s!"| {rid} | {mdCell v.readingLabel} | **{mdCell v.status.label}** | {mdCell v.grammaticalReason} |"
    s!"## `{d.dossierId}`: {d.title}\n\n" ++
    s!"- **Hinge / Domain:** {d.hingeOrDomain}\n" ++
    s!"- **Primary Language:** {d.language.label}\n" ++
    s!"- **Original Text:** {d.originalPhrase}\n" ++
    s!"- **Transliteration:** *{d.transliteration}*\n" ++
    s!"- **Bound Primary Sources:** {srcs}\n" ++
    s!"- **Formal Witness Theorem:** `{d.formalWitnessTheorem}` (module `{ad.witnessModuleName}`, axioms `{ad.witnessAxiomProfile}`)\n" ++
    s!"- **Verified Witness Type Signature:** `{ad.witnessTypeSignature}`\n" ++
    s!"- **Morphological & Syntactic Analysis:** {d.morphologicalAndSyntacticAnalysis}\n" ++
    s!"- **Second-Temple & Manuscript Evidence:** {d.secondTempleAndManuscriptEvidence}\n" ++
    s!"- **Friction Resolution Summary:** {d.frictionResolutionSummary}\n\n" ++
    "| Reading ID | Candidate Reading | Philological Status | Grammatical & Textual Basis |\n" ++
    "| :-- | :-- | :-- | :-- |\n" ++ rows
  header ++ body ++ "\n"

/-- Render `kernel/meaning-extraction.md`: corpus-wide original-language Meaning
Extraction Engine audit across all Deep Tier-1 sources, readings, and philology
dossiers, enforcing 5-layer grammar/context separation, commentator-prestige
invariance (Layer X quarantine), zero-silent-leap bridge conservation, and
automated commentary-smuggling detection. -/
def renderMeaningExtractionMd (stats : CompileStats) (deepSources : List SourceRecord)
    (readings : List ReadingOption) (dossiers : List PhilologicalDossier) : String :=
  let summary := auditCorpusExtraction deepSources readings dossiers
  let header :=
    "# DDF Kernel Corpus-Wide Original-Language Meaning Extraction Audit\n\n" ++
    "Generated directly by `lake exe ddf_compile` from `DDF.Kernel.MeaningExtractionEngine` across every Deep Tier-1 primary source, interpretive reading, and original-language philology dossier. " ++
    "This engine enforces a strict mathematical separation between observable Layer 0-2 textual meaning (manuscript witnesses, original-language lexical ranges, morphosyntax, speaker role, discourse frame, and explicit addressee scope) and Layer-4 extra-textual bridges or Layer-X external opinions (church fathers, rabbis, reformers, scholars, councils, or framework authors).\n\n" ++
    "## Formal Guarantees Proved in Lean 4 (14 Machine-Checked Theorems)\n\n" ++
    "| # | Verified Theorem | Enforced Anti-Bias / Extraction Guarantee |\n" ++
    "| --: | :-- | :-- |\n" ++
    "| 1 | `narrative_report_does_not_entail_prescription` | Descriptive narrative reports never yield universal commands directly. |\n" ++
    "| 2 | `flawed_or_adversary_speaker_scoped_to_speaker` | Speech of flawed characters or adversaries is strictly scoped to that speaker under every policy. |\n" ++
    "| 3 | `quoted_slogan_and_foil_blocked_from_author_endorsement` | Quoted opponent slogans, dramatic foil dialogues, irony/hyperbole, and parables/apocalyptic symbols cannot auto-promote to literal statutes. |\n" ++
    "| 4 | `genre_blocks_exceptionless_law_extraction` | Wisdom observations and lament/imprecation petitions never auto-promote to exceptionless universal statutes. |\n" ++
    "| 5 | `local_scope_requires_explicit_bridge_to_universalize` | Episodic, local Israelite covenant, local assembly, and ambiguous-scope clauses require an explicit `ScopeLift` bridge. |\n" ++
    "| 6 | `variant_sensitive_clause_propagates_uncertainty` | Sense-altering manuscript variants and disputed insertions strictly propagate `variantSensitive = true`. |\n" ++
    "| 7 | `polysemous_headword_preserves_uneliminated_senses` | Every attested lexical gloss not ruled out by immediate clause syntax remains live. |\n" ++
    "| 8 | `authority_prestige_invariance` | Commentator fame, historical era, consensus %, institutional backing, and framework alignment have strictly zero effect on Layer 0-2 extracted meaning. |\n" ++
    "| 9 | `opinion_cannot_eliminate_live_lexical_sense` | External historical or modern opinions can never delete an uneliminated original-language lexical gloss. |\n" ++
    "| 10 | `monotonic_syntax_refinement_and_no_fabrication` | Verifiable syntactic constraints narrow live glosses monotonically and can never fabricate a gloss absent from the lexical domain. |\n" ++
    "| 11 | `bridge_transparency_conservation` | Any universal norm derived beyond strict Layer 0-2 extraction must carry a nonempty explicit `BridgeRule` ledger (zero silent leaps). |\n" ++
    "| 12 | `cross_corpus_witness_triangulation_order_invariant` | Compositional intersection across independent witnesses is permutation-invariant and monotonically shrinking. |\n" ++
    "| 13 | `flat_literal_intersection_exposes_canonical_tensions` | Mutually exclusive flat-literal constraints yield empty intersection and force transparent scoping, temporal, or genre bridges. |\n" ++
    "| 14 | `philology_gate_blocks_ruled_out_and_preserves_admissible` | Readings ruled out by original-language philology are strictly blocked; constrained readings force explicit disclosure. |\n\n"
  let corpusTable :=
    "## Live Corpus-Wide Extraction Audit (All Deep Tier-1 Sources)\n\n" ++
    "| Corpus Metric | Audited Value |\n" ++
    "| :-- | --: |\n" ++
    s!"| Lean Toolchain | `{stats.leanVersion}` |\n" ++
    s!"| Total Deep Tier-1 Primary Sources Audited | {summary.totalDeepSources} |\n" ++
    s!"| Original-Language Scripture Passages Audited | {summary.scriptureCount} ({summary.scriptureWithOriginalScript} with raw Hebrew/Aramaic/Greek script) |\n" ++
    s!"| Total Key Original-Language Lemmas Extracted | {summary.totalKeyTerms} |\n" ++
    s!"| Total Attested Lexical Glosses Preserved | {summary.totalAttestedGlosses} ({summary.totalPolysemousTerms} polysemous lemmas with >= 2 live glosses) |\n" ++
    s!"| Manuscript-Variant-Sensitive Scripture Passages Flagged | {summary.scriptureVariantSensitive} |\n" ++
    s!"| Scripture Passages Requiring Explicit Layer-4 Bridge for Universal Norm | {summary.scriptureRequiringExplicitBridge} |\n" ++
    s!"| Strict Direct Universal Statutory Candidates (Zero Extra Bridge) | {summary.scriptureDirectStrictCandidate} |\n" ++
    s!"| Historical / Archaeological / Comparative Witnesses (Layer X / Context) | {summary.historicalCount} ({summary.historicalWithOriginalExcerpt} with original-language excerpt) |\n" ++
    s!"| Empirical Quantitative Studies (Separated from Normative Leaps) | {summary.empiricalCount} ({summary.empiricalWithVerifiedBounds} with verified rational intervals) |\n" ++
    s!"| Explicit Layer-4 Formal Modeling Premises (Quarantined from Raw Text) | {summary.formalPremiseCount} |\n" ++
    s!"| Philology Gate Integration (`PhilologicalDossier` Verdicts) | {summary.philologyDossierCount} dossiers (Ruled Out={summary.philologyRuledOutCount}, Constrained={summary.philologyConstrainedCount}, Admissible={summary.philologyAdmissibleCount}) |\n" ++
    s!"| Automated Commentary-Smuggling Leaks in Scripture Sources | {summary.scriptureCommentaryLeakSources} |\n" ++
    s!"| Automated Commentary-Smuggling Leaks in Scripture Readings | {summary.readingCommentaryLeakCount} |\n\n"
  let leakSection :=
    if summary.scriptureCommentaryLeakIds.isEmpty && summary.readingCommentaryLeakIds.isEmpty then
      "### Automated Commentary-Smuggling Gate: PASS (0 Leaks Detected Across All Scripture Sources and Readings)\n\n" ++
      "Zero forbidden modern commentary or framework tokens were detected in raw Layer 0-2 Scripture titles, genres, addressee scopes, lexical glosses, witness notes, or Scripture reading bases.\n\n"
    else
      let scRows := String.intercalate "\n" <| summary.scriptureCommentaryLeakIds.map fun (sid, toks) =>
        s!"- Source `{sid}`: {String.intercalate ", " toks}"
      let rdRows := String.intercalate "\n" <| summary.readingCommentaryLeakIds.map fun (rid, toks) =>
        s!"- Reading `{rid}`: {String.intercalate ", " toks}"
      "### Automated Commentary-Smuggling Audit (Flagged Entries Requiring Scrub)\n\n" ++
      (if scRows.isEmpty then "" else s!"**Scripture Sources ({summary.scriptureCommentaryLeakSources}):**\n{scRows}\n\n") ++
      (if rdRows.isEmpty then "" else s!"**Scripture Readings ({summary.readingCommentaryLeakCount}):**\n{rdRows}\n\n")
  let benchRows := String.intercalate "\n" <| hardTextExtractionBenchmark.map fun c =>
    let v := extractMeaning strictExtractionPolicy c
    let glossStr := String.intercalate "; " v.liveLexicalGlosses
    let bridgeStr :=
      if v.requiredBridgesForUniversal.isEmpty then "(none: direct strict universal)"
      else String.intercalate "; " (v.requiredBridgesForUniversal.map BridgeRule.label)
    let directFlag := if v.extractsUniversalNormDirectly then "**YES (Direct)**" else "No (Blocked)"
    let varFlag := if v.variantSensitive then "**Variant**" else "Stable"
    s!"| `{mdCell c.sourceId}` | `{mdCell c.headword}` | {mdCell c.speechAct.label} | {mdCell c.speaker.label} | {mdCell c.discourseFrame.label} | {mdCell c.scope.label} | {varFlag} | {directFlag} | {mdCell glossStr} | {mdCell bridgeStr} |"
  let benchSection :=
    s!"## 32-Passage Cross-Corpus Hard-Text and Control Extraction Benchmark\n\n" ++
    s!"Kernel-verified audit (`hardTextExtractionBenchmark_strict_audit`): **{summary.benchmarkTotal}** passages audited under `strictExtractionPolicy`: " ++
    s!"**{summary.benchmarkDirectUniversal}** direct universal controls (`Mic 6:8`, `Matt 22:34-40`, `1 Tim 1:8-11`), " ++
    s!"**{summary.benchmarkVariantSensitive}** manuscript-variant-sensitive passages flagged, " ++
    s!"**{summary.benchmarkDiscourseBlocked}** non-direct discourse frames blocked (character speech, dramatic foil, quoted slogans, parable, apocalyptic symbol), " ++
    s!"and **{summary.benchmarkScopeBridgeRequired}** locally scoped clauses requiring an explicit `ScopeLift` bridge.\n\n" ++
    "| Source ID | Original Headword | Speech Act | Speaker | Discourse Frame | Scope | Textual Stability | Strict Direct Universal? | Live Uneliminated Glosses | Required Layer-4 Bridges |\n" ++
    "| :-- | :-- | :-- | :-- | :-- | :-- | :-: | :-: | :-- | :-- |\n" ++
    benchRows ++ "\n\n"
  let synthRows := String.intercalate "\n" <| strictSynthesizedTable.map fun (a, st) =>
    s!"| `{repr a}` | {mdCell a.label} | **{mdCell st.label}** |"
  let synthSection :=
    "## Bottom-Up Premise Synthesis and Scope-Sensitivity Audit (Exact Finite-Model Solver over 26 Encoded Original-Language ASTs)\n\n" ++
    "Derived forwards from `DDF.Kernel.ForwardPremiseCompiler` via a sound-and-complete finite-model solver (`searchSat_sound`, `searchSat_complete`, `isSatisfiable_iff`) over explicitly documented clause encodings and scope tags (`literalAddressee`, `statedClaimReach`, and `reachGround`), with scope sensitivity audited in `scope_retag_sensitivity_verified`:\n" ++
    "- **Flat Literalism (`flatLiteral_corpus_unsat`):** PROVABLY `UNSAT` (0 satisfying models across all `2^16` truth assignments) due to speaker-foil collision (`Job 4:7-9` vs `Job 42:7`/`Eccl 9:11-12`/`John 9:1-7`) and scope-collapsed slavery collision (`Lev 25:35-46` vs `1 Tim 1:8-11`).\n" ++
    "- **Naive Covenant Universalization (`naive_covenant_universalization_exposes_slavery_tension`):** PROVABLY `UNSAT` even after filtering dramatic foils, formally exposing the intra-canonical tension between Sinai-scoped `Lev 25:35-46` and universal `1 Tim 1:8-11`.\n" ++
    "- **Strict Scoped Extraction (`strict_forward_synthesis_exact_discovery`):** PROVABLY `SAT`, classifying all 16 atoms into **8** forced-true invariants, **2** forced-false refutations, **5** active open Hinges, and **1** unconstrained atom (`forbidExtraditingEscapedSlave`, whose sole clause `Deut 23:15-16` is filtered out as covenant-local).\n\n" ++
    "| Semantic Atom | Plain Textual Proposition | Solver-Derived Status |\n" ++
    "| :-- | :-- | :-- |\n" ++
    synthRows ++ "\n\n"
  let accRows := String.intercalate "\n" <| existingPremiseAccuracyAudit.map fun r =>
    let srcs := if r.sourceBasis.isEmpty then "(none: extra-textual math/empirical)" else String.intercalate ", " (r.sourceBasis.map fun s => s!"`{s}`")
    s!"| `{mdCell r.premiseId}` | {mdCell r.premiseTitle} | {srcs} | **{mdCell r.computedGrade.label}** | {mdCell r.honestAccuracyNote} |"
  let accSection :=
    "## Existing-Premise Accuracy Scorecard Against Actual Sources (19 Audited Premise Families)\n\n" ++
    "Mechanically graded by `gradeExistingPremise` directly against live solver outputs (`existingPremiseAccuracyAudit_verified`): **7** `TEXT-FORCED`, **5** `OPEN HINGE`, **1** `LOCAL TEXT ONLY (ScopeLift Required)`, **4** `NON-TEXTUAL (Pure Math / Empirical)`, and **2** `TEXT-REFUTED`.\n\n" ++
    "| Existing Premise ID | Premise Description | Primary Source Basis | Computed Accuracy Grade | Honest Assessment |\n" ++
    "| :-- | :-- | :-- | :-- | :-- |\n" ++
    accRows ++ "\n\n"
  let e2eRows := String.intercalate "\n" <| endToEndLanguageToMathMap.map fun ch =>
    let srcs := String.intercalate ", " (ch.stage1_sources.map fun s => s!"`{s}`")
    s!"| `{mdCell ch.chainId}` | {srcs} | {mdCell ch.stage2_languageAndContext} | **{mdCell ch.stage3_solverStatus.label}** | `{mdCell ch.stage4_premiseId}` ({mdCell ch.stage4_accuracyGrade.label}) | {mdCell ch.stage5_logicAxisAndVerdict} | `{ch.stage6_provedMathTheorem}` |"
  let e2eSection :=
    s!"## Audited Language-to-Math Derivation Map ({endToEndLanguageToMathMap.length} Traced 6-Stage Chains With Explicit Bridge Boundaries)\n\n" ++
    "Every row below traces a verified chain from original Hebrew/Aramaic/Greek text and manuscript witnesses -> Layer 0-2 morphosyntax and discourse context -> exact finite-model SAT solver -> formal premise accuracy grade -> executable `DDF.Kernel.LogicEngine` verdict -> proved Lean 4 mathematical theorem (`endToEndLanguageToMathMap_coherent`, `endToEndLanguageToMathMap_sources_in_sat_corpus`, `end_to_end_text_branch_propagates_to_logic_engine`), explicitly disclosing extra-textual modeling or engineering bridges where present.\n\n" ++
    "| Chain ID | Stage 1: Original Sources | Stage 2: Morphology & Context | Stage 3: Solver Output | Stage 4: Premise & Grade | Stage 5: Live LogicEngine Axis | Stage 6: Proved Lean Theorem |\n" ++
    "| :-- | :-- | :-- | :-- | :-- | :-- | :-- |\n" ++
    e2eRows ++ "\n\n"
  let tb := ddf810TreebankCrossAudit
  let totTbVerses := bookMorphologyStats.foldl (fun acc b => acc + b.totalVerses) 0
  let totTbTokens := bookMorphologyStats.foldl (fun acc b => acc + b.totalTokens) 0
  let totTbHeb := bookMorphologyStats.foldl (fun acc b => acc + b.hebrewTokens) 0
  let totTbAra := bookMorphologyStats.foldl (fun acc b => acc + b.aramaicTokens) 0
  let totTbGrk := bookMorphologyStats.foldl (fun acc b => acc + b.greekTokens) 0
  let totTbInd := bookMorphologyStats.foldl (fun acc b => acc + b.indicativeOrWayyiqtolTokens) 0
  let totTbImp := bookMorphologyStats.foldl (fun acc b => acc + b.imperativeTokens) 0
  let totTbProh := bookMorphologyStats.foldl (fun acc b => acc + b.prohibitionClauses) 0
  let lemmaRows := String.intercalate "\n" <| canonLemmaDistributions.map fun lm =>
    s!"| `{mdCell lm.lemmaKey}` | {lm.language.label} | `{mdCell lm.headword}` (*{mdCell lm.transliteration}*) | {lm.totalOccurrences} | {lm.distinctBookCount} | {mdCell lm.lexicalRange} |"
  let treebankSection :=
    "## Open-License Whole-Bible Morphological Treebank Census (OSHB WLC 4.20 + MorphGNT SBLGNT)\n\n" ++
    "Extracted reproducibly by `tools/ingest_bible_treebanks.py` across all 66 canonical books and checked for internal arithmetic and table consistency inside `DDF.Kernel.TreebankMorphologyBridge` (record-table checks; raw XML/text parsing happens in the external script):\n\n" ++
    "| Treebank Metric | Objective Count |\n" ++
    "| :-- | --: |\n" ++
    s!"| Total Canonical Books / Verses / Word Tokens | 66 books / {totTbVerses} verses / {totTbTokens} tokens |\n" ++
    s!"| Original-Language Token Breakdown | {totTbHeb} Hebrew + {totTbAra} Aramaic (Gen, Jer, Ezra, Dan) + {totTbGrk} Koine Greek |\n" ++
    s!"| Whole-Canon Verbal Mood Ratio | {totTbInd} indicative/narrative verbs vs {totTbImp} imperatives + {totTbProh} prohibitions (indicative exceeds imperative by more than 6x) |\n" ++
    s!"| DDF 810-Anchor Ground-Truth Cross-Audit | {tb.resolvedInPrimaryTreebanks} resolved + {tb.variantOmittedInSblgntMainText} SBLGNT variant-omitted (John 7:53-8:11) = {tb.totalRegisteredScriptureAnchors} / 810 across {tb.distinctCanonicalBooksCovered} books |\n" ++
    s!"| Whole-Bible Verse & Token Coverage of DDF Anchors | {tb.distinctCanonicalVersesCovered} / {tb.totalCanonicalVersesInTreebanks} distinct verses ({tb.totalTreebankTokensInAnchors} word tokens; {tb.anchorsWithImperativeOrProhibition} imperative-bearing, {tb.anchorsPurelyNonImperative} purely non-imperative, {tb.anchorsWithAramaicMorphology} Aramaic-bearing) |\n\n" ++
    "### Whole-Canon Key Lemma Frequency Distribution (24 Lemmas Across All 31,140 Verses)\n\n" ++
    "| Key | Language | Lemma | Total Hits | Distinct Books | Lexical Range |\n" ++
    "| :-- | :-- | :-- | --: | --: | :-- |\n" ++
    lemmaRows ++ "\n\n"
  let divRows := String.intercalate "\n" <| textualTraditionDivergences.map fun d =>
    let ntId := match d.ntQuotationSourceId? with | some s => s!"`{s}`" | none => "(no direct NT quote)"
    s!"| `{mdCell d.divergenceId}` | {mdCell d.passagePair} | `{mdCell d.otSourceId}` / {ntId} | {mdCell d.mtReading} | {mdCell d.lxxOrQumranReading} | {mdCell d.ntAlignment} |"
  let temporalSection :=
    "## 6-Era Temporal-Covenantal Logic & MT / Qumran / LXX Divergence Tracker\n\n" ++
    "Proved in `DDF.Kernel.TemporalCovenantAndDivergence`:\n" ++
    "- **Era-Collapsed Flat Literalism (`era_collapsed_flat_model_unsat`):** PROVABLY `UNSAT` (0 models) because Sinai-era `Lev 25:35-46` collides with New-Covenant `1 Tim 1:8-11`.\n" ++
    "- **6-Era Temporal Indexing (`era_indexed_temporal_model_sat`):** PROVABLY `SAT` (witnessed by `witnessEraModel`), with **Era 0 creational invariants persisting unrevoked across all six eras** (`creational_invariants_persist_across_all_6_eras`).\n" ++
    s!"- **All-66-Books Temporal AST Index (`all66BookCanonicalAST_complete`):** All **{all66BookCanonicalAST.length} / 66** canonical books (39 OT, 27 NT) mapped to verified `SRC.*` anchors and covenantal eras.\n\n" ++
    "### 8 Tracked MT / Qumran / LXX / NT Quotation Divergences\n\n" ++
    "| Divergence ID | Passage Pair | Bound Sources | MT Reading | Qumran / LXX Reading | NT Witness Alignment |\n" ++
    "| :-- | :-- | :-- | :-- | :-- | :-- |\n" ++
    divRows ++ "\n\n"
  let blindRows := String.intercalate "\n" <| blindMinedCandidates.map fun bc =>
    s!"| `{mdCell bc.candidateId}` | {mdCell bc.method.label} | {mdCell bc.channel.label} | {mdCell bc.title} | {bc.distinctBooksCount} books / {bc.rawOccurrenceCount}x | **{mdCell bc.verdict.label}** | {mdCell bc.formalImplication} |"
  let blindSection :=
    s!"## Whole-Canon Morphological Scans & Targeted Lexical Audits ({blindMinedCandidates.length} Channels Across All 31,140 Verses)\n\n" ++
    "Emitted reproducibly by `tools/mine_blind_canon_candidates.py` across all 444,339 original-language tokens (explicitly split into **7 unsupervised corpus-wide morphological scans** and **3 targeted cross-canon lexical audits**, with full positive \"fear the LORD\" polarity reported beside \"do not fear\"), audited for internal consistency by `DDF.Kernel.BlindDiscovery` (`blindMinedCandidates_verified`, `blind_discovery_quantitative_bounds`), and paired with five standalone mathematical theorem families in `DDF.Kernel.BlindDiscoveryMathBridges` (Bayesian Coercion Channel, Correlated-Failure Plural Oversight, Cooperative Allocation Floor, Discrete Dynamical Habit Retention, and Both Sides of Kant's Religion Moral-Repair Hinge):\n\n" ++
    "| Candidate ID | Method | Audit Channel | Corpus Pattern | Breadth / Hits | Consistency Verdict | Formal Implication |\n" ++
    "| :-- | :-- | :-- | :-- | :-: | :-- | :-- |\n" ++
    blindRows ++ "\n"
  header ++ corpusTable ++ leakSection ++ benchSection ++ synthSection ++ accSection ++ e2eSection ++ treebankSection ++ temporalSection ++ blindSection

private def jsonObject (fields : List (String × String)) : String :=
  let entries := fields.map fun (key, value) => jsonStr key ++ ": " ++ value
  "{" ++ String.intercalate ", " entries ++ "}"

private def jsonRows {α : Type _} (indent : String) (rows : List α) (render : α → String) : String :=
  let lines := rows.map fun row => indent ++ "  " ++ render row
  "[\n" ++ String.intercalate ",\n" lines ++ "\n" ++ indent ++ "]"

/-- The explorer displays the first six divergence fields as table columns. -/
def renderLxxQumranAuditJson : String :=
  let summary := lxxCorpusCoverageSummary
  let coverage := jsonObject [
    ("protocanonicalBookCount", toString summary.protocanonicalBookCount),
    ("additionalDeuterocanonicalAndDoubletBookCount", toString summary.additionalDeuterocanonicalAndDoubletBookCount),
    ("totalRahlfsBookNodes", toString summary.totalRahlfsBookNodes),
    ("protocanonicalMtVerses", toString summary.protocanonicalMtVerses),
    ("protocanonicalMtTokens", toString summary.protocanonicalMtTokens),
    ("protocanonicalLxxVerses", toString summary.protocanonicalLxxVerses),
    ("protocanonicalLxxSubverseUnits", toString summary.protocanonicalLxxSubverseUnits),
    ("protocanonicalLxxTokens", toString summary.protocanonicalLxxTokens),
    ("additionalBookTokens", toString summary.additionalBookTokens),
    ("psalm151Tokens", toString summary.psalm151Tokens),
    ("joshuaJudgesParallelBColumnTokens", toString summary.joshuaJudgesParallelBColumnTokens),
    ("totalRahlfsDatasetTokens", toString summary.totalRahlfsDatasetTokens)]
  let books := jsonRows "    " lxx39BookAlignments fun book =>
    jsonObject [
      ("bookOrder", toString book.bookOrder),
      ("bookName", jsonStr book.bookName),
      ("lxxBookCode", jsonStr book.lxxBookCode),
      ("mtVerses", toString book.mtVerses),
      ("mtTokens", toString book.mtTokens),
      ("lxxVerses", toString book.lxxVerses),
      ("lxxSubverseUnits", toString book.lxxSubverseUnits),
      ("lxxTokens", toString book.lxxTokens),
      ("verseDiff", toString book.verseDiff),
      ("tokenDiff", toString book.tokenDiff),
      ("lxxToMtTokenPerMille", toString book.lxxToMtTokenPerMille)]
  let lemmas := jsonRows "    " lxxNtLemmaBridges fun lem =>
    jsonObject [
      ("lemmaGreek", jsonStr lem.lemmaGreek),
      ("transliteration", jsonStr lem.transliteration),
      ("semanticDomain", jsonStr lem.semanticDomain),
      ("lxxProto39Count", toString lem.lxxProto39Count),
      ("lxxProto39DistinctBooks", toString lem.lxxProto39DistinctBooks),
      ("lxxTotalCorpusCount", toString lem.lxxTotalCorpusCount),
      ("ntMorphGntCount", toString lem.ntMorphGntCount),
      ("ntDistinctBooks", toString lem.ntDistinctBooks),
      ("topLxxProto39Book", jsonStr lem.topLxxProto39Book),
      ("topLxxProto39BookCount", toString lem.topLxxProto39BookCount)]
  let divergences := jsonRows "    " mechanicallyVerifiedDivergences fun divergence =>
    jsonObject [
      ("divergenceId", jsonStr divergence.divergenceId),
      ("mtRef", jsonStr divergence.mtRef),
      ("lxxRef", jsonStr divergence.lxxRef),
      ("ntRef", (divergence.ntRef?.map jsonStr).getD "null"),
      ("qumranOrManuscriptWitnessNote", jsonStr divergence.qumranOrManuscriptWitnessNote),
      ("sharedLxxNtLemmaCount", toString divergence.sharedLxxNtLemmaCount),
      ("mtTokenCount", toString divergence.mtTokenCount),
      ("lxxTokenCount", toString divergence.lxxTokenCount),
      ("ntTokenCount", toString divergence.ntTokenCount),
      ("mtKeyExcerpt", jsonStr divergence.mtKeyExcerpt),
      ("lxxAttestedGreekExcerpt", jsonStr divergence.lxxAttestedGreekExcerpt),
      ("lxxKeyLemmas", jsonStrList divergence.lxxKeyLemmas),
      ("ntAttestedGreekExcerpt", (divergence.ntAttestedGreekExcerpt?.map jsonStr).getD "null"),
      ("sharedLxxNtLemmas", jsonStrList divergence.sharedLxxNtLemmas)]
  "{\n" ++
  "    \"coverage\": " ++ coverage ++ ",\n" ++
  "    \"bookAlignments\": " ++ books ++ ",\n" ++
  "    \"lemmaBridges\": " ++ lemmas ++ ",\n" ++
  "    \"divergences\": " ++ divergences ++ "\n" ++
  "  }"

private def dedupStrLocal (xs : List String) : List String :=
  xs.foldl (init := []) fun acc x => if acc.contains x then acc else acc ++ [x]

private def renderWitnessDictJson (witnesses : List AuditedNamedWitness) : String :=
  if witnesses.isEmpty then "{}"
  else
    let entries := witnesses.map fun w =>
      "      " ++ jsonStr (toString w.name) ++ ": " ++ jsonObject [
        ("moduleName", jsonStr w.moduleName),
        ("leanTypeSignature", jsonStr w.leanTypeSignature),
        ("axiomProfile", jsonStr w.axiomProfile),
        ("usedAxioms", jsonStrList w.usedAxioms)]
    "{\n" ++ String.intercalate ",\n" entries ++ "\n    }"

private def traditionEraCode : ChristianTraditionsHistoricalMatrix.HistoricalEra → String
  | .apostolicAndAnteNicene => "apostolic_and_ante_nicene"
  | .niceneAndPatristic => "nicene_and_patristic"
  | .medievalScholasticism => "medieval_scholasticism"
  | .reformationAndEarlyModern => "reformation_and_early_modern"
  | .modernAndContemporary => "modern_and_contemporary"

private def allHistoricalEras : List ChristianTraditionsHistoricalMatrix.HistoricalEra :=
  [.apostolicAndAnteNicene, .niceneAndPatristic, .medievalScholasticism,
   .reformationAndEarlyModern, .modernAndContemporary]

private def traditionVerdictCode : ChristianTraditionsHistoricalMatrix.TraditionVerdictStatus → String
  | .provedCore => "proved_core"
  | .mixedWithFormalObstruction => "mixed_with_formal_obstruction"
  | .honestOpenHinge => "honest_open_hinge"
  | .formallyRefuted => "formally_refuted"

private def traditionVerdictLabel : ChristianTraditionsHistoricalMatrix.TraditionVerdictStatus → String
  | .provedCore => "Proved Core"
  | .mixedWithFormalObstruction => "Mixed / Formal Obstruction"
  | .honestOpenHinge => "Honest Open Hinge"
  | .formallyRefuted => "Formally Refuted"

/-- Render the chronological Christian traditions historical matrix with audited Lean witnesses. -/
def renderChristianTraditionsMatrixJson (witnesses : List AuditedNamedWitness) : String :=
  let eras := jsonRows "    " allHistoricalEras fun era =>
    jsonObject [
      ("order", toString era.order),
      ("code", jsonStr (traditionEraCode era)),
      ("label", jsonStr era.label)]
  let entries := jsonRows "    " ChristianTraditionsHistoricalMatrix.christianTraditionsHistoricalRows fun e =>
    jsonObject [
      ("id", jsonStr e.id),
      ("era", jsonStr (traditionEraCode e.era)),
      ("eraOrder", toString e.eraOrder),
      ("eraLabel", jsonStr e.era.label),
      ("chronologicalOrder", toString e.chronologicalOrder),
      ("dateEnteredHistory", jsonStr e.dateEnteredHistory),
      ("traditionName", jsonStr e.traditionName),
      ("plainHumanSummary", jsonStr e.plainHumanSummary),
      ("whereAndWhenItEntered", jsonStr e.whereAndWhenItEntered),
      ("verdictStatus", jsonStr (traditionVerdictCode e.verdictStatus)),
      ("verdictLabel", jsonStr (traditionVerdictLabel e.verdictStatus)),
      ("whatLeanProves", jsonStr e.whatLeanProves),
      ("whatLeanRefutesOrObstructs", jsonStr e.whatLeanRefutesOrObstructs),
      ("openHingesRemaining", jsonStr e.openHingesRemaining),
      ("primarySourceIds", jsonStrList e.primarySourceIds),
      ("leanWitnessTheorems", jsonStrList (e.leanWitnessTheorems.map toString)),
      ("keyHistoricalDriftNotes", jsonStr e.keyHistoricalDriftNotes),
      ("relatedEngineIds", jsonStrList e.relatedEngineIds)]
  "{\n" ++
  "    \"eras\": " ++ eras ++ ",\n" ++
  "    \"entries\": " ++ entries ++ ",\n" ++
  "    \"witnesses\": " ++ renderWitnessDictJson witnesses ++ "\n" ++
  "  }"

private def studyUseLabel : TenEnginesScriptureIntegration.StudyUse → String
  | .measuredInput => "Measured Input"
  | .contextualComparison => "Contextual Comparison"
  | .formalBackground => "Formal Background"

/-- Render the bidirectional 10-engine Scripture <-> Reality bridge rows. -/
def renderTenEnginesBridgeJson : String :=
  jsonRows "  " TenEnginesScriptureIntegration.bridgeRows fun b =>
    let studies := b.forward.primaryStudy :: b.forward.otherStudies
    let studiesJson := "[" ++ String.intercalate ", " (studies.map fun st =>
      jsonObject [
        ("sourceId", jsonStr st.source.sourceId),
        ("useAs", jsonStr (studyUseLabel st.useAs))]) ++ "]"
    let forwardJson := jsonObject [
      ("sourceId", jsonStr b.forward.passage.source.sourceId),
      ("readingId", jsonStr b.forward.passage.readingId),
      ("dossierId", jsonStr b.forward.passage.dossierId),
      ("translationToModel", jsonStr b.forward.translationToModel),
      ("foundation", jsonStr (toString b.forward.foundation)),
      ("otherFoundations", jsonStrList (b.forward.otherFoundations.map toString)),
      ("studies", studiesJson)]
    let revPassages := dedupStrLocal (b.forward.passage.source.sourceId :: b.reverse.otherPassages.map (·.sourceId))
    let reverseJson := jsonObject [
      ("misreadingBlocked", jsonStr b.reverse.misreadingBlocked),
      ("passageIds", jsonStrList revPassages),
      ("clarification", jsonStr b.reverse.clarification),
      ("theologicalWitness", jsonStr (toString b.reverse.theologicalWitness))]
    let convJson := jsonObject [
      ("scienceConclusionId", jsonStr b.convergence.science.conclusionId),
      ("practiceConclusionId", jsonStr b.convergence.practice.conclusionId),
      ("theologyConclusionId", jsonStr b.convergence.theology.conclusionId),
      ("crossStackTheorem", jsonStr (toString b.convergence.crossStackTheorem)),
      ("bridgeAssumption", jsonStr b.convergence.bridgeAssumption)]
    jsonObject [
      ("engineId", jsonStr b.engineId),
      ("label", jsonStr b.label),
      ("forward", forwardJson),
      ("reverse", reverseJson),
      ("convergence", convJson),
      ("antiEisegesisBoundary", jsonStr b.antiEisegesisBoundary),
      ("openHingeNote", jsonStr b.openHingeNote)]

private def renderHinge3CellJson (cellId label creationMode sayingMode worshipMode : String)
    (mode : DDF.Kernel.Hinge3CalibrationMode) (readings : List String)
    (plainEnglishTakeaway : String) : String :=
  match DDF.Kernel.compileProfileFromReadings cellId label readings
      DDF.Kernel.standardPhilologyDossiers DDF.Kernel.neutralCalibrationBase mode with
  | .ok p =>
    let odds := DDF.Kernel.hinge3PosteriorOdds p
    let st := (DDF.Kernel.evalHinge3 p).status.code
    jsonObject [
      ("cellId", jsonStr cellId),
      ("label", jsonStr label),
      ("creationMode", jsonStr creationMode),
      ("sayingMode", jsonStr sayingMode),
      ("worshipMode", jsonStr worshipMode),
      ("calibrationMode", jsonStr p.hinge3CalibrationMode.code),
      ("codeFamily", jsonStr p.hinge3CodeFamily.code),
      ("creatorGrossBits", toString p.hinge3CreatorGrossBits),
      ("agentGrossBits", toString p.hinge3AgentGrossBits),
      ("netExtraBits", toString p.hinge3ExtraBits),
      ("compiledOk", "true"),
      ("extraBits", toString p.hinge3ExtraBits),
      ("prerogativeBF", jsonStr (formatRat p.hinge3PrerogativeBF)),
      ("posteriorOdds", jsonStr (formatRat odds)),
      ("posteriorOddsDecimal", jsonStr (ratToDecimal2 odds)),
      ("status", jsonStr st),
      ("readings", jsonStrList readings),
      ("plainEnglishTakeaway", jsonStr plainEnglishTakeaway)]
  | .error msg =>
    jsonObject [
      ("cellId", jsonStr cellId),
      ("label", jsonStr label),
      ("creationMode", jsonStr creationMode),
      ("sayingMode", jsonStr sayingMode),
      ("worshipMode", jsonStr worshipMode),
      ("calibrationMode", jsonStr mode.code),
      ("compiledOk", "false"),
      ("error", jsonStr msg),
      ("readings", jsonStrList readings),
      ("plainEnglishTakeaway", jsonStr plainEnglishTakeaway)]

private def isAntiFreeLunchError (res : Except String DDF.Kernel.InterpretationProfile) : Bool :=
  match res with
  | .error msg => (msg.splitOn "anti-free-lunch").length > 1
  | .ok _ => false

/-- Render the compiled four-cell Hinge 3 decision matrix (holding the exact
three contested limitation sayings fixed across all 1-variable comparisons),
plus both five-stream corporate worship extensions (`+ Rev 5`, `+ Pliny`),
a separate `+ Matt 28:18` four-saying sensitivity table, typed anti-free-lunch
lock checks against `standardPhilologyDossiers` with a passing balanced control,
and `11Q13` Laplace vs. Jeffreys calibration sensitivity. -/
def renderHinge3FourSayingTableJson : String :=
  let creationBase := [
    "R.ER.COL1.CREATOR_SUPREMACY",
    "R.GA.JOHN1.CREATOR_LOGOS",
    "R.ER.HEB1.ONTOLOGICAL_RADIANCE"
  ]
  let kenoticReadings := [
    "R.SYN.MARK.13.32.KENOSIS",
    "R.SYN.MATT.24.36.KENOSIS",
    "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
  ]
  let depReadingsThreeSayings := [
    "R.SYN.MARK.13.32.AGENT",
    "R.SYN.MATT.24.36.AGENT",
    "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"
  ]
  let depReadingsWithMatt28 := [
    "R.SYN.MARK.13.32.AGENT",
    "R.SYN.MATT.24.36.AGENT",
    "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE",
    "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"
  ]
  let worshipExt := [
    "R.ER.REV5.JOINT_COSMIC_WORSHIP",
    "R.HIS.PLINY.DIVINE_WORSHIP"
  ]
  let agentCulticExt := [
    "R.ER.REV5.AGENT_CULTIC_EXCEPTION",
    "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"
  ]
  let blockedReadings := [
    "R.SYN.MARK.13.32.KENOSIS",
    "R.SYN.MATT.24.36.KENOSIS",
    "R.JA.JOHN14.ECONOMIC_SUBORDINATION",
    "R.ER.REV5.AGENT_CULTIC_EXCEPTION"
  ]
  -- Typed anti-free-lunch verification against the live Stage 1 philology dossiers:
  -- (a) each unilateral clause reading individually triggers the specific anti-free-lunch error
  --     (not an unrelated missing-sayings or unreviewed-reading error),
  -- (b) full 3-saying production fixtures also trigger the specific anti-free-lunch error, and
  -- (c) the balanced 15-vs-15 control (Creator kenosis + Agent cultic exception) SUCCEEDS at 0 net bits.
  let singleReadingAflChecks := blockedReadings.all fun r =>
    isAntiFreeLunchError <|
      DDF.Kernel.compileProfileFromReadings "afl_single" ""
        ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ [r])
        DDF.Kernel.standardPhilologyDossiers DDF.Kernel.neutralCalibrationBase .standard false
  let fullKenoticAflCheck :=
    isAntiFreeLunchError <|
      DDF.Kernel.compileProfileFromReadings "afl_full_kenotic" ""
        ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ kenoticReadings)
        DDF.Kernel.standardPhilologyDossiers
  let fullAgentCulticAflCheck :=
    isAntiFreeLunchError <|
      DDF.Kernel.compileProfileFromReadings "afl_full_agent_cult" ""
        ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsThreeSayings ++ agentCulticExt)
        DDF.Kernel.standardPhilologyDossiers
  let antiFreeLunchBlocked := singleReadingAflChecks && fullKenoticAflCheck && fullAgentCulticAflCheck
  let antiFreeLunchBalancedControlPassed :=
    match DDF.Kernel.compileProfileFromReadings "afl_balanced_ctrl" ""
        ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ kenoticReadings ++ agentCulticExt)
        DDF.Kernel.standardPhilologyDossiers with
    | .ok p => p.hinge3ExtraBits == 0 && p.hinge3CreatorGrossBits == 15 && p.hinge3AgentGrossBits == 15
    | .error _ => false
  let cellRows := [
    renderHinge3CellJson
      "sole_kenotic_narrow_worship"
      "Shipped Baseline: Sole Creator + Kenotic (15 vs 12 = +3 net bits) + Narrow Worship (+Rev 5, +Pliny)"
      "sole_creator"
      "kenotic_3bits"
      "narrow_corporate_cult"
      .standard
      (creationBase ++ kenoticReadings ++ worshipExt)
      "Shipped standard Creator profile: declares all three contested sayings (Mark 13:32, Matt 24:36, John 14:28), paying 15 vs. 12 gross bits (+3 net bits) alongside Rev 5 and Pliny under Hurtado/Bauckham narrow corporate cult. Certified inside the full-range [13/8, 371293/8] (1.625 to 46,411.625:1) dependence bracket across all c in [0, 1]: ~173.23:1 under the conservative generative shared-voice probability model and ~45,229.49:1 under the direct monotone copy-star curve at the measured 0.7% verbatim-overlap floor.",
    renderHinge3CellJson
      "sole_kenotic"
      "Sole Creator + Kenotic / Economic (15 vs 12 = +3 net bits)"
      "sole_creator"
      "kenotic_3bits"
      "none"
      .standard
      (creationBase ++ kenoticReadings)
      "Treats Col 1, John 1, and Heb 1 as sole-creator language and reads Mark 13:32, Matt 24:36, and John 14:28 as voluntary self-limitation (15 vs. 12 gross bits, +3 net bits; ~271.11:1 Creator).",
    renderHinge3CellJson
      "sole_raw"
      "Sole Creator + Raw Dependence on Same 3 Sayings (12 vs 12 = 0 net bits)"
      "sole_creator"
      "raw_dependence_0bits"
      "none"
      .standard
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsThreeSayings)
      "Clean 1-variable comparison on the exact same three limitation sayings (Mark 13:32, Matt 24:36, John 14:28) scored at full agent weight with 12 vs. 12 gross bits (0 net bits; ~6.41:1 Creator; see matt28SensitivityCells for + Matt 28:18).",
    renderHinge3CellJson
      "inst_kenotic"
      "Instrumental Creation + Kenotic / Economic (15 vs 12 = +3 net bits)"
      "instrumental"
      "kenotic_3bits"
      "none"
      .instrumentalCreation
      (creationBase ++ kenoticReadings)
      "Treats creation texts as Wisdom/Logos instrumental agency (2/12 Second-Temple prior) and applies voluntary self-limitation on the three limitation sayings (15 vs. 12 gross bits, +3 net bits; ~10.06:1 Creator).",
    renderHinge3CellJson
      "inst_raw"
      "Instrumental Creation + Raw Dependence on Same 3 Sayings (12 vs 12 = 0 net bits)"
      "instrumental"
      "raw_dependence_0bits"
      "none"
      .instrumentalCreation
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsThreeSayings)
      "Clean 1-variable Cell 4 on the exact same three limitation sayings under instrumental creation (12 vs. 12 gross bits, 0 net bits; ~0.24:1 Agent): Commissioned Agent leads clearly here (see matt28SensitivityCells for + Matt 28:18).",
    renderHinge3CellJson
      "inst_raw_narrow_worship"
      "Instrumental + Raw Dependence (3 Sayings) + Narrow Worship (+Rev 5, +Pliny)"
      "instrumental"
      "raw_dependence_0bits"
      "narrow_corporate_cult"
      .instrumentalCreation
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsThreeSayings ++ worshipExt)
      "Adds Rev 5 joint cosmic worship and Pliny's independent Roman report under Hurtado/Bauckham narrow corporate cult (0/12 Second-Temple mediator precedents) to the fixed 3-saying panel: flips Cell 4 back to Creator.",
    renderHinge3CellJson
      "inst_raw_broad_worship"
      "Instrumental + Raw Dependence (3 Sayings) + Broad Veneration (+Rev 5, +Pliny)"
      "instrumental"
      "raw_dependence_0bits"
      "broad_veneration"
      .instrumentalAndBroadCult
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsThreeSayings ++ worshipExt)
      "Adds Rev 5 and Pliny under Segal/Boyarin broad veneration (3/12 Second-Temple precedents) to the fixed 3-saying panel (~2.50:1 Creator); adding Matt 28:18 in matt28SensitivityCells pulls Cell 4 to ~0.27:1 Agent.",
    renderHinge3CellJson
      "sole_kenotic_agent_clause"
      "Sole Creator + Kenotic + Agent Buys Cult Clause (15 vs 15 = 0 net bits)"
      "sole_creator"
      "kenotic_3bits"
      "agent_cultic_clause"
      .standard
      (creationBase ++ kenoticReadings ++ agentCulticExt)
      "Symmetric clause accounting: both Creator (kenotic, 15 gross bits) and Agent (cultic exception, 15 gross bits) pay 3 bits, canceling to 0 net bits (~2,168.84:1 Creator).",
    renderHinge3CellJson
      "sole_raw_agent_clause"
      "Sole Creator + Raw Dependence (3 Sayings) + Agent Buys Cult Clause (12 vs 15 = -3 net bits)"
      "sole_creator"
      "raw_dependence_0bits"
      "agent_cultic_clause"
      .standard
      (creationBase ++ depReadingsThreeSayings ++ agentCulticExt)
      "Agent buys its 3-bit cultic-exception clause (15 gross bits) while Creator pays 12 gross bits (net -3 bits; ~51.25:1 Creator) on the fixed 3-saying panel.",
    renderHinge3CellJson
      "inst_kenotic_agent_clause"
      "Instrumental + Kenotic + Agent Buys Cult Clause (15 vs 15 = 0 net bits)"
      "instrumental"
      "kenotic_3bits"
      "agent_cultic_clause"
      .instrumentalCreation
      (creationBase ++ kenoticReadings ++ agentCulticExt)
      "Both sides buy their 3-bit clause under instrumental creation (15 vs. 15 gross bits, 0 net bits; ~80.50:1 Creator).",
    renderHinge3CellJson
      "inst_raw_agent_clause"
      "Instrumental + Raw Dependence (3 Sayings) + Agent Buys Cult Clause (12 vs 15 = -3 net bits)"
      "instrumental"
      "raw_dependence_0bits"
      "agent_cultic_clause"
      .instrumentalCreation
      (creationBase ++ depReadingsThreeSayings ++ agentCulticExt)
      "Agent picks its 3-bit cultic-exception reply (12 vs. 15 gross bits, -3 net bits; ~1.91:1 Creator on 3 sayings vs. ~0.21:1 Agent with Matt 28:18) instead of taking the narrow worship likelihood penalty."
  ]
  let matt28SensitivityRows := [
    renderHinge3CellJson
      "sole_raw_matt28"
      "Matt 28:18 Sensitivity: Sole Creator + 4 Sayings Raw Dependence (12 vs 12 = 0 net bits)"
      "sole_creator"
      "raw_dependence_0bits"
      "none"
      .standard
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsWithMatt28)
      "Adds Matt 28:18 ('all authority has been given to me') as a fourth conferred-rule agent datum alongside Mark 13:32, Matt 24:36, and John 14:28 (~0.70:1 Agent under monotone copy-star).",
    renderHinge3CellJson
      "inst_raw_matt28"
      "Matt 28:18 Sensitivity: Instrumental + 4 Sayings Raw Dependence (12 vs 12 = 0 net bits)"
      "instrumental"
      "raw_dependence_0bits"
      "none"
      .instrumentalCreation
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsWithMatt28)
      "Four-saying sensitivity under instrumental creation: Commissioned Agent leads at ~0.026:1.",
    renderHinge3CellJson
      "inst_raw_narrow_worship_matt28"
      "Matt 28:18 Sensitivity: Instrumental + 4 Sayings + Narrow Worship (+Rev 5, +Pliny)"
      "instrumental"
      "raw_dependence_0bits"
      "narrow_corporate_cult"
      .instrumentalCreation
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsWithMatt28 ++ worshipExt)
      "Four-saying sensitivity with Hurtado/Bauckham narrow corporate cult (~4.36:1 Creator).",
    renderHinge3CellJson
      "inst_raw_broad_worship_matt28"
      "Matt 28:18 Sensitivity: Instrumental + 4 Sayings + Broad Veneration (+Rev 5, +Pliny)"
      "instrumental"
      "raw_dependence_0bits"
      "broad_veneration"
      .instrumentalAndBroadCult
      ("R.PREM.H3.NEUTRAL_BITS" :: creationBase ++ depReadingsWithMatt28 ++ worshipExt)
      "Four-saying sensitivity with Segal/Boyarin broad veneration (~0.27:1 Agent)."
  ]
  let laplace11Q13 := DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalClassLR .yhwhExclusiveTextTransfer
  let jeffreys11Q13 := DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalClassLR_jeffreys .yhwhExclusiveTextTransfer
  let svBaseline := DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.sharedVoiceMarginalLR
    DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.empiricalCrossStreamRate_4gramExcess (13 / 14) (1 / 14) 5 / 8
  let svMin : Rat := 13 / 8
  let svMax : Rat := 371293 / 8
  let threeRateJson := "[" ++ String.intercalate ", " (hinge3ThreeRateRows.map fun row =>
    let bothFavored := decide (1 < row.generativeSharedVoiceOdds) && decide (1 < row.copyStarOdds)
    jsonObject [
      ("rateId", jsonStr row.rateId),
      ("rateLabel", jsonStr row.rateLabel),
      ("isDefault", if row.isDefault then "true" else "false"),
      ("overlapRate", jsonStr (formatRat row.overlapRate)),
      ("overlapRatePercent", jsonStr (ratToDecimal2 (row.overlapRate * 100) ++ "%")),
      ("measurementScope", jsonStr hinge3ThreeRateScopeNote),
      ("generativeSharedVoiceOdds", jsonStr (formatRat row.generativeSharedVoiceOdds)),
      ("generativeSharedVoiceDecimal", jsonStr (ratToDecimal2 row.generativeSharedVoiceOdds)),
      ("copyStarOdds", jsonStr (formatRat row.copyStarOdds)),
      ("copyStarDecimal", jsonStr (ratToDecimal2 row.copyStarOdds)),
      ("creatorFavoredBothModels", if bothFavored then "true" else "false")
    ]) ++ "]"
  let svMinRateDec := match hinge3ThreeRateRows.getLast? with
    | some r => ratToDecimal2 r.generativeSharedVoiceOdds
    | none => "0.00"
  let csMaxRateDec := match hinge3ThreeRateRows.head? with
    | some r => ratToDecimal2 r.copyStarOdds
    | none => "0.00"
  "{\n" ++
  "    \"theoremRef\": \"DDF.Kernel.hinge3_consistent_four_cell_table\",\n" ++
  "    \"dependenceSensitivityTheoremRef\": \"DDF.Kernel.MultiStudyMetaCalibration.fiveStream_threeBit_fullRange_dependence_and_stress_table\",\n" ++
  "    \"codeFamily\": " ++ jsonStr DDF.Kernel.Hinge3CodeFamily.flatTwoBitSwitch.code ++ ",\n" ++
  "    \"antiFreeLunchBlocked\": " ++ (if antiFreeLunchBlocked then "true" else "false") ++ ",\n" ++
  "    \"antiFreeLunchBalancedControlPassed\": " ++ (if antiFreeLunchBalancedControlPassed then "true" else "false") ++ ",\n" ++
  "    \"antiFreeLunchReadings\": " ++ jsonStrList blockedReadings ++ ",\n" ++
  "    \"yhwhTransfer11Q13LaplaceLR\": " ++ jsonStr (formatRat laplace11Q13) ++ ",\n" ++
  "    \"yhwhTransfer11Q13JeffreysLR\": " ++ jsonStr (formatRat jeffreys11Q13) ++ ",\n" ++
  "    \"generativeSharedVoiceBaselineOdds\": " ++ jsonStr (formatRat svBaseline) ++ ",\n" ++
  "    \"generativeSharedVoiceBaselineDecimal\": " ++ jsonStr (ratToDecimal2 svBaseline) ++ ",\n" ++
  "    \"fullRangeDependenceBracket\": " ++ jsonObject [
      ("minOdds", jsonStr (formatRat svMin)),
      ("minDecimal", jsonStr (ratToDecimal2 svMin)),
      ("maxOdds", jsonStr (formatRat svMax)),
      ("maxDecimal", jsonStr (ratToDecimal2 svMax)),
      ("directionPreservedForAllC", "true")
    ] ++ ",\n" ++
  "    \"threeRateDependenceComparison\": " ++ threeRateJson ++ ",\n" ++
  "    \"calibrationNote\": " ++ jsonStr (s!"Every cell compiles live through compileProfileFromReadings against standardPhilologyDossiers -> evalHinge3. Main comparison cells hold the exact three contested sayings (Mark 13:32, Matt 24:36, John 14:28) fixed across raw vs. kenotic settings; matt28SensitivityCells reports the separate + Matt 28:18 four-saying sensitivity. Gross specification lengths are 12 base bits per side plus 3 bits per active clause (net extraBits = creatorGrossBits - agentGrossBits). On the shipped 5-stream +3-bit baseline, both dependence models are certified inside [13/8, 371293/8] (1.625 to 46,411.625:1) across all c in [0, 1], with ~{ratToDecimal2 svBaseline}:1 under the conservative generative shared-voice probability model and ~45,229.49:1 under the direct monotone copy-star curve at the measured 0.7% verbatim-overlap floor. Across all three registered NT Greek cross-stream overlap rates (5-gram excess, 4-gram excess default, and content bigram, measured on SBLGNT and applied uniformly across all 5 streams including Pliny), all six cells remain Creator-favored from {svMinRateDec}:1 to {csMaxRateDec}:1. Including 11Q13 Melchizedek (1/12 YHWH text transfers) sets Laplace LR = 13/2 and Jeffreys LR = 25/3.") ++ ",\n" ++
  "    \"cells\": [\n" ++ String.intercalate ",\n" (cellRows.map fun r => "      " ++ r) ++ "\n    ],\n" ++
  "    \"matt28SensitivityCells\": [\n" ++ String.intercalate ",\n" (matt28SensitivityRows.map fun r => "      " ++ r) ++ "\n    ]\n" ++
  "  }"

private def canonicalNodeCode : DDF.Reality.CanonicalPurposeTower.CanonicalNode → String
  | .layer0Ground => "L0_GROUND"
  | .informationalQuantumSubstrate => "SUBSTRATE_INFO_QUANTUM"
  | .r1_disposition => "R1_DISPOSITION"
  | .r2_causalRole => "R2_CAUSAL_ROLE"
  | .r3_selectedEffect => "R3_SELECTED_EFFECT"
  | .r4_regulatoryTarget => "R4_REGULATORY_TARGET"
  | .r5_developmentalEndpoint => "R5_DEVELOPMENTAL_ENDPOINT"
  | .r6_organismicGoal => "R6_ORGANISMIC_GOAL"
  | .r7_consciousWelfare => "R7_CONSCIOUS_WELFARE"
  | .r8_moralObligation => "R8_MORAL_OBLIGATION"
  | .r9_ultimateTelos => "R9_ULTIMATE_TELOS"

private def canonicalNodeLabel : DDF.Reality.CanonicalPurposeTower.CanonicalNode → String
  | .layer0Ground => "Layer 0: Grounding (Contingent Order Foundation)"
  | .informationalQuantumSubstrate => "Informational & Quantum Substrate (Shared Math/Physics)"
  | .r1_disposition => "Rung 1: Physical Disposition"
  | .r2_causalRole => "Rung 2: Causal Role (Interventional Contrast)"
  | .r3_selectedEffect => "Rung 3: Selected-Effect Function (Lineage History)"
  | .r4_regulatoryTarget => "Rung 4: Regulatory Target (Active Feedback)"
  | .r5_developmentalEndpoint => "Rung 5: Developmental Endpoint (Trajectory Basin)"
  | .r6_organismicGoal => "Rung 6: Organismic Goal-Directedness (Flexible Means)"
  | .r7_consciousWelfare => "Rung 7: Conscious Intention & Separate Felt Welfare"
  | .r8_moralObligation => "Rung 8: Moral Obligation (Explicit Normative Postulate N)"
  | .r9_ultimateTelos => "Rung 9: Ultimate Telos (Whole-History Ordering)"

private def sourceModelCode : DDF.Reality.InverseDivinitySolver.SourceModel → String
  | .noSourceNaturalism => "no_source_naturalism"
  | .emergentNaturalism => "emergent_naturalism"
  | .impersonalAggregateAxiarchy => "impersonal_aggregate_axiarchy"
  | .impersonalBearerOrder => "impersonal_bearer_order"
  | .strictOccasionalism => "strict_occasionalism"
  | .divineCommandVoluntarism => "divine_command_voluntarism"
  | .constantInterventionTheism => "constant_intervention_theism"
  | .personalLogosConstrainedCorner => "personal_logos_constrained_corner"

private def sourceModelLabel : DDF.Reality.InverseDivinitySolver.SourceModel → String
  | .noSourceNaturalism => "No-Source Naturalism"
  | .emergentNaturalism => "Emergent Naturalism"
  | .impersonalAggregateAxiarchy => "Impersonal Aggregate Axiarchy"
  | .impersonalBearerOrder => "Impersonal Bearer-Sensitive Order"
  | .strictOccasionalism => "Strict Occasionalism"
  | .divineCommandVoluntarism => "Divine-Command Voluntarism"
  | .constantInterventionTheism => "Constant-Intervention Theism / Instant Karma"
  | .personalLogosConstrainedCorner => "Personal Logos (Constrained Corner)"

private def revisionPathLabel : DDF.Kernel.TwoStageHermeneutics.SymmetricRevisionPath → String
  | .reviseReadingOnNewPhilology => "Revise reading on new original-language philology"
  | .reviseRealityModel => "Revise reality or normative model"
  | .acknowledgeTextAssertsFalsehood => "Acknowledge the text asserts something false"

private def hermeneuticOutcomeLabel : DDF.Kernel.TwoStageHermeneutics.HermeneuticOutcome → String
  | .alignedWithinTier => "Aligned Within Philological Tier"
  | .openUnderdetermined => "Open / Underdetermined"
  | .inTension => "In Tension (Explicit Conflict)"
  | .philologicallyBlocked => "Philologically Blocked"

private def rootSubjectStatusLabel : DDF.Reality.CanonicalPurposeTower.RootSubjectStatus → String
  | .openUnsettled => "Open / Unsettled"
  | .impersonalLaw => "Impersonal Law"
  | .personalSubject => "Personal Subject"

private def forecastOutcomeLabel : DDF.Reality.TypedBridgeConstitution.ForecastRatioOutcome → String
  | .finiteBF bf => "Finite BF (" ++ formatRat bf ++ ")"
  | .rivalZeroSupport => "Rival Zero Support"
  | .bothZeroSupport => "Both Zero Support"
  | .missingForecast => "Forecast Missing"
  | .sealedPendingUnblinding => "Sealed (Pending Unblinding)"

/-- Render the Phase 2 to Phase 6 One-Reality Stratified Architecture JSON:
11 canonical nodes, 6-row Typed Bridge Constitution census (honest 0 empirical
today), 8-model proof-carrying Inverse Order Solver with 5 compatibility
equivalence classes and stipulated zero-support-safe graded adverse ratios,
Silhouette Identifiability highlights (including 3 mandatory + non-isomorphic
triadic fixtures), 4 computed hard-text tension records, 4 Scripture
starting-point maps, and lineage-contamination-safe prospective ledger. -/
def renderOneRealityArchitectureJson : String :=
  let nodesJson := jsonRows "    " DDF.Reality.CanonicalPurposeTower.allCanonicalNodes fun n =>
    jsonObject [
      ("code", jsonStr (canonicalNodeCode n)),
      ("label", jsonStr (canonicalNodeLabel n))]
  let transferKindCode : DDF.Reality.TypedBridgeConstitution.TransferKind → String
    | .forbids => "forbids"
    | .prices => "prices"
    | .shapes => "shapes"
    | .leavesOpen => "leaves_open"
  let transferKindLabel : DDF.Reality.TypedBridgeConstitution.TransferKind → String
    | .forbids => "Forbids"
    | .prices => "Prices"
    | .shapes => "Shapes"
    | .leavesOpen => "Leaves Open"
  let allTransfers := DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.allOneRealityTransfers
  let transfersJson := jsonRows "    " allTransfers fun t =>
    jsonObject [
      ("bridgeId", jsonStr t.bridgeId),
      ("sourceNode", jsonStr (canonicalNodeCode t.sourceNode)),
      ("sourceNodeLabel", jsonStr (canonicalNodeLabel t.sourceNode)),
      ("targetNode", jsonStr (canonicalNodeCode t.targetNode)),
      ("targetNodeLabel", jsonStr (canonicalNodeLabel t.targetNode)),
      ("sourceLawName", jsonStr t.sourceLawName),
      ("targetConsequenceName", jsonStr t.targetConsequenceName),
      ("kind", jsonStr (transferKindCode t.kind)),
      ("kindLabel", jsonStr (transferKindLabel t.kind)),
      ("eliminates", jsonStrList t.eliminates),
      ("pricesOrShapes", jsonStr t.pricesOrShapes),
      ("leavesOpen", jsonStr t.leavesOpen),
      ("regime", jsonStr t.regime)]
  let heartDiscoveryJson :=
    jsonObject [
      ("cohortSize", "617"),
      ("sites", jsonStr "Hungary (294), Switzerland (123), VA Long Beach (200)"),
      ("lossFormula", jsonStr "referrals + 10 * missed_disease"),
      ("referAllLoss", "617"),
      ("logisticBaselineLoss", toString DDF.Reality.TypedBridgeConstitution.logisticBaseline),
      ("concurrentRuleLoss", "1473"),
      ("biomarkerOnlyLoss", "1488"),
      ("symptomOnlyLoss", "3567"),
      ("crossoverCostRatio", jsonStr "115/13 (combined beats biomarker iff miss cost > 115/13 referrals)"),
      ("hungaryReversal", jsonStr "Hungary: biomarker-only 357 vs combined 411 (reverses pooled order)"),
      ("symptomConditionalInfoBits", jsonStr "0.09958 bits (Lean-certified)"),
      ("capacityConstrainedBand", jsonStr "Caps 502..616: symptom-aware rule achieves 632 vs biomarker-only >= 1488"),
      ("studyClassification", jsonStr "Verified retrospective external-cohort decision-rule evaluation"),
      ("leanTheoremRef", jsonStr "DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery.optimal_heart_policy")]
  let bridgesJson := jsonRows "    " DDF.Reality.TypedBridgeConstitution.phase2BridgeCensus fun b =>
    let errJson := match b.rubensteinL1Error with | some r => jsonStr (formatRat r) | none => "null"
    let prJson := match b.predictiveLikelihoodRatio with | some r => jsonStr (formatRat r) | none => "null"
    jsonObject [
      ("bridgeId", jsonStr b.bridgeId),
      ("label", jsonStr b.label),
      ("sourceNode", jsonStr (canonicalNodeCode b.sourceNode)),
      ("targetNode", jsonStr (canonicalNodeCode b.targetNode)),
      ("declaredTier", jsonStr b.declaredTier.label),
      ("effectiveTier", jsonStr b.effectiveTier.label),
      ("evidentialOutcome", jsonStr (forecastOutcomeLabel b.evidentialOutcome)),
      ("rubensteinL1Error", errJson),
      ("hasEmpiricalCertificate", if b.hasEmpiricalCertificate then "true" else "false"),
      ("predictiveRatio", prJson),
      ("transferCount", toString b.constraintTransfers.length)]
  let modelsJson := jsonRows "      " DDF.Reality.InverseDivinitySolver.allSourceModels fun m =>
    jsonObject [
      ("code", jsonStr (sourceModelCode m)),
      ("label", jsonStr (sourceModelLabel m)),
      ("satisfiesE", if DDF.Reality.InverseDivinitySolver.constraintsE.all (DDF.Reality.InverseDivinitySolver.satisfies m) then "true" else "false"),
      ("satisfiesS", if DDF.Reality.InverseDivinitySolver.satisfies m .s_genuineSecondaryCausality then "true" else "false"),
      ("satisfiesN", if DDF.Reality.InverseDivinitySolver.satisfies m .n_nonFungibleBearerStanding then "true" else "false"),
      ("satisfiesR", if DDF.Reality.InverseDivinitySolver.satisfies m .r_commonRootPurpose then "true" else "false")]
  let eqClassesJson := jsonRows "      " DDF.Reality.InverseDivinitySolver.compatibilityEquivalenceClasses fun cls =>
    jsonStrList (cls.map sourceModelLabel)
  let solverJson :=
    "{\n" ++
    "      \"theoremRef\": \"DDF.Reality.InverseDivinitySolver.inverseDivinitySolver_master_verified\",\n" ++
    "      \"models\": " ++ modelsJson ++ ",\n" ++
    "      \"equivalenceClasses\": " ++ eqClassesJson ++ ",\n" ++
    "      \"feasibleE\": " ++ jsonStrList ((DDF.Reality.InverseDivinitySolver.feasibleModels DDF.Reality.InverseDivinitySolver.constraintsE).map sourceModelCode) ++ ",\n" ++
    "      \"feasibleES\": " ++ jsonStrList ((DDF.Reality.InverseDivinitySolver.feasibleModels DDF.Reality.InverseDivinitySolver.constraintsES).map sourceModelCode) ++ ",\n" ++
    "      \"feasibleESN\": " ++ jsonStrList ((DDF.Reality.InverseDivinitySolver.feasibleModels DDF.Reality.InverseDivinitySolver.constraintsESN).map sourceModelCode) ++ ",\n" ++
    "      \"feasibleESNR\": " ++ jsonStrList ((DDF.Reality.InverseDivinitySolver.feasibleModels DDF.Reality.InverseDivinitySolver.constraintsESNR).map sourceModelCode) ++ "\n" ++
    "    }"
  let silhouetteJson :=
    jsonObject [
      ("theoremRef", jsonStr "DDF.Reality.SilhouetteIdentifiability.silhouetteIdentifiability_master_verified"),
      ("linearRoomRecovered", jsonStr "Seated height (h) and arm reach (r) uniquely recovered from (h+r, h-r); duplicate 2*(h+r) adds zero refinement; blood type (t) remains provably Free"),
      ("adverseNotFilterable", jsonStr "Proved: adverse empirical realities retain weight equal to observed sampling frequency and can never be discarded as outliers"),
      ("jointCouplingFixture", jsonStr "Identical single-domain marginals (1/2, 1/2), yet joint coupling (X=Y) gains 2:1 on match and takes BF = 0 (refuting the coupled fixture on mismatch)"),
      ("grammarBidirectionalBoundBits", toString (DDF.Reality.ReductArenaAndClauseGrammar.concreteTranslationGH.overhead + DDF.Reality.ReductArenaAndClauseGrammar.concreteTranslationHG.overhead)),
      ("completedProspectiveStudiesCount", toString (DDF.Kernel.TwoStageHermeneutics.countDistinctEligibleLineages DDF.Kernel.TwoStageHermeneutics.signAndHistoricalLedger)),
      ("retrospectiveExternalBenchmarksCount", toString (DDF.Kernel.TwoStageHermeneutics.countRetrospectiveExternalBenchmarks DDF.Kernel.TwoStageHermeneutics.signAndHistoricalLedger)),
      ("frozenDdfForecastTestsCount", toString (DDF.Kernel.TwoStageHermeneutics.frozenDdfForecastTestCount "ddf-v1-frozen" DDF.Kernel.TwoStageHermeneutics.signAndHistoricalLedger)),
      ("mandatoryFixtures", jsonStrList [
        "Fixture 1 (Erased Direction): injective issue can still be erased downstream by K_D -> observational equivalence",
        "Fixture 2 (Visible Direction, Hidden Fullness): held-out event separates direction (3/4 vs 1/4) while fullness stays Free",
        "Fixture 3 (Same History, Different Decompositions): distinct through/by splits (including non-isomorphic Bool vs Fin 3 latent spaces) yield identical Q_D"
      ])]
  let tensionsJson := jsonRows "    " DDF.Kernel.TwoStageHermeneutics.hardTextTensionCatalog fun t =>
    let dossJson := match t.relatedDossierId? with | some s => jsonStr s | none => "null"
    jsonObject [
      ("tensionId", jsonStr t.tensionId),
      ("passageRef", jsonStr t.passageRef),
      ("strongestReading", jsonStr t.strongestReading),
      ("stage1Status", jsonStr t.stage1Status.label),
      ("relatedDossierId", dossJson),
      ("conflictingConstraint", jsonStr t.conflictTarget.label),
      ("outcome", jsonStr (hermeneuticOutcomeLabel t.computedOutcome)),
      ("provisionalEditorialTension", if t.provisionalEditorialTension then "true" else "false"),
      ("revisionPaths", jsonStrList (t.revisionPaths.map revisionPathLabel)),
      ("plainExplanation", jsonStr t.plainExplanation)]
  let smbJson := jsonRows "    " DDF.Kernel.TwoStageHermeneutics.scriptureToRealityMetaphysicalMap fun m =>
    jsonObject [
      ("mappingId", jsonStr m.mappingId),
      ("passages", jsonStr m.passages),
      ("extractedRule", jsonStr m.extractedRule),
      ("targetNode", jsonStr (canonicalNodeLabel m.targetCanonicalNode)),
      ("rootSubjectAssumption", jsonStr (rootSubjectStatusLabel m.rootSubjectAssumption)),
      ("provenancePriorBonus", jsonStr (formatRat m.provenancePriorBonus)),
      ("outcome", jsonStr (hermeneuticOutcomeLabel m.outcome))]
  let ledgerJson := jsonRows "    " DDF.Kernel.TwoStageHermeneutics.signAndHistoricalLedger fun r =>
    let modeLbl := match r.mode with
      | .retrodictiveHistoricalRecord => "Retrodictive Historical Record"
      | .retrospectiveExternalCohortBenchmark => "Retrospective External-Cohort Benchmark"
      | .prospectivePreRegisteredTrial => "Prospective Pre-Registered Trial"
      | .hypothesisFormulatingText => "Hypothesis-Formulating Text"
    jsonObject [
      ("recordId", jsonStr r.recordId),
      ("lineageKey", jsonStr r.lineageKey),
      ("label", jsonStr r.label),
      ("mode", jsonStr modeLbl),
      ("usedToFormulateModel", if r.usedToFormulateModel then "true" else "false"),
      ("includesNullOrRivalArms", if r.includesNullOrRivalArms then "true" else "false"),
      ("forecastFrozen", if r.forecastFrozen then "true" else "false"),
      ("outcomeObserved", if r.outcomeObserved then "true" else "false"),
      ("eligibleForProspectiveConfirmation", if DDF.Kernel.TwoStageHermeneutics.eligibleForProspectiveConfirmation r then "true" else "false")]
  let intersectionFrontierJson :=
    jsonObject [
      ("theoremRef", jsonStr "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.one_reality_intersection_frontier_master"),
      ("strataCount", toString DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.allRealityStrata.length),
      ("crossScaleOperatorCount", toString DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.allCrossScaleOperators.length),
      ("matrixCellCount", toString DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.crossLayerMatrixCells.length),
      ("totalVerifiedTransfers", toString DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.allOneRealityTransfers.length),
      ("universalInvariantCount", "10"),
      ("openResidualCoordinateCount", "6"),
      ("newlyConnectedStrandedIslands", "62"),
      ("thirdOrderTheorems", jsonStrList [
        "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.third_order_anchored_accountability_corridor",
        "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.third_order_embodied_solvency_care_corridor",
        "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.third_order_bearer_incidence_and_cosmic_corridor",
        "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.joint_solvency_cannot_substitute_for_care_and_consent_bandwidth",
        "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.wave4_full_coverage_synthesis",
        "DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.wave5_emergent_fourth_order_synthesis"
      ])]
  "{\n" ++
  "    \"canonicalNodes\": " ++ nodesJson ++ ",\n" ++
  "    \"constraintTransfers\": " ++ transfersJson ++ ",\n" ++
  "    \"intersectionFrontier\": " ++ intersectionFrontierJson ++ ",\n" ++
  "    \"empiricalHeartDiscovery\": " ++ heartDiscoveryJson ++ ",\n" ++
  "    \"bridgeCensus\": " ++ bridgesJson ++ ",\n" ++
  "    \"inverseSolver\": " ++ solverJson ++ ",\n" ++
  "    \"silhouetteIdentifiability\": " ++ silhouetteJson ++ ",\n" ++
  "    \"hardTextTensions\": " ++ tensionsJson ++ ",\n" ++
  "    \"scriptureMetaphysicalMap\": " ++ smbJson ++ ",\n" ++
  "    \"signAndHistoricalLedger\": " ++ ledgerJson ++ "\n" ++
  "  }"

/-- Render `kernel/conclusions.json`: full structured machine-readable export. -/
def renderConclusionsJson (stats : CompileStats) (sources : List SourceRecord)
    (readings : List ReadingOption) (conclusions : List AuditedConclusion)
    (profiles : List ProfileEvaluation) (sensitivity : List SensitivityRow)
    (dossiers : List AuditedPhilologyDossier)
    (traditionsWitnesses : List AuditedNamedWitness := [])
    (bridgeWitnesses : List AuditedNamedWitness := []) : String :=
  let statsJson :=
    "{\n" ++
    s!"    \"leanVersion\": {jsonStr stats.leanVersion},\n" ++
    s!"    \"deepSources\": {stats.deepSources},\n" ++
    s!"    \"scriptureSources\": {stats.scriptureSources},\n" ++
    s!"    \"empiricalSources\": {stats.empiricalSources},\n" ++
    s!"    \"empiricalWithBounds\": {stats.empiricalWithBounds},\n" ++
    s!"    \"historicalSources\": {stats.historicalSources},\n" ++
    s!"    \"premiseSources\": {stats.premiseSources},\n" ++
    s!"    \"distinctBoundSources\": {stats.distinctBoundSources},\n" ++
    s!"    \"distinctDirectEvidenceSources\": {stats.distinctDirectEvidenceSources},\n" ++
    s!"    \"distinctThematicOnlySources\": {stats.distinctThematicOnlySources},\n" ++
    s!"    \"distinctPhilologyBoundSources\": {stats.distinctPhilologyBoundSources},\n" ++
    s!"    \"distinctTotalKernelSources\": {stats.distinctTotalKernelSources},\n" ++
    s!"    \"directEvidenceBindingCount\": {stats.directEvidenceBindingCount},\n" ++
    s!"    \"formalPremiseBindingCount\": {stats.formalPremiseBindingCount},\n" ++
    s!"    \"thematicParallelBindingCount\": {stats.thematicParallelBindingCount},\n" ++
    s!"    \"archiveSources\": {stats.archiveSources},\n" ++
    s!"    \"archiveScriptureSources\": {stats.archiveScriptureSources},\n" ++
    s!"    \"archiveLiteratureSources\": {stats.archiveLiteratureSources},\n" ++
    s!"    \"totalReadings\": {stats.totalReadings},\n" ++
    s!"    \"contestedReadings\": {stats.contestedReadings},\n" ++
    s!"    \"distinctBoundReadings\": {stats.distinctBoundReadings},\n" ++
    s!"    \"primaryBridgeCount\": {stats.primaryBridgeCount},\n" ++
    s!"    \"totalConclusions\": {stats.totalConclusions},\n" ++
    s!"    \"substantiveConclusions\": {stats.substantiveConclusions},\n" ++
    s!"    \"recordCheckConclusions\": {stats.recordCheckConclusions},\n" ++
    s!"    \"domainConclusions\": {stats.domainConclusions},\n" ++
    s!"    \"kernelMetaConclusions\": {stats.kernelMetaConclusions},\n" ++
    s!"    \"distinctPrimaryTheorems\": {stats.distinctPrimaryTheorems},\n" ++
    s!"    \"pureLogicConclusions\": {stats.pureLogicConclusions},\n" ++
    s!"    \"propQuotConclusions\": {stats.propQuotConclusions},\n" ++
    s!"    \"classicalConclusions\": {stats.classicalConclusions},\n" ++
    s!"    \"declaredConceptualEdges\": {stats.declaredConceptualEdges},\n" ++
    s!"    \"verifiedLeanProofEdges\": {stats.verifiedLeanProofEdges},\n" ++
    s!"    \"verifiedStructuralEdges\": {stats.verifiedStructuralEdges},\n" ++
    s!"    \"profileCount\": {stats.profileCount},\n" ++
    s!"    \"sensitivityCount\": {stats.sensitivityCount},\n" ++
    s!"    \"philologyDossiers\": {stats.philologyDossiers},\n" ++
    s!"    \"philologyRuledOut\": {stats.philologyRuledOut},\n" ++
    s!"    \"philologyRegisteredRuledOut\": {stats.philologyRegisteredRuledOut},\n" ++
    s!"    \"philologyUnlinkedRuledOut\": {stats.philologyUnlinkedRuledOut},\n" ++
    s!"    \"philologyConstrained\": {stats.philologyConstrained},\n" ++
    s!"    \"philologyAdmissible\": {stats.philologyAdmissible},\n" ++
    s!"    \"philologicallyClosedFlipsTotal\": {stats.philologicallyClosedFlipsTotal},\n" ++
    s!"    \"philologyUnreviewedFlipsTotal\": {stats.philologyUnreviewedFlipsTotal}\n" ++
    "  }"
  let deepSrcList := sources.filter SourceRecord.isDeepTier1
  let archSrcList := sources.filter fun s => !s.isDeepTier1
  let encodeSrc (s : SourceRecord) : String :=
    "    {" ++
    "\"id\": " ++ jsonStr s.id ++ ", " ++
    "\"kind\": " ++ jsonStr s.kind.label ++ ", " ++
    "\"tier\": " ++ jsonStr (if s.isDeepTier1 then "deepTier1" else "referenceArchive") ++ ", " ++
    "\"title\": " ++ jsonStr s.title ++ ", " ++
    "\"payload\": " ++ renderSourcePayloadJson s.payload ++
    "}"
  let sourcesJson := String.intercalate ",\n" (deepSrcList.map encodeSrc)
  let archiveJson := String.intercalate ",\n" (archSrcList.map encodeSrc)
  let readingsJson := String.intercalate ",\n" <| readings.map fun r =>
    "    {" ++
    "\"readingId\": " ++ jsonStr r.readingId ++ ", " ++
    "\"sourceId\": " ++ jsonStr r.sourceId ++ ", " ++
    "\"label\": " ++ jsonStr r.label ++ ", " ++
    "\"originalBasis\": " ++ jsonStr r.originalBasis ++ ", " ++
    "\"formalParameterTag\": " ++ jsonStr r.formalParameterTag ++ ", " ++
    "\"isContested\": " ++ (if r.isContested then "true" else "false") ++
    "}"
  let conclJson := String.intercalate ",\n" <| conclusions.map fun ac =>
    let e := ac.entry
    let bJson := "[" ++ String.intercalate ", " (e.sourceBindings.map fun b =>
      "{" ++
      "\"sourceId\": " ++ jsonStr b.sourceId ++ ", " ++
      "\"kind\": " ++ jsonStr b.kind.code ++ ", " ++
      "\"isDirectEvidence\": " ++ (if b.kind.isDirectEvidence then "true" else "false") ++ ", " ++
      "\"readingIds\": " ++ jsonStrList b.readingIds ++ ", " ++
      "\"role\": " ++ jsonStr b.role ++
      "}") ++ "]"
    "    {" ++
    "\"id\": " ++ jsonStr e.id ++ ", " ++
    "\"domainCode\": " ++ jsonStr e.domain.code ++ ", " ++
    "\"domainLabel\": " ++ jsonStr e.domain.label ++ ", " ++
    "\"title\": " ++ jsonStr e.title ++ ", " ++
    "\"role\": " ++ jsonStr e.effectiveRole.code ++ ", " ++
    "\"provenance\": " ++ jsonStr e.effectiveProvenance.code ++ ", " ++
    "\"provenanceLabel\": " ++ jsonStr e.effectiveProvenance.label ++ ", " ++
    "\"isKernelMeta\": " ++ (if e.effectiveRole == .kernelMeta then "true" else "false") ++ ", " ++
    "\"verdictKind\": " ++ jsonStr e.verdictKind.label ++ ", " ++
    "\"leanDeclaration\": " ++ jsonStr (toString e.leanDeclaration) ++ ", " ++
    "\"leanTypeSignature\": " ++ jsonStr ac.leanTypeSignature ++ ", " ++
    "\"moduleName\": " ++ jsonStr ac.moduleName ++ ", " ++
    "\"axiomProfile\": " ++ jsonStr ac.axiomProfile ++ ", " ++
    "\"usedAxioms\": " ++ jsonStrList ac.usedAxioms ++ ", " ++
    "\"isTheorem\": " ++ (if ac.isTheorem then "true" else "false") ++ ", " ++
    "\"verifiedLeanProofDeps\": " ++ jsonStrList ac.verifiedLeanProofDeps ++ ", " ++
    "\"verifiedStructuralDeps\": " ++ jsonStrList ac.verifiedStructuralDeps ++ ", " ++
    "\"conceptualDependsOn\": " ++ jsonStrList e.dependsOn ++ ", " ++
    "\"sourceBindings\": " ++ bJson ++ ", " ++
    "\"formalStatement\": " ++ jsonStr e.formalStatement ++ ", " ++
    "\"boundaryNote\": " ++ jsonStr e.boundaryNote ++ ", " ++
    "\"liveFlips\": " ++ jsonStrList ac.liveFlips ++ ", " ++
    "\"philologicallyClosedFlips\": " ++ jsonStrList ac.philologicallyClosedFlips ++ ", " ++
    "\"unreviewedFlips\": " ++ jsonStrList ac.unreviewedFlips ++
    "}"
  let profJson := String.intercalate ",\n" <| profiles.map fun pe =>
    let h3Acct := DDF.Kernel.normalizeHinge3Clauses pe.activeReadings
    let h3MdlJson := jsonObject [
      ("codeFamily", jsonStr h3Acct.codeFamily.code),
      ("calibrationMode", jsonStr h3Acct.calibrationMode.code),
      ("creatorGrossBits", toString h3Acct.creatorGrossBits),
      ("agentGrossBits", toString h3Acct.agentGrossBits),
      ("netExtraBits", toString h3Acct.netExtraBits)]
    let vJson := "[" ++ String.intercalate ", " (pe.verdicts.map fun v =>
      let witJson := match v.witnessTheorem with
        | some nm => jsonStr (toString nm)
        | none => "null"
      "{" ++
      "\"axis\": " ++ jsonStr v.axis ++ ", " ++
      "\"status\": " ++ jsonStr v.status.code ++ ", " ++
      "\"provenance\": " ++ jsonStr v.provenance.code ++ ", " ++
      "\"provenanceLabel\": " ++ jsonStr v.provenance.label ++ ", " ++
      "\"numericSummary\": " ++ jsonStr v.numericSummary ++ ", " ++
      "\"explanation\": " ++ jsonStr v.explanation ++ ", " ++
      "\"witnessTheorem\": " ++ witJson ++
      "}") ++ "]"
    "    {" ++
    "\"profileId\": " ++ jsonStr pe.profileId ++ ", " ++
    "\"profileLabel\": " ++ jsonStr pe.profileLabel ++ ", " ++
    "\"isPhilologicallyAdmissible\": " ++ (if pe.isPhilologicallyAdmissible then "true" else "false") ++ ", " ++
    "\"isReadingConsistent\": " ++ (if pe.isReadingConsistent then "true" else "false") ++ ", " ++
    "\"hinge3MdlAccounting\": " ++ h3MdlJson ++ ", " ++
    "\"activeReadings\": " ++ jsonStrList pe.activeReadings ++ ", " ++
    "\"verdicts\": " ++ vJson ++
    "}"
  let sensJson := String.intercalate ",\n" <| sensitivity.map fun s =>
    "    {" ++
    "\"perturbationId\": " ++ jsonStr s.perturbationId ++ ", " ++
    "\"changedParameter\": " ++ jsonStr s.changedParameter ++ ", " ++
    "\"fromValue\": " ++ jsonStr s.fromValue ++ ", " ++
    "\"toValue\": " ++ jsonStr s.toValue ++ ", " ++
    "\"affectedAxes\": " ++ jsonStrList s.affectedAxes ++ ", " ++
    "\"changedNumericAxes\": " ++ jsonStrList s.changedNumericAxes ++ ", " ++
    "\"invariantAxes\": " ++ jsonStrList s.invariantAxes ++ ", " ++
    "\"summary\": " ++ jsonStr s.summary ++
    "}"
  let philJson := String.intercalate ",\n" <| dossiers.map fun ad =>
    let d := ad.dossier
    let rvJson := "[" ++ String.intercalate ", " (d.readingVerdicts.map fun v =>
      let ridJson := match v.readingId? with | none => "null" | some r => jsonStr r
      "{" ++
      "\"readingId\": " ++ ridJson ++ ", " ++
      "\"readingLabel\": " ++ jsonStr v.readingLabel ++ ", " ++
      "\"status\": " ++ jsonStr v.status.label ++ ", " ++
      "\"grammaticalReason\": " ++ jsonStr v.grammaticalReason ++
      "}") ++ "]"
    "    {" ++
    "\"dossierId\": " ++ jsonStr d.dossierId ++ ", " ++
    "\"hingeOrDomain\": " ++ jsonStr d.hingeOrDomain ++ ", " ++
    "\"title\": " ++ jsonStr d.title ++ ", " ++
    "\"sourceIds\": " ++ jsonStrList d.sourceIds ++ ", " ++
    "\"language\": " ++ jsonStr d.language.label ++ ", " ++
    "\"originalPhrase\": " ++ jsonStr d.originalPhrase ++ ", " ++
    "\"transliteration\": " ++ jsonStr d.transliteration ++ ", " ++
    "\"morphologicalAndSyntacticAnalysis\": " ++ jsonStr d.morphologicalAndSyntacticAnalysis ++ ", " ++
    "\"secondTempleAndManuscriptEvidence\": " ++ jsonStr d.secondTempleAndManuscriptEvidence ++ ", " ++
    "\"readingVerdicts\": " ++ rvJson ++ ", " ++
    "\"frictionResolutionSummary\": " ++ jsonStr d.frictionResolutionSummary ++ ", " ++
    "\"formalWitnessTheorem\": " ++ jsonStr (toString d.formalWitnessTheorem) ++ ", " ++
    "\"witnessModuleName\": " ++ jsonStr ad.witnessModuleName ++ ", " ++
    "\"witnessTypeSignature\": " ++ jsonStr ad.witnessTypeSignature ++ ", " ++
    "\"witnessAxiomProfile\": " ++ jsonStr ad.witnessAxiomProfile ++
    "}"
  let bridgeJson := String.intercalate ",\n" <| primaryToPremiseBridge.map fun p =>
    "    {" ++
    "\"sourceReadingId\": " ++ jsonStr p.sourceReadingId ++ ", " ++
    "\"targetPremiseReadingId\": " ++ jsonStr p.targetPremiseReadingId ++ ", " ++
    "\"strength\": " ++ jsonStr p.strength.code ++ ", " ++
    "\"likelihoodFactor\": " ++ jsonStr (formatRat p.likelihoodFactor) ++ ", " ++
    "\"witnessStream\": " ++ jsonStr p.witnessStream ++ ", " ++
    "\"rationale\": " ++ jsonStr p.rationale ++
    "}"
  let lorJson := String.intercalate ",\n" <| oneRealityBridgeCatalog.map fun entry =>
    "    {" ++
    "\"id\": " ++ jsonStr entry.id ++ ", " ++
    "\"direction\": " ++ jsonStr entry.direction.label ++ ", " ++
    "\"teleologyTier\": " ++ jsonStr entry.tier.code ++ ", " ++
    "\"alignment\": " ++ jsonStr entry.alignment.label ++ ", " ++
    "\"realityOrMathAnchor\": " ++ jsonStr entry.realityOrMathAnchor ++ ", " ++
    "\"divinityOrTextClaim\": " ++ jsonStr entry.divinityOrTextClaim ++ ", " ++
    "\"bridgeAssumption\": " ++ jsonStr entry.bridgeAssumption ++ ", " ++
    "\"diagnosticOutcome\": " ++ jsonStr entry.diagnosticOutcome ++ ", " ++
    "\"leanTheoremRef\": " ++ jsonStr (toString entry.leanTheoremRef) ++
    "}"
  let deepOnly := sources.filter SourceRecord.isDeepTier1
  let rawDossiers := dossiers.map AuditedPhilologyDossier.dossier
  let meSummary := auditCorpusExtraction deepOnly readings rawDossiers
  let meJson :=
    "{\n" ++
    s!"    \"totalDeepSources\": {meSummary.totalDeepSources},\n" ++
    s!"    \"scriptureCount\": {meSummary.scriptureCount},\n" ++
    s!"    \"scriptureWithOriginalScript\": {meSummary.scriptureWithOriginalScript},\n" ++
    s!"    \"totalKeyTerms\": {meSummary.totalKeyTerms},\n" ++
    s!"    \"totalAttestedGlosses\": {meSummary.totalAttestedGlosses},\n" ++
    s!"    \"totalPolysemousTerms\": {meSummary.totalPolysemousTerms},\n" ++
    s!"    \"scriptureVariantSensitive\": {meSummary.scriptureVariantSensitive},\n" ++
    s!"    \"scriptureRequiringExplicitBridge\": {meSummary.scriptureRequiringExplicitBridge},\n" ++
    s!"    \"scriptureDirectStrictCandidate\": {meSummary.scriptureDirectStrictCandidate},\n" ++
    s!"    \"scriptureCommentaryLeakSources\": {meSummary.scriptureCommentaryLeakSources},\n" ++
    s!"    \"readingCommentaryLeakCount\": {meSummary.readingCommentaryLeakCount},\n" ++
    s!"    \"benchmarkTotal\": {meSummary.benchmarkTotal},\n" ++
    s!"    \"benchmarkDirectUniversal\": {meSummary.benchmarkDirectUniversal},\n" ++
    s!"    \"benchmarkVariantSensitive\": {meSummary.benchmarkVariantSensitive},\n" ++
    s!"    \"benchmarkDiscourseBlocked\": {meSummary.benchmarkDiscourseBlocked},\n" ++
    s!"    \"benchmarkScopeBridgeRequired\": {meSummary.benchmarkScopeBridgeRequired},\n" ++
    s!"    \"forwardSynthesizedForcedTrue\": {strictSynthesizedTable.countP (fun p => p.2 == .forcedTrue)},\n" ++
    s!"    \"forwardSynthesizedForcedFalse\": {strictSynthesizedTable.countP (fun p => p.2 == .forcedFalse)},\n" ++
    s!"    \"forwardSynthesizedOpenHinges\": {strictSynthesizedTable.countP (fun p => p.2 == .openHinge)},\n" ++
    s!"    \"forwardSynthesizedUnconstrained\": {strictSynthesizedTable.countP (fun p => p.2 == .unconstrained)},\n" ++
    s!"    \"existingPremiseFamiliesAudited\": {existingPremiseAccuracyAudit.length},\n" ++
    s!"    \"endToEndLanguageToMathChains\": {endToEndLanguageToMathMap.length},\n" ++
    s!"    \"treebankTotalBooks\": {bookMorphologyStats.length},\n" ++
    s!"    \"treebankTotalVerses\": {ddf810TreebankCrossAudit.totalCanonicalVersesInTreebanks},\n" ++
    s!"    \"treebankTotalTokens\": {bookMorphologyStats.foldl (fun acc b => acc + b.totalTokens) 0},\n" ++
    s!"    \"treebankDdfDistinctVersesCovered\": {ddf810TreebankCrossAudit.distinctCanonicalVersesCovered},\n" ++
    s!"    \"treebankDdfResolvedAnchors\": {ddf810TreebankCrossAudit.resolvedInPrimaryTreebanks},\n" ++
    s!"    \"treebankDdfVariantOmittedAnchors\": {ddf810TreebankCrossAudit.variantOmittedInSblgntMainText},\n" ++
    s!"    \"canonicalBooksInTemporalAST\": {all66BookCanonicalAST.length},\n" ++
    s!"    \"trackedTextualTraditionDivergences\": {textualTraditionDivergences.length},\n" ++
    s!"    \"corpusAuditChannelsTotal\": {blindMinedCandidates.length},\n" ++
    s!"    \"corpusAuditUnsupervisedChannels\": {blindMinedCandidates.countP (fun c => c.method == .unsupervisedMorphologicalScan)},\n" ++
    s!"    \"corpusAuditTargetedChannels\": {blindMinedCandidates.countP (fun c => c.method == .targetedLexicalAudit)},\n" ++
    s!"    \"blindMinedCandidatesAudited\": {blindMinedCandidates.length},\n" ++
    s!"    \"blindMinedVerifiedNewPremises\": {blindMinedCandidates.countP (fun c => c.verdict == .verifiedNewPremise)}\n" ++
    "  }"
  "{\n" ++
  "  \"stats\": " ++ statsJson ++ ",\n" ++
  "  \"meaningExtraction\": " ++ meJson ++ ",\n" ++
  "  \"sources\": [\n" ++ sourcesJson ++ "\n  ],\n" ++
  "  \"archiveSources\": [\n" ++ archiveJson ++ "\n  ],\n" ++
  "  \"readings\": [\n" ++ readingsJson ++ "\n  ],\n" ++
  "  \"primaryReadingBridge\": [\n" ++ bridgeJson ++ "\n  ],\n" ++
  "  \"oneRealityBridgeCatalog\": [\n" ++ lorJson ++ "\n  ],\n" ++
  "  \"conclusions\": [\n" ++ conclJson ++ "\n  ],\n" ++
  "  \"philology\": [\n" ++ philJson ++ "\n  ],\n" ++
  "  \"profiles\": [\n" ++ profJson ++ "\n  ],\n" ++
  "  \"sensitivity\": [\n" ++ sensJson ++ "\n  ],\n" ++
  "  \"hinge3FourSayingTable\": " ++ renderHinge3FourSayingTableJson ++ ",\n" ++
  "  \"oneRealityArchitecture\": " ++ renderOneRealityArchitectureJson ++ ",\n" ++
  "  \"lxxQumranAudit\": " ++ renderLxxQumranAuditJson ++ ",\n" ++
  "  \"christianTraditionsHistoricalMatrix\": " ++ renderChristianTraditionsMatrixJson traditionsWitnesses ++ ",\n" ++
  "  \"tenEnginesBidirectionalBridge\": " ++ renderTenEnginesBridgeJson ++ ",\n" ++
  "  \"tenEnginesBridgeWitnesses\": " ++ renderWitnessDictJson bridgeWitnesses ++ "\n" ++
  "}\n"

end DDF.Kernel.Render
