import DDF.Kernel.TextLogicBridge
import Lean
import DDF.Sources
import DDF.Kernel.RegistryVerification
import DDF.Kernel.PhilologicalTightening
import DDF.Kernel.LogicEngine
import DDF.Kernel.ChristianTraditionsHistoricalMatrix
import DDF.Kernel.TenEnginesScriptureIntegration
import DDF.Kernel.RenderHelpers
import DDF.Kernel.EnvAuditor
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.UnifiedReality.CrossLayerSpine.PhysicsToTheologyConstraints

/-!
# DDF Kernel Source-to-Conclusion Compiler

Executable compilation pipeline invoked by `lake exe ddf_compile`.
Loads the compiled standalone `DDF.Kernel` Lean environment, strictly enforces
`thmInfo` theorem status and standard logical axioms across every registered
conclusion, cross-layer constraint transfer, and original-language philology
witness, pretty-prints each theorem's real Lean type signature, machine-extracts
the compiled Lean proof dependency graph, evaluates all standard reality
profiles against the philology gate, verifies zero forbidden em-dash tokens,
and emits deterministic Markdown and JSON outputs into the target
`kernel/` directory.
-/

namespace DDF.Kernel.Compiler

open Lean
open DDF.Sources
open DDF.Kernel
open DDF.Kernel.Render
open DDF.Kernel.EnvAuditor
open DDF.Kernel.LxxQumranMorphology
open DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery

/-- Normalize CRLF/CR line endings to LF in single-pass O(N) time so `--check`
disk-parity comparisons remain fast and deterministic across Windows and POSIX
checkouts without intermediate `String.replace` overhead. -/
private def normalizeLf (s : String) : String :=
  let bs := s.toUTF8
  let hasCr := Id.run do
    for i in [:bs.size] do
      if bs.get! i == 0x0D then return true
    return false
  if !hasCr then s
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity bs.size
    let mut i := 0
    while i < bs.size do
      let b := bs.get! i
      if b == 0x0D then
        out := out.push 0x0A
        if i + 1 < bs.size && bs.get! (i + 1) == 0x0A then
          i := i + 2
        else
          i := i + 1
      else
        out := out.push b
        i := i + 1
    return String.fromUTF8! out

/-- Write a rendered artifact to disk only after confirming it contains zero
forbidden em-dash tokens (Unicode U+2014, HTML em-dash entities, or triple
hyphens) and zero Lean pretty-printer diagnostic error strings. -/
private def writeCheckedFile (path : System.FilePath) (content : String) : IO (Except String Unit) := do
  if hasForbiddenEmDash content then
    return .error s!"Forbidden em-dash token detected in generated output: {path}"
  if hasPrettyPrinterDiagnostic content then
    return .error s!"Pretty-printer diagnostic error detected in generated output: {path}"
  IO.FS.writeFile path content
  return .ok ()

/-- Run the full DDF Kernel compilation pipeline into `outDir`.

Pipeline stages executed in order:
1. **Load compiled Lean environment** (`loadExts := false`) covering `DDF`,
   kernel registries, philology and LXX/Qumran morphology bridges, Christian
   traditions, ten-engine bidirectional bridges, and cross-layer unified-reality
   constraint modules.
2. **Audit every cited theorem live** across:
   - all registered Stage 1 original-language philology dossiers (`allPhilologyDossiers`),
   - all 12 chronological Christian tradition rows,
   - all 10 bidirectional Scripture/Reality bridge engines (plus source-kind checks),
   - all 561 registered kernel conclusions (verifying `thmInfo`, standard axioms,
     pretty-printed kernel type signatures, and real proof dependency edges).
3. **Compile and evaluate all 7 standard profiles** through `LogicEngine`,
   enforcing both Stage 1 philological admissibility and reading-to-parameter
   consistency, plus all 22 single-parameter sensitivity perturbations.
4. **Render deterministic outputs** (`README.md`, `sources.md`, `philology.md`,
   `meaning-extraction.md`, `conclusions.md` and `conclusions.json`). When `checkOnly` is true, validates every artifact in
   memory without writing to disk. -/
def compileKernel (outDir : System.FilePath) (checkOnly : Bool := false) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules
    #[{ module := `DDF },
      { module := `DDF.Kernel.RegistryVerification },
      { module := `DDF.Kernel.PhilologicalTightening },
      { module := `DDF.Kernel.LxxQumranMorphologyBridge },
      { module := `DDF.Kernel.ChristianTraditionsHistoricalMatrix },
      { module := `DDF.Kernel.TenEnginesScriptureIntegration },
      { module := `DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery },
      { module := `DDF.UnifiedReality.CrossLayerSpine.PhysicsToTheologyConstraints }]
    {} (loadExts := false)

  let bridge ← match ← DDF.Kernel.TextLogicBridge.verify env with
    | .ok doc => pure doc
    | .error msg => throw (IO.userError msg)
  let (auditedDossiersRes, auditSt1) ← auditPhilologyWitnessesWithState env allPhilologyDossiers EnvAuditState.empty
  let auditedDossiers ← match auditedDossiersRes with
    | .error errs =>
      IO.eprintln "DDF KERNEL COMPILE FAILED: philology witness audit errors:"
      for e in errs do
        IO.eprintln s!"  - {e}"
      return 1
    | .ok ds => pure ds

  let traditionWitnessNames :=
    ChristianTraditionsHistoricalMatrix.christianTraditionsHistoricalRows.flatMap (·.leanWitnessTheorems)
  let (traditionsRes, auditSt2) ← auditNamedTheoremsWithState env "Christian Traditions Matrix" traditionWitnessNames auditSt1
  let traditionsWitnesses ← match traditionsRes with
    | .error errs =>
      IO.eprintln "DDF KERNEL COMPILE FAILED: Christian traditions matrix witness audit errors:"
      for e in errs do
        IO.eprintln s!"  - {e}"
      return 1
    | .ok ws => pure ws

  let bridgeWitnessNames :=
    TenEnginesScriptureIntegration.bridgeRows.flatMap fun b =>
      [b.forward.foundation] ++ b.forward.otherFoundations ++
      [b.reverse.theologicalWitness, b.convergence.crossStackTheorem]
  let (bridgeRes, auditSt3) ← auditNamedTheoremsWithState env "Ten Engines Bidirectional Bridge" bridgeWitnessNames auditSt2
  let bridgeWitnesses ← match bridgeRes with
    | .error errs =>
      IO.eprintln "DDF KERNEL COMPILE FAILED: Ten Engines bridge witness audit errors:"
      for e in errs do
        IO.eprintln s!"  - {e}"
      return 1
    | .ok ws => pure ws

  let mut srcKindMap : Std.HashMap String SourceKind := {}
  for s in allDeepSources do
    srcKindMap := srcKindMap.insert s.id s.kind
  let mut bridgeKindErrs : Array String := #[]
  for b in TenEnginesScriptureIntegration.bridgeRows do
    if srcKindMap.get? b.forward.passage.source.sourceId != some .scripture then
      bridgeKindErrs := bridgeKindErrs.push s!"Bridge {b.engineId}: forward passage {b.forward.passage.source.sourceId} is not Scripture."
    for st in b.forward.primaryStudy :: b.forward.otherStudies do
      if srcKindMap.get? st.source.sourceId != some .empirical then
        bridgeKindErrs := bridgeKindErrs.push s!"Bridge {b.engineId}: study {st.source.sourceId} is not Empirical."
    for rp in b.reverse.otherPassages do
      if srcKindMap.get? rp.sourceId != some .scripture then
        bridgeKindErrs := bridgeKindErrs.push s!"Bridge {b.engineId}: reverse passage {rp.sourceId} is not Scripture."
  if !bridgeKindErrs.isEmpty then
    IO.eprintln "DDF KERNEL COMPILE FAILED: Ten Engines bridge source-kind errors:"
    for e in bridgeKindErrs do
      IO.eprintln s!"  - {e}"
    return 1

  let (auditedRes, _) ← auditConclusionsWithState env allConclusions allPhilologyDossiers auditSt3
  match auditedRes with
  | .error errs =>
    IO.eprintln "DDF KERNEL COMPILE FAILED: environment theorem/axiom audit errors:"
    for e in errs do
      IO.eprintln s!"  - {e}"
    return 1
  | .ok audited =>
    let brokenConclSigs := audited.filter fun ac => hasPrettyPrinterDiagnostic ac.leanTypeSignature
    let brokenPhilSigs := auditedDossiers.filter fun ad => hasPrettyPrinterDiagnostic ad.witnessTypeSignature
    let brokenNamedSigs := (traditionsWitnesses ++ bridgeWitnesses).filter fun w => hasPrettyPrinterDiagnostic w.leanTypeSignature
    if !brokenConclSigs.isEmpty || !brokenPhilSigs.isEmpty || !brokenNamedSigs.isEmpty then
      IO.eprintln s!"DDF KERNEL COMPILE FAILED: pretty-printer diagnostics found in audited signatures (conclusions={brokenConclSigs.length}, philology={brokenPhilSigs.length}, named={brokenNamedSigs.length})."
      return 1

    let profiles := evaluateAllStandardProfiles allPhilologyDossiers
    let badProfiles := profiles.filter fun p => !p.isPhilologicallyAdmissible || !p.isReadingConsistent
    let unattestedProfiles := standardProfiles.filter fun p => !profileNumericallyAttested p allPhilologyDossiers
    if !badProfiles.isEmpty || !unattestedProfiles.isEmpty then
      IO.eprintln "DDF KERNEL COMPILE FAILED: standard profile(s) failed philology, reading consistency, or numerical provenance attestation:"
      for p in badProfiles do
        IO.eprintln s!"  - {p.profileId} (admissible={p.isPhilologicallyAdmissible}, consistent={p.isReadingConsistent})"
      for p in unattestedProfiles do
        IO.eprintln s!"  - {p.profileId} (failed profileNumericallyAttested)"
      return 1

    let sensitivity := computeSensitivityMatrix
    let stats := buildStats allSources allReadings audited profiles sensitivity allPhilologyDossiers

    let readmeMd := renderReadmeMd stats
    let sourcesMd := renderSourcesMd stats allSources allReadings audited
    let philologyMd := renderPhilologyMd stats auditedDossiers
    let meaningExtractionMd := renderMeaningExtractionMd stats allDeepSources allReadings allPhilologyDossiers
    let meSummary := DDF.Kernel.MeaningExtraction.auditCorpusExtraction allDeepSources allReadings allPhilologyDossiers
    let conclusionsMd := renderConclusionsMd stats audited profiles sensitivity
    let originalJson := renderConclusionsJson stats allSources allReadings audited profiles sensitivity auditedDossiers traditionsWitnesses bridgeWitnesses
    -- Preserve the original field order and decimal spellings in the Explorer dataset.
    unless originalJson.startsWith "{" do throw (IO.userError "Expected the Explorer root object")
    let conclusionsJson := "{\n  \"textlogic_bridge\": " ++ bridge.compress ++ "," ++
      (originalJson.drop 1).toString

    let files : List (String × String) :=
      [ ("README.md", readmeMd)
      , ("sources.md", sourcesMd)
      , ("philology.md", philologyMd)
      , ("meaning-extraction.md", meaningExtractionMd)
      , ("conclusions.md", conclusionsMd)
      , ("conclusions.json", conclusionsJson)
      ]

    if !checkOnly then
      IO.FS.createDirAll outDir

    let mut checkErrs : Array String := #[]
    for (fname, content) in files do
      let path := outDir / fname
      if checkOnly then
        if hasForbiddenEmDash content then
          checkErrs := checkErrs.push s!"Forbidden em-dash in freshly rendered {fname}"
        if hasPrettyPrinterDiagnostic content then
          checkErrs := checkErrs.push s!"Pretty-printer diagnostic error string in freshly rendered {fname}"
        if !(← path.pathExists) then
          checkErrs := checkErrs.push s!"Missing generated artifact on disk: {path}"
        else
          let diskContent ← IO.FS.readFile path
          if hasPrettyPrinterDiagnostic diskContent then
            checkErrs := checkErrs.push s!"Pretty-printer diagnostic error string found on disk in {path}"
          if hasForbiddenEmDash diskContent then
            checkErrs := checkErrs.push s!"Forbidden em-dash found on disk in {path}"
          let normDisk := normalizeLf diskContent
          let normFresh := normalizeLf content
          if normDisk != normFresh then
            checkErrs := checkErrs.push s!"Stale or mismatched artifact on disk: {path} (disk={normDisk.length} chars vs freshly rendered={normFresh.length} chars; rebuild with `lake exe ddf_compile`)"
      else
        match ← writeCheckedFile path content with
        | .error msg =>
          IO.eprintln s!"DDF KERNEL COMPILE FAILED: {msg}"
          return 1
        | .ok () => pure ()

    if checkOnly && !checkErrs.isEmpty then
      IO.eprintln "DDF KERNEL CHECK FAILED (`--check` disk parity & signature audit):"
      for e in checkErrs do
        IO.eprintln s!"  - {e}"
      return 1

    IO.println "========================================================================"
    IO.println "DDF STANDALONE KERNEL COMPILER (`ddf_compile`)"
    IO.println "========================================================================"
    IO.println s!"Lean toolchain                    : {stats.leanVersion}"
    IO.println s!"Mode                              : {if checkOnly then "check-only (all outputs agree with the files on disk)" else s!"emit -> {outDir}"}"
    IO.println s!"Deep Tier-1 primary sources       : {stats.deepSources} (Scripture={stats.scriptureSources}, Empirical={stats.empiricalSources} [{stats.empiricalWithBounds} w/ bounds], Historical={stats.historicalSources}, Premises={stats.premiseSources})"
    IO.println s!"Distinct sources bound (typed)    : {stats.distinctTotalKernelSources} total ({stats.distinctDirectEvidenceSources} empirical/textual conclusion, {stats.distinctThematicOnlySources} thematic-only conclusion, {stats.distinctPhilologyBoundSources} philology-dossier)"
    IO.println s!"Typed conclusion binding edges    : {stats.directEvidenceBindingCount} empirical/textual / {stats.formalPremiseBindingCount} formal premise / {stats.thematicParallelBindingCount} thematic parallel"
    IO.println s!"Separate reference archive        : {stats.archiveSources} (Scripture refs={stats.archiveScriptureSources}, Literature refs={stats.archiveLiteratureSources})"
    IO.println s!"Interpretive readings / bridge    : {stats.totalReadings} (contested={stats.contestedReadings}, bound/flipped={stats.distinctBoundReadings}, bridged={stats.primaryBridgeCount})"
    IO.println s!"Original-language philology       : {stats.philologyDossiers} dossiers (ruledOut={stats.philologyRuledOut} [reg={stats.philologyRegisteredRuledOut}, unlinked={stats.philologyUnlinkedRuledOut}], constrained={stats.philologyConstrained}, admissible={stats.philologyAdmissible}, closedFlips={stats.philologicallyClosedFlipsTotal}, unreviewedFlips={stats.philologyUnreviewedFlipsTotal})"
    IO.println s!"Corpus meaning extraction         : {meSummary.scriptureWithOriginalScript}/{meSummary.scriptureCount} script-verified, {meSummary.totalAttestedGlosses} live glosses ({meSummary.totalPolysemousTerms} polysemous lemmas), {meSummary.scriptureVariantSensitive} variant-flagged, {meSummary.scriptureCommentaryLeakSources} src / {meSummary.readingCommentaryLeakCount} rdg commentary leaks"
    IO.println s!"Compiled kernel conclusions       : {stats.totalConclusions} ({stats.substantiveConclusions} substantive, {stats.recordCheckConclusions} record/table checks, {stats.kernelMetaConclusions} kernel meta; {stats.distinctPrimaryTheorems} distinct thms; pure={stats.pureLogicConclusions}, propext/Quot={stats.propQuotConclusions}, Classical={stats.classicalConclusions})"
    IO.println s!"Proof-DAG / structural / concept  : {stats.verifiedLeanProofEdges} pruned proof edges / {stats.verifiedStructuralEdges} structural edges / {stats.declaredConceptualEdges} declared conceptual edges"
    IO.println s!"Evaluated profiles / sensitivity  : {stats.profileCount} reading-compiled profiles (13 non-competitive axes, all admissible, consistent & numerically attested), {stats.sensitivityCount} perturbations"
    IO.println s!"Cross-layer constraint transfers  : {DDF.UnifiedReality.CrossLayerSpine.OneRealityIntersection.allOneRealityTransfers.length} verified Forbids/Prices/Shapes/LeavesOpen transfers"
    IO.println s!"Rahlfs LXX / Qumran audit         : {lxx39BookAlignments.length} books, {lxxNtLemmaBridges.length} Greek lemmas, {mechanicallyVerifiedDivergences.length} verified divergences"
    IO.println s!"Christian traditions matrix       : {ChristianTraditionsHistoricalMatrix.christianTraditionsHistoricalRows.length} historical movements across 5 eras, {traditionsWitnesses.length} audited theorem witnesses"
    IO.println s!"Ten-engines bidirectional bridge  : {TenEnginesScriptureIntegration.bridgeRows.length} engines, {bridgeWitnesses.length} audited theorem witnesses"
    IO.println "Axiom & Hygiene Gate              : PASS (all thmInfo, 0 missing decls, 0 sorryAx, 0 custom axioms, 0 broken signatures, 0 em dashes)"
    IO.println s!"Output files guide                : README.md (start here), conclusions.md (profiles & {stats.totalConclusions} theorems),"
    IO.println s!"                                    sources.md ({stats.deepSources} primary sources), philology.md ({stats.philologyDossiers} language dossiers),"
    IO.println "                                    meaning-extraction.md (morphology & SAT), conclusions.json (Explorer data)"
    IO.println "========================================================================"
    return 0

end DDF.Kernel.Compiler
