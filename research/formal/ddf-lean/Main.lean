import Lean
import DDF.Kernel
import DDF.Audit
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Meta.TarjanAxiomAudit

/-!
# Runtime Recursive Axiom, Hygiene, and Inventory Auditor (`lake exe ddf_audit`)

This executable independently loads EVERY compiled `DDF` / `DDF.*` module from
disk (`loadExts := false`, which reads raw kernel terms and serialized
`PersistentEnvExtension` attribute entries directly without executing imported
initialisers or requiring `unsafe enableInitializersExecution`) and walks the
full transitive dependency graph of every declaration using Tarjan strongly
connected components (SCC: `O(V + E)` on axiom-clean graphs where
forbidden-axiom arrays stay empty).

## What This Auditor Verifies (and Why It Matters)

A proof assistant check is only as trustworthy as its axioms, hygiene, and
inventory. This auditor confirms five hard guarantees every time `npm test` or
`lake exe ddf_audit` runs:

1. **Zero custom global axioms:** Every premise in DDF must appear explicitly in
   a theorem's type signature or structure fields, never hidden behind an `axiom`.
2. **Only standard Lean 4 logical foundations:** Every theorem transitively
   depends only on `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`,
   zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero unresolved lookups).
3. **Exact owned module-name set equality and per-layer counts:** Enforces the
   EXACT SAME `DDF.Audit.expectedOwnedModules` name-set equality check (via
   `DDF.Audit.checkInventoryMismatches`), failing with exit code 1 and reporting
   every missing and unexpected module name on any drop, addition, or
   same-layer substitution.
4. **Kernel hygiene and Stage 1 philology isolation:** Verifies zero `import all`,
   zero `@[csimp]`, zero non-compiler `unsafe`, zero `@[extern]`, zero
   non-compiler `@[implemented_by]`, zero illicit `initialize`/`@[init]`, zero
   Trojan Unicode (bidi/zero-width) identifiers across all owned modules, and
   zero downstream theology/hinge/rival/unified imports in Stage 1
   `DDF.Kernel.Philology*` modules.
5. **Live kernel sanity checks:** Confirms DAG acyclicity (`allConclusions_dag_acyclic`),
   profile philological admissibility and reading consistency across all 7
   standard profiles, exact dossier coverage (`178` dossiers), and non-empty
   premise sensitivity perturbations without gating on any worldview winner.
-/

open Lean
open DDF.Sources
open DDF.Kernel

namespace DDF.AuditCLI

/-- Returns `true` for any module belonging to this repository's `DDF` namespace
(delegating identically to `DDF.Audit.isOwnedModule`). -/
def isOwnedModule (modName : Name) : Bool :=
  DDF.Audit.isOwnedModule modName

/-- Classifies each owned Lean module into one of the 28 architectural layers
(delegating identically to `DDF.Audit.layerOfModule`). -/
def layerOfModule (modName : Name) : String :=
  DDF.Audit.layerOfModule modName

/-- Expected exact module count for each of the 28 architectural layers
(delegating identically to `DDF.Audit.expectedLayerCounts true`). -/
def expectedLayerCounts : List (String × Nat) :=
  DDF.Audit.expectedLayerCounts true

/-- Sum of expected owned modules across all 28 layers
(delegating identically to `DDF.Audit.expectedTotalModules true`). -/
def expectedTotalModules : Nat :=
  DDF.Audit.expectedTotalModules true

/-- Exact deterministic owned module-name list expected by `lake exe ddf_audit`
(delegating identically to `DDF.Audit.expectedOwnedModules true`). -/
def expectedOwnedModules : List Name :=
  DDF.Audit.expectedOwnedModules true

/-- Convert a `TarjanAuditSummary` into a `DDF.Audit.AuditSummary` for shared
exact-name-set inventory verification. -/
def summaryOfTarjan (t : DDF.Meta.TarjanAxiomAudit.TarjanAuditSummary) :
    DDF.Audit.AuditSummary :=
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

/-- Enforce the exact same total-count, per-layer-count, and exact
`DDF.Audit.expectedOwnedModules` name-set equality check as `DDF.Audit`,
reporting both missing and unexpected module names on any substitution within
the same layer. -/
def checkInventoryMismatches (t : DDF.Meta.TarjanAxiomAudit.TarjanAuditSummary) :
    Array String :=
  DDF.Audit.checkInventoryMismatches (summaryOfTarjan t) true

def runAudit : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules
    #[{ module := `DDF }, { module := `DDF.AdversarialChecks }, { module := `DDF.FormalTests }, { module := `DDF.Audit }]
    {} (loadExts := false)
  let layerOrder := expectedLayerCounts.map Prod.fst
  let summary := DDF.Meta.TarjanAxiomAudit.auditEnvironmentTarjan
    env isOwnedModule layerOfModule layerOrder

  IO.println "========================================================================"
  IO.println "DDF-Lean Programmatic Recursive Kernel Audit (Lean 4.36.0)"
  IO.println "Reads every compiled DDF module from disk and walks all transitive proof"
  IO.println "dependencies via shared DDF.Meta.TarjanAxiomAudit to verify zero sorry,"
  IO.println "zero custom axioms, exact module-name inventory, and 0 disagreements with DDF.Audit."
  IO.println "========================================================================"
  IO.println s!"  Owned modules audited:        {summary.ownedModules} (across 28 architectural layers)"
  IO.println s!"  Owned declarations audited:   {summary.totalDecls}"
  IO.println s!"  Owned theorems verified:      {summary.totalTheorems}"
  IO.println s!"  Axiom profile (declarations): pure={summary.pureLogicDecls} (zero axioms), propext/Quot={summary.propQuotOnlyDecls}, Classical={summary.classicalDecls}"
  IO.println "  Layer breakdown (modules / declarations / proved theorems):"
  for (layer, st) in summary.byLayer do
    if st.modules > 0 then
      IO.println s!"    - {layer}: {st.modules} modules, {st.declarations} decls, {st.theorems} theorems"

  let mut ok := true
  unless ← DDF.Kernel.TextLogicBridge.replay "../../docs/research/text-to-logic/corpus" do
    IO.eprintln "TextLogic source replay failed"
    ok := false
  unless ← DDF.Kernel.TextLogicBridge.Corpus.replayAll "../../docs/research/text-to-logic/corpus" do
    IO.eprintln "TextLogic full corpus replay failed"
    return 1
  match ← DDF.Kernel.TextLogicBridge.verify env with
  | .error msg => IO.eprintln msg; ok := false
  | .ok _ => IO.println "  TextLogic gates TL001-TL020 PASS"
  let invErrs := checkInventoryMismatches summary
  if !invErrs.isEmpty then
    IO.eprintln "AUDIT FAILURE: module inventory mismatch:"
    for e in invErrs do
      IO.eprintln s!"  - {e}"
    ok := false
  else
    IO.println s!"  Module inventory gate:        PASS (exact match on all {expectedTotalModules} expected DDF module names across 28 layers)"
  if summary.totalTheorems == 0 then
    IO.eprintln "AUDIT FAILURE: zero theorems audited."
    ok := false
  if !summary.unresolvedNames.isEmpty then
    IO.eprintln s!"AUDIT FAILURE: {summary.unresolvedNames.size} unresolved declaration lookup(s) encountered:"
    for u in summary.unresolvedNames[:25] do
      IO.eprintln s!"  - {u}"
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
    IO.println "  Axiom gate:                   PASS (0 proof placeholders, 0 custom axioms, 0 unresolved lookups, standard foundations only)"

  -- Verify every owned declaration across all 847 modules is present
  -- in `summary.declAxioms` (zero silently dropped entries), AND cross-check
  -- `DDF.Audit` declarations against `Lean.collectAxioms` (closing the runtime
  -- gap alongside `DDF.Audit`'s compile-time differential gate over the other
  -- 846 imported owned modules).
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
          if (summary.declAxioms.get? decl).isNone then
            missingCache := missingCache.push (modName, decl)
  if !missingCache.isEmpty then
    IO.eprintln s!"AUDIT FAILURE: {missingCache.size} owned declaration(s) missing from Tarjan cache, first: {missingCache[0]!}"
    ok := false
  else
    IO.println s!"  Tarjan cache gate:            PASS (all {summary.totalDecls} owned declarations present in Tarjan cache)"
  let auditDiff := DDF.Meta.TarjanAxiomAudit.checkLeanCollectAxiomsSubset env (fun m => m == `DDF.Audit) summary
  if auditDiff.declarationsChecked != auditModDecls ||
      !auditDiff.missingFromTarjan.isEmpty ||
      !auditDiff.leanForbiddenAxioms.isEmpty ||
      !auditDiff.tarjanUnderReports.isEmpty then
    IO.eprintln s!"AUDIT FAILURE: DDF.Audit differential gate failed (checked={auditDiff.declarationsChecked}/{auditModDecls}, missing={auditDiff.missingFromTarjan.size}, forbidden={auditDiff.leanForbiddenAxioms.size}, underReports={auditDiff.tarjanUnderReports.size})."
    ok := false
  else
    IO.println s!"  DDF.Audit differential gate:  PASS ({auditDiff.declarationsChecked}/{auditModDecls} DDF.Audit decls cross-checked with Lean.collectAxioms; 0 missing, 0 forbidden, 0 under-reports)"

  let hygiene := DDF.Meta.KernelHygieneAndVacuityAudit.auditKernelHygieneAndIsolation env (requireFullStage1Roster := true)
  IO.println s!"  Kernel hygiene modules:       {hygiene.modulesChecked}"
  IO.println s!"  Stage 1 philology modules:    {hygiene.stage1PhilologyModulesChecked}"
  if hygiene.modulesChecked != expectedTotalModules then
    IO.eprintln s!"AUDIT FAILURE: kernel hygiene audited {hygiene.modulesChecked} modules, expected {expectedTotalModules}."
    ok := false
  if !hygiene.hygieneViolations.isEmpty then
    IO.eprintln s!"  Kernel hygiene gate:          FAIL ({hygiene.hygieneViolations.size} violations)"
    for v in hygiene.hygieneViolations.take 20 do
      IO.eprintln s!"    - {v}"
    ok := false
  else
    IO.println "  Kernel hygiene gate:          PASS (0 import all, 0 csimp, 0 unsafe, 0 extern, 0 implemented_by, 0 illicit init, 0 trojan unicode)"
  if !hygiene.stage1IsolationViolations.isEmpty || hygiene.stage1PhilologyModulesChecked == 0 then
    IO.eprintln s!"  Stage 1 isolation gate:       FAIL ({hygiene.stage1IsolationViolations.size} violations, {hygiene.stage1PhilologyModulesChecked} Philology* modules checked)"
    for v in hygiene.stage1IsolationViolations.take 20 do
      IO.eprintln s!"    - {v}"
    ok := false
  else
    IO.println "  Stage 1 isolation gate:       PASS (0 downstream theology/hinge/rival/unified imports in Philology*)"
  return if ok then 0 else 1

end DDF.AuditCLI

def main : IO UInt32 := do
  let rc ← DDF.AuditCLI.runAudit
  let _ := allConclusions_dag_acyclic
  let _ := standardProfiles_reading_consistent
  let profiles := evaluateAllStandardProfiles allPhilologyDossiers
  let profilesOk := profiles.all fun p => p.isPhilologicallyAdmissible && p.isReadingConsistent
  IO.println s!"  Deep Tier-1 primary sources:  {allDeepSources.length}"
  IO.println s!"  Separate reference archive:   {allArchiveSources.length}"
  IO.println s!"  Interpretive readings:        {allReadings.length}"
  IO.println s!"  Philology dossiers:           {allPhilologyDossiers.length}"
  IO.println s!"  Standalone kernel conclusions:{allConclusions.length}"
  IO.println s!"  Kernel DAG acyclicity:        proved (topological rank certificate)"
  IO.println s!"  Profiles admissible/consistent:{profilesOk} ({profiles.length} profiles)"
  let sens := computeSensitivityMatrix
  let sensOk := sens.length > 0 && sens.all (fun s => !s.perturbationId.isEmpty)
  IO.println s!"  Sensitivity perturbations:    {sens.length} checked (pass={sensOk})"
  let countsOk := allDeepSources.length == 1279 && allArchiveSources.length == 2453 &&
    allReadings.length == 2117 && allPhilologyDossiers.length == 178 && allConclusions.length == 594
  if rc != 0 || !countsOk || !profilesOk || !sensOk then
    IO.eprintln "  Status: VERIFICATION FAILED."
    return 1
  IO.println "  Status: ALL STANDALONE KERNEL PROOFS, MODULES, AND AXIOM INVARIANTS VERIFIED."
  return 0
