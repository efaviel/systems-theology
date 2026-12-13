import Lean
import DDF.Kernel.ConclusionSchema
import DDF.Kernel.PhilologySchema
import DDF.Kernel.PhilologyLattice
import DDF.Kernel.ReadingBridge
import DDF.Kernel.RenderHelpers
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Meta.TarjanAxiomAudit

/-!
# Runtime Environment Theorem, Signature, Proof-DAG, and Axiom Auditor for `ddf_compile`

When the compiler builds reports, scorecards, and JSON manifests, it never trusts
hand-typed summaries or unverified theorem names on faith. Instead, this module
uses Lean 4 runtime reflection to inspect every `ConclusionEntry.leanDeclaration`,
every `PhilologicalDossier.formalWitnessTheorem`, and every auxiliary witness
theorem directly inside Lean's compiled `Environment`.

Specifically, every audited declaration must pass five mechanical checks:
1. **Strict theorem enforcement (`ConstantInfo.thmInfo` only):** A declaration
   must exist in the compiled environment and be a genuine proved theorem.
   Definitions (`defnInfo`), opaque constants, axioms (`axiomInfo`), and
   inductive types are rejected so a non-proof can never masquerade as a proved
   result.
2. **Zero `sorryAx` and zero custom axioms:** `Lean.collectAxioms` recursively
   walks the entire proof term and rejects any dependency outside Lean 4's three
   standard logical foundations `{propext, Classical.choice, Quot.sound}`.
3. **Strict pretty-printed kernel type signatures (`prettyPrintTypeChecked`):**
   Calls `Lean.PrettyPrinter.ppExpr` directly with explicit pinned formatting
   options (`pp.unicode.fun = true`, `pp.proofs = false`, `pp.notation = false`,
   `pp.coercions = false`, `pp.rawOnError = false`) against
   `env.setExporting false` and fails loudly if formatting throws or emits any
   diagnostic string, preventing broken signatures from entering compiled JSON.
4. **Private-aware pruned kernel proof dependency graph (`verifiedLeanProofDeps`):**
   Traverses pruned `.thmInfo` proof terms (`pruneDeadLetsAndElims`) across both
   public and private `DDF.*` declarations (`isOwnedDDFConst`, stripping
   `_private` prefixes via `privateToUserName`) so live private-theorem helper
   chains remain connected while type/definition ghost edges are separated into
   `verifiedStructuralDeps`.
5. **Three-bucket Stage 1 philological flip partitioning and uninflated telemetry:**
   Separates `flipsUnderReadings` into disjoint `liveFlips` (reviewed admissible
   or registered non-text), `philologicallyClosedFlips` (ruled out), and
   `unreviewedFlips` (absent from dossiers or unregistered) using
   `classifyReadingsThreeBuckets`, computes uninflated source/conclusion
   statistics in `buildStats`, and checks rendered output text for forbidden
   em-dash tokens and pretty-printer diagnostics.
-/

namespace DDF.Kernel.EnvAuditor

open Lean
open DDF.Sources
open DDF.Kernel.PhilologyLattice
open DDF.Kernel.Render
open DDF.Meta.KernelHygieneAndVacuityAudit (isOwnedDDFConst pruneDeadLetsAndElims)
open DDF.Meta.TarjanAxiomAudit
  (AxiomSet TarjanState collectTarjan addAxiomName mergeAxiomSet unresolvedNameDefect
   lookupDirectDepsAndAxiom)

/-- Shared single-pass Tarjan SCC and owned `DDF.*` dependency state threaded
across all `ddf_compile` audits so every reachable kernel constant (including
large combinatorial certificates) is scanned at most once across philology
witnesses, named witnesses, and all registered conclusions. -/
structure EnvAuditState where
  tarjan : TarjanState := TarjanState.withCapacity 262144
  rawDdfDeps : Std.HashMap Name (Array Name) := Std.HashMap.emptyWithCapacity 65536
  revDdfAdj : Std.HashMap Name (Array Name) := Std.HashMap.emptyWithCapacity 65536

/-- Preallocated empty `EnvAuditState` suitable for a full `ddf_compile` run. -/
def EnvAuditState.empty : EnvAuditState := {}

/-- Explicit call-stack frame for total iterative Tarjan SCC traversal (zero
`partial` or `opaque` declarations, compliant with `DDF.Audit` kernel hygiene). -/
private structure TarjanFrame where
  node : Name
  idx : Nat
  deps : Array Name
  pos : Nat
  low : Nat
  acc : AxiomSet
  deriving Inhabited

/-- Single-pass iterative Tarjan SCC transitive axiom collector that
simultaneously records direct owned `DDF.*` forward and reverse edges for every
visited owned constant. Runs the exact same Tarjan SCC lowlink and fail-closed
unresolved-name semantics as `DDF.Meta.TarjanAxiomAudit.collectTarjan` without
using `partial def`, eliminating the separate whole-environment rescan. -/
private def collectTarjanRecordingDdf (fullEnv : Environment) (root : Name)
    (initSt : EnvAuditState) : AxiomSet × EnvAuditState := Id.run do
  let mut nextIdx := initSt.tarjan.nextIdx
  let mut indices := initSt.tarjan.indices
  let mut sccStack := initSt.tarjan.stack
  let mut done := initSt.tarjan.done
  let mut unresolved := initSt.tarjan.unresolved
  let mut rawDdf := initSt.rawDdfDeps
  let mut revAdj := initSt.revDdfAdj

  if (fullEnv.find? root).isNone then
    if !unresolved.contains root then
      unresolved := unresolved.push root
    return ((0, #[unresolvedNameDefect root]),
      ⟨⟨nextIdx, indices, sccStack, done, unresolved⟩, rawDdf, revAdj⟩)

  if let some res := done.get? root then
    return (res, ⟨⟨nextIdx, indices, sccStack, done, unresolved⟩, rawDdf, revAdj⟩)

  let some (rootIsAx, rootDeps) := lookupDirectDepsAndAxiom fullEnv root
    | do
      if !unresolved.contains root then
        unresolved := unresolved.push root
      return ((0, #[unresolvedNameDefect root]),
        ⟨⟨nextIdx, indices, sccStack, done, unresolved⟩, rawDdf, revAdj⟩)

  let rootIdx := nextIdx
  nextIdx := nextIdx + 1
  indices := indices.insert root rootIdx
  sccStack := sccStack.push root
  if isOwnedDDFConst root then
    let ddfDeps := rootDeps.filter isOwnedDDFConst
    rawDdf := rawDdf.insert root ddfDeps
    for dep in ddfDeps do
      if dep != root then
        revAdj := revAdj.alter dep fun
          | some arr => some (arr.push root)
          | none => some #[root]

  let rootInitAcc : AxiomSet := if rootIsAx then addAxiomName (0, #[]) root else (0, #[])
  let mut callStack : Array TarjanFrame := #[{
    node := root, idx := rootIdx, deps := rootDeps, pos := 0, low := rootIdx, acc := rootInitAcc
  }]
  let mut rootRes : AxiomSet := rootInitAcc

  while !callStack.isEmpty do
    let f := callStack.back!
    callStack := callStack.pop
    if h : f.pos < f.deps.size then
      let dep := f.deps[f.pos]
      let nextPos := f.pos + 1
      if (fullEnv.find? dep).isNone then
        if !unresolved.contains dep then
          unresolved := unresolved.push dep
        let acc' := mergeAxiomSet f.acc (0, #[unresolvedNameDefect dep])
        callStack := callStack.push { f with pos := nextPos, acc := acc' }
      else
        match done.get? dep with
        | some res =>
          let acc' := mergeAxiomSet f.acc res
          callStack := callStack.push { f with pos := nextPos, acc := acc' }
        | none =>
          match indices.get? dep with
          | some depIdx =>
            let low' := if depIdx < f.low then depIdx else f.low
            callStack := callStack.push { f with pos := nextPos, low := low' }
          | none =>
            match lookupDirectDepsAndAxiom fullEnv dep with
            | none =>
              if !unresolved.contains dep then
                unresolved := unresolved.push dep
              let acc' := mergeAxiomSet f.acc (0, #[unresolvedNameDefect dep])
              callStack := callStack.push { f with pos := nextPos, acc := acc' }
            | some (depIsAx, depDeps) =>
              let dIdx := nextIdx
              nextIdx := nextIdx + 1
              indices := indices.insert dep dIdx
              sccStack := sccStack.push dep
              if isOwnedDDFConst dep then
                let ddfDeps := depDeps.filter isOwnedDDFConst
                rawDdf := rawDdf.insert dep ddfDeps
                for d2 in ddfDeps do
                  if d2 != dep then
                    revAdj := revAdj.alter d2 fun
                      | some arr => some (arr.push dep)
                      | none => some #[dep]
              let dInitAcc : AxiomSet := if depIsAx then addAxiomName (0, #[]) dep else (0, #[])
              callStack := callStack.push { f with pos := nextPos }
              callStack := callStack.push {
                node := dep, idx := dIdx, deps := depDeps, pos := 0, low := dIdx, acc := dInitAcc
              }
    else
      if f.low == f.idx then
        while !sccStack.isEmpty do
          let w := sccStack.back!
          sccStack := sccStack.pop
          done := done.insert w f.acc
          if w == f.node then
            break
      if !callStack.isEmpty then
        let parent := callStack.back!
        callStack := callStack.pop
        let pLow := if f.low < parent.low then f.low else parent.low
        let pAcc := mergeAxiomSet parent.acc f.acc
        callStack := callStack.push { parent with low := pLow, acc := pAcc }
      else
        rootRes := f.acc

  return (rootRes, ⟨⟨nextIdx, indices, sccStack, done, unresolved⟩, rawDdf, revAdj⟩)

/-- Compute the exact set of owned `DDF.*` constants in the forward cone of
`entries` that can reach at least one registered conclusion declaration, using
the reverse adjacency map already populated during `collectTarjanRecordingDdf`. -/
private def computeConclusionReachableFromRevAdj
    (revAdj : Std.HashMap Name (Array Name)) (entries : List ConclusionEntry) :
    Std.HashSet Name := Id.run do
  let mut canReach : Std.HashSet Name := Std.HashSet.emptyWithCapacity 16384
  let mut stack : Array Name := #[]
  for e in entries do
    if !canReach.contains e.leanDeclaration then
      canReach := canReach.insert e.leanDeclaration
      stack := stack.push e.leanDeclaration
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    for parent in revAdj.getD cur #[] do
      if !canReach.contains parent then
        canReach := canReach.insert parent
        stack := stack.push parent
  return canReach

/-- Expand a canonical `TarjanAxiomAudit.AxiomSet` (bitmask of `{propext,
Classical.choice, Quot.sound}` plus any forbidden axiom names) into an exact
`Array Name` for reporting and profile classification. -/
private def axiomSetToArray (ax : AxiomSet) : Array Name := Id.run do
  let mut out : Array Name := #[]
  if (ax.1 &&& 1) != 0 then out := out.push ``propext
  if (ax.1 &&& 2) != 0 then out := out.push ``Classical.choice
  if (ax.1 &&& 4) != 0 then out := out.push ``Quot.sound
  return out ++ ax.2

/-- The only axioms permitted anywhere in the proof tree of an audited theorem:
Lean 4's three standard logical foundations (`propext` for propositional
extensionality, `Classical.choice` for classical choice, and `Quot.sound` for
quotient soundness). Any use of `sorryAx` or a custom `axiom` declaration fails
the audit immediately. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Lightweight read-only environment monad used to run `Lean.collectAxioms`
purely against an immutable compiled `Environment` snapshot. -/
private abbrev EnvReader := ReaderT Environment Id

-- Read-only `MonadEnv` instance: exposes the compiled `Environment` to
-- `Lean.collectAxioms` while discarding any state-modification request.
private instance : MonadEnv EnvReader where
  getEnv := read
  modifyEnv _ := pure ()

/-- Resolve the defining Lean module name (for example `DDF.Kernel.LogicEngine`)
for a constant in `env`. Returns `"local"` if the constant was elaborated in the
current environment rather than imported from a `.olean` module, or `"unknown"`
if the module index is out of bounds. -/
def definingModuleName (env : Environment) (decl : Name) : String :=
  match env.getModuleIdxFor? decl with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      toString env.header.moduleNames[idx.toNat]
    else
      "unknown"
  | none => "local"

/-- Collect every owned `DDF.*` constant (both public and `private`, resolved
via `isOwnedDDFConst`) directly referenced in the pruned proof body of a theorem
(`.thmInfo`). Pruning dead `let`/`have` bindings and unused single-constructor
eliminators via `pruneDeadLetsAndElims` prevents dead-binder ghost edges while
preserving real private-theorem helper paths (such as `K.MND.013 -> private
embodiment_exists -> K.BIO.003` and `K.PER.047 -> K.INS.010`). -/
private def directUsedProofConsts (fullEnv : Environment) (c : Name) : Array Name :=
  match fullEnv.find? c with
  | some (.thmInfo v) =>
    let val := pruneDeadLetsAndElims fullEnv v.value
    val.getUsedConstants.filter isOwnedDDFConst
  | _ => #[]

/-- Collect owned `DDF.*` constants (public and `private`) referenced across
theorem proof values plus supporting definitions, opaque constants, inductives,
constructors, and recursors for the separate `verifiedStructuralDeps` audit. -/
private def directUsedStructuralConsts (fullEnv : Environment) (c : Name) : Array Name :=
  let raw := match fullEnv.find? c with
    | some (.thmInfo v) => (pruneDeadLetsAndElims fullEnv v.value).getUsedConstants
    | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.inductInfo v) => v.type.getUsedConstants
    | some (.ctorInfo v) => v.type.getUsedConstants
    | some (.recInfo v) => v.type.getUsedConstants
    | _ => #[]
  raw.filter isOwnedDDFConst

/-- Per-run memoization cache for pruned `DDF.*` proof-body and structural
constant lists so shared helper theorems are pruned at most once across all
audited conclusions. -/
private structure DepWalkCache where
  proofMap : Std.HashMap Name (Array Name) := {}
  structMap : Std.HashMap Name (Array Name) := {}

/-- Memoized lookup for `directUsedProofConsts`. -/
private def cachedUsedProofConsts (fullEnv : Environment) (cache : DepWalkCache)
    (c : Name) : Array Name × DepWalkCache :=
  match cache.proofMap.get? c with
  | some arr => (arr, cache)
  | none =>
    let arr := directUsedProofConsts fullEnv c
    (arr, { cache with proofMap := cache.proofMap.insert c arr })

/-- Memoized lookup for `directUsedStructuralConsts`, reusing any already-pruned
`.thmInfo` entry from `cache.proofMap`. -/
private def cachedUsedStructuralConsts (fullEnv : Environment) (cache : DepWalkCache)
    (c : Name) : Array Name × DepWalkCache :=
  match cache.structMap.get? c with
  | some arr => (arr, cache)
  | none =>
    match fullEnv.find? c with
    | some (.thmInfo _) =>
      let (arr, cache') := cachedUsedProofConsts fullEnv cache c
      (arr, { cache' with structMap := cache'.structMap.insert c arr })
    | _ =>
      let arr := directUsedStructuralConsts fullEnv c
      (arr, { cache with structMap := cache.structMap.insert c arr })

/-- Extract the nearest registered conclusion IDs reachable from `startDecl` along
pruned `.thmInfo` proof-value dependencies across both public and private `DDF.*`
theorems (zero definition/type ghost edges), updating `cache` in place. -/
private def extractNearestProofDeps (fullEnv : Environment)
    (rawDdfDeps : Std.HashMap Name (Array Name))
    (canReachConst : Std.HashSet Name)
    (declToIds : Std.HashMap Name (List String)) (selfId : String)
    (startDecl : Name) (cache : DepWalkCache) : List String × DepWalkCache := Id.run do
  let startRaw := rawDdfDeps.getD startDecl #[]
  if !startRaw.any (fun d => d != startDecl && canReachConst.contains d) then
    return ([], cache)
  let mut depCache := cache
  let mut visited : Std.HashSet Name := ({} : Std.HashSet Name).insert startDecl
  let (initStack, depCache1) := cachedUsedProofConsts fullEnv depCache startDecl
  depCache := depCache1
  let mut stack : Array Name := initStack
  let mut found : Array String := #[]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if !visited.contains cur then
      visited := visited.insert cur
      match declToIds.get? cur with
      | some cids =>
        for cid in cids do
          if cid != selfId && !found.contains cid then
            found := found.push cid
      | none =>
        if canReachConst.contains cur then
          let (nxts, depCache') := cachedUsedProofConsts fullEnv depCache cur
          depCache := depCache'
          for nxt in nxts do
            if !visited.contains nxt then
              stack := stack.push nxt
  return (found.toList.mergeSort (· ≤ ·), depCache)

/-- Extract additional nearest registered conclusion IDs reachable only via
supporting definitions/inductives/structures (excluding edges already present in
`verifiedLeanProofDeps`), keeping structural dependencies transparently separate
from pure theorem-to-theorem proof dependencies. -/
private def extractNearestStructuralDeps (fullEnv : Environment)
    (rawDdfDeps : Std.HashMap Name (Array Name))
    (canReachConst : Std.HashSet Name)
    (declToIds : Std.HashMap Name (List String)) (selfId : String)
    (proofDeps : List String) (startDecl : Name)
    (cache : DepWalkCache) : List String × DepWalkCache := Id.run do
  let startRaw := rawDdfDeps.getD startDecl #[]
  if !startRaw.any (fun d => d != startDecl && canReachConst.contains d) then
    return ([], cache)
  let mut depCache := cache
  let mut visited : Std.HashSet Name := ({} : Std.HashSet Name).insert startDecl
  let (initStack, depCache1) := cachedUsedStructuralConsts fullEnv depCache startDecl
  depCache := depCache1
  let mut stack : Array Name := initStack
  let mut found : Array String := #[]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if !visited.contains cur then
      visited := visited.insert cur
      match declToIds.get? cur with
      | some cids =>
        for cid in cids do
          if cid != selfId && !proofDeps.contains cid && !found.contains cid then
            found := found.push cid
      | none =>
        if canReachConst.contains cur then
          let (nxts, depCache') := cachedUsedStructuralConsts fullEnv depCache cur
          depCache := depCache'
          for nxt in nxts do
            if !visited.contains nxt then
              stack := stack.push nxt
  return (found.toList.mergeSort (· ≤ ·), depCache)

/-- Collapse newlines, tabs, and repeated spaces in a pretty-printed Lean type
signature into a single clean line safe for Markdown tables and JSON fields.
Also breaks up any accidental triple-hyphen sequence so rendered signatures stay
compliant with the repository punctuation policy. -/
private def normalizeSignature (raw : String) : String :=
  let noCr := raw.replace "\r" " "
  let noNl := noCr.replace "\n" " "
  let noTab := noNl.replace "\t" " "
  let parts := (noTab.splitOn " ").filter fun s => !s.isEmpty
  let joined := String.intercalate " " parts
  -- Guard against rare triple-hyphen sequences inside rendered signatures
  joined.replace ("-" ++ "-" ++ "-") "- -"

/-- ASCII uppercase-to-lowercase conversion for single-pass UTF-8 byte scans. -/
private def asciiLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- Check whether `bs` matches `pat` starting at byte index `i` (optionally
ASCII case-insensitive), allocating zero intermediate strings. -/
private def matchBytesAt (bs : ByteArray) (i : Nat) (pat : ByteArray)
    (caseInsensitive : Bool := false) : Bool := Id.run do
  if i + pat.size > bs.size then return false
  for j in [:pat.size] do
    let a := bs.get! (i + j)
    let a' := if caseInsensitive then asciiLowerByte a else a
    if a' != pat.get! j then return false
  return true

/-- True iff `s` contains any Lean pretty-printer diagnostic error marker
(such as `"failed to pretty print"` or `"pp.rawOnError"`). Implemented as a
single-pass O(N) raw UTF-8 byte scan so multi-megabyte rendered artifacts check
in milliseconds with zero intermediate string splitting. -/
def hasPrettyPrinterDiagnostic (s : String) : Bool := Id.run do
  let bs := s.toUTF8
  let pat1 := "failed to pretty print".toUTF8
  let pat2 := "pp.rawOnError".toUTF8
  for i in [:bs.size] do
    let b := bs.get! i
    if b == 102 && matchBytesAt bs i pat1 false then
      return true
    if b == 112 && matchBytesAt bs i pat2 false then
      return true
  return false

/-- Checked kernel type-signature pretty-printer invoking `PrettyPrinter.ppExpr`
directly (which throws on failure instead of silently swallowing errors into
diagnostic strings like `Meta.ppExpr` / `ppExprWithInfos`). Uses explicit pinned
options (`pp.unicode.fun = true`, `pp.proofs = false`, `pp.notation = false`,
`pp.coercions = false`, `pp.rawOnError = false`) against `env.setExporting false`
so rational and numeric signatures render cleanly under `loadExts := false`, and
returns `.error` if formatting throws, produces empty output, or emits any
pretty-printer diagnostic string. -/
def prettyPrintTypeChecked (env : Environment) (decl : Name) (ty : Expr) :
    IO (Except String String) := do
  let fullEnv := env.setExporting false
  let coreCtx : Core.Context := {
    fileName := "<ddf_compile>"
    fileMap := FileMap.ofString ""
    options := Options.empty
      |>.setBool `pp.unicode.fun true
      |>.setBool `pp.proofs false
      |>.setBool `pp.notation false
      |>.setBool `pp.coercions false
      |>.setBool `pp.rawOnError false
  }
  let coreState : Core.State := { env := fullEnv }
  try
    let (fmt, _) ← (Meta.MetaM.run' (PrettyPrinter.ppExpr ty)).toIO coreCtx coreState
    let sig := normalizeSignature (fmt.pretty 10000)
    if sig.isEmpty then
      return .error s!"Empty pretty-printed type signature for `{decl}`."
    else if hasPrettyPrinterDiagnostic sig then
      return .error s!"Pretty-printer diagnostic emitted for `{decl}`: {sig}"
    else
      return .ok sig
  catch e =>
    return .error s!"Failed to pretty-print type signature for `{decl}`: {e}"

/-- Strict wrapper over `prettyPrintTypeChecked` that throws `IO.userError` on
failure rather than silently falling back to raw or diagnostic text. -/
def prettyPrintType (env : Environment) (decl : Name) (ty : Expr) : IO String := do
  match ← prettyPrintTypeChecked env decl ty with
  | .ok sig => return sig
  | .error msg => throw (IO.userError msg)

/-- Intermediate record produced during Phase 1 (single-pass Tarjan axiom audit
and type-signature pretty-printing) before Phase 2 extracts pruned proof and
structural edges using the reverse adjacency graph built in Phase 1. -/
private structure PendingAuditedConclusion where
  entry : ConclusionEntry
  moduleName : String
  axiomProfile : String
  usedAxioms : List String
  leanTypeSignature : String

/-- Stateful single-pass conclusion auditor sharing `EnvAuditState` across
compiler stages so every reachable kernel constant is scanned at most once. -/
def auditConclusionsWithState (env : Environment) (entries : List ConclusionEntry)
    (dossiers : List PhilologicalDossier) (st : EnvAuditState) :
    IO (Except (Array String) (List AuditedConclusion) × EnvAuditState) := do
  let fullEnv := env.setExporting false
  let mut declToIds : Std.HashMap Name (List String) := {}
  for e in entries do
    let prev := declToIds.getD e.leanDeclaration []
    declToIds := declToIds.insert e.leanDeclaration (prev ++ [e.id])

  let mut errs : Array String := #[]
  let mut pending : Array PendingAuditedConclusion := Array.mkEmpty entries.length
  let mut auditSt : EnvAuditState := st
  for entry in entries do
    let decl := entry.leanDeclaration
    match fullEnv.find? decl with
    | none =>
      errs := errs.push s!"Conclusion {entry.id}: declaration `{decl}` not found in compiled Lean environment."
    | some info =>
      match info with
      | .thmInfo v =>
        let (axSet, auditSt') := collectTarjanRecordingDdf fullEnv decl auditSt
        auditSt := auditSt'
        let used : Array Name := axiomSetToArray axSet
        let bad := used.filter (fun ax => !allowedAxioms.contains ax)
        if !bad.isEmpty then
          let badStr := String.intercalate ", " (bad.toList.map toString)
          errs := errs.push s!"Conclusion {entry.id} (`{decl}`): disallowed axiom(s): {badStr}."
        else
          let profile :=
            if used.isEmpty then "pure"
            else if used.contains ``Classical.choice then "Classical"
            else "propext/Quot"
          let modName := definingModuleName fullEnv decl
          match ← prettyPrintTypeChecked fullEnv decl v.type with
          | .error sigErr =>
            errs := errs.push s!"Conclusion {entry.id}: {sigErr}"
          | .ok tySig =>
            pending := pending.push {
              entry := entry
              moduleName := modName
              axiomProfile := profile
              usedAxioms := used.toList.map toString
              leanTypeSignature := tySig
            }
      | _ =>
        errs := errs.push s!"Conclusion {entry.id}: declaration `{decl}` is not a proved theorem (`thmInfo`)."
  if !errs.isEmpty then
    return (.error errs, auditSt)

  let canReachConst := computeConclusionReachableFromRevAdj auditSt.revDdfAdj entries
  let mut depCache : DepWalkCache := {}
  let mut audited : Array AuditedConclusion := Array.mkEmpty pending.size
  for p in pending do
    let entry := p.entry
    let decl := entry.leanDeclaration
    let (proofDeps, depCache1) := extractNearestProofDeps fullEnv auditSt.rawDdfDeps canReachConst declToIds entry.id decl depCache
    let (structDeps, depCache2) := extractNearestStructuralDeps fullEnv auditSt.rawDdfDeps canReachConst declToIds entry.id proofDeps decl depCache1
    depCache := depCache2
    let bucketPart : PhilologyThreeBucketPartition :=
      if entry.flipsUnderReadings.isEmpty then
        { admissible := [], ruledOut := [], unreviewed := [] }
      else classifyReadingsThreeBuckets dossiers entry.flipsUnderReadings
    audited := audited.push {
      entry := entry
      moduleName := p.moduleName
      axiomProfile := p.axiomProfile
      usedAxioms := p.usedAxioms
      isTheorem := true
      leanTypeSignature := p.leanTypeSignature
      verifiedLeanProofDeps := proofDeps
      verifiedStructuralDeps := structDeps
      liveFlips := bucketPart.admissible
      philologicallyClosedFlips := bucketPart.ruledOut
      unreviewedFlips := bucketPart.unreviewed
    }
  return (.ok audited.toList, auditSt)

/-- Audit every `ConclusionEntry` in `entries` against the compiled `Environment`. -/
def auditConclusions (env : Environment) (entries : List ConclusionEntry)
    (dossiers : List PhilologicalDossier) :
    IO (Except (Array String) (List AuditedConclusion)) := do
  let (res, _) ← auditConclusionsWithState env entries dossiers EnvAuditState.empty
  return res

/-- Stateful philology witness auditor sharing `EnvAuditState` across compiler stages. -/
def auditPhilologyWitnessesWithState (env : Environment) (dossiers : List PhilologicalDossier)
    (st : EnvAuditState) :
    IO (Except (Array String) (List AuditedPhilologyDossier) × EnvAuditState) := do
  let fullEnv := env.setExporting false
  let mut errs : Array String := #[]
  let mut out : Array AuditedPhilologyDossier := Array.mkEmpty dossiers.length
  let mut auditSt : EnvAuditState := st
  for d in dossiers do
    let decl := d.formalWitnessTheorem
    match fullEnv.find? decl with
    | none =>
      errs := errs.push s!"Philology dossier {d.dossierId}: witness `{decl}` not found in compiled Lean environment."
    | some info =>
      match info with
      | .thmInfo v =>
        let (axSet, auditSt') := collectTarjanRecordingDdf fullEnv decl auditSt
        auditSt := auditSt'
        let used : Array Name := axiomSetToArray axSet
        let bad := used.filter (fun ax => !allowedAxioms.contains ax)
        if !bad.isEmpty then
          let badStr := String.intercalate ", " (bad.toList.map toString)
          errs := errs.push s!"Philology dossier {d.dossierId} (`{decl}`): disallowed axiom(s): {badStr}."
        else
          let profile :=
            if used.isEmpty then "pure"
            else if used.contains ``Classical.choice then "Classical"
            else "propext/Quot"
          let modName := definingModuleName fullEnv decl
          match ← prettyPrintTypeChecked fullEnv decl v.type with
          | .error sigErr =>
            errs := errs.push s!"Philology dossier {d.dossierId}: {sigErr}"
          | .ok tySig =>
            out := out.push {
              dossier := d
              witnessModuleName := modName
              witnessTypeSignature := tySig
              witnessAxiomProfile := profile
            }
      | _ =>
        errs := errs.push s!"Philology dossier {d.dossierId}: witness `{decl}` is not a proved theorem (`thmInfo`)."
  if !errs.isEmpty then
    return (.error errs, auditSt)
  return (.ok out.toList, auditSt)

/-- Audit every `PhilologicalDossier.formalWitnessTheorem` in `dossiers` against
the compiled `Environment`. Applies the exact same strict bar as `auditConclusions`
(existence, `.thmInfo` only, zero `sorryAx`, allowed standard axioms only,
defining module resolution, and live pretty-printed type signature) so Stage 1
philology witnesses cannot drift out of sync with Lean. -/
def auditPhilologyWitnesses (env : Environment) (dossiers : List PhilologicalDossier) :
    IO (Except (Array String) (List AuditedPhilologyDossier)) := do
  let (res, _) ← auditPhilologyWitnessesWithState env dossiers EnvAuditState.empty
  return res

/-- Preserve first-seen order while removing duplicate `Lean.Name` entries in O(N). -/
private def dedupNamesLocal (xs : List Name) : List Name := Id.run do
  let mut seen : Std.HashSet Name := Std.HashSet.emptyWithCapacity xs.length
  let mut out : Array Name := Array.mkEmpty xs.length
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

/-- Stateful auxiliary witness theorem auditor sharing `EnvAuditState` across compiler stages. -/
def auditNamedTheoremsWithState (env : Environment) (label : String) (names : List Name)
    (st : EnvAuditState) :
    IO (Except (Array String) (List AuditedNamedWitness) × EnvAuditState) := do
  let fullEnv := env.setExporting false
  let uniqueSorted := (dedupNamesLocal names).mergeSort (fun a b => toString a ≤ toString b)
  let mut errs : Array String := #[]
  let mut out : Array AuditedNamedWitness := Array.mkEmpty uniqueSorted.length
  let mut auditSt : EnvAuditState := st
  for decl in uniqueSorted do
    match fullEnv.find? decl with
    | none =>
      errs := errs.push s!"{label}: witness `{decl}` not found in compiled Lean environment."
    | some info =>
      match info with
      | .thmInfo v =>
        let (axSet, auditSt') := collectTarjanRecordingDdf fullEnv decl auditSt
        auditSt := auditSt'
        let used : Array Name := axiomSetToArray axSet
        let bad := used.filter (fun ax => !allowedAxioms.contains ax)
        if !bad.isEmpty then
          let badStr := String.intercalate ", " (bad.toList.map toString)
          errs := errs.push s!"{label} (`{decl}`): disallowed axiom(s): {badStr}."
        else
          let profile :=
            if used.isEmpty then "pure"
            else if used.contains ``Classical.choice then "Classical"
            else "propext/Quot"
          let modName := definingModuleName fullEnv decl
          match ← prettyPrintTypeChecked fullEnv decl v.type with
          | .error sigErr =>
            errs := errs.push s!"{label}: {sigErr}"
          | .ok tySig =>
            out := out.push {
              name := decl
              moduleName := modName
              leanTypeSignature := tySig
              axiomProfile := profile
              usedAxioms := used.toList.map toString
            }
      | _ =>
        errs := errs.push s!"{label}: witness `{decl}` is not a proved theorem (`thmInfo`)."
  if !errs.isEmpty then
    return (.error errs, auditSt)
  return (.ok out.toList, auditSt)

/-- Audit an arbitrary list of auxiliary witness theorem names (such as Stage 3
worldview witnesses or profile evaluator witness theorems) against the compiled
`Environment`. Deduplicates and sorts the names deterministically, then enforces
existence, strict `.thmInfo` status, zero `sorryAx`, allowed standard axioms
only, and live pretty-printed kernel type signatures. -/
def auditNamedTheorems (env : Environment) (label : String) (names : List Name) :
    IO (Except (Array String) (List AuditedNamedWitness)) := do
  let (res, _) ← auditNamedTheoremsWithState env label names EnvAuditState.empty
  return res

/-- Deduplicate a list of strings while preserving first-seen order in O(N). -/
private def dedupStrings (xs : List String) : List String := Id.run do
  let mut seen : Std.HashSet String := Std.HashSet.emptyWithCapacity xs.length
  let mut out : Array String := Array.mkEmpty xs.length
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

/-- Deduplicate a list of Lean declaration names while preserving order in O(N). -/
private def dedupNames (xs : List Name) : List Name :=
  dedupNamesLocal xs

/-- Compute strictly uninflated compilation statistics for build reports and
machine-readable manifests. Deliberately separates categories that could
otherwise be conflated:
- Deep Tier-1 sources (scripture, empirical, empirical with quantitative bounds,
  historical, formal premises) vs. separate reference-archive entries;
- Direct-evidence source bindings vs. thematic-only parallel bindings;
- Substantive domain results vs. record checks vs. kernel meta/infrastructure
  theorems, alongside distinct primary theorem counts;
- Pure-logic vs. `propext/Quot` vs. `Classical` axiom footprints;
- Author-declared conceptual dependency edges vs. kernel-verified Lean proof
  edges extracted from `Expr.getUsedConstants`;
- Stage 1 philology verdict totals, separating registered ruled-out readings
  from unlinked ruled-out readings and total philologically closed flips. -/
def buildStats (sources : List SourceRecord) (readings : List ReadingOption)
    (audited : List AuditedConclusion) (profiles : List ProfileEvaluation)
    (sensitivity : List SensitivityRow) (dossiers : List PhilologicalDossier) : CompileStats :=
  let deep := sources.filter SourceRecord.isDeepTier1
  let arch := sources.filter fun s => !s.isDeepTier1
  let empDeep := deep.filter fun s => s.kind == .empirical
  let allBindings := audited.flatMap fun ac => ac.entry.sourceBindings
  let directBindings := allBindings.filter fun b => b.kind.isDirectEvidence
  let formalPremiseBindings := allBindings.filter fun b => b.kind.isFormalPremise
  let thematicBindings := allBindings.filter fun b => b.kind == .thematicParallel
  let boundSrcs := dedupStrings <| allBindings.map fun b => b.sourceId
  let directSrcs := dedupStrings <| directBindings.map fun b => b.sourceId
  let proofBearingSrcs := dedupStrings <| (allBindings.filter fun b => b.kind.isProofBearing).map fun b => b.sourceId
  let thematicOnlySrcs := boundSrcs.filter fun sid => !proofBearingSrcs.contains sid
  let philSrcs := dedupStrings <| dossiers.flatMap fun d => d.sourceIds
  let totalKernelSrcs := dedupStrings (boundSrcs ++ philSrcs)
  let boundReads := dedupStrings <| audited.flatMap fun ac =>
    (ac.entry.sourceBindings.flatMap fun b => b.readingIds) ++ ac.entry.flipsUnderReadings
  let distinctThms := dedupNames <| audited.map fun ac => ac.entry.leanDeclaration
  let conceptualEdges := audited.foldl (init := 0) fun acc ac => acc + ac.entry.dependsOn.length
  let proofEdges := audited.foldl (init := 0) fun acc ac => acc + ac.verifiedLeanProofDeps.length
  let structuralEdges := audited.foldl (init := 0) fun acc ac => acc + ac.verifiedStructuralDeps.length
  let regRuledOut := dossiers.foldl (init := 0) fun acc d =>
    acc + (d.readingVerdicts.filter fun v => v.status == .linguisticallyRuledOut && v.readingId?.isSome).length
  let unlinkedRuledOut := dossiers.foldl (init := 0) fun acc d =>
    acc + (d.readingVerdicts.filter fun v => v.status == .linguisticallyRuledOut && v.readingId?.isNone).length
  let closedFlipsTotal := audited.foldl (init := 0) fun acc ac => acc + ac.philologicallyClosedFlips.length
  let unreviewedFlipsTotal := audited.foldl (init := 0) fun acc ac => acc + ac.unreviewedFlips.length
  { leanVersion := Lean.versionString
    deepSources := deep.length
    scriptureSources := (deep.filter fun s => s.kind == .scripture).length
    empiricalSources := empDeep.length
    empiricalWithBounds := (empDeep.filter SourceRecord.hasQuantitativeBounds).length
    historicalSources := (deep.filter fun s => s.kind == .historical).length
    premiseSources := (deep.filter fun s => s.kind == .formalPremise).length
    distinctBoundSources := boundSrcs.length
    distinctDirectEvidenceSources := directSrcs.length
    distinctThematicOnlySources := thematicOnlySrcs.length
    distinctPhilologyBoundSources := philSrcs.length
    distinctTotalKernelSources := totalKernelSrcs.length
    directEvidenceBindingCount := directBindings.length
    formalPremiseBindingCount := formalPremiseBindings.length
    thematicParallelBindingCount := thematicBindings.length
    archiveSources := arch.length
    archiveScriptureSources := (arch.filter fun s => s.kind == .archiveScripture).length
    archiveLiteratureSources := (arch.filter fun s => s.kind == .archiveLiterature).length
    totalReadings := readings.length
    contestedReadings := (readings.filter fun r => r.isContested).length
    distinctBoundReadings := boundReads.length
    primaryBridgeCount := DDF.Kernel.ReadingBridge.primaryToPremiseBridge.length
    totalConclusions := audited.length
    substantiveConclusions := (audited.filter fun a => a.entry.effectiveRole == .substantiveResult).length
    recordCheckConclusions := (audited.filter fun a => a.entry.effectiveRole == .recordCheck).length
    domainConclusions := (audited.filter fun a => a.entry.effectiveRole != .kernelMeta).length
    kernelMetaConclusions := (audited.filter fun a => a.entry.effectiveRole == .kernelMeta).length
    distinctPrimaryTheorems := distinctThms.length
    pureLogicConclusions := (audited.filter fun a => a.axiomProfile == "pure").length
    propQuotConclusions := (audited.filter fun a => a.axiomProfile == "propext/Quot").length
    classicalConclusions := (audited.filter fun a => a.axiomProfile == "Classical").length
    declaredConceptualEdges := conceptualEdges
    verifiedLeanProofEdges := proofEdges
    verifiedStructuralEdges := structuralEdges
    profileCount := profiles.length
    sensitivityCount := sensitivity.length
    philologyDossiers := dossiers.length
    philologyRuledOut := countPhilologyStatus dossiers .linguisticallyRuledOut
    philologyRegisteredRuledOut := regRuledOut
    philologyUnlinkedRuledOut := unlinkedRuledOut
    philologyConstrained := countPhilologyStatus dossiers .linguisticallyConstrained
    philologyAdmissible := countPhilologyStatus dossiers .linguisticallyAdmissible
    philologicallyClosedFlipsTotal := closedFlipsTotal
    philologyUnreviewedFlipsTotal := unreviewedFlipsTotal }

/-- Verify whether rendered output text contains any forbidden em-dash sequence:
- Unicode U+2014 (UTF-8 bytes `0xE2 0x80 0x94`),
- named HTML entity (case-insensitive),
- decimal HTML numeric character reference with optional leading zeros (`&#0*8212;`),
- hexadecimal HTML numeric character reference with optional leading zeros (`&#[xX]0*2014;`),
- three consecutive hyphens (`0x2D 0x2D 0x2D`), or
- the LaTeX em-dash macro (`\` followed by `textemdash`).
Implemented as a single-pass O(N) raw UTF-8 byte scan with zero intermediate
string copies or `splitOn` allocations; target patterns are assembled
dynamically so this source file never contains a literal forbidden token. -/
def hasForbiddenEmDash (s : String) : Bool := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  let namedPat := ("&" ++ "mdash;").toUTF8
  let decPat := "8212;".toUTF8
  let hexPat := "2014;".toUTF8
  let latexPat := ("\\" ++ "textemdash").toUTF8
  for i in [:n] do
    let b := bs.get! i
    if b == 0xE2 then
      if i + 2 < n && bs.get! (i + 1) == 0x80 && bs.get! (i + 2) == 0x94 then
        return true
    else if b == 0x2D then
      if i + 2 < n && bs.get! (i + 1) == 0x2D && bs.get! (i + 2) == 0x2D then
        return true
    else if b == 0x5C then
      if matchBytesAt bs i latexPat false then
        return true
    else if b == 0x26 then
      if matchBytesAt bs i namedPat true then
        return true
      if i + 1 < n && bs.get! (i + 1) == 0x23 then
        let mut j := i + 2
        let mut isHex := false
        if j < n && (bs.get! j == 0x78 || bs.get! j == 0x58) then
          isHex := true
          j := j + 1
        while j < n && bs.get! j == 0x30 do
          j := j + 1
        if isHex then
          if matchBytesAt bs j hexPat false then
            return true
        else
          if matchBytesAt bs j decPat false then
            return true
  return false

end DDF.Kernel.EnvAuditor
