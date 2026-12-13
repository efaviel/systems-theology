/-
  DDF.Meta.TarjanAxiomAudit

  Canonical Tarjan strongly connected components (SCC) transitive axiom
  auditor shared identically by compile-time `DDF.Audit` and runtime
  `lake exe ddf_audit` (`Main.lean`), guaranteeing zero disagreements between
  both audit surfaces.

  Complexity note: runs in `O(V + E)` time on axiom-clean graphs (where every
  forbidden-axiom array remains empty, so `mergeAxiomSet` executes only an
  `O(1)` bitmask `|||`). When `k > 0` distinct forbidden axioms appear in the
  graph, linear deduplication inside `mergeAxiomSet` costs up to `O((V + E) · k)`
  when merging singleton leaves (for example `O(k²)` for a root with `k`
  distinct forbidden-axiom leaves) and `O((V + E) · k²)` in the worst case.

  Why Tarjan SCC is canonical over Lean 4.36 `exportedAxiomsExt`:
  Both `collectTarjan` and Lean 4.36's `CollectAxioms.collect` traverse the
  exact same direct kernel constant dependency graph (`axiomInfo`, `defnInfo`,
  `thmInfo`, `opaqueInfo`, `quotInfo`, `ctorInfo`, `recInfo`, and `inductInfo`
  with its constructors `v.ctors`). However, `exportedAxiomsExt` uses a naive
  DFS with `#[]` cycle sentinels that can truncate inductive-constructor SCC
  cycles depending on HashMap iteration order. Tarjan SCC computes the exact,
  order-independent reflexive-transitive axiom closure of every SCC, forming a
  strict conservative superset of `Lean.collectAxioms` (checked permanently by
  `checkLeanCollectAxiomsSubset`), and fails loudly on any unresolved name
  lookup (`fullEnv.find? c = none`) without ever caching it as axiom-free.
-/

import Lean

namespace DDF.Meta.TarjanAxiomAudit

open Lean

/-- Standard Lean 4 logical foundation axioms permitted across the entire DDF
library: propositional extensionality (`propext`), Hilbert choice
(`Classical.choice`), and quotient soundness (`Quot.sound`). Any other axiom
(including `sorryAx`, custom postulates, or compiler-trust axioms) triggers an
audit failure. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Compact axiom summary for one declaration:
- First component (`UInt8` bitmask): bit 0 = `propext`, bit 1 = `Classical.choice`,
  bit 2 = `Quot.sound`.
- Second component (`Array Name`): any non-standard or forbidden axiom (must
  remain empty for every verified DDF declaration). -/
abbrev AxiomSet := UInt8 × Array Name

/-- Union of two transitive `AxiomSet` values: `O(1)` bitmask OR on axiom-clean
graphs (when either forbidden-axiom array is empty). When both sides carry
forbidden axioms, `foldl` scans the growing accumulator with `acc.contains`,
taking `O(|b.2| · (|a.2| + |b.2|))` worst-case time per merge (quadratic
`O(k²)` even when `|a.2| = 1` and `|b.2| = k`, yielding `O((V + E) · k²)`
worst-case across a graph with `k` distinct forbidden axioms, while remaining
`O(V + E)` on axiom-clean graphs). -/
def mergeAxiomSet (a b : AxiomSet) : AxiomSet :=
  let m := a.1 ||| b.1
  if b.2.isEmpty then
    (m, a.2)
  else if a.2.isEmpty then
    (m, b.2)
  else
    let bad := b.2.foldl (init := a.2) fun acc x =>
      if acc.contains x then acc else acc.push x
    (m, bad)

/-- Synthetic forbidden-defect tag emitted whenever Tarjan encounters a
declaration name absent from `fullEnv.find?` (`none`). Prevents unresolved
name lookups from ever being cached or reported as axiom-free `(0, #[])`. -/
def unresolvedNameDefect (c : Name) : Name :=
  Name.str (.str .anonymous "DDF_UNRESOLVED_DECL") c.toString

/-- Record one raw axiom constant into an `AxiomSet` (standard bitmask vs.
forbidden axiom array). -/
def addAxiomName (a : AxiomSet) (ax : Name) : AxiomSet :=
  if ax == ``propext then (a.1 ||| 1, a.2)
  else if ax == ``Classical.choice then (a.1 ||| 2, a.2)
  else if ax == ``Quot.sound then (a.1 ||| 4, a.2)
  else if a.2.contains ax then a
  else (a.1, a.2.push ax)

/-- Convert an array of axiom names (such as `Lean.collectAxioms` output) into
its standard-axiom bitmask (bit 0 = `propext`, bit 1 = `Classical.choice`,
bit 2 = `Quot.sound`). -/
def axiomMaskOfArray (axs : Array Name) : UInt8 :=
  axs.foldl (init := 0) fun m ax =>
    if ax == ``propext then m ||| 1
    else if ax == ``Classical.choice then m ||| 2
    else if ax == ``Quot.sound then m ||| 4
    else m

/-- Extract every axiom outside `{propext, Classical.choice, Quot.sound}` from
an array of axiom names. -/
def forbiddenAxiomsOfArray (axs : Array Name) : Array Name :=
  axs.filter fun ax => !allowedAxioms.contains ax

/-- Mutable DFS state for the Tarjan SCC transitive axiom walker (`O(V + E)` on
axiom-clean graphs; tracks every unresolved declaration lookup in `unresolved`
without caching it in `done`). -/
structure TarjanState where
  nextIdx : Nat := 0
  indices : Std.HashMap Name Nat := {}
  stack : Array Name := #[]
  done : Std.HashMap Name AxiomSet := {}
  unresolved : Array Name := #[]

/-- Preallocate a `TarjanState` with sufficient HashMap capacity to avoid
rehashing across the full DDF + Mathlib dependency graph. -/
def TarjanState.withCapacity (cap : Nat := 262144) : TarjanState :=
  { indices := Std.HashMap.emptyWithCapacity cap
    done := Std.HashMap.emptyWithCapacity cap }

/-- Lookup `(isAxiom, directConstantDependencies)` directly from a kernel
`ConstantInfo` record (inspecting both types and proof/definition bodies, plus
all constructors of an inductive type), returning `none` if `c` is absent from
`fullEnv` so unresolved names fail loudly rather than defaulting to empty. -/
def lookupDirectDepsAndAxiom (fullEnv : Environment) (c : Name) : Option (Bool × Array Name) :=
  match fullEnv.find? c with
  | some (.axiomInfo v)  => some (true, v.type.getUsedConstants)
  | some (.defnInfo v)   => some (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.thmInfo v)    => some (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.opaqueInfo v) => some (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.quotInfo _)   => some (false, #[])
  | some (.ctorInfo v)   => some (false, v.type.getUsedConstants)
  | some (.recInfo v)    => some (false, v.type.getUsedConstants)
  | some (.inductInfo v) => some (false, v.type.getUsedConstants ++ v.ctors.toArray)
  | none                 => none

/-- Extract `(isAxiom, directConstantDependencies)` directly from a kernel
`ConstantInfo` record (inspecting both types and proof/definition bodies, plus
all constructors of an inductive type). Prefer `lookupDirectDepsAndAxiom` when
distinguishing missing declarations from axiom-free quotients. -/
def directDepsAndAxiom (fullEnv : Environment) (c : Name) : Bool × Array Name :=
  (lookupDirectDepsAndAxiom fullEnv c).getD (false, #[])

/-- In-place Tarjan SCC transitive axiom collector (`O(V + E)` on axiom-clean
graphs where forbidden-axiom arrays remain empty; up to `O((V + E) · k²)`
worst-case when `k` distinct forbidden axioms appear). Destructures state
inside `modifyGet` so `HashMap` and `Array` retain RC = 1 and update in place
with zero map copying across all Mathlib/Physlib/DDF terms.

Unresolved-name fail-closed invariant: BEFORE consulting `done[c]?` (and before
consulting `done[dep]?` for any outgoing edge), `collectTarjan` verifies
`fullEnv.find?` is `some`. If `fullEnv.find? c = none`, `c` is NEVER served from
a cross-environment cache or cached as `(0, #[])`; instead `c` is recorded in
`unresolved` and `collectTarjan` returns the non-empty forbidden defect
`(0, #[unresolvedNameDefect c])` with a non-lowering lowlink `nextIdx`. -/
partial def collectTarjan (fullEnv : Environment) (c : Name) :
    StateM TarjanState (Nat × AxiomSet) := do
  if (fullEnv.find? c).isNone then
    let sentinelLow ← modifyGet fun ⟨nextIdx, indices, stack, done, unresolved⟩ =>
      let unresolved' := if unresolved.contains c then unresolved else unresolved.push c
      (nextIdx, ⟨nextIdx, indices, stack, done, unresolved'⟩)
    return (sentinelLow, (0, #[unresolvedNameDefect c]))
  let cached? ← modifyGet fun s => (s.done.get? c, s)
  if let some res := cached? then
    return (0, res)
  match lookupDirectDepsAndAxiom fullEnv c with
  | none =>
    let sentinelLow ← modifyGet fun ⟨nextIdx, indices, stack, done, unresolved⟩ =>
      let unresolved' := if unresolved.contains c then unresolved else unresolved.push c
      (nextIdx, ⟨nextIdx, indices, stack, done, unresolved'⟩)
    return (sentinelLow, (0, #[unresolvedNameDefect c]))
  | some (isAx, deps) =>
    let idx ← modifyGet fun ⟨nextIdx, indices, stack, done, unresolved⟩ =>
      (nextIdx, ⟨nextIdx + 1, indices.insert c nextIdx, stack.push c, done, unresolved⟩)
    let mut low := idx
    let mut acc : AxiomSet := if isAx then addAxiomName (0, #[]) c else (0, #[])
    for dep in deps do
      if (fullEnv.find? dep).isNone then
        modify fun ⟨nextIdx, indices, stack, done, unresolved⟩ =>
          let unresolved' := if unresolved.contains dep then unresolved else unresolved.push dep
          ⟨nextIdx, indices, stack, done, unresolved'⟩
        acc := mergeAxiomSet acc (0, #[unresolvedNameDefect dep])
      else
        let lookup ← modifyGet fun s =>
          match s.done.get? dep with
          | some res => (Sum.inl res, s)
          | none => (Sum.inr (s.indices.get? dep), s)
        match lookup with
        | Sum.inl res =>
          acc := mergeAxiomSet acc res
        | Sum.inr (some depIdx) =>
          if depIdx < low then
            low := depIdx
        | Sum.inr none =>
          let (depLow, depAcc) ← collectTarjan fullEnv dep
          if depLow < low then
            low := depLow
          acc := mergeAxiomSet acc depAcc
    if low == idx then
      modify fun ⟨nextIdx, indices, stack, done, unresolved⟩ => Id.run do
        let mut st := stack
        let mut dn := done
        while !st.isEmpty do
          let w := st.back!
          st := st.pop
          dn := dn.insert w acc
          if w == c then
            break
        return ⟨nextIdx, indices, st, dn, unresolved⟩
    return (low, acc)

/-- Per-layer inventory counters accumulated while scanning imported modules. -/
structure LayerStats where
  /-- Number of compiled Lean modules belonging to this architectural layer. -/
  modules : Nat := 0
  /-- Total declarations (definitions, structures, instances, private helpers, theorems) in this layer. -/
  declarations : Nat := 0
  /-- Count of `thmInfo` (proved theorem/lemma) declarations in this layer. -/
  theorems : Nat := 0
  deriving Repr, Inhabited

/-- Increment the `(modules, declarations, theorems)` counters for layer `key`. -/
def updateLayer (layers : List (String × LayerStats)) (key : String)
    (dMod dDecl dThm : Nat) : List (String × LayerStats) :=
  match layers with
  | [] => [(key, { modules := dMod, declarations := dDecl, theorems := dThm })]
  | (k, st) :: rest =>
    if k == key then
      (k, { modules := st.modules + dMod
            declarations := st.declarations + dDecl
            theorems := st.theorems + dThm }) :: rest
    else
      (k, st) :: updateLayer rest key dMod dDecl dThm

/-- Aggregate result of auditing every owned module and declaration in a Lean
`Environment` using the canonical Tarjan SCC transitive axiom engine. -/
structure TarjanAuditSummary where
  /-- Total number of owned modules discovered in the environment header. -/
  ownedModules : Nat := 0
  /-- Every owned module name discovered in the environment header. -/
  observedModules : Array Name := #[]
  /-- Total number of declarations inspected across all owned modules. -/
  totalDecls : Nat := 0
  /-- Total number of proved theorems (`thmInfo`) verified across all owned modules. -/
  totalTheorems : Nat := 0
  /-- Declarations whose transitive axiom closure is empty (pure constructive logic). -/
  pureLogicDecls : Nat := 0
  /-- Declarations relying only on `propext` and/or `Quot.sound`, without `Classical.choice`. -/
  propQuotOnlyDecls : Nat := 0
  /-- Declarations whose transitive axiom closure includes `Classical.choice`. -/
  classicalDecls : Nat := 0
  /-- Any project-owned global `axiom` declarations found (`(moduleName, declName)`). -/
  customAxioms : Array (Name × Name) := #[]
  /-- Any owned declarations depending on an axiom outside `allowedAxioms`. -/
  unexpectedAxioms : Array (Name × Name × Array Name) := #[]
  /-- Ordered per-layer breakdown of modules, declarations, and theorems. -/
  byLayer : List (String × LayerStats) := []
  /-- Memoized Tarjan SCC `AxiomSet` for every resolved declaration. -/
  declAxioms : Std.HashMap Name AxiomSet := {}
  /-- Any declaration names absent from `fullEnv.find?` (`none`) encountered
  during traversal (must remain empty; never silently cached as axiom-free). -/
  unresolvedNames : Array Name := #[]

/-- Inspect every declaration defined in every owned module (`isOwned modName`)
of `env` using `env.setExporting false` (so private helpers are audited alongside
public declarations) and the canonical Tarjan SCC collector (`O(V + E)` on
axiom-clean graphs). Called identically by both `DDF.Audit` and
`lake exe ddf_audit` (`Main.lean`). -/
def auditEnvironmentTarjan (env : Environment)
    (isOwned : Name → Bool)
    (layerOf : Name → String)
    (layerOrder : List String) : TarjanAuditSummary := Id.run do
  let fullEnv := env.setExporting false
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut byLayer : List (String × LayerStats) := layerOrder.map fun l => (l, {})
  let mut ownedModules : Nat := 0
  let mut observedModules : Array Name := #[]
  let mut totalDecls : Nat := 0
  let mut totalTheorems : Nat := 0
  let mut pureLogicDecls : Nat := 0
  let mut propQuotOnlyDecls : Nat := 0
  let mut classicalDecls : Nat := 0
  let mut customAxioms : Array (Name × Name) := #[]
  let mut unexpectedAxioms : Array (Name × Name × Array Name) := #[]
  let mut tarjan : TarjanState := TarjanState.withCapacity 262144

  for i in [:modNames.size] do
    let modName := modNames[i]!
    if isOwned modName then
      let layer := layerOf modName
      let data := modData[i]!
      let mut declCount : Nat := 0
      let mut thmCount : Nat := 0
      for decl in data.constNames do
        declCount := declCount + 1
        match fullEnv.find? decl with
        | some (.axiomInfo _) =>
          customAxioms := customAxioms.push (modName, decl)
        | some (.thmInfo _) =>
          thmCount := thmCount + 1
        | _ => pure ()
        let ((_, (mask, bad)), nextTarjan) := (collectTarjan fullEnv decl).run tarjan
        tarjan := nextTarjan
        if !bad.isEmpty then
          unexpectedAxioms := unexpectedAxioms.push (modName, decl, bad)
        if mask == 0 && bad.isEmpty then
          pureLogicDecls := pureLogicDecls + 1
        else if (mask &&& 2) != 0 then
          classicalDecls := classicalDecls + 1
        else
          propQuotOnlyDecls := propQuotOnlyDecls + 1
      ownedModules := ownedModules + 1
      observedModules := observedModules.push modName
      totalDecls := totalDecls + declCount
      totalTheorems := totalTheorems + thmCount
      byLayer := updateLayer byLayer layer 1 declCount thmCount

  return {
    ownedModules := ownedModules
    observedModules := observedModules
    totalDecls := totalDecls
    totalTheorems := totalTheorems
    pureLogicDecls := pureLogicDecls
    propQuotOnlyDecls := propQuotOnlyDecls
    classicalDecls := classicalDecls
    customAxioms := customAxioms
    unexpectedAxioms := unexpectedAxioms
    byLayer := byLayer
    declAxioms := tarjan.done
    unresolvedNames := tarjan.unresolved
  }

/-- Pure read-only `MonadEnv` wrapper over a fixed `Environment`, allowing
`Lean.collectAxioms` to run deterministically without `CoreM` overhead during
differential verification. -/
abbrev EnvReader := ReaderT Environment Id

instance : MonadEnv EnvReader where
  getEnv := read
  modifyEnv _ := pure ()

/-- Result of permanently cross-checking `Lean.collectAxioms` against the
canonical Tarjan SCC transitive closure across every owned declaration:
- `leanForbiddenAxioms`: any forbidden axiom reported by `Lean.collectAxioms`
  (must remain empty).
- `missingFromTarjan`: any owned declaration absent from `tarjanSummary.declAxioms`
  (must remain empty: missing cache entries are never defaulted to empty `(0, #[])`).
- `tarjanUnderReports`: any declaration where `Lean.collectAxioms` reports an
  axiom not present in Tarjan SCC's result (must remain empty: `0` under-reports).
- `leanCycleTruncations`: count of declarations where Tarjan SCC reports a strict
  superset of `Lean.collectAxioms` (e.g., inductive/constructor SCC cycles where
  Lean 4.36's `exportedAxiomsExt` DFS `#[]` sentinel truncates traversal). -/
structure DifferentialAuditReport where
  declarationsChecked : Nat := 0
  leanForbiddenAxioms : Array (Name × Name × Array Name) := #[]
  missingFromTarjan : Array (Name × Name) := #[]
  tarjanUnderReports : Array (Name × Name × UInt8 × UInt8) := #[]
  leanCycleTruncations : Nat := 0
  deriving Repr, Inhabited

/-- Permanent differential check verifying `Lean.collectAxioms ⊆ Tarjan`, zero
missing entries in `tarjanSummary.declAxioms`, and zero forbidden axioms from
`Lean.collectAxioms` across every owned declaration in `env`. -/
def checkLeanCollectAxiomsSubset (env : Environment)
    (isOwned : Name → Bool)
    (tarjanSummary : TarjanAuditSummary) : DifferentialAuditReport := Id.run do
  let fullEnv := env.setExporting false
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut report : DifferentialAuditReport := {}
  for i in [:modNames.size] do
    let modName := modNames[i]!
    if isOwned modName then
      let data := modData[i]!
      for decl in data.constNames do
        report := { report with declarationsChecked := report.declarationsChecked + 1 }
        if (fullEnv.find? decl).isNone then
          report := { report with
            leanForbiddenAxioms := report.leanForbiddenAxioms.push (modName, decl, #[unresolvedNameDefect decl])
            missingFromTarjan := report.missingFromTarjan.push (modName, decl) }
        else
          let used : Array Name := (Lean.collectAxioms (m := EnvReader) decl).run fullEnv
          let bad := forbiddenAxiomsOfArray used
          if !bad.isEmpty then
            report := { report with leanForbiddenAxioms := report.leanForbiddenAxioms.push (modName, decl, bad) }
          let leanMask := axiomMaskOfArray used
          match tarjanSummary.declAxioms.get? decl with
          | none =>
            report := { report with missingFromTarjan := report.missingFromTarjan.push (modName, decl) }
          | some (tarjanMask, tarjanBad) =>
            let missedStd := leanMask &&& (~~~tarjanMask)
            let missedBad := bad.any fun ax => !tarjanBad.contains ax
            if missedStd != 0 || missedBad then
              report := { report with tarjanUnderReports := report.tarjanUnderReports.push (modName, decl, leanMask, tarjanMask) }
            else if (tarjanMask &&& (~~~leanMask)) != 0 then
              report := { report with leanCycleTruncations := report.leanCycleTruncations + 1 }
  return report

end DDF.Meta.TarjanAxiomAudit
