import DDF.Audit

/-!
# Extract the complete owned declaration graph

Run from formal/ddf-lean with the pinned Lake environment. Each line
contains the defining module, constant, kind, declaration range, type
references and remaining direct references. Integer references are
zero-based file positions. The Python loader validates all endpoints.
-/

open Lean DDF.Meta.TarjanAxiomAudit

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut ids : Std.HashMap Name Nat := {}
  let mut owned : Array (Name × Name) := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DDF).isPrefixOf mod then
      for name in data.constNames do
        ids := ids.insert name owned.size
        owned := owned.push (mod, name)
  let folder : System.FilePath := "../../build/research"
  IO.FS.createDirAll folder
  let file ← IO.FS.Handle.mk (folder / "decls.jsonl") .write
  for (mod, name) in owned do
    let some info := env.find? name | throwError "missing constant {name}"
    let some (_, deps) := lookupDirectDepsAndAxiom env name | throwError "missing references {name}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .ctorInfo _ => "constructor"
      | .inductInfo _ => "inductive"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
    let ty := info.type.getUsedConstants.filterMap (fun n => ids[n]?)
    let rest := (deps.filterMap (fun n => ids[n]?)).filter (fun i => !ty.contains i)
    let pos ← findDeclarationRanges? name
    let first := pos.map (fun r => r.selectionRange.pos.line) |>.getD 0
    let last := pos.map (fun r => r.range.endPos.line) |>.getD 0
    file.putStrLn (Json.arr #[toJson mod.toString, toJson name.toString, toJson kind,
      toJson first, toJson last, toJson ty, toJson rest]).compress
  file.flush
  logInfo m!"Exported {owned.size} owned declarations"
