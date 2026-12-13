import DDF.Kernel.LogicEngine

/-!
# Compare documentary applications with joint profile compilation

Enumerate all eligible subsets per dossier and reverse each pair.
For incomplete profiles supply all eight binary backgrounds for the
three disputed passages. Record the actual compiler's
first diagnostic or its Hinge 3 output. Profile compilation and the isolated
reading probe have distinct requirements for contested sayings.
-/

open DDF.Kernel

private def outcome (mode : Hinge3ClauseAccountingMode) (cert : Bool) (ids : List String) : Lean.Json :=
  let result := if cert then compileCertifiedProfileFromReadings "probe" "" ids
      standardPhilologyDossiers .standard mode
    else compileProfileFromReadings "probe" "" ids standardPhilologyDossiers
      neutralCalibrationBase .standard false mode
  match result with
  | .error message => Lean.Json.mkObj [("error", .str message)]
  | .ok p => Lean.Json.mkObj [("status", .str (evalHinge3 p).status.code),
      ("odds", .str (toString (hinge3PosteriorOdds p)))]

private def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

private def backgrounds : List (List String) :=
  contestedHinge3Passages.foldr (fun p acc => p.2.flatMap fun r => acc.map (r :: ·)) [[]]

private def entry (mode : Hinge3ClauseAccountingMode) (ids : List String) : Lean.Json := Id.run do
  let cert := outcome mode true ids
  let mut fields := [("ids", Lean.toJson ids), ("certified", cert), ("isolated", outcome mode false ids)]
  if ids.length == 2 then
    fields := ("reverse", Lean.Json.mkObj [("certified", outcome mode true ids.reverse),
      ("isolated", outcome mode false ids.reverse)]) :: fields
  if let .ok _ := cert.getObjVal? "error" then
    let tests := backgrounds.map fun extra => outcome mode true (ids ++ extra).eraseDups
    fields := ("completed", Lean.toJson tests) :: fields
  return Lean.Json.mkObj fields

def main : IO Unit := do
  for dossier in standardPhilologyDossiers do
    let ids := dossier.readingVerdicts.filterMap fun v =>
      if v.status = .linguisticallyAdmissible ∨ v.status = .linguisticallyConstrained
      then v.readingId? else none
    let tests := (subsets ids).filter (!·.isEmpty)
    let obj := Lean.Json.mkObj [("id", .str dossier.dossierId),
      ("global", Lean.toJson (tests.map (entry .globalClause))),
      ("specific", Lean.toJson (tests.map (entry .passageSpecific))),
      ("backgrounds", Lean.toJson backgrounds)]
    IO.println obj.compress
