import TextLogic.Overlay
import TextLogic.Read

namespace TextLogic.Overlay
open Lean

structure Bundle where
  catalog : Catalog
  profiles : List Profile
  digest : String

def Bundle.runHash (b : Bundle) :=
  sha256 (b.digest ++ (toJson b.profiles).compress)

def Bundle.profile (b : Bundle) (id : String) : Except String Profile := do
  let some p := b.profiles.find? (·.id == id) | throw ("unknown profile " ++ id)
  let errs := auditProfile b.catalog b.digest p
  unless errs.isEmpty do throw ("profile conflict " ++ id ++ ": " ++ ", ".intercalate errs)
  return p

/-- Same byte stream as pipeline/validate.py. Embed the grammar at build time
so the standalone executable does not require a source checkout.
The build must track the inputs even if only a private grammar body changes. -/
def grammarHash : String :=
  let nul := String.singleton (Char.ofNat 0)
  let files : List (String × String) := [
    ("TextLogic/Context.lean", include_str "../Context.lean"),
    ("TextLogic/Interp.lean", include_str "../Interp.lean"),
    ("TextLogic/Json.lean", include_str "../Json.lean"),
    ("TextLogic/Lexicon.lean", include_str "../Lexicon.lean"),
    ("TextLogic/LF.lean", include_str "../LF.lean"),
    ("TextLogic/Read.lean", include_str "../Read.lean"),
    ("TextLogic/Source.lean", include_str "../Source.lean"),
    ("TextLogic/Word.lean", include_str "../Word.lean")]
  sha256 (String.join (files.map fun (path,src) => path ++ nul ++ src.replace "\r\n" "\n" ++ nul))

abbrev J := Lean.Json

private partial def expandSites (aliases : List (String × J)) (j : J) : Except String J := do
  match j with
  | .arr xs => return .arr (← xs.mapM (expandSites aliases))
  | .obj o =>
    return Lean.Json.mkObj (← o.toList.mapM fun (k,v) => do
      if ["site","source","referent","target"].contains k then
        if let .str id := v then
          let some a := aliases.lookup id | throw ("unknown span " ++ id)
          return (k,a)
      return (k, ← expandSites aliases v))
  | v => return v

private def parseCatalog (wire : J) : Except String Catalog := do
  let ws ← (← wire.getObjVal? "witnesses").getArr?
  let aliases ← ws.toList.mapM fun w => do
    return (← w.getObjValAs? String "id", ← w.getObjVal? "anchor")
  let keys := aliases.map Prod.fst
  unless decide keys.Nodup && keys.all validText do throw "duplicate or empty witness alias"
  let expanded ← expandSites aliases wire
  let c : Catalog ← fromJson? expanded
  let ts ← (← expanded.getObjVal? "tags").getArr?
  for t in c.tags, j in ts do
    if (← j.getObjVal? "action").compress != (toJson t.action).compress then
      throw ("invalid action fields for " ++ t.id)
  return c

def decodeBundle (j : J) : Except String Bundle := do
  unless (← j.getObjValAs? Nat "schema") == 1 do throw "unsupported overlay schema"
  let wire ← j.getObjVal? "catalog"
  let digest := sha256 wire.compress
  let c ← parseCatalog wire
  if c.grammarHash != grammarHash then throw ("TL017 expected grammar " ++ grammarHash)
  let ps ← j.getObjValAs? (List Profile) "profiles"
  let ids := ps.map Profile.id
  unless decide ids.Nodup && ids.contains "Raw" do throw "expected unique profiles including Raw"
  let errors := auditCatalog c ++ ps.flatMap fun p =>
    -- Known but incompatible selections get a checked conflict row in
    -- sensitivity analysis. They can never be used for live reasoning.
    ((auditProfile c digest p).filter fun e => !e.startsWith "TL008").map fun e => p.id ++ ": " ++ e
  unless errors.isEmpty do throw ("catalog " ++ digest ++ "\n" ++ "\n".intercalate errors)
  return ⟨c,ps,digest⟩

def loadBundle (path : String) : IO Bundle := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.ofExcept (decodeBundle j)

def showHashes (path : String) : IO UInt32 := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let cat ← IO.ofExcept (j.getObjVal? "catalog")
  IO.println (Lean.Json.mkObj [("catalogHash",toJson (sha256 cat.compress)),("grammarHash",toJson grammarHash)]).compress
  return 0

end TextLogic.Overlay
