import DDF.Kernel.TextLogic.Corpus.Index
import DDF.Kernel.TextLogic.Validation

/-! Replay and verification for all registered source windows and Stage 1
experiments. A witness gap concerns a named edition, not the existence of
a different, independently identified stream of tokens. -/
namespace DDF.Kernel.TextLogicBridge.Corpus
open Lean TextLogic.Overlay

inductive WitnessStatus where
  | mapped | variantOmitted | budgetExceeded | unknown
  deriving FromJson, BEq

structure Source where
  id : String
  sourceTitle : String
  status : WitnessStatus
  blocks : List String
  omitted : List String
  gaps : List String
  deriving FromJson

structure Window where
  id : String
  file : String
  raw : List RawRow
  ranges : List String
  corpusHash : String
  reportHash : String
  modelTheorem : String
  forced : List Json
  steps : List String
  z3 : List Json
  skipped : Nat
  deriving FromJson

structure Registry where
  doc : Json
  sources : List Source
  windows : List Window
  dossiers : List Json

def registry : Except String Registry := do
  let doc ← Json.parse payload
  return ⟨doc, ← doc.getObjValAs? (List Source) "sources", ← doc.getObjValAs? (List Window) "blocks",
    ← doc.getObjValAs? (List Json) "dossiers"⟩

def lookup := blocks.foldl (fun (m : Std.HashMap String Block) b => m.insert b.id b) {}

def textField (j : Json) (name : String) := ((field j name).getStr?).toOption.getD ""

def Window.ok (w : Window) (present : String → Bool) : Bool := Id.run do
  let some b := lookup.get? w.id | return false
  return b.name.toString == w.modelTheorem && present w.modelTheorem &&
    !w.raw.isEmpty && w.raw.all (fun r => !r.refs.isEmpty && r.free_vars.isEmpty) &&
    (w.raw.flatMap (·.skipped)).length == w.skipped &&
    w.corpusHash.length == 64 && w.reportHash.length == 64 &&
    w.forced.length == b.forced.length && w.steps.all present &&
    w.forced.all (fun j => present (textField j "theorem")) &&
    b.forced.all (fun f => !f.indices.isEmpty && f.indices.filterMap (fun i => b.forms[i]?) == f.premises &&
      f.indices.length == f.premises.length) &&
    w.z3.head?.any (fun j => textField j "kind" == "together" && textField j "z3" == "sat") &&
    (w.z3.filter (fun j => textField j "kind" == "forced")).length == b.forced.length &&
    w.z3.all fun j => textField j "method" == "direct" && (textField j "sha256").length == 64 &&
      textField j "z3" == (if textField j "expect" == "unsat" then "unsat" else "sat")

def experiment (j : Json) : Except String (Study × List Certified) := do
  let b ← decodeBundle (field j "bundle")
  let rows ← j.getObjValAs? (List Json) "claims"
  let cs ← rows.mapM fun row => do
    let i ← row.getObjValAs? Nat "proof"
    let some bind := trials[i]? | throw "Unbound finite problem"
    return bind (textField row "id") (← row.getObjValAs? (List String) "tagOrder")
  return (⟨j,b,[],rows,[]⟩,cs)

def dossierTests (s : Study) (cs : List Certified) : List Bool :=
  let b := s.b
  let c := b.catalog
  let ps := b.profiles
  let raw : RawGrammar (List String) := ⟨rulesHash,c.witnesses.map (·.anchor.sourceHash)⟩
  [c.catalogId == textField s.doc "id" && !c.witnesses.isEmpty,
   c.witnesses.all (fun w => sha256 w.text == w.anchor.sourceHash),
   ps.all (fun p => (applyProfile raw p (fun pr _ => pr.selected)).raw.output == raw.output),
   decide (c.tags.map (·.id)).Nodup && c.tags.all (fun t => validText t.citation && validText t.justification),
   (auditCatalog c).isEmpty && c.tags.all (fun t => actionValid c t.action),
   c.claims.all (traceable c),
   c.witnesses.all (fun w => (!w.isExtant || !w.requiresReconstruction) &&
     ((w.status == .lacuna) == w.text.isEmpty)),
   ps.all (fun p => (auditProfile c b.digest p).isEmpty),
   cs.all (fun x => x.gs.all (checkSat x.p.model)),
   cs.length == c.claims.length && cs.zipIdx.all (fun (x,i) => aligned s i x),
   c.tags.all (fun t => t.action.anchors.all (fun a => (c.span a).isSome)),
   c.tags.all (fun t => typedAction t.action),
   cs.all certifiedWitnesses,
   cs.all complete && cs.all (fun x => x.invariant == profileInvariant x.p x.gs),
   cs.all (fun x => x.p.size ≤ switchLimit && x.answer.isSome),
   cs.all (fun x => x.gs.all fun g => checkEntails x.p.model g () ==
     (supportSets x).any (fun r => r.all g.contains)),
   c.grammarHash == rulesHash && b.runHash == textField s.doc "runHash",
   cs.all (fun x => solve x.p x.gs == x.answer),
   ps.all (fun p => (c.selectedTags p.selected).all (fun t => !t.repair)),
   (ps.find? (·.id == "Raw")).any (·.selected.isEmpty) && !cs.isEmpty]

def validate (r : Registry) (present : String → Bool) : Except String Unit := do
  unless r.sources.length == 861 && decide (r.sources.map (·.id)).Nodup &&
      (r.sources.flatMap (·.blocks)) == r.windows.map (·.id) &&
      r.windows.length == blocks.length && lookup.size == blocks.length &&
      decide (r.windows.map (·.id)).Nodup && sha256 (payload.replace "\r\n" "\n") == fingerprint &&
      textField r.doc "grammarHash" == grammarHash do throw "TL001/TL017 corpus registry"
  for src in r.sources do
    unless !src.blocks.isEmpty && (if src.omitted.isEmpty then src.status == .mapped
        else src.status == .variantOmitted) && src.gaps.all src.omitted.contains do
      throw ("TL007 witness inventory " ++ src.id)
  for w in r.windows do
    unless w.ok present do throw ("TL002/TL018 grounding or proof " ++ w.id)
  unless r.dossiers.length == 178 && decide (r.dossiers.map (textField · "id")).Nodup do
    throw "TL001 dossier coverage"
  for j in r.dossiers ++ [field r.doc "agency"] do
    let (s,cs) ← experiment j
    if j == field r.doc "agency" then
      unless agencyCertified.length == cs.length && agencyCertified.zipIdx.all (fun (x,i) => aligned s i x) do
        throw "TL010 Chapter 5 typed claim alignment"
    for (ok,i) in (dossierTests s cs).zipIdx do
      unless ok do throw (s.b.catalog.catalogId ++ " failed gate " ++ toString (i+1))

/-- Mutation checks start with every authentic window and every registered
experiment. A damaged identifier, missing model or false support must fail. -/
def negativeControls (r : Registry) : Except String Unit := do
  for w in r.windows do
    if ({ w with modelTheorem := "" } : Window).ok (fun _ => true) ||
        ({ w with z3 := [] } : Window).ok (fun _ => true) then
      throw ("accepted an unverified window " ++ w.id)
  for j in r.dossiers ++ [field r.doc "agency"] do
    let (s,cs) ← experiment j
    let some q := cs.head? | throw "empty study"
    let some p := s.b.profiles.head? | throw "missing Raw"
    let some tag := s.b.catalog.tags.head? | throw "missing decisions"
    let bad := {s.b.catalog with tags := tag :: s.b.catalog.tags}
    if (auditCatalog bad).isEmpty || (auditProfile s.b.catalog s.b.digest {p with selected := [tag.id]}).isEmpty ||
        aligned s 0 {q with id := ""} then
      throw ("accepted a mutated experiment " ++ s.b.catalog.catalogId)

def expand (range : String) : List String := Id.run do
  let [p,v] := range.splitOn ":" | return []
  let [i,j] := v.splitOn "-" | return [range]
  let some a := i.toNat? | return []
  let some b := j.toNat? | return []
  return (List.range (b + 1 - a)).map fun n => p ++ ":" ++ toString (a+n)

def matchesBlock (w : Window) (book : List TextLogic.Reading) : Bool := Id.run do
  let some b := lookup.get? w.id | return false
  let refs := w.ranges.flatMap expand
  let hits := book.zipIdx.filter (fun (r,_) => r.refs.any refs.contains)
  let some (_,i) := hits.head? | return false
  let some (_,j) := hits.getLast? | return false
  let rs := (book.drop i).take (j+1-i)
  let al := TextLogic.Reason.aliases rs
  unless w.raw.length == rs.length && ((w.raw.zip rs).all fun (a,r) =>
      identical a r && a.account == TextLogic.Reason.readingCtx al r) do return false
  let pb := TextLogic.Reason.Problem.build {} rs
  unless pb.nforms.toList == b.forms do return false
  for (f,row) in b.forced.zip w.forced do
    let name := match f.goal with
      | .atom n => pb.ix.name n
      | .neg (.atom n) => "NOT " ++ pb.ix.name n
      | _ => ""
    unless name != "" && textField row "statement" == name do return false
  return true

def replayAll (root : System.FilePath) : IO Bool := do
  let r ← IO.ofExcept registry
  unless ← root.isDir do
    IO.println "Local TLR files absent. Only the embedded certificate inventory is available."
    return true
  for file in (r.windows.map (·.file)).eraseDups do
    let [lang,book] := file.splitOn "/" | return false
    unless ["grc","hbo"].contains lang && book.endsWith ".tlr" && !book.contains '\\' do return false
    let text ← IO.FS.readFile (root / lang / book)
    let hash := sha256 text
    let rs := readBook lang text
    for w in r.windows.filter (·.file == file) do
      unless w.corpusHash == hash && matchesBlock w rs do
        IO.eprintln ("TL002 replay mismatch " ++ w.id ++ " " ++ file)
        return false
  IO.println s!"Replayed {r.windows.length} grounded blocks for {r.sources.length} Scripture records"
  return true

end DDF.Kernel.TextLogicBridge.Corpus
