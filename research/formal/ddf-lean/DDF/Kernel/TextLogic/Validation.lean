import TextLogic
import TextLogic.Reason.Prop
import TextLogic.Evidence
import TextLogic.Overlay
import DDF.Kernel.TextLogic.Snapshot

namespace DDF.Kernel.TextLogicBridge
open Lean TextLogic.Overlay

structure RawRow where
  refs : List String
  text : String
  account : List String
  rules : List String
  skipped : List String
  free_vars : List String
  deriving FromJson

structure Passage where
  id : String
  sourceIds : List String
  file : String
  verses : String
  accounts : List String
  raw : List RawRow
  skipped : Nat
  corpusHash : String
  reportHash : String
  modelTheorem : String
  verified : Bool
  z3 : List Nat
  deriving FromJson

structure Study where
  doc : Json
  b : Bundle
  passages : List Passage
  rows : List Json
  diffs : List Json

def study : Except String Study := do
  let doc ← Json.parse studyText
  let b ← decodeBundle (← Json.parse catalogText)
  let passages ← doc.getObjValAs? (List Passage) "passages"
  let rows ← (← doc.getObjVal? "overlay").getObjValAs? (List Json) "claims"
  let diffs := (← (← doc.getObjVal? "speechDiffs").getObj?).toList.map Prod.snd
  return ⟨doc,b,passages,rows,diffs⟩

def field (j : Json) (k : String) := (j.getObjVal? k).toOption.getD .null

private def diffOK (j : Json) : Bool := Id.run do
  let some a := (j.getObjValAs? Bits "before").toOption | return false
  let some b := (j.getObjValAs? Bits "after").toOption | return false
  let some ns := (j.getObjValAs? (List Json) "nodes").toOption | return false
  let (removed,added) := TextLogic.Diff.delta a b
  let .ok obj := j.getObj? | return false
  let digest := sha256 (Json.obj (obj.erase "theorem")).compress
  return field j "theorem" == toJson ("TextLogic.DiffCertificates.C" ++ digest ++ ".exact_delta") &&
    !a.isEmpty && !b.isEmpty && (a ++ b).all (· < ns.length) &&
    field j "grammarHash" == toJson rulesHash && field j "removed" == toJson removed &&
    field j "added" == toJson added && decide a.Nodup && decide b.Nodup

def supportSets (c : Certified) : List Bits :=
  (c.answer.map Prod.fst).getD []

def failures (c : Certified) : List Removal :=
  (c.answer.map (·.2.2.2.1)).getD []

def aligned (s : Study) (i : Nat) (c : Certified) : Bool := Id.run do
  let some q := s.b.catalog.claims[i]? | return false
  let some row := s.rows[i]? | return false
  let e := compileClaim s.b.catalog q
  let gs := s.b.profiles.map fun p => e.project p.selected
  let some (ss,hits,necessary,ds,vs) := c.answer | return false
  let some ps := (row.getObjValAs? (List Json) "profiles").toOption | return false
  let names := e.names
  let ws := ds.map fun (g,t,w) => Json.mkObj [("support",toJson (names g)),
      ("remove",toJson (c.tags[t]?.getD "")),("counterexample",toJson (w.map names))]
  return c.id == q.id && c.tags == e.ids && toJson c.p == toJson e.problem &&
    c.gs == gs && c.invariant == profileInvariant e.problem gs &&
    field row "profileInvariant" == toJson c.invariant && field row "id" == toJson c.id &&
    field row "tagOrder" == toJson c.tags && field row "problem" == toJson c.p &&
    field row "minimalSupports" == toJson (ss.map names) &&
    field row "minimalHittingSets" == toJson (hits.map names) &&
    field row "globallyNecessary" == toJson (names necessary) && field row "dependencies" == toJson ws &&
    ps.length == s.b.profiles.length && vs.length == ps.length &&
    ((ps.zip vs).zip s.b.profiles).all fun ((j,(k,no,yes,h)),p) =>
      field j "profile" == toJson p.id && field j "classification" == toJson k &&
      field j "counterexample" == toJson (no.map names) &&
      field j "confirmingWorld" == toJson (yes.map names) && field j "hittingSets" == toJson (h.map names)

def traceable (c : Catalog) (q : ClaimSpec) :=
  q.evidence.all (·.holds c) && q.routes.all fun r =>
    let tags := c.selectedTags (closure c r)
    q.evidence.all fun o => o.status != .reconstructed || tags.any fun t =>
      match t.action with
      | .admitReconstruction a _ => a == o.site
      | _ => false

def typedAction : ChoiceAction → Bool
  | .selectReading _ k v => validText k && validText v
  | .selectSense _ l v => validText l && validText v
  | .resolveReferent s r | .connect s r _ => s != r
  | .selectWitness s w => s.witnessId == w
  | .admitReconstruction _ id => validText id
  | .interpretFigure s _ => validText s.startToken

def certifiedWitnesses (c : Certified) :=
  (failures c).all fun (g,t,w) =>
    w.isSome && checkRequires c.p.model (g.erase t) () t &&
      findCounterexample c.p.model (g.erase t) () == w

def complete (c : Certified) :=
  c.p.size ≤ switchLimit && c.answer.isSome &&
  supportSets c == findAllMinimalSupports c.p.model () c.p.universe &&
  (supportSets c).all (fun g => checkMinimalSupport c.p.model g ())

/-- Replay the complete book context once per indexed file. Compare every
registered sentence, including where a reading still has skipped tokens. -/
def readBook (lang : String) (text : String) : List TextLogic.Reading :=
  let lex := if lang == "grc" then TextLogic.greekLex else TextLogic.hebrewLex
  let rows := ((text.replace "\r" "").splitOn "\n").filterMap TextLogic.parseRow
  let ns := TextLogic.buildNodes lex (TextLogic.sentencesOf rows)
  let table : Std.HashMap String (List String × List String) :=
    ns.foldl (fun m n => n.table.foldl (fun acc e => acc.insertIfNew e.1 e.2) m) {}
  let tb : TextLogic.Tables :=
    { key := fun i => (table.get? i).map Prod.fst
      refs := fun i => ((table.get? i).map Prod.snd).getD [] }
  let frames := TextLogic.framesOf lex (TextLogic.sentenceHeads ns) "" false
  TextLogic.readNodes lex tb [] (ns.zip frames) [] [] false none

def identical (row : RawRow) (r : TextLogic.Reading) :=
  row.refs == r.refs && row.text == r.form.render && row.skipped == r.skipped && row.rules == r.rules

open TextLogic.Reason.Tests in
private def fixtures (s : Study) :=
  let rows := s.passages.flatMap (·.raw)
  let rs := eden [] ++ luke ++ romans
  checkGarden (eden []) && checkEden (eden []) && checkLuke luke &&
    ["GEN 2:15","GEN 2:16","GEN 2:17","GEN 3:7","LUK 4:10","LUK 4:12","ROM 5:18"].all
      fun v => rows.any fun a => a.text == (atVerse rs v).form.render && a.refs.contains v

private def references (j : Json) (side : String) :=
  (j.getObjValAs? (List String) side).toOption.getD []

/-- Recover the interned labels and both ordered address streams from the
actual readings. A valid integer difference alone cannot check the labels. -/
private def replayDiff (rs : List TextLogic.Reading) (j : Json) : Bool :=
  let side := fun k => TextLogic.Diff.nodes (rs.filter fun r => r.refs.any (references j k).contains)
  let a := side "left"
  let b := side "right"
  let table := (a ++ b).eraseDups
  field j "nodes" == toJson table &&
    field j "before" == toJson (a.map (table.idxOf ·)) &&
    field j "after" == toJson (b.map (table.idxOf ·))

def replay (root : System.FilePath) : IO Bool := do
  let .ok s := study | return false
  unless ← root.isDir do
    IO.println "TL002 local corpus absent. Embedded fixtures and snapshot checks only."
    return fixtures s
  unless groundings.length == s.passages.length do return false
  let diffRefs := s.diffs.flatMap fun j => references j "left" ++ references j "right"
  let mut excerpts := []
  let mut count := 0
  for file in (s.passages.map (·.file) ++ ["grc/09-galatians.tlr","hbo/05-Deu.tlr"]).eraseDups do
    let [lang,book] := file.splitOn "/" | return false
    unless ["hbo","grc"].contains lang && book.endsWith ".tlr" && !book.contains '\\' do return false
    let text ← IO.FS.readFile (root / lang / book)
    let digest := sha256 text
    let readings := readBook lang text
    excerpts := excerpts ++ readings.filter (fun r => r.refs.any diffRefs.contains)
    for (p,model) in (s.passages.zip groundings).filter (fun pair => pair.1.file == file) do
      unless p.corpusHash == digest do
        IO.eprintln ("TL001 corpus digest mismatch " ++ file)
        return false
      let refs := p.raw.flatMap (·.refs)
      let rs := readings.filter fun r => r.refs.any refs.contains
      -- Match the registered contiguous window even if a boundary sentence
      -- happens to share a reference with the next passage.
      let some i := (List.range rs.length).find? (fun i =>
          let window := (rs.drop i).take p.raw.length
          let al := TextLogic.Reason.aliases window
          window.length == p.raw.length && (p.raw.zip window).all fun (a,r) =>
            identical a r && a.account == TextLogic.Reason.readingCtx al r) | do
        IO.eprintln ("TL002 reading mismatch " ++ p.id)
        return false
      let pb := TextLogic.Reason.Problem.build {} ((rs.drop i).take p.raw.length)
      unless pb.nforms.toList = model.forms do
        IO.eprintln ("TL002 grounded premise mismatch " ++ p.id)
        return false
      count := count + p.raw.length
  unless s.diffs.all (replayDiff excerpts) do
    IO.eprintln "TL002 speech address or content mismatch"
    return false
  IO.println s!"TL002 speech replay: {s.diffs.length} comparisons reproduced"
  IO.println s!"TL002 raw replay: {s.passages.length} passages, {count} sentence records and {groundings.length} grounded premise sets reproduced"
  return count == 272

def stressCases (s : Study) : List (String × Bool) := Id.run do
  let b := s.b
  let c := b.catalog
  let some p := b.profiles.head? | return []
  let some t := c.tags.head? | return []
  let some w := c.witnesses.head? | return []
  let bad := fun ids => !(auditProfile c b.digest {p with id := "test", selected := ids}).isEmpty
  let failCatalog := fun x => !(auditCatalog x).isEmpty
  let clash : Problem := ⟨2,[[0]],[(0,1)]⟩
  return [
    ("unregistered",bad ["unregistered"]),
    ("prerequisite",bad ["S1"]),
    ("exclusive",bad ["N1","N2"]),
    ("hash",!(auditProfile c b.digest {p with grammarHash := ""}).isEmpty),
    ("raw",!(auditProfile c b.digest {p with selected := ["W1"]}).isEmpty),
    ("duplicate",failCatalog {c with tags := t :: c.tags}),
    ("citation",failCatalog {c with tags := {t with citation := ""} :: c.tags.tail}),
    ("anchor",failCatalog {c with witnesses := {w with text := ""} :: c.witnesses.tail}),
    ("repair",failCatalog {c with tags := {t with interventionKind := .grammarDefect} :: c.tags.tail}),
    ("supply",failCatalog {c with claims := c.claims.map fun q =>
      if q.id == "fragment_supply" then {q with routes := [[]]} else q}),
    ("budget",(solve ⟨switchLimit+1,[[]],[]⟩ [[]]).isNone),
    ("inconsistent",!checkEntails clash.model [0,1] () && !profileInvariant clash [[0,1]]),
    ("diff",s.diffs.all fun j => !diffOK (j.setObjVal! "added" (toJson ([] : Bits))))]

/-- Site, source and compiler checks are supplied by the DDF registry.
The foundation check is supplied by the environment walker. -/
def checks (s : Study) (bindings foundations : Bool) : List (String × Bool) := Id.run do
  let b := s.b
  let c := b.catalog
  let ps := s.passages
  let report := field s.doc "overlay"
  let raw : RawGrammar (List String) := ⟨rulesHash,ps.map (·.reportHash)⟩
  let valid := auditCatalog c
  let gs := b.profiles
  let ids := c.tags.map (·.id)
  let score := field (field s.doc "allusion") "measurements"
  let mutations := stressCases s
  return [
    ("TL001",bindings && ps.length == 34 && decide (ps.map (·.id)).Nodup &&
      c.witnesses.all fun w => sha256 w.text == w.anchor.sourceHash),
    ("TL002",groundings.length == ps.length && ((ps.zip groundings).all fun (p,g) =>
        p.modelTheorem == g.name.toString && !g.forms.isEmpty) && fixtures s && sha256 (studyText.replace "\r\n" "\n") == studyHash &&
      ps.all (fun p => p.verified && p.reportHash.length == 64 && p.corpusHash.length == 64 &&
        !p.raw.isEmpty && p.z3.length == 2 && p.z3.head? == p.z3.getLast? &&
        (p.raw.flatMap (·.skipped)).length == p.skipped &&
        p.raw.all (fun r => !r.refs.isEmpty && r.free_vars.isEmpty)) &&
      (ps.map fun p => p.z3.headD 0).sum == 67 && s.diffs.length == 7 && s.diffs.all diffOK),
    ("TL003",gs.all fun p => (applyProfile raw p (fun pr _ => pr.selected)).raw.output == raw.output),
    ("TL004",decide ids.Nodup && c.tags.all fun t => validText t.citation && validText t.justification),
    ("TL005",c.tags.all (fun t => actionValid c t.action) && valid.isEmpty),
    ("TL006",c.claims.all (traceable c)),
    ("TL007",c.witnesses.all fun w => (!w.isExtant || !w.requiresReconstruction) &&
      ((w.status == .lacuna) == w.text.isEmpty)),
    ("TL008",gs.all (fun p => (auditProfile c b.digest p).isEmpty) &&
      mutations.length == 13 && mutations.all Prod.snd),
    ("TL009",certified.all fun x => x.gs.all (checkSat x.p.model)),
    ("TL010",s.rows.length == certified.length && certified.length == c.claims.length &&
      certified.zipIdx.all (fun (x,i) => aligned s i x)),
    ("TL011",c.tags.all (fun t => t.action.anchors.all fun a => (c.span a).isSome) &&
      ["lxx","grc","hbo"].all fun k => field (field (field score k) "counts") "morph_ordered" == toJson 1),
    ("TL012",c.tags.all (fun t => typedAction t.action)),
    ("TL013",certified.all certifiedWitnesses && (certified.flatMap failures).length == 32),
    ("TL014",certified.all complete && field report "invariants" ==
      toJson ((certified.filter (·.invariant)).map (·.id))),
    ("TL015",(solve ⟨switchLimit+1,[[]],[]⟩ [[]]).isNone && s.rows.all fun j => field j "complete" == toJson true),
    ("TL016",certified.all fun x => x.gs.all fun g =>
      checkEntails x.p.model g () == (supportSets x).any (fun r => r.all g.contains)),
    ("TL017",rulesHash == grammarHash && c.grammarHash == rulesHash && b.runHash == runHash &&
      field report "runHash" == toJson runHash && field report "catalogHash" == toJson b.digest &&
      field s.doc "grammarHash" == toJson rulesHash),
    ("TL018",foundations),
    ("TL019",gs.all fun p => (c.selectedTags p.selected).all (fun t => !t.repair)),
    ("TL020",gs.length == 9 && field report "profiles" == toJson gs &&
      (gs.find? (·.id == "Raw")).any (·.selected.isEmpty) && (ps.drop 26).all (·.skipped == 0))]

end DDF.Kernel.TextLogicBridge
