import TextLogic
import TextLogic.Overlay.Live
import TextLogic.Overlay.Report
import Std.Data.HashMap

/-!
# Command line

    textlogic read <file.tlr> [<verse> ...] [<kind>@<word id>=<answer> ...]
    textlogic corpus <corpus dir> <out dir>
    textlogic overlay <catalog.json> [--out <dir>]
    textlogic overlay-hash <catalog.json>
    textlogic reason <file.tlr> <verses> --overlay <catalog.json> [--profile <name>]
    textlogic reason <file.tlr> <verses> ... [--trust <holder>] [--generics] [--literal]
                     [--no-choices] [--out <dir>] [<kind>@<word id>=<answer> ...]

`read` prints what the rules make of each sentence that covers one of the
verses. A verse is written as in the row files, for example `"1CO 15:13"`.
An argument such as `time@230090050031=future` answers an open question the
way the caller wants it answered; the printed form then follows that answer.

`corpus` reads every row file under `<corpus dir>/grc` and `<corpus dir>/hbo`
and writes one JSON line per sentence to `<out dir>/<lang>/<book>.jsonl`,
plus `<out dir>/coverage.json` with counts per language.

`reason` takes the sentences from the first to the last verse named (a range
may be written `"1CO 15:12-20"`) and reports whether what they say can hold
together, what they force without stating it, and whether the steps the text
marks go through. `--trust say:<holder>` counts what that holder says as
holding in the account that reports it (`--trust "*"` for every speaker);
`--generics` reads "X characteristically is Y" as "every X is Y". A statement
built on words that the outside notes mark as a metaphor, a personification,
a hyperbole or irony is kept apart from the literal statements; `--literal`
reads every statement as it stands. For every conclusion the reading choices
in the sentences it rests on are answered the other way, one at a time, to
see whether it still stands; `--no-choices` skips that. With `--out`, the
report, the same problems for outside provers (SMT-LIB and TPTP) and a Lean
file of theorems are written to that directory.
-/

open TextLogic

/-- Language and rows of a row file. -/
def loadRows (path : System.FilePath) : IO (String × List RawNode) := do
  let lines ← IO.FS.lines path
  let lang :=
    match lines[0]? with
    | some header => ((header.splitOn "\t").drop 1).headD ""
    | none => ""
  unless ["grc", "hbo"].contains lang do
    throw (IO.userError s!"{path}: invalid or missing language header")
  let data := lines.toList.filter fun l => !l.isEmpty && !l.startsWith "#"
  let rows := data.filterMap parseRow
  unless rows.length == data.length && !rows.isEmpty &&
      rows.all (fun r => r.isSentence || r.isGroup || r.isWord) do
    throw (IO.userError s!"{path}: malformed or missing text rows")
  return (lang, rows)

def lexOf (lang : String) : Lex := if lang == "grc" then greekLex else hebrewLex

/-- Tables backed by a hash map, for whole books. -/
def hashTables (nodes : List Node) : Tables :=
  let map : Std.HashMap String (List String × List String) :=
    nodes.foldl (fun m n => n.table.foldl (fun m e => m.insertIfNew e.1 e.2) m) {}
  { key := fun id => (map.get? id).map fun e => e.1
    refs := fun id =>
      match map.get? id with
      | some e => e.2
      | none => [] }

/-- An answer to an open question, written `kind@word id=answer`. -/
def parsePick (s : String) : Option (String × String × String) :=
  match s.splitOn "@" with
  | [kind, rest] =>
    (match rest.splitOn "=" with
     | [anchor, label] => some (kind, anchor, label)
     | _ => none)
  | _ => none

/-- Read a whole row file. -/
def readFile (path : System.FilePath) (picks : List (String × String × String) := []) :
    IO (String × List Reading) := do
  let (lang, rows) ← loadRows path
  let lex := lexOf lang
  let nodes := buildNodes lex (sentencesOf rows)
  if nodes.isEmpty then throw (IO.userError s!"{path}: invalid tree depths or missing sentences")
  let tb := hashTables nodes
  let frames := framesOf lex (sentenceHeads nodes) "" false
  return (lang, readNodes lex tb picks (nodes.zip frames) [] [] false none)

/-- `"1CO 15:12-20"` as its verses; any other argument as itself. -/
def expandVerses (s : String) : List String :=
  match s.splitOn ":" with
  | [chapter, vs] =>
    (match vs.splitOn "-" with
     | [a, b] =>
       (match a.toNat?, b.toNat? with
        | some x, some y => (List.range (y + 1 - x)).map fun k => chapter ++ ":" ++ toString (x + k)
        | _, _ => [s])
     | _ => [s])
  | _ => [s]

def cmdRead (path : String) (args : List String) : IO Unit := do
  let picks := args.filterMap parsePick
  let verses := (args.filter fun a => (parsePick a).isNone).flatMap expandVerses
  let (_, readings) ← readFile path picks
  for r in readings do
    if verses.isEmpty || r.refs.any verses.contains then
      IO.println r.render
      IO.println ""

structure ReasonArgs where
  verses : List String := []
  picks : List (String × String × String) := []
  trusted : List String := []
  generics : Bool := false
  literal : Bool := false
  choices : Bool := true
  out : Option String := none
  overlay : Option String := none
  profile : Option String := none
  invalid : Bool := false

def parseReasonArgs : List String → ReasonArgs → ReasonArgs
  | [], acc => acc
  | "--overlay" :: file :: rest, acc =>
    parseReasonArgs rest {acc with overlay := some file, invalid := acc.invalid || acc.overlay.isSome}
  | "--profile" :: id :: rest, acc =>
    parseReasonArgs rest {acc with profile := some id, invalid := acc.invalid || acc.profile.isSome}
  | ["--profile"], acc | ["--overlay"], acc => {acc with invalid := true}
  | "--trust" :: h :: rest, acc => parseReasonArgs rest { acc with trusted := acc.trusted ++ [h] }
  | "--out" :: d :: rest, acc => parseReasonArgs rest { acc with out := some d }
  | "--generics" :: rest, acc => parseReasonArgs rest { acc with generics := true }
  | "--literal" :: rest, acc => parseReasonArgs rest { acc with literal := true }
  | "--no-choices" :: rest, acc => parseReasonArgs rest { acc with choices := false }
  | a :: rest, acc =>
    match parsePick a with
    | some p => parseReasonArgs rest { acc with picks := acc.picks ++ [p] }
    | none => parseReasonArgs rest { acc with verses := acc.verses ++ expandVerses a }

def cmdReason (path : String) (args : List String) : IO UInt32 := do
  let a := parseReasonArgs args {}
  if a.invalid || (a.profile.isSome && a.overlay.isNone) then
    throw (IO.userError "expected --overlay <file> [--profile <name>] once")
  if a.overlay.isSome && (a.literal || a.generics || !a.trusted.isEmpty || !a.picks.isEmpty) then
    throw (IO.userError "TL003 use only catalog selections when comparing with Raw")
  let (lang, rows) ← loadRows path
  let lex := lexOf lang
  let nodes := buildNodes lex (sentencesOf rows)
  if nodes.isEmpty then throw (IO.userError s!"{path}: invalid tree depths or missing sentences")
  let tb := hashTables nodes
  let frames := framesOf lex (sentenceHeads nodes) "" false
  -- read the book from its beginning (what is said in one sentence can
  -- depend on the sentences before it) as far as the sentence numbered `upTo`
  let readAll (picks : List (String × String × String)) (upTo : Nat) : List Reading :=
    readNodes lex tb picks ((nodes.zip frames).take upTo) [] [] false none
  let readings := readAll a.picks nodes.length
  let hits := (List.range readings.length).filter fun i =>
    match readings[i]? with
    | some r => r.refs.any a.verses.contains
    | none => false
  match hits.head?, hits.getLast? with
  | some first, some last =>
    let slice {α : Type} (xs : List α) := (xs.drop first).take (last + 1 - first)
    let raw := slice readings
    let ns := slice nodes
    let live? ← match a.overlay with
      | none => pure none
      | some file => do
        let b ← Overlay.loadBundle file
        let header ← IO.FS.withFile path .read (fun h => h.getLine)
        let edition := (header.splitOn "\t")[2]?.getD ""
        let live ← IO.ofExcept (Overlay.prepare b (a.profile.getD "Raw") edition ns raw)
        pure (some live)
    let opts : Reason.Options :=
      { genericsAsRules := a.generics, trusted := a.trusted, literal := a.literal }
    let title := " ".intercalate (args.filter fun x => (parsePick x).isNone && !x.startsWith "--" &&
      !a.trusted.contains x && a.out != some x && a.overlay != some x && a.profile != some x)
    let run (rs : List Reading) (picks : List (String × String × String))
        (mark : List Reading → List Reading) :=
      let analysed := Reason.analyse lex opts title rs
      if a.choices then
        analysed.checkChoices fun extra =>
          mark (slice (readAll (extra ++ picks) (last + 2)))
      else analysed
    let (chosen,report,baseline?) ← match live? with
      | none => pure (raw,run raw a.picks id,none)
      | some live => do
        let branch := Overlay.applyProfile ⟨live.bundle.catalog.grammarHash,raw⟩ live.profile
          (fun _ rs => live.mark ns (if live.picks.isEmpty then rs else
            slice (readAll live.picks (last + 2))))
        IO.ofExcept (live.checkPicks branch.curated)
        let base := run branch.raw.output [] id
        IO.println ("RAW\n" ++ base.render ++ "\n" ++ live.header)
        pure (branch.curated,run branch.curated live.picks (live.mark ns),some (live,base))
    IO.println report.render
    match a.out with
    | some dir =>
      let d : System.FilePath := dir
      IO.FS.createDirAll d
      if let some (live,base) := baseline? then
        IO.FS.writeFile (d / "raw_report.json") (base.json ++ "\n")
        IO.FS.writeFile (d / "raw_report.txt") base.render
        let comparison ← IO.ofExcept (live.comparison base report)
        IO.FS.writeFile (d / "overlay_comparison.json") (comparison ++ "\n")
      IO.FS.writeFile (d / "report.txt") report.render
      IO.FS.writeFile (d / "report.json") (report.json ++ "\n")
      IO.FS.writeFile (d / "Certificates.lean") report.certificates
      -- Publish a compact model even when there are no derived conclusions.
      -- The bridge can check this valuation by reduction without a search.
      let fs := (Reason.Problem.build opts chosen).nforms.toList
      let model ← if report.modelChecked then do
          let some asg := Reason.search fs [] | throw (IO.userError "Missing model")
          let trues := ((asg.filter Prod.snd).map Prod.fst).eraseDups
          let mask := trues.foldl (fun (m : Nat) i => m ||| (1 <<< i)) 0
          unless fs.all (PForm.eval mask.testBit) do throw (IO.userError "Invalid packed model")
          let ids := report.derived.filterMap fun f => f.numeric.map fun (indices,goal) =>
            Json.obj [("indices",Json.arr (indices.map toString)),("goal",Json.str (Reason.nformLean goal))]
          unless ids.length == report.derived.length do throw (IO.userError "Missing proof index")
          pure (Json.obj [("premises",Json.strs (fs.map Reason.nformLean)),
            ("mask",Json.str (toString mask)), ("forced",Json.arr ids)])
        else pure "null"
      IO.FS.writeFile (d / "model.json") (model ++ "\n")
      let mut manifest : List String := []
      let emit (name kind expect what : String) (p : Reason.FolProblem) :
          IO String := do
        IO.FS.writeFile (d / (name ++ ".smt2")) (p.smt (title ++ ": " ++ what))
        IO.FS.writeFile (d / (name ++ ".p")) (p.tptp (title ++ ": " ++ what))
        return Json.obj [("file", Json.str (name ++ ".smt2")), ("kind", Json.str kind),
                         ("expect", Json.str expect), ("what", Json.str what)]
      -- can the premises hold together?
      let whole := Reason.folProblem opts chosen none
      let e ← emit "premises" "together" (if report.conflict.isNone then "sat" else "unsat")
        "can the premises hold together?" whole
      manifest := manifest ++ [e]
      -- the steps the text marks
      for (k, s) in (List.range report.steps.length).zip report.steps do
        let t := s.targetSent - 1
        match chosen[t]? with
        | some goal =>
          let before := chosen.take t
          let prem := if s.kind == "therefore" then before
            else before ++ (match chosen[t + 1]? with
              | some g => [g]
              | none => [])
          let e ← emit ("step_" ++ toString (k + 1)) "step"
            (if s.finding.holds then "unsat" else "not-unsat")
            (s.kind ++ ": " ++ s.target) (Reason.folProblem opts prem (some goal) chosen)
          manifest := manifest ++ [e]
        | none => pure ()
      -- what is forced without being stated
      for (k, f) in (List.range report.derived.length).zip report.derived do
        match f.goal with
        | some (g, positive) =>
          match Reason.folProblemAtom opts chosen g positive with
          | some p =>
            let e ← emit ("forced_" ++ toString (k + 1)) "forced" "unsat" f.statement p
            manifest := manifest ++ [e]
          | none => pure ()
        | none => pure ()
      IO.FS.writeFile (d / "exports.json") (Json.arr manifest ++ "\n")
      IO.println ("written to " ++ dir)
    | none => pure ()
    return 0
  | _, _ =>
    IO.eprintln "no sentence covers the verses named"
    return 1

structure Stats where
  sentences : Nat := 0
  words : Nat := 0
  skipped : Nat := 0
  unread : Nat := 0
  full : Nat := 0
  freeVar : Nat := 0
  choices : Nat := 0
  rules : Std.HashMap String Nat := {}
  kinds : Std.HashMap String Nat := {}

def Stats.add (s : Stats) (r : Reading) : Stats :=
  let unread := r.form.unreadWords + (r.background.map fun φ => φ.unreadWords).sum
  { sentences := s.sentences + 1
    words := s.words + r.words
    skipped := s.skipped + r.skipped.length
    unread := s.unread + unread
    full := s.full + (if r.skipped.isEmpty && unread == 0 then 1 else 0)
    freeVar := s.freeVar + (if r.freeVars.isEmpty then 0 else 1)
    choices := s.choices + r.choices.length
    rules := r.rules.foldl (fun m x => m.insert x (m.getD x 0 + 1)) s.rules
    kinds := r.choices.foldl (fun m c => m.insert c.kind (m.getD c.kind 0 + 1)) s.kinds }

def counts (m : Std.HashMap String Nat) : String :=
  let sorted := m.toList.toArray.qsort (fun a b => a.2 > b.2) |>.toList
  Json.obj (sorted.map fun kv => (kv.1, toString kv.2))

def Stats.json (s : Stats) : String :=
  Json.obj [("sentences", toString s.sentences), ("words", toString s.words),
            ("words_not_read", toString s.skipped), ("words_unread_in_forms", toString s.unread),
            ("sentences_fully_read", toString s.full),
            ("sentences_with_free_variable", toString s.freeVar),
            ("choices", toString s.choices), ("choice_kinds", counts s.kinds),
            ("rules", counts s.rules)]

def cmdCorpus (corpus out : String) : IO Unit := do
  let mut report : List (String × String) := []
  for lang in ["grc", "hbo"] do
    let dir : System.FilePath := corpus / lang
    let outDir : System.FilePath := out / lang
    IO.FS.createDirAll outDir
    let mut stats : Stats := {}
    let entries ← dir.readDir
    let files := (entries.map fun e => e.path).qsort (fun a b => a.toString < b.toString)
    for path in files do
      if path.extension == some "tlr" then
        let (_, readings) ← readFile path
        let name := (path.fileStem.getD "book") ++ ".jsonl"
        IO.FS.writeFile (outDir / name) ("\n".intercalate (readings.map Json.reading) ++ "\n")
        for r in readings do
          stats := stats.add r
        IO.println s!"{lang} {name}: {readings.length} sentences"
    report := report ++ [(lang, stats.json)]
    let pct := if stats.words == 0 then 0 else (stats.words - stats.skipped) * 1000 / stats.words
    IO.println s!"{lang}: {stats.sentences} sentences, {stats.words} words, read {pct / 10}.{pct % 10}%, fully read sentences {stats.full}, free variables in {stats.freeVar}"
  IO.FS.writeFile ((out : System.FilePath) / "coverage.json") (Json.obj report ++ "\n")

def cmdDiff (left a right b dir : String) : IO UInt32 := do
  let passage (file refs : String) := do
    let (_, rs) ← readFile file
    let span := expandVerses refs
    pure (rs.filter fun r => r.refs.any span.contains)
  TextLogic.Diff.run (← passage left a) (← passage right b) dir

def main (args : List String) : IO UInt32 := do
  -- Each CLI job reads books sequentially. The batch driver owns the worker pool.
  let args := match args.reverse with
    | "2" :: "--workers" :: rest => rest.reverse
    | _ => args
  match args with
  | "read" :: path :: verses =>
    cmdRead path verses
    return 0
  | ["corpus", corpus, out] =>
    cmdCorpus corpus out
    return 0
  | ["diff", f, a, g, b] => cmdDiff f a g b "out/diff"
  | ["diff", f, a, g, b, "--out", dir] => cmdDiff f a g b dir
  | ["overlay", file] => Overlay.runOverlay file "out/overlay"
  | ["overlay", file, "--out", dir] => Overlay.runOverlay file dir
  | ["overlay-hash", file] => Overlay.showHashes file
  | "reason" :: path :: rest => cmdReason path rest
  | _ =>
    IO.eprintln "usage: textlogic read <file.tlr> [<verse> ...] [<kind>@<word id>=<answer> ...] | textlogic corpus <corpus dir> <out dir> | textlogic reason <file.tlr> <verses> ... [--trust <holder>] [--generics] [--literal] [--no-choices] [--out <dir>] [--overlay <catalog.json> [--profile <name>]] | textlogic overlay <catalog.json> [--out <dir>] | textlogic overlay-hash <catalog.json> | textlogic diff <file> <verses> <file> <verses> [--out <dir>]"
    return 2
