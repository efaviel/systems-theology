import TextLogic.Reason.Search
import TextLogic.Reason.Export
import TextLogic.Json

/-!
# What a passage commits to

Given the readings of a passage, this module answers four questions and says
for each answer what it rests on. Where a marked step does not go through, it
says what would close it; and for every conclusion it can say whether the
conclusion stands when a sentence it rests on is read the other way.

1. Can everything the passage says hold together? If not, which statements
   are the smallest set that cannot?
2. What does the passage force that none of its sentences states?
3. Where the text itself marks a step ("therefore", "for"), does the step go
   through on what the passage states, and on which statements?
4. Which statements does the text itself tie together inside a sentence
   ("because", "if", "so that")?

Every positive answer names a smallest set of premises, and says whether that
small problem was decided again by the procedure proved correct in
`TextLogic.Reason.Prop`. The confirmed ones are also written out as Lean
theorems, so that the Lean kernel can check them with nothing else trusted.
-/

namespace TextLogic.Reason

open TextLogic

/-- Something that would close a step the text marks but the passage's own
statements do not carry. -/
structure Gap where
  /-- "case", "later", "assumption", "link", "new" or "none". -/
  kind : String
  text : String
  deriving Inhabited

/-- One reading choice answered the other way, and whether a conclusion still
stands then. -/
structure ChoiceCheck where
  sentence : String
  kind : String
  anchor : String
  taken : String
  other : String
  rule : String
  stands : Bool
  deriving Inhabited

/-- A conclusion with what it rests on. -/
structure Finding where
  /-- What is concluded, in words of the logical form. -/
  statement : String
  holds : Bool
  /-- Labels and notes of the premises used. -/
  support : List (String × String) := []
  confirmed : Bool := false
  atoms : Nat := 0
  /-- The small problem by itself: premises and conclusion over numbered atoms. -/
  small : Option (List NForm × NForm) := none
  /-- Indices and goal before renumbering, for full-model replay. -/
  numeric : Option (List Nat × NForm) := none
  /-- What each numbered atom of the small problem stands for. -/
  legend : List (Nat × String) := []
  /-- For a forced statement: the statement, and whether it is forced to
  hold (true) or forced not to (false). -/
  goal : Option (GAtom × Bool) := none
  /-- Positions in the passage of the sentences it rests on, from 1. -/
  sents : List Nat := []
  /-- Figures of speech the outside notes mark in those sentences, where the
  statement was used as read. -/
  cautions : List String := []
  /-- The reading choices in those sentences, each answered the other way. -/
  checks : List ChoiceCheck := []
  /-- The reading choices were tried. -/
  checked : Bool := false
  deriving Inhabited

/-- A step the text marks between sentences. -/
structure Step where
  /-- The sentence that carries the connective. -/
  label : String
  conn : String
  /-- "therefore": the sentence is presented as following from what came
  before. "for": the sentence is presented as a ground of the one before. -/
  kind : String
  /-- The sentence whose derivation was tested. -/
  target : String
  finding : Finding
  /-- Position in the passage of the sentence tested, from 1. -/
  targetSent : Nat := 0
  /-- Where the step does not go through: what would close it. -/
  gaps : List Gap := []
  deriving Inhabited

/-- Two statements the text ties together inside a sentence. -/
structure Tie where
  label : String
  kind : String
  source : String
  target : String
  deriving Inhabited

structure Report where
  title : String
  readings : List Reading
  premises : List Premise
  accounts : List String
  /-- The statements cannot all hold: the smallest set found that cannot. -/
  conflict : Option Finding
  /-- A valuation satisfying every premise was found and checked. -/
  modelChecked : Bool
  derived : List Finding
  steps : List Step
  ties : List Tie
  opts : Options := {}
  /-- Statements kept apart as not meant literally: sentence and statement. -/
  apart : List (String × String) := []
  deriving Inhabited

/-- Renumber the atoms of a small problem from 0 in order of first use. -/
def renumber (ix : Index) (Γ : List NForm) (goal : NForm) :
    List NForm × NForm × List (Nat × String) :=
  let used : List Nat := (PForm.support Γ goal).reverse
  let pos (a : Nat) : Nat := (used.findIdx? (· == a)).getD 0
  let rec go : NForm → NForm
    | .atom a => .atom (pos a)
    | .tt => .tt
    | .ff => .ff
    | .neg φ => .neg (go φ)
    | .and φ ψ => .and (go φ) (go ψ)
    | .or φ ψ => .or (go φ) (go ψ)
    | .imp φ ψ => .imp (go φ) (go ψ)
  (Γ.map go, go goal, (List.range used.length).zip (used.map ix.name))

/-- The words a statement is made of: its predicate and the words of its
participants. -/
def lemmasOf (a : GAtom) : List String :=
  ((a.pred :: a.args.flatMap fun g => g.2.splitOn "/").filter fun s =>
    s != "" && s != "+" && !s.startsWith "some:" && !s.startsWith "?" &&
      !s.startsWith "@").eraseDups

/-- Figures of speech marked on words the conclusion rests on, where the
statement was used as read: marks that keep a statement apart are left out,
and so are marks on words of the sentence that the premises used do not
contain. `words` gives those words for each sentence. A note whose words were
not found is always listed. -/
def cautionsFor (opts : Options) (rs : List Reading) (words : List (Nat × List String)) :
    List String :=
  words.filterMap fun (s, ws) =>
    match rs[s - 1]? with
    | some r =>
      let used := r.figures.filter fun f =>
        !(f.2.2 == "quote" && apartKinds.contains f.1 && !opts.literal) &&
          (f.2.1 == "" || ws.contains f.2.1)
      if used.isEmpty then none
      else some (sentenceLabel (s - 1) r ++ ": " ++
        "; ".intercalate ({ r with figures := used } : Reading).figureLines)
    | none => none

/-- A passage made ready for questions: its premises with their bridges, the
atoms by number, each sentence as something to be shown, and the groups of
premises that share atoms. -/
structure Problem where
  opts : Options
  rs : List Reading
  all : Array Premise
  nforms : Array NForm
  ix : Index
  goals : Array NForm
  parts : Parts

namespace Problem

/-- `also` lists statements the caller is going to ask about, so that the
bridges reach them. -/
def build (opts : Options) (rs : List Reading) (also : List GAtom := []) : Problem :=
  let al := aliases rs
  let dom := domainOf rs
  let excluded := discourseTerms rs
  let text := textPremises opts rs
  let goalForms : List (PForm GAtom) :=
    rs.map fun r => ground { cfgFor opts dom r with discourseOnly := excluded } (readingCtx al r) false "" r.form
  let all := withBridges opts text (goalForms ++ also.map PForm.atom)
  let (ix0, nforms) := Index.forms {} (all.map fun p => p.form)
  let (ix1, ngoals) := Index.forms ix0 goalForms
  let ix := also.foldl (fun ix a => (ix.intern a).1) ix1
  { opts := opts, rs := rs, all := all.toArray, nforms := nforms.toArray, ix := ix
    goals := ngoals.toArray, parts := Parts.build ((List.range all.length).zip nforms) }

def prem (pb : Problem) : List (Nat × NForm) :=
  (List.range pb.nforms.size).zip pb.nforms.toList

def isBridge (pb : Problem) (i : Nat) : Bool :=
  match pb.all[i]? with
  | some p => p.kind == "bridge"
  | none => false

def sentOf (pb : Problem) (i : Nat) : Nat :=
  match pb.all[i]? with
  | some p => p.sent
  | none => 0

def label (pb : Problem) (i : Nat) : String :=
  match pb.all[i]? with
  | some p => p.label
  | none => "?"

def goalAt (pb : Problem) (i : Nat) : NForm := pb.goals.getD i .tt

/-- The premises that bear on the given atoms, of those `keep` lets through,
with `extra` granted on top. -/
def bearing (pb : Problem) (keep : Nat → Bool) (extra : List NForm) (seed : List Nat) :
    List (Nat × NForm) :=
  let rel := (pb.parts.relevant (seed ++ extra.flatMap atomList)).filter fun p => keep p.1
  rel ++ ((List.range extra.length).zip extra).map fun (k, f) => (pb.nforms.size + k, f)

/-- Does `goal` follow from the premises `keep` lets through, with `extra`
granted? -/
def ask (pb : Problem) (keep : Nat → Bool) (extra : List NForm) (goal : NForm) : Verdict :=
  followsFrom (pb.bearing keep extra (atomList goal)) goal

/-- Only whether `goal` follows, without the smallest set that gives it. -/
def yes (pb : Problem) (keep : Nat → Bool) (extra : List NForm) (goal : NForm) : Bool :=
  entailed (pb.bearing keep extra (atomList goal)) goal

/-- Can the premises that bear on the given atoms hold together with `extra`? -/
def together (pb : Problem) (keep : Nat → Bool) (extra : List NForm) (seed : List Nat) : Bool :=
  satisfiable ((pb.bearing keep extra seed).map fun p => p.2)

def finding (pb : Problem) (statement : String) (goal : NForm) (v : Verdict) : Finding :=
  if !v.holds then { statement := statement, holds := false }
  else
    let Γ := v.support.filterMap fun i => pb.nforms[i]?
    let (Γ', goal', legend) := renumber pb.ix Γ goal
    let sents := ((v.support.map pb.sentOf).filter fun s => s != 0).eraseDups
    let words : List (Nat × List String) := sents.map fun s =>
      (s, (v.support.flatMap fun i =>
        match pb.all[i]? with
        | some p => if p.sent == s then (PForm.collect p.form []).flatMap lemmasOf else []
        | none => []).eraseDups)
    { statement := statement, holds := true
      support := v.support.filterMap fun i => pb.all[i]?.map fun p => (p.label, p.note)
      confirmed := v.confirmed, atoms := v.atoms, small := some (Γ', goal'), numeric := some (v.support, goal), legend := legend
      sents := sents, cautions := cautionsFor pb.opts pb.rs words }

/-- A conditional that follows only because what it rests on rules its
condition out says nothing. True when the goal is not such a case: it is no
conditional, or its condition can hold together with what it rests on. -/
def condOpen (pb : Problem) (keep : Nat → Bool) (extra : List NForm) (goal : NForm) : Bool :=
  match goal with
  | .imp p _ => pb.together keep (extra ++ [p]) (atomList goal)
  | _ => true

end Problem

/-- Ties the text states inside a form. -/
def tiesOf (label : String) : Form → List Tie
  | .link k dep main =>
    { label := label, kind := k.render, source := dep.render, target := main.render } ::
      (tiesOf label dep ++ tiesOf label main)
  | .cond k p q =>
    { label := label, kind := k.render, source := p.render, target := q.render } ::
      (tiesOf label p ++ tiesOf label q)
  | .neg φ => tiesOf label φ
  | .and φ ψ => tiesOf label φ ++ tiesOf label ψ
  | .or φ ψ => tiesOf label φ ++ tiesOf label ψ
  | .all _ r b => tiesOf label r ++ tiesOf label b
  | .ex _ r b => tiesOf label r ++ tiesOf label b
  | .modal _ φ => tiesOf label φ
  | .att _ _ _ φ => tiesOf label φ
  | _ => []

def isLiteral : NForm → Bool
  | .atom _ => true
  | .neg (.atom _) => true
  | _ => false

/-! ## What a step that does not go through would need -/

def nformText (ix : Index) : NForm → String
  | .atom a => ix.name a
  | .tt => "TRUE"
  | .ff => "FALSE"
  | .neg φ => "NOT " ++ nformText ix φ
  | .and φ ψ => "(" ++ nformText ix φ ++ " AND " ++ nformText ix ψ ++ ")"
  | .or φ ψ => "(" ++ nformText ix φ ++ " OR " ++ nformText ix ψ ++ ")"
  | .imp φ ψ => "IF(" ++ nformText ix φ ++ " ; " ++ nformText ix ψ ++ ")"

/-- A code two lists of codes have in common. -/
def sharedCode (a b : String) : Option String :=
  (a.splitOn " ").find? fun x => x != "" && (b.splitOn " ").contains x

/-- How near two statements are, and in what respect. -/
structure Kin where
  score : Nat := 0
  why : List String := []
  /-- Near enough to ask whether they are one statement: they turn on the
  same word, or on two words with one entry in the dictionary of meanings. -/
  strong : Bool := false
  deriving Inhabited

/-- The word a statement turns on: in "X is Y" the Y, otherwise the verb. -/
def coreWord (a : GAtom) : String :=
  if linkingVerbs.contains a.pred then
    match a.args.find? (fun g => g.1 == "p") with
    | some g => (g.2.splitOn "/").headD a.pred
    | none => a.pred
  else a.pred

/-- Nearness of two statements of one account.

Strong, and the only grounds on which two statements are offered as one: they
turn on the same word, at another time or of other participants (4, and 5
when only the time differs), or on two words that share an entry in the
outside dictionary of meanings (3).

Weak, used only to point at the nearest statement: the words they turn on
stand in one domain of that dictionary (2), which holds opposites as readily
as likes; participants that share an entry (2) or a domain (1); and words
the two have in common (1 each, 2 at most). -/
def kinship (senses : Std.HashMap String (String × String)) (u g : GAtom) : Kin :=
  if u == g || u.ctx != g.ctx || u.isWhole || g.isWhole || u.pred == "=" || g.pred == "=" then {}
  else
    let cu := coreWord u
    let cg := coreWord g
    let sameWord := cu == cg && u.fig == g.fig && !linkingVerbs.contains cu
    let senseOf (s : String) : String × String := senses.getD s ("", "")
    let lu := lemmasOf u
    let lg := lemmasOf g
    let shared := (lu.filter lg.contains).filter fun s =>
      !(sameWord && s == cu) && !linkingVerbs.contains s
    -- a verb that only joins a subject to what is said of it is not compared
    let plain := cu != cg && !linkingVerbs.contains cu && !linkingVerbs.contains cg
    let coreEntry : Option String :=
      if plain then sharedCode (senseOf cu).1 (senseOf cg).1 else none
    let coreDomain : Option String :=
      if plain then sharedCode (senseOf cu).2 (senseOf cg).2 else none
    -- participants: words of one statement that the other does not have
    let onlyU := lu.filter fun s => !lg.contains s && s != cu && !linkingVerbs.contains s
    let onlyG := lg.filter fun s => !lu.contains s && s != cg && !linkingVerbs.contains s
    let pairs := onlyU.flatMap fun a => onlyG.map fun b => (a, b)
    let partEntry := pairs.findSome? fun (a, b) =>
      (sharedCode (senseOf a).1 (senseOf b).1).map fun c => (a, b, c)
    let partDomain := pairs.findSome? fun (a, b) =>
      (sharedCode (senseOf a).2 (senseOf b).2).map fun c => (a, b, c)
    let wordWhy : List String :=
      if !sameWord then []
      else if u.args == g.args then
        ["the same statement at another time (" ++ u.time ++ ", " ++ g.time ++ ")"]
      else if u.time == g.time then ["the same word said of other participants"]
      else ["the same word, at another time and of other participants"]
    let (coreScore, coreWhy) : Nat × List String :=
      match coreEntry, coreDomain with
      | some c, _ =>
        (3, [cu ++ " and " ++ cg ++ " share an entry in the dictionary of meanings (" ++ c ++ ")"])
      | none, some c =>
        (2, [cu ++ " and " ++ cg ++ " stand in one domain of meaning (" ++ c ++ ")"])
      | none, none => (0, [])
    let (partScore, partWhy) : Nat × List String :=
      match partEntry, partDomain with
      | some (a, b, c), _ =>
        (2, [a ++ " and " ++ b ++ " share an entry in the dictionary of meanings (" ++ c ++ ")"])
      | none, some (a, b, c) =>
        (1, [a ++ " and " ++ b ++ " stand in one domain of meaning (" ++ c ++ ")"])
      | none, none => (0, [])
    { score := (if sameWord then (if u.args == g.args then 5 else 4) else 0) + coreScore +
        partScore + min shared.length 2
      why := wordWhy ++ coreWhy ++ partWhy ++
        (if shared.isEmpty then [] else ["both speak of " ++ ", ".intercalate shared])
      strong := sameWord || coreEntry.isSome }

/-- The statements of a conclusion whose holding counts toward it: those
under an even number of negations, the condition of an "if" counting as one.
In "if there is no A, then B", these are A and B. -/
def wanted : NForm → Bool → List Nat
  | .atom a, pos => if pos then [a] else []
  | .neg φ, pos => wanted φ (!pos)
  | .and φ ψ, pos => wanted φ pos ++ wanted ψ pos
  | .or φ ψ, pos => wanted φ pos ++ wanted ψ pos
  | .imp φ ψ, pos => wanted φ (!pos) ++ wanted ψ pos
  | _, _ => []

/-- The first `n` members that pass, of the first `limit` looked at. -/
def firstThat {α : Type} (n limit : Nat) (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    if n == 0 || limit == 0 then []
    else if p x then x :: firstThat (n - 1) (limit - 1) p xs
    else firstThat n (limit - 1) p xs

/-- Which premises a marked step may rest on. `i` is the position, from 0, of
the sentence that carries the connective. "Therefore": what stands before the
sentence. "For": what stands up to the ground, without the sentence that is
to be derived. -/
def stepKeep (pb : Problem) (kind : String) (i : Nat) : Nat → Bool := fun p =>
  pb.isBridge p ||
    (if kind == "therefore" then pb.sentOf p < i + 1 else pb.sentOf p != i && pb.sentOf p ≤ i + 1)

/-- Position, from 0, of the sentence a step derives. -/
def stepTarget (kind : String) (i : Nat) : Nat := if kind == "therefore" then i else i - 1

/-- What would close a step that the passage's own statements do not carry.
Tried in this order: a case some earlier sentence states; statements made
later; an assumption the caller can switch on (`switches`); two statements,
near each other in wording or meaning, taken as one. Nothing is tried that by
itself already gives the conclusion, or that cannot hold together with what
the step rests on. Last, what the sentence states that nothing it could rest
on mentions. -/
def gapsTried (pb : Problem) (switches : List (String × Thunk Problem))
    (senses : Std.HashMap String (String × String)) (kind : String) (i : Nat) : List Gap :=
  let keep := stepKeep pb kind i
  let t := stepTarget kind i
  let goal := pb.goalAt t
  let goalAtoms := (atomList goal).eraseDups
  let prem := pb.prem
  let works (extra : NForm) : Bool :=
    !entailed [(0, extra)] goal && pb.yes keep [extra] goal &&
      pb.together keep [extra] goalAtoms && pb.condOpen keep [extra] goal
  -- the step went through only because its condition is ruled out
  let ruledOut : List Gap :=
    if pb.yes keep [] goal && !pb.condOpen keep [] goal then
      [{ kind := "empty"
         text := "What it could rest on rules its condition out, so the sentence holds " ++
           "there without saying anything." }]
    else []
  -- 1. inside a case that an earlier sentence states
  -- the nearest sentence first, and no more than three conditions of one
  -- sentence: a statement about "every ..." gives one for each thing named
  let conds : List (Nat × NForm × String) := (prem.reverse.filterMap fun p =>
    if keep p.1 && !pb.isBridge p.1 then
      (match p.2 with
       | .imp c _ => some (p.1, c, nformText pb.ix c)
       | _ => none)
    else none).foldl (fun acc c =>
      if acc.any (fun d => d.2.2 == c.2.2) ||
          (acc.filter fun d => pb.sentOf d.1 == pb.sentOf c.1).length ≥ 3 then acc
      else acc ++ [c]) []
  let inCase : List Gap := (firstThat 2 24 (fun c => works c.2.1) conds).map fun c =>
    { kind := "case"
      text := "It holds in the case that " ++ pb.label c.1 ++ " states: " ++ c.2.2 }
  -- 2. with statements made later in the passage
  let keepAll : Nat → Bool := fun p => pb.isBridge p || pb.sentOf p != t + 1
  let later : List Gap :=
    if pb.yes keepAll [] goal && pb.together keepAll [] goalAtoms && pb.condOpen keepAll [] goal then
      let vLater := pb.ask keepAll [] goal
      [{ kind := "later"
         text := "It follows once statements made later are taken in: it rests on " ++
           ", ".intercalate ((vLater.support.filter fun p => !pb.isBridge p).map pb.label) }]
    else []
  -- 3. with an assumption the caller can switch on
  let switched : List Gap := switches.filterMap fun (what, th) =>
    let pb' := th.get
    let goal' := pb'.goalAt t
    let keep' := stepKeep pb' kind i
    if pb'.yes keep' [] goal' && pb'.together keep' [] (atomList goal') &&
        pb'.condOpen keep' [] goal' then
      some { kind := "assumption", text := what }
    else none
  -- 4. with two statements taken as one
  -- what the sentences it could rest on state themselves (a bridge may name
  -- statements of any sentence, so bridges are not looked at here)
  let usable : Std.HashMap Nat Unit := prem.foldl (fun m p =>
    if keep p.1 && !pb.isBridge p.1 then (atomList p.2).foldl (fun m a => m.insert a ()) m
    else m) {}
  let usableAtoms := ((usable.toList.map fun kv => kv.1).toArray.qsort fun a b => a < b).toList.take 600
  -- the statements the step turns on: those of the sentence itself and of
  -- the premises tied to it
  let turning : List Nat :=
    (goalAtoms ++ ((pb.bearing keep [] goalAtoms).filter fun p => !pb.isBridge p.1).flatMap
      fun p => atomList p.2).eraseDups.take 60
  -- only statements a sentence words itself are pointed at: what "every ..."
  -- gives for each thing the passage names is left out
  let written : Std.HashMap (String × String × List (String × String)) Unit :=
    pb.rs.foldl (fun m r => ((r.form :: r.background).flatMap writtenAtoms).foldl (fun m a =>
      let g := gatom [] a
      m.insert (g.pred, g.time, g.args) ()) m) {}
  let near (g : Nat) (atLeast : Nat) : List (Nat × Nat × Kin) :=
    match pb.ix.atoms[g]? with
    | none => []
    | some ga => usableAtoms.filterMap fun u =>
      match pb.ix.atoms[u]? with
      | some ua =>
        if u == g || !written.contains (ua.pred, ua.time, ua.args) then none
        else
          let k := kinship senses ua ga
          if k.score ≥ atLeast then some (u, g, k) else none
      | none => none
  let byScore (xs : List (Nat × Nat × Kin)) : List (Nat × Nat × Kin) :=
    (xs.toArray.qsort fun a b =>
      a.2.2.score > b.2.2.score || (a.2.2.score == b.2.2.score && a.1 < b.1)).toList
  let ranked := ((byScore ((turning.flatMap fun g => near g 3).filter fun x => x.2.2.strong)).filter
    fun x => x.1 < x.2.1 || !turning.contains x.1).take 40
  let asOne (u g : Nat) : NForm := .and (.imp (.atom u) (.atom g)) (.imp (.atom g) (.atom u))
  let links : List Gap := (firstThat 2 40 (fun x => works (asOne x.1 x.2.1)) ranked).map fun x =>
    { kind := "link"
      text := "It follows if these are taken as one statement:  " ++ pb.ix.name x.1 ++
        "   and   " ++ pb.ix.name x.2.1 ++ "  (" ++ "; ".intercalate x.2.2.why ++ ")" }
  -- 5. what the sentence states that nothing it could rest on mentions
  let isPlain (g : Nat) : Bool := match pb.ix.atoms[g]? with
    | some a => !a.isWhole
    | none => false
  -- what it asserts first, then what it only supposes
  let asserted := wanted goal true
  let missing := goalAtoms.filter fun g => !usable.contains g && isPlain g
  let ordered := (missing.filter asserted.contains) ++ missing.filter fun g => !asserted.contains g
  let news : List Gap := (ordered.take 3).map fun g =>
    { kind := "new"
      text := "It speaks of what no statement it could rest on mentions:  " ++ pb.ix.name g ++
        (match (byScore (near g 2)).head? with
         | some x => ".  Nearest:  " ++ pb.ix.name x.1 ++ "  (" ++ "; ".intercalate x.2.2.why ++ ")"
         | none => ".  Nothing near it stands there.") }
  let closers := inCase ++ later ++ switched ++ links
  let rest := if closers.isEmpty then news else []
  if ruledOut.isEmpty && closers.isEmpty && rest.isEmpty then
    [{ kind := "none"
       text := "Every statement it is made of is mentioned by what it could rest on, but " ++
         "none of the things tried settles it." }]
  else ruledOut ++ closers ++ rest

/-- What would close a step that does not go through, or why it cannot be
tested: the passage begins with the sentence that is said to follow, or the
sentence to be shown was not read in full. -/
def gapsOf (pb : Problem) (switches : List (String × Thunk Problem))
    (senses : Std.HashMap String (String × String)) (kind : String) (i : Nat) : List Gap :=
  let t := stepTarget kind i
  let unread : Nat := match pb.rs[t]? with
    | some x => x.form.unreadWords
    | none => 0
  if kind == "therefore" && i == 0 then
    [{ kind := "outside"
       text := "The passage begins with this sentence, so what it is said to follow from " ++
         "stands before the passage. Begin the passage earlier to test the step." }]
  else if unread > 0 then
    [{ kind := "unread"
       text := toString unread ++ " words of the sentence to be shown were not read by any " ++
         "rule, so it cannot be shown to follow from anything." }]
  else gapsTried pb switches senses kind i

/-! ## The analysis -/

/-- Meaning codes of the passage's words: entry and domain by lemma. A word
with several senses in the passage keeps the codes of all of them. -/
def sensesOf (rs : List Reading) : Std.HashMap String (String × String) :=
  let add (old new : String) : String :=
    " ".intercalate (((old.splitOn " ") ++ (new.splitOn " ")).filter fun c => c != "").eraseDups
  rs.foldl (fun m r => r.senses.foldl (fun m s =>
    match m.get? s.1 with
    | some old => m.insert s.1 (add old.1 s.2.1, add old.2 s.2.2)
    | none => m.insert s.1 (add "" s.2.1, add "" s.2.2)) m) {}

/-- Analyse the readings of a passage. -/
def analyse (lex : Lex) (opts : Options) (title : String) (rs : List Reading) : Report :=
  let pb := Problem.build opts rs
  let prem := pb.prem
  let indexed := (List.range rs.length).zip rs
  let everything : Nat → Bool := fun _ => true
  -- 1. can it all hold together?
  let clash := conflict prem
  let conflictFinding := clash.map fun v => pb.finding "the statements cannot all hold" .ff v
  let model : Option (List (Nat × Bool)) :=
    if clash.isSome then none else search (prem.map fun p => p.2) []
  let modelChecked := match model with
    | some asg => checksModel (prem.map fun p => p.2) asg
    | none => false
  -- 2. what is forced without being stated
  let textIdx := prem.filter fun p => !pb.isBridge p.1
  let stated : Std.HashMap Nat Unit :=
    textIdx.foldl (fun m p =>
      match p.2 with
      | .atom a => m.insert a ()
      | .neg (.atom a) => m.insert a ()
      | _ => m) {}
  let candidates : List Nat :=
    ((textIdx.filter fun p => !isLiteral p.2).flatMap fun p => atomList p.2).eraseDups.filter
      fun a =>
        !stated.contains a &&
          (match pb.ix.atoms[a]? with
           | some g => !(g.args.any fun x => x.2.startsWith "some:")
           | none => false)
  let enough (v : Verdict) : Bool :=
    v.holds && (v.support.filter fun i => !pb.isBridge i).length ≥ 2
  -- A statement can only be forced to hold if it holds in the valuation that
  -- was found, and only be forced not to if it does not hold there. What the
  -- valuation leaves open can go either way and is forced neither way.
  let fixed : Std.HashMap Nat Bool := match model with
    | some asg => if modelChecked then asg.foldl (fun m p => m.insertIfNew p.1 p.2) {} else {}
    | none => {}
  -- A one-bit variant of the checked model is a counterexample whenever
  -- every premise mentioning the bit remains true. No search is needed.
  let uses : Std.HashMap Nat (List NForm) := prem.foldl (fun m (_,f) =>
    (atomList f).foldl (fun m a => m.insert a (f :: m.getD a [])) m) {}
  let canFlip (a : Nat) : Bool :=
    modelChecked && (uses.getD a []).all (PForm.eval fun i =>
      let b := fixed.getD i false
      if i == a then !b else b)
  let tryYes (a : Nat) : Option Finding :=
    let yes := pb.ask everything [] (.atom a)
    if enough yes then
      some { pb.finding (pb.ix.name a) (.atom a) yes with
             goal := pb.ix.atoms[a]?.map fun x => (x, true) }
    else none
  let tryNo (a : Nat) : Option Finding :=
    let no := pb.ask everything [] (.neg (.atom a))
    if enough no then
      some { pb.finding ("NOT " ++ pb.ix.name a) (.neg (.atom a)) no with
             goal := pb.ix.atoms[a]?.map fun x => (x, false) }
    else none
  let derived : List Finding :=
    if clash.isSome then []
    else candidates.filterMap fun a =>
      if canFlip a then none else if modelChecked then
        (match fixed.get? a with
         | some true => tryYes a
         | some false => tryNo a
         | none => none)
      else (tryYes a).orElse fun _ => tryNo a
  -- 3. the steps the text marks
  let hasSay := pb.ix.atoms.any fun a => a.ctx.any fun h => h.startsWith "say:"
  let hasGeneric := pb.ix.atoms.any fun a => a.pred == "[characteristically]"
  let hasFigure := pb.ix.atoms.any fun a => a.fig != ""
  let switches : List (String × Thunk Problem) :=
    (if hasSay && !opts.trusted.contains "*" then
       [("It follows if what the speakers say is counted as so (--trust \"*\").",
         Thunk.mk fun _ => Problem.build { opts with trusted := ["*"] } rs)]
     else []) ++
    (if hasGeneric && !opts.genericsAsRules then
       [("It follows if what is said to be characteristically so is read as a rule (--generics).",
         Thunk.mk fun _ => Problem.build { opts with genericsAsRules := true } rs)]
     else []) ++
    (if hasFigure && !opts.literal then
       [("It follows if the statements kept apart as not literal are read as they stand (--literal).",
         Thunk.mk fun _ => Problem.build { opts with literal := true } rs)]
     else [])
  let senses := sensesOf rs
  let stepOf (i : Nat) (label conn kind : String) : Option Step :=
    let t := stepTarget kind i
    match rs[t]? with
    | some target =>
      let keep := stepKeep pb kind i
      let v0 := pb.ask keep [] (pb.goalAt t)
      let v : Verdict := if v0.holds && !pb.condOpen keep [] (pb.goalAt t) then { holds := false } else v0
      some { label := label, conn := conn, kind := kind, target := sentenceLabel t target
             targetSent := t + 1
             finding := pb.finding target.form.render (pb.goalAt t) v
             gaps := if v.holds then [] else gapsOf pb switches senses kind i }
    | none => none
  let steps : List Step := indexed.flatMap fun (i, r) =>
    let label := sentenceLabel i r
    -- Coordinated particles can mark one inference together. Test the
    -- target once per relation, retaining the wording of every marker.
    let inference := r.conn.filter fun c => lex.relation c == .inference
    let reason := r.conn.filter fun c => lex.relation c == .reason
    (if inference.isEmpty then [] else (stepOf i label (" ".intercalate inference) "therefore").toList) ++
    (if reason.isEmpty || i == 0 then [] else (stepOf i label (" ".intercalate reason) "for").toList)
  let ties := indexed.flatMap fun (i, r) => tiesOf (sentenceLabel i r) r.form
  let accounts := ((pb.ix.atoms.toList.map fun a => " > ".intercalate a.ctx).filter fun s =>
    s != "").eraseDups
  let apart : List (String × String) := indexed.flatMap fun (i, r) =>
    (((r.form :: r.background).flatMap (apartIn (apartMarks opts r))).eraseDups).map fun (s, k) =>
      (sentenceLabel i r, s ++ "  {" ++ k ++ "}")
  { title := title, readings := rs, premises := pb.all.toList, accounts := accounts
    conflict := conflictFinding, modelChecked := modelChecked
    derived := derived, steps := steps, ties := ties, opts := opts, apart := apart }

/-- For every conclusion: does it still stand when one reading choice in a
sentence it rests on is answered the other way? `reread` reads the passage
again with one more answer given. A conclusion "stands" when the same
statement is still forced and the premises that force it can hold together. -/
def Report.checkChoices (r : Report)
    (reread : List (String × String × String) → List Reading) : Report :=
  let targets : List GAtom := (r.derived.filterMap fun f => f.goal.map fun g => g.1).eraseDups
  let sents := (r.derived.flatMap fun f => f.sents).eraseDups
  let solved : List (Nat × Choice × String × String × Problem) := sents.flatMap fun s =>
    match r.readings[s - 1]? with
    | some x => x.choices.flatMap fun c =>
      (c.options.filter fun o => o.1 != c.taken).map fun o =>
        (s, c, o.1, o.2, Problem.build r.opts (reread [(c.kind, c.anchor, o.1)]) targets)
    | none => []
  let derived := r.derived.map fun f =>
    match f.goal with
    | none => f
    | some (g, positive) =>
      let checks : List ChoiceCheck := (solved.filter fun x => f.sents.contains x.1).map
        fun (s, c, other, rule, pb) =>
          let stands := match pb.ix.ids.get? g with
            | some n =>
              let goal : NForm := if positive then .atom n else .neg (.atom n)
              pb.yes (fun _ => true) [] goal && pb.together (fun _ => true) [] [n]
            | none => false
          { sentence := match r.readings[s - 1]? with
              | some x => sentenceLabel (s - 1) x
              | none => ""
            kind := c.kind, anchor := c.anchor, taken := c.taken, other := other, rule := rule
            stands := stands }
      { f with checks := checks, checked := true }
  { r with derived := derived }

/-! ## Words for people -/

def Finding.lines (f : Finding) (indent : String) : List String :=
  if !f.holds then []
  else
    (f.support.map fun (l, note) => indent ++ "from " ++ l ++ ":  " ++ note) ++
      [indent ++ (if f.confirmed then
          "decided again by the verified procedure (" ++ toString f.atoms ++ " atoms)"
        else "found by search; not confirmed by the verified procedure (" ++
          toString f.atoms ++ " atoms)")] ++
      (f.cautions.map fun c =>
        indent ++ "the notes mark a figure of speech there; the statement was used as read:  " ++ c) ++
      (if !f.checked then []
       else
         let fails := f.checks.filter fun c => !c.stands
         if f.checks.isEmpty then [indent ++ "no open reading choice in the sentences it rests on"]
         else if fails.isEmpty then
           [indent ++ "stands under each of the " ++ toString f.checks.length ++
             " other answers to the reading choices in those sentences"]
         else
           (indent ++ "depends on how its sentences are read: of " ++ toString f.checks.length ++
             " other answers to their reading choices, it does not stand under " ++
             toString fails.length ++ ":") ::
           fails.map fun c =>
             indent ++ "    " ++ c.sentence ++ ":  " ++ c.kind ++ "@" ++ c.anchor ++ " read as " ++
               c.other ++ " (" ++ c.rule ++ ") instead of " ++ c.taken)

def Report.render (r : Report) : String :=
  let count (k : String) := (r.premises.filter fun p => p.kind == k).length
  let head :=
    ["Passage: " ++ r.title,
     "Sentences: " ++ toString r.readings.length ++ ".  Premises: " ++ toString (count "text") ++
       " stated, " ++ toString (count "background") ++ " said in passing, " ++
       toString (count "bridge") ++ " bridges.",
     "Accounts besides the text's own: " ++
       (if r.accounts.isEmpty then "none" else "; ".intercalate r.accounts), ""]
  let al := aliases r.readings
  let sentences := "Sentences" ::
    (((List.range r.readings.length).zip r.readings).flatMap fun (i, x) =>
      ["  " ++ sentenceLabel i x ++
        (if x.conn.isEmpty then "" else "  [" ++ " ".intercalate x.conn ++ "]") ++ "\n      " ++
        ((readingCtx al x).foldr (fun a t => a ++ "{" ++ t ++ "}") x.form.render)] ++
      (x.choices.map fun c => "      ? " ++ c.kind ++ "@" ++ c.anchor ++ "=" ++ c.taken ++
        "  [" ++ ", ".intercalate (c.options.map Prod.fst) ++ "]") ++
      (if x.figures.isEmpty then []
       else ["      notes mark:  " ++ "; ".intercalate x.figureLines]))
  let apart := "" :: "Statements kept apart as not meant literally" ::
    (if r.opts.literal then ["  none: every statement is read as it stands (--literal)"]
     else if r.apart.isEmpty then ["  none in this passage"]
     else r.apart.map fun (l, a) => "  " ++ l ++ ":  " ++ a)
  let together := "" :: "Can it all hold together?" ::
    (match r.conflict with
     | some f => "  No. The smallest set found that cannot:" :: f.lines "    "
     | none =>
       if r.modelChecked then
         ["  Yes. A valuation was found and checked against every premise."]
       else ["  The search found no conflict, but its valuation did not pass the check."])
  let forced := "" :: "What the passage forces without stating it" ::
    (if r.conflict.isSome then ["  (not asked: from statements that cannot all hold, anything follows)"]
     else if r.derived.isEmpty then ["  nothing beyond its own statements, on these premises"]
     else r.derived.flatMap fun f => ("  " ++ f.statement) :: f.lines "      ")
  let steps := "" :: "Steps the text marks" ::
    (if r.steps.isEmpty then ["  none in this passage"]
     else r.steps.flatMap fun s =>
       let headLine :=
         if s.kind == "therefore" then
           "  " ++ s.label ++ "  [" ++ s.conn ++ "]  is given as following from what came before"
         else
           "  " ++ s.label ++ "  [" ++ s.conn ++ "]  is given as a ground of " ++ s.target
       let verdict :=
         if s.finding.holds then
           (if s.kind == "therefore" then "    It does follow:" else "    With it, " ++ s.target ++ " follows:")
         else if s.kind == "therefore" then
           "    It does not follow from the passage's own statements alone."
         else
           "    " ++ s.target ++ " does not follow from the passage's own statements with this ground alone."
       headLine :: verdict :: (s.finding.lines "      " ++ s.gaps.map fun g => "      " ++ g.text))
  let ties := "" :: "Statements the text ties together inside a sentence" ::
    (if r.ties.isEmpty then ["  none in this passage"]
     else r.ties.map fun t =>
       "  " ++ t.label ++ "  " ++ t.kind ++ ":  " ++ t.source ++ "   ->   " ++ t.target)
  "\n".intercalate (head ++ sentences ++ apart ++ together ++ forced ++ steps ++ ties) ++ "\n"

/-! ## JSON -/

def Finding.json (f : Finding) : String :=
  Json.obj [("statement", Json.str f.statement), ("holds", if f.holds then "true" else "false"),
            ("support", Json.arr (f.support.map fun (l, n) =>
              Json.obj [("label", Json.str l), ("note", Json.str n)])),
            ("confirmed", if f.confirmed then "true" else "false"),
            ("atoms", toString f.atoms),
            ("sentences", Json.arr (f.sents.map toString)),
            ("figure_notes", Json.strs f.cautions),
            ("choices_checked", if f.checked then "true" else "false"),
            ("choices", Json.arr (f.checks.map fun c =>
              Json.obj [("sentence", Json.str c.sentence), ("kind", Json.str c.kind),
                        ("anchor", Json.str c.anchor), ("taken", Json.str c.taken),
                        ("other", Json.str c.other), ("rule", Json.str c.rule),
                        ("stands", if c.stands then "true" else "false")]))]

def Report.json (r : Report) : String :=
  Json.obj
    [("title", Json.str r.title),
     ("sentences", Json.arr (((List.range r.readings.length).zip r.readings).map fun (i, x) =>
        Json.obj [("label", Json.str (sentenceLabel i x)), ("refs", Json.strs x.refs),
                  ("conn", Json.strs x.conn), ("text", Json.str x.form.render),
                  ("account", Json.strs (readingCtx (aliases r.readings) x)),
                  ("form", Json.form x.form), ("background", Json.arr (x.background.map Json.form)),
                  ("choices", Json.arr (x.choices.map Json.choice)), ("rules", Json.strs x.rules),
                  ("skipped", Json.strs x.skipped), ("free_vars", Json.strs x.freeVars),
                  ("figures", Json.arr (x.figures.map fun f =>
                    Json.obj [("kind", Json.str f.1), ("lemma", Json.str f.2.1),
                              ("found", Json.str f.2.2)]))])),
     ("premises", Json.arr (r.premises.map fun p =>
        Json.obj [("label", Json.str p.label), ("kind", Json.str p.kind),
                  ("note", Json.str p.note), ("sentence", toString p.sent)])),
     ("accounts", Json.strs r.accounts),
     ("literal", if r.opts.literal then "true" else "false"),
     ("kept_apart", Json.arr (r.apart.map fun (l, a) =>
        Json.obj [("label", Json.str l), ("statement", Json.str a)])),
     ("consistent", if r.conflict.isNone then "true" else "false"),
     ("model_checked", if r.modelChecked then "true" else "false"),
     ("conflict", match r.conflict with
        | some f => f.json
        | none => "null"),
     ("derived", Json.arr (r.derived.map Finding.json)),
     ("steps", Json.arr (r.steps.map fun s =>
        Json.obj [("label", Json.str s.label), ("connective", Json.str s.conn),
                  ("kind", Json.str s.kind), ("target", Json.str s.target),
                  ("target_sentence", toString s.targetSent), ("finding", s.finding.json),
                  ("gaps", Json.arr (s.gaps.map fun g =>
                    Json.obj [("kind", Json.str g.kind), ("text", Json.str g.text)]))])),
     ("ties", Json.arr (r.ties.map fun t =>
        Json.obj [("label", Json.str t.label), ("kind", Json.str t.kind),
                  ("source", Json.str t.source), ("target", Json.str t.target)]))]

/-! ## Lean theorems -/

def nformLean : NForm → String
  | .atom a => "(.atom " ++ toString a ++ ")"
  | .tt => ".tt"
  | .ff => ".ff"
  | .neg φ => "(.neg " ++ nformLean φ ++ ")"
  | .and φ ψ => "(.and " ++ nformLean φ ++ " " ++ nformLean ψ ++ ")"
  | .or φ ψ => "(.or " ++ nformLean φ ++ " " ++ nformLean ψ ++ ")"
  | .imp φ ψ => "(.imp " ++ nformLean φ ++ " " ++ nformLean ψ ++ ")"

/-- How many atoms a theorem may have for the kernel to evaluate the verified
procedure on it in reasonable time. -/
def certLimit : Nat := 10

def Finding.theoremText (f : Finding) (name : String) : Option String :=
  match f.small with
  | some (Γ, goal) =>
    if !(f.holds && f.confirmed && f.atoms ≤ certLimit) then none
    else
      let legend := f.legend.map fun (n, s) => "  " ++ toString n ++ " = " ++ oneLine s
      let from_ := f.support.map fun (l, n) => "  " ++ l ++ ":  " ++ oneLine n
      let premises := "[" ++ ", ".intercalate (Γ.map nformLean) ++ "]"
      some ("\n".intercalate
        (["/-- " ++ oneLine f.statement, "", "Premises:"] ++ from_ ++ ["", "Atoms:"] ++ legend ++
         ["-/",
          "theorem " ++ name ++ " :",
          "    PForm.entails (" ++ premises ++ " : List (PForm Nat)) " ++ nformLean goal ++
            " = true := by decide",
          "",
          "/-- The same, said of every valuation of the atoms. -/",
          "theorem " ++ name ++ "_meaning (v : Nat → Bool)",
          "    (h : ∀ γ, γ ∈ (" ++ premises ++ " : List (PForm Nat)) → PForm.eval v γ = true) :",
          "    PForm.eval v " ++ nformLean goal ++ " = true :=",
          "  PForm.entails_sound " ++ name ++ " v h"]))
  | none => none

/-- A Lean file with one theorem for each confirmed finding of the report.
Checking the file with Lean checks the findings with the kernel alone. -/
def Report.certificates (r : Report) : String :=
  let items : List (String × Finding) :=
    (match r.conflict with
     | some f => [("conflict", f)]
     | none => []) ++
    (((List.range r.derived.length).zip r.derived).map fun (i, f) =>
      ("forced_" ++ toString (i + 1), f)) ++
    (((List.range r.steps.length).zip r.steps).map fun (i, s) =>
      ("step_" ++ toString (i + 1), s.finding))
  let thms := items.filterMap fun (name, f) => f.theoremText name
  "\n".intercalate
    (["import TextLogic.Reason.Prop", "",
      "/-!",
      "Written by `textlogic reason`. Do not edit by hand.", "",
      "Passage: " ++ oneLine r.title, "",
      "Each theorem states that a small set of premises forces a conclusion, and",
      "is proved by evaluating the decision procedure whose correctness is proved",
      "in `TextLogic.Reason.Prop` (`entails_iff`). The premises are what the rules",
      "read from the text plus the bridges named in the comment; the theorem says",
      "nothing about whether the rules read the text rightly.",
      "-/", "",
      "set_option maxRecDepth 100000", "",
      "namespace TextLogic.Certificate", "", "open TextLogic", ""] ++
     thms.flatMap (fun t => [t, ""]) ++
     ["end TextLogic.Certificate"]) ++ "\n"

end TextLogic.Reason
