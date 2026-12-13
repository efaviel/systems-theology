import TextLogic.Lexicon

/-!
# From syntax trees to logical forms

This is the grammar-to-logic step. It is one bottom-up pass over a syntax
tree: every node is read from its own row and the readings of its children
(`combine`). The pass is the same function whether it runs compiled over a
whole corpus or inside the kernel on one passage, so a theorem about a passage
is a theorem about what the program outputs.

Every decision is made by a named rule. The name of each rule that fires is
recorded with the result (`Res.rules`), so any part of a logical form can be
traced to the rule and the words that produced it. The rules are listed with
their conditions in `spec/RULES.md`.

Three kinds of thing are never decided here:

* what a content word means (predicates are lemmas);
* which of several grammatically licensed readings is right (each is offered
  as a `Choice`; the caller may pick, and the form shown says which was used);
* anything a rule does not cover (the words are listed as not read).
-/

namespace TextLogic

/-- An open question the grammar leaves, with every licensed answer. -/
structure Choice where
  /-- What is open: `time`, `oath`, `describe`, `force`, `question`. -/
  kind : String
  /-- Id of the word the question is about. -/
  anchor : String
  /-- Licensed answers, each with the rule that licenses it. -/
  options : List (String × String)
  /-- The answer used for the form shown. -/
  taken : String
  /-- What in the surroundings speaks for an answer other than the plain
  one. Reported for the reader; no rule acts on it. -/
  evidence : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- The predicate of a clause, for a neighbor that leaves its own out. -/
structure Host where
  pred : String
  args : List Arg
  time : TimeRef
  /-- Role of the argument that a neighbor's subject replaces. -/
  subjRole : String
  /-- Role of the argument that a neighbor's object replaces. -/
  objRole : String := "o"
  /-- Role of the argument that a neighbor's indirect object replaces. -/
  ioRole : String := "io"
  /-- Level of quotation of the clause, from the outside quotation data. -/
  level : Nat := 0
  /-- The clause is a command, so a neighbor that leaves its predicate out is
  commanded too: "render to Caesar ..., and to God ...". -/
  must : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Host

def atom (h : Host) : Atom := { pred := h.pred, args := h.args, time := h.time }

def holder (h : Host) : Term :=
  match h.args.find? (fun a => a.role == h.subjRole) with
  | some a => a.term
  | none => .ent ["_"]

end Host

/-- What a rule may know about the surroundings of the node it reads. -/
structure Ctx where
  /-- Entity key of the nominal headed by a word id, when known. -/
  keyOf : String → Option (List String) := fun _ => none
  /-- The ids a word points back to. -/
  refOf : String → List String := fun _ => []
  /-- Replace the pointers inside an entity key by what they point to. -/
  resolve : List String → List String := fun k => k
  /-- Word ids bound to a term by an enclosing quantifier. -/
  bind : List (String × Term) := []
  /-- Ids whose quantifier already stands outside the clause being read. -/
  outer : List String := []
  /-- The term for the unnamed argument of the clause being read. -/
  zero : Option Term := none
  /-- Answers to open questions: kind, anchor, label. -/
  pick : List (String × String × String) := []
  host : Option Host := none
  /-- The subordinating word the clause being read stands under, if any. -/
  under : String := ""
  /-- The sentence stands in narrative told in the third person. -/
  narrative : Bool := false
  inSpeech : Bool := false
  directive : Bool := false
  commandList : Bool := false
  namedCommands : List String := []
  exceptFrom : Option (String × Term) := none
  observer : Option Term := none
  /-- The sentence stands inside a prophetic oracle or vision report. -/
  oracle : Bool := false
  /-- The sentence contains a particle of solemn declaration. -/
  solemn : Bool := false
  /-- The book states general truths (wisdom, poetry, law). -/
  general : Bool := false
  /-- The book is a law collection. -/
  law : Bool := false
  /-- An enclosing clause already owns the sentence's question mark. -/
  asked : Bool := false
  /-- The clause being read stands outside narration and is not about a past
  event, so its descriptions are about whoever fits them. -/
  openClause : Bool := false
  /-- The clause being read says what is to be done in a case of law. -/
  ruling : Bool := false
  /-- A command given by an earlier clause still stands: the clause being
  read continues it if its verb form can. -/
  chained : Bool := false
  /-- The latest predicates of the sentence before, nearest first, for a
  sentence that opens with a clause that leaves its own out. -/
  carried : List Host := []
  deriving Inhabited

/-- The reading of a clause. -/
structure Res where
  form : Form := .tt
  /-- Content the clause takes for granted or adds in passing (circumstances,
  aims, comparisons, descriptions). The speaker is committed to it; it is not
  the point of the clause. -/
  background : List Form := []
  rules : List String := []
  choices : List Choice := []
  deriving Inhabited

/-- Move background that speaks of a quantified variable into the scope of
its quantifier, wherever in the form the quantifier stands. -/
def Form.absorb : Form → List Form → Form × List Form
  | .all x rs b, bg =>
    let (b1, bg1) := Form.absorb b bg
    (.all x rs (Form.conj (b1 :: bg1.filter fun φ => φ.mentions x)),
     bg1.filter fun φ => !φ.mentions x)
  | .ex x rs b, bg =>
    let (b1, bg1) := Form.absorb b bg
    (.ex x rs (Form.conj (b1 :: bg1.filter fun φ => φ.mentions x)),
     bg1.filter fun φ => !φ.mentions x)
  | .link k d m, bg =>
    let (m1, bg1) := Form.absorb m bg
    (.link k d m1, bg1)
  | .ask x b, bg =>
    let (b1, bg1) := Form.absorb b bg
    (.ask x (Form.conj (b1 :: bg1.filter fun φ => φ.mentions x)),
      bg1.filter fun φ => !φ.mentions x)
  | .and φ ψ, bg =>
    let (φ1, bg1) := Form.absorb φ bg
    let (ψ1, bg2) := Form.absorb ψ bg1
    (.and φ1 ψ1, bg2)
  | φ, bg => (φ, bg)

namespace Res

def rule (a : Res) (name : String) : Res := { a with rules := name :: a.rules }

/-- What someone says, knows or thinks goes to that one's account together
with everything it takes for granted. -/
def sealed (r : Res) : Res :=
  { r with form := Form.conj (r.form :: r.background), background := [] }

/-- Everything of both readings, under a new form. -/
def merge (a b : Res) (form : Form) : Res :=
  { form := form
    background := a.background ++ b.background
    rules := a.rules ++ b.rules
    choices := a.choices ++ b.choices }

def join (f : Form → Form → Form) (a b : Res) : Res := merge a b (f a.form b.form)

/-- Keep `a`'s form and take `b` as background. -/
def aside (a b : Res) (wrap : Form → Form) : Res :=
  { form := a.form
    background := a.background ++ (wrap b.form :: b.background)
    rules := a.rules ++ b.rules
    choices := a.choices ++ b.choices }

def asides (a : Res) (bs : List Res) : Res := bs.foldl (fun acc b => aside acc b id) a

/-- Background that speaks of the variable `x` belongs inside the scope of
`x`: move it into the form. -/
def capture (r : Res) (x : String) : Res :=
  let inside := r.background.filter fun φ => φ.mentions x
  if inside.isEmpty then r
  else { r with form := Form.conj (r.form :: inside)
                background := r.background.filter fun φ => !φ.mentions x }

/-- The same, for quantifiers that already stand in the form. -/
def absorbTop (r : Res) : Res :=
  let (form, background) := Form.absorb r.form r.background
  { r with form := form, background := background }

end Res

/-- Negation that cancels a negation. -/
def mkNeg : Form → Form
  | .neg φ => φ
  | φ => .neg φ

namespace Ctx

def picked (ctx : Ctx) (kind anchor : String) : Option String :=
  match ctx.pick.find? (fun p => p.1 == kind && p.2.1 == anchor) with
  | some p => some p.2.2
  | none => none

/-- An id made only of zeros stands for an argument the source leaves unnamed. -/
def isZeroId (id : String) : Bool := id.toList.all (fun c => c == '0')

def staticTerm (ctx : Ctx) (id : String) : Term :=
  match ctx.keyOf id with
  | some key => .ent key
  | none => .ent ["@" ++ id]

def termOfIdAux (ctx : Ctx) : Nat → String → Term
  | 0, id => ctx.staticTerm id
  | fuel + 1, id =>
    if isZeroId id then ctx.zero.getD (.ent ["_"])
    else match ctx.bind.find? (fun p => p.1 == id) with
      | some p => p.2
      | none =>
        match ctx.refOf id with
        | [r] => termOfIdAux ctx fuel r
        | _ => ctx.staticTerm id

/-- The term a word id stands for: a bound variable if a quantifier binds it
or what it points to, otherwise its entity key. -/
def termOfId (ctx : Ctx) (id : String) : Term := termOfIdAux ctx 6 id

end Ctx

/-- A quantified argument waiting to take scope over its clause. -/
structure QBind where
  var : String
  /-- `all`, `no` or `some`. -/
  kind : String
  restr : Ctx → Term → Res

/-- A saying whose quotation runs to the end of its sentence. -/
structure TailQuote where
  hostOf : Ctx → Option Host
  /-- Level of quotation of the saying itself, from the outside quotation
  data; what is said stands deeper. 0 when the data has nothing. -/
  level : Nat := 0
  /-- Nothing of what is said stands in the sentence of the saying. -/
  empty : Bool := false

/-- What a node contributes, read bottom-up. Only `sem`, `restr`, `asides`,
`hostOf` and `subjLift` depend on context. -/
structure Node where
  raw : RawNode
  word : Option Word := none
  /-- All words below, in tree order. -/
  words : List Word := []
  /-- Nominal heads below: id, entity key, the ids it points back to. -/
  table : List (String × List String × List String) := []
  /-- Ids of words below that no rule read. -/
  skip : List String := []
  /-- Where words were left unread: a note on the place, and how many words. -/
  drops : List (String × Nat) := []
  -- nominal reading
  nominal : Bool := false
  headId : String := ""
  key : List String := []
  /-- `all`, `no`, `some`, or empty. -/
  quant : String := ""
  /-- Head ids of the members of a coordination. -/
  members : List String := []
  /-- Negative alternatives followed by the corrective limb, before frame expansion. -/
  correction : List (List String) := []
  /-- Preposition lemma, for a prepositional phrase. -/
  prep : String := ""
  plural : Bool := false
  /-- The nominal is a description: "the one who ...", "whom he ...". -/
  described : Bool := false
  /-- What is predicated of the one described or quantified over. -/
  restr : Option (Ctx → Term → Res) := none
  /-- What the nominal adds in passing: appositions, relative clauses. -/
  asides : List (Ctx → Res) := []
  /-- The word asks "who", "what", "how". -/
  wh : Bool := false
  -- clause reading
  clause : Bool := false
  /-- Main verb of the clause. -/
  verb : Option Word := none
  /-- Subordinating word that introduces the clause. -/
  sub : String := ""
  /-- Sentence connectives peeled off on the way up. -/
  conn : List String := []
  /-- Coordinator that links this member to the one before. -/
  linker : String := ""
  /-- The clause leaves its predicate out. -/
  elided : Bool := false
  /-- Negative words at clause level. -/
  negs : List String := []
  /-- Overt remnants of a gapped clause, with syntactic role and preposition. -/
  remnants : List (String × String × String) := []
  /-- Ids of relative pronouns directly in the clause. -/
  relIds : List String := []
  /-- Ids the clause's verb points to. -/
  ptrs : List String := []
  /-- The clause governs a clause that says what is said, known or wanted. -/
  hasContent : Bool := false
  /-- The clause ends with a question mark or stands under a question particle. -/
  question : Bool := false
  hostOf : Ctx → Option Host := fun _ => none
  /-- The quantifier of the clause's subject, if it has one. -/
  subjLift : Ctx → Option QBind := fun _ => none
  /-- The sentence ends inside a quotation: the saying that opened it. -/
  tailQuote : Option TailQuote := none
  /-- The sentence starts by taking the narrative up again. -/
  resumes : Bool := false
  /-- The word or phrase adds no content of its own: an attention particle,
  a focus adverb. -/
  inert : Bool := false
  /-- Rules that fired while the tree was built. -/
  notes : List String := []
  /-- What restricts the head of a phrase: relative clauses and descriptions
  beside it, each said of the head. -/
  mods : List (Ctx → Res) := []
  /-- Verbs joined to the main verb inside one verb phrase, with the joining word. -/
  coVerbs : List (String × Word) := []
  /-- The phrase names the one spoken to. -/
  voc : Bool := false
  /-- A later word of the sentence points back to the phrase. -/
  resumed : Bool := false
  /-- A noun phrase set in front of a clause as a clause by itself, with no
  later word that takes it up. -/
  hanging : Bool := false
  /-- Whether a command stands after this node, given whether one stood
  before it. -/
  chainOut : Bool → Bool := id
  /-- The id of the word that shuts out everything but this phrase: "him
  alone". Empty when there is none. -/
  onlyId : String := ""
  /-- The clause already holds the name it gives: "called his name Enosh". -/
  named : Bool := false
  /-- What is said is a bare phrase that answers an earlier sentence: "They
  said: The first." -/
  fragmentSaid : Bool := false
  /-- The node is one clause with its own predicate, not a group of clauses. -/
  lone : Bool := false
  /-- The word that turns from what was said to what follows, when one stands
  before the clause: "and now". -/
  turn : String := ""
  /-- The description is about whoever fits it, not about one known person. -/
  generic : Bool := false
  /-- The clause holds a word that only marks a quotation: "saying". -/
  quotative : Bool := false
  /-- The first clause of the group leaves its predicate out. -/
  leadElided : Bool := false
  /-- Construct noun followed by an infinitive, pending its preposition. -/
  dayEvent : Option (Ctx → Res) := none
  temporalFrame : Bool := false
  /-- The predicates of the last clauses of a group, nearest first, for a
  following sentence that leaves its own out. -/
  tailHosts : Ctx → List Host := fun _ => []
  /-- Words of a describing phrase that a group left unread, for the case
  that the group stands where a noun stands. -/
  leadIds : List String := []
  leadDrop : Option (String × Nat) := none
  sem : Ctx → Res := fun _ => {}
  deriving Inhabited

namespace Node

def role (n : Node) : String := n.raw.get "role"
def ruleName (n : Node) : String := n.raw.get "rule"

def isWordOf (n : Node) (classes : List String) : Bool :=
  match n.word with
  | some w => classes.contains w.cls
  | none => false

def lemma (n : Node) : String :=
  match n.word with
  | some w => w.lemma
  | none => ""

def wordIds (n : Node) : List String := n.words.map fun w => w.id

/-- A short description of a node, for reports of what was not read. -/
def sketch (k : Node) : String :=
  match k.word with
  | some w => "w:" ++ w.cls ++ (if w.typ == "" then "" else "." ++ w.typ) ++ "/" ++ w.role
  | none => k.raw.get "class" ++ ":" ++ k.raw.get "rule" ++ "/" ++ k.raw.get "role"

end Node

/-- Notes for children a rule left unread. -/
def dropsOf (site : String) (r : RawNode) (ks : List Node) : List (String × Nat) :=
  ks.map fun k =>
    (site ++ " " ++ r.get "class" ++ ":" ++ r.get "rule" ++ " < " ++ k.sketch, k.words.length)

/-! ## Time -/

def timeLabel : TimeRef → String
  | .past => "past"
  | .present => "present"
  | .future => "future"
  | .result => "result"
  | .timeless => "timeless"
  | .unspecified => "unspecified"

def timeOfLabel (s : String) : Option TimeRef :=
  if s == "past" then some .past
  else if s == "present" then some .present
  else if s == "future" then some .future
  else if s == "result" then some .result
  else if s == "timeless" then some .timeless
  else if s == "unspecified" then some .unspecified
  else none

/-- The ordinary time reference of a verb form, with the rule that gives it,
followed by the other readings its context licenses. -/
def timeReadings (lex : Lex) (ctx : Ctx) (generic : Bool) (w : Word) (v : VerbInfo) :
    (TimeRef × String) × List (TimeRef × String) :=
  let third := w.person == some .third
  -- the narrator's own verbs in a story are never announcements; what a
  -- speaker says inside the story can be
  let oracle := ctx.oracle && !ctx.narrative
  match v.mood with
  | .indicative =>
    match v.form with
    | .gPresent =>
      if ctx.narrative && third && lex.speechVerbs.contains w.lemma then
        ((.past, "R-GK-PRESENT-HISTORICAL"), [(.present, "R-GK-PRESENT")])
      else if ctx.narrative && third then
        ((.present, "R-GK-PRESENT"), [(.past, "R-GK-PRESENT-HISTORICAL")])
      else if ctx.oracle then
        ((.present, "R-GK-PRESENT"), [(.future, "R-GK-PRESENT-FUTURISTIC")])
      else ((.present, "R-GK-PRESENT"), [])
    | .gImperfect => ((.past, "R-GK-IMPERFECT"), [])
    | .gFuture => ((.future, "R-GK-FUTURE"), [])
    | .gAorist =>
      if oracle then ((.past, "R-GK-AORIST"), [(.future, "R-GK-AORIST-PROLEPTIC")])
      else if generic || ctx.general then
        ((.past, "R-GK-AORIST"), [(.timeless, "R-GK-AORIST-GNOMIC")])
      else ((.past, "R-GK-AORIST"), [])
    | .gPerfect =>
      if lex.stativeNow.contains w.lemma then ((.present, "R-GK-PERFECT-STATIVE"), [])
      else ((.result, "R-GK-PERFECT"), [])
    | .gPluperfect => ((.past, "R-GK-PLUPERFECT"), [])
    | .hQatal =>
      if lex.stativeNow.contains w.lemma then
        ((.present, "R-HB-QATAL-STATIVE"), [(.past, "R-HB-QATAL")])
      else if w.joinedAnd && !ctx.narrative then
        -- "and it will be ...", "and they will kill me": a perfect with "and"
        -- written onto it, inside speech, carries on what is to come more
        -- often than it reports what happened. The treebank types many of
        -- these as plain perfects, so the form alone does not settle it.
        ((.future, "R-HB-AND-QATAL-SEQUENCE"), [(.past, "R-HB-QATAL")])
      else if oracle then
        ((.past, "R-HB-QATAL"), [(.future, "R-HB-QATAL-PROPHETIC")])
      else if w.joinedAnd then
        ((.past, "R-HB-QATAL"), [(.future, "R-HB-AND-QATAL-SEQUENCE")])
      else if lex.speechVerbs.contains w.lemma || lex.oathVerbs.contains w.lemma then
        if w.person == some .first then
          ((.past, "R-HB-QATAL"), [(.present, "R-HB-QATAL-PERFORMATIVE")])
        else ((.past, "R-HB-QATAL"), [])
      else ((.past, "R-HB-QATAL"), [])
    | .hWayyiqtol =>
      if oracle then ((.past, "R-HB-WAYYIQTOL"), [(.future, "R-HB-WAYYIQTOL-PROPHETIC")])
      else ((.past, "R-HB-WAYYIQTOL"), [])
    | .hYiqtol =>
      if ctx.narrative then ((.future, "R-HB-YIQTOL"), [(.past, "R-HB-YIQTOL-HABITUAL")])
      else if generic || ctx.general then
        ((.future, "R-HB-YIQTOL"), [(.timeless, "R-HB-YIQTOL-GENERAL")])
      else ((.future, "R-HB-YIQTOL"), [])
    | .hWeqatal =>
      if ctx.narrative then ((.future, "R-HB-WEQATAL"), [(.past, "R-HB-WEQATAL-HABITUAL")])
      else ((.future, "R-HB-WEQATAL"), [])
    | _ => ((.unspecified, "R-TIME-NONE"), [])
  | .participle =>
    match v.form with
    | .hParticiple => ((.present, "R-HB-PARTICIPLE"), [(.future, "R-HB-PARTICIPLE-IMMINENT")])
    | .hPassiveParticiple => ((.present, "R-HB-PARTICIPLE"), [])
    | _ => ((.unspecified, "R-TIME-NONE"), [])
  | _ => ((.unspecified, "R-TIME-NONE"), [])

/-- Time of a verb under the caller's picks, with the open question if any. -/
def timeOf (lex : Lex) (ctx : Ctx) (generic : Bool) (w : Word) :
    TimeRef × List String × List Choice :=
  match w.verb with
  | none => (.unspecified, [], [])
  | some v =>
    let ((dflt, rule), others) := timeReadings lex ctx generic w v
    let options := (timeLabel dflt, rule) :: others.map (fun p => (timeLabel p.1, p.2))
    let want := (ctx.picked "time" w.id).getD (timeLabel dflt)
    let chosen :=
      match options.find? (fun p => p.1 == want) with
      | some p => p
      | none => (timeLabel dflt, rule)
    let time := (timeOfLabel chosen.1).getD dflt
    let choice :=
      if others.isEmpty then []
      else [{ kind := "time", anchor := w.id, options := options, taken := chosen.1 : Choice }]
    (time, [chosen.2], choice)

/-! ## Arguments -/

def frameLabels : List String := ["A0", "A1", "A2", "AA", "AA2"]

/-- The predicate a verb form makes with the arguments its own row names.
`self` is the one a participle describes, when it stands as a noun. -/
def wordAtom (ctx : Ctx) (w : Word) (self : Option Term) : Atom :=
  let frame := frameLabels.flatMap fun l => (w.pointers l).map fun id => (l, id)
  let term (id : String) : Term :=
    if Ctx.isZeroId id then self.getD (.ent ["_"]) else ctx.termOfId id
  let named : List Arg :=
    if frame.isEmpty then (w.pointers "subjref").map fun id => { role := "s", term := term id }
    else frame.map fun p => { role := p.1, term := term p.2 }
  let args := match self with
    | some t => if named.any (fun a => a.term == t) then named else { role := "s", term := t } :: named
    | none => named
  { pred := w.lemma, args := args, time := .unspecified }

def argRoles : List String := ["s", "o", "o2", "io"]

structure ArgOut where
  arg : Arg
  q : Option QBind := none
  choices : List Choice := []
  asides : List (Ctx → Res) := []

/-- How a description is read: as one individual, or as whoever fits it. A
plural description distributes over its members, so it is read as "whoever"
unless the caller says otherwise. -/
def describeChoice (ctx : Ctx) (k : Node) : String × Choice :=
  let dflt :=
    if k.plural || ctx.general || k.generic || ctx.openClause then "whoever" else "individual"
  let want := (ctx.picked "describe" k.headId).getD dflt
  let taken :=
    if want == "whoever" then "whoever" else if want == "individual" then "individual" else dflt
  (taken,
   { kind := "describe", anchor := k.headId
     options := [("individual", "R-DESCRIBED-INDIVIDUAL"), ("whoever", "R-DESCRIBED-WHOEVER")]
     taken := taken })

/-- The description leaves open who is described. When the source already
names that one ("the one who sent me", with a pointer to the Father), the
description holds no place for a variable and is about that one. -/
def restrOpen (ctx : Ctx) (k : Node) : Bool :=
  match k.restr with
  | some rf =>
    let x := Term.var k.headId
    let r := rf { ctx with bind := (k.headId, x) :: ctx.bind } x
    r.form.mentions k.headId || r.background.any fun φ => φ.mentions k.headId
  | none => false

/-- The argument will be a bound variable under a quantifier of its own. -/
def willQuantify (ctx : Ctx) (k : Node) : Bool :=
  k.nominal && !ctx.outer.contains k.headId && !(ctx.bind.any fun p => p.1 == k.headId) && !k.wh &&
    (k.quant != "" ||
      (k.described && k.restr.isSome && (describeChoice ctx k).1 == "whoever" && restrOpen ctx k))

/-- The term of a nominal node, its quantifier when it has one, and what it
adds in passing. `ctxQ` is `ctx` with the clause's own quantified arguments
bound. -/
def nominalArg (ctx ctxQ : Ctx) (role : String) (k : Node) : ArgOut :=
  let base : ArgOut :=
    { arg := { role := role, term := .var k.headId }, asides := k.asides ++ k.mods }
  if ctx.outer.contains k.headId then base
  else match ctx.bind.find? (fun p => p.1 == k.headId) with
    | some p => { base with arg := { role := role, term := p.2 } }
    | none =>
      if k.wh then base
      else if k.quant != "" then
        { base with q := some { var := k.headId, kind := k.quant
                                restr := k.restr.getD (fun _ _ => ({} : Res)) } }
      else
        match k.described, k.restr with
        | true, some rf =>
          let (taken, ch) := describeChoice ctx k
          if taken == "whoever" && restrOpen ctx k then
            { base with q := some { var := k.headId, kind := "all", restr := rf }, choices := [ch] }
          else
            let t := ctxQ.termOfId k.headId
            { base with arg := { role := role, term := t }, choices := [ch]
                        asides := (fun c => (rf c t).rule "R-DESCRIBED-PRESUPPOSED") ::
                          (k.asides ++ k.mods) }
        | _, _ =>
          if !k.members.isEmpty then
            { base with arg := { role := role, term := .ent (ctx.resolve k.key) } }
          else { base with arg := { role := role, term := ctxQ.termOfId k.headId } }

/-- Wrap a clause body in the quantifiers of its arguments. A clause negative
goes inside the quantifiers; with a negative quantifier ("no one") it is the
same negation, not a second one. -/
def applyQuants (ctx : Ctx) (body : Res) (neg : Bool) : List QBind → Res
  | [] => if neg then { body with form := mkNeg body.form } else body
  | q :: rest =>
    let inner := (applyQuants ctx body (neg && q.kind != "no") rest).capture q.var
    let r := (q.restr ctx (.var q.var)).capture q.var
    let form :=
      if q.kind == "all" then Form.all q.var r.form inner.form
      else if q.kind == "no" then Form.all q.var r.form (mkNeg inner.form)
      else Form.ex q.var r.form inner.form
    let name :=
      if q.kind == "all" then "R-QUANT-ALL"
      else if q.kind == "no" then "R-QUANT-NONE"
      else "R-QUANT-SOME"
    (Res.merge inner r form).rule name

/-- Whether the negative words of a clause negate it, whether they do so
emphatically, and by which rule. -/
def clauseNegation (lex : Lex) (negs : List String) : Bool × Bool × List String :=
  let simple := negs.filter lex.simpleNeg.contains
  let compound := negs.filter lex.compoundNeg.contains
  if simple.isEmpty && compound.isEmpty then (false, false, [])
  else if simple.isEmpty then (true, false, ["R-NEG-COMPOUND"])
  else if simple.length == 1 then (true, false, ["R-NEG"])
  else if simple.length == 2 && simple.head? != simple.getLast? then (true, true, ["R-NEG-EMPHATIC"])
  else if simple.length % 2 == 1 then (true, false, ["R-NEG"])
  else (false, false, ["R-NEG-DOUBLE"])

/-- Put `t` in the place of the argument with the given role, or add it. -/
def replaceRole : List Arg → String → Term → List Arg
  | [], role, t => [{ role := role, term := t }]
  | a :: rest, role, t =>
    if a.role == role then { a with term := t } :: rest.filter fun b => b.role != role
    else a :: replaceRole rest role t

/-! ## Dependent clauses -/

def isCondLink (l : Option Link) : Bool :=
  l == some .condReal || l == some .condGeneral || l == some .condCounterfactual ||
    l == some .concessive

def condKindOf (l : Option Link) : CondKind :=
  if l == some .condGeneral then .general
  else if l == some .condCounterfactual then .counterfactual
  else if l == some .concessive then .concessive
  else .real

def isCondNode (lex : Lex) (k : Node) : Bool := isCondLink (lex.link k.sub)

/-- The relation a subordinating word sets up between its clause and the host. -/
def linkKindOf : Option Link → Option LinkKind
  | some .cause => some .reason
  | some .result => some .result
  | some .purpose => some .aim
  | some .lest => some .aim
  | some .temporal => some .time
  | some .before => some .before
  | some .after => some .after
  | some .until => some .until
  | some .comparison => some .like
  | _ => none

/-- "Lest": the aim is that the clause not come about. -/
def depForm (link : Option Link) (φ : Form) : Form :=
  if link == some .lest then mkNeg φ else φ

def linkRule : LinkKind → String
  | .reason => "R-CAUSE"
  | .result => "R-RESULT"
  | .aim => "R-PURPOSE"
  | .time | .before | .after | .until => "R-TEMPORAL"
  | .like => "R-COMPARISON"
  | .respect => "R-INFINITIVE-RESPECT"

/-- The relation a coordinator sets up between its clause and what comes
before it: "for" gives the ground, "therefore" gives what follows. -/
def linkerKind (lex : Lex) (linker : String) : Option LinkKind :=
  match lex.relation linker with
  | .reason => some .reason
  | .inference => some .result
  | _ => if linker == "" then none else linkKindOf (lex.link linker)

/-- A conditional clause with no consequence, under an oath or a solemn
declaration: a sworn denial. The plain conditional stays on offer. -/
def oathReading (ctx : Ctx) (cls : AttClass) (rule anchor : String) (event : Atom) (holder : Term)
    (b d : Res) : Res :=
  let want := (ctx.picked "oath" anchor).getD "denial"
  let taken := if want == "condition" then "condition" else "denial"
  let choice : Choice :=
    { kind := "oath", anchor := anchor
      options := [("denial", rule), ("condition", "R-COND")], taken := taken }
  if taken == "condition" then
    { (Res.merge b d (.cond .real d.form b.form)) with
        rules := "R-COND" :: (b.rules ++ d.rules), choices := choice :: (b.choices ++ d.choices) }
  else
    { (Res.merge b d (.att cls event holder (mkNeg d.form))) with
        rules := rule :: (b.rules ++ d.rules), choices := choice :: (b.choices ++ d.choices) }

/-- Attach one dependent clause to the reading of its host. -/
def attachOne (lex : Lex) (gov : Option Word) (hostOf : Ctx → Option Host) (hostWords : List Word)
    (hostHasContent : Bool) (body : Ctx → Res) (dep : Node) : Ctx → Res := fun ctx =>
  let link := lex.link dep.sub
  let depCtx : Ctx :=
    { ctx with under := dep.sub, asked := true, zero := none
               host := if isCondLink link || !dep.elided then ctx.host else hostOf ctx }
  let depNeg := dep.negs.any lex.isNeg
  let govLemma := match gov with
    | some w => w.lemma
    | none => ""
  -- "no one ..., except X": the dependent clause names what the host leaves out
  if (link == some .condReal || link == some .exception) && dep.elided &&
      (depNeg || link == some .exception) then
    let b := body ctx
    match hostOf ctx with
    | none => b.rule "R-EXCEPTIVE-NO-HOST"
    | some h =>
      let role (r : String) := match r with
        | "s" => h.subjRole
        | "o" => h.objRole
        | "io" => h.ioRole
        | _ => r
      let termsFor (x : String) := dep.remnants.filterMap fun (r, prep, id) =>
        if prep == "" && h.args.any (fun a => a.role == role r && a.term.isVar x)
        then some (ctx.termOfId id) else none
      let adjuncts : List Arg := dep.remnants.filterMap fun (_, prep, id) =>
        if prep == "" then none else some { role := prep, term := ctx.termOfId id }
      let qualify (a : Atom) := Form.cond .real (.atom a) (.atom { a with args := a.args ++ adjuncts })
      let passing := dep.asides.map fun f => f ctx
      let outside (x : String) := Form.conj ((termsFor x).map fun t => Form.neg (.eq (.var x) t))
      let unresolved : Res := { b with form := .unread "unresolved exception" dep.wordIds
                                       rules := "R-EXCEPTIVE-UNRESOLVED" :: b.rules }
      match b.form with
      | .neg (.atom a) =>
        if !adjuncts.isEmpty then
          ({ b with form := qualify a } : Res).rule "R-EXCEPTIVE-ROUTE" |>.asides passing
        else if depNeg then
          let d := dep.sem { depCtx with host := some h }
          (Res.merge b d (.cond .real d.form b.form)).rule "R-EXCEPTIVE-CONDITION"
        else unresolved.asides passing
      | .all x r bd =>
        let terms := termsFor x
        if !adjuncts.isEmpty then
          -- "No one comes except through X" makes the route necessary.
          match bd with
          | .neg (.atom a) =>
            ({ b with form := .all x r (qualify a) } : Res).rule "R-EXCEPTIVE-ROUTE" |>.asides passing
          | _ => unresolved.asides passing
        else if terms.isEmpty then unresolved.asides passing
        else
          -- Substitute in the scoped body so other arguments retain their binders.
          let general := Form.all x (Form.mkAnd r (outside x)) bd
          let specific := match bd with
            | .neg p => Form.conj (terms.map fun t => p.substTerm (.var x) t)
            | .all .. => Form.conj (terms.map fun t =>
                match bd with
                | .all y d (.neg p) => (Form.all y d p).substTerm (.var x) t
                | _ => .tt)
            | _ => .tt
          ({ b with form := Form.mkAnd general specific
                    rules := "R-EXCEPTIVE" :: b.rules } : Res).asides passing
      | .ask x bd =>
        ({ b with form := .ask x (Form.mkAnd (outside x) bd)
                  rules := "R-EXCEPTIVE-QUESTION" :: b.rules } : Res).asides passing
      | _ =>
        if dep.remnants.all (fun (_, p, _) => p != "") && depNeg then
          let d := dep.sem { depCtx with host := some h }
          (Res.merge b d (.cond .real d.form b.form)).rule "R-EXCEPTIVE-CONDITION"
        else (b.rule "R-EXCEPTIVE-UNRESTRICTED").asides passing
  else if isCondLink link then
    let depFuture := match dep.verb with
      | some w => (match w.verb with
        | some v => v.form == .gFuture || v.form == .hYiqtol || v.form == .hQatal
        | none => false)
      | none => false
    let underOath := lex.oathVerbs.contains govLemma
    let solemnSaying := ctx.solemn && lex.speechVerbs.contains govLemma && depFuture &&
      !hostHasContent
    let anchor := match dep.verb with
      | some w => w.id
      | none => ""
    let d := dep.sem depCtx
    let b := body { ctx with ruling := ctx.law }
    if link == some .condReal && (underOath || solemnSaying) then
      let host := hostOf ctx
      let event : Atom := match b.form, host with
        | .atom a, _ => a
        | _, some h => h.atom
        | _, none => { pred := govLemma, args := [], time := .unspecified }
      let holder := match host with
        | some h => h.holder
        | none => Term.ent ["_"]
      oathReading ctx (if underOath then .oath else .speech)
        (if underOath then "R-OATH-IF" else "R-OATH-SOLEMN-IF") anchor event holder b d
    else
      (Res.merge b d (.cond (condKindOf link) d.form b.form)).rule "R-COND"
  else if dep.temporalFrame then
    let p := (dep.sem depCtx).sealed
    let b := body ctx
    let prospective := gov.any fun w => w.verb.any fun v =>
      [.hYiqtol, .hWeqatal, .hImperative, .hJussive].contains v.form
    if prospective then
      (Res.merge b.sealed p (.cond .general p.form b.sealed.form)).rule "R-DAY-CONDITION"
    else (Res.merge b p (.link .time p.form b.form)).rule "R-DAY-TIME"
  else if dep.sub == "לְ" && dep.verb.any Word.isInfinitive && govLemma == lex.copula &&
      hostWords.any (fun w => w.lemma == "כְּ") then
    let b := body ctx
    let d := (dep.sem depCtx).sealed
    let anchor := (dep.verb.map Word.id).getD ""
    let aim := ctx.picked "link" anchor == some "purpose"
    let ch : Choice := { kind := "link", anchor := anchor
                         options := [("respect", "R-INFINITIVE-RESPECT"), ("purpose", "R-PURPOSE")]
                         taken := if aim then "purpose" else "respect" }
    let k : LinkKind := if aim then .aim else .respect
    let res := (Res.merge b d (.link k d.form b.form)).rule (linkRule k)
    { res with choices := ch :: res.choices }
  else if dep.sub == "לְ" && govLemma == "חָמַד" && ctx.observer.isSome &&
      (gov.any fun w => w.isParticiple && w.verb.any fun v => v.voice == .passive) &&
      (dep.verb.any fun w => w.isInfinitive && (w.pointers "subjref").any fun id =>
        (gov.any fun g => (g.pointers "A0").contains id)) then
    let b := body ctx
    let w := dep.verb.getD default
    let agent := ctx.observer.getD (.ent ["_"])
    let original := ctx.picked "control" w.id == some "subject"
    let bindings := (w.pointers "subjref").map fun id => (id, agent)
    let d := (dep.sem (if original then depCtx else { depCtx with bind := bindings ++ ctx.bind })).sealed
    let ch : Choice := { kind := "control", anchor := w.id
                         options := [("observer", "R-DESIRE-OBSERVER"), ("subject", "R-FRAME-CONTROL")]
                         taken := if original then "subject" else "observer" }
    let res := (Res.merge b d (.link .aim d.form b.form)).rule "R-PURPOSE"
    { res with choices := ch :: res.choices
               rules := (if original then "R-FRAME-CONTROL" else "R-DESIRE-OBSERVER") :: res.rules }
  else if (linkKindOf link).isSome then
    let k := (linkKindOf link).getD .time
    let b := body ctx
    let d := dep.sem depCtx
    match k, b.form with
    | .like, .neg φ =>
      -- "not even Solomon was clothed like one of these": what is denied is
      -- the likeness; what he is compared with stays taken for granted
      let r := (Res.merge b d (.neg (.link .like d.form φ))).rule "R-NEG-OVER-COMPARISON"
      { r with background := d.form :: r.background }
    | _, _ =>
      (Res.merge b d (.link k (depForm link d.form) b.form)).rule
        (if link == some .lest then "R-PURPOSE-NEGATIVE" else linkRule k)
  else if dep.sub == "" then
    -- "whom he called, these he also justified": a relative clause taken up
    -- by a demonstrative is a statement about everyone it describes
    let depVerbId := match dep.verb with
      | some w => w.id
      | none => ""
    let resumptive := hostWords.find? fun w =>
      w.typ == "demonstrative" && (w.pointers "referent").contains depVerbId
    match dep.relIds, resumptive with
    | relId :: _, some dem =>
      let x := Term.var depVerbId
      let ctx' : Ctx := { ctx with bind := (relId, x) :: (dem.id, x) :: (depVerbId, x) :: ctx.bind
                                   outer := depVerbId :: ctx.outer }
      let d := (dep.sem { ctx' with under := "", asked := true, zero := none }).capture depVerbId
      let b := (body ctx').capture depVerbId
      (Res.merge b d (.all depVerbId d.form b.form)).rule "R-CORRELATIVE"
    | _, _ => (Res.aside (body ctx) (dep.sem depCtx) id).rule "R-CIRCUMSTANCE"
  else
    (Res.aside (body ctx) (dep.sem depCtx) id).rule "R-SUBORDINATOR-UNCLASSIFIED"

def attachAll (lex : Lex) (gov : Option Word) (hostOf : Ctx → Option Host) (hostWords : List Word)
    (hostHasContent : Bool) (body : Ctx → Res) (deps : List Node) : Ctx → Res :=
  deps.foldl (attachOne lex gov hostOf hostWords hostHasContent) body

/-! ## Sequences of sibling clauses -/

/-- Every id a word points to. -/
def pointersOf (w : Word) : List String :=
  (frameLabels ++ ["referent", "participantref", "subjref"]).flatMap w.pointers

/-- The phrase names the one spoken to: it stands in the vocative, or a
second-person word of the same sentence points to it. -/
def isVocative (around : List Word) (k : Node) : Bool :=
  k.nominal && !k.clause &&
    ((k.words.any fun w => w.id == k.headId && w.gcase == some .vocative) ||
     (around.any fun w =>
        w.person == some .second &&
          (pointersOf w).any fun id => id == k.headId || k.members.contains id))

/-- The head of the phrase carries "my": "my lord", "my son". -/
def headIsMine (k : Node) : List Word → Bool
  | a :: b :: rest =>
    (a.id == k.headId && b.cls == "pron" && b.typ == "pronominal" && b.person == some .first) ||
      headIsMine k (b :: rest)
  | _ => false

/-- A language without a vocative ending marks an address by what it names:
a proper name, or someone called "my ...". -/
def addressLike (k : Node) : Bool :=
  !k.clause && k.quant == "" &&
    ((k.words.any fun w => w.id == k.headId && w.typ == "proper") || headIsMine k k.words)

/-- Mark the phrases that stand outside the frame of their clause (role `aux`
or none) as addresses, as taken up by a later word, or as set in front with
nothing taking them up, and mark fragments that a later word takes up. -/
def markOutside (lex : Lex) (around : List Word) : List Node → List Node
  | [] => []
  | k :: rest =>
    let loose := k.nominal && (k.role == "aux" || k.role == "")
    let k' :=
      if loose || (k.clause && k.elided) then
        let own := k.words.map fun w => w.id
        -- a pronoun set in front is taken up by any later word for the same one
        let headPtrs := match k.words.find? (fun w => w.id == k.headId) with
          | some w => if w.cls == "pron" then pointersOf w else []
          | none => []
        let resumed := around.any fun w =>
          !own.contains w.id &&
            (pointersOf w).any fun id =>
              id == k.headId || k.members.contains id || headPtrs.contains id
        -- a noun phrase that the source sets as a clause by itself
        let alone := loose && !k.clause && k.raw.get "class" == "cl"
        let voc := loose && (isVocative around k ||
          (alone && !resumed && lex.lang == .hebrew && addressLike k))
        let followed := rest.any fun m => m.clause && !m.nominal
        { k with voc := voc
                 resumed := resumed
                 hanging := alone && !voc && !resumed && followed
                 generic := k.generic || (loose && k.described && resumed) }
      else k
    k' :: markOutside lex around rest

/-- A phrase outside the frame of its clause that the reading accounts for. -/
def isOutside (k : Node) : Bool :=
  k.nominal && (k.role == "aux" || k.role == "") && (k.voc || k.resumed || k.hanging) &&
    (!k.clause || k.described)

/-- "Lord, ...": the speaker addresses someone. `address` is a reserved
predicate name, not a lemma. -/
def addressRes (k : Node) (ctx : Ctx) : Res :=
  { form := .atom { pred := "address", args := [{ role := "to", term := .ent (ctx.resolve k.key) }]
                    time := .present }
    rules := ["R-VOCATIVE"] }

/-- A phrase that stands by itself with nothing said of it: a title, a label,
an answer in one word. `mention` is a reserved predicate name, not a lemma:
it records that the phrase was uttered and claims nothing about it. -/
def mentionForm (t : Term) : Form :=
  .atom { pred := "mention", args := [{ role := "of", term := t }], time := .present }

def quantForm (q : QBind) (restr body : Form) : Form :=
  if q.kind == "all" then .all q.var restr body
  else if q.kind == "no" then .all q.var restr (mkNeg body)
  else .ex q.var restr body

/-- The rule that reads a phrase set in front: taken up by a later word, or
left standing with nothing said about how it bears on the clause. -/
def topicRule (k : Node) : String :=
  if k.hanging then "R-TOPIC-UNRESUMED" else "R-DISLOCATION"

/-- Addresses and fronted topics around a clause. An address is noted. A
topic adds what it says in passing; a topic that is a description taken up by
a later pronoun makes the clause a statement about whoever fits it. -/
def wrapOutside (outside : List Node) (inner : Ctx → Res) : Ctx → Res :=
  outside.foldl (fun acc k => fun ctx =>
    if k.voc then
      let a := acc ctx
      let addr := addressRes k ctx
      let more := (k.asides ++ k.mods).map fun f => f ctx
      if a.form == .tt then
        -- "Samuel!": nothing else is said, so the call is the statement
        ({ a with form := addr.form, rules := addr.rules ++ a.rules }).asides more
      else a.asides (addr :: more)
    else
      let out := nominalArg ctx ctx "topic" k
      match out.q with
      | some q =>
        let x := Term.var q.var
        let c : Ctx :=
          { ctx with bind := (q.var, x) :: (k.relIds.map fun id => (id, x)) ++ ctx.bind
                     outer := q.var :: ctx.outer }
        let body := (acc c).capture q.var
        let rs := (q.restr c x).capture q.var
        let m := Res.merge body rs (quantForm q rs.form body.form)
        { m with rules := topicRule k :: m.rules, choices := out.choices ++ m.choices }
      | none =>
        let b := (acc ctx).asides (out.asides.map fun f => f ctx)
        if b.form == .tt then
          -- the phrase is all there is
          { b with form := mentionForm out.arg.term, rules := "R-BARE-PHRASE" :: b.rules
                   choices := out.choices ++ b.choices }
        else
        { b with rules := topicRule k :: b.rules, choices := out.choices ++ b.choices }) inner

/-- A negative in front of a command or a wish forbids or wishes away: "nor
[be anxious] about your body" is a command not to be, never the absence of a
command. -/
def negUnderForce : Form → Form
  | .modal .obligation φ => .modal .obligation (mkNeg φ)
  | .modal .volition φ => .modal .volition (mkNeg φ)
  | φ => mkNeg φ

/-- A clause under a negative that stands in front of it. In front of a
yes-or-no question the negative says which answer is expected. -/
def negateNode (lex : Lex) (k : Node) (lemma : String) : Node :=
  let imperative : Bool := match k.verb with
    | some w => (match w.verb with
      | some v => v.form == .hImperative
      | none => false)
    | none => false
  if imperative then
    -- Hebrew does not negate an imperative. The negative is an answer by
    -- itself ("No, my lord: hear me"), or with "if" the other case ("and if
    -- not, tell me"). What it denies stands in the words before.
    let conditional := (lemma.splitOn " ").any fun tok => isCondLink (lex.link tok)
    { k with sem := fun ctx =>
        let x := k.sem ctx
        let denied : Form := .neg (.unread "what is denied stands before" [])
        if conditional then
          { x with form := .cond .real denied x.form, rules := "R-IF-NOT" :: x.rules }
        else { x with form := Form.mkAnd denied x.form, rules := "R-NEG-ALONE" :: x.rules } }
  else
  { k with negs := lemma :: k.negs
           sem := fun ctx =>
             let x := k.sem ctx
             let anchor := match k.verb with
               | some w => w.id
               | none => ""
             match x.form with
             | .ask "" φ =>
               let expects :=
                 if lex.expectYes.contains lemma then "yes"
                 else if lex.expectNo.contains lemma then "no" else ""
               if expects == "" then
                 { x with form := .ask "" (mkNeg φ), rules := "R-NEG-PARTICLE" :: x.rules }
               else
                 let want := (ctx.picked "question" anchor).getD expects
                 let taken := if want == "open" then "open" else expects
                 let rule :=
                   if expects == "yes" then "R-QUESTION-EXPECTS-YES" else "R-QUESTION-EXPECTS-NO"
                 let ch : Choice :=
                   { kind := "question", anchor := anchor
                     options := [(expects, rule), ("open", "R-QUESTION")], taken := taken }
                 if taken == "open" then { x with choices := ch :: x.choices }
                 else
                   { x with form := if expects == "yes" then φ else mkNeg φ
                            rules := rule :: x.rules, choices := ch :: x.choices }
             | _ => { x with form := negUnderForce x.form, rules := "R-NEG-PARTICLE" :: x.rules } }

/-- A clause under a question particle. With a negative it expects "yes". -/
def askNode (lex : Lex) (k : Node) : Node :=
  { k with question := true
           sem := fun ctx =>
             let x := k.sem ctx
             let anchor := match k.verb with
               | some w => w.id
               | none => ""
             if k.negs.any lex.expectYes.contains then
               let want := (ctx.picked "question" anchor).getD "yes"
               let taken := if want == "open" then "open" else "yes"
               let ch : Choice :=
                 { kind := "question", anchor := anchor
                   options := [("yes", "R-QUESTION-EXPECTS-YES"), ("open", "R-QUESTION")]
                   taken := taken }
               if taken == "open" then
                 { x with form := .ask "" x.form.stripNeg, rules := "R-QUESTION" :: x.rules
                          choices := ch :: x.choices }
               else
                 { x with form := x.form.stripNeg, rules := "R-QUESTION-EXPECTS-YES" :: x.rules
                          choices := ch :: x.choices }
             else { x with form := .ask "" x.form, rules := "R-QUESTION" :: x.rules } }

/-- A word that links the clause after it to what stands before. An adverb
counts when the tables list it as a subordinator ("that", "as", "until"). -/
def isLinkWord (lex : Lex) (w : Word) : Bool :=
  w.role == "" &&
    (w.cls == "conj" || w.cls == "cj" || w.cls == "rel" ||
     (w.cls == "adv" && !lex.isNeg w.lemma &&
        ((lex.link w.lemma).isSome || lex.contentLinks.contains w.lemma)))

/-- A preposition with an adverb or conjunction, standing in front of a clause
as its subordinator: "before", "after that". -/
def isSubordinatorPhrase (k : Node) : Bool :=
  k.word.isNone && !k.clause && k.role == "" && !k.words.isEmpty && k.raw.get "class" == "pp" &&
    k.words.all fun w => ["prep", "adv", "cj", "conj", "rel"].contains w.cls

/-- A group of adverbs that holds nothing but negatives. -/
def isNegGroup (k : Node) : Bool :=
  !k.clause && !k.nominal && k.word.isNone && !k.negs.isEmpty

/-- What the words before a clause have set up for it. -/
structure Pending where
  link : String := ""
  neg : Option String := none
  sub : String := ""
  ask : Bool := false
  turn : String := ""

/-- The members of a sequence: its clauses, each with the linking word,
negative, subordinator or question particle that precedes it. -/
def seqMembers (lex : Lex) : List Node → Pending → List Node
  | [], _ => []
  | k :: rest, p =>
    if isOutside k then seqMembers lex rest p
    else if k.clause then
      let k1 := if k.linker == "" then { k with linker := p.link } else k
      let k1 := if p.turn != "" then { k1 with turn := p.turn } else k1
      let k2 := if p.sub != "" then { k1 with sub := p.sub } else k1
      let k3 := match p.neg with
        | some n => negateNode lex k2 n
        | none => k2
      let k4 := if p.ask then askNode lex k3 else k3
      k4 :: seqMembers lex rest {}
    else if isSubordinatorPhrase k then
      seqMembers lex rest { p with sub := " ".intercalate (k.words.map fun w => w.lemma) }
    else if isNegGroup k then
      -- "if not": the conditional word stays with its negative
      let cond := k.words.find? fun w => isCondLink (lex.link w.lemma)
      let neg := match cond, k.negs.head? with
        | some c, some n => some (c.lemma ++ " " ++ n)
        | _, n => n
      seqMembers lex rest { p with neg := neg }
    else
      match k.word with
      | some w =>
        if w.role != "" then seqMembers lex rest p
        else if lex.questionParticles.contains w.lemma then seqMembers lex rest { p with ask := true }
        else if lex.isNeg w.lemma then seqMembers lex rest { p with neg := some w.lemma }
        else if isLinkWord lex w then
          if isCondLink (lex.link w.lemma) then seqMembers lex rest { p with sub := w.lemma }
          else if lex.relation w.lemma == .turn then
            seqMembers lex rest { p with link := w.lemma, turn := w.lemma }
          else seqMembers lex rest { p with link := w.lemma }
        else seqMembers lex rest p
      | none => seqMembers lex rest p

/-- The level of quotation at which a stretch of words stands, as the outside
quotation data gives it: the lowest level among the words, 0 when the data
has nothing for them. -/
def qdepthOf (ws : List Word) : Nat :=
  ws.foldl (fun acc w =>
    if w.qdepth == 0 || w.cls == "x" then acc else if acc == 0 then w.qdepth else min acc w.qdepth) 0

/-- The level of quotation of a clause itself: that of its verb. -/
def Node.level (m : Node) : Nat :=
  match m.verb with
  | some w => if w.qdepth != 0 then w.qdepth else qdepthOf m.words
  | none => qdepthOf m.words

/-- Whether `k` stands deeper in quotation than `m`, where the data says. -/
def deeper (m k : Node) : Option Bool :=
  if m.level == 0 || k.level == 0 then none else some (k.level > m.level)

def resumesNarrative (k : Node) : Bool :=
  k.linker != "" &&
    (match k.verb with
     | some w => (match w.verb with
       | some v => v.form == .hWayyiqtol
       | none => false)
     | none => false)

def takeQuoteGo (m : Node) (byData : Bool) : List Node → List Node × List Node
  | [] => ([], [])
  | k :: rest =>
    let ends :=
      if byData then deeper m k == some false
      else resumesNarrative k || (k.level != 0 && m.level != 0 && k.level < m.level)
    if ends then ([], k :: rest)
    else
      let (q, r) := takeQuoteGo m byData rest
      (k :: q, r)

/-- The clauses that belong to the quotation that the saying `m` opens. Where
the outside quotation data shows the quotation (the clause after the saying
stands deeper than the saying), it ends where the text is back at the level
of the saying. Where the data does not show it, it runs to the next clause
that takes the narrative up again, or that the data puts above the saying. -/
def takeQuote (m : Node) (rest : List Node) : List Node × List Node :=
  match rest with
  | k :: _ => takeQuoteGo m (deeper m k == some true) rest
  | [] => ([], [])

/-- A clause of saying that does not itself hold what is said, and does not
ask for it ("what shall we say?"). `strong` asks for a verb that is always
followed by what is said, or for the word "saying". -/
def opensSpeech (lex : Lex) (strong : Bool) (m : Node) : Bool :=
  lex.speechSequence && m.clause && !m.hasContent && m.sub == "" && !m.wh && !m.question &&
    (m.quotative ||
      (match m.verb with
       | some w =>
         let told := match w.verb with
           | some v => v.form == .hWayyiqtol || v.form == .hQatal
           | none => false
         w.isFinite &&
           (if strong then lex.quoteVerbs.contains w.lemma
            else lex.speechVerbs.contains w.lemma && told && !m.named)
       | none => false))

/-- The clause opens a quotation that the clauses after it hold. After a plain
verb of saying the quotation starts without a linking word; after "said" or
"saying" it starts with whatever comes next, unless that takes the story up
again. -/
def isSpeechOpener (lex : Lex) (m : Node) (rest : List Node) : Bool :=
  match rest with
  | k :: _ =>
    k.clause &&
      (match deeper m k with
       | some true =>
         -- the quotation data shows that a saying starts here
         lex.speechSequence && m.clause && !m.hasContent && m.sub == "" && m.verb.isSome
       | some false =>
         -- the data shows none: only "said" or "saying" still asks for one
         opensSpeech lex true m && !resumesNarrative k && k.level == m.level
       | none =>
         (opensSpeech lex false m && k.linker == "") ||
           (opensSpeech lex true m && !resumesNarrative k))
  | [] => false

/-- If the last saying of a sequence has its quotation run to the end, that
saying. The quotation then continues in the next sentence. -/
def tailQuoteOf (lex : Lex) : Nat → Bool → List Node → Option TailQuote
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, supposed0, m :: rest =>
    -- where the quotation data is silent, a saying that is only supposed
    -- ("if he says", "lest you say") ends with its sentence
    let supposed := supposed0 || isCondNode lex m ||
      (lex.relation m.linker == .none && (lex.link m.linker).isSome)
    let silent := supposed && m.level == 0
    if isSpeechOpener lex m rest then
      let (_, after) := takeQuote m rest
      if after.isEmpty then
        (if silent then none else some { hostOf := m.hostOf, level := m.level })
      else tailQuoteOf lex fuel supposed after
    else if rest.isEmpty && opensSpeech lex true m then
      (if silent then none else some { hostOf := m.hostOf, level := m.level, empty := true })
    else tailQuoteOf lex fuel supposed rest

/-- One clause of a sequence, read. -/
structure Member where
  linker : String := ""
  res : Res := {}
  /-- How the clause stands to its neighbor, when it is a dependent clause
  that stands beside it. -/
  dep : Option LinkKind := none
  /-- "Lest": the aim is that the clause not come about. -/
  lest : Bool := false
  /-- "And now" stands before the clause. -/
  turn : Bool := false
  /-- The id of the verb, when the clause can carry on a purpose or "lest"
  clause before it: a Hebrew weqatal clause joined by "and". -/
  contAnchor : String := ""
  /-- The caller chose to read such a clause as a main clause. -/
  contMain : Bool := false

/-- A subordinate clause that stands beside its main clause, not inside it. -/
def looseSub (lex : Lex) (m : Node) (r : Res) : Member :=
  let link := lex.link m.sub
  if m.sub == "" then { linker := m.linker, res := r }
  else
    match linkKindOf link with
    | some k =>
      { linker := m.linker, dep := some k, lest := link == some .lest
        res := r.rule (if link == some .lest then "R-PURPOSE-NEGATIVE" else linkRule k) }
    | none =>
      if isCondLink link then
        { linker := m.linker
          res := (Res.aside {} r
            (fun φ => .cond (condKindOf link) φ (.unread "condition without a consequence" []))).rule
            "R-COND-NO-CONSEQUENCE" }
      else { linker := m.linker, res := (Res.aside {} r id).rule "R-SUBORDINATOR-UNCLASSIFIED" }

/-- The dependent clause as it enters a link: under "lest", denied. -/
def Member.depRes (m : Member) : Res :=
  if m.lest then { m.res with form := mkNeg m.res.form } else m.res

/-- "Lest he reach out his hand, and take, and eat": weqatal clauses joined by
"and" carry a purpose or "lest" clause on. The other reading, a new main
clause, stays on offer. -/
def absorbCont : Option Member → List Member → List Member
  | none, [] => []
  | some a, [] => [a]
  | none, m :: rest =>
    (match m.dep with
     | some .aim => absorbCont (some m) rest
     | _ => m :: absorbCont none rest)
  | some a, m :: rest =>
    if m.contAnchor != "" && m.dep.isNone then
      let ch : Choice :=
        { kind := "link", anchor := m.contAnchor
          options := [("continues", "R-DEPENDENT-CHAIN"), ("main", "R-COORD")]
          taken := if m.contMain then "main" else "continues" }
      if m.contMain then
        a :: { m with res := { m.res with choices := ch :: m.res.choices } } :: absorbCont none rest
      else
        let joined := (Res.join Form.mkAnd a.res m.res).rule "R-DEPENDENT-CHAIN"
        absorbCont (some { a with res := { joined with choices := ch :: joined.choices } }) rest
    else
      a :: (match m.dep with
            | some .aim => absorbCont (some m) rest
            | _ => m :: absorbCont none rest)

/-- A dependent clause with no clause to depend on. -/
def Member.alone (m : Member) : Res :=
  match m.dep with
  | some .aim => Res.aside {} m.depRes (Form.modal .purpose)
  | some .reason => m.res
  | some .result => m.res
  | some _ => Res.aside {} m.res id
  | none => m.res

/-- Join the later members of a sequence to what stands before them. -/
def seqFold (lex : Lex) (acc : Res) : List Member → Res
  | [] => acc
  | m :: rest =>
    let kind := match m.dep with
      | some k => some k
      | none => linkerKind lex m.linker
    let next :=
      if m.turn then
        -- "and now": the speaker turns from what was said, so the clause
        -- does not hang on the clause before it
        (Res.join Form.mkAnd acc m.alone).rule "R-TURN"
      else
        match kind with
        | some k =>
          let d := m.depRes
          (Res.merge acc d (.link k d.form acc.form)).rule (linkRule k)
        | none =>
          if lex.orLinks.contains m.linker then (Res.join Form.or acc m.res).rule "R-COORD-OR"
          else Res.join Form.mkAnd acc m.res
    seqFold lex next rest

def seqJoin (lex : Lex) (ms : List Member) : Res :=
  match absorbCont none ms with
  | [] => {}
  | m :: rest =>
    match m.dep, rest with
    | some k, n :: rest' =>
      if !n.turn && n.dep.isNone && (linkerKind lex n.linker).isNone then
        -- "when A, B": a dependent clause in front belongs to the clause after it
        let d := m.depRes
        seqFold lex (Res.merge n.res d (.link k d.form n.res.form)) rest'
      else seqFold lex m.alone rest
    | _, _ => seqFold lex m.alone rest

/-- Put what is said under its saying, which may itself stand inside a link. -/
def embedSaid (holder : Term) (content : Form) : Form → Option Form
  | .atom a => some (.att .speech a holder content)
  | .and a b =>
    -- The grammatical subject may be quantified only in the first conjunct.
    -- Embed at the actual reporting predicate, within its binder.
    let left := (embedSaid holder content a).map fun s => .and s b
    match holder with
    | .var x => if a.mentions x then left else (embedSaid holder content b).map fun s => .and a s
    | _ => ((embedSaid holder content b).map fun s => .and a s).orElse (fun _ => left)
  | .link k d m => (embedSaid holder content m).map (Form.link k d)
  | .all x r b => (embedSaid holder content b).map (Form.all x r)
  | .ex x r b => (embedSaid holder content b).map (Form.ex x r)
  | .modal m φ => (embedSaid holder content φ).map (Form.modal m)
  | .ask x φ => (embedSaid holder content φ).map (Form.ask x)
  | .neg φ => (embedSaid holder content φ).map Form.neg
  | _ => none

/-- Read the members of a sequence in order. `prev` is the predicate of the
nearest clause before, for members that leave theirs out. -/
def seqGo (lex : Lex) (ctx : Ctx) : Nat → (Ctx → Option Host) → List Node → List Member
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, prev, m :: rest =>
    let next (h : Ctx → Option Host) : Ctx → Option Host := fun c =>
      match h c with
      | some x => some x
      | none => prev c
    if isCondNode lex m && m.role == "" then
      match rest with
      | apod :: rest' =>
        if isCondNode lex apod || !apod.clause then
          looseSub lex m (m.sem { ctx with under := m.sub }) :: seqGo lex ctx fuel prev rest
        else
          let p := m.sem { ctx with under := m.sub }
          let q := apod.sem (if apod.elided then { ctx with host := prev ctx, ruling := ctx.law }
                             else { ctx with ruling := ctx.law })
          ({ linker := m.linker, turn := m.turn != ""
             res := (Res.merge p q (.cond (condKindOf (lex.link m.sub)) p.form q.form)).rule
               "R-COND" } : Member)
            :: seqGo lex { ctx with chained := apod.chainOut ctx.chained } fuel
                 (next apod.hostOf) rest'
      | [] => [looseSub lex m (m.sem { ctx with under := m.sub })]
    else if isSpeechOpener lex m rest then
      let (quote, after) := takeQuote m rest
      -- how the quotation was found: by the outside data, or by the wording
      -- alone where the data shows none
      let found := match rest with
        | k :: _ => (match deeper m k with
          | some true => ["R-QUOTE-BY-DATA"]
          | some false => ["R-QUOTE-BY-WORDING"]
          | none => [])
        | [] => []
      let inner := (seqJoin lex
        (seqGo lex { ctx with
          narrative := false, under := "", carried := [], chained := false
          inSpeech := true, commandList := false, directive := (m.verb.any fun w => w.lemma == "צָוָה") ||
            ((quote.flatMap Node.words).filter (fun w => w.lemma == "לֹא")).length ≥ 2 &&
            (quote.flatMap Node.words).any (fun w => w.lemma == "פֶּן") } fuel
          (fun _ => none) quote)).sealed
      -- "lest you inquire, saying ...": the saying itself may be a dependent
      -- clause
      let subWord :=
        if lex.relation m.linker == .none && (linkKindOf (lex.link m.linker)).isSome then m.linker
        else ""
      let o := m.sem (if subWord != "" then { ctx with under := subWord, chained := false } else ctx)
      let holder := match m.hostOf ctx with
        | some h => h.holder
        | none => Term.ent ["_"]
      let form := match embedSaid holder inner.form o.form, m.hostOf ctx with
        | some f, _ => f
        | none, some h => Form.mkAnd o.form (.att .speech h.atom holder inner.form)
        | none, none =>
          Form.mkAnd o.form
            (.att .speech { pred := "", args := [], time := .unspecified } holder inner.form)
      let said : Res := found.foldl (fun r x => r.rule x)
        ((Res.merge o inner form).rule "R-SPEECH-SEQUENCE")
      let mem : Member :=
        if subWord != "" then
          { (looseSub lex { m with sub := subWord, linker := "" } said) with turn := m.turn != "" }
        else { linker := m.linker, turn := m.turn != "", res := said }
      mem :: seqGo lex { ctx with chained := if subWord != "" then ctx.chained
                                              else m.chainOut ctx.chained }
               fuel (next m.hostOf) after
    else
      -- a subordinating word that stands between the clauses governs the
      -- clause after it: "lest he reach out his hand"
      let m0 := m
      let m : Node :=
        if m0.sub == "" && m0.role == "" && lex.relation m0.linker == .none &&
            (linkKindOf (lex.link m0.linker)).isSome then
          { m0 with sub := m0.linker, linker := "" }
        else m0
      let r0 :=
        if m.elided && m.resumed && (prev ctx).isNone && !rest.isEmpty then
          -- a fronted phrase that a later word takes up says nothing by itself
          ({ rules := ["R-DISLOCATION"] } : Res).asides (m.asides.map fun f => f ctx)
        else
          m.sem (if m.elided then { ctx with host := prev ctx, under := m.sub }
                 else { ctx with under := m.sub })
      let r1 :=
        if lex.norLinks.contains m.linker && !(m.negs.any lex.isNeg) then
          { r0 with form := mkNeg r0.form, rules := "R-COORD-NOR" :: r0.rules }
        else r0
      let mem0 : Member := if m.role == "" then looseSub lex m r1 else { linker := m.linker, res := r1 }
      -- a weqatal clause joined by "and" can carry a dependent clause on
      let anchor := match m.verb with
        | some w => w.id
        | none => ""
      let canCont := m.sub == "" && m.role == "" && lex.relation m.linker == .addition &&
        (match m.verb with
         | some w => (match w.verb with
           | some v => v.form == .hWeqatal
           | none => false)
         | none => false)
      let mem : Member :=
        { mem0 with turn := m.turn != ""
                    contAnchor := if canCont then anchor else ""
                    contMain := canCont && ctx.picked "link" anchor == some "main" }
      -- a dependent clause leaves a standing command as it was
      let chained := if m.sub != "" then ctx.chained else m.chainOut ctx.chained
      mem :: seqGo lex { ctx with chained := chained } fuel
        (if m.elided then prev else next m.hostOf) rest

/-- A sentence opened by a word that means "for" or "when", with a verb form
that fits a case ("when an ox gores ..."), and more clauses after it. -/
def isCaseOpener (lex : Lex) (m : Node) (rest : List Node) : Bool :=
  lex.caseLinks.contains m.linker && m.clause && m.sub == "" && !rest.isEmpty &&
    (match m.verb with
     | some w => (match w.verb with
       | some v => v.form == .hYiqtol
       | none => false)
     | none => false)

/-- Read a sequence. When the first clause's subject is quantified and every
later clause is about the same subject, the quantifier covers them all. -/
def seqSem (lex : Lex) (members : List Node) (prev : Ctx → Option Host) (ctx : Ctx) : Res :=
  let plain (c : Ctx) : Res := seqJoin lex (seqGo lex c (members.length + 1) prev members)
  match members with
  | [] => {}
  | m0 :: rest =>
    if isCaseOpener lex m0 rest then
      -- "when ..." states a case and what holds in it; "for ..." gives a
      -- ground. A law book takes the first by default, other books the second.
      let anchor := match m0.verb with
        | some w => w.id
        | none => ""
      let dflt := if ctx.law then "when" else "for"
      let want := (ctx.picked "link" anchor).getD dflt
      let taken := if want == "when" then "when" else if want == "for" then "for" else dflt
      let ch : Choice :=
        { kind := "link", anchor := anchor
          options := [("when", "R-KI-CONDITION"), ("for", "R-KI-REASON")], taken := taken }
      if taken == "when" then
        let p := m0.sem { ctx with under := m0.linker }
        let q := seqJoin lex
          (seqGo lex { ctx with ruling := ctx.law } (rest.length + 1) m0.hostOf rest)
        { (Res.merge p q (.cond .general p.form q.form)) with
            rules := "R-KI-CONDITION" :: (p.rules ++ q.rules)
            choices := ch :: (p.choices ++ q.choices) }
      else
        let r := plain ctx
        { r with choices := ch :: r.choices }
    else
    match m0.subjLift ctx with
    | some q =>
      if (q.kind == "all" || q.kind == "some") && !rest.isEmpty &&
          rest.all (fun m => m.clause && m.ptrs.contains q.var) then
        let ctx' : Ctx := { ctx with bind := (q.var, Term.var q.var) :: ctx.bind
                                     outer := q.var :: ctx.outer }
        let body := (plain ctx').capture q.var
        let r := (q.restr ctx' (.var q.var)).capture q.var
        let form :=
          if q.kind == "all" then Form.all q.var r.form body.form
          else Form.ex q.var r.form body.form
        (Res.merge body r form).rule "R-QUANT-SCOPE-COORD"
      else plain ctx
    | none => plain ctx

/-- A group of clauses: main clauses in sequence, with the dependent clauses
attached to them. -/
def groupSem (lex : Lex) (mains deps : List Node) : Ctx → Res :=
  let head := mains.find? fun k => k.clause
  let hostOf : Ctx → Option Host := match head with
    | some h => h.hostOf
    | none => fun _ => none
  let gov := match head with
    | some h => h.verb
    | none => none
  let hasContent := match head with
    | some h => h.hasContent
    | none => false
  let words := mains.flatMap fun k => k.words
  let plain := attachAll lex gov hostOf words hasContent (seqSem lex mains (fun _ => none)) deps
  match mains with
  | [m] =>
    -- "if A, then B", with B marked as the dependent clause
    if isCondNode lex m && m.role == "" && !deps.isEmpty &&
        deps.all (fun d => !isCondNode lex d) then
      fun ctx =>
        let p := m.sem { ctx with under := m.sub }
        let q := seqSem lex deps m.hostOf ctx
        (Res.merge p q (.cond (condKindOf (lex.link m.sub)) p.form q.form)).rule "R-COND"
    else plain
  | _ => plain

/-! ## Reading a predication -/

def isNegWordNode (lex : Lex) (k : Node) : Bool :=
  match k.word with
  | some w => lex.isNeg w.lemma && !k.nominal && (w.role == "adv" || w.role == "" || w.role == "p")
  | none => false

/-- The negatives of a clause: its own negative words and those that stand
inside its phrases ("not even Solomon ..."). -/
def negWordsOf (lex : Lex) (kids : List Node) : List String :=
  kids.flatMap fun k =>
    if k.lemma == "בֵּלֶת" && k.role == "adv" && kids.any (fun n => n.verb.any Word.isInfinitive) then ["בְּלִי"]
    else if isNegWordNode lex k then [k.lemma]
    else if !k.clause then k.negs
    else []

/-- A negative right before an "all" phrase denies the "all". -/
def negBeforeAll (lex : Lex) : List Node → Bool
  | a :: b :: rest =>
    (isNegWordNode lex a && b.nominal && b.quant == "all") || negBeforeAll lex (b :: rest)
  | _ => false

def negInsideAll (kids : List Node) : Bool :=
  kids.any fun k => k.nominal && !k.clause && k.quant == "all" && !k.negs.isEmpty

def verbKidsOf (kids : List Node) : List Word :=
  (kids.filter fun k => k.role == "v" || k.role == "vc").filterMap fun k => k.verb

/-- The main verb: the finite one when a clause holds several verb forms. -/
def verbOfKids (kids : List Node) : Option Word :=
  let vs := verbKidsOf kids
  match vs.find? (fun w => w.isFinite) with
  | some w => some w
  | none => vs.head?

/-- The other verb forms of the clause: participles beside the main verb. -/
def sideVerbsOf (kids : List Node) : List Word :=
  match verbOfKids kids with
  | some m => (verbKidsOf kids).filter fun w => w.id != m.id
  | none => []

/-- Verbs coordinated with the main verb inside one verb phrase. -/
def coVerbsOf (kids : List Node) : List (String × Word) :=
  match verbOfKids kids with
  | some m =>
    (kids.filter fun k => k.role == "v" || k.role == "vc").flatMap fun k =>
      match k.verb with
      | some w => if w.id == m.id then k.coVerbs else []
      | none => []
  | none => []

def remnantsOf (kids : List Node) : List (String × String × String) :=
  kids.flatMap fun k =>
    if k.clause || !k.nominal || k.role == "" || k.role == "aux" then []
    else (if k.members.isEmpty then [k.headId] else k.members).map fun id => (k.role, k.prep, id)

def contentRoles : List String := ["o", "s", "o2"]

/-- The clause says what its host's verb says, knows, thinks or wants. -/
def isContentKid (lex : Lex) (k : Node) : Bool :=
  k.clause && !k.nominal && (contentRoles.contains k.role || k.ruleName == "that-VP") &&
    (k.sub == "" || lex.contentLinks.contains k.sub)

/-- The clause is attached to its host as a condition, ground, aim, time or
circumstance. -/
def isAdvKid (lex : Lex) (k : Node) : Bool :=
  k.clause && !isContentKid lex k && !(k.nominal && argRoles.contains k.role) &&
    (k.temporalFrame || k.role == "adv" || k.role == "pp" || contentRoles.contains k.role || k.ruleName == "that-VP")

/-- An adverb that is kept as a modifier of the predicate. -/
def isAdverbArg (lex : Lex) (k : Node) : Bool :=
  match k.word with
  | some w =>
    (w.cls == "adv" || w.cls == "adj" || (w.cls == "conj" && w.lemma == "οὗ")) &&
      w.role == "adv" && !k.inert &&
      !lex.isNeg w.lemma && !lex.focusAdverbs.contains w.lemma
  | none => false

structure Core where
  host : Host
  quants : List QBind
  rules : List String
  choices : List Choice
  asides : List (Ctx → Res)
  /-- The context with this clause's quantified arguments bound. -/
  ctxQ : Ctx
  /-- "He is the one who ...": what the predicate says of the subject. -/
  predDesc : Option (Ctx → Term → Res) := none

def dedupQuants : List QBind → List String → List QBind
  | [], _ => []
  | q :: rest, seen =>
    if seen.contains q.var then dedupQuants rest seen else q :: dedupQuants rest (q.var :: seen)

/-- Predicate, arguments and time of a clause, without negation or quantifiers. -/
def coreOf (lex : Lex) (kids : List Node) (ctx0 : Ctx) : Core :=
  let vWord := verbOfKids kids
  let nonPast := match vWord with
    | some w => (match w.verb with
      | some v => !(v.form == .gAorist || v.form == .gImperfect || v.form == .gPluperfect ||
                    v.form == .hQatal || v.form == .hWayyiqtol)
      | none => true)
    | none => true
  let ctx : Ctx := { ctx0 with openClause := !ctx0.narrative && nonPast }
  let copular := match vWord with
    | some w => w.lemma == lex.copula
    | none => true
  let isPredDesc (k : Node) : Bool :=
    copular && k.nominal && !k.clause && k.role == "p" && k.described && k.restr.isSome &&
      k.quant == ""
  let predDesc := match kids.find? isPredDesc with
    | some k => k.restr
    | none => none
  let nomArgs := kids.filter fun k => k.nominal && argRoles.contains k.role
  let adjuncts := kids.filter fun k =>
    k.nominal && !k.clause && (k.role == "adv" || k.role == "pp") && !isAdverbArg lex k
  let pKids := kids.filter fun k =>
    (k.nominal || k.wh) && !k.clause && k.role == "p" && !isPredDesc k
  let advWords := kids.filter (isAdverbArg lex)
  let nodes := nomArgs ++ adjuncts ++ pKids
  let qIds := (nodes.filter (willQuantify ctx)).map fun k => k.headId
  let ctxQ : Ctx := { ctx with bind := qIds.map (fun id => (id, Term.var id)) ++ ctx.bind }
  -- a pointer into a dependent clause names that clause, not an argument
  let inClause := (kids.filter fun k => k.clause && !k.nominal).flatMap fun k => k.wordIds
  let frame : List (String × String) :=
    match vWord with
    | some w =>
      (frameLabels.flatMap fun l => (w.pointers l).map fun id => (l, id)).filter fun p =>
        !inClause.contains p.2
    | none => []
  -- the phrase a frame pointer names: the one it heads, or the one it stands in
  let nodeOf (id : String) : Option Node :=
    match nodes.find? (fun k => k.headId == id && (k.members.isEmpty || k.quant != "")) with
    | some k => some k
    | none =>
      -- "every city or house": a pointer to one member names the whole phrase
      match nodes.find? (fun k => k.quant != "" && k.members.contains id) with
      | some k => some k
      | none => nodes.find? fun k =>
          !k.clause && (k.members.isEmpty || !k.correction.isEmpty) && k.words.any fun w => w.id == id
  let targeted (k : Node) : Bool :=
    frame.any fun p => p.2 == k.headId ||
      (match nodeOf p.2 with
       | some n => n.headId == k.headId
       | none => false)
  -- arguments named by the semantic frame; a phrase is used once
  let fromFrame : List ArgOut :=
    (frame.foldl (fun (acc : List ArgOut × List (String × String)) p =>
      let plain : ArgOut := { arg := { role := p.1, term := ctxQ.termOfId p.2 } }
      -- An appositive restatement can cause a frame to point to a
      -- negative focus particle and to the same participant twice.
      let focus := nodes.find? fun k => k.notes.contains "R-ADDITIVE-FOCUS" &&
        k.words.any (·.id == p.2)
      if focus.any (fun k => k.words.any (fun w => w.id == p.2 && lex.isNeg w.lemma) ||
          acc.1.any (fun x => x.arg.role == p.1 && x.arg.term == plain.arg.term)) then acc
      else match nodeOf p.2 with
      | some k =>
        if acc.2.contains (p.1, k.headId) then acc
        else if acc.2.any (fun u => u.2 == k.headId) then (acc.1 ++ [plain], acc.2)
        else (acc.1 ++ [nominalArg ctx ctxQ p.1 k], (p.1, k.headId) :: acc.2)
      | none => (acc.1 ++ [plain], acc.2)) ([], [])).1
  -- arguments the syntax gives and the frame does not name
  let fromSyntax : List ArgOut := (nomArgs.filter fun k => !targeted k).map fun k =>
    nominalArg ctx ctxQ (if k.prep == "" then k.role else k.prep) k
  let fromAdjuncts : List ArgOut := (adjuncts.filter fun k => !targeted k).map fun k =>
    nominalArg ctx ctxQ (if k.prep == "" then "adv" else k.prep) k
  let fromPredicate : List ArgOut := (pKids.filter fun k => !targeted k).map fun k =>
    nominalArg ctx ctxQ (if k.prep == "" then "p" else k.prep) k
  let fromAdverbs : List ArgOut := advWords.map fun k =>
    { arg := { role := "adv", term := if k.wh then .var k.headId else .ent [k.lemma] } }
  -- a subject the verb form implies and the source points to
  let implied : List ArgOut :=
    match vWord with
    | some w =>
      if frame.isEmpty && !(nomArgs.any fun k => k.role == "s") then
        ((w.pointers "subjref").filter fun id => !inClause.contains id).map fun id =>
          { arg := { role := "s", term := ctxQ.termOfId id } }
      else []
    | none => []
  let all0 := fromFrame ++ fromSyntax ++ implied ++ fromPredicate ++ fromAdjuncts ++ fromAdverbs
  -- a coordinated phrase whose members the frame names one by one still adds
  -- what its members say in passing: "plants yielding seed, and trees ..."
  let coordAsides : List (Ctx → Res) :=
    (nodes.filter fun k => !k.members.isEmpty && k.quant == "" && targeted k).flatMap fun k =>
      k.asides ++ k.mods
  -- the one a description or a relative clause is about, when no word names it
  let gap : List ArgOut :=
    match ctx.zero with
    | some t =>
      if t == .ent ["_"] || all0.any (fun x => x.arg.term == t) then []
      else
        let has (roles : List String) : Bool := all0.any fun x => roles.contains x.arg.role
        if !has ["s", "A0"] then [{ arg := { role := "s", term := t } }]
        else if ctx.under != "rel" then []
        else if !has ["o", "A1"] then [{ arg := { role := "o", term := t } }]
        else [{ arg := { role := "rel", term := t } }]
    | none => []
  let all := gap ++ all0
  let (time, timeRules, timeChoices) :=
    match vWord with
    | some w =>
      timeOf lex ctx
        (!qIds.isEmpty || ctx.zero.isSome || nodes.any (fun k => k.described && k.role == "s")) w
    | none =>
      let anchor := (nodes.head?.map Node.headId).getD ""
      if ctx.narrative && anchor != "" && ctx.under == "" then
        let past := ctx.picked "time" anchor == some "past"
        (if past then TimeRef.past else .present,
          [if past then "R-VERBLESS-PAST" else "R-VERBLESS-PRESENT"],
          [{ kind := "time", anchor := anchor, taken := if past then "past" else "present"
             options := [("present", "R-VERBLESS-PRESENT"), ("past", "R-VERBLESS-PAST")] }])
      else (TimeRef.present, ["R-VERBLESS-PRESENT"], [])
  let pred := match vWord with
    | some w => w.lemma
    | none => lex.copula
  -- the frame label of a phrase: the pointer may name any word of it
  let frameOf (k : Node) : Option (String × String) :=
    frame.find? fun p =>
      p.2 == k.headId ||
        (match nodeOf p.2 with
         | some n => n.headId == k.headId
         | none => false)
  let subjRole :=
    match kids.find? (fun k => k.role == "s" && k.nominal && k.prep == "") with
    | some k =>
      (match frameOf k with
       | some p => p.1
       | none => "s")
    | none =>
      if frame.any (fun p => p.1 == "A0") then "A0"
      else if frame.isEmpty then "s"
      else "A1"
  let objRole :=
    match kids.find? (fun k => k.role == "o" && k.nominal) with
    | some k =>
      (match frameOf k with
       | some p => p.1
       | none => "o")
    | none => if subjRole != "A1" && frame.any (fun p => p.1 == "A1") then "A1" else "o"
  let ioRole :=
    match kids.find? (fun k => k.role == "io" && k.nominal) with
    | some k =>
      (match frameOf k with
       | some p => p.1
       | none => "io")
    | none => if frame.any (fun p => p.1 == "A2") then "A2" else "io"
  { host := { pred := pred, args := all.map (fun x => x.arg), time := time, subjRole := subjRole
              objRole := objRole, ioRole := ioRole
              level := match vWord with
                | some w => w.qdepth
                | none => qdepthOf (kids.flatMap fun k => k.words)
              must := match vWord with
                | some w => (match w.verb with
                  | some v => v.mood == .imperative
                  | none => false)
                | none => false }
    quants := dedupQuants (all.filterMap fun x => x.q) []
    rules := timeRules ++ (if gap.isEmpty then [] else ["R-DESCRIBED-GAP"])
    choices := (all.flatMap fun x => x.choices) ++ timeChoices
    asides := (all.flatMap fun x => x.asides) ++ coordAsides
    ctxQ := ctxQ
    predDesc := predDesc }

/-- A cry that stands as the predicate of its clause: "woe to you". -/
def isExclaim (k : Node) : Bool :=
  !k.inert && !k.nominal &&
    (match k.word with
     | some w =>
       (w.cls == "ptcl" || w.cls == "intj" || w.cls == "ij") && (w.role == "s" || w.role == "p")
     | none => false)

/-- The parts of a clause that leaves its predicate out. -/
def gapParts (kids : List Node) : List Node :=
  kids.filter fun k => k.nominal && !k.clause && k.role != "" && k.role != "aux"

/-- Reading of a clause that leaves out its predicate: the predicate of the
clause before it, with this clause's own parts in place of the earlier ones.
"I killed a man for my wound, and a boy for my bruise." -/
def gappedSem (lex : Lex) (kids : List Node) (ctx : Ctx) : Res :=
  let parts := gapParts kids
  -- "and behold, a voice from heaven": a subject with where or how it is, and
  -- no verb, is a statement of its own
  let hasSubject := parts.any fun k => k.role == "s" && k.prep == ""
  -- "the one over the house": what a description is about is its subject
  let about : Option Term := match ctx.zero with
    | some t => if t == .ent ["_"] || hasSubject || parts.isEmpty then none else some t
    | none => none
  let verbless : Option Host :=
    match about with
    | some t =>
      some { pred := lex.copula, args := [{ role := "s", term := t }], time := .present
             subjRole := "s" }
    | none =>
      if hasSubject && (parts.length ≥ 2 || kids.any fun k => k.inert) then
        some { pred := lex.copula, args := [], time := .present, subjRole := "s" }
      else if lex.lang == .greek && parts.length ≥ 2 &&
          parts.all (fun k => k.prep != "" || k.lemma == "οὕτω(ς)") &&
          parts.any (fun k => k.prep == "διά") && parts.any (fun k => k.prep == "εἰς") then
        -- Preserve both the means and all coordinated goals without borrowing
        -- a finite verb, time or agent from an unrelated sentence.
        some { pred := lex.copula, args := [], time := .unspecified, subjRole := "s" }
      else none
  -- the predicate comes from the clause before, else the clause is verbless,
  -- else the predicate comes from the sentence before
  let roleIn (h : Host) (k : Node) : String :=
    if k.prep != "" then k.prep
    else if k.role == "s" then h.subjRole
    else if k.role == "o" then h.objRole
    else if k.role == "io" then h.ioRole
    else if k.role == "pp" then "adv"
    else k.role
  -- across sentences a predicate is taken over only where every part of the
  -- clause steps into a place the earlier clause has, and the two stand at
  -- the same level of quotation: an answer takes the predicate of the
  -- question, not of "he said"
  let lvl := qdepthOf (parts.flatMap fun k => k.words)
  let fits (h : Host) : Bool :=
    !parts.isEmpty && (h.level == 0 || lvl == 0 || lvl ≤ h.level) &&
      parts.all fun k => h.args.any fun a => a.role == roleIn h k
  -- "woe to you": the cry is the predicate
  let exclaim : Option Host := match kids.find? isExclaim with
    | some k => some { pred := k.lemma, args := [], time := .present, subjRole := "s" }
    | none => none
  let (host, rule) : Option Host × String :=
    match exclaim, ctx.host, verbless, ctx.carried.find? fits with
    | some e, _, _, _ => (some e, "R-EXCLAMATION")
    | none, some h, _, _ => (some h, "R-ELIDED")
    | none, none, some v, _ =>
      (some v, if v.time == .unspecified then "R-ELLIPTICAL-RESULT" else "R-VERBLESS-CLAUSE")
    | none, none, none, some c => (some c, "R-ELIDED-FROM-SENTENCE-BEFORE")
    | none, none, none, none => (none, "")
  match host with
  | none =>
    if !parts.isEmpty && (parts.any (fun k => k.wh) ||
        (ctx.inSpeech && parts.length == 1 && ctx.under == "" && (negWordsOf lex kids).isEmpty)) then
      let phrase (k : Node) : Res :=
        let o := nominalArg ctx ctx "of" k
        let b : Res := { form := mentionForm o.arg.term, rules := ["R-BARE-PHRASE"] }
        let r := (applyQuants ctx b false o.q.toList).asides (o.asides.map fun f => f ctx)
        if k.wh then { r with form := .ask k.headId r.form, rules := "R-QUESTION-WH" :: r.rules }
        else r
      parts.foldl (fun r k => Res.join Form.mkAnd r (phrase k)) {}
    else
      { form := .unread "clause without a predicate" (parts.flatMap fun k => k.wordIds)
        rules := ["R-ELIDED-NO-HOST"] }
  | some h00 =>
    -- "not clothed like one of these": what the clause is compared with takes
    -- over the predicate and its own places, not where, when or how
    let comparing := rule == "R-ELIDED" && lex.link ctx.under == some .comparison
    let h0 : Host :=
      if comparing then
        { h00 with args := h00.args.filter fun a =>
            argRoles.contains a.role || frameLabels.contains a.role || a.role == "p" }
      else h00
    let h : Host :=
      { h0 with args := h0.args.map fun a =>
          match a.term with
          | .var x =>
            if ctx.outer.contains x || ctx.bind.any (fun p => p.1 == x) then a
            else { a with term := ctx.staticTerm x }
          | _ => a }
    let describing := match parts with
      | [k] => if k.role == "p" && k.described && k.quant == "" then k.restr else none
      | _ => none
    match describing with
    | some rf =>
      -- "..., the one who brought you out": said of the earlier subject
      (rf { ctx with host := none, asked := true } h.holder).rule "R-PREDICATE-DESCRIPTION"
    | none =>
      let eachMember := match parts with
        | [k] => if k.role == "s" && k.quant == "" && k.prep == "" then k.members else []
        | _ => []
      if !eachMember.isEmpty then
        -- "nor the angels, nor the Son": the predicate is said of each
        let (neg, _, negRules) := clauseNegation lex (negWordsOf lex kids)
        let atoms := eachMember.map fun id =>
          Form.atom { pred := h.pred, args := replaceRole h.args h.subjRole (ctx.termOfId id)
                      time := h.time }
        { form := Form.conj (if neg then atoms.map mkNeg else atoms), rules := rule :: negRules }
      else
      let qIds := (parts.filter (willQuantify ctx)).map fun k => k.headId
      let ctxQ : Ctx := { ctx with bind := qIds.map (fun id => (id, Term.var id)) ++ ctx.bind }
      let outs := parts.map fun k => nominalArg ctx ctxQ (roleIn h k) k
      let args := (outs.foldl (fun (acc : List Arg × List String) o =>
        if acc.2.contains o.arg.role then (acc.1 ++ [o.arg], acc.2)
        else (replaceRole acc.1 o.arg.role o.arg.term, o.arg.role :: acc.2)) (h.args, [])).1
      let body : Res :=
        { form := .atom { pred := h.pred, args := args, time := h.time }
          rules := [rule], choices := outs.flatMap fun o => o.choices }
      let (neg, _, negRules) := clauseNegation lex (negWordsOf lex kids)
      let q := applyQuants ctxQ body neg (dedupQuants (outs.filterMap fun o => o.q) [])
      let q1 : Res := { q with rules := negRules ++ q.rules }
      -- "render to Caesar ..., and to God ...": the command covers both
      let q2 : Res :=
        if h.must && rule == "R-ELIDED" && ctx.under == "" then
          { q1 with form := .modal .obligation q1.form, rules := "R-ELIDED-COMMAND" :: q1.rules }
        else q1
      let q3 := q2.asides ((outs.flatMap fun (o : ArgOut) => o.asides).map fun f => f ctx)
      (parts.filter fun k => k.wh).foldr (fun k r =>
        { r with form := .ask k.headId r.form, rules := "R-QUESTION-WH" :: r.rules }) q3

/-- Whether a command stands for the clauses after this one. An imperative,
jussive or cohortative gives one. A Hebrew weqatal clause, and a clause with
a second-person yiqtol, carry on whatever stood before them: that is how
Hebrew continues a command ("go, and strike, and do not spare"). Any other
finite clause or participle clause ends it. -/
def chainStep (verb : Option Word) (before : Bool) : Bool :=
  match verb with
  | some w =>
    (match w.verb with
     | some v =>
       if v.mood == .imperative || v.mood == .volitive then true
       else if v.mood == .indicative && v.form == .hWeqatal then before
       else if v.mood == .indicative && v.form == .hYiqtol && w.person == some .second then before
       else if w.isFinite || w.isParticiple then false
       else before
     | none => before)
  | none => before

/-- What kind of speech act the verb form makes of the clause. -/
def forceOf (ctx : Ctx) (w : Option Word) (neg emphatic permissive : Bool) (φ : Form) :
    Form × List String × List Choice :=
  match w with
  | none => (φ, [], [])
  | some w =>
    match w.verb with
    | none => (φ, [], [])
    | some v =>
      let main := ctx.under == ""
      let second := w.person == some .second
      if v.mood == .imperative then (.modal .obligation φ, ["R-IMPERATIVE"], [])
      else if v.mood == .volitive then
        if neg && second then (.modal .obligation φ, ["R-PROHIBITION"], [])
        else (.modal .volition φ, ["R-VOLITIVE"], [])
      else if v.mood == .optative && main then (.modal .volition φ, ["R-OPTATIVE-WISH"], [])
      else if v.mood == .subjunctive && main then
        if emphatic then (φ, ["R-SUBJ-EMPHATIC-DENIAL"], [])
        else if neg && second then (.modal .obligation φ, ["R-PROHIBITION"], [])
        else if w.person == some .first && w.number == some .plural then
          (.modal .volition φ, ["R-HORTATORY"], [])
        else (φ, ["R-SUBJ-MAIN"], [])
      else if v.mood == .indicative && main &&
          (second || (ctx.ruling && w.person == some .third)) &&
          (v.form == .gFuture || v.form == .hYiqtol || v.form == .hWeqatal) then
        -- "you shall not ...", or in a case of law "the ox shall be stoned":
        -- a statement about the future or what is to be done
        -- after an imperative the same forms continue the command, in any book
        let chained := ctx.chained && second && (v.form == .hYiqtol || v.form == .hWeqatal)
        let prohibition := neg && !emphatic && second && ctx.directive
        let rule :=
          if prohibition then "R-CITED-PROHIBITION"
          else if ctx.namedCommands.contains w.id then "R-NAMED-COMMAND"
          else if chained then "R-COMMAND-CHAIN"
          else if second then "R-FUTURE-COMMAND" else "R-CASE-RULING"
        let dflt := if permissive && (ctx.directive || ctx.exceptFrom.isSome) then "permission"
                    else if ctx.law || chained || prohibition ||
                       (second && v.form == .gFuture && (ctx.commandList || ctx.namedCommands.contains w.id)) then "command" else "statement"
        let opts := [("statement", "R-FUTURE-STATEMENT"), ("command", rule)] ++
          (if permissive then [("permission", "R-PERMISSION")] else [])
        let want := (ctx.picked "force" w.id).getD dflt
        let taken := if opts.any (fun o => o.1 == want) then want else dflt
        let ch : Choice := { kind := "force", anchor := w.id, options := opts, taken := taken }
        if taken == "permission" then (.modal .permission φ, ["R-PERMISSION"], [ch])
        else if taken == "command" then (.modal .obligation φ, [rule], [ch])
        else (φ, [], [ch])
      else (φ, [], [])

/-- The last word carries a question mark. -/
def endsWithQuestion (ws : List Word) : Bool :=
  match ws.getLast? with
  | some w => w.after.toList.any fun c => c == ';' || c == Char.ofNat 0x37E
  | none => false

/-- The id that names a dependent clause: its first word. -/
def depId (d : Node) : String :=
  match d.words.head? with
  | some w => w.id
  | none => ""

/-- "No one ..., except X": the dependent clause names what the host leaves out. -/
def isExceptiveDep (lex : Lex) (dep : Node) : Bool :=
  let link := lex.link dep.sub
  (link == some .condReal || link == some .exception) && dep.elided &&
    (dep.negs.any lex.isNeg || link == some .exception)

def dedupChoices : List Choice → List Choice
  | [] => []
  | c :: rest =>
    if rest.any (fun d => d.kind == c.kind && d.anchor == c.anchor) then dedupChoices rest
    else c :: dedupChoices rest

/-- A dependent clause that speaks of something a quantifier of its host
binds belongs inside the scope of that quantifier. -/
def depInside (core : Core) (d : Node) : Bool :=
  !core.quants.isEmpty &&
    (let r := d.sem { core.ctxQ with under := d.sub, asked := true, zero := none, host := none }
     core.quants.any fun q => r.form.mentions q.var || r.background.any fun φ => φ.mentions q.var)

/-- A clause with its own predicate. `inside` names the dependent clauses that
belong inside the scope of the clause's quantifiers; the others are attached
by the caller. The order of building is: predicate and arguments, negation,
speech act, dependent clauses, quantifiers, question. -/
def statementSem (lex : Lex) (kids : List Node) (endsQ : Bool) (inside : List String)
    (ctx : Ctx) : Res :=
  let vWord := verbOfKids kids
  let core := coreOf lex kids ctx
  let negs := negWordsOf lex kids
  let (negPlain, emphatic, negRules) := clauseNegation lex negs
  let contentKids := kids.filter (isContentKid lex)
  let govLemma := match vWord with
    | some w => w.lemma
    | none => ""
  let indicative := match vWord with
    | some w => (match w.verb with
      | some v => v.mood == .indicative
      | none => true)
    | none => true
  let anchor := match vWord with
    | some w => w.id
    | none => (match kids.head? with
      | some k => (match k.words.head? with
        | some w => w.id
        | none => "")
      | none => "")
  -- is the clause a question, and does its wording expect an answer?
  let whKid := kids.find? fun k => k.wh && !k.clause
  let innerAsks := contentKids.any fun k =>
    k.question && (lex.speechVerbs.contains govLemma || k.wh)
  let isQuestion := whKid.isSome || (endsQ && !innerAsks && !ctx.asked)
  let expects :=
    if isQuestion && whKid.isNone && indicative then
      (if negs.any lex.expectYes.contains then "yes"
       else if negs.any lex.expectNo.contains then "no" else "")
    else ""
  let neg := negPlain && expects == ""
  let scopeOpen := neg && lex.lang == .hebrew && core.quants.any (fun q => q.kind == "all")
  let wide0 := neg && (negBeforeAll lex kids || negInsideAll kids)
  let wide := if scopeOpen then
      match ctx.picked "scope" anchor with
      | some "negated_universal" => true
      | some "universal_negation" => false
      | _ => wide0
    else wide0
  let partitive := kids.find? fun k => k.prep == "מִן" && k.quant == "all"
  let exception := match ctx.exceptFrom, partitive with
    | some (id, t), some k => if id == anchor then some (k.headId, t) else none
    | _, _ => none
  let permissive := !neg && partitive.isSome && (vWord.any fun w =>
    w.person == some .second && w.verb.any fun v => v.form == .hYiqtol) &&
    (exception.isSome || kids.any fun k => k.word.any fun w =>
      w.lemma == govLemma && w.verb.any fun v => v.form == .hInfAbsolute)
  -- "no one" brings the negation with it
  let noQuant := core.quants.any fun q => q.kind == "no"
  let negInner := (neg && !wide) || noQuant
  -- the clause without its quantifiers, read under a given context
  let inner (c : Ctx) : Res :=
    let k := coreOf lex kids c
    let host := k.host
    -- what is said, known or wanted
    let coreRes : Res :=
      if contentKids.isEmpty then
        match k.predDesc with
        | some rf =>
          let d := rf { c with host := none, asked := true } host.holder
          { d with rules := "R-PREDICATE-DESCRIPTION" :: (k.rules ++ d.rules)
                   choices := k.choices ++ d.choices }
        | none =>
          let co := coVerbsOf kids
          let atoms := Form.atom host.atom ::
            co.map fun p => Form.atom { host.atom with pred := p.2.lemma }
          let form :=
            if co.any (fun p => lex.orLinks.contains p.1) then Form.disj atoms else Form.conj atoms
          { form := form
            rules := "R-PREDICATION" :: ((if co.isEmpty then [] else ["R-VERB-COORD"]) ++ k.rules)
            choices := k.choices }
      else
        let quoted := contentKids.flatMap Node.words
        let coordinated := (quoted.filter fun w =>
          w.person == some .second && w.verb.any fun v => v.form == .gFuture).length ≥ 2
        let citation := vWord.any fun w => w.verb.any fun v =>
          v.form == .gPerfect && v.voice == .passive && ["γράφω", "λέγω"].contains w.lemma
        let statute := govLemma == "צָוָה" || govLemma == "ἐντέλλομαι" ||
          (lex.speechVerbs.contains govLemma &&
            (host.args.any (fun a => a.term == .ent ["νόμος"]) ||
             citation || coordinated))
        let under := match contentKids.head? with
          | some x => x.sub
          | none => ""
        let inner0 := seqSem lex contentKids (fun _ => none)
          { c with host := none, under := under, asked := isQuestion || c.asked, zero := none
                   ruling := false, chained := false, directive := statute, inSpeech := lex.speechVerbs.contains govLemma
                   commandList := statute && coordinated && quoted.any (fun w =>
                     (citation && w.lemma == "μόνος") || w.verb.any fun v => v.mood == .imperative)
                   observer := if lex.factiveVerbs.contains govLemma then some host.holder else none
                   -- "They said: The first.": a bare phrase takes its
                   -- predicate from the sentence it answers
                   carried := if contentKids.all (fun x => x.elided) then c.carried else []
                   narrative := c.narrative && !lex.speechVerbs.contains govLemma }
        let conditional := contentKids.any fun x => lex.link x.sub == some .condReal
        if conditional && lex.oathVerbs.contains govLemma then
          -- "I swore: if they enter ..." is a sworn denial
          let b : Res := { form := .atom host.atom, rules := k.rules, choices := k.choices }
          oathReading c .oath "R-OATH-IF" anchor host.atom host.holder b inner0
        else
          let said :=
            if conditional then
              { inner0 with form := .ask "" inner0.form
                            rules := "R-INDIRECT-QUESTION" :: inner0.rules }
            else inner0
          match lex.modality govLemma with
          | some m =>
            { said with form := .modal m said.form
                        rules := "R-MODAL-VERB" :: (k.rules ++ said.rules)
                        choices := k.choices ++ said.choices }
          | none =>
            -- Keep assumptions of embedded content in its own account.
            let cls := lex.attClass govLemma
            let finiteContent := contentKids.any fun x =>
              match x.verb with
              | some w => w.isFinite
              | none => false
            let govThird := match vWord with
              | some w => w.person != some .first && w.person != some .second
              | none => false
            let direct := cls == .speech && finiteContent &&
              (under == "" ||
                (govThird && contentKids.any fun x => x.words.any fun w =>
                  w.person == some .first || w.person == some .second))
            let own := if direct then said.sealed.rule "R-DIRECT-SPEECH" else said.sealed
            { own with form := .att cls host.atom host.holder own.form
                       rules := "R-CONTENT-CLAUSE" :: (k.rules ++ own.rules)
                       choices := k.choices ++ own.choices }
    -- "him alone shall you serve": the same is denied of everything else
    let coreRes : Res :=
      match kids.find? (fun x => x.onlyId != "" && x.nominal && !x.clause) with
      | some x =>
        let t := c.termOfId x.headId
        let other := coreRes.form.substTerm t (.var x.onlyId)
        if other == coreRes.form then coreRes
        else
          { coreRes with
              form := .and coreRes.form (.all x.onlyId (.neg (.eq (.var x.onlyId) t)) (mkNeg other))
              rules := "R-ONLY" :: coreRes.rules }
      | none => coreRes
    let r1 : Res := if negInner then { coreRes with form := mkNeg coreRes.form } else coreRes
    let (forced, forceRules, forceChoices) := forceOf c vWord neg emphatic permissive r1.form
    let r2 : Res := { r1 with form := forced, rules := forceRules ++ r1.rules
                              choices := r1.choices ++ forceChoices }
    -- "answering, he said": verb forms beside the main verb add what they say in passing
    let beside : List Res := (sideVerbsOf kids).map fun w =>
      { form := .atom (wordAtom c w none)
        rules := [if w.isParticiple then "R-PARTICIPLE-CIRCUMSTANCE" else "R-VERB-SERIES"] }
    r2.asides ((k.asides.map fun f => f c) ++ beside)
  let hostOf : Ctx → Option Host := fun c => some (coreOf lex kids c).host
  let hostWords := (kids.filter fun k => !k.clause).flatMap Node.words
  let deps := (kids.filter (isAdvKid lex)).filter fun d => inside.contains (depId d)
  let body := attachAll lex vWord hostOf hostWords (!contentKids.isEmpty) inner deps core.ctxQ
  let quants := core.quants.map fun q =>
    if q.kind == "no" then { q with kind := "all" }
    else match exception with
      | some (x, t) =>
        if q.var != x then q else
          { q with restr := fun c v =>
              let d := q.restr c v
              { d with form := Form.mkAnd d.form (.neg (.eq v t))
                       rules := "R-PARTITIVE-EXCEPTION" :: d.rules } }
      | none => q
  -- A restriction referring to another quantified argument must stand
  -- inside that argument's scope. Preserve the usual order when independent.
  let quants := if quants.length < 2 then quants else
    let deps := quants.map fun q =>
      let d := q.restr core.ctxQ (.var q.var)
      (q.var, (d.form :: d.background).flatMap fun f => f.freeVars [q.var])
    let rec order : Nat → List QBind → List QBind
      | 0, qs => qs
      | fuel + 1, qs =>
        let ready := qs.find? fun q =>
          let ids := (deps.lookup q.var).getD []
          !(qs.any fun other => ids.contains other.var)
        match ready with
        | none => qs
        | some q => q :: order fuel (qs.filter fun k => k.var != q.var)
    order quants.length quants
  let q0 := applyQuants core.ctxQ body false quants
  let q0 := if noQuant then q0.rule "R-QUANT-NONE" else q0
  let q1 :=
    if wide then { q0 with form := mkNeg q0.form, rules := "R-NEG-OVER-ALL" :: q0.rules } else q0
  let q2 := if neg then { q1 with rules := negRules ++ q1.rules } else q1
  let scopeChoices : List Choice := if !scopeOpen then [] else
    [{ kind := "scope", anchor := anchor
       options := [("universal_negation", "R-ALL-OVER-NEG"), ("negated_universal", "R-NEG-OVER-ALL")]
       taken := if wide then "negated_universal" else "universal_negation" }]
  let stmt : Res := { q2 with choices := dedupChoices (scopeChoices ++ core.choices ++ q2.choices)
                              rules := if scopeOpen && !wide then "R-ALL-OVER-NEG" :: q2.rules else q2.rules }
  let asked : Res :=
    if !isQuestion then stmt
    else
      match whKid with
      | some k =>
        let want := (ctx.picked "question" anchor).getD "open"
        let taken := if want == "none" then "none" else "open"
        let ch : Choice :=
          { kind := "question", anchor := anchor
            options := [("open", "R-QUESTION-WH"), ("none", "R-QUESTION-RHETORICAL-NONE")]
            taken := taken }
        -- "which of the two": what the question word ranges over
        let x := Term.var k.headId
        let dom : Res := match k.restr with
          | some rf =>
            if k.quant == "" && !k.described then
              rf { core.ctxQ with bind := (k.headId, x) :: core.ctxQ.bind } x
            else {}
          | none => {}
        let stmt := ((kids.filter fun n => n.wh && !n.clause && n.headId != k.headId).foldr
          (fun n r => { r with form := .ask n.headId r.form, rules := "R-QUESTION-WH" :: r.rules }) stmt)
        if taken == "none" then
          { stmt with form := .neg (.ex k.headId dom.form stmt.form)
                      rules := "R-QUESTION-RHETORICAL-NONE" :: (dom.rules ++ stmt.rules)
                      choices := ch :: stmt.choices }
        else
          { stmt with form := .ask k.headId (Form.mkAnd dom.form stmt.form)
                      rules := "R-QUESTION-WH" :: (dom.rules ++ stmt.rules)
                      choices := ch :: stmt.choices }
      | none =>
        if expects == "" then
          { stmt with form := .ask "" stmt.form, rules := "R-QUESTION" :: stmt.rules }
        else
          let want := (ctx.picked "question" anchor).getD expects
          let taken := if want == "open" then "open" else expects
          let rule := if expects == "yes" then "R-QUESTION-EXPECTS-YES" else "R-QUESTION-EXPECTS-NO"
          let ch : Choice :=
            { kind := "question", anchor := anchor
              options := [(expects, rule), ("open", "R-QUESTION")], taken := taken }
          if taken == "open" then
            { stmt with form := .ask "" stmt.form, rules := "R-QUESTION" :: stmt.rules
                        choices := ch :: stmt.choices }
          else
            { stmt with form := if expects == "yes" then stmt.form else mkNeg stmt.form
                        rules := rule :: stmt.rules, choices := ch :: stmt.choices }
  asked

/-- The linking word that opens a clause and is not the link of a clause
standing loose inside it: "if you are willing". -/
def leadLink (lex : Lex) (kids : List Node) : String :=
  let linkOf (k : Node) : String :=
    match k.word with
    | some w => if isLinkWord lex w then w.lemma else ""
    | none => ""
  match kids with
  | k0 :: k1 :: _ => if k1.clause && k1.role == "" then "" else linkOf k0
  | [k0] => linkOf k0
  | [] => ""

/-- Clauses that stand loose inside a clause, with the words that link them. -/
def looseKidsOf (lex : Lex) (kids : List Node) : List Node :=
  let ks := if leadLink lex kids == "" then kids else kids.drop 1
  ks.filter fun k =>
    (k.clause && k.role == "") ||
      (match k.word with
       | some w => isLinkWord lex w
       | none => false)

/-- Reading of a clause with its dependent clauses attached. A clause marked
as leaving its predicate out takes the predicate of the clause before it. -/
def simplePredicationSem (lex : Lex) (kids : List Node) (endsQ elided : Bool) : Ctx → Res :=
  let vWord := verbOfKids kids
  let hostOf : Ctx → Option Host :=
    if elided then fun _ => none else fun c => some (coreOf lex kids c).host
  let hostWords := (kids.filter fun k => !k.clause).flatMap Node.words
  let advKids := kids.filter (isAdvKid lex)
  let hasContent := kids.any (isContentKid lex)
  let loose := seqMembers lex (looseKidsOf lex kids) {}
  fun ctx =>
    let insideIds : List String :=
      if elided then []
      else
        let core := coreOf lex kids ctx
        (advKids.filter fun d => !isExceptiveDep lex d && depInside core d).map depId
    let outer := advKids.filter fun d => !insideIds.contains (depId d)
    let stmt : Ctx → Res :=
      if elided then gappedSem lex kids else statementSem lex kids endsQ insideIds
    let withDeps := (attachAll lex vWord hostOf hostWords hasContent stmt outer ctx).absorbTop
    if loose.isEmpty then withDeps
    else
      Res.join Form.mkAnd withDeps
        (seqSem lex loose hostOf { ctx with asked := ctx.asked || endsQ, zero := none })

/-- Rebuild the predication with one argument at a time. This keeps the
negative inside the original modal or question and out of the correction. -/
def predicationSem (lex : Lex) (kids : List Node) (endsQ elided : Bool) : Ctx → Res :=
  match kids.find? (fun k => !k.correction.isEmpty) with
  | none => simplePredicationSem lex kids endsQ elided
  | some target => fun c =>
    let limbs := target.correction.zipIdx.map fun (key,i) =>
      let parts := kids.map fun k =>
        if k.headId != target.headId then k else
          { k with key := key, negs := if i+1 == target.correction.length then [] else ["οὐ"] }
      simplePredicationSem lex parts endsQ elided c
    let result := limbs.foldl (Res.join Form.mkAnd) {}
    { result with choices := dedupChoices result.choices, rules := "R-CONTRAST-LIMBS" :: result.rules }

/-! ## Building nodes -/

def groupBase (r : RawNode) (kids : List Node) : Node :=
  { raw := r
    words := kids.flatMap fun k => k.words
    table := kids.flatMap fun k => k.table
    skip := kids.flatMap fun k => k.skip
    drops := kids.flatMap fun k => k.drops
    notes := kids.flatMap fun k => k.notes }

/-- How a word shows up inside an entity key: a pronoun by what it points to. -/
def wordKey (lex : Lex) (w : Word) : List String :=
  let refs := w.pointers "referent" ++ w.pointers "participantref"
  if (w.cls == "pron" || w.cls == "det") && !refs.isEmpty then
    List.intercalate ["+"] (refs.map fun r => ["@" ++ r])
  else if refs.isEmpty && lex.indefiniteNames.contains w.lemma &&
      (w.typ == "substantive" || w.role != "") then
    -- "one", "another": each use names its own individual
    [w.lemma ++ "#" ++ w.id]
  else [w.lemma]

def wordNode (lex : Lex) (r : RawNode) : Node :=
  let w := decodeWord lex.lang r
  -- an article with a role of its own stands for a noun: "and they said"
  let articlePronoun := w.cls == "det" && w.role != ""
  -- a participle with no clause around it stands as a noun: "one striking"
  let bareParticiple := w.isParticiple && w.role == ""
  -- "blessed is the man": a cry that the source gives as the predicate
  let cryPredicate := w.cls == "ij" && w.role == "p"
  let nominal := w.cls == "noun" || w.cls == "pron" || w.cls == "adj" || w.cls == "num" ||
    articlePronoun || bareParticiple || cryPredicate ||
    (lex.lang == .hebrew && w.role == "p" && w.isParticiple) ||
    (w.cls == "adv" && w.role == "p" && !lex.isNeg w.lemma)
  let refs := w.pointers "referent" ++ w.pointers "participantref"
  let quant :=
    if lex.quantAll.contains w.lemma then "all"
    else if lex.quantNo.contains w.lemma then "no"
    else if lex.quantSome.contains w.lemma && w.typ == "indefinite" then "some"
    else ""
  let wh := (w.typ == "interrogative" && !lex.questionParticles.contains w.lemma) ||
    lex.whWords.contains w.lemma
  let particle := w.cls != "conj" && w.cls != "cj" && !nominal && !w.isVerb
  let empty := particle && lex.emptyParticles.contains w.lemma
  let focus := particle && w.role != "p" && lex.focusAdverbs.contains w.lemma
  -- "dying he shall die": the infinitive absolute beside a verb stresses it
  let stress := w.role == "adv" &&
    (match w.verb with
     | some v => v.form == .hInfAbsolute
     | none => false)
  { raw := r, word := some w, words := [w]
    table := if nominal then [(w.id, wordKey lex w, refs)] else []
    nominal := nominal, headId := w.id, key := wordKey lex w, quant := quant, wh := wh
    plural := w.number == some .plural
    described := bareParticiple
    restr := if bareParticiple then
        some fun ctx t => { form := .atom (wordAtom ctx w (some t)), rules := ["R-PARTICIPLE-NOUN"] }
      else none
    inert := empty || focus || stress
    notes := if empty then ["R-PARTICLE-NO-CONTENT"] else if focus then ["R-FOCUS-ADVERB"]
             else if stress then ["R-INFINITIVE-ABSOLUTE"] else []
    verb := if w.isVerb then some w else none }

/-- Phrase rules whose head is the last nominal member. -/
def headLastRules : List String :=
  ["DetNP", "DetAdj", "DetNump", "DetAdjp", "ofNPNP", "AdjpNp", "AdvpNp", "QuanNP", "NumpNP",
   "Demo-NP", "All-NP", "OmpNP", "PrepNp", "AdvpAdjp", "cjpNp"]

def hasSubstr (s part : String) : Bool := (s.splitOn part).length > 1

/-- Word classes a phrase holds besides its nominal members. -/
def phraseFunctionWords : List String := ["det", "art", "prep", "om", "conj", "cj", "x", "rel"]

/-- The words of a clause that go into the name of what it describes. A
preposition and a negative stay in the name: "those under the law" and "those
without law" are different people, and so are "the one believing" and "the
one not believing". -/
def contentKey (lex : Lex) (ws : List Word) : List String :=
  (ws.filter fun w =>
    lex.isNeg w.lemma ||
      !(["det", "art", "conj", "cj", "ptcl", "om", "x", "rel", "ij"].contains w.cls)).flatMap
    (wordKey lex)

/-- The name of a phrase with its own preposition in front. A preposition is
never dropped: it labels the place its phrase fills in a clause, or it stays
in the name. -/
def keyWithPrep (k : Node) : List String := if k.prep != "" then k.prep :: k.key else k.key

/-- Some word of the clause points to the id. -/
def pointsTo (c : Node) (id : String) : Bool :=
  c.words.any fun w => (pointersOf w).contains id

/-- A phrase: its head, what restricts it, and whether it is quantified. -/
def phraseNode (lex : Lex) (r : RawNode) (kids0 : List Node) : Node :=
  -- a participle used as an adjective stands in the phrase like one
  let kids := kids0.map fun k =>
    match k.word with
    | some w => if w.isParticiple && !k.nominal then { k with nominal := true } else k
    | none => k
  let base := groupBase r kids
  let noms := kids.filter fun k => k.nominal
  let relClauses := kids.filter fun k => k.clause && !k.nominal
  let isNegWord (k : Node) : Bool :=
    match k.word with
    | some w => lex.isNeg w.lemma && !k.nominal
    | none => false
  let negs := (kids.filter fun k => !k.clause).flatMap fun k =>
    if isNegWord k then [k.lemma] else k.negs
  let adverbs := kids.filter fun k =>
    !k.nominal && !k.clause && !k.inert && !isNegWord k && k.isWordOf ["adv"]
  let strays := kids.filter fun k =>
    !k.nominal && !k.clause && !k.inert && !isNegWord k && !isNegGroup k &&
      !(k.isWordOf ("adv" :: phraseFunctionWords))
  let skip := base.skip ++ strays.flatMap fun k => k.wordIds
  let base := { base with drops := base.drops ++ dropsOf "phrase" r strays }
  -- an article that stands in front of the phrase
  let article := kids.find? fun k => k.isWordOf ["det", "art"] && k.role == ""
  match noms with
  | [] =>
    match adverbs.head? with
    | some a =>
      -- "the morrow", "from there": an adverb standing where a noun stands
      let key := adverbs.map fun k => k.lemma
      { base with nominal := true, headId := a.headId, key := key, skip := skip, negs := negs
                  wh := adverbs.any fun k => k.wh
                  -- "afterwards, when ...": the clause says when or how
                  asides := relClauses.map fun c => fun ctx =>
                    (c.sem { ctx with host := none, under := "rel", asked := true
                                      zero := none }).rule "R-RELATIVE-CLAUSE"
                  table := (a.headId, key, []) :: base.table }
    | none =>
      { base with skip := skip, negs := negs
                  inert := kids.any (fun k => k.inert) &&
                    kids.all fun k => k.inert || k.isWordOf phraseFunctionWords }
  | first :: _ =>
    let ruleName := r.get "rule"
    let coordinated := noms.length ≥ 2 &&
      (kids.any (fun k => k.linker != "") || kids.any (fun k => k.isWordOf ["conj", "cj"]))
    if coordinated then
      let members := noms.flatMap fun k => if k.members.isEmpty then [k.headId] else k.members
      -- "the things in heaven and on earth": an article in front of
      -- prepositional phrases names what they describe
      let named := article.isSome && noms.all fun k => k.prep != ""
      -- one preposition shared by all members labels the whole phrase; any
      -- other preposition stays in the name of its member
      let shared := !named && noms.all fun k => k.prep == first.prep
      let ls := base.words.map Word.lemma
      let contrast := lex.lang == .greek && ["notNPbutNP","notPPbutPP","notADVbutADV"].contains ruleName &&
        (ls.head?).any (fun a => ["οὐ","μή"].contains a) && ls.contains "ἀλλά" &&
        noms.length == 2
      -- Restrictive focus also agrees with the first nominal. In that
      -- construction require the second limb to carry additive καί.
      let additive := contrast && first.words.any (fun w => w.lemma == "μόνος" &&
        (w.raw.get "morph" == "ADV" || (w.cls == "adj" &&
          (noms.getLast?.getD first).words.head?.any (·.lemma == "καί"))))
      let limb (k : Node) :=
        let name := if shared then k.key else keyWithPrep k
        -- Contrasting descriptions can share a head. Preserve the modifiers.
        if contrast && !additive && noms.all (·.key == first.key) then contentKey lex k.words
        else name
      let correction := if contrast && !additive && r.get "role" != "" then
          (if first.words.any (fun w => ["οὐδέ","μηδέ"].contains w.lemma) then
             (limb first).splitOn "+"
           else [limb first]) ++ [limb (noms.getLast?.getD first)]
        else []
      let base := if additive then { base with notes := "R-ADDITIVE-FOCUS" :: base.notes } else base
      { base with nominal := true, headId := first.headId
                  prep := if shared then first.prep else ""
                  key := (match article with
                          | some a => if named then [a.lemma] else []
                          | none => []) ++
                    List.intercalate ["+"] (noms.map fun k =>
                      if additive then (limb k).filter (· != "μόνος") else limb k)
                  members := members, skip := skip, correction := correction
                  negs := if additive || !correction.isEmpty then [] else negs
                  asides := noms.flatMap fun k => k.asides ++ k.mods
                  plural := true, wh := kids.any fun k => k.wh }
    else
      let appositive (k : Node) : Bool :=
        k.raw.get "junction" == "apposition" ||
          (hasSubstr ruleName "Appos" && k.headId != first.headId)
      let apps := noms.filter appositive
      let plain := noms.filter fun k => !appositive k
      let bare := plain.filter fun k => k.prep == ""
      let pool := if bare.isEmpty then plain else bare
      let head :=
        if headLastRules.contains ruleName then pool.getLast?.getD first else pool.head?.getD first
      let quantKid := kids.find? fun k => k.quant != "" && (k.word.isSome || k.headId == head.headId)
      let quant0 := match quantKid with
        | some k => k.quant
        | none => ""
      -- "all his glory", "all the congregation of Israel": "all" with one
      -- thing that has an owner means the whole of it, not every such thing
      let owned := head.words.any fun w =>
        w.id != head.headId &&
          ((w.cls == "pron" && (w.typ == "pronominal" || w.gcase == some .genitive)) ||
            w.typ == "proper")
      let whole := quant0 == "all" && !head.plural && head.members.isEmpty && !head.described &&
        head.restr.isNone && relClauses.isEmpty && owned &&
        (match quantKid with
         | some k => k.word.isSome
         | none => false)
      let wholeWord : List String := match quantKid with
        | some k => if whole then [k.lemma] else []
        | none => []
      let quant := if whole then "" else quant0
      let others := plain.filter fun k => k.headId != head.headId && !(k.quant != "" && k.word.isSome)
      -- a description that agrees with the head is said of the head ("plants
      -- yielding seed"); one in the genitive only names it ("the word of the sower")
      let headWord := head.words.find? fun w => w.id == head.headId
      let agrees (k : Node) : Bool :=
        match headWord, k.words.head? with
        | some h, some w =>
          h.gcase.isSome && h.gcase == w.gcase && h.number == w.number &&
            h.raw.get "gender" == w.raw.get "gender"
        | _, _ => false
      let attributive (k : Node) : Bool :=
        k.described && k.restr.isSome && k.prep == "" && ruleName != "NPofNP" && ruleName != "ofNPNP" &&
          (k.raw.get "class" == "adjp" || ruleName == "NpAdjp" || ruleName == "AdjpNp" || agrees k)
      -- "him alone": the adjective shuts out everything else
      let onlyKid := others.find? fun k =>
        k.word.isSome && lex.onlyWords.contains k.lemma && ruleName == "NpAdjp" && quant == ""
      let naming := others.filter fun k =>
        !attributive k && !(match onlyKid with
                            | some o => o.headId == k.headId
                            | none => false)
      -- "those of faith", "what is contrary to nature": an article in front
      -- of a prepositional phrase makes a description of it
      -- "the things of Caesar": an article in another case than the genitive
      -- it stands before
      let articleGenitive : Bool :=
        match article, headWord with
        | some a, some h =>
          (match a.word with
           | some aw => h.gcase == some .genitive && aw.gcase.isSome && aw.gcase != some .genitive
           | none => false)
        | _, _ => false
      let articular : Option Node :=
        match article with
        | some a =>
          if plain.length == 1 && head.quant == "" && !head.described &&
              ((bare.isEmpty && head.prep != "") || (head.prep == "" && articleGenitive)) then some a
          else none
        | none => none
      -- the preposition labels the phrase when the phrase is nothing but its
      -- one prepositional member; otherwise it stays in the name
      let passPrep := plain.length == 1 && articular.isNone
      let key := (wholeWord ++
          (match articular with
           | some a => [a.lemma]
           | none => []) ++
          (if passPrep then head.key else keyWithPrep head) ++
          naming.flatMap keyWithPrep ++ adverbs.map fun k => k.lemma).filter
        fun tok => tok != "@" ++ head.headId
      -- relative clauses, said of the head
      let relMods : List (Ctx → Res) := relClauses.map fun c => fun ctx =>
        (c.sem { ctx with host := none, under := "rel", asked := true
                          zero := if pointsTo c head.headId then none
                                  else some (ctx.termOfId head.headId) }).rule "R-RELATIVE-CLAUSE"
      -- descriptions beside the head, said of the head: "plants yielding seed"
      let descMods : List (Ctx → Res) :=
        (others.filter attributive).filterMap fun k =>
          k.restr.map fun rf => fun ctx =>
            (rf ctx (ctx.termOfId head.headId)).rule "R-ATTRIBUTIVE"
      let newMods := relMods ++ descMods
      let appAsides : List (Ctx → Res) := apps.map fun a => fun ctx =>
        if a.described && a.prep == "" then
          -- "the LORD God, walking in the garden"
          match a.restr with
          | some rf => (rf ctx (ctx.termOfId head.headId)).rule "R-ATTRIBUTIVE"
          | none => {}
        else if a.prep == "" then
          { form := .eq (ctx.termOfId head.headId) (.ent (ctx.resolve a.key))
            rules := ["R-APPOSITION"] }
        else
          { form := .atom { pred := a.prep
                            args := [{ role := "s", term := ctx.termOfId head.headId },
                                     { role := "o", term := .ent (ctx.resolve a.key) }]
                            time := .timeless }
            rules := ["R-APPOSITION-PHRASE"] }
      let under (ctx : Ctx) (t : Term) : Ctx := { ctx with bind := (head.headId, t) :: ctx.bind }
      let addMods (ms : List (Ctx → Res)) (c : Ctx) (start : Res) : Res :=
        ms.foldl (fun acc m => Res.join Form.mkAnd acc (m c)) start
      -- what a quantifier ranges over when the head brings no restriction of its own
      let appRestr : List (Ctx → Res) := apps.map fun a => fun ctx =>
        match a.described, a.restr with
        | true, some rf => (rf ctx (ctx.termOfId head.headId)).rule "R-ATTRIBUTIVE"
        | _, _ =>
          { form := .atom
              { pred := a.key.headD ""
                args := { role := "is", term := ctx.termOfId head.headId } ::
                  (if a.key.length ≤ 1 then []
                   else [({ role := "of", term := .ent (ctx.resolve (a.key.drop 1)) } : Arg)])
                time := .timeless }
            rules := ["R-APPOSITION-PROPERTY"] }
      -- "some among you", "which of the two": the other members say which
      -- ones are meant
      let domainRes (ctx : Ctx) (t : Term) : Res :=
        { form := Form.conj (others.map fun m =>
            Form.atom { pred := if m.prep == "" then "of" else m.prep
                        args := [{ role := "s", term := t },
                                 { role := "o", term := .ent (ctx.resolve m.key) }]
                        time := .timeless })
          rules := ["R-QUANT-DOMAIN"] }
      let ownRestr (ctx : Ctx) (t : Term) : Res :=
        if head.quant == "" && !head.members.isEmpty then
          -- "every city or house": anything that is one of them
          { form := Form.disj (head.members.map fun mid =>
              Form.atom { pred := ((ctx.keyOf mid).getD []).headD ""
                          args := [{ role := "is", term := t }], time := .timeless })
            rules := ["R-NOUN-PROPERTY", "R-QUANT-OVER-COORD"] }
        else if head.quant == "" then
          { form := .atom
              { pred := head.key.headD ""
                args := { role := "is", term := t } ::
                  -- "every tribe of Israel": the rest of the name says of what
                  (if head.key.length ≤ 1 then []
                   else [({ role := "of", term := .ent (ctx.resolve (head.key.drop 1)) } : Arg)]) ++
                  naming.map
                    (fun m => ({ role := if m.prep != "" then m.prep else "of"
                                 term := .ent (ctx.resolve m.key) } : Arg))
                time := .timeless }
            rules := ["R-NOUN-PROPERTY"] }
        else if others.isEmpty then {}
        else domainRes ctx t
      let restr : Option (Ctx → Term → Res) :=
        if quant != "" then
          some fun ctx t =>
            let c := under ctx t
            let start := match head.restr with
              | some f => f c t
              | none => addMods head.mods c (ownRestr c t)
            addMods (newMods ++ appRestr) c start
        else if head.wh && !others.isEmpty then some domainRes
        else if r.get "rule" == "NPofNP" && r.get "role" == "p" && !others.isEmpty &&
            others.all (fun m => m.quant == "" && !m.clause) &&
            head.word.any (fun w => w.isParticiple && w.raw.get "state" == "construct" &&
              !(w.pointers "A0").isEmpty && (w.pointers "A1").isEmpty &&
              w.verb.any (fun v => v.voice == .active)) then
          head.word.map fun w ctx t =>
            let a := wordAtom ctx w (if t == .ent ["_"] then none else some t)
            let objs : List Arg := others.map fun m => { role := "A1", term := .ent (ctx.resolve m.key) }
            { form := .atom { a with args := a.args ++ objs }, rules := ["R-PARTICIPLE-OBJECT"] }
        else
          match head.restr with
          | some f =>
            if newMods.isEmpty then some f
            else some fun ctx t =>
              let c := under ctx t
              addMods newMods c (f c t)
          | none => none
      let refs := match base.table.find? (fun e => e.1 == head.headId) with
        | some e => e.2.2
        | none => []
      match articular with
      | some a =>
        { base with nominal := true, described := true, headId := a.headId, key := key
                    plural := a.plural, generic := a.plural, skip := skip, negs := negs
                    asides := head.asides ++ head.mods
                    table := (a.headId, key, []) :: base.table
                    restr := some fun ctx t =>
                      { form := .atom
                          { pred := lex.copula
                            args := [{ role := "s", term := t },
                                     { role := if head.prep == "" then "of" else head.prep
                                       term := if head.members.isEmpty then ctx.termOfId head.headId
                                               else .ent (ctx.resolve head.key) }]
                            time := .present }
                        rules := ["R-ARTICLE-PHRASE"] } }
      | none =>
      { base with nominal := true, headId := head.headId, key := key, quant := quant
                  restr := restr, members := head.members, skip := skip, negs := negs
                  described := head.described && quant == ""
                  generic := head.generic
                  plural := head.plural, wh := kids.any fun k => k.wh
                  mods := if quant != "" || head.restr.isSome then [] else head.mods ++ newMods
                  asides := head.asides ++
                    ((noms.filter fun k => k.headId != head.headId).flatMap fun k =>
                      k.asides ++ k.mods) ++ (if quant != "" then [] else appAsides)
                  verb := if noms.length == 1 then head.verb else none
                  prep := if passPrep then head.prep else ""
                  onlyId := match onlyKid with
                    | some o => o.headId
                    | none => head.onlyId
                  table := if head.members.isEmpty then (head.headId, key, refs) :: base.table
                           else base.table }

/-- A verb written as several words: "is" with a participle, a verb with an
ending the source splits off, or verbs joined by "and" that share their
arguments. -/
def vpNode (r : RawNode) (kids : List Node) : Node :=
  let base := groupBase r kids
  let verbs := kids.filterMap fun k => k.verb
  let linked := kids.filter fun k => k.linker != "" && k.verb.isSome
  let co : List (String × Word) := linked.filterMap fun k => k.verb.map fun v => (k.linker, v)
  let merged : Option Word :=
    if !linked.isEmpty then verbs.head?
    else
      match verbs.find? (fun w => w.isParticiple), verbs.find? (fun w => w.isFinite) with
      | some p, some f =>
        match p.verb, f.verb with
        | some pv, some fv =>
          let form :=
            if pv.form == .gPerfect then
              (if fv.form == .gImperfect then VForm.gPluperfect
               else if fv.form == .gFuture then VForm.gFuture else VForm.gPerfect)
            else fv.form
          some { p with verb := some { pv with form := form, mood := fv.mood }
                        person := f.person, number := f.number }
        | _, _ => some p
      | _, _ => verbs.head?
  { base with verb := merged, coVerbs := co ++ kids.flatMap fun k => k.coVerbs }

/-- A conjunction written as several words. -/
def cjpNode (r : RawNode) (kids : List Node) : Node :=
  let base := groupBase r kids
  match base.words.head? with
  | some w =>
    { base with word := some { w with lemma := " ".intercalate (base.words.map fun x => x.lemma)
                                      role := r.get "role", cls := "cj" } }
  | none => base

/-- A group of adverbs: its negatives apart, the rest kept as one adverb. -/
def advpNode (lex : Lex) (r : RawNode) (kids : List Node) : Node :=
  let base := groupBase r kids
  if kids.any (fun k => k.word.isNone || k.nominal) then phraseNode lex r kids
  else
    let isNegK (k : Node) : Bool := lex.isNeg k.lemma
    let negs := (kids.filter isNegK).map fun k => k.lemma
    let others := kids.filter fun k => !isNegK k && !k.inert
    match others.head? with
    | some k =>
      match k.word with
      | some w =>
        { base with negs := negs, headId := w.id, wh := others.any fun x => x.wh
                    word := some { w with role := r.get "role"
                                          lemma := " ".intercalate (others.map fun x => x.lemma) } }
      | none => { base with negs := negs }
    | none => { base with negs := negs, inert := negs.isEmpty }

/-- A name written as several words. -/
def compoundNode (lex : Lex) (r : RawNode) (kids : List Node) : Node :=
  let base := groupBase r kids
  match kids.find? (fun k => k.nominal) with
  | some first =>
    { base with nominal := true, headId := first.headId, key := first.key
                table := (first.headId, first.key, []) :: base.table }
  | none => phraseNode lex r kids

def prepNode (lex : Lex) (r : RawNode) (kids : List Node) : Node :=
  let base := groupBase r kids
  -- a preposition, or prepositions written together: "from upon"
  let isPrep (k : Node) : Bool :=
    k.isWordOf ["prep"] ||
      (k.word.isNone && !k.nominal && !k.clause && !k.words.isEmpty &&
        k.words.all fun w => w.cls == "prep")
  let prep := " ".intercalate ((kids.filter isPrep).flatMap fun k => k.words.map fun w => w.lemma)
  let clauses := kids.filter fun k => k.clause && !k.nominal
  if prep == "בְּ" && kids.any (fun k => k.dayEvent.isSome) then
    let event := (kids.filterMap Node.dayEvent).headD (fun _ => {})
    { base with clause := true, sub := prep, temporalFrame := true
                verb := base.words.find? Word.isInfinitive, sem := event }
  else if clauses.length > 1 && clauses.all (fun k =>
      k.sub != "" && k.sub == (clauses.headD default).sub && k.verb.any Word.isInfinitive) &&
      kids.any (fun k => k.isWordOf ["conj", "cj"]) then
    let join := if kids.any (fun k => lex.orLinks.contains k.lemma) then Form.or else Form.mkAnd
    let first := clauses.headD default
    { base with clause := true, sub := first.sub, verb := first.verb
                sem := fun c => ((clauses.drop 1).foldl
                  (fun a k => Res.join join a (k.sem c).sealed) (first.sem c).sealed).rule
                    "R-COORD-INFINITIVES" }
  else
  match kids.find? (fun k => k.clause && !k.nominal) with
  | some c =>
    let quotative := c.words.length == 1 &&
      (match c.verb with
       | some w => lex.quotative.contains w.lemma && w.isInfinitive
       | none => false)
    if quotative then
      -- "saying": marks that a quotation follows, and adds nothing
      { base with inert := true, quotative := true, notes := "R-QUOTATIVE" :: base.notes }
    else
    { c with raw := { r with attrs := r.attrs ++ c.raw.attrs }
             sub := if c.sub == "" then prep else prep ++ " " ++ c.sub
             words := base.words, table := base.table, skip := base.skip, drops := base.drops
             notes := base.notes }
  | none =>
    let p := phraseNode lex r (kids.filter fun k => !isPrep k)
    if prep != "" && p.prep != "" then
      -- a preposition under another one stays in the name
      let key := p.prep :: p.key
      let refs := match p.table.find? (fun e => e.1 == p.headId) with
        | some e => e.2.2
        | none => []
      { p with prep := prep, key := key, words := base.words
               table := if p.members.isEmpty then (p.headId, key, refs) :: p.table else p.table }
    else { p with prep := if prep == "" then p.prep else prep, words := base.words }

/-- Tree rules that mark a clause as dependent on another. -/
def subRules : List String := ["sub-CL", "that-VP", "cjpCLx", "relCL", "PrepCL"]

/-- A clause that names parts and has no predicate word: "and a boy for my
bruise". The predicate of the clause before it is understood. -/
def gapNode (lex : Lex) (r : RawNode) (kids0 : List Node) : Node :=
  let base := groupBase r kids0
  let kids := markOutside lex base.words kids0
  let parts := gapParts kids
  let used (k : Node) : Bool :=
    k.inert || k.voc || isExclaim k || (k.nominal && !k.clause && k.role != "") ||
      isNegWordNode lex k || isNegGroup k || isAdverbArg lex k ||
      (match k.word with
       | some w => isLinkWord lex w
       | none => false)
  let unused := kids.filter fun k => !used k
  -- "as one of these": the word that introduces the fragment
  let lead := leadLink lex kids
  let sub :=
    if lead != "" &&
        (r.get "role" != "" || subRules.contains (r.get "rule") ||
          (lex.relation lead == .none && (lex.link lead).isSome)) then lead
    else ""
  { base with clause := true, elided := true, negs := negWordsOf lex kids
              remnants := remnantsOf kids, sub := sub
              headId := match parts.head? with
                | some k => k.headId
                | none => ""
              skip := base.skip ++ unused.flatMap fun k => k.wordIds
              drops := base.drops ++ dropsOf "fragment" r unused
              asides := parts.flatMap fun k => k.asides ++ k.mods
              question := endsWithQuestion base.words
              sem := wrapOutside (kids.filter fun k => k.voc) (gappedSem lex kids) }

/-- A bare phrase that is what someone said: "They said: The first." It takes
its predicate from the sentence it answers. Where nothing lends one, the
phrase alone is what was said: a call to someone, or "(it is) X". -/
def saidFragment (lex : Lex) (k : Node) : Node :=
  let g := gapNode lex { k.raw with attrs := [("role", "o")] } [k]
  let called := k.voc || k.words.any fun w => w.id == k.headId && w.gcase == some .vocative
  -- what is said is no part of the saying clause's own frame, so it is not a
  -- phrase set in front of that clause either
  { g with notes := "R-SAID-FRAGMENT" :: g.notes, nominal := false
           sem := fun ctx =>
             let x := g.sem ctx
             if called then
               (addressRes k ctx).asides ((k.asides ++ k.mods).map fun f => f ctx)
             else if x.rules.contains "R-ELIDED-NO-HOST" || x.form == .tt then
               let out := nominalArg ctx ctx "of" k
               let body : Res :=
                 { form := mentionForm out.arg.term, rules := ["R-BARE-PHRASE"], choices := out.choices }
               (applyQuants ctx body false out.q.toList).asides (out.asides.map fun f => f ctx)
             else x }

/-- A clause with a predicate of its own. -/
def predNode (lex : Lex) (r : RawNode) (kids000 : List Node) : Node :=
  -- The adverbial pair denies exclusivity even if the positive continuation
  -- attaches higher in the tree. Preserve independent negatives in the clause.
  let kids000 := if lex.lang == .greek then (kids000.zipIdx.map fun (k,i) =>
      if (k.lemma == "οὐ" && kids000[i+1]?.any (fun m => m.lemma == "μόνος" &&
            m.word.any (fun w => w.raw.get "morph" == "ADV"))) ||
         (i > 0 && k.lemma == "μόνος" && k.word.any (fun w => w.raw.get "morph" == "ADV") &&
            kids000[i-1]?.any (·.lemma == "οὐ")) then
        { k with word := none, nominal := false, inert := true, notes := ["R-ADDITIVE-FOCUS"] }
      else k)
    else kids000
  -- A predicative clause supplies the content of a copula, including
  -- quoted sayings and the Hebrew infinitival specification "time to ...".
  -- Keep the specification embedded. The action need not have occurred.
  let kids000 := kids000.map fun k =>
    if k.role == "p" && k.clause && !k.nominal &&
        (k.sub == "" || (k.sub == "לְ" && k.verb.any Word.isInfinitive)) then
      { k with raw := { k.raw with attrs := ("role","o") :: k.raw.attrs.filter (fun a => a.1 != "role") }
               sub := "", notes := "R-PREDICATIVE-CLAUSE" :: k.notes }
    else k
  let vWord := verbOfKids kids000
  -- the verbs that quote: "say", "answer"
  let quoting := match vWord with
    | some w => lex.quoteVerbs.contains w.lemma
    | none => false
  let active := match vWord with
    | some w => (match w.verb with
      | some v => v.voice == .active
      | none => false)
    | none => false
  let partic := match vWord with
    | some w => w.isParticiple
    | none => false
  let vDepth := match vWord with
    | some w => if quoting then w.qdepth else 0
    | none => 0
  let hasContent0 := kids000.any (isContentKid lex)
  -- "Then he said to them: Therefore render ...": a clause that the
  -- quotation data puts deeper than its verb of saying is what is said, even
  -- where the tree hangs it on the verb as a circumstance
  let saidClause (k : Node) : Bool :=
    quoting && vDepth != 0 && !hasContent0 && k.clause && !k.nominal && k.role == "adv" &&
      (k.sub == "" || lex.relation k.sub != .none) && k.level > vDepth
  let kids00 := kids000.map fun k =>
    if saidClause k then
      { k with raw := { k.raw with attrs := ("role", "o") :: k.raw.attrs.filter fun a => a.1 != "role" }
               sub := "", linker := if k.sub != "" then k.sub else k.linker
               notes := "R-SAID-BY-DATA" :: k.notes }
    else k
  -- "They said: The first.": a phrase that the quotation data puts deeper
  -- than its verb of saying is what is said, not one of the verb's places.
  -- A verb of saying has no place for a predicate noun either, so "They
  -- said: Caesar's" is a saying whatever the data shows. A passive ("who is
  -- called Christ") names and does not quote.
  let isSaid (k : Node) : Bool :=
    quoting && k.nominal && !k.clause &&
      (if k.role == "p" then active && !partic
       else ["s", "o"].contains k.role && (active || !partic) && vDepth != 0 &&
         qdepthOf k.words > vDepth)
  let fragmentSaid := kids00.any isSaid && !kids00.any (isContentKid lex)
  let kids0 := if fragmentSaid then
      kids00.map fun k => if isSaid k then saidFragment lex k else k
    else kids00
  let base := groupBase r kids0
  let base := if lex.lang == .hebrew && kids0.any (fun k =>
      k.role == "p" && k.word.any Word.isParticiple) then
      { base with notes := "R-PARTICIPIAL-PREDICATE" :: base.notes }
    else base
  -- the verb's frame points at what is said; that does not make what is said
  -- a phrase set in front and taken up again
  let kids := (markOutside lex base.words kids0).map fun k =>
    if k.notes.contains "R-SAID-FRAGMENT" then { k with resumed := false } else k
  let vWord := verbOfKids kids
  -- "They sent their disciples, saying: ... or not?": a question mark that
  -- closes words the quotation data puts deeper than this clause's verb
  -- belongs to what is quoted, not to this clause
  let endsQ : Bool := endsWithQuestion base.words &&
    !(match vWord, base.words.getLast? with
      | some v, some last => v.qdepth != 0 && last.qdepth > v.qdepth
      | _, _ => false)
  let negs := negWordsOf lex kids
  let remnants := remnantsOf kids
  let elided := r.get "predication" == "elided"
  let relWords := kids.filterMap fun k =>
    match k.word with
    | some w => if w.typ == "relative" then some w else none
    | none => none
  let ptrs := match vWord with
    | some w => (frameLabels.flatMap fun l => w.pointers l) ++ w.pointers "subjref"
    | none => []
  -- addresses, and phrases put in front of the clause as its topic
  let isTopic (k : Node) : Bool :=
    k.nominal && (!k.clause || k.described) &&
      (k.voc || k.role == "aux" || (k.role == "" && k.resumed))
  let outside := kids.filter isTopic
  let consumed (k : Node) : Bool :=
    k.role == "v" || k.role == "vc" || k.inert || isTopic k || isExclaim k ||
      (k.nominal && (argRoles.contains k.role || k.role == "adv" || k.role == "pp" || k.role == "p")) ||
      (k.wh && k.role == "p") ||
      isNegWordNode lex k || isNegGroup k || isAdverbArg lex k || isContentKid lex k ||
      (k.lemma == "בֵּלֶת" && k.role == "adv" && vWord.any Word.isInfinitive) ||
      isAdvKid lex k || (k.clause && k.role == "") ||
      (match k.word with
       | some w => isLinkWord lex w
       | none => false)
  let unused := kids.filter fun k => !consumed k
  let skip := base.skip ++ unused.flatMap fun k => k.wordIds
  let base := { base with drops := base.drops ++ dropsOf "clause" r unused }
  -- the clause as an event that other words can point to
  let eventEntry : List (String × List String × List String) := match vWord with
    | some v =>
      if v.isParticiple then
        [(v.id, (contentKey lex base.words).filter fun tok => tok != "@" ++ v.id, [])]
      else [(v.id, ["event:" ++ v.lemma], [])]
    | none => []
  let node : Node :=
    { base with clause := true, verb := vWord, negs := negs, remnants := remnants, elided := elided
                relIds := relWords.map (fun w => w.id), ptrs := ptrs, question := endsQ
                wh := kids.any (fun k => k.wh && !k.clause)
                hasContent := kids.any (isContentKid lex), skip := skip
                chainOut := if elided then id else chainStep vWord
                quotative := kids.any fun k => k.quotative
                fragmentSaid := fragmentSaid, lone := true
                -- for a sentence that answers this one: what was said or
                -- asked comes first, then the saying itself
                tailHosts := fun c =>
                  (((kids.filter (isContentKid lex)).reverse.take 1).flatMap fun k =>
                    match k.tailHosts c with
                    | [] => (k.hostOf c).toList
                    | hs => hs) ++
                  (if elided then [] else [(coreOf lex kids c).host])
                named := kids.any fun k => k.role == "o2" && k.nominal && !k.clause
                table := base.table ++ eventEntry
                asides := if elided then (gapParts kids).flatMap fun k => k.asides ++ k.mods else []
                hostOf := if elided then (fun _ => none) else fun c => some (coreOf lex kids c).host
                subjLift := fun c =>
                  match kids.find? (fun k => k.role == "s" && k.nominal && k.prep == "") with
                  | some k => (nominalArg c c "s" k).q
                  | none => none
                sem := wrapOutside outside (predicationSem lex kids endsQ elided) }
  let lead := leadLink lex kids
  let node : Node :=
    if lead == "" then node
    else if lex.relation lead != .none && !subRules.contains (r.get "rule") &&
        !["adv", "pp"].contains (r.get "role") then
      -- "therefore render ...", "for you shall ...": a connective that
      -- stands inside the clause
      { node with linker := lead }
    else if r.get "role" != "" || subRules.contains (r.get "rule") ||
        (lex.relation lead == .none && (lex.link lead).isSome) then
      { node with sub := lead, chainOut := id }
    else node
  let node : Node :=
    if opensSpeech lex true node then
      { node with tailQuote := some { hostOf := node.hostOf, level := node.level, empty := true } }
    else node
  -- a relative clause with no antecedent names whoever it describes
  match relWords.find? (fun w => (w.pointers "referent").isEmpty), vWord with
  | some rel, some v =>
    if lex.lang == .greek && !elided then
      let key := "ὅς" :: (contentKey lex (base.words.filter fun w => w.typ != "relative")).filter
        fun tok => tok != "@" ++ v.id
      { node with nominal := true, described := true, generic := true, headId := v.id
                  plural := rel.number == some .plural, key := key
                  table := (v.id, key, []) :: node.table
                  restr := some fun c t =>
                    node.sem { c with bind := (rel.id, t) :: c.bind, host := none, under := "rel"
                                      zero := none } }
    else node
  | _, _ => node

/-- "The one who ...": a clause with the article, used as a noun. With an
infinitive it stays a clause ("the being first"). -/
def detClauseNode (lex : Lex) (r : RawNode) (kids : List Node) : Option Node :=
  let base := groupBase r kids
  let rest := kids.drop 1
  let direct := rest.any fun k => k.role == "v" || k.role == "vc" || k.role == "p"
  let inner : Option Node :=
    if direct then some (predNode lex r rest) else rest.find? fun k => k.clause && !k.nominal
  -- words beside the inner clause that nothing reads
  let extra : List Node :=
    if direct then []
    else rest.filter fun k =>
      !(k.clause && !k.nominal) && !k.inert && !(k.isWordOf ("conj" :: phraseFunctionWords))
  match kids.head?, inner with
  | some det, some c =>
    let infinitive := match c.verb with
      | some v => v.isInfinitive
      | none => false
    if infinitive || (r.get "rule" == "NP-CL" && c.verb.any Word.isFinite &&
        c.words.any (fun w => w.qdepth > 1)) then
      some { c with raw := { r with attrs := r.attrs ++ c.raw.attrs }, words := base.words
                    table := base.table, notes := base.notes }
    else
      let vid := match c.verb with
        | some v => v.id
        | none => det.headId
      -- no known person behind the description: it is about whoever fits it
      let unnamed := match c.verb with
        | some v => frameLabels.any fun l => (v.pointers l).any Ctx.isZeroId
        | none => false
      let key := det.lemma :: (contentKey lex c.words).filter fun tok => tok != "@" ++ vid
      some { base with nominal := true, described := true, generic := unnamed, headId := vid
                       key := key, plural := det.plural
                       skip := c.skip ++ extra.flatMap fun k => k.wordIds
                       drops := c.drops ++ dropsOf "article-clause" r extra
                       table := (vid, key, []) :: base.table
                       restr := some fun ctx t =>
                         c.sem { ctx with zero := some t, host := none, under := "the" } }
  | _, _ => none

/-- A clause used as a noun or an adjective, with no article of its own:
"one walking", "what he made", "whoever strikes a man so that he dies". -/
def nominalizedNode (lex : Lex) (r : RawNode) (kids : List Node) : Option Node :=
  let base := groupBase r kids
  match kids.filter (fun k => !k.isWordOf ["om"]) with
  | [c] =>
    if c.nominal then
      some { c with raw := { r with attrs := r.attrs ++ c.raw.attrs }, words := base.words }
    else if !c.clause then none
    else
      match c.restr with
      | some rf =>
        -- a describing phrase with the clauses that follow it
        some { base with nominal := true, described := true, generic := true, headId := c.headId
                         key := c.key, plural := c.plural, restr := some rf
                         skip := c.skip.filter fun id => !c.leadIds.contains id
                         drops := match c.leadDrop with
                           | some d => c.drops.erase d
                           | none => c.drops
                         table := (c.headId, c.key, []) :: base.table }
      | none =>
        match c.verb with
        | some v =>
          let mode := if c.sub == "" then "the" else "rel"
          let key := (contentKey lex c.words).filter fun tok => tok != "@" ++ v.id
          some { base with nominal := true, described := true, headId := v.id, key := key
                           plural := v.number == some .plural
                           table := (v.id, key, []) :: base.table
                           restr := some fun ctx t =>
                             c.sem { ctx with zero := some t, bind := (v.id, t) :: ctx.bind
                                              host := none, under := mode, asked := true } }
        | none =>
          -- "the one over the house": a description without a verb
          match c.words.find? (fun w => w.cls == "rel") with
          | some rel =>
            let key := contentKey lex c.words
            some { base with nominal := true, described := true, headId := rel.id, key := key
                             table := (rel.id, key, []) :: base.table
                             restr := some fun ctx t =>
                               c.sem { ctx with zero := some t, bind := (rel.id, t) :: ctx.bind
                                                host := none, under := "rel", asked := true } }
          | none => none
  | _ => none

/-- A phrase with a grammatical role and no clause around it. -/
def isFragment (k : Node) : Bool :=
  k.nominal && !k.clause && k.role != "" && k.role != "aux"

/-- A group that holds clauses but has no predicate of its own: a clause with
the words that introduce it, or several clauses in sequence. -/
def groupNode (lex : Lex) (r : RawNode) (kids0 : List Node) : Node :=
  -- A bare "not only" is a discourse continuation. It does not
  -- negate a predicate supplied by a previous sentence.
  let kids0 := match kids0 with
    | a :: b :: m :: rest =>
      if lex.lang == Lang.greek && a.lemma == "οὐ" && b.words.map Word.lemma == ["μόνος"] &&
          m.lemma == "ἀλλά" then
        { groupBase r [a,b] with inert := true, notes := ["R-ADDITIVE-FOCUS"] } :: m :: rest
      else kids0
    | _ => kids0
  -- An unexpressed action with overt complements is left lexicalized
  -- only as a gap. Do not supply the adjacent imperative as its verb.
  let kids0 := match kids0 with
    | a :: b :: rest =>
      if lex.lang == Lang.greek && a.words.map Word.lemma == ["μόνος","μή"] &&
          b.elided && b.verb.isNone && b.remnants.any (fun x => x.1 == "o") then
        let h : Host := { pred := "…", args := [], time := .unspecified, subjRole := "s" }
        { b with words := a.words ++ b.words, sem := fun c =>
            let z := b.sem { c with host := some h, carried := [] }
            { z with form := .modal .obligation (.neg z.form)
                     rules := "R-ELLIPTIC-PROHIBITION" :: z.rules } } :: rest
      else kids0
    | _ => kids0
  let words0 := kids0.flatMap fun k => k.words
  -- a phrase with a role and no clause around it leaves its predicate out
  let kids := markOutside lex words0 (kids0.map fun k =>
    if k.role == "s" && !k.correction.isEmpty then
      -- A corrective afterthought reassigns credit without negating
      -- the event just reported. Keep the expressed comitative.
      { k with clause := true, nominal := false, sem := fun c =>
          let terms := k.correction.zipIdx.map fun (name,i) =>
            let t := if i+1 == k.correction.length && k.words.any (·.lemma == "σύν") then
                name ++ (k.words.dropWhile (·.lemma != "σύν")).flatMap (wordKey lex)
              else name
            let a := Form.atom { pred := "attribution", args := [⟨"s",.ent (c.resolve t)⟩], time := .unspecified }
            if i+1 == k.correction.length then a else .neg a
          { form := Form.conj terms, rules := ["R-CORRECTIVE-SUBJECT"] } }
    else if isFragment k then gapNode lex { k.raw with attrs := [] } [k] else k)
  let base := groupBase r kids
  -- A reported question can close after a temporal or comparative tail.
  -- Apply the answer expectation to the opening predicate only, keeping
  -- the open-question reading available in the same way as a simple clause.
  let members0 : List Node := match seqMembers lex kids {} with
    | m :: ms =>
      if lex.lang == Lang.greek && r.get "role" == "o" && !ms.isEmpty &&
          endsWithQuestion base.words && !m.question && m.negs.contains "οὐχί" &&
          !ms.any (·.wh) then askNode lex m :: ms
      else m :: ms
    | [] => []
  -- Repeated complementizers in a coordinated object are parallel content,
  -- including a coordinator at the reporting speaker's level.
  let parallel := r.get "role" == "o" && members0.length > 1 &&
    members0.all (fun k => ["ὅτι", "כִּי"].contains k.sub) &&
    members0.all (fun k => k.sub == (members0.headD default).sub)
  let members := if parallel then members0.map (fun k => { k with sub := "" }) else members0
  let base := if parallel then { base with notes := "R-COORD-CONTENT" :: base.notes } else base
  let outside := kids.filter isOutside
  let used (k : Node) : Bool :=
    k.clause || k.inert || isOutside k || isSubordinatorPhrase k ||
      (isNegGroup k && k.raw.get "class" != "cl") ||
      (match k.word with
       | some w =>
         w.role == "" && (isLinkWord lex w || lex.isNeg w.lemma || lex.questionParticles.contains w.lemma)
       | none => false)
  let unused := kids.filter fun k => !used k
  let skip := base.skip ++ unused.flatMap fun k => k.wordIds
  let base := { base with drops := base.drops ++ dropsOf "group" r unused }
  let classless := r.get "class" == ""
  -- "one striking a man, and he dies": a describing phrase with the clauses
  -- after it, for a group that stands where a noun stands
  let leadKid : Option Node :=
    match kids.find? (fun k => k.nominal || k.clause) with
    | some k =>
      if !k.clause && k.described && k.restr.isSome && k.role == "" && !isOutside k then some k
      else none
    | none => none
  let withLead (node : Node) (rest : Ctx → Res) : Node :=
    match leadKid with
    | some k =>
      (match k.restr with
       | some rf =>
         { node with headId := k.headId, key := k.key, plural := k.plural
                     leadIds := k.wordIds
                     leadDrop := (dropsOf "group" r [k]).head?
                     restr := some fun ctx t =>
                       let c : Ctx := { ctx with bind := (k.headId, t) :: ctx.bind }
                       Res.join Form.mkAnd (rf c t) (rest c) }
       | none => node)
    | none => node
  -- Paired conditional particles with object remnants present alternative
  -- answers. No branch is asserted and neither borrows an unrelated verb.
  if lex.lang == .hebrew && members.length == 2 &&
      members.all (fun k => k.elided && k.words.head?.any (·.lemma == "אִם") &&
        k.remnants.map Prod.fst == ["o"]) then
    { base with clause := true, question := true, skip := skip, sem := fun c =>
        let h : Host := { pred := "mention", args := [], time := .unspecified, subjRole := "s" }
        let opts := members.map fun k => (k.sem { c with host := some h, carried := [] }).sealed
        let res := opts.foldl (Res.join Form.mkAnd) {}
        { res with form := .ask "" (.disj (opts.map Res.form))
                   rules := "R-ALTERNATIVE-OBJECTS" :: res.rules } }
  else
  match members with
  | [] => phraseNode lex r kids0
  | [m] =>
    let lemma := m.linker
    let m0 : Node :=
      { m with raw := { r with attrs := r.attrs ++ m.raw.attrs }, words := base.words
               table := base.table, skip := skip, drops := base.drops, notes := base.notes
               linker := ""
               question := m.question || endsWithQuestion base.words
               resumes := resumesNarrative m
               sem := wrapOutside outside m.sem }
    let m1 := withLead m0 m.sem
    let m1 := if lex.lang == .hebrew && (base.words.take 2).map Word.lemma == ["אַף", "כִּי"] &&
        (m.verb.any fun w => lex.speechVerbs.contains w.lemma) then
        { m1 with question := true, sub := "", sem := fun c =>
            let a := (m.verb.map Word.id).getD ""
            let assertion := c.picked "question" a == some "assertion"
            let ch : Choice := { kind := "question", anchor := a
                                 options := [("question", "R-QUESTION-FOCUS"), ("assertion", "R-FOCUS-ASSERTION")]
                                 taken := if assertion then "assertion" else "question" }
            let b := (m1.sem c).sealed
            { b with form := if assertion then b.form else .ask "" b.form
                     rules := (if assertion then "R-FOCUS-ASSERTION" else "R-QUESTION-FOCUS") :: b.rules
                     choices := ch :: b.choices } }
      else m1
    let m1 := if m.turn != "" && m.turn != lemma then { m1 with conn := m.turn :: m1.conn } else m1
    let subordinate := r.get "role" != "" || subRules.contains (r.get "rule")
    if lemma == "" then m1
    else if subordinate then { m1 with sub := lemma, chainOut := id }
    else if classless then { m1 with linker := lemma }
    else if lex.relation lemma != .none then { m1 with conn := lemma :: m.conn }
    else if (lex.link lemma).isSome then { m1 with sub := lemma, chainOut := id }
    else { m1 with linker := lemma }
  | first :: _ =>
    let isDep (k : Node) : Bool := k.clause && (k.temporalFrame || k.role == "adv" || k.role == "pp")
    let deps := members.filter isDep
    let mains := members.filter fun k => !isDep k
    let head := (mains.find? fun k => k.clause).getD first
    let node : Node :=
      { base with clause := true, verb := head.verb, negs := head.negs, remnants := head.remnants
                  hasContent := head.hasContent, ptrs := head.ptrs, hostOf := head.hostOf
                  question := endsWithQuestion base.words, skip := skip
                  conn := (if first.turn != "" && first.turn != first.linker then [first.turn]
                           else []) ++
                    (if lex.relation first.linker != .none then [first.linker] else [])
                  resumes := resumesNarrative first
                  leadElided := first.elided
                  fragmentSaid := members.any fun k => k.fragmentSaid
                  chainOut := fun b =>
                    members.foldl (fun s m => if m.sub != "" then s else m.chainOut s) b
                  tailHosts := fun c =>
                    ((((members.filter fun k => k.clause && !k.elided).reverse.take 3).flatMap
                      fun k =>
                        match k.tailHosts c with
                        | [] => (k.hostOf c).toList
                        | hs => hs).take 4)
                  tailQuote := tailQuoteOf lex (members.length + 1)
                    (isCaseOpener lex first (members.drop 1)) members
                  sem := wrapOutside outside (groupSem lex mains deps) }
    if first.nominal && first.described && first.role == "" && !isDep first then
      -- "whoever breaks ... and teaches ...": a description that runs on over
      -- the clauses after it
      match first.restr with
      | some rf =>
        { node with nominal := true, described := true, generic := first.generic
                    headId := first.headId, key := first.key, plural := first.plural
                    relIds := first.relIds
                    restr := some fun ctx t =>
                      let c : Ctx :=
                        { ctx with bind := (first.headId, t) :: (first.relIds.map fun id => (id, t)) ++
                                     ctx.bind }
                      Res.join Form.mkAnd (rf c t) (groupSem lex (mains.drop 1) deps c) }
      | none => node
    else withLead node (groupSem lex mains deps)

/-- A cry that stands alone as a clause: "woe!", "alas!". -/
def cryNode (lex : Lex) (r : RawNode) (kids : List Node) : Option Node :=
  match kids with
  | [k] =>
    (match k.word with
     | some w =>
       if (w.cls == "ij" || w.cls == "intj") && !lex.emptyParticles.contains w.lemma then
         let host : Host := { pred := w.lemma, args := [], time := .present, subjRole := "s" }
         some { (groupBase r kids) with
                  clause := true
                  hostOf := fun _ => some host
                  sem := fun _ => { form := .atom host.atom, rules := ["R-EXCLAMATION"] } }
       else none
     | none => none)
  | _ => none

/-- "Behold me": an attention particle with the pronoun it presents, standing
where a part of a larger clause stands. It is read as the pronoun. -/
def presentedNode (lex : Lex) (r : RawNode) (kids : List Node) : Option Node :=
  if r.get "role" == "" then none
  else
    match kids with
    | [p, s] =>
      if lex.beholdWords.contains p.lemma && s.nominal && s.isWordOf ["pron"] then
        some { s with raw := { r with attrs := r.attrs ++ s.raw.attrs }
                      words := p.words ++ s.words
                      notes := "R-PRESENTATIVE" :: (p.notes ++ s.notes) }
      else none
    | _ => none

/-- A sentence that is only a noun phrase: a heading or a title. It is read
as a clause that has only a predicate: "(this is) the book of ...". A phrase
in the vocative is an address. -/
def headingNode (lex : Lex) (n : Node) : Node :=
  if n.nominal && !n.clause && !n.words.isEmpty then
    let called := n.words.any fun w => w.id == n.headId && w.gcase == some .vocative
    { n with clause := true, nominal := false
             sem := fun ctx =>
               if called then
                 (addressRes n ctx).asides ((n.asides ++ n.mods).map fun f => f ctx)
               else
                 let out := nominalArg ctx ctx "p" n
                 let body : Res :=
                   { form := .atom { pred := lex.copula, args := [out.arg], time := .present }
                     rules := ["R-HEADING"], choices := out.choices }
                 let h := (applyQuants ctx body false out.q.toList).asides (out.asides.map fun f => f ctx)
                 if n.wh then { h with form := .ask n.headId h.form, rules := "R-QUESTION-WH" :: h.rules }
                 else h }
  else n

/-- In a nominal clause with particles in both argument positions
("yes is yes", "no is no"), the particles themselves are being cited.
In particular, the negative particle does not negate the copula. -/
def particleMention (lex : Lex) (r : RawNode) (kids : List Node) : Option Node := do
  let [s,p] := kids | none
  guard (s.role == "s" && p.role == "p" && s.isWordOf ["ptcl"] && p.isWordOf ["ptcl"])
  let atom : Atom := { pred := lex.copula, time := .present, args := [⟨"s", .ent [s.lemma]⟩, ⟨"p", .ent [p.lemma]⟩] }
  return { groupBase r kids with clause := true, negs := [], sem := fun _ => { form := .atom atom, rules := ["R-CITED-PARTICLES"] } }

def clauseNode (lex : Lex) (r : RawNode) (kids : List Node) : Node :=
  match ((particleMention lex r kids).orElse (fun _ => cryNode lex r kids)).orElse (fun _ => presentedNode lex r kids) with
  | some n => n
  | none =>
  let startsWithArticle := match kids.head? with
    | some k => k.isWordOf ["det", "art"] && k.role == ""
    | none => false
  let hasPredicate := kids.any (fun k => k.role == "v" || k.role == "vc" || k.role == "p") ||
    r.get "predication" != ""
  let hasClause := kids.any fun k => k.clause && !k.nominal
  let depOnly := kids.all fun k =>
    !(k.clause && !k.nominal) || k.role == "adv" || k.role == "pp"
  if kids.length == 1 && (kids.headD default).temporalFrame then
    { (kids.headD default) with raw := r }
  else
  -- A relative subject can govern a coordinated predicate made of
  -- complete clauses. Keep the internal arguments and polarity of both
  -- clauses, binding the common relative subject through the head noun.
  let coordinatedRelative := match kids with
    | [s,v] =>
      if lex.lang == .greek && s.role == "s" && s.word.any (·.typ == "relative") &&
          v.role == "v" && v.clause && v.raw.get "rule" == "notCLbutCL" then
        some { groupBase r kids with
          clause := true, verb := v.verb, relIds := [s.headId]
          sem := fun c =>
            let subj := c.zero.getD (c.termOfId s.headId)
            (v.sem { c with zero := some subj }).rule "R-RELATIVE-COORDINATION" }
      else none
    | _ => none
  let plain :=
    if let some n := coordinatedRelative then n
    else if hasPredicate then predNode lex r kids
    else if !hasClause && kids.any isFragment then gapNode lex r kids
    else if depOnly && kids.any isFragment then
      -- "a voice from heaven, saying ...": parts with a dependent clause
      predNode lex { r with attrs := ("predication", "elided") :: r.attrs } kids
    else groupNode lex r kids
  -- An article followed by its own overt noun and purpose clauses
  -- introduces a nominal fragment. Do not turn the first purpose into
  -- the article's head or discard its coordinated dependents.
  match kids with
  | det :: noun :: deps =>
    if startsWithArticle && noun.isWordOf ["noun"] && noun.role == "" &&
        noun.word.any (fun w => w.gcase == some .nominative) && !deps.isEmpty &&
        deps.all (fun k => k.clause && k.role == "adv" && k.sub == "ἵνα") then
      let topic := headingNode lex (phraseNode lex { r with attrs := [("rule", "DetNP")] } [det, noun])
      groupNode lex r (topic :: deps)
    else if startsWithArticle then (detClauseNode lex r kids).getD plain else plain
  | _ => if startsWithArticle then (detClauseNode lex r kids).getD plain else plain

/-- A sentence, once its tree is read. The connective that opens its one
clause is the sentence's connective. And a sentence that is only "when ..."
with a verb form that fits a case states the case of a ruling, with what
holds in that case in a later sentence: a law book takes "when" by default,
other books "for". -/
def sentenceNode (lex : Lex) (n0 : Node) : Node :=
  let n :=
    if n0.conn.isEmpty && n0.linker != "" && lex.relation n0.linker != .none then
      { n0 with conn := [n0.linker] }
    else n0
  let yiqtol := match n.verb with
    | some w => (match w.verb with
      | some v => v.form == .hYiqtol
      | none => false)
    | none => false
  let anchor := match n.verb with
    | some w => w.id
    | none => ""
  -- "you shall surely destroy them": the infinitive in front of its own verb
  -- presses the statement and does not state a case
  let pressed := n.words.any fun w =>
    (match w.verb, n.verb with
     | some v, some main => v.form == .hInfAbsolute && w.lemma == main.lemma
     | _, _ => false)
  if n.lone && n.clause && !n.nominal && n.sub == "" && yiqtol && !pressed &&
      n.conn.any lex.caseLinks.contains then
    let lemma := (n.conn.find? lex.caseLinks.contains).getD ""
    { n with sem := fun ctx =>
        let dflt := if ctx.law then "when" else "for"
        let want := (ctx.picked "link" anchor).getD dflt
        let taken := if want == "when" then "when" else if want == "for" then "for" else dflt
        let ch : Choice :=
          { kind := "link", anchor := anchor
            options := [("when", "R-KI-CONDITION"), ("for", "R-KI-REASON")], taken := taken }
        if taken == "when" then
          let p := n.sem { ctx with under := lemma }
          { p with form := .cond .general p.form
                             (.unread "what holds in this case stands in a later sentence" [])
                   rules := "R-KI-CONDITION" :: "R-CASE-OPEN" :: p.rules
                   choices := ch :: p.choices }
        else
          let x := n.sem ctx
          { x with choices := ch :: x.choices } }
  else n

/-- Read one node from its row and the readings of its children. -/
def combine (lex : Lex) (r : RawNode) (kids : List Node) : Node :=
  if r.isWord then wordNode lex r
  else
    let cls := r.get "class"
    -- A verb explicitly tagged as a complete clause may stand beside
    -- another clause without an intervening clause node.
    let kids := if cls == "" && (kids.any (fun k => k.clause) ||
        kids.any (fun k => k.isWordOf ["conj", "cj"])) then
        kids.map fun k =>
          if k.ruleName == "v2cl" && k.word.any (fun w => w.isFinite || w.isInfinitive) then
            predNode lex { r with attrs := [("class", "cl")] } [k]
          else k
      else kids
    let hasClause := kids.any fun k => k.clause && !k.nominal
    -- an object marker in front changes nothing about what the phrase is
    let oneClause := match kids.filter (fun k => !k.isWordOf ["om"]) with
      | [k] => k.clause
      | _ => false
    if cls == "np" && ["o","s"].contains (r.get "role") && kids.length ≥ 2 &&
        (kids.filter (fun k => !k.isWordOf ["cj","conj"])).all (fun k =>
          k.clause && k.words.any Word.isInfinitive) && kids.any (fun k =>
            k.isWordOf ["cj","conj"] || (k.words.head?).any (fun w => w.cls == "conj")) then
      -- Conjoined articular infinitives can themselves form the subject
      -- or object of a predication.
      groupNode lex r (kids.map fun k => if k.clause then {k with nominal := false} else k)
    else if cls == "np" && r.get "role" == "o" && kids.length ≥ 3 &&
        (kids.filter fun k => k.word.any Word.isInfinitive).length ≥ 2 &&
        kids.all (fun k => k.word.any Word.isInfinitive || k.isWordOf ["cj", "conj"]) then
      -- A coordinated infinitival object denotes parallel actions. Its
      -- frame pointers name clauses, not a list of unresolved entities.
      groupNode lex r (kids.map fun k =>
        if k.word.any Word.isInfinitive then
          predNode lex { r with attrs := [("class", "cl")] }
            [{ k with raw := { k.raw with attrs := ("role", "v") :: k.raw.attrs } }]
        else k)
    else if r.get "rule" == "NpInf" && (kids.headD default).lemma == "יוֹם" &&
        kids.any (fun k => k.clause && k.verb.any Word.isInfinitive) then
      let event := (kids.find? fun k => k.clause && k.verb.any Word.isInfinitive).getD default
      { phraseNode lex r kids with dayEvent := some event.sem }
    else if cls == "np" && r.get "rule" == "NP-CL" && r.get "role" == "o" &&
        (kids.headD default).isWordOf ["det", "art"] then
      (detClauseNode lex r kids).getD (phraseNode lex r kids)
    else if cls == "" && kids.any (fun k => k.role == "s" && !k.correction.isEmpty) &&
        kids.any (fun k => k.isWordOf ["conj"]) then groupNode lex r kids
    else if cls == "cl" then clauseNode lex r kids
    else if cls == "pp" then prepNode lex r kids
    else if cls == "vp" then vpNode r kids
    else if cls == "cjp" then cjpNode r kids
    else if cls == "advp" then advpNode lex r kids
    else if cls == "compound" then compoundNode lex r kids
    else if oneClause && cls != "" && cls != "relp" && !r.isSentence then
      (nominalizedNode lex r kids).getD (phraseNode lex r kids)
    else if hasClause && (cls == "" || cls == "relp" || r.isSentence) then
      let n := match kids with
        | [k] => if r.isSentence then { k with raw := r } else groupNode lex r kids
        | _ => groupNode lex r kids
      if r.isSentence then sentenceNode lex n else n
    else if r.isSentence then
      headingNode lex (match kids with
        | [k] => { k with raw := r }
        | _ => phraseNode lex r kids)
    else if cls == "" then
      let isLink (k : Node) : Bool :=
        match k.word with
        | some w => isLinkWord lex w
        | none => false
      let verbKid := kids.find? fun k => (k.role == "v" || k.role == "vc") && k.word.isSome
      let hasParts := kids.any fun k => k.role != "" && k.role != "v" && k.role != "vc"
      let finite := match verbKid with
        | some k => (match k.verb with
          | some w => w.isFinite
          | none => false)
        | none => false
      if verbKid.isSome && (finite || hasParts) then
        -- the words of a clause with no clause node around them: "and teaches"
        groupNode lex r (kids.filter isLink ++ [predNode lex r (kids.filter fun k => !isLink k)])
      else
        -- a linking word with the one phrase it introduces
        let p := phraseNode lex r kids
        match kids.filter (fun k => k.nominal), kids.find? (fun k => k.isWordOf ["conj", "cj"]) with
        | [_], some m => { p with linker := m.lemma }
        | _, _ => p
    else phraseNode lex r kids

mutual
  /-- The bottom-up pass. -/
  def buildNode (lex : Lex) : Tree → Node
    | .node r kids => combine lex r (buildNodes lex kids)
  def buildNodes (lex : Lex) : List Tree → List Node
    | [] => []
    | t :: ts => buildNode lex t :: buildNodes lex ts
end

end TextLogic
