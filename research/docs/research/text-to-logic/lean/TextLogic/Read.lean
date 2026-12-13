import TextLogic.Context

/-!
# Reading a passage

The driver. It runs the bottom-up pass on every sentence of a passage,
collects the table of things the sentences are about, decides the setting of
each sentence, follows quotations from one sentence into the next, and
returns one `Reading` per sentence.

The same code runs in the kernel (`readPassage`, with list lookups, for
theorems about a passage) and compiled (`readNodes` with any lookup, for the
whole corpus).
-/

namespace TextLogic

/-- What one sentence is taken to say, and how that was arrived at. -/
structure Reading where
  /-- Verses the sentence covers. -/
  refs : List String
  /-- Number of words in the sentence. -/
  words : Nat
  /-- Connectives that tie the sentence to what came before. -/
  conn : List String
  /-- What the sentence asserts, asks or commands. -/
  form : Form
  /-- What it takes for granted or adds in passing. -/
  background : List Form
  /-- Every rule that fired, outermost first. -/
  rules : List String
  /-- Open questions, with the answer used. -/
  choices : List Choice
  /-- Ids of words no rule read. -/
  skipped : List String
  /-- Where they were left unread, with word counts. -/
  drops : List (String × Nat) := []
  frame : Frame
  /-- The saying this sentence continues, when it stands inside a quotation
  opened in an earlier sentence: the act of saying and who said it. -/
  speaker : Option (Atom × Term) := none
  /-- Previously opened accounts, from the outermost to the innermost.
  These do not assert another act of speaking. -/
  speechPath : List String := []
  /-- Level of quotation of the sentence in the outside quotation data: 1 the
  narrator, 2 a saying, 3 a saying inside a saying. 0 when the data has
  nothing for the sentence. -/
  qdepth : Nat := 0
  /-- The speaker that data names for the sentence, when it names one. -/
  qspeaker : String := ""
  /-- A name the quotation data gives a speaker, with the speaker the grammar
  gives for the same saying, where the sentence has exactly one of each. -/
  named : List (String × Term) := []
  /-- Figures of speech the outside notes mark in the sentence: the kind, the
  lemma of the word marked, and how the word was found: "quote" (the note
  quotes it in the original), "gloss" (found through English glosses, right
  about three times in four), "verse" (the note's words were not found; the
  lemma is then empty). The marks never change `form`. -/
  figures : List (String × String × String) := []
  /-- Kind and word id of every word the notes quote in the original as part
  of a figure, whatever its word class. A word such as "all" or "anything" is
  read as a variable named by its id, and this is how a mark on it is found. -/
  figureWords : List (String × String) := []
  /-- Meaning codes of the sentence's content words, from the outside
  dictionaries: lemma, entry, domain. Empty when the row files have none. -/
  senses : List (String × String × String) := []
  deriving Repr, Inhabited

/-- Who speaks in the sayings a form reports, not counting sayings inside
what is said. -/
def speechHolders : Form → List Term
  | .att cls _ h _ =>
    if cls == .speech then
      (match h with
       | .ent k => if k == ["_"] then [] else [h]
       | _ => [])
    else []
  | .neg φ => speechHolders φ
  | .and φ ψ => speechHolders φ ++ speechHolders ψ
  | .or φ ψ => speechHolders φ ++ speechHolders ψ
  | .cond _ φ ψ => speechHolders φ ++ speechHolders ψ
  | .link _ φ ψ => speechHolders φ ++ speechHolders ψ
  | .all _ r b => speechHolders r ++ speechHolders b
  | .ex _ r b => speechHolders r ++ speechHolders b
  | .modal _ φ => speechHolders φ
  | _ => []

/-- A saying whose quotation is still open after the sentence that holds it. -/
structure OpenQuote where
  event : Atom
  holder : Term
  /-- Level of quotation of the saying itself; what is said stands deeper.
  0 when the quotation data has nothing for it. -/
  level : Nat := 0
  /-- Nothing of what is said stood in the sentence of the saying: the next
  sentence is what is said, at whatever level the data puts it. -/
  waiting : Bool := false
  label : String := ""

/-- Lookups over the things a passage is about. -/
structure Tables where
  /-- Entity key of a nominal, with pointers not yet followed. -/
  key : String → Option (List String)
  /-- The ids a word points back to. -/
  refs : String → List String

/-- The id a pointer token names. -/
def pointerOf (tok : String) : Option String :=
  match tok.toList with
  | '@' :: rest => some (String.ofList rest)
  | _ => none

/-- Follow the pointers inside an entity key. A pointer back to something
already being resolved is dropped, so a name never contains itself. -/
def resolveKeyAux (key : String → Option (List String)) : Nat → List String → List String → List String
  | 0, _, k => k
  | fuel + 1, path, k => k.flatMap fun tok =>
    match pointerOf tok with
    | some id =>
      if path.contains id then []
      else
        (match key id with
         | some target => resolveKeyAux key fuel (id :: path) target
         | none => [tok])
    | none => [tok]

/-- A key in pieces: each word of the phrase itself is a piece, and so is
each name that a pointer in the key stands for. -/
def resolveSegs (key : String → Option (List String)) (fuel : Nat) (path : List String)
    (k : List String) : List (List String × Bool) :=
  k.filterMap fun tok =>
    match pointerOf tok with
    | some id =>
      if path.contains id then none
      else
        (match key id with
         | some target => some (resolveKeyAux key fuel (id :: path) target, true)
         | none => some ([tok], false))
    | none => some ([tok], false)

/-- Drop a name brought in by a pointer when the key already holds all of
it: "the tree whose seed is in it" names the tree once. Words of the phrase
itself are never dropped, so "king of kings" keeps both words and a repeated
preposition stays where it stands. -/
def dedupSegs : List String → List (List String × Bool) → List String
  | _, [] => []
  | seen, (seg, viaPointer) :: rest =>
    if viaPointer && seg.all (fun tok => tok == "+" || seen.contains tok) then dedupSegs seen rest
    else seg ++ dedupSegs (seg ++ seen) rest

/-- Drop group separators that separate nothing. -/
def trimPlus : List String → List String
  | [] => []
  | tok :: rest =>
    let tail := trimPlus rest
    if tok == "+" then
      (match tail with
       | [] => []
       | t :: more => if t == "+" then t :: more else tok :: t :: more)
    else tok :: tail

/-- The name a key stands for, with its pointers followed. `path` holds the
ids already being resolved. -/
def resolveKey (key : String → Option (List String)) (fuel : Nat) (path k : List String) :
    List String :=
  (trimPlus (dedupSegs [] (resolveSegs key fuel path k))).dropWhile fun tok => tok == "+"

def listTables (table : List (String × List String × List String)) : Tables where
  key := fun id =>
    match table.find? (fun e => e.1 == id) with
    | some e => some e.2.1
    | none => none
  refs := fun id =>
    match table.find? (fun e => e.1 == id) with
    | some e => e.2.2
    | none => []

def mkCtx (tb : Tables) (frame : Frame) (pick : List (String × String × String)) (solemn : Bool)
    (inQuote : Bool) (carried : List Host := []) : Ctx where
  keyOf := fun id =>
    match tb.key id with
    | some k => some (resolveKey tb.key 6 [id] k)
    | none => none
  refOf := tb.refs
  resolve := resolveKey tb.key 6 []
  pick := pick
  narrative := frame.narrative && !inQuote
  oracle := frame.oracle
  general := frame.general
  law := frame.law
  solemn := solemn
  carried := carried

def dedup : List String → List String
  | [] => []
  | x :: rest => if rest.contains x then dedup rest else x :: dedup rest

/-- The story has taken over again: before any first- or second-person word,
the sentence names the speaker or the one spoken to, or tells what one of
them did, in the third person. -/
def narrativeBefore (isParty : Term → Bool) (ctx : Ctx) : List Word → Bool
  | [] => false
  | w :: rest =>
    if w.person == some .first || w.person == some .second then false
    else if w.typ == "proper" && isParty (.ent [w.lemma]) then true
    else if w.person == some .third && w.isFinite &&
        ((w.pointers "A0" ++ w.pointers "subjref").any fun id => isParty (ctx.termOfId id)) then true
    else narrativeBefore isParty ctx rest

/-- A verb form that by itself points to what is to come. -/
def futureForm (w : Word) : Bool :=
  w.isFinite &&
    (match w.verb with
     | some v =>
       v.mood == .indicative && (v.form == .hYiqtol || v.form == .hWeqatal || v.form == .gFuture)
     | none => false)

/-- What in the surroundings speaks for reading a past or present form as an
announcement of what is to come: the setting, "behold" before a participle,
a form later in the sentence or at the head of the next sentence that points
to the future, a phrase such as "in that day". Evidence is reported and never acted on: the form shown
keeps the plain sense of the verb form unless a pick says otherwise. -/
def futureEvidence (lex : Lex) (frame : Frame) (n : Node) (next : Option Node) (anchor : String) :
    List String :=
  let after := (n.words.dropWhile fun w => w.id != anchor).drop 1
  let lemmas := n.words.map fun w => w.lemma
  let nextFuture : Bool := match next with
    | some m => (match m.words.find? (fun w => w.isFinite) with
      | some w => futureForm w
      | none => false)
    | none => false
  let before := n.words.takeWhile fun w => w.id != anchor
  let presented := before.any (fun w => lex.beholdWords.contains w.lemma) &&
    (match n.words.find? (fun w => w.id == anchor) with
     | some w => w.isParticiple
     | none => false)
  ["E-SETTING:" ++ frame.why] ++
    (if presented then ["E-BEHOLD-PARTICIPLE"] else []) ++
    (if after.any futureForm then ["E-FUTURE-FORM-FOLLOWS"] else []) ++
    (if nextFuture then ["E-FUTURE-FORM-NEXT-SENTENCE"] else []) ++
    (if lex.futureFormulas.any (fun f => f.all lemmas.contains) then ["E-FUTURE-FORMULA"] else [])

/-- The question is whether a form with a plain past or present sense
announces what is to come. -/
def asksFuture (c : Choice) : Bool :=
  c.kind == "time" && c.options.any (fun o => o.1 == "future") &&
    (match c.options.head? with
     | some o => o.1 != "future"
     | none => false)

/-- A trailing speech complement can open several levels at once. Never
carry an act of speaking out of a question, denial or conditional. -/
def trailingSpeech : Form → List (Atom × Term)
  | .att .speech a h p => (a, h) :: trailingSpeech p
  | .and _ b => trailingSpeech b
  | .link _ _ m => trailingSpeech m
  | _ => []

def labelAt (ws : List Word) (depth : Nat) : String :=
  ((ws.find? fun w => w.qdepth == depth && w.qspeaker != "").map Word.qspeaker).getD ""

/-- A fronted partitive coordinated with a prior "from every ..." contrasts
the same action by the same participant, inside the same quotation. -/
def partitiveContrast (ctx : Ctx) (n : Node) (next : Option Node) : Option (String × Term) := do
  let m ← next
  let conj :: prep :: rest := m.words | none
  guard (conj.lemma == "וְ" && prep.lemma == "מִן")
  let v ← rest.find? Word.isFinite
  guard (v.person == some .second && (rest.takeWhile fun w => w.id != v.id).any
    (fun w => w.lemma == "לֹא"))
  let obj ← rest.find? fun w => w.cls == "noun" && w.lemma != "כֹּל"
  let u ← n.words.reverse.find? Word.isFinite
  guard (u.lemma == v.lemma && u.person == v.person && u.number == v.number &&
    u.qdepth == v.qdepth && (u.qspeaker == "" || v.qspeaker == "" || u.qspeaker == v.qspeaker) &&
    (u.pointers "A0").map ctx.termOfId == (v.pointers "A0").map ctx.termOfId)
  guard (n.words.any (fun w => w.lemma == "כֹּל") && n.words.any (fun w => w.lemma == obj.lemma))
  return (u.id, ctx.termOfId obj.id)

/-- A demonstrative can point back to the very utterance called a
commandment. Require a grammatical link, not just nearby legal vocabulary. -/
def namedCommands (next : Option Node) : List String :=
  match next with
  | none => []
  | some m =>
    m.words.flatMap fun w =>
      if w.lemma == "οὗτος" && m.words.any (fun u =>
          u.lemma == "ἐντολή" && w.gcase == u.gcase && w.number == u.number &&
          w.qdepth == u.qdepth && w.qspeaker == u.qspeaker) then w.pointers "referent"
      else []

/-- Scope resolved only once both coordinated clauses are available.
Keep reported content behind its own holder throughout the traversal. -/
def contrastScope (lemmas : List String) (exceptive : Bool) : Form → Form
  | .and a b =>
    let l := contrastScope lemmas exceptive a
    let r := contrastScope lemmas exceptive b
    match l,r with
    | .neg (.cond .general p q), .neg (.cond .general u v) =>
      if lemmas.contains "οὔτε" then
        .and (.cond .general p (mkNeg q)) (.cond .general u (mkNeg v))
      else .and l r
    | .neg (.atom x), .atom y =>
      -- A negative before a future action and another agent's ensuing
      -- action can exclude the combination as a whole.
      if x.time == .future && y.time == .future && lemmas.contains "לֹא" &&
          y.args.any (fun g => g.role == "A0" && g.term.render.startsWith "אַחֵר#") then
        .neg (.and (.atom x) r)
      else .and l r
    | .ask x _, .neg (.atom a) =>
      -- A fronted indirect question is the object of "we do not know".
      if x != "" && ["οἶδα", "γινώσκω"].contains a.pred && !a.args.any (·.role == "A1") then
        .and l (.neg (.atom {a with args := a.args ++ [⟨"question",.ent ["wh#" ++ x]⟩]}))
      else .and l r
    | .all x d (.neg (.atom p)), .atom q =>
      if exceptive && p.pred == q.pred then
        match p.args.find? (fun g => g.term == .var x) with
        | some g =>
          match q.args.find? (fun h => h.role == g.role) with
          | some h => .and (.all x (Form.mkAnd d (.neg (.eq (.var x) h.term))) (.neg (.atom p))) r
          | none => .and l r
        | none => .and l r
      else .and l r
    | .link .aim (.neg p) m, .modal .obligation (.neg q) =>
      if lemmas.contains "פֶּן" then .link .aim (.neg (.and p (.neg q))) m else .and l r
    | .modal .obligation (.atom a), .and c d =>
      -- A locative relative's 'where' takes the prepositional place
      -- of the governing clause. Distinct locations stay distinct.
      match a.args.find? (fun g => ["ἐν","ἐπί","εἰς"].contains g.role) with
      | some place =>
        if lemmas.contains "ὅπου" then .and l ((Form.and c d).substTerm (.ent ["ὅπου"]) place.term)
        else .and l r
      | none => .and l r
    | _,_ => .and l r
  | .all x d b =>
    let b := contrastScope lemmas exceptive b
    -- Reflexive versus 'another' is relative to each bound individual.
    let other := Term.ent ["ἕτερος"]
    match d, b with
    | .atom u, .all y (.atom v) (.atom a) =>
      -- A second articular dative, descriptive copula and no new
      -- recipient verb can restate the beneficiary in apposition.
      if u.time == .unspecified && v.time == .unspecified && v.pred == "εἰμί" &&
          a.args.any (fun g => g.role == "AA2" && g.term == .var x) &&
          a.args.any (fun g => g.role == "io" && g.term == .var y) &&
          (lemmas.filter (· == "ὁ")).length ≥ 2 then
        .all x (.and d ((Form.atom v).substTerm (.var y) (.var x)))
          (.atom {a with args := a.args.filter (·.term != .var y)})
      else .all x d b
    | .atom u, .and (.all y .tt (.atom a)) rest =>
      -- Resumptive 'all' after a participial subject ranges over that subject.
      if u.pred == a.pred && u.args.any (·.term == .var x) &&
          a.args.any (·.term == .var y) && lemmas.contains "πᾶς" then
        .all x d (.and ((Form.atom a).substTerm (.var y) (.var x)) rest)
      else .all x d b
    | .neg (.atom u), .atom a =>
      -- A change of state cannot identify the initial and resulting phases.
      if u == a && lemmas.contains "ἵνα" then
        .all x (.neg (.atom {u with args := u.args ++ [⟨"phase",.ent ["prior"]⟩]})) b
      else .all x d b
    | _, .and m (.and (.atom a) (.neg (.atom z))) =>
      if a.pred == z.pred && lemmas.contains "ἕτερος" && a.args.any (fun g =>
          g.term == .var x && z.args.any fun h => h.role == g.role && h.term == other) then
        let y := x ++ ".other"
        .all x d (.and m (.and (.atom a) (.neg (.ex y (.neg (.eq (.var y) (.var x)))
          ((Form.atom z).substTerm other (.var y))))))
      else .all x d b
    | _,_ => .all x d b
  | .or a b => .or (contrastScope lemmas exceptive a) (contrastScope lemmas exceptive b)
  | .att k e h b => .att k e h (contrastScope lemmas exceptive b)
  | .link .like (.neg (.atom d)) (.atom m) =>
    if d.pred == m.pred && m.args.any (·.role == "adv") && lemmas.contains "ὡς" then
      .link .like (.neg (.atom {d with args := d.args ++ [⟨"manner",.ent ["comparison"]⟩]})) (.atom m)
    else .link .like (.neg (.atom d)) (.atom m)
  | .link k d m => .link k (contrastScope lemmas exceptive d) (contrastScope lemmas exceptive m)
  | .cond k a b => .cond k (contrastScope lemmas exceptive a) (contrastScope lemmas exceptive b)
  | f => f

def resolveCoordination (ws : List Word) (r : Res) : Res := Id.run do
  let ls := ws.map Word.lemma
  let exc := ls.contains "אַיִן" && (ls.zip (ls.drop 1)).contains ("כִּי","אִם")
  let f := contrastScope ls exc r.form
  let r := if f == r.form then r else { r with form := f, rules := "R-COORDINATE-SCOPE" :: r.rules }
  match f with
  | .and left (.neg (.atom a)) =>
    if exc && r.background.contains (.atom a) then
      let some g := a.args.find? (·.role == "s") | return r
      let .ent [noun] := g.term | return r
      let [w,_] := ws.filter (·.lemma == noun) | return r
      let x := Term.var w.id
      let domain := Form.atom {pred := noun, time := .timeless, args := [⟨"is",x⟩]}
      let neg := Form.all w.id (.and domain (.neg (.eq x g.term)))
        (.neg ((Form.atom a).substTerm g.term x))
      return {r with form := .and left neg, rules := "R-NOMINAL-EXCEPT" :: r.rules}
    if let .att k e h (.atom c) := left then
      -- Parallel articular infinitives with an elided matrix predicate.
      if e == a && ls.contains "δέ" then
        let [i,j] := ws.filter Word.isInfinitive | return r
        if i.lemma != c.pred || i.lemma == j.lemma then return r
        let obj := ((ws.dropWhile (·.id != j.id)).drop 1).find? (fun w =>
          ["noun","adj"].contains w.cls)
        let c' := { c with pred := j.lemma, args := c.args.filter (·.role == "A0") ++
          (obj.toList.map (fun w => ⟨"A1",.ent [w.lemma]⟩)) }
        return {r with form := .and left (.neg (.att k e h (.atom c'))),
                        rules := "R-ELLIPTIC-INFINITIVE" :: r.rules}
    let .atom b := left | return r
    -- Repeated distributive heads with contrasting relative clauses are
    -- restricted universals. The relative clauses are not narrator facts.
    if a == b && r.rules.contains "R-RELATIVE-CLAUSE" then
      let [u,v] := r.background | return r
      let some g := a.args.find? (·.role == "s") | return r
      let .ent ["πᾶς",noun] := g.term | return r
      let [x,y] := (ws.filter (·.lemma == "πᾶς")).map Word.id | return r
      let restrict := fun (i : String) (c p : Form) =>
        let domain := Form.atom {pred := noun, time := .timeless, args := [⟨"is",.var i⟩]}
        Form.all i (.and domain (c.substTerm g.term (.var i))) (p.substTerm g.term (.var i))
      return {r with form := .and (restrict x u (.atom a)) (restrict y v (.neg (.atom b))),
                      background := [], rules := "R-PARALLEL-RELATIVES" :: r.rules}
    return r
  | .and l (.and (.atom a) (.neg (.atom b))) =>
    if a == b then
      let some (_,w) := (ws.zip (ws.drop 1)).find? (fun (u,v) =>
        u.lemma == "οὐ" && v.cls == "adv" && (v.lemma.endsWith "ως" || v.lemma.endsWith "ῶς")) | return r
      let m := { b with args := b.args ++ [⟨"adv",.ent [w.lemma]⟩] }
      return {r with form := .and l (.and (.atom a) (.neg (.atom m))),
                      rules := "R-NEGATED-MANNER" :: r.rules}
    return r
  | .and (.neg (.atom a)) (.atom b) =>
    -- Motion plus purpose infinitive and a contrasting object remnant.
    if a.pred == b.pred && ls.contains "ἀλλά" && ["ἔρχομαι","πορεύομαι"].contains a.pred then
      let [i] := ws.filter Word.isInfinitive | return r
      let some n := ((ws.dropWhile (·.id != i.id)).takeWhile (·.lemma != "ἀλλά")).find?
        (·.cls == "noun") | return r
      let some g := b.args.find? (·.role == "o") | return r
      let aim := fun (obj : Term) => Form.link .aim
        (.atom {pred := i.lemma, time := .timeless, args :=
          a.args.filter (·.role == "A0") ++ [⟨"A1",obj⟩]}) (.atom a)
      return {r with form := .and (.neg (aim (.ent [n.lemma]))) (aim g.term),
                      rules := "R-CONTRAST-PURPOSE" :: r.rules}
    return r
  | .link .reason p (.and (.link .reason _ (.atom a)) _) =>
    -- Dislocated subject, conditional ki, emphatic future, causal ki.
    if (ls.take 3).contains "כִּי" && (ls.filter (· == "כִּי")).length > 1 &&
        r.rules.contains "R-DISLOCATION" && a.time == .future &&
        ws.any (fun w => w.lemma == a.pred && w.isInfinitive) then
      let .link _ _ q := f | return r
      return {r with form := .cond .general p q, rules := "R-KI-ANTECEDENT" :: r.rules}
    return r
  | _ => return r

/-- Read sentences in order. `quotes` holds the sayings still open from the
sentences before, innermost first.

Whether a sentence stands inside a saying is taken from the outside quotation
data where it has a level for the sentence and for the saying: the sentence
is inside while it stands deeper than the saying. A saying with nothing said
in its own sentence ("... saying:") has the next sentence as what is said even
when the data puts it no deeper, which is how the data marks reported speech.

Where the data is silent, the wording decides: sayings are followed across
sentences only where a book tells its story in the third person, and a saying
ends where the story is taken up again, by a narrative verb form, or (outside
the law books, where the lawgiver speaks of himself in the third person) by
speaking of its parties in the third person. -/
def readNodes (lex : Lex) (tb : Tables) (pick : List (String × String × String)) :
    List (Node × Frame) → List OpenQuote → List Host → Bool → Option (Form × Nat × Nat) →
    List Reading
  | [], _, _, _, _ => []
  | (n, frame) :: rest, quotes, last, chain, pending =>
    let solemn := n.words.any fun w => lex.solemn.contains w.lemma
    let base := qdepthOf n.words
    let shift : Bool :=
      match quotes.head? with
      | some q =>
        let parties := (q.holder :: q.event.args.map fun g => g.term).filter fun t => t != .ent ["_"]
        !frame.law && narrativeBefore parties.contains (mkCtx tb frame pick solemn false) n.words
      | none => false
    let byWording := frame.narrative && !n.resumes && !shift
    let known (q : OpenQuote) : Bool := base != 0 && q.level != 0
    let inside (q : OpenQuote) : Bool := known q && q.level < base
    let stillOpen (q : OpenQuote) : Bool :=
      if base == 1 && !(q.waiting && q.level == 1) then false
      else if known q then inside q || (q.waiting && base ≥ q.level)
      else byWording
    let opened := quotes.filter fun q =>
      let current := labelAt n.words (q.level + 1)
      stillOpen q && (current == "" || q.label == "" || q.label == current)
    let active := opened.find? fun q => base == 0 || q.level == 0 || q.level + 1 == base || q.waiting
    let quote : Option (Atom × Term) := match active with
      | some q => some (q.event, q.holder)
      | none => none
    let inQuote := !opened.isEmpty || base ≥ 2
    -- a sentence that opens with a clause without a predicate may take the
    -- predicate of the sentence before
    -- a command still standing from the sentence before can be continued
    let nextNode := rest.head?.map Prod.fst
    let ctx : Ctx :=
      { mkCtx tb frame pick solemn inQuote
          (if n.elided || n.leadElided || n.fragmentSaid then last else []) with
        chained := chain
        namedCommands := namedCommands nextNode
        inSpeech := inQuote
        directive := active.any fun q => q.event.pred == "צָוָה" }
    let ctx := { ctx with exceptFrom := partitiveContrast ctx n nextNode }
    let res00 := (n.sem ctx).absorbTop
    -- the sentence closes a paragraph of the source
    let paraEnd : Bool := match n.words.getLast? with
      | some w => w.after.toList.any fun c => c == 'ס' || c == 'פ'
      | none => false
    -- this sentence states a case and leaves what holds in it for later. At
    -- the end of a paragraph nothing follows it: the case belongs to what
    -- stood before.
    let statesCase : Option Form :=
      if res00.rules.contains "R-CASE-OPEN" then
        match res00.form with
        | .cond _ p _ => some p
        | _ => none
      else none
    let res0 : Res := match statesCase with
      | some p =>
        if paraEnd then
          { res00 with form := .cond .general p
                                 (.unread "what holds in this case stands in an earlier sentence" [])
                       rules := "R-CASE-TRAILING" :: res00.rules.filter fun x => x != "R-CASE-OPEN" }
        else res00
      | none => res00
    let opensCase : Option Form := if paraEnd then none else statesCase
    -- a case stated in an earlier sentence ("when you hear ...") reaches this
    -- sentence, once the text is out of what that sentence reported. A
    -- sentence that goes on telling (story form) is still part of the case;
    -- any other sentence is taken as what holds in the case.
    let applies : Bool := opensCase.isNone && statesCase.isNone && (match pending with
      | some (_, depthAt, _) => opened.length ≤ depthAt
      | none => false)
    let anchor : String := match n.words.find? (fun w => w.verb.isSome) with
      | some w => w.id
      | none => ""
    let dflt := if n.resumes || resumesNarrative n then "continues" else "consequence"
    let want := match pick.find? (fun p => p.1 == "link" && p.2.1 == anchor) with
      | some p => p.2.2
      | none => dflt
    let taken :=
      if ["consequence", "continues", "apart"].contains want then want else dflt
    let caseChoice : Choice :=
      { kind := "link", anchor := anchor
        options := [("consequence", "R-COND-ACROSS-SENTENCES"), ("continues", "R-CASE-CONTINUES"),
                    ("apart", "R-SENTENCE-APART")]
        taken := taken }
    let res : Res := match pending with
      | some (p, _, _) =>
        if !applies then res0
        else if taken == "consequence" then
          { res0 with form := .cond .general p res0.form
                      rules := "R-COND-ACROSS-SENTENCES" :: res0.rules
                      choices := caseChoice :: res0.choices }
        else if taken == "continues" then
          { res0 with form := .cond .general (Form.mkAnd p res0.form)
                                (.unread "what holds in this case stands in a later sentence" [])
                      rules := "R-CASE-CONTINUES" :: res0.rules
                      choices := caseChoice :: res0.choices }
        else { res0 with choices := caseChoice :: res0.choices }
      | none => res0
    let pendingNext : Option (Form × Nat × Nat) :=
      if paraEnd then none
      else match opensCase, pending with
      | some p, _ => some (p, opened.length, 6)
      | none, some (p, depthAt, fuel + 1) =>
        if !applies then some (p, depthAt, fuel)
        else if taken == "consequence" then none
        else if taken == "continues" then some (Form.mkAnd p res0.form, depthAt, fuel)
        else some (p, depthAt, fuel)
      | none, _ => none
    let nextHost : List Host :=
      match n.tailHosts ctx, n.hostOf ctx with
      | [], some h => (h :: last).take 4
      | [], none => last
      | hs, _ => (hs ++ last).take 4
    let res := resolveCoordination n.words res
    let unread := (res.form :: res.background).flatMap fun φ => φ.unreads
    let path :=
      if base < 2 then opened.reverse.map fun q => q.holder.render
      else (List.range (base - 1)).map fun i =>
        match opened.find? (fun q => q.level == i + 1) with
        | some q => q.holder.render
        | none =>
          let l := labelAt n.words (i + 2)
          if l == "" then "?" else "@" ++ l
    let reading : Reading :=
      { refs := dedup ((n.words.map fun w => (w.ref.splitOn "!").headD "").filter fun r => r != "")
        words := n.words.length
        conn := if res.rules.contains "R-KI-CONDITION" then
                  n.conn.filter fun c => !lex.caseLinks.contains c
                else n.conn
        form := res.form
        background := res.background.filter fun φ =>
          match φ with
          | .eq a b => a != b
          | _ => true
        rules := res.rules ++ n.notes
        choices := res.choices.map fun c =>
          if asksFuture c then { c with evidence := futureEvidence lex frame n nextNode c.anchor }
          else c
        skipped := dedup (n.skip ++ unread.flatMap fun u => u.2)
        drops := n.drops ++
          (unread.filter fun u => !u.2.isEmpty).map fun u => ("note " ++ u.1, u.2.length)
        frame := frame
        speaker := quote
        speechPath := path
        qdepth := base
        qspeaker :=
          if base ≥ 2 then
            match n.words.find? (fun w => w.qdepth == base && w.qspeaker != "") with
            | some w => w.qspeaker
            | none => ""
          else ""
        named :=
          let labels := ((n.words.filter fun w =>
            base != 0 && w.qdepth == base + 1 && w.qspeaker != "").map fun w => w.qspeaker).eraseDups
          let holders := (speechHolders res.form ++ res.background.flatMap speechHolders).eraseDups
          match labels, holders with
          | [l], [h] => [(l, h)]
          | _, _ => []
        figures :=
          (n.words.flatMap fun w =>
            (if w.isContent then
               (w.marks "fig").map (fun k => (k, w.lemma, "quote")) ++
                 (w.marks "figg").map (fun k => (k, w.lemma, "gloss"))
             else []) ++ (w.marks "figv").map fun k => (k, "", "verse")).eraseDups
        figureWords := (n.words.flatMap fun w => (w.marks "fig").map fun k => (k, w.id)).eraseDups
        senses :=
          ((n.words.filter fun w => w.isContent && (w.senseEntry != "" || w.senseDomain != "")).map
            fun w => (w.lemma, w.senseEntry, w.senseDomain)).eraseDups }
    -- after this sentence: a saying that only waited for what is said stays
    -- open if the data puts that deeper, and is closed otherwise
    let kept := (opened.filter fun q => !known q || inside q).map fun q =>
      { q with waiting := false }
    let pushed : Option OpenQuote :=
      match n.tailQuote with
      | some tq =>
        if tq.level == 0 && !frame.narrative then none
        else
          (match tq.hostOf ctx with
           | some h =>
             -- an argument under a quantifier is named by its phrase here
             let named (t : Term) : Term :=
               match t with
               | .var x => ctx.staticTerm x
               | other => other
             some { event := { h.atom with args := h.atom.args.map fun g =>
                                 { g with term := named g.term } }
                    holder := named h.holder, level := tq.level, waiting := tq.empty }
           | none => none)
      | none => none
    let next : List OpenQuote :=
      match pushed with
      | some q =>
        -- a new saying closes what stood at its level or deeper
        q :: kept.filter fun o =>
          if q.level != 0 && o.level != 0 then o.level < q.level else q.level != 0
      | none => kept
    -- The treebank can attach quoted content as an object instead of a
    -- sequence. Keep each speaker through the next projected level.
    let depth := (nextNode.map fun m => qdepthOf m.words).getD 0
    let extra := if base > 0 && depth > base then
        (trailingSpeech res.form).take (depth - base)
      else []
    let next := extra.zipIdx.foldl (fun acc ((a, h), i) =>
      let level := base + i
      if h == .ent ["_"] || !(a.freeVars []).isEmpty then acc
      else { event := a, holder := h, level := level } ::
        acc.filter (fun q => q.level != level)) next
    let next := next.map fun q =>
      let l := labelAt n.words.reverse (q.level + 1)
      if q.label == "" && l != "" then { q with label := l } else q
    reading :: readNodes lex tb pick rest next nextHost (n.chainOut chain) pendingNext

/-- First verse and lemmas of each sentence, and whether it takes the story
up again, for deciding settings. -/
def sentenceHeads (nodes : List Node) : List (String × List String × Bool) :=
  nodes.map fun n =>
    (match n.words.head? with
     | some w => (w.ref.splitOn "!").headD ""
     | none => "", n.words.map fun w => w.lemma, n.resumes)

/-- Read every sentence of a passage. `pick` answers open questions:
kind, word id, label. -/
def readPassage (lex : Lex) (pick : List (String × String × String)) (rows : List RawNode) :
    List Reading :=
  let nodes := buildNodes lex (sentencesOf rows)
  let tb := listTables (nodes.flatMap fun n => n.table)
  let frames := framesOf lex (sentenceHeads nodes) "" false
  readNodes lex tb pick (nodes.zip frames) [] [] false none

namespace Reading

/-- Share of the sentence's words that a rule read, in percent. -/
def coverage (r : Reading) : Nat :=
  if r.words == 0 then 100 else (r.words - r.skipped.length) * 100 / r.words

/-- Variables left without a quantifier: a defect of the reading. -/
def freeVars (r : Reading) : List String :=
  r.form.freeVars [] ++ r.background.flatMap fun φ => φ.freeVars []

/-- The figure marks in words, one line per kind and way of finding. -/
def figureLines (r : Reading) : List String :=
  let kinds := (r.figures.map fun f => (f.1, f.2.2)).eraseDups
  kinds.map fun (kind, found) =>
    let lemmas := ((r.figures.filter fun f => f.1 == kind && f.2.2 == found).map fun f => f.2.1).eraseDups
    if found == "quote" then kind ++ ": " ++ ", ".intercalate lemmas
    else if found == "gloss" then
      kind ++ ", probably: " ++ ", ".intercalate lemmas ++ " (placed through English glosses)"
    else kind ++ " somewhere in the verse (the note's words were not found)"

def render (r : Reading) : String :=
  let head := " ".intercalate r.refs ++
    (if r.conn.isEmpty then "" else "  [" ++ " ".intercalate r.conn ++ "]") ++
    (if r.speechPath.isEmpty then "" else "  inside " ++
       " > ".intercalate (r.speechPath.map fun h => "say:" ++ h)) ++
    (if r.qdepth ≥ 2 then
       "  quoted (level " ++ toString r.qdepth ++
         (if r.qspeaker == "" then "" else ", " ++ r.qspeaker) ++ ")"
     else "")
  let bg := r.background.map fun φ => "    + " ++ φ.render
  let ch := r.choices.map fun c =>
    "    ? " ++ c.kind ++ "@" ++ c.anchor ++ " = " ++ c.taken ++ "  of {" ++
      ", ".intercalate (c.options.map fun o => o.1 ++ ":" ++ o.2) ++ "}" ++
      (if c.evidence.isEmpty then "" else "  evidence: " ++ " ".intercalate c.evidence)
  "\n".intercalate
    ([head, "    " ++ r.form.render] ++ bg ++ ch ++
     (if r.figures.isEmpty then [] else ["    notes mark: " ++ "; ".intercalate r.figureLines]) ++
     ["    rules: " ++ " ".intercalate r.rules,
      "    words " ++ toString r.words ++ ", not read " ++ toString r.skipped.length ++
        ", setting " ++ r.frame.why])

end Reading

end TextLogic
