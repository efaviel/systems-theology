import TextLogic.Read
import TextLogic.Reason.Prop
import Std.Data.HashMap

/-!
# From readings to premises

A reading is a logical form with quantifiers, sayings, commands and links.
The decision procedure of `TextLogic.Reason.Prop` works on formulas without
any of these. This module turns the one into the other, and it is the place
where every step that could change what a text is taken to claim is written
down.

## Accounts

Every statement belongs to an account: the text's own, or what someone in the
text says, thinks, knows, wants or swears, or what is commanded or wished. An
account is written as a path, outermost first: `[]` is the text itself,
`["say:Ἰησοῦς"]` is what Jesus says in it, `["say:Ἰησοῦς", "must"]` is what he
commands. The same words in two accounts are two different statements, so
nothing a speaker says is charged to the writer. Inside one account the usual
logic holds: an account is read as what its holder is committed to, taken
together. If one account contradicts itself, the check reports that as a
conflict of that holder's statements.

Moving a statement from one account to another takes a declared bridge
("trust what X says"). Bridges are premises with their own labels, so a
conclusion that needs one lists it. An account is read as how things stand
according to its holder, complete as far as the passage's statements go, so
trusting a holder makes his account and the reporting account agree both
ways: what he affirms holds, and what he denies does not.

## What is weakened, and in which direction

Grounding never makes a premise say more than the reading says:

* "every X is Y" is applied to the things the passage names; "some X is Y"
  gets a name of its own. Under a negative, and in what is to be proved, the
  two swap, which keeps the direction right. Bare universals exclude
  discourse-only participants and pointers to utterances. A speaker also
  named in the content remains eligible. Restricted universals retain their
  own noun or relative-clause restriction.
* "X characteristically is Y" is kept whole, as one statement that is not
  applied to anything, unless the caller asks for generics to count as rules.
* "may", "can" and "possibly" are kept whole.
* a question, and words no rule could read, commit to nothing.
* a counterfactual commits to its condition not being so; what would have
  followed is kept whole.
* "because", "so that", "when", "after", "as" commit to both statements they
  join; "in order that" commits to the main one and puts the aim in an
  account of its own; "before" and "until" commit to the main one only.

## Statements not meant literally

Grammar cannot tell "I am the door" from "I am his brother". Where the
outside notes carried on a reading mark a metaphor, a metaphor carried over
several verses, a personification, a hyperbole or irony, and quote the words
in the original, a statement built on those words is kept apart: it is the
same statement with a mark, and a marked statement and an unmarked one are
never the same statement. So "I am the door" and "every door is of wood" do
not give "I am of wood", while two sentences that use the same figure of the
same things still meet. There is one mark, whatever the kind of figure: the
notes may call the same figure a metaphor in one verse and a metaphor carried
over several verses in the next. The notes' other kinds (idiom, euphemism, metonymy,
synecdoche, litotes, apostrophe) are conventional ways of speaking: they are
reported with every conclusion that rests on such a sentence, and the
statement is used as read. So are marks whose words were found only through
English glosses, or not found.

A statement counts as built on a marked word when the word is its verb
(other than a verb that only joins, such as "to be") or the head word of any
of its participants, and so does an identification ("Christ, the
firstfruits") when the marked word heads either side; a marked identification
never makes two names stand for each other. Participants count because a
figure is most often carried by a noun, and the noun is what the notes quote
at every place: "does not come to the light" and "comes to the light" are
marked on "light" in both verses, on "comes" in one. Where the marked word is one that
is read as a variable ("all", "anything", "whoever"), every statement about
that variable is built on it: "the one who plants is not anything", with
"anything" marked as an overstatement, does not deny that he is a fellow
worker.

The same forms go to an outside prover with their quantifiers intact
(`TextLogic.Reason.Export`), so what this module leaves on the table can
still be found there.
-/

namespace TextLogic

instance {α : Type} : Inhabited (PForm α) := ⟨.tt⟩

namespace Reason

/-- A statement with no variable in it, in some account. -/
structure GAtom where
  /-- The account it belongs to, outermost first. Empty for the text itself. -/
  ctx : List String
  pred : String
  time : String
  /-- Role and participant, sorted. -/
  args : List (String × String)
  /-- Empty for a statement read as it stands; otherwise the kind of figure
  of speech the outside notes mark on the words it is built on. -/
  fig : String := ""
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace GAtom

def render (a : GAtom) : String :=
  let core :=
    if a.pred == "=" then " = ".intercalate (a.args.map fun g => g.2)
    else if a.pred.startsWith "[" then
      a.pred ++ " " ++ " ".intercalate (a.args.map fun g => g.2)
    else
      a.pred ++ "[" ++ a.time ++ "](" ++ ", ".intercalate (a.args.map fun g => g.1 ++ "=" ++ g.2) ++ ")"
  let marked := if a.fig == "" then core else core ++ " {not literal}"
  if a.ctx.isEmpty then marked else marked ++ "  in " ++ " > ".intercalate a.ctx

/-- A statement kept whole instead of being taken apart. -/
def isWhole (a : GAtom) : Bool := a.pred.startsWith "["

end GAtom

def sortArgs (args : List (String × String)) : List (String × String) :=
  let lt (a b : String × String) : Bool :=
    decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))
  (args.toArray.qsort lt).toList.eraseDups

/-- The statement of an atom in an account. A participant nobody names ("_")
adds nothing and is left out. -/
def gatom (ctx : List String) (a : Atom) : GAtom :=
  { ctx := ctx, pred := a.pred, time := a.time.render
    args := sortArgs ((a.args.filter fun g => g.term != .ent ["_"]).map fun g =>
      (g.role, g.term.render)) }

def wholeAtom (ctx : List String) (kind text : String) : GAtom :=
  { ctx := ctx, pred := "[" ++ kind ++ "]", time := "", args := [("text", text)] }

/-- Kinds of figure that change what is claimed. A statement built on words
marked with one of these is kept apart from the literal statements. -/
def apartKinds : List String := ["metaphor", "exmetaphor", "personification", "hyperbole", "irony"]

/-- Verbs that only join a subject to what is said of it. -/
def linkingVerbs : List String := ["εἰμί", "γίνομαι", "ὑπάρχω", "הָיָה", "הֲוָה"]

def termHead : Term → Option String
  | .ent (h :: _) => some h
  | _ => none

/-- The mark a statement carries when it is not meant literally. -/
def notLiteral : String := "figure"

/-- The kind of figure marked on the words a statement is built on, or "".
`apart` lists kind and lemma of the marked words of its sentence, and kind
and `?id` of marked words that are read as variables. The words a statement
is built on are its verb, unless that only joins, and the head word of each
participant. -/
def figKindOf (apart : List (String × String)) (a : Atom) : String :=
  if apart.isEmpty then ""
  else
    let said : List String :=
      (if linkingVerbs.contains a.pred then [] else [a.pred]) ++
        a.args.filterMap fun g => termHead g.term
    let vars : List String := a.args.filterMap fun g =>
      match g.term with
      | .var n => some ("?" ++ n)
      | _ => none
    match apart.find? (fun m => said.contains m.2) with
    | some m => m.1
    | none =>
      match apart.find? (fun m => vars.contains m.2) with
      | some m => m.1
      | none => ""

/-- The mark of a statement: `notLiteral` when it is built on a marked word,
otherwise "". -/
def figOf (apart : List (String × String)) (a : Atom) : String :=
  if figKindOf apart a == "" then "" else notLiteral

def hasVar (x : String) (a : Atom) : Bool := a.args.any fun g => g.term == .var x

def substAtom (x : String) (t : Term) (a : Atom) : Atom :=
  { a with args := a.args.map fun g => if g.term == .var x then { g with term := t } else g }

/-- The atoms of a form that speak of the variable `x`. -/
def atomsWith (x : String) : Form → List Atom
  | .atom a => if hasVar x a then [a] else []
  | .neg φ => atomsWith x φ
  | .and φ ψ => atomsWith x φ ++ atomsWith x ψ
  | .or φ ψ => atomsWith x φ ++ atomsWith x ψ
  | .cond _ φ ψ => atomsWith x φ ++ atomsWith x ψ
  | .link _ φ ψ => atomsWith x φ ++ atomsWith x ψ
  | .all _ r b => atomsWith x r ++ atomsWith x b
  | .ex _ r b => atomsWith x r ++ atomsWith x b
  | .gen _ r b => atomsWith x r ++ atomsWith x b
  | .modal _ φ => atomsWith x φ
  | .att _ e _ φ => (if hasVar x e then [e] else []) ++ atomsWith x φ
  | .ask _ φ => atomsWith x φ
  | _ => []

/-- The kind of figure marked on the head word of either side of an
identification, or "". -/
def figKindOfEq (apart : List (String × String)) (s t : Term) : String :=
  let heads := (termHead s).toList ++ (termHead t).toList
  match apart.find? (fun m => heads.contains m.2) with
  | some m => m.1
  | none => ""

def figOfEq (apart : List (String × String)) (s t : Term) : String :=
  if figKindOfEq apart s t == "" then "" else notLiteral

def eqForm (ctx : List String) (s t : Term) (fig : String := "") : PForm GAtom :=
  let a := s.render
  let b := t.render
  if a == b then .tt
  else
    .atom { ctx := ctx, pred := "=", time := "", fig := fig
            args := if decide (a < b) then [("a", a), ("b", b)] else [("a", b), ("b", a)] }

/-- The account that holds what someone says, knows, thinks, wants or swears. -/
def attTag : AttClass → String
  | .speech => "say"
  | .factive => "know"
  | .belief => "think"
  | .desire => "want"
  | .oath => "swear"
  | .other => "hold"

/-- The account that holds what is commanded, wished, necessary or aimed at.
"May", "can" and "possibly" open no account: two things may each be allowed
without both being done. -/
def modalTag : Modality → Option String
  | .obligation => some "must"
  | .volition => some "wish"
  | .necessity => some "necessary"
  | .purpose => some "aim"
  | _ => none

def termEnts (t : Term) : List Term :=
  match t with
  | .ent k => if k == ["_"] then [] else [t]
  | _ => []

def atomEnts (a : Atom) : List Term := a.args.flatMap fun g => termEnts g.term

/-- Things named in a form. -/
def entTerms (contentOnly : Bool) : Form → List Term
  | .atom a =>
    if contentOnly && ["mention", "address"].contains a.pred then [] else atomEnts a
  | .neg φ | .modal _ φ => entTerms contentOnly φ
  | .and φ ψ | .or φ ψ | .cond _ φ ψ | .link _ φ ψ | .all _ φ ψ | .ex _ φ ψ =>
    entTerms contentOnly φ ++ entTerms contentOnly ψ
  | .gen _ _ _ => []
  | .eq s t => termEnts s ++ termEnts t
  | .att cls e h φ =>
    (if contentOnly && cls == .speech then [] else atomEnts e ++ termEnts h) ++ entTerms contentOnly φ
  | .ask _ _ => []
  | _ => []

/-- The name given to "some X" where the form commits to there being one. -/
def witness (x sfx : String) : Term := .ent ["some:" ++ x ++ sfx]

/-- Names of the witnesses a form brings in at the top level (not under a
statement about "every ..."). `pos` is false under a negative. -/
def witnesses (pos : Bool) : Form → List Term
  | .neg φ => witnesses (!pos) φ
  | .and φ ψ => witnesses pos φ ++ witnesses pos ψ
  | .or φ ψ => witnesses pos φ ++ witnesses pos ψ
  | .cond k φ ψ =>
    (match k with
     | .concessive => witnesses pos ψ
     | .counterfactual => witnesses (!pos) φ
     | _ => witnesses (!pos) φ ++ witnesses pos ψ)
  | .link _ φ ψ => witnesses pos φ ++ witnesses pos ψ
  | .all x r b => if pos then [] else witness x "" :: (witnesses true r ++ witnesses false b)
  | .ex x r b => if pos then witness x "" :: (witnesses true r ++ witnesses true b) else []
  | .modal m φ => if (modalTag m).isSome then witnesses pos φ else []
  | .att _ _ _ φ => witnesses pos φ
  | _ => []

/-- "If nothing in particular, then q" is q. An "all" with no restriction,
applied to one thing, is then a plain statement about that thing: something
the sentence says, not something derived from it. -/
def gImp (p q : PForm GAtom) : PForm GAtom :=
  match p with
  | .tt => q
  | _ => .imp p q

structure GroundCfg where
  /-- What a statement about "every ..." is applied to. -/
  domain : List Term := []
  discourseOnly : List Term := []
  /-- Read "X characteristically is Y" as "every X is Y". -/
  genericsAsRules : Bool := false
  /-- Kind and lemma of the words of the sentence being read that the notes
  mark as not meant literally, and kind and `?id` of the marked words that
  are read as variables. -/
  apart : List (String × String) := []
  /-- Statements about a marked variable, as they stand once the variable has
  been replaced by what it is applied to, each with the kind of its mark. -/
  figAtoms : List (Atom × String) := []

/-- Going under a quantifier: `x` is replaced by `t` in `within`. If `x` is a
marked word, the statements about it are remembered as they will stand. -/
def GroundCfg.bind (cfg : GroundCfg) (x : String) (t : Term) (within : List Form) : GroundCfg :=
  let carried := cfg.figAtoms.map fun m => (substAtom x t m.1, m.2)
  match cfg.apart.find? (fun m => m.2 == "?" ++ x) with
  | some m =>
    { cfg with figAtoms := ((within.flatMap (atomsWith x)).map fun a => (substAtom x t a, m.1)) ++
        carried }
  | none => if cfg.figAtoms.isEmpty then cfg else { cfg with figAtoms := carried }

/-- The statement of an atom of a sentence, with the mark of its figure. -/
def gatomIn (cfg : GroundCfg) (ctx : List String) (a : Atom) : GAtom :=
  let k := figOf cfg.apart a
  let k := if k != "" then k else
    match cfg.figAtoms.find? (fun m => m.1 == a) with
    | some _ => notLiteral
    | none => ""
  { gatom ctx a with fig := k }

/-- A bare universal ranges over things spoken of. The same guard is used
in first-order export. No assumption that distinct spellings are unequal. -/
def restrictBare (excluded : List Term) (x : String) (r : Form) : Form :=
  if r != .tt then r else Form.conj (excluded.map fun t => .neg (.eq (.var x) t))

/-- The statement of a form in an account. `pos` says whether the form is
asserted (true) or stands under a negative, in a condition, or is what is to
be proved (false). `sfx` keeps witnesses apart when a statement about "every
..." is applied to several things. -/
partial def ground (cfg : GroundCfg) (ctx : List String) (pos : Bool) (sfx : String) :
    Form → PForm GAtom
  | .atom a => if a.pred == "" then .tt else .atom (gatomIn cfg ctx a)
  | .tt => .tt
  | .ff => .ff
  | .neg φ => .neg (ground cfg ctx (!pos) sfx φ)
  | .and φ ψ => .and (ground cfg ctx pos sfx φ) (ground cfg ctx pos sfx ψ)
  | .or φ ψ => .or (ground cfg ctx pos sfx φ) (ground cfg ctx pos sfx ψ)
  | .cond k p q =>
    (match k with
     | .concessive => ground cfg ctx pos sfx q
     | .counterfactual =>
       .and (.neg (ground cfg ctx (!pos) sfx p))
         (.atom (wholeAtom ctx "if it were so" (Form.cond k p q).render))
     | _ => .imp (ground cfg ctx (!pos) sfx p) (ground cfg ctx pos sfx q))
  | .all x r b =>
    let dom := if r == .tt then cfg.domain.filter (fun t => !cfg.discourseOnly.contains t)
               else cfg.domain
    let r := restrictBare cfg.discourseOnly x r
    if pos then
      PForm.conj (dom.map fun t =>
        let s := sfx ++ "@" ++ t.render
        let cfg := cfg.bind x t [r, b]
        gImp (ground cfg ctx false s (r.substTerm (.var x) t))
          (ground cfg ctx true s (b.substTerm (.var x) t)))
    else
      let c := witness x sfx
      let cfg := cfg.bind x c [r, b]
      .imp (ground cfg ctx true sfx (r.substTerm (.var x) c))
        (ground cfg ctx false sfx (b.substTerm (.var x) c))
  | .ex x r b =>
    if pos then
      let c := witness x sfx
      let cfg := cfg.bind x c [r, b]
      .and (ground cfg ctx true sfx (r.substTerm (.var x) c))
        (ground cfg ctx true sfx (b.substTerm (.var x) c))
    else
      (cfg.domain.map fun t =>
        let s := sfx ++ "@" ++ t.render
        let cfg := cfg.bind x t [r, b]
        PForm.and (ground cfg ctx false s (r.substTerm (.var x) t))
          (ground cfg ctx false s (b.substTerm (.var x) t))).foldr PForm.or .ff
  | .gen x r b =>
    if cfg.genericsAsRules then ground cfg ctx pos sfx (.all x r b)
    else .atom (wholeAtom ctx "characteristically" (Form.gen x r b).render)
  | .eq s t => eqForm ctx s t (figOfEq cfg.apart s t)
  | .modal m φ =>
    (match modalTag m with
     | some tag => ground cfg (ctx ++ [tag]) pos sfx φ
     | none => .atom (wholeAtom ctx m.render φ.render))
  | .att cls e h content =>
    let inner := ground cfg (ctx ++ [attTag cls ++ ":" ++ h.render]) pos sfx content
    let event : PForm GAtom := if e.pred == "" then .tt else .atom (gatomIn cfg ctx e)
    let base := PForm.and event inner
    -- what is known or seen to be so is so for whoever reports it
    if cls == .factive then .and base (ground cfg ctx pos sfx content) else base
  | .ask _ _ => if pos then .tt else .ff
  | .link k dep main =>
    let m := ground cfg ctx pos sfx main
    let rel : PForm GAtom :=
      .atom (wholeAtom ctx k.render (main.render ++ "  //  " ++ dep.render))
    let d : PForm GAtom :=
      if k.assertsDep then ground cfg ctx pos sfx dep
      else if k == .aim then ground cfg (ctx ++ ["aim"]) pos sfx dep
      else .tt
    .and m (.and d rel)
  | .unread _ _ => if pos then .tt else .ff

/-- One thing the passage commits someone to, or one declared bridge. -/
structure Premise where
  /-- "S3 1CO 15:13", "S3.2 ...", "B-ARG-DROP", ... -/
  label : String
  /-- "text", "background" or "bridge". -/
  kind : String
  /-- The sentence it comes from, or what the bridge says. -/
  note : String
  form : PForm GAtom
  /-- Position of its sentence in the passage, from 1. A bridge has 0. -/
  sent : Nat := 0
  deriving Repr, Inhabited

def flattenAnd {α : Type} : PForm α → List (PForm α)
  | .and φ ψ => flattenAnd φ ++ flattenAnd ψ
  | .tt => []
  | φ => [φ]

structure Options where
  genericsAsRules : Bool := false
  /-- Holders whose statements also count as the account they are reported
  in: `"say:Ἰησοῦς"`, or `"*"` for every speaker. -/
  trusted : List String := []
  /-- Read every statement as it stands, whatever the notes mark. -/
  literal : Bool := false
  deriving Repr, Inhabited

/-- Kind and lemma of the words of a sentence that the notes mark as not
meant literally, and quote in the original. -/
def apartMarks (opts : Options) (r : Reading) : List (String × String) :=
  if opts.literal then []
  else
    (r.figures.filterMap fun f =>
      if f.2.2 == "quote" && apartKinds.contains f.1 then some (f.1, f.2.1) else none) ++
    r.figureWords.filterMap fun f =>
      if apartKinds.contains f.1 then some (f.1, "?" ++ f.2) else none

def apartAtom (apart : List (String × String)) (a : Atom) : List (String × String) :=
  let k := figKindOf apart a
  if k == "" || a.pred == "" then [] else [(a.render, k)]

/-- The statements of a form that are kept apart as not meant literally, as
the sentence words them (a statement about "every ..." once, not once for
each thing it is applied to), each with the kind of figure. -/
def apartIn (apart : List (String × String)) : Form → List (String × String)
  | .atom a => apartAtom apart a
  | .neg φ => apartIn apart φ
  | .and φ ψ => apartIn apart φ ++ apartIn apart ψ
  | .or φ ψ => apartIn apart φ ++ apartIn apart ψ
  | .cond _ φ ψ => apartIn apart φ ++ apartIn apart ψ
  | .link _ φ ψ => apartIn apart φ ++ apartIn apart ψ
  | .all _ r b => apartIn apart r ++ apartIn apart b
  | .ex _ r b => apartIn apart r ++ apartIn apart b
  | .gen _ r b => apartIn apart r ++ apartIn apart b
  | .eq s t =>
    let k := figKindOfEq apart s t
    if k == "" || s == t then [] else [(s.render ++ " = " ++ t.render, k)]
  | .modal _ φ => apartIn apart φ
  | .att _ e _ φ => apartAtom apart e ++ apartIn apart φ
  | .ask _ φ => apartIn apart φ
  | _ => []

def namesAll (a : Atom) : Bool :=
  a.pred != "" && a.args.all fun g =>
    match g.term with
    | .var _ => false
    | _ => true

/-- The statements of a form as the sentence words them and with every
participant named. What a statement about "every ..." gives when it is
applied to each thing the passage names is not among them. -/
def writtenAtoms : Form → List Atom
  | .atom a => if namesAll a then [a] else []
  | .neg φ => writtenAtoms φ
  | .and φ ψ => writtenAtoms φ ++ writtenAtoms ψ
  | .or φ ψ => writtenAtoms φ ++ writtenAtoms ψ
  | .cond _ φ ψ => writtenAtoms φ ++ writtenAtoms ψ
  | .link _ φ ψ => writtenAtoms φ ++ writtenAtoms ψ
  | .all _ r b => writtenAtoms r ++ writtenAtoms b
  | .ex _ r b => writtenAtoms r ++ writtenAtoms b
  | .gen _ r b => writtenAtoms r ++ writtenAtoms b
  | .modal _ φ => writtenAtoms φ
  | .att _ e _ φ => (if namesAll e then [e] else []) ++ writtenAtoms φ
  | .ask _ φ => writtenAtoms φ
  | _ => []

/-- How the statements of one sentence are read. -/
def cfgFor (opts : Options) (domain : List Term) (r : Reading) : GroundCfg :=
  { domain := domain, genericsAsRules := opts.genericsAsRules, apart := apartMarks opts r }

/-- Names the quotation data uses for a speaker, matched to the name the
grammar gives the same speaker where a sentence has both. -/
def aliases (rs : List Reading) : List (String × String) :=
  rs.foldl (fun acc r =>
    let fromCarried : List (String × String) := match r.speaker with
      | some (_, h) => if r.qspeaker != "" then [(r.qspeaker, h.render)] else []
      | none => []
    let found := fromCarried ++ r.named.map fun p => (p.1, p.2.render)
    found.foldl (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else p :: acc) acc) []

/-- The account a sentence belongs to: the text's own, or that of whoever is
speaking where the sentence stands inside a quotation. A saying whose speaker
is not known at some level keeps a place for him ("say:?"). -/
def readingCtx (al : List (String × String)) (r : Reading) : List String :=
  let who : String := match r.speaker with
    | some (_, h) => h.render
    | none =>
      if r.qspeaker == "" then "?"
      else match al.find? (fun p => p.1 == r.qspeaker) with
        | some p => p.2
        | none => "@" ++ r.qspeaker
  let depth := if r.qdepth ≥ 2 then r.qdepth - 1 else if r.speaker.isSome then 1 else 0
  if !r.speechPath.isEmpty then
    r.speechPath.map fun h =>
      let resolved := al.find? fun p => "@" ++ p.1 == h
      "say:" ++ (resolved.map Prod.snd).getD h
  else if depth == 0 then [] else List.replicate (depth - 1) "say:?" ++ ["say:" ++ who]

def sentenceLabel (i : Nat) (r : Reading) : String :=
  "S" ++ toString (i + 1) ++ " " ++ " ".intercalate r.refs

/-- What the passage names, and the witnesses its statements bring in: as
premises, and (for the main form of each sentence) as something to be shown. -/
def domainOf (rs : List Reading) : List Term :=
  let named := rs.flatMap fun r =>
    (r.form :: r.background).flatMap (entTerms false) ++
      (match r.speaker with
       | some (_, h) => termEnts h
       | none => [])
  let wit := rs.flatMap fun r =>
    (r.form :: r.background).flatMap (witnesses true) ++ witnesses false r.form
  (named ++ wit).eraseDups

def discourseTerms (rs : List Reading) : List Term :=
  let content := rs.flatMap fun r => (r.form :: r.background).flatMap (entTerms true)
  (domainOf rs).filter fun t =>
    let name := t.render
    name.startsWith "event:" || (!name.startsWith "some:" && !content.contains t)

/-- The premises a list of readings gives, each top-level part on its own so
that a proof can name exactly the parts it uses. -/
def textPremises (opts : Options) (rs : List Reading) : List Premise :=
  let al := aliases rs
  let dom := domainOf rs
  let excluded := discourseTerms rs
  let indexed := (List.range rs.length).zip rs
  indexed.flatMap fun (i, r) =>
    let cfg := { cfgFor opts dom r with discourseOnly := excluded }
    let ctx := readingCtx al r
    let label := sentenceLabel i r
    let parts (kind tag : String) (φ : Form) : List Premise :=
      let gs := flattenAnd (ground cfg ctx true "" φ)
      let many := gs.length > 1
      ((List.range gs.length).zip gs).map fun (j, g) =>
        { label := label ++ tag ++ (if many then "." ++ toString (j + 1) else "")
          kind := kind, note := φ.render, form := g, sent := i + 1 }
    parts "text" "" r.form ++
      (((List.range r.background.length).zip r.background).flatMap fun (j, φ) =>
        parts "background" (" +" ++ toString (j + 1)) φ)

/-! ## Bridges -/

/-- An absent patient, predicate complement, participant or temporal frame
can be anaphoric. Project only source adjuncts of lexical events. A copula
with a source complement expresses origin, so retains its full frame. -/
def frameRoles (pred : String) (args : List (String × String)) : List String :=
  (sortArgs args).filterMap fun (role,value) =>
    -- Deictic now can also mark a discourse transition. It does not
    -- introduce a distinct then, year or participant.
    if role == "adv" && ["νυνί","νῦν"].contains value then none
    else if !linkingVerbs.contains pred && ["ἐκ","ἀπό","מִן"].contains role then none else some role

def subsetArgs (pred : String) (small big : List (String × String)) : Bool :=
  small.all big.contains && frameRoles pred small == frameRoles pred big

/-- A statement that names more participants entails the one that names
fewer: "raised from the dead now" entails "raised". -/
def argDropBridges (atoms : List GAtom) : List Premise :=
  let groups : Std.HashMap (List String × String × String × String) (List GAtom) :=
    atoms.foldl (fun m a =>
      if a.isWhole || a.pred == "=" then m
      else
        let k := (a.ctx, a.pred, a.time, a.fig)
        m.insert k (a :: m.getD k [])) {}
  groups.toList.flatMap fun (_, as) =>
    let maxArgs := as.foldl (fun n a => max n a.args.length) 0
    let smaller := as.filter fun a => a.args.length < maxArgs
    as.flatMap fun big =>
      smaller.filterMap fun small =>
        if small.args != big.args && small.args.length < big.args.length &&
            subsetArgs big.pred small.args big.args then
          some { label := "B-ARG-DROP", kind := "bridge"
                 note := big.render ++ "  entails  " ++ small.render
                 form := .imp (.atom big) (.atom small) }
        else none

/-- What has happened and stands, happened: a statement in the perfect
entails the same statement in the past, and the one that names fewer
participants. Nothing runs the other way: that something happened does not
say that it still stands. -/
def timeBridges (atoms : List GAtom) : List Premise :=
  let groups : Std.HashMap (List String × String × String) (List GAtom) :=
    atoms.foldl (fun m a =>
      if a.isWhole || a.pred == "=" || !(a.time == "perf" || a.time == "past") then m
      else
        let k := (a.ctx, a.pred, a.fig)
        m.insert k (a :: m.getD k [])) {}
  groups.toList.flatMap fun (_, as) =>
    as.flatMap fun done =>
      if done.time != "perf" then []
      else as.filterMap fun was =>
        if was.time == "past" && subsetArgs done.pred was.args done.args then
          some { label := "B-TIME", kind := "bridge"
                 note := done.render ++ "  entails  " ++ was.render
                 form := .imp (.atom done) (.atom was) }
        else none

/-- Take one trusted holder out of the account of a statement, at each place
he stands in it. -/
def trustSteps (trusted : List String) (a : GAtom) : List GAtom :=
  let n := a.ctx.length
  (List.range n).filterMap fun i =>
    match a.ctx[i]? with
    | some h =>
      if trusted.contains h || (trusted.contains "*" && h.startsWith "say:") then
        some { a with ctx := a.ctx.take i ++ a.ctx.drop (i + 1) }
      else none
    | none => none

/-- "What X says is so." An account is read as how things stand according to
its holder, so trusting him is taking his account and the account that
reports him to agree on every statement: what he affirms holds there, and
what he denies does not. Declared by the caller, never assumed. -/
partial def trustBridges (trusted : List String) (atoms : List GAtom) : List Premise :=
  if trusted.isEmpty then []
  else
    let rec go (todo : List GAtom) (seen : Std.HashMap GAtom Unit) (acc : List Premise) :
        List Premise :=
      match todo with
      | [] => acc
      | a :: rest =>
        if seen.contains a then go rest seen acc
        else
          let outs := trustSteps trusted a
          let ps : List Premise := outs.map fun b =>
            { label := "B-TRUST", kind := "bridge"
              note := "trusted: " ++ a.render ++ "  stands or falls with  " ++ b.render
              form := .and (.imp (.atom a) (.atom b)) (.imp (.atom b) (.atom a)) }
          go (outs ++ rest) (seen.insert a ()) (ps ++ acc)
    go atoms {} []

/-- Classes of names the passage identifies, per account, from the premises
that are identities by themselves. Each class comes with the identities that
make it. -/
def equalClasses (ps : List Premise) : List (List String × List String × List GAtom) :=
  let eqs : List GAtom := ps.filterMap fun p =>
    match p.form with
    | .atom a => if a.pred == "=" && a.fig == "" then some a else none
    | _ => none
  let merge (acc : List (List String × List String × List GAtom)) (e : GAtom) :=
    let names := e.args.map fun g => g.2
    let (hit, miss) := acc.partition fun c => c.1 == e.ctx && names.any c.2.1.contains
    let members := (names ++ hit.flatMap fun c => c.2.1).eraseDups
    let used := e :: hit.flatMap fun c => c.2.2
    (e.ctx, members, used) :: miss
  eqs.foldl merge []

/-- What is said of one name holds of every name the passage identifies with
it. The bridge lists the identities it rests on. -/
def equalityBridges (ps : List Premise) (atoms : List GAtom) : List Premise :=
  (equalClasses ps).flatMap fun (ctx, members, used) =>
    let sorted := (members.toArray.qsort fun a b => decide (a < b)).toList
    match sorted with
    | [] => []
    | rep :: _ =>
      let given : PForm GAtom := PForm.conj (used.map PForm.atom)
      atoms.filterMap fun a =>
        if a.ctx != ctx || a.pred == "=" || a.isWhole then none
        else if a.args.any (fun g => g.2 != rep && members.contains g.2) then
          let b : GAtom :=
            { a with args := sortArgs (a.args.map fun g =>
                if members.contains g.2 then (g.1, rep) else g) }
          some { label := "B-SAME", kind := "bridge"
                 note := a.render ++ "  is the same statement as  " ++ b.render
                 form := .imp given (.and (.imp (.atom a) (.atom b)) (.imp (.atom b) (.atom a))) }
        else none

/-- Atoms of a list of formulas, without repeats. -/
def atomsOf (fs : List (PForm GAtom)) : List GAtom :=
  let set : Std.HashMap GAtom Unit :=
    fs.foldl (fun m f => (PForm.collect f []).foldl (fun m a => m.insert a ()) m) {}
  set.toList.map fun kv => kv.1

/-- The text's premises with every bridge that applies to them and to the
extra formulas the caller is going to ask about. -/
def withBridges (opts : Options) (text : List Premise) (extra : List (PForm GAtom)) :
    List Premise :=
  let atoms0 := atomsOf (text.map (fun p => p.form) ++ extra)
  let trust := trustBridges opts.trusted atoms0
  let atoms1 := atomsOf (trust.map (fun p => p.form) ++ atoms0.map PForm.atom)
  let same := equalityBridges text atoms1
  let atoms2 := atomsOf (same.map (fun p => p.form) ++ atoms1.map PForm.atom)
  text ++ trust ++ same ++ argDropBridges atoms2 ++ timeBridges atoms2

end Reason

end TextLogic
