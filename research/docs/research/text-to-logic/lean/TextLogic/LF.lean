/-!
# The logical form language

This is the target of the grammar-to-logic rules: what a clause is taken to
say, written so that a machine can reason with it and a reader can check it
against the text.

Design points:

* **Predicates come from the text.** An atom is a lemma applied to arguments.
  No doctrinal vocabulary appears here. Doctrinal terms are defined later, in
  terms of these atoms, as explicit bridge premises.
* **Arguments are role-labeled.** Roles are the ones the source gives (`A0`,
  `A1` from semantic frames; `s`, `o`, `p` from syntax; a preposition's lemma
  for a prepositional phrase).
* **Time is part of the atom**, because "was raised" and "will be raised" are
  different claims. Which time a verb form refers to in its context is decided
  by `TextLogic.Context.Time`.
* **Speech and attitude are operators.** "Some say that p" never contains a
  bare `p`; it contains `att speech "λέγω" some p`.
* **Open questions are parameters, not guesses.** Where the grammar licenses
  more than one reading, the interpreter reports a choice point with every
  licensed option, and the form shown is the reading under the stated choice.
* **Nothing is dropped silently.** Material no rule could read becomes an
  `unread` node that lists the source words.
-/

namespace TextLogic

/-- When the described situation holds, relative to the moment of speaking. -/
inductive TimeRef where
  | past | present | future
  /-- A completed event whose result holds at the moment of speaking (the Greek
  perfect, "has been raised"). It entails the past event. -/
  | result
  /-- Holds in general, with no anchor in time (proverbs, definitions). -/
  | timeless
  | unspecified
  deriving DecidableEq, Repr, Inhabited

/-- Who or what a predicate is about. An entity key is a list of source
lemmas and ids: the head first, then what restricts it. -/
inductive Term where
  | ent (key : List String)
  /-- A variable bound by a quantifier. -/
  | var (name : String)
  deriving DecidableEq, Repr, Inhabited

structure Arg where
  role : String
  term : Term
  deriving DecidableEq, Repr, Inhabited

structure Atom where
  pred : String
  args : List Arg
  time : TimeRef
  deriving DecidableEq, Repr, Inhabited

/-- Kinds of conditional sentence the grammar distinguishes. -/
inductive CondKind where
  /-- The condition is put as a real possibility or as the case (Greek εἰ with
  the indicative; Hebrew אִם with a finite verb). -/
  | real
  /-- A general or future contingency (Greek ἐάν or ὅταν with the subjunctive;
  Hebrew case law with כִּי). -/
  | general
  /-- The condition is presented as not the case (Greek εἰ with a past tense
  and ἄν; Hebrew לוּ, לוּלֵי). -/
  | counterfactual
  /-- "Even if", "although". -/
  | concessive
  deriving DecidableEq, Repr, Inhabited

inductive Modality where
  /-- What the addressee is told to do. -/
  | obligation
  | permission
  | ability
  | necessity
  | possibility
  /-- What a speaker wishes or wills. -/
  | volition
  /-- The aim of an action. An aim is stated, not asserted to come about. -/
  | purpose
  deriving DecidableEq, Repr, Inhabited

/-- How a verb that takes a clause relates its subject to that clause. -/
inductive AttClass where
  /-- Saying, writing, proclaiming: the subject is committed, the writer is not. -/
  | speech
  /-- Knowing, seeing that, remembering: the writer is committed too. -/
  | factive
  /-- Thinking, believing, supposing: nobody but the subject is committed. -/
  | belief
  /-- Wanting, hoping, fearing, asking for. -/
  | desire
  /-- Swearing and promising: the subject binds himself to the content. -/
  | oath
  /-- A verb with a clause argument that fits none of the classes above. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- How a dependent statement stands to the statement it depends on. -/
inductive LinkKind where
  /-- The dependent statement is given as the ground of the main one. -/
  | reason
  /-- The dependent statement is given as what the main one leads to. -/
  | result
  /-- The dependent statement is what the main one aims at. -/
  | aim
  /-- The main statement holds at the time of the dependent one. -/
  | time
  /-- The main statement holds before the dependent one comes about. -/
  | before
  /-- The main statement holds after the dependent one. -/
  | after
  /-- The main statement holds up to the point of the dependent one. -/
  | until
  /-- The main statement holds in the way the dependent one does. -/
  | like
  /-- A specification of the respect in which a comparison holds. -/
  | respect
  deriving DecidableEq, Repr, Inhabited

/-- Whether a writer who uses the link is committed to the dependent
statement too. "Because", "so that" (of a result), "when", "after" and "as"
present it as so. "In order that", "before" and "until" do not. -/
def LinkKind.assertsDep : LinkKind → Bool
  | .reason | .result | .time | .after | .like | .respect => true
  | .aim | .before | .until => false

/-- Logical forms. -/
inductive Form where
  | atom (a : Atom)
  | tt
  | ff
  | neg (φ : Form)
  | and (φ ψ : Form)
  | or (φ ψ : Form)
  | cond (kind : CondKind) (antecedent consequent : Form)
  /-- Every `x` satisfying `restr` satisfies `body`. -/
  | all (x : String) (restr body : Form)
  /-- Some `x` satisfying `restr` satisfies `body`. -/
  | ex (x : String) (restr body : Form)
  /-- Things satisfying `restr` characteristically satisfy `body`. A generic
  statement tolerates exceptions; it is not a universal. -/
  | gen (x : String) (restr body : Form)
  | eq (s t : Term)
  | modal (m : Modality) (φ : Form)
  /-- A saying, knowing, thinking, wanting or swearing. `event` is the act
  itself with all its participants; `holder` is the one whose content it is. -/
  | att (cls : AttClass) (event : Atom) (holder : Term) (content : Form)
  /-- A question. With an empty `x` it asks whether `φ`; otherwise it asks
  which `x` satisfy `φ`. A question commits its speaker to nothing. -/
  | ask (x : String) (φ : Form)
  /-- Two statements the text itself relates: `main` because of, with the
  result, with the aim, at the time, before, after, until or in the way of
  `dep`. The writer asserts `main`, and asserts `dep` when
  `LinkKind.assertsDep` says so. -/
  | link (kind : LinkKind) (dep main : Form)
  /-- Source material no rule could read. -/
  | unread (note : String) (words : List String)
  deriving DecidableEq, Repr, Inhabited

namespace Form

/-- Conjunction that drops trivial members. -/
def mkAnd : Form → Form → Form
  | tt, ψ => ψ
  | φ, tt => φ
  | φ, ψ => and φ ψ

def conj : List Form → Form
  | [] => tt
  | φ :: rest => mkAnd φ (conj rest)

def disj : List Form → Form
  | [] => ff
  | [φ] => φ
  | φ :: rest => or φ (disj rest)

/-- Remove one outer negation, if there is one. -/
def stripNeg : Form → Form
  | neg φ => φ
  | φ => φ

/-- The members of a top-level conjunction. -/
def conjuncts : Form → List Form
  | and φ ψ => conjuncts φ ++ conjuncts ψ
  | tt => []
  | φ => [φ]

/-- Number of source words left unread inside a form. -/
def unreadWords : Form → Nat
  | unread _ ws => ws.length
  | neg φ => unreadWords φ
  | and φ ψ => unreadWords φ + unreadWords ψ
  | or φ ψ => unreadWords φ + unreadWords ψ
  | cond _ φ ψ => unreadWords φ + unreadWords ψ
  | link _ φ ψ => unreadWords φ + unreadWords ψ
  | all _ r b => unreadWords r + unreadWords b
  | ex _ r b => unreadWords r + unreadWords b
  | gen _ r b => unreadWords r + unreadWords b
  | modal _ φ => unreadWords φ
  | att _ _ _ φ => unreadWords φ
  | ask _ φ => unreadWords φ
  | _ => 0

/-- The notes on material no rule could read, each with its word ids. -/
def unreads : Form → List (String × List String)
  | unread note ws => [(note, ws)]
  | neg φ => unreads φ
  | and φ ψ => unreads φ ++ unreads ψ
  | or φ ψ => unreads φ ++ unreads ψ
  | cond _ φ ψ => unreads φ ++ unreads ψ
  | link _ φ ψ => unreads φ ++ unreads ψ
  | all _ r b => unreads r ++ unreads b
  | ex _ r b => unreads r ++ unreads b
  | gen _ r b => unreads r ++ unreads b
  | modal _ φ => unreads φ
  | att _ _ _ φ => unreads φ
  | ask _ φ => unreads φ
  | _ => []

/-- Replace a term everywhere in a form. Used to instantiate a bound variable. -/
def substTerm (old new : Term) : Form → Form
  | atom a =>
    atom { a with args := a.args.map fun g => if g.term == old then { g with term := new } else g }
  | neg φ => neg (substTerm old new φ)
  | and φ ψ => and (substTerm old new φ) (substTerm old new ψ)
  | or φ ψ => or (substTerm old new φ) (substTerm old new ψ)
  | cond k φ ψ => cond k (substTerm old new φ) (substTerm old new ψ)
  | link k φ ψ => link k (substTerm old new φ) (substTerm old new ψ)
  | all x r b => all x (substTerm old new r) (substTerm old new b)
  | ex x r b => ex x (substTerm old new r) (substTerm old new b)
  | gen x r b => gen x (substTerm old new r) (substTerm old new b)
  | eq s t => eq (if s == old then new else s) (if t == old then new else t)
  | modal m φ => modal m (substTerm old new φ)
  | att c e h φ =>
    att c { e with args := e.args.map fun g => if g.term == old then { g with term := new } else g }
      (if h == old then new else h) (substTerm old new φ)
  | ask x φ => ask x (substTerm old new φ)
  | φ => φ

end Form

/-- Whether a term is the variable `x`. -/
def Term.isVar (x : String) : Term → Bool
  | .var y => x == y
  | _ => false

def Atom.mentions (x : String) (a : Atom) : Bool := a.args.any fun g => g.term.isVar x

/-- Variables of an atom that are not in `bound`. -/
def Atom.freeVars (a : Atom) (bound : List String) : List String :=
  a.args.filterMap fun g =>
    match g.term with
    | .var y => if bound.contains y then none else some y
    | _ => none

namespace Form

/-- Whether the variable `x` occurs in a form. -/
def mentions (x : String) : Form → Bool
  | atom a => a.mentions x
  | neg φ => mentions x φ
  | and φ ψ => mentions x φ || mentions x ψ
  | or φ ψ => mentions x φ || mentions x ψ
  | cond _ φ ψ => mentions x φ || mentions x ψ
  | link _ φ ψ => mentions x φ || mentions x ψ
  | all _ r b => mentions x r || mentions x b
  | ex _ r b => mentions x r || mentions x b
  | gen _ r b => mentions x r || mentions x b
  | eq s t => s.isVar x || t.isVar x
  | modal _ φ => mentions x φ
  | att _ e h φ => e.mentions x || h.isVar x || mentions x φ
  | ask _ φ => mentions x φ
  | _ => false

/-- Variables that occur without a quantifier or question binding them. -/
def freeVars : Form → List String → List String
  | atom a, bound => a.freeVars bound
  | neg φ, bound => freeVars φ bound
  | and φ ψ, bound => freeVars φ bound ++ freeVars ψ bound
  | or φ ψ, bound => freeVars φ bound ++ freeVars ψ bound
  | cond _ φ ψ, bound => freeVars φ bound ++ freeVars ψ bound
  | link _ φ ψ, bound => freeVars φ bound ++ freeVars ψ bound
  | all x r b, bound => freeVars r (x :: bound) ++ freeVars b (x :: bound)
  | ex x r b, bound => freeVars r (x :: bound) ++ freeVars b (x :: bound)
  | gen x r b, bound => freeVars r (x :: bound) ++ freeVars b (x :: bound)
  | eq s t, bound =>
    [s, t].filterMap fun u =>
      match u with
      | .var y => if bound.contains y then none else some y
      | _ => none
  | modal _ φ, bound => freeVars φ bound
  | att _ e h φ, bound =>
    let holder := match h with
      | .var x => if bound.contains x then [] else [x]
      | _ => []
    e.freeVars bound ++ holder ++ freeVars φ bound
  | ask x φ, bound => freeVars φ (x :: bound)
  | _, _ => []

end Form

/-! ## Rendering (for people; never used in a proof) -/

def TimeRef.render : TimeRef → String
  | .past => "past"
  | .present => "pres"
  | .future => "fut"
  | .result => "perf"
  | .timeless => "gnomic"
  | .unspecified => "-"

def Term.render : Term → String
  | .ent k => "/".intercalate k
  | .var x => "?" ++ x

def Atom.render (a : Atom) : String :=
  let args := ", ".intercalate (a.args.map fun g => g.role ++ "=" ++ g.term.render)
  a.pred ++ "[" ++ a.time.render ++ "](" ++ args ++ ")"

def CondKind.render : CondKind → String
  | .real => "IF"
  | .general => "WHENEVER"
  | .counterfactual => "IF-CONTRARY"
  | .concessive => "EVEN-IF"

def Modality.render : Modality → String
  | .obligation => "MUST"
  | .permission => "MAY"
  | .ability => "CAN"
  | .necessity => "NECESSARY"
  | .possibility => "POSSIBLE"
  | .volition => "WISH"
  | .purpose => "AIM"

def LinkKind.render : LinkKind → String
  | .reason => "BECAUSE"
  | .result => "WITH-RESULT"
  | .aim => "IN-ORDER-THAT"
  | .time => "WHEN"
  | .before => "BEFORE"
  | .after => "AFTER"
  | .until => "UNTIL"
  | .like => "AS"
  | .respect => "IN-RESPECT-OF"

def AttClass.render : AttClass → String
  | .speech => "SAY"
  | .factive => "KNOW"
  | .belief => "THINK"
  | .desire => "WANT"
  | .oath => "SWEAR"
  | .other => "REL"

def Form.render : Form → String
  | .atom a => a.render
  | .tt => "TRUE"
  | .ff => "FALSE"
  | .neg φ => "NOT " ++ φ.render
  | .and φ ψ => "(" ++ φ.render ++ " AND " ++ ψ.render ++ ")"
  | .or φ ψ => "(" ++ φ.render ++ " OR " ++ ψ.render ++ ")"
  | .cond k φ ψ => k.render ++ "(" ++ φ.render ++ " ; " ++ ψ.render ++ ")"
  | .link k φ ψ => "(" ++ ψ.render ++ " " ++ k.render ++ " " ++ φ.render ++ ")"
  | .all x r b => "ALL ?" ++ x ++ " [" ++ r.render ++ "] " ++ b.render
  | .ex x r b => "SOME ?" ++ x ++ " [" ++ r.render ++ "] " ++ b.render
  | .gen x r b => "GENERIC ?" ++ x ++ " [" ++ r.render ++ "] " ++ b.render
  | .eq s t => s.render ++ " = " ++ t.render
  | .modal m φ => m.render ++ "(" ++ φ.render ++ ")"
  | .att c e _ φ => c.render ++ ":" ++ e.render ++ "{" ++ φ.render ++ "}"
  | .ask x φ => (if x == "" then "WHETHER " else "WHICH ?" ++ x ++ " ") ++ φ.render
  | .unread note ws => "UNREAD<" ++ note ++ ":" ++ toString ws.length ++ ">"

end TextLogic
