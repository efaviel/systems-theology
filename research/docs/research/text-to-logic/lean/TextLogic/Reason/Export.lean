import TextLogic.Reason.Ground

/-!
# Export to outside provers

The readings of a passage as a first-order problem, written in SMT-LIB 2 (for
Z3, cvc5) and in TPTP FOF (for Vampire, E). Quantifiers stay quantifiers
here, so an outside prover can find what the grounding in
`TextLogic.Reason.Ground` leaves on the table, and its answers are an
independent check on ours.

## The encoding

Three kinds of things: `E` (what the text names), `V` (events and states) and
`C` (accounts).

* A statement `raise[perf](A1=Christ, ἐκ=dead)` in account `c` says that some
  event `v` is a raising in `c`, with Christ as its `A1` and the dead as its
  `ἐκ`:  `∃v. p(c, v) ∧ A1(v, Christ) ∧ ἐκ(v, dead)`. So a statement that
  names more participants entails the one that names fewer, with no bridge.
* Accounts are built from the text's own account `root`:
  `say(h, c)`, `know(h, c)`, `think(h, c)`, `want(h, c)`, `swear(h, c)`,
  `hold(h, c)` for a holder `h`, and `must(c)`, `wish(c)`, `necessary(c)`,
  `aim(c)`.
* A statement kept whole (a generic, "may", a link between two statements) is
  a predicate of its account and of the bound variables it mentions.
* Trusting a holder is an axiom: `say(h, c)` and `c` agree on every
  statement.
* A statement the notes mark as not meant literally has a predicate of its
  own, so it never meets the literal statement of the same words.
* "What has happened and stands, happened" is an axiom for every predicate
  that occurs both in the perfect and in the past.

Every symbol is plain ASCII with a number; the file lists what each stands
for in comments.
-/

namespace TextLogic.Reason

open TextLogic

inductive FTerm where
  | const (name : String)
  | var (name : String)
  | app (f : String) (args : List FTerm)
  deriving Repr, Inhabited

inductive Fol where
  | pred (name : String) (args : List FTerm)
  | eq (a b : FTerm)
  | tt
  | ff
  | neg (φ : Fol)
  | and (φ ψ : Fol)
  | or (φ ψ : Fol)
  | imp (φ ψ : Fol)
  | all (v sort : String) (body : Fol)
  | ex (v sort : String) (body : Fol)
  deriving Repr, Inhabited

/-- What each numbered symbol stands for. -/
structure Syms where
  ents : Array String := #[]
  preds : Array String := #[]
  roles : Array String := #[]
  /-- Statements kept whole, each with the number of variables it takes. -/
  wholes : Array (String × Nat) := #[]
  /-- Account builders in use: name and whether it takes a holder. -/
  accts : Array (String × Bool) := #[]
  fresh : Nat := 0
  deriving Inhabited

def internIn (arr : Array String) (s : String) : Array String × Nat :=
  match arr.findIdx? (· == s) with
  | some i => (arr, i)
  | none => (arr.push s, arr.size)

def entSym (s : String) : StateM Syms FTerm :=
  modifyGet fun st =>
    let (arr, i) := internIn st.ents s
    (.const ("e" ++ toString i), { st with ents := arr })

def predSym (s : String) : StateM Syms String :=
  modifyGet fun st =>
    let (arr, i) := internIn st.preds s
    ("p" ++ toString i, { st with preds := arr })

def roleSym (s : String) : StateM Syms String :=
  modifyGet fun st =>
    let (arr, i) := internIn st.roles s
    ("r" ++ toString i, { st with roles := arr })

def wholeSym (s : String) (arity : Nat) : StateM Syms String :=
  modifyGet fun st =>
    match st.wholes.findIdx? (fun w => w.1 == s && w.2 == arity) with
    | some i => ("w" ++ toString i, st)
    | none => ("w" ++ toString st.wholes.size, { st with wholes := st.wholes.push (s, arity) })

def useAcct (name : String) (holder : Bool) : StateM Syms Unit :=
  modify fun st =>
    if st.accts.any (fun a => a.1 == name) then st
    else { st with accts := st.accts.push (name, holder) }

def freshVar : StateM Syms String :=
  modifyGet fun st => ("V" ++ toString st.fresh, { st with fresh := st.fresh + 1 })

def fterm (bound : List String) (t : Term) : StateM Syms FTerm :=
  match t with
  | .var x => if bound.contains x then pure (.var ("X" ++ x)) else entSym ("?" ++ x)
  | .ent k => entSym ("/".intercalate k)

/-- The name of a predicate symbol: the word, its time, and the mark of a
figure where there is one. -/
def predName (pred time fig : String) : String :=
  pred ++ "[" ++ time ++ "]" ++ (if fig == "" then "" else " {not literal}")

structure FolCfg where
  genRules : Bool := false
  discourseOnly : List Term := []
  /-- Kind and lemma of the words of the sentence marked as not literal. -/
  apart : List (String × String) := []

def folCfg (opts : Options) (r : Reading) : FolCfg :=
  { genRules := opts.genericsAsRules, apart := apartMarks opts r }

def folAtomAs (fig : String) (bound : List String) (c : FTerm) (a : Atom) : StateM Syms Fol := do
  if a.pred == "" then return .tt
  let shape := frameRoles a.pred (gatom [] a).args
  let p ← predSym (predName (a.pred ++ "(" ++ ",".intercalate shape ++ ")") a.time.render fig)
  let v ← freshVar
  let args ← (a.args.filter fun g => g.term != .ent ["_"]).mapM fun g => do
    let r ← roleSym g.role
    let t ← fterm bound g.term
    pure (Fol.pred r [.var v, t])
  return .ex v "V" (args.foldl Fol.and (.pred p [c, .var v]))

def folAtom (cfg : FolCfg) (bound : List String) (c : FTerm) (a : Atom) : StateM Syms Fol :=
  folAtomAs (figOf cfg.apart a) bound c a

/-- A statement kept whole: a predicate of its account and of the bound
variables it mentions. -/
def folWhole (bound : List String) (c : FTerm) (text : String) (φ : Form) : StateM Syms Fol := do
  let vs := ((φ.freeVars []).filter bound.contains).eraseDups
  let w ← wholeSym text vs.length
  return .pred w (c :: vs.map fun x => .var ("X" ++ x))

/-- The first-order statement of a form in account `c`. Polarity is handled
as in `ground`: a question and unread words commit to nothing. -/
partial def fol (cfg : FolCfg) (bound : List String) (c : FTerm) (pos : Bool) :
    Form → StateM Syms Fol
  | .atom a => folAtom cfg bound c a
  | .tt => pure .tt
  | .ff => pure .ff
  | .neg φ => Fol.neg <$> fol cfg bound c (!pos) φ
  | .and φ ψ => Fol.and <$> fol cfg bound c pos φ <*> fol cfg bound c pos ψ
  | .or φ ψ => Fol.or <$> fol cfg bound c pos φ <*> fol cfg bound c pos ψ
  | .cond k p q =>
    (match k with
     | .concessive => fol cfg bound c pos q
     | .counterfactual => do
       let p' ← fol cfg bound c (!pos) p
       let w ← folWhole bound c ("if it were so: " ++ (Form.cond k p q).render) (.cond k p q)
       pure (.and (.neg p') w)
     | _ => Fol.imp <$> fol cfg bound c (!pos) p <*> fol cfg bound c pos q)
  | .all x r b => do
    let r' ← fol cfg (x :: bound) c (!pos) (restrictBare cfg.discourseOnly x r)
    let b' ← fol cfg (x :: bound) c pos b
    pure (.all ("X" ++ x) "E" (.imp r' b'))
  | .ex x r b => do
    let r' ← fol cfg (x :: bound) c pos r
    let b' ← fol cfg (x :: bound) c pos b
    pure (.ex ("X" ++ x) "E" (.and r' b'))
  | .gen x r b =>
    if cfg.genRules then fol cfg bound c pos (.all x r b)
    else folWhole bound c ("characteristically: " ++ (Form.gen x r b).render) (.gen x r b)
  | .eq s t => do
    let a ← fterm bound s
    let b ← fterm bound t
    let fig := figOfEq cfg.apart s t
    if fig == "" then pure (.eq a b)
    else do
      let w ← wholeSym "identified, not literally" 2
      pure (.pred w [c, a, b])
  | .modal m φ =>
    (match modalTag m with
     | some tag => do
       useAcct tag false
       fol cfg bound (.app tag [c]) pos φ
     | none => folWhole bound c (m.render ++ ": " ++ φ.render) φ)
  | .att cls e h content => do
    let ev ← folAtom cfg bound c e
    let tag := attTag cls
    useAcct tag true
    let who ← fterm bound h
    let inner ← fol cfg bound (.app tag [who, c]) pos content
    let base := Fol.and ev inner
    if cls == .factive then Fol.and base <$> fol cfg bound c pos content else pure base
  | .ask _ _ => pure (if pos then .tt else .ff)
  | .link k dep main => do
    let m ← fol cfg bound c pos main
    let w ← folWhole bound c (k.render ++ ": " ++ main.render ++ "  //  " ++ dep.render)
      (.and dep main)
    let d ←
      if k.assertsDep then fol cfg bound c pos dep
      else if k == .aim then do
        useAcct "aim" false
        fol cfg bound (.app "aim" [c]) pos dep
      else pure .tt
    pure (.and m (.and d w))
  | .unread _ _ => pure (if pos then .tt else .ff)

/-- The account term of a path such as `["say:Ἰησοῦς", "must"]`. -/
def acctTerm (path : List String) : StateM Syms FTerm :=
  path.foldlM (fun c tag => do
    match tag.splitOn ":" with
    | [name] =>
      useAcct name false
      pure (.app name [c])
    | name :: rest =>
      useAcct name true
      let who ← entSym (":".intercalate rest)
      pure (.app name [who, c])
    | [] => pure c) (.const "root")

structure FolProblem where
  syms : Syms
  /-- Name, what it is, formula. -/
  axioms : List (String × String × Fol)
  goal : Option Fol := none
  deriving Inhabited

/-- Axioms for the trusted holders: what holds in their account holds in the
account that reports it. Written after everything else, so that every
predicate in use is covered. -/
def trustAxioms (trusted : List String) : StateM Syms (List (String × String × Fol)) := do
  let st ← get
  let mut out : List (String × String × Fol) := []
  let mut n := 0
  for t in trusted do
    let (name, whoName) : String × String :=
      if t == "*" then ("say", "*")
      else match t.splitOn ":" with
        | name :: rest => (name, ":".intercalate rest)
        | [] => ("say", t)
    useAcct name true
    let who : FTerm ← if whoName == "*" then pure (.var "H") else entSym whoName
    let wrap (body : Fol) : Fol := if whoName == "*" then .all "H" "E" body else body
    let inner : FTerm := .app name [who, .var "C"]
    for i in List.range st.preds.size do
      let p := "p" ++ toString i
      out := out ++ [("B_TRUST_" ++ toString n, "trusted: " ++ t,
        wrap (.all "C" "C" (.all "V" "V"
          (.and (.imp (.pred p [inner, .var "V"]) (.pred p [.var "C", .var "V"]))
            (.imp (.pred p [.var "C", .var "V"]) (.pred p [inner, .var "V"]))))))]
      n := n + 1
    for i in List.range st.wholes.size do
      match st.wholes[i]? with
      | some (_, arity) =>
        let vs := (List.range arity).map fun j => FTerm.var ("Y" ++ toString j)
        let here : Fol := .pred ("w" ++ toString i) (inner :: vs)
        let there : Fol := .pred ("w" ++ toString i) (.var "C" :: vs)
        let body : Fol := .and (.imp here there) (.imp there here)
        let closed := (List.range arity).foldr (fun j acc => Fol.all ("Y" ++ toString j) "E" acc) body
        out := out ++ [("B_TRUST_" ++ toString n, "trusted: " ++ t, wrap (.all "C" "C" closed))]
        n := n + 1
      | none => pure ()
  return out

/-- "What has happened and stands, happened": for every predicate that occurs
in the perfect and in the past, with the same mark, the perfect entails the
past of the same event. Written after everything else. -/
def timeAxioms : StateM Syms (List (String × String × Fol)) := do
  let st ← get
  let names := st.preds.toList
  let indexed := (List.range names.length).zip names
  let pairs := indexed.flatMap fun (i, n) =>
    match n.splitOn "[perf]" with
    | [word, mark] =>
      (match indexed.find? (fun q => q.2 == word ++ "[past]" ++ mark) with
       | some (j, m) => [(i, j, n, m)]
       | none => [])
    | _ => []
  return ((List.range pairs.length).zip pairs).map fun (k, (i, j, n, m)) =>
    ("B_TIME_" ++ toString k, n ++ "  entails  " ++ m,
     Fol.all "C" "C" (.all "V" "V"
       (.imp (.pred ("p" ++ toString i) [.var "C", .var "V"])
         (.pred ("p" ++ toString j) [.var "C", .var "V"]))))

def asciiName (s : String) : String :=
  String.ofList (s.toList.map fun ch => if ch.isAlphanum && ch.toNat < 128 then ch else '_')

/-- The first-order premises of a list of readings, one per top-level part of
each sentence. -/
def folPremises (opts : Options) (rs context : List Reading) : StateM Syms (List (String × String × Fol)) := do
  let al := aliases context
  let excluded := discourseTerms context
  let mut out : List (String × String × Fol) := []
  for (i, r) in (List.range rs.length).zip rs do
    let c ← acctTerm (readingCtx al r)
    let label := "S" ++ toString (i + 1)
    let mut k := 0
    for φ in r.form.conjuncts do
      k := k + 1
      let f ← fol { folCfg opts r with discourseOnly := excluded } [] c true φ
      out := out ++ [(label ++ "_" ++ toString k, " ".intercalate r.refs ++ ": " ++ φ.render, f)]
    let mut j := 0
    for φ in r.background do
      j := j + 1
      let f ← fol { folCfg opts r with discourseOnly := excluded } [] c true φ
      out := out ++ [(label ++ "_bg" ++ toString j, " ".intercalate r.refs ++ " (in passing): " ++ φ.render, f)]
  return out

/-- A problem: the premises of `rs`, the trust axioms, and what is to be
proved (a reading's form in its own account), if anything. -/
def folProblem (opts : Options) (rs : List Reading) (goal : Option Reading)
    (context : List Reading := rs ++ goal.toList) : FolProblem :=
  let run : StateM Syms (List (String × String × Fol) × Option Fol) := do
    let ps ← folPremises opts rs context
    let g ← match goal with
      | some r => do
        let c ← acctTerm (readingCtx (aliases context) r)
        let f ← fol { folCfg opts r with discourseOnly := discourseTerms context } [] c false r.form
        pure (some f)
      | none => pure none
    let tm ← timeAxioms
    let tr ← trustAxioms opts.trusted
    pure (ps ++ tm ++ tr, g)
  let ((axioms, g), syms) := run.run {}
  { syms := syms, axioms := axioms, goal := g }

def timeOf (s : String) : TimeRef :=
  if s == "past" then .past else if s == "pres" then .present else if s == "fut" then .future
  else if s == "perf" then .result else if s == "gnomic" then .timeless else .unspecified

/-- A problem whose conclusion is one statement in an account, or its denial.
Statements kept whole and identities are not exported this way. -/
def folProblemAtom (opts : Options) (rs : List Reading) (g : GAtom) (positive : Bool) :
    Option FolProblem :=
  if g.isWhole || g.pred == "=" then none
  else
    let run : StateM Syms (List (String × String × Fol) × Option Fol) := do
      let ps ← folPremises opts rs rs
      let c ← acctTerm g.ctx
      let a : Atom :=
        { pred := g.pred, time := timeOf g.time
          args := g.args.map fun (role, t) => { role := role, term := .ent (t.splitOn "/") } }
      let f ← folAtomAs g.fig [] c a
      let tm ← timeAxioms
      let tr ← trustAxioms opts.trusted
      pure (ps ++ tm ++ tr, some (if positive then f else .neg f))
    let ((axioms, goal), syms) := run.run {}
    some { syms := syms, axioms := axioms, goal := goal }

/-! ## SMT-LIB 2 -/

partial def FTerm.smt : FTerm → String
  | .const n => n
  | .var n => n
  | .app f args => "(" ++ f ++ " " ++ " ".intercalate (args.map FTerm.smt) ++ ")"

partial def Fol.smt : Fol → String
  | .pred n args => if args.isEmpty then n else "(" ++ n ++ " " ++ " ".intercalate (args.map FTerm.smt) ++ ")"
  | .eq a b => "(= " ++ a.smt ++ " " ++ b.smt ++ ")"
  | .tt => "true"
  | .ff => "false"
  | .neg φ => "(not " ++ φ.smt ++ ")"
  | .and φ ψ => "(and " ++ φ.smt ++ " " ++ ψ.smt ++ ")"
  | .or φ ψ => "(or " ++ φ.smt ++ " " ++ ψ.smt ++ ")"
  | .imp φ ψ => "(=> " ++ φ.smt ++ " " ++ ψ.smt ++ ")"
  | .all v s b => "(forall ((" ++ v ++ " " ++ s ++ ")) " ++ b.smt ++ ")"
  | .ex v s b => "(exists ((" ++ v ++ " " ++ s ++ ")) " ++ b.smt ++ ")"

def oneLine (s : String) : String :=
  String.ofList (s.toList.map fun ch => if ch == '\n' || ch == '\r' then ' ' else ch)

def FolProblem.smt (p : FolProblem) (title : String) : String :=
  let s := p.syms
  let idx (n : Nat) := List.range n
  let lines : List String :=
    ["; " ++ oneLine title,
     "; Written by textlogic. Symbols are numbered; the comments say what each stands for.",
     "(set-option :produce-unsat-cores true)",
     "(set-logic UF)",
     "(declare-sort E 0)", "(declare-sort V 0)", "(declare-sort C 0)",
     "(declare-const root C)"] ++
    (s.accts.toList.map fun a =>
      "(declare-fun " ++ a.1 ++ (if a.2 then " (E C) C)" else " (C) C)")) ++
    ((idx s.ents.size).map fun i =>
      "(declare-const e" ++ toString i ++ " E) ; " ++ oneLine (s.ents[i]?.getD "")) ++
    ((idx s.preds.size).map fun i =>
      "(declare-fun p" ++ toString i ++ " (C V) Bool) ; " ++ oneLine (s.preds[i]?.getD "")) ++
    ((idx s.roles.size).map fun i =>
      "(declare-fun r" ++ toString i ++ " (V E) Bool) ; " ++ oneLine (s.roles[i]?.getD "")) ++
    ((idx s.wholes.size).map fun i =>
      let w := s.wholes[i]?.getD ("", 0)
      "(declare-fun w" ++ toString i ++ " (C" ++ String.join (List.replicate w.2 " E") ++
        ") Bool) ; " ++ oneLine w.1) ++
    (p.axioms.flatMap fun (name, note, f) =>
      ["; " ++ oneLine note, "(assert (! " ++ f.smt ++ " :named " ++ asciiName name ++ "))"]) ++
    (match p.goal with
     | some g => ["; to be shown: its denial cannot hold with the rest",
                  "(assert (! (not " ++ g.smt ++ ") :named GOAL))"]
     | none => []) ++
    ["(check-sat)"]
  "\n".intercalate lines ++ "\n"

/-! ## TPTP (first-order form) -/

partial def FTerm.tptp : FTerm → String
  | .const n => n
  | .var n => n
  | .app f args => f ++ "(" ++ ",".intercalate (args.map FTerm.tptp) ++ ")"

partial def Fol.tptp : Fol → String
  | .pred n args => if args.isEmpty then n else n ++ "(" ++ ",".intercalate (args.map FTerm.tptp) ++ ")"
  | .eq a b => "(" ++ a.tptp ++ " = " ++ b.tptp ++ ")"
  | .tt => "$true"
  | .ff => "$false"
  | .neg φ => "~(" ++ φ.tptp ++ ")"
  | .and φ ψ => "(" ++ φ.tptp ++ " & " ++ ψ.tptp ++ ")"
  | .or φ ψ => "(" ++ φ.tptp ++ " | " ++ ψ.tptp ++ ")"
  | .imp φ ψ => "(" ++ φ.tptp ++ " => " ++ ψ.tptp ++ ")"
  | .all v _ b => "(![" ++ v ++ "] : " ++ b.tptp ++ ")"
  | .ex v _ b => "(?[" ++ v ++ "] : " ++ b.tptp ++ ")"

def FolProblem.tptp (p : FolProblem) (title : String) : String :=
  let s := p.syms
  let idx (n : Nat) := List.range n
  let lines : List String :=
    ["% " ++ oneLine title,
     "% Written by textlogic. Symbols are numbered; the comments say what each stands for."] ++
    ((idx s.ents.size).map fun i => "% e" ++ toString i ++ " = " ++ oneLine (s.ents[i]?.getD "")) ++
    ((idx s.preds.size).map fun i => "% p" ++ toString i ++ " = " ++ oneLine (s.preds[i]?.getD "")) ++
    ((idx s.roles.size).map fun i => "% r" ++ toString i ++ " = " ++ oneLine (s.roles[i]?.getD "")) ++
    ((idx s.wholes.size).map fun i =>
      "% w" ++ toString i ++ " = " ++ oneLine (s.wholes[i]?.getD ("", 0)).1) ++
    (p.axioms.flatMap fun (name, note, f) =>
      ["% " ++ oneLine note,
       "fof(" ++ (asciiName name).toLower ++ ", axiom, " ++ f.tptp ++ ")."]) ++
    (match p.goal with
     | some g => ["fof(goal, conjecture, " ++ g.tptp ++ ")."]
     | none => [])
  "\n".intercalate lines ++ "\n"

end TextLogic.Reason
