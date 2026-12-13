import TextLogic.Reason.Ground

/-!
# Search, and the check that makes its answers count

Finding out whether premises can hold together, or whether they force a
conclusion, is done here by a search that nobody has proved correct. Its
answers are therefore never taken on trust:

* "these can hold together" comes with a valuation, and the valuation is
  checked against every premise by `PForm.eval`;
* "these force that" comes with a smallest set of premises that does, and
  that small problem is decided again by `PForm.entails`, the procedure
  proved correct in `TextLogic.Reason.Prop`. Where the small problem still
  has too many atoms for that procedure, the answer is marked as not
  confirmed.
-/

namespace TextLogic.Reason

open TextLogic

abbrev NForm := PForm Nat

/-- Atoms by number, so that the search compares numbers and not strings. -/
structure Index where
  atoms : Array GAtom := #[]
  ids : Std.HashMap GAtom Nat := {}

namespace Index

def intern (ix : Index) (a : GAtom) : Index × Nat :=
  match ix.ids.get? a with
  | some n => (ix, n)
  | none =>
    let n := ix.atoms.size
    ({ atoms := ix.atoms.push a, ids := ix.ids.insert a n }, n)

def form (ix : Index) : PForm GAtom → Index × NForm
  | .atom a =>
    let (ix, n) := ix.intern a
    (ix, .atom n)
  | .tt => (ix, .tt)
  | .ff => (ix, .ff)
  | .neg φ =>
    let (ix, f) := ix.form φ
    (ix, .neg f)
  | .and φ ψ =>
    let (ix, f) := ix.form φ
    let (ix, g) := ix.form ψ
    (ix, .and f g)
  | .or φ ψ =>
    let (ix, f) := ix.form φ
    let (ix, g) := ix.form ψ
    (ix, .or f g)
  | .imp φ ψ =>
    let (ix, f) := ix.form φ
    let (ix, g) := ix.form ψ
    (ix, .imp f g)

def forms (ix : Index) : List (PForm GAtom) → Index × List NForm
  | [] => (ix, [])
  | φ :: rest =>
    let (ix, f) := ix.form φ
    let (ix, fs) := ix.forms rest
    (ix, f :: fs)

def name (ix : Index) (n : Nat) : String :=
  match ix.atoms[n]? with
  | some a => a.render
  | none => "?"

end Index

/-! ## Simplifying under a partial valuation -/

def pNeg : NForm → NForm
  | .tt => .ff
  | .ff => .tt
  | .neg φ => φ
  | φ => .neg φ

def pAnd : NForm → NForm → NForm
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, ψ => ψ
  | φ, .tt => φ
  | φ, ψ => .and φ ψ

def pOr : NForm → NForm → NForm
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, ψ => ψ
  | φ, .ff => φ
  | φ, ψ => .or φ ψ

def pImp : NForm → NForm → NForm
  | .ff, _ => .tt
  | _, .tt => .tt
  | .tt, ψ => ψ
  | φ, .ff => pNeg φ
  | φ, ψ => .imp φ ψ

/-- Fix the value of one atom. -/
def assign (a : Nat) (b : Bool) : NForm → NForm
  | .atom x => if x == a then (if b then .tt else .ff) else .atom x
  | .tt => .tt
  | .ff => .ff
  | .neg φ => pNeg (assign a b φ)
  | .and φ ψ => pAnd (assign a b φ) (assign a b ψ)
  | .or φ ψ => pOr (assign a b φ) (assign a b ψ)
  | .imp φ ψ => pImp (assign a b φ) (assign a b ψ)

def hasAtom (a : Nat) : NForm → Bool
  | .atom x => x == a
  | .neg φ => hasAtom a φ
  | .and φ ψ => hasAtom a φ || hasAtom a ψ
  | .or φ ψ => hasAtom a φ || hasAtom a ψ
  | .imp φ ψ => hasAtom a φ || hasAtom a ψ
  | _ => false

/-- Split a formula into parts that must all hold. -/
partial def parts : NForm → List NForm
  | .and φ ψ => parts φ ++ parts ψ
  | .neg (.or φ ψ) => parts (pNeg φ) ++ parts (pNeg ψ)
  | .neg (.imp φ ψ) => parts φ ++ parts (pNeg ψ)
  | .tt => []
  | φ => [φ]

def unitOf : NForm → Option (Nat × Bool)
  | .atom a => some (a, true)
  | .neg (.atom a) => some (a, false)
  | _ => none

def firstAtom : NForm → Option Nat
  | .atom a => some a
  | .neg φ => firstAtom φ
  | .and φ ψ => (firstAtom φ).orElse fun _ => firstAtom ψ
  | .or φ ψ => (firstAtom φ).orElse fun _ => firstAtom ψ
  | .imp φ ψ => (firstAtom φ).orElse fun _ => firstAtom ψ
  | _ => none

def isFalse : NForm → Bool
  | .ff => true
  | _ => false

/-- Does the formula mention an atom the valuation fixes? -/
def touches (m : Std.HashMap Nat Bool) : NForm → Bool
  | .atom x => m.contains x
  | .neg φ => touches m φ
  | .and φ ψ => touches m φ || touches m ψ
  | .or φ ψ => touches m φ || touches m ψ
  | .imp φ ψ => touches m φ || touches m ψ
  | _ => false

/-- Fix the value of every atom the valuation names. -/
def reduce (m : Std.HashMap Nat Bool) : NForm → NForm
  | .atom x =>
    (match m.get? x with
     | some true => .tt
     | some false => .ff
     | none => .atom x)
  | .tt => .tt
  | .ff => .ff
  | .neg φ => pNeg (reduce m φ)
  | .and φ ψ => pAnd (reduce m φ) (reduce m ψ)
  | .or φ ψ => pOr (reduce m φ) (reduce m ψ)
  | .imp φ ψ => pImp (reduce m φ) (reduce m ψ)

/-- Apply a valuation to formulas already split into parts: only the formulas
it touches are rebuilt and split again. -/
def applyTo (m : Std.HashMap Nat Bool) (fs : List NForm) : List NForm :=
  fs.flatMap fun f => if touches m f then parts (reduce m f) else [f]

/-- The search on formulas already split into parts. Every formula that is a
single statement or its denial fixes that statement, and all of these are
applied in one pass over the formulas; only when none is left is a statement
tried both ways. -/
partial def searchParts (fs : List NForm) (asg : List (Nat × Bool)) (decideOnly := false) :
    Option (List (Nat × Bool)) :=
  if fs.any isFalse then none
  else
    let units := fs.filterMap unitOf
    if !units.isEmpty then
      let m : Std.HashMap Nat Bool := units.foldl (fun m u => m.insertIfNew u.1 u.2) {}
      -- a statement and its denial both stand alone
      if units.any (fun u => m.get? u.1 != some u.2) then none
      else searchParts (applyTo m fs) (m.toList ++ asg) decideOnly
    -- Keep the negative assignments when a caller asks for a concrete model.
    else if fs.all (PForm.eval (fun _ => false)) then
      if decideOnly then some asg else
        let ids : Std.HashMap Nat Bool := fs.foldl (fun m f =>
          (PForm.collect f []).foldl (fun m i => m.insert i false) m) {}
        some (ids.toList ++ asg)
    else
      match fs.findSome? firstAtom with
      | none => some asg
      | some a =>
        let go (b : Bool) : Option (List (Nat × Bool)) :=
          searchParts (applyTo (({} : Std.HashMap Nat Bool).insert a b) fs) ((a, b) :: asg) decideOnly
        match go false with
        | some m => some m
        | none => go true

/-- Search for a valuation that satisfies every formula. The result lists the
atoms it fixed; any other atom may take either value. -/
def search (fs : List NForm) (asg : List (Nat × Bool)) : Option (List (Nat × Bool)) :=
  searchParts (fs.flatMap fun f => parts (reduce {} f)) asg

def satisfiable (fs : List NForm) : Bool :=
  (searchParts (fs.flatMap fun f => parts (reduce {} f)) [] true).isSome

/-- The valuation a search result stands for: atoms it did not fix are false. -/
def valuation (asg : List (Nat × Bool)) : Nat → Bool := fun a =>
  match asg.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => false

/-- Does the valuation satisfy every formula? This is the check that makes a
"can hold together" answer count. -/
def checksModel (fs : List NForm) (asg : List (Nat × Bool)) : Bool :=
  let m : Std.HashMap Nat Bool := asg.foldl (fun m p => m.insertIfNew p.1 p.2) {}
  fs.all fun f => PForm.eval (fun a => m.getD a false) f

/-! ## Premises that matter, and the smallest sets that do the work -/

def atomList (f : NForm) : List Nat := PForm.collect f []

/-- The premises tied to the given atoms through shared atoms, step by step. -/
partial def relevant (prem : List (Nat × NForm)) (seed : List Nat) : List (Nat × NForm) :=
  let rec go (inSet : Std.HashMap Nat Unit) (taken rest : List (Nat × NForm)) :
      List (Nat × NForm) :=
    let (hit, miss) := rest.partition fun p => (atomList p.2).any inSet.contains
    if hit.isEmpty then taken
    else
      let inSet := hit.foldl (fun m p => (atomList p.2).foldl (fun m a => m.insert a ()) m) inSet
      go inSet (taken ++ hit) miss
  go (seed.foldl (fun m a => m.insert a ()) {}) [] prem

/-! Premises that share an atom, directly or through other premises, form a
group. Whether a conclusion follows depends only on the groups its atoms
stand in, so the groups are worked out once for a passage. -/

partial def rootOf (parent : Std.HashMap Nat Nat) (a : Nat) : Nat :=
  match parent.get? a with
  | some p => if p == a then a else rootOf parent p
  | none => a

def joinAtoms (parent : Std.HashMap Nat Nat) (a b : Nat) : Std.HashMap Nat Nat :=
  let ra := rootOf parent a
  let rb := rootOf parent b
  if ra == rb then parent else parent.insert ra rb

structure Parts where
  parent : Std.HashMap Nat Nat := {}
  /-- The premises of each group, by the group's root atom. -/
  prems : Std.HashMap Nat (Array (Nat × NForm)) := {}
  deriving Inhabited

namespace Parts

def build (prem : List (Nat × NForm)) : Parts :=
  let parent : Std.HashMap Nat Nat := prem.foldl (fun par p =>
    match atomList p.2 with
    | [] => par
    | a :: rest => rest.foldl (fun par b => joinAtoms par a b) par) {}
  let prems : Std.HashMap Nat (Array (Nat × NForm)) := prem.foldl (fun m p =>
    match atomList p.2 with
    | [] => m
    | a :: _ =>
      let r := rootOf parent a
      m.insert r ((m.getD r #[]).push p)) {}
  { parent := parent, prems := prems }

/-- The premises tied to the given atoms, in the order of the passage. The
same set as `relevant` gives on the whole list. -/
def relevant (ps : Parts) (seed : List Nat) : List (Nat × NForm) :=
  let roots := (seed.map (rootOf ps.parent)).eraseDups
  let got : Array (Nat × NForm) := roots.foldl (fun acc r => acc ++ ps.prems.getD r #[]) #[]
  (got.qsort fun a b => a.1 < b.1).toList

end Parts

/-- A smallest set of `soft` that cannot hold together with `hard`: smallest
in the sense that no single member can go. `hard` with all of `soft` must not
be able to hold together.

The set is found by halving (the QuickXplain method of Junker, 2004): the
members are split in two, the second half is cut down with the first half
granted, then the first half with what was kept of the second. That asks the
search a number of questions that grows with the size of the answer and only
with the logarithm of the number of premises, where dropping members one at a
time asks one question for every premise. Where more than one smallest set
exists, the one made of the latest premises is found. -/
partial def shrink (hard : List NForm) (soft : List (Nat × NForm)) : List (Nat × NForm) :=
  -- `c` cannot hold together with `base`; `grew` says whether `base` has had
  -- premises added since that was known of it
  let rec cut (base : List NForm) (grew : Bool) (c : List (Nat × NForm)) : List (Nat × NForm) :=
    if grew && !satisfiable base then []
    else
      match c with
      | [] => []
      | [p] => [p]
      | _ =>
        let k := c.length / 2
        let c1 := c.take k
        let c2 := c.drop k
        let d2 := cut (base ++ c1.map fun q => q.2) true c2
        let d1 := cut (base ++ d2.map fun q => q.2) (!d2.isEmpty) c1
        d1 ++ d2
  if !satisfiable hard then [] else (cut hard false soft.reverse).reverse

/-- How many atoms the verified procedure is asked to enumerate at most. -/
def checkLimit : Nat := 16

structure Verdict where
  /-- The conclusion follows from the premises. -/
  holds : Bool
  /-- Positions of a smallest set of premises that gives it. -/
  support : List Nat := []
  /-- The small problem was decided again by the verified procedure. -/
  confirmed : Bool := false
  /-- Atoms in the small problem. -/
  atoms : Nat := 0
  deriving Repr, Inhabited

/-- Does `goal` follow from these premises, all of which are taken to bear on
it? -/
def followsFrom (rel : List (Nat × NForm)) (goal : NForm) : Verdict :=
  let hard := [pNeg goal]
  if satisfiable (hard ++ rel.map fun p => p.2) then
    -- the premises left out share no atom with the rest; they cannot help
    -- unless they cannot hold together by themselves, which `conflict` reports
    { holds := false }
  else
    let core := shrink hard rel
    let Γ := core.map fun p => p.2
    let n := (PForm.support Γ goal).length
    { holds := true, support := core.map fun p => p.1
      confirmed := n ≤ checkLimit && PForm.entails Γ goal, atoms := n }

/-- Only whether `goal` follows from these premises, without the smallest set
that gives it. -/
def entailed (rel : List (Nat × NForm)) (goal : NForm) : Bool :=
  !satisfiable (pNeg goal :: rel.map fun p => p.2)

/-- Does `goal` follow from the premises? -/
def follows (prem : List (Nat × NForm)) (goal : NForm) : Verdict :=
  followsFrom (relevant prem (atomList goal)) goal

/-- A smallest set of premises that cannot hold together, if there is one. -/
def conflict (prem : List (Nat × NForm)) : Option Verdict :=
  if satisfiable (prem.map fun p => p.2) then none
  else
    let core := shrink [] prem
    let Γ := core.map fun p => p.2
    let n := (PForm.support Γ .ff).length
    some { holds := true, support := core.map fun p => p.1
           confirmed := n ≤ checkLimit && PForm.entails Γ .ff, atoms := n }

end TextLogic.Reason
