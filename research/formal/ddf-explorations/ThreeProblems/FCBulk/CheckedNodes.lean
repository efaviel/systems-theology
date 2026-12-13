import FCBulk.MatrixPieces

/-! A node may propose its exact outgoing balance. If equality holds after
the arithmetic check, subsequent branches can use that numeral directly. -/

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual ThreeProblems.FCDual.Residual FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

structure NodeCheck where
  changes : List Combined
  result : Balance

def runChanges (c : RootMatrix) (gen : Nat) (ctx : Decisions) (st : Balance) :
    List Combined → Option Balance
  | [] => some st
  | u :: us => (combinedStep c gen ctx st u).bind fun next => runChanges c gen ctx next us

def checkNode (c : RootMatrix) (gen : Nat) (ctx : Decisions) (st : Balance) (u : NodeCheck) :
    Option Balance :=
  if runChanges c gen ctx st u.changes = some u.result then some u.result else none

def attach : List Combined → MatrixTree → MatrixTree
  | [], t => t
  | x::xs, t => .update x (attach xs t)

def forgetNodes : ProofTree NodeCheck Unit → MatrixTree
  | .leaf l => .leaf l
  | .split s a b => .split s (forgetNodes a) (forgetNodes b)
  | .update q t => attach q.changes (forgetNodes t)

private theorem attach_ok (c : RootMatrix) (A : List Nat) (tables : Nat → Nat) (ctx : Decisions)
    (st fin : Balance) (group : List Nat) (xs : List Combined) (t : MatrixTree)
    (ok : runChanges c (maskOf A) ctx st xs = some fin) :
    (matrixMachine c A tables).accept (attach xs t) ctx group st =
       (matrixMachine c A tables).accept t ctx group fin := by
  induction xs generalizing st with
  | nil => cases ok; rfl
  | cons u us ih =>
    cases eq : combinedStep c (maskOf A) ctx st u with
    | none => simp [runChanges,eq] at ok
    | some mid =>
      have h := ih mid (by simpa [runChanges,eq] using ok)
      simpa [Machine.accept,attach,matrixMachine,verifyTree,eq] using h

def checkpointMachine (c : RootMatrix) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance NodeCheck Unit :=
  ⟨2^c.n,fun j => readImage c.n (tables j),checkNode c (maskOf A),leafOK,
    fun _ st => st,fun _ st => st⟩

theorem forget_ok (c : RootMatrix) (A : List Nat) (tables : Nat → Nat)
    (t : ProofTree NodeCheck Unit) (ctx : Decisions) (st : Balance) (group : List Nat)
    (ok : (checkpointMachine c A tables).accept t ctx group st = true) :
    (matrixMachine c A tables).accept (forgetNodes t) ctx group st = true := by
  induction t generalizing ctx st group with
  | leaf => exact ok
  | update q t ih =>
    by_cases h : runChanges c (maskOf A) ctx st q.changes = some q.result
    · have next : (checkpointMachine c A tables).accept t ctx group q.result = true := by
        simpa [Machine.accept,checkpointMachine,verifyTree,checkNode,h] using ok
      exact (attach_ok c A tables ctx st q.result group q.changes (forgetNodes t) h).trans
        (ih ctx q.result group next)
    · simp [Machine.accept,checkpointMachine,verifyTree,checkNode,h] at ok
  | split s incl excl ihp ihm =>
    simp only [Machine.accept,checkpointMachine,verifyTree,Bool.and_eq_true] at ok
    simp only [Machine.accept,matrixMachine,forgetNodes,verifyTree,Bool.and_eq_true]
    exact ⟨⟨ok.1.1,ihp _ _ _ ok.1.2⟩,ihm _ _ _ ok.2⟩

theorem checkpoint_forces {c : RootMatrix} {A w group : List Nat} {codes tables : Nat → Nat}
    {seed : Balance} {tr : ProofTree NodeCheck Unit}
    (hmeta : matrixMetadata c A w group codes tables seed = true)
    (ok : (checkpointMachine c A tables).accept tr {} group seed = true) :
    ¬HasDeficientExtension (maskFamily c.n A) :=
  matrixOfPieces hmeta (forget_ok _ _ _ _ _ _ _ ok)

open Lean Meta Elab Term

/-- The packed fields alternate nonnegative and negative integer
coefficients. This elaborator only proposes a kernel-checked snapshot. -/
elab "signedRow% " n:num width:num data:num : term => do
  let mut raw := data.getNat
  let w := width.getNat
  let mut pos := 0
  let mut neg := 0
  for i in [:n.getNat] do
    let v := raw % (2^w)
    if v%2 == 0 then pos := pos + ((v/2) <<< (40*i))
    else neg := neg + (((v+1)/2) <<< (40*i))
    raw := raw >>> w
  if raw != 0 then throwError "trailing snapshot fields"
  return mkIntLit ((pos : Int) - neg)

end ThreeProblems.FCBulk
