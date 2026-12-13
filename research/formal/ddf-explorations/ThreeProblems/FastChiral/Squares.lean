import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

namespace FastChiral.Squares

/-- The three levels have four, six and four vertices respectively. -/
def glue (edges twist : List Nat) (x y : Fin 14) : Prop :=
  if x.val < 4 then
    if y.val < 4 then False
    else if y.val < 10 then edges[y.val-4]!.testBit x.val = true
    else True
  else if x.val < 10 then
    10 ≤ y.val ∧ edges[twist[x.val-4]!]!.testBit (y.val-10) = true
  else False

instance (edges twist : List Nat) : DecidableRel (glue edges twist) := fun x y => by
  unfold glue
  infer_instance

def squareEdges : List Nat := [3,3,12,12,5,10]
def twist : List Nat := [4,5,1,3,2,0]
abbrev candidate := glue squareEdges twist

private def act (p : List Nat) (m : Nat) : Nat :=
  (List.range p.length).foldl (fun a i => if m.testBit i then a ||| (1 <<< p[i]!) else a) 0

private def anti (edges twist : List Nat) (p q : List Nat) : Option (List Nat) := Id.run do
  let mut used := []
  let mut result := []
  for i in [:twist.length] do
    let some j := (List.range twist.length).find? (fun j =>
      !(used.contains j) && act p edges[i]! == edges[twist[j]!]! &&
        act q edges[twist[i]!]! == edges[j]!) | return none
    used := j :: used
    result := result ++ [j]
  return some result

def findAnti (edges twist : List Nat) : Option (List Nat × List Nat × List Nat) := Id.run do
  let ps := (List.range 4).permutations
  for p in ps do
    for q in ps do
      if let some m := anti edges twist p q then return some (p,m,q)
  return none

#eval findAnti squareEdges twist

end FastChiral.Squares
