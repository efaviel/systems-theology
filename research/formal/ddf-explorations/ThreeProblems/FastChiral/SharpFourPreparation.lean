import Mathlib.Data.List.Permutation

namespace FastChiral.SharpFour

/-- Triangular orientation on four topologically ordered positions. -/
def upper (c i j : Nat) : Bool :=
  match i,j with
  | 0,1 => c.testBit 0
  | 0,2 => c.testBit 1
  | 0,3 => c.testBit 2
  | 1,2 => c.testBit 3
  | 1,3 => c.testBit 4
  | 2,3 => c.testBit 5
  | _,_ => false

def codeFor (c : Nat) (p : List Nat) : Nat :=
  p.foldl (fun acc i => p.foldl (fun a j => 2*a+(upper c i j).toNat) acc) 0

def pick (c : Nat) : Nat :=
  let ps := (List.range 4).permutations'
  (List.range ps.length).foldl (fun best i => if codeFor c ps[i]! < codeFor c ps[best]! then i else best) 0

#eval ((List.range 64).map pick).take 32
#eval ((List.range 64).map pick).drop 32

end FastChiral.SharpFour
