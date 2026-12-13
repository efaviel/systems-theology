import FCExact.CardSAT
import FCSeedEight.Pattern

namespace ThreeProblems.FCExact.Twelve

open ThreeProblems.FCSearch.Augment ThreeProblems.FCSeedEight

def test (g i : Nat) : Bool := if g=0 then true else (vertex pool i).testBit (g-1)

def degree (base : List Nat) (v : Nat) : Nat :=
  (base.filter (fun a => a.testBit v)).length

def lower (d : Nat) (base : List Nat) (g : Nat) : Nat :=
  if g=0 then d else d-degree base (g-1)

end ThreeProblems.FCExact.Twelve
