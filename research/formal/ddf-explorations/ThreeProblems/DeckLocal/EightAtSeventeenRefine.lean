import DeckLocal.EightAtSeventeenScout

namespace DeckLocal.EightAtSeventeen.Scout

def exceptions := [798,1312,2570,2586,6527,6693,7516,7518,7527,10301,16711,16777,16800,16987]

def activeAnchor (R : Shape) (gs : List (List Nat)) (d : Nat) : Option Nat := Id.run do
  let movable := vs.filter fun x => gs.any fun g => g.getD x 0 != x
  let masks := ((List.range 255).map (·+1)).mergeSort (fun a b => (part b).length ≤ (part a).length)
  for s in masks do
    let xs := part s
    let trace := fun x => (R.below.getD x 0 &&& s) + 256*(R.above.getD x 0 &&& s)
    if xs.length+d ≤ 9 && twinFree R s && movable.all (fun x => vs.all fun y => (trace x != trace y) || x == y) then
      let choices := extendMaps R xs (fun _ _ => true) (gs.length+1)
      if choices.length == gs.length then return some s
  return none

def refineIds (ids : List Nat) := ids.map fun i =>
  let R := shape (FiveRows.get8 i)
  let c := colors R
  let gs := extendMaps R vs (fun x y => c.getD x 0 == c.getD y 0) 25
  (i,gs.length,(List.range 8).map fun j => activeAnchor R gs (j+1))

#eval refineIds exceptions

end DeckLocal.EightAtSeventeen.Scout

