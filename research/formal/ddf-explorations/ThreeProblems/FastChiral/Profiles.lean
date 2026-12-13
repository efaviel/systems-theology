import FastChiral.Squares
import Std.Data.TreeMap

namespace FastChiral

private def choose : Nat → Nat → List Nat
  | _,0 => [0]
  | 0,_+1 => []
  | n+1,k+1 => if n < k then [] else choose n (k+1) ++ (choose n k).map (fun s => s ||| (1 <<< n))

private def front {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : Fin n) : Nat :=
  (List.finRange n).foldl (fun s j => if r a j then s ||| (1 <<< j.val) else s) 0

def profiles {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r] (k : Nat) :
    Option (List (Nat × Nat × Nat) × Nat × Nat) := Id.run do
  let indices := List.finRange n
  let lo := (indices.map (front (fun a b => r b a))).toArray
  let hi := (indices.map (front r)).toArray
  let pc := ((List.range (1 <<< n)).map (fun s => (List.range n).countP s.testBit)).toArray
  let mut histogram : Std.TreeMap Nat Nat := {}
  let mut reverse : Std.TreeMap Nat Nat := {}
  for s in choose n k do
    let mut a := 0
    let mut b := 0
    for x in indices do
      if s.testBit x.val then
        let i := pc[s &&& lo[x.val]!]!
        let j := pc[s &&& hi[x.val]!]!
        a := a + (1 <<< (4*(i*(k+1)+j)))
        b := b + (1 <<< (4*(j*(k+1)+i)))
    histogram := histogram.insert a (histogram.getD a 0 + 1)
    reverse := reverse.insert b (reverse.getD b 0 + 1)
  for (key,count) in histogram.toList do
    let opposite := reverse.getD key 0
    if count != opposite then
      let mut listing := []
      for i in [:k+1] do
        for j in [:k+1] do
          let v := (key >>> (4*(i*(k+1)+j))) % 16
          if v>0 then listing := (i,j,v) :: listing
      return some (listing.reverse,count,opposite)
  return none

#eval (List.range 7).map (fun k => (k+3,profiles Squares.candidate (k+3)))

end FastChiral
