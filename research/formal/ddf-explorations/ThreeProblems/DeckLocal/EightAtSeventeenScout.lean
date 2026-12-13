import DeckFour.FiveRows8
import DeckFour.FiveOp

/-! A symbolic pass over the existing eight-class quotient catalogue.
Only the quotient relation is inspected. The class multiplicities are free. -/

namespace DeckLocal.EightAtSeventeen.Scout

open FiveCover

structure Shape where
  below : Array Nat
  above : Array Nat

def vs := List.range 8

def tab (f : Nat → Nat) : Array Nat := (vs.map f).toArray

def part (s : Nat) : List Nat := vs.filter s.testBit

def shape (a : Nat) : Shape :=
  let below := tab (row a)
  let above := tab fun i => vs.foldl (fun b j => if (below.getD j 0).testBit i then (b ||| (1 <<< j)) else b) 0
  ⟨below,above⟩

def twinFree (R : Shape) (s : Nat) : Bool :=
  let keys := (part s).map fun i => ((R.below.getD i 0) &&& s) + 256*((R.above.getD i 0) &&& s)
  keys.eraseDups.length == keys.length

def resolves (R : Shape) (s : Nat) : Bool :=
  (vs.map fun i => ((R.below.getD i 0) &&& s) + 256*((R.above.getD i 0) &&& s)).eraseDups.length == 8

def connected (R : Shape) : Bool :=
  let step := fun (s : Nat) => (part s).foldl (fun r i => r ||| (R.below.getD i 0) ||| (R.above.getD i 0)) s
  (vs.foldl (fun r _ => step r) 1) == 255

def colors (R : Shape) : Array Nat := Id.run do
  let mut c := tab fun _ => 0
  for _ in [:8] do
    let keys := tab fun i =>
      let sig := fun (b : Nat) => (part b).foldl (fun t j => t + (1 <<< (4*(c.getD j 0)))) 0
      (c.getD i 0) + 16*(sig (R.below.getD i 0)) + (sig (R.above.getD i 0) <<< 36)
    let d := tab fun i => vs.findIdx fun j => (keys.getD i 0) == (keys.getD j 0)
    if d == c then break
    c := d
  return c

def extendMaps (R : Shape) (xs : List Nat) (allowed : Nat → Nat → Bool) (limit : Nat) : List (List Nat) := Id.run do
  let mut pending := [([], (0 : Nat))]
  let mut before : List Nat := []
  for x in xs do
    let mut fresh := []
    for (ys,used) in pending do
      for y in vs do
        if !used.testBit y && allowed x y &&
            (before.zip ys).all (fun (a,b) =>
              ((R.below.getD x 0).testBit a == (R.below.getD y 0).testBit b) &&
              ((R.above.getD x 0).testBit a == (R.above.getD y 0).testBit b)) then
          fresh := (y::ys,(used ||| (1 <<< y)))::fresh
    pending := fresh
    before := x::before
  return (pending.take limit).map fun z => z.1.reverse

def weightDegree (c : Array Nat) (autos : List (List Nat)) : Nat :=
  let orbit := fun i => (autos.map fun g => (g.getD i 0)).eraseDups
  let cards := vs.map fun i => (orbit i).length
  let active := cards.filter (1 < ·)
  if autos.length ≤ 2 then autos.length
  else if active.all (· == 2) then 3
  else if autos.length == 6 && active.all (· == 3) then 3
  else if autos.length == 24 && active.all (· == 4) then 4
  else if c.size == 8 then autos.length else 100

def findAnchor (R : Shape) (group deg : Nat) : Option Nat := Id.run do
  let masks := ((List.range 255).map (·+1)).mergeSort (fun a b => (part b).length ≤ (part a).length)
  for s in masks do
    let xs := part s
    if xs.length + deg ≤ 9 && resolves R s && twinFree R s then
      let choices := extendMaps R xs (fun _ _ => true) (group+1)
      if choices.length == group then return some s
  return none

structure Record where
  idx : Nat
  aut : Nat
  roles : List Nat
  mask : Option Nat
deriving Repr

def report : List Record := Id.run do
  let mut result := []
  for i in [:16999] do
    let R := shape (FiveRows.get8 i)
    if twinFree R 255 && connected R then
      let c := colors R
      if c.toList.eraseDups.length < 8 then
        let gs := extendMaps R vs (fun x y => (c.getD x 0) == (c.getD y 0)) 40321
        if gs.length > 1 then
          let orbs := (vs.map fun x => ((gs.map fun g => (g.getD x 0)).eraseDups.mergeSort)).eraseDups
          let roles := (orbs.map List.length).mergeSort
          let d := weightDegree c gs
          let a := findAnchor R gs.length d
          result := ⟨i,gs.length,roles,a⟩::result
  return result.reverse

end DeckLocal.EightAtSeventeen.Scout
