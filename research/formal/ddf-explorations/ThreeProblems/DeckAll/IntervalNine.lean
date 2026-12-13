import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! Arithmetic certificate for the effective fourteen-point interval bounds.
The bookkeeping argument relating this calculation to arbitrary posets
appears in IntervalNine.tex.
-/

namespace DeckAll.IntervalNine

private def coeff (i t : Nat) : Int :=
  (-1 : Int)^(8-i) * (Nat.choose t i * Nat.choose (t-i-1) (7-i) : Nat)

private theorem inverse_rows :
    [7,6,5,4].map (fun i => [8,9,10,11,12].map (coeff i)) =
      [[-8,-36,-120,-330,-792], [28,168,630,1848,4620],
       [-56,-378,-1512,-4620,-11880], [70,504,2100,6600,17325]] := by
  decide +kernel

private def within : Int → Int → List (Int × Int) → Bool
  | _, _, [] => true
  | p, q, (v, cap) :: rest =>
    let p' := p + max v 0
    let q' := q + max (-v) 0
    p' <= cap && q' <= cap && within p' q' rest

/-- The first four inverted binomial moments already exclude every tail. -/
private def lowOK (high : List Int) (p q : Int) : Bool :=
  match high with
  | [a,b,c,d,e] =>
    within p q [
      (-8*a-36*b-120*c-330*d-792*e,21),
      (28*a+168*b+630*c+1848*d+4620*e,28),
      (-56*a-378*b-1512*c-4620*d-11880*e,36),
      (70*a+504*b+2100*c+6600*d+17325*e,45)]
  | _ => false

private theorem low7_window (a w : Int)
    (h : -21 ≤ -8*a-w ∧ -8*a-w ≤ 21) :
    -((21+w)/8) ≤ a ∧ a ≤ (21-w)/8 := by omega

/-- At the last free coordinate, count its whole range arithmetically.
Only values satisfying the necessary bound on bin seven need a low test. -/
private def last (p q : Int) (nonzero : Bool) (high : List Int) : Nat × Nat :=
  match high with
  | [b,c,d,e] =>
    let lo := if nonzero then q-15 else 0
    let hi := 15-p
    let count := (hi-lo+1).toNat - (if nonzero then 0 else 1)
    let w := 36*b+120*c+330*d+792*e
    let l := max lo (-((21+w)/8))
    let u := min hi ((21-w)/8)
    let survivors := (List.range (u-l+1).toNat).countP fun k =>
      let a := l+(k:Int)
      (nonzero || a != 0) && lowOK (a::high) (p+max a 0) (q+max (-a) 0)
    (count,survivors)
  | _ => (0,0)

/-- The first output counts admissible nonzero tails up to sign.
The second counts those still feasible at index four. -/
private def visit (remaining : Nat) (p q : Int) (nonzero : Bool) (high : List Int) :
    Nat × Nat :=
  match remaining with
  | 0 => last p q nonzero high
  | j+1 =>
    let cap : Int := match j with | 0 => 10 | 1 => 6 | 2 => 3 | _ => 1
    let lo := if nonzero then q-cap else 0
    let hi := cap-p
    (List.range (hi-lo+1).toNat).foldl (fun total k =>
      let v := lo+(k:Int)
      let next := visit j (p+max v 0) (q+max (-v) 0) (nonzero || v != 0) (v::high)
      (total.1+next.1,total.2+next.2)) (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allHighTails : visit 4 0 0 false [] = (36503,0) := by decide +kernel

end DeckAll.IntervalNine
