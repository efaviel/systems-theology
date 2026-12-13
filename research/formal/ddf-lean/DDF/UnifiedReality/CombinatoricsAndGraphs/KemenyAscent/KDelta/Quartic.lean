import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteBox

/-!
# Exact integer quartic tests for the finite long-head range

The five integers in a row are the power coefficients in descending order.
The two endpoint values and the three mixed coefficients test positivity
throughout a closed interval. All executable comparisons are integer ones.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

structure Row (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

def row {α : Type} [CommRing α] (R q h D w : α) : Row α :=
  let Q := R + 1
  let K := q - h
  let J := Q - K
  let M := 2*q*(q-1)*Q*(Q+1)*R*(K-1)
  let A := 2*(q-1)*(Q+1)*R*(K-1)*(Q-4*q)*h
  let B := Q*(Q+1)*R*(K-1)*h
  let C := 2*q*(q-1)*R*(K-1)*(Q+q+1)
  let a := 2*q*(q-1)*Q*(Q+1)*R*(Q-K-1)*(Q-K)
  let b := 4*(q-1)*R*(K-1)*(Q+1)
  let c := 2*(Q-q-1)*(Q-q)*(K-1)*(Q+1)
  let d := 2*(q-1)*R*(K-1)*(Q-q+1)
  let Y := Q*R
  let X := Q+R
  let L3 := w*(b-d)
  let L2 := w*(b*(J+R)+c*(q*Q-(q-1)*R)-d*(X+J))
  let L1 := w*(b*J*R+c*(q*Q*Q-(q-1)*R*R)-d*(Y+J*X))
  let L0 := w*(a-d*J*Y)
  ⟨-B-q*L3, M-A-B*(X+1)-C+D*L3-q*L2,
    M*(R-1)-A*X-B*(Y+X)-C*(X+J)+D*L2-q*L1,
    -M*R-(A+B)*Y-M*K-C*(Y+J*X)+D*L1-q*L0,
    -M*K*J-C*J*Y+D*L0⟩

def eval {α : Type} [CommRing α] (p : Row α) (x : α) : α :=
  (((p.a*x+p.b)*x+p.c)*x+p.d)*x+p.e

def mixed {α : Type} [CommRing α] (p : Row α) (x y : α) : α :=
  y * (((4*p.a*x+3*p.b)*x+2*p.c)*x+p.d) +
    ((p.b*x+2*p.c)*x+3*p.d)*x+4*p.e

def middle {α : Type} [CommRing α] (p : Row α) (x y : α) : α :=
  6*p.a*x*x*y*y + 3*p.b*x*y*(x+y) + p.c*(x*x+y*y+4*x*y) + 3*p.d*(x+y) + 6*p.e

def passes (p : Row ℤ) (x y : ℤ) : Bool :=
  decide (0 < eval p x) && decide (0 < eval p y) && decide (0 < mixed p x y) &&
    decide (0 < mixed p y x) && decide (0 < middle p x y)

/-- Verify a proposed lower bound on D and an offset h. The cut point is
the integer part of d/q. The last zero count is bounded using D < qR. -/
def check (R q d h : ℕ) : Bool :=
  let m := d / q
  let u := (q * R - 1) / (q - h)
  decide (4 * (d - 1)^2 ≤ R^3) && decide (2 * h ≤ q - 2) &&
  passes (row R q h d 1) 1 m && passes (row R q h d 0) (m + 1 : ℕ) u

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite
