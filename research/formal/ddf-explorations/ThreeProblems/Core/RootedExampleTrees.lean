import Mathlib

/-! Rooted directed trees with freely repeated vertices. Each edge contributes
one free vertex to the homomorphism count. -/

namespace ThreeProblems.Core.RootedExample

open scoped BigOperators

inductive Tree where
  | one
  | pred (t : Tree)
  | succ (t : Tree)
  | fork (t u : Tree)
  deriving Repr, Inhabited

def Tree.free : Tree → ℕ
  | .one => 0
  | .pred t | .succ t => t.free + 1
  | .fork t u => t.free + u.free

/-- Count order-preserving assignments of the free vertices with a fixed root. -/
def Tree.value {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] :
    Tree → Fin n → ℤ
  | .one, _ => 1
  | .pred t, x => ∑ y, if r y x then t.value r y else 0
  | .succ t, x => ∑ y, if r x y then t.value r y else 0
  | .fork t u, x => t.value r x * u.value r x

end ThreeProblems.Core.RootedExample
