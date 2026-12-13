import Init

/-! Binary tables of fixed-width natural numbers. Each leaf packs sixteen entries. -/

namespace FiveRows

inductive WordTree where
  | leaf (word : Nat)
  | node (left right : WordTree)
  deriving Inhabited

def WordTree.word : WordTree → Nat → Nat
  | .leaf v, _ => v
  | .node a b, i => if i % 2 == 0 then a.word (i / 2) else b.word (i / 2)

def get (t : WordTree) (i : Nat) : Nat :=
  ((t.word (i / 16)) >>> (40 * (i % 16))) % (2^40)

end FiveRows
