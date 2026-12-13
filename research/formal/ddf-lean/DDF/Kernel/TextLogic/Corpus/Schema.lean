import TextLogic.Reason.Prop

/-! Bit-packed syntax is data. The model theorem reduces over decoded
formulas and replay checks the decoded trees against the actual grounding. -/
namespace DDF.Kernel.TextLogicBridge.Corpus
open TextLogic

abbrev F := PForm Nat

/-- Even codes are atoms. Odd trailers encode unary and binary nodes.
The 20-bit length is the number of bits occupied by the left subterm.
Fuel bounds decoding even for malformed input, which must then fail replay. -/
def unpack : Nat → Nat → F
  | 0, _ => .ff
  | _+1, 0 => .atom 0
  | n+1, v+1 =>
    -- Force a numeric constructor before reusing a nested slice.
    let k := v + 1
    if k % 2 == 0 then .atom (k >>> 1)
    else if k == 7 then .tt
    else if k == 15 then .ff
    else if k % 8 == 7 then .neg (unpack n ((k >>> 3) - 2))
    else
      let w := (k >>> 3) % 1048576
      let a := unpack n ((k >>> 23) % (1 <<< w))
      let b := unpack n (k >>> (23 + w))
      if k % 8 == 1 then .and a b else if k % 8 == 3 then .or a b else .imp a b

def joinBits (w a b : Nat) := (a <<< w) + b

def packed (k : Nat) := unpack 65536 k

structure Finding where
  indices : List Nat
  premises : List F
  goal : F
  sound : ∀ v : Nat → Bool, (∀ f ∈ premises, PForm.eval v f = true) → PForm.eval v goal = true

structure Block where
  id : String
  forms : List F
  name : Lean.Name
  witness : ∃ v : Nat → Bool, ∀ f ∈ forms, PForm.eval v f = true
  forced : List Finding

theorem forward {a b : F} {v : Nat → Bool}
    (h : PForm.eval v (.imp a b) = true) (p : PForm.eval v a = true) :
    PForm.eval v b = true := by
  simpa only [PForm.eval, p, Bool.not_true, Bool.false_or] using h

theorem andLeft {a b : F} {v : Nat → Bool}
    (h : PForm.eval v (.and a b) = true) : PForm.eval v a = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

theorem andRight {a b : F} {v : Nat → Bool}
    (h : PForm.eval v (.and a b) = true) : PForm.eval v b = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

end DDF.Kernel.TextLogicBridge.Corpus
