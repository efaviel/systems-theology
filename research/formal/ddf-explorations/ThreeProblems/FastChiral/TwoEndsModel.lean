import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic

namespace FastChiral.TwoEnds

abbrev Tag := Option Bool
abbrev Table := Tag → Tag → Nat
abbrev Boundary := Bool → Bool → Bool
abbrev Middle (T : Table) := Σ a : Tag, Σ b : Tag, Fin (T a b)
abbrev Vertex (T : Table) := Bool ⊕ (Middle T ⊕ Bool)

def touches (i : Bool) (a : Tag) : Bool := a.isNone || a == some i

def raw (T : Table) (B : Boundary) : Vertex T → Vertex T → Prop
  | .inl i,.inr (.inl m) => touches i m.1 = true
  | .inr (.inl m),.inr (.inr j) => touches j m.2.1 = true
  | .inl i,.inr (.inr j) => B i j = true
  | _,_ => False

instance (T : Table) (B : Boundary) : DecidableRel (raw T B) := fun x y => by
  rcases x with x|(x|x) <;> rcases y with y|(y|y) <;> simp only [raw] <;> infer_instance

def transpose (T : Table) (B : Boundary) :
    Function.swap (raw T B) ≃r raw (Function.swap T) (Function.swap B) where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl ⟨a,b,i⟩) => .inr (.inl ⟨b,a,i⟩)
    | .inr (.inr i) => .inl i
  invFun
    | .inl i => .inr (.inr i)
    | .inr (.inl ⟨a,b,i⟩) => .inr (.inl ⟨b,a,i⟩)
    | .inr (.inr i) => .inl i
  left_inv z := by rcases z with i|(⟨a,b,i⟩|j) <;> rfl
  right_inv z := by rcases z with i|(⟨a,b,i⟩|j) <;> rfl
  map_rel_iff' := by
    rintro (i|(⟨a,b,i⟩|i)) (j|(⟨c,d,j⟩|j)) <;> rfl

def Lawful (T : Table) (B : Boundary) : Prop :=
  ∀ i j, 0<T (some i) (some j) → B i j=true

theorem lawful_of_trans {T : Table} {B : Boundary}
    (h : ∀ {a b c},raw T B a b → raw T B b c → raw T B a c) : Lawful T B := by
  intro i j pos
  let m : Middle T := ⟨some i,some j,⟨0,pos⟩⟩
  apply h (a:=.inl i) (b:=.inr (.inl m)) (c:=.inr (.inr j))
  · simp [m,raw,touches]
  · simp [m,raw,touches]

#print axioms transpose
#print axioms lawful_of_trans

end FastChiral.TwoEnds
