import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic

/-! Two incidence systems share middle vertices. A lower central star
is paired with the complement of an upper central star. The remaining
star-to-complement and complement-to-star matches are independent. -/

namespace FastChiral.Punctured

inductive Vertex (α : Type*) where
  | low (i : Option α)
  | x (i : α)
  | y (i : α)
  | high (i : Option α)
  deriving DecidableEq

variable {α : Type*}

def touch (i : α) : Option α → Prop
  | none => True
  | some a => a=i

def opposite (i : α) : Option α → Prop
  | none => False
  | some a => a≠i

/-- The extremal comparisons may be chosen freely subject to transitivity. -/
def glued (u v : Equiv.Perm α) (boundary : Option α → Option α → Prop) :
    Vertex α → Vertex α → Prop
  | .low a,.x i => touch i a
  | .low a,.y i => opposite i a
  | .x i,.high b => opposite (u i) b
  | .y i,.high b => touch (v i) b
  | .low a,.high b => boundary a b
  | _,_ => False

def swap (u v : Equiv.Perm α) : Equiv.Perm (Vertex α) where
  toFun
    | .low i => .high (i.map v)
    | .x i => .y i
    | .y i => .x (u.symm (v i))
    | .high i => .low (i.map u.symm)
  invFun
    | .low i => .high (i.map u)
    | .x i => .y (v.symm (u i))
    | .y i => .x i
    | .high i => .low (i.map v.symm)
  left_inv z := by cases z with
    | low i | high i => cases i <;> simp
    | x i | y i => simp
  right_inv z := by cases z with
    | low i | high i => cases i <;> simp
    | x i | y i => simp

private structure Admissible (u v : Equiv.Perm α) (B : Option α → Option α → Prop) : Prop where
  fromCenter : ∀ j, B none (some j)
  toCenter : ∀ i, B (some i) none
  through : ∀ i j, j≠u i ∨ j≠v i → B (some i) (some j)

private theorem admissible_of_trans [Nontrivial α] (u v : Equiv.Perm α)
    (B : Option α → Option α → Prop)
    (ht : ∀ {a b c}, glued u v B a b → glued u v B b c → glued u v B a c) :
    Admissible u v B := by
  constructor
  · intro j
    obtain ⟨k,ne⟩ := exists_ne j
    apply ht (a:=.low none) (b:=.x (u.symm k)) (c:=.high (some j))
    · trivial
    · simpa [glued,opposite] using ne.symm
  · intro i
    obtain ⟨k,ne⟩ := exists_ne i
    exact ht (a:=.low (some i)) (b:=.y k) (c:=.high none) ne.symm trivial
  · intro i j h
    rcases h with a|b
    · exact ht (a:=.low (some i)) (b:=.x i) (c:=.high (some j)) rfl a
    · apply ht (a:=.low (some i)) (b:=.y (v.symm j)) (c:=.high (some j))
      · intro eq
        exact b (by rw [eq,Equiv.apply_symm_apply])
      · exact (v.apply_symm_apply j).symm

private theorem reverse_boundary {u v : Equiv.Perm α} {B : Option α → Option α → Prop}
    (hb : Admissible u v B) (i j : Option α) :
    B (j.map u.symm) (i.map v) ↔ B i j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact iff_of_true (hb.toCenter _) (hb.fromCenter _)
  | some i =>
    cases j with
    | none => exact iff_of_true (hb.fromCenter _) (hb.toCenter _)
    | some j =>
      change B (some (u.symm j)) (some (v i)) ↔ B (some i) (some j)
      by_cases fixed : j=u i ∧ j=v i
      · rw [← fixed.2, fixed.1, Equiv.symm_apply_apply]
      · apply iff_of_true
        · apply hb.through
          by_contra! bad
          have hi : i=u.symm j := v.injective bad.2
          apply fixed
          exact ⟨by rw [hi,Equiv.apply_symm_apply], by simpa using bad.1.symm⟩
        · exact hb.through _ _ (not_and_or.mp fixed)

private theorem reverse_rel {u v : Equiv.Perm α} {B : Option α → Option α → Prop}
    (hb : Admissible u v B) (i j : Vertex α) :
    glued u v B (swap u v j) (swap u v i) ↔ glued u v B i j := by
  cases i <;> cases j <;> simp only [swap, Equiv.coe_fn_mk, glued]
  case low.x i j =>
    cases i <;> simp [touch]
  case low.y i j =>
    cases i <;> simp [opposite]
  case low.high i j => exact reverse_boundary hb i j
  case x.high i j =>
    cases j <;> simp [opposite,Equiv.symm_apply_eq]
  case y.high i j =>
    cases j <;> simp [touch]

/-- With three unmarked extrema per side these are arbitrary gluings of
two tetrahedra whose chosen central stars are disjoint. All possible
outer comparisons compatible with transitivity admit the same reversal. -/
theorem selfDual [Nontrivial α] (u v : Equiv.Perm α) (B : Option α → Option α → Prop)
    (ht : ∀ {a b c}, glued u v B a b → glued u v B b c → glued u v B a c) :
    Nonempty (glued u v B ≃r Function.swap (glued u v B)) := by
  exact ⟨⟨swap u v,fun {i j} => reverse_rel (admissible_of_trans u v B ht) i j⟩⟩

#print axioms selfDual

end FastChiral.Punctured
