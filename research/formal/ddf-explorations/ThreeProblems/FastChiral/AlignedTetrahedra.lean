import FastChiral.PuncturedTetrahedra
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace FastChiral.Aligned

open Punctured (Vertex touch opposite)

variable {α : Type*}

/-- In this alignment the two central stars use the same middle vertices. -/
def glued (u v : Equiv.Perm α) (B : Option α → Option α → Prop) :
    Vertex α → Vertex α → Prop
  | .low a,.x i => touch i a
  | .low a,.y i => opposite i a
  | .x i,.high b => touch (u i) b
  | .y i,.high b => opposite (v i) b
  | .low a,.high b => B a b
  | _,_ => False

private theorem saturated [Nonempty α] (u v : Equiv.Perm α)
    (third : ∀ a b : α, ∃ c, c≠a ∧ c≠b) (B : Option α → Option α → Prop)
    (ht : ∀ {a b c}, glued u v B a b → glued u v B b c → glued u v B a c) :
    ∀ a b,B a b := by
  rintro (_|i) (_|j)
  · exact ht (a:=.low none) (b:=.x (Classical.arbitrary α)) (c:=.high none) trivial trivial
  · exact ht (a:=.low none) (b:=.x (u.symm j)) (c:=.high (some j)) trivial (u.apply_symm_apply j).symm
  · exact ht (a:=.low (some i)) (b:=.x i) (c:=.high none) rfl trivial
  · obtain ⟨k,hi,hj⟩ := third i (v.symm j)
    apply ht (a:=.low (some i)) (b:=.y k) (c:=.high (some j)) hi.symm
    intro e
    exact hj (by rw [e,v.symm_apply_apply])

private def swap (a b r s : Equiv.Perm α) : Equiv.Perm (Vertex α) where
  toFun
    | .low i => .high (i.map a)
    | .x i => .x (r i)
    | .y i => .y (s i)
    | .high i => .low (i.map b)
  invFun
    | .low i => .high (i.map b.symm)
    | .x i => .x (r.symm i)
    | .y i => .y (s.symm i)
    | .high i => .low (i.map a.symm)
  left_inv z := by cases z with
    | low i | high i => cases i <;> simp
    | x i | y i => simp
  right_inv z := by cases z with
    | low i | high i => cases i <;> simp
    | x i | y i => simp

private theorem reverse_rel {u v a b r s : Equiv.Perm α}
    {B : Option α → Option α → Prop} (hb : ∀ i j,B i j)
    (ar : ∀ i,u (r i)=a i) (as' : ∀ i,v (s i)=a i)
    (br : ∀ i,r i=b (u i)) (bs : ∀ i,s i=b (v i)) (i j : Vertex α) :
    glued u v B (swap a b r s j) (swap a b r s i) ↔ glued u v B i j := by
  cases i <;> cases j <;> simp only [swap, Equiv.coe_fn_mk, glued]
  case low.x i j => cases i <;> simp [touch,ar]
  case low.y i j => cases i <;> simp [opposite,as']
  case low.high i j => exact iff_of_true (hb _ _) (hb _ _)
  case x.high i j => cases j <;> simp [touch,br]
  case y.high i j => cases j <;> simp [opposite,bs]

/-- Conjugating a permutation to its inverse coordinates the independent
identifications of star edges and opposite edges. -/
theorem selfDual [Fintype α] [Nonempty α] (u v : Equiv.Perm α)
    (third : ∀ a b : α, ∃ c, c≠a ∧ c≠b) (B : Option α → Option α → Prop)
    (ht : ∀ {a b c}, glued u v B a b → glued u v B b c → glued u v B a c) :
    Nonempty (glued u v B ≃r Function.swap (glued u v B)) := by
  classical
  let w := u⁻¹ * v
  have conj : IsConj w w⁻¹ := Equiv.Perm.isConj_of_cycleType_eq (Equiv.Perm.cycleType_inv w).symm
  obtain ⟨h,eq⟩ := isConj_iff.mp conj
  have whw : w*h*w=h := by
    calc
      w*h*w = w*(h*w*h⁻¹)*h := by group
      _ = h := by rw [eq]; group
  have law (i : α) : v (h (w i))=u (h i) := by
    have k := congrArg (fun q : Equiv.Perm α => u (q i)) whw
    simpa [w,Equiv.Perm.mul_apply] using k
  let a := u*h
  let b := h*u⁻¹
  let s := h*w
  refine ⟨⟨swap a b h s,fun {i j} => reverse_rel (u:=u) (v:=v)
    (saturated u v third B ht) (fun _ => rfl) law ?_ (fun _ => rfl) i j⟩⟩
  intro i
  simp [b]

#print axioms selfDual

end FastChiral.Aligned
