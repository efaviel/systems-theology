import FastChiral.AlignedTetrahedra
import FastChiral.TetrahedronGeometry

namespace FastChiral.Tetrahedron

private def expand : Punctured.Vertex (Fin 3) ≃ Vertex where
  toFun
    | .low a => .low a
    | .x i => .mid (i,false)
    | .y i => .mid (i,true)
    | .high a => .high a
  invFun
    | .low a => .low a
    | .mid (i,false) => .x i
    | .mid (i,true) => .y i
    | .high a => .high a
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z with
    | low i | high i => rfl
    | mid e => rcases e with ⟨i,_|_⟩ <;> rfl

private abbrev Transitive {X : Type*} (r : X → X → Prop) := ∀ {a b c},r a b → r b c → r a c

private theorem transfer {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (e : r ≃r s) (h : Transitive s → Nonempty (s ≃r Function.swap s)) (ht : Transitive r) :
    Nonempty (r ≃r Function.swap r) := by
  have hs : Transitive s := fun a b => e.symm.map_rel_iff.mp (ht (e.symm.map_rel_iff.mpr a) (e.symm.map_rel_iff.mpr b))
  obtain ⟨d⟩ := h hs
  let rev : Function.swap s ≃r Function.swap r := ⟨e.symm.toEquiv,fun {_ _} => e.symm.map_rel_iff⟩
  exact ⟨e.trans (d.trans rev)⟩

private noncomputable def slice (f : Equiv.Perm Edge) (c d : Bool) (h : ∀ i, (f (i,c)).2=d) :
    Equiv.Perm (Fin 3) := by
  let a := fun i : Fin 3 => (f (i,c)).1
  have inj : Function.Injective a := by
    intro i j he
    have eq : f (i,c)=f (j,c) := Prod.ext he ((h i).trans (h j).symm)
    exact congrArg Prod.fst (f.injective eq)
  exact Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj)

private theorem slice_eq {f : Equiv.Perm Edge} {c d : Bool} (h : ∀ i, (f (i,c)).2=d) (i) :
    f (i,c)=(slice f c d h i,d) := Prod.ext rfl (h i)

private def alignedIso {f : Equiv.Perm Edge} {u v : Equiv.Perm (Fin 3)}
    (left : ∀ i,f (i,false)=(u i,false)) (right : ∀ i,f (i,true)=(v i,true))
    (B : End → End → Prop) : Aligned.glued u v B ≃r raw f B where
  toEquiv := expand
  map_rel_iff' := by
    intro i j
    cases i <;> cases j <;> simp only [expand,Equiv.coe_fn_mk,raw,Aligned.glued,left,right]
    case low.x i j => cases i <;> simp [incident,Punctured.touch]
    case low.y i j => cases i <;> simp [incident,Punctured.opposite]
    case x.high i j => cases j <;> simp [incident,Punctured.touch]
    case y.high i j => cases j <;> simp [incident,Punctured.opposite]

private def puncturedIso {f : Equiv.Perm Edge} {u v : Equiv.Perm (Fin 3)}
    (left : ∀ i,f (i,false)=(u i,true)) (right : ∀ i,f (i,true)=(v i,false))
    (B : End → End → Prop) : Punctured.glued u v B ≃r raw f B where
  toEquiv := expand
  map_rel_iff' := by
    intro i j
    cases i <;> cases j <;> simp only [expand,Equiv.coe_fn_mk,raw,Punctured.glued,left,right]
    case low.x i j => cases i <;> simp [incident,Punctured.touch]
    case low.y i j => cases i <;> simp [incident,Punctured.opposite]
    case x.high i j => cases j <;> simp [incident,Punctured.opposite]
    case y.high i j => cases j <;> simp [incident,Punctured.touch]

private theorem normalized_selfDual (f : Equiv.Perm Edge) (B : End → End → Prop) (c : Bool)
    (h : ∀ e : Edge, (f e).2 = if c then !e.2 else e.2) (ht : Transitive (raw f B)) :
    Nonempty (raw f B ≃r Function.swap (raw f B)) := by
  cases c with
  | false =>
    have h0 (i) : (f (i,false)).2=false := h (i,false)
    have h1 (i) : (f (i,true)).2=true := h (i,true)
    let e := alignedIso (slice_eq h0) (slice_eq h1) B
    apply transfer e.symm _ ht
    exact Aligned.selfDual _ _ (by decide +kernel) _
  | true =>
    have h0 (i) : (f (i,false)).2=true := h (i,false)
    have h1 (i) : (f (i,true)).2=false := h (i,true)
    let e := puncturedIso (slice_eq h0) (slice_eq h1) B
    exact transfer e.symm (Punctured.selfDual _ _ _) ht

/-- Every transitive order formed by gluing two tetrahedra on their six
edge labels is self-dual, for an arbitrary edge bijection and arbitrary
transitive extremal comparisons. -/
theorem selfDual (f : Equiv.Perm Edge) (B : End → End → Prop)
    (ht : ∀ {a b c},raw f B a b → raw f B b c → raw f B a c) :
    Nonempty (raw f B ≃r Function.swap (raw f B)) := by
  obtain ⟨p,q,c,h⟩ := normalize f
  exact transfer (changeIso f B p q) (normalized_selfDual _ _ c h) ht

theorem vertexCount : Fintype.card Vertex=14 := by decide +kernel

/-- The result applies to any relabeling of the fourteen vertices. -/
theorem of_presentation {X : Type*} {r : X → X → Prop} (f : Equiv.Perm Edge)
    (B : End → End → Prop) (e : r ≃r raw f B)
    (ht : ∀ {a b c},r a b → r b c → r a c) : Nonempty (r ≃r Function.swap r) :=
  transfer e (selfDual f B) ht

#print axioms of_presentation
#print axioms selfDual
#print axioms vertexCount

end FastChiral.Tetrahedron
