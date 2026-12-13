import Mathlib.Order.RelIso.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Sum

/-! Induced embeddings across a parallel or ordinal decomposition. -/

namespace DeckLocal.Components

variable {I A B : Type}

/-- Both directions across the cut are constant. Parallel composition uses
two false values, and ordinal composition uses true from left to right. -/
def join (lr rl : Prop) (a : A → A → Prop) (b : B → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl x,.inl y => a x y
  | .inl _,.inr _ => lr
  | .inr _,.inl _ => rl
  | .inr x,.inr y => b x y

abbrev restrict (p : I → I → Prop) (S : Set I) : S → S → Prop :=
  fun x y => p x.val y.val

def matchesCut (lr rl : Prop) (p : I → I → Prop) (S : Set I) : Prop :=
  ∀ x∈S, ∀ y∉S, (p x y ↔ lr) ∧ (p y x ↔ rl)

variable {lr rl : Prop} {p : I → I → Prop} {a : A → A → Prop} {b : B → B → Prop}

def leftSet (f : p ↪r join lr rl a b) : Set I := {i | (f i).isLeft}

abbrev Fiber (S : Set I) := {f : p ↪r join lr rl a b // leftSet f = S}

private theorem isLeft_at {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S)
    (x : I) : (f.val x).isLeft ↔ x∈S := by
  change x∈leftSet f.val ↔ _
  rw [f.property]

private theorem isRight_at {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S)
    (x : I) : (f.val x).isRight ↔ x∉S := by
  rw [←isLeft_at f x]
  cases f.val x <;> simp

private def leftValue {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S)
    (x : S) : A := (f.val x.val).getLeft ((isLeft_at f x.val).mpr x.property)

private def rightValue {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S)
    (x : ↥(Sᶜ : Set I)) : B := (f.val x.val).getRight ((isRight_at f x.val).mpr x.property)

private theorem value_left {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S)
    (x : S) : f.val x.val = Sum.inl (leftValue f x) := by
  exact Sum.eq_left_iff_getLeft_eq.mpr ⟨_,rfl⟩

private theorem value_right {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S)
    (x : ↥(Sᶜ : Set I)) : f.val x.val = Sum.inr (rightValue f x) := by
  exact Sum.eq_right_iff_getRight_eq.mpr ⟨_,rfl⟩

private def leftPart {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S) :
    restrict p S ↪r a where
  toFun := leftValue f
  inj' := by
    intro x y e
    exact Subtype.ext (f.val.injective ((value_left f x).trans ((congrArg Sum.inl e).trans (value_left f y).symm)))
  map_rel_iff' := by
    intro x y
    have h := f.val.map_rel_iff (a:=x.val) (b:=y.val)
    rw [value_left f x,value_left f y] at h
    exact h

private def rightPart {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S) :
    restrict p Sᶜ ↪r b where
  toFun := rightValue f
  inj' := by
    intro x y e
    exact Subtype.ext (f.val.injective ((value_right f x).trans ((congrArg Sum.inr e).trans (value_right f y).symm)))
  map_rel_iff' := by
    intro x y
    have h := f.val.map_rel_iff (a:=x.val) (b:=y.val)
    rw [value_right f x,value_right f y] at h
    exact h

private theorem cut_of_fiber {S : Set I} (f : Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S) :
    matchesCut lr rl p S := by
  intro x hx y hy
  have h := f.val.map_rel_iff (a:=x) (b:=y)
  have g := f.val.map_rel_iff (a:=y) (b:=x)
  have l := value_left f ⟨x,hx⟩
  have r := value_right f ⟨y,hy⟩
  change f.val x = _ at l
  change f.val y = _ at r
  rw [l,r] at h g
  exact ⟨h.symm,g.symm⟩

private noncomputable def merged (S : Set I) (l : restrict p S ↪r a) (r : restrict p Sᶜ ↪r b) :
    I → A ⊕ B := by
  classical
  exact fun i => if h : i∈S then .inl (l ⟨i,h⟩) else .inr (r ⟨i,h⟩)

private theorem merged_left {S : Set I} (l : restrict p S ↪r a) (r : restrict p Sᶜ ↪r b)
    (x : I) (h : x∈S) : merged S l r x = .inl (l ⟨x,h⟩) := by simp [merged,h]

private theorem merged_right {S : Set I} (l : restrict p S ↪r a) (r : restrict p Sᶜ ↪r b)
    (x : I) (h : x∉S) : merged S l r x = .inr (r ⟨x,h⟩) := by simp [merged,h]

private noncomputable def glue {S : Set I} (h : matchesCut lr rl p S)
    (l : restrict p S ↪r a) (r : restrict p Sᶜ ↪r b) :
    Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S := by
  let f : p ↪r join lr rl a b := {
    toFun := merged S l r
    inj' := by
      intro x y e
      by_cases hx : x∈S <;> by_cases hy : y∈S
      · rw [merged_left _ _ _ hx,merged_left _ _ _ hy] at e
        exact congrArg Subtype.val (l.injective (Sum.inl.inj e))
      · rw [merged_left _ _ _ hx,merged_right _ _ _ hy] at e
        contradiction
      · rw [merged_right _ _ _ hx,merged_left _ _ _ hy] at e
        contradiction
      · rw [merged_right _ _ _ hx,merged_right _ _ _ hy] at e
        exact congrArg Subtype.val (r.injective (Sum.inr.inj e))
    map_rel_iff' := by
      intro x y
      change join lr rl a b (merged S l r x) (merged S l r y) ↔ p x y
      by_cases hx : x∈S <;> by_cases hy : y∈S
      · rw [merged_left _ _ _ hx,merged_left _ _ _ hy]
        exact l.map_rel_iff
      · rw [merged_left _ _ _ hx,merged_right _ _ _ hy]
        exact (h x hx y hy).1.symm
      · rw [merged_right _ _ _ hx,merged_left _ _ _ hy]
        exact (h y hy x hx).2.symm
      · rw [merged_right _ _ _ hx,merged_right _ _ _ hy]
        exact r.map_rel_iff }
  refine ⟨f,?_⟩
  ext x
  change (merged S l r x).isLeft ↔ x∈S
  by_cases hx : x∈S
  · simp [merged_left _ _ _ hx,hx]
  · simp [merged_right _ _ _ hx,hx]

/-- A labeled embedding with prescribed left preimage splits into a
compatible left embedding and a completely independent right embedding. -/
noncomputable def fiberEquiv (S : Set I) :
    Fiber (p:=p) (a:=a) (b:=b) (lr:=lr) (rl:=rl) S ≃
    {_l : restrict p S ↪r a // matchesCut lr rl p S} × (restrict p Sᶜ ↪r b) where
  toFun f := (⟨leftPart f,cut_of_fiber f⟩,rightPart f)
  invFun u := glue u.1.property u.1.val u.2
  left_inv f := by
    apply Subtype.ext
    ext x
    change merged S (leftPart f) (rightPart f) x = f.val x
    by_cases hx : x∈S
    · exact (merged_left _ _ _ hx).trans (value_left f ⟨x,hx⟩).symm
    · exact (merged_right _ _ _ hx).trans (value_right f ⟨x,hx⟩).symm
  right_inv u := by
    obtain ⟨⟨l,h⟩,r⟩ := u
    apply Prod.ext
    · apply Subtype.ext
      ext x
      have e := value_left (glue h l r) x
      change merged S l r x.val = Sum.inl (leftValue (glue h l r) x) at e
      rw [merged_left _ _ _ x.property] at e
      exact (Sum.inl.inj e).symm
    · ext x
      have e := value_right (glue h l r) x
      change merged S l r x.val = Sum.inr (rightValue (glue h l r) x) at e
      rw [merged_right _ _ _ x.property] at e
      exact (Sum.inr.inj e).symm

end DeckLocal.Components
