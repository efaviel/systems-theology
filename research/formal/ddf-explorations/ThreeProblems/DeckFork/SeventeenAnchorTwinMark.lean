import DeckFork.SeventeenAnchorFourReversal
import Mathlib.Logic.Equiv.Fintype

/-! In a nine-card consisting of four fixed points and five twins, an
isomorphism can always send the five prescribed twins to the five
prescribed twins, even when the twin class contains additional points. -/

namespace DeckFork.SeventeenAnchor.FourReversal
open scoped Classical
noncomputable section

private theorem rows_refl {V : Type} (q : V→V→Prop) (x : V) : SameRows q x x := fun _ => ⟨Iff.rfl,Iff.rfl⟩
private theorem rows_between {V : Type} {q : V→V→Prop} {x y v : V} (hx : SameRows q x v) (hy : SameRows q y v) :
    SameRows q x y := fun z => ⟨(hx z).1.trans (hy z).1.symm,(hx z).2.trans (hy z).2.symm⟩
private theorem rows_iso {V W : Type} {p : V→V→Prop} {q : W→W→Prop} (e : p ≃r q) {x y : V}
    (h : SameRows p x y) : SameRows q (e x) (e y) := by
  intro t
  obtain ⟨z,rfl⟩ := e.surjective t
  exact ⟨e.map_rel_iff.trans ((h z).1.trans e.map_rel_iff.symm),
    e.map_rel_iff.trans ((h z).2.trans e.map_rel_iff.symm)⟩

private theorem normalize {I V : Type} [Finite I] {q : V→V→Prop} (v : V) (a b : I→V)
    (one : Function.Injective a) (two : Function.Injective b) (ar : ∀i,SameRows q (a i) v)
    (br : ∀i,SameRows q (b i) v) : ∃ e : q ≃r q,∀i,e (a i)=b i := by
  classical
  let C (x : V) := SameRows q x v
  let A (i : I) : Subtype C := ⟨a i,ar i⟩
  let B (i : I) : Subtype C := ⟨b i,br i⟩
  obtain ⟨u,aligned⟩ := Equiv.Perm.exists_extending_pair A B
    (fun _ _ h => one (congrArg Subtype.val h)) (fun _ _ h => two (congrArg Subtype.val h))
  let g := u.subtypeCongr (Equiv.refl {x // ¬C x})
  have row (x : V) : SameRows q (g x) x := by
    by_cases yes : C x
    · have val : g x=(u ⟨x,yes⟩).val := Equiv.Perm.subtypeCongr.left_apply _ _ yes
      rw [val]
      exact rows_between (u ⟨x,yes⟩).property yes
    · have val : g x=x := Equiv.Perm.subtypeCongr.right_apply _ _ yes
      rw [val]
      exact rows_refl q x
  let e : q ≃r q := ⟨g,fun {x y} => ((row x) (g y)).1.trans ((row y) x).2⟩
  refine ⟨e,fun i => ?_⟩
  change g (a i)=b i
  have oneStep : g (a i)=(u (A i)).val := Equiv.Perm.subtypeCongr.left_apply u _ (show C (a i) from ar i)
  exact oneStep.trans (congrArg (fun z : Subtype C => z.val) (aligned i))

abbrev Card := Fin 5 ⊕ Fin 4

/-- A block of five interchangeable points together with a four-point
remainder. Sign zero places a fixed point below all five, and sign two
places it above all five. -/
def pointed (F : Fin 4→Fin 4→Prop) (v : Fin 4→ℕ) : Card→Card→Prop
  | .inl _,.inl _ => False
  | .inl _,.inr x => v x=2
  | .inr x,.inl _ => v x=0
  | .inr x,.inr y => F x y

private theorem block_rows (F : Fin 4→Fin 4→Prop) (v : Fin 4→ℕ) (i j : Fin 5) :
    SameRows (pointed F v) (.inl i) (.inl j) := by
  rintro (z|z) <;> exact ⟨Iff.rfl,Iff.rfl⟩

private theorem overlaps {r s : Card→Card→Prop} (e : r ≃r s) : ∃ i j : Fin 5,e (.inl i)=.inl j := by
  by_contra! no
  have right (i : Fin 5) : ∃j : Fin 4,e (.inl i)=.inr j := by
    cases h : e (.inl i) with
    | inl j => exact False.elim (no i j h)
    | inr j => exact ⟨j,rfl⟩
  choose f hf using right
  have inj : Function.Injective f := by
    intro i j h
    exact Sum.inl.inj (e.injective ((hf i).trans ((congrArg Sum.inr h).trans (hf j).symm)))
  have bad := Fintype.card_le_of_injective f inj
  simp at bad

theorem extract_mark {F : Fin 4→Fin 4→Prop} {u v : Fin 4→ℕ} (ub : ∀x,u x≤2) (vb : ∀x,v x≤2)
    (anti : Nonempty (pointed F u ≃r (fun x y => pointed F v y x))) :
    ∃ h : Equiv.Perm (Fin 4),(∀x y,F (h y) (h x) ↔ F x y) ∧ ∀x,u x+v (h x)=2 := by
  obtain ⟨e⟩ := anti
  obtain ⟨i,j,shared⟩ := overlaps e
  let q (x y : Card) := pointed F v y x
  have br (a b : Fin 5) : SameRows q (.inl a) (.inl b) :=
    fun z => ⟨(block_rows F v a b z).2,(block_rows F v a b z).1⟩
  have ar (t : Fin 5) : SameRows q (e (.inl t)) (.inl j) := shared ▸ rows_iso e (block_rows F u t i)
  obtain ⟨g,hg⟩ := normalize (.inl j) (fun a : Fin 5 => e (.inl a)) Sum.inl
    (e.injective.comp Sum.inl_injective) Sum.inl_injective ar (fun a => br a j)
  let f := e.trans g
  have fixed (t : Fin 5) : f (.inl t)=.inl t := hg t
  have right (t : Fin 4) : ∃w : Fin 4,f (.inr t)=.inr w := by
    cases eq : f (.inr t) with
    | inr w => exact ⟨w,rfl⟩
    | inl w => exact nomatch f.injective (eq.trans (fixed w).symm)
  choose p hp using right
  have one : Function.Injective p := fun x y v => Sum.inr.inj (f.injective
    ((hp x).trans ((congrArg Sum.inr v).trans (hp y).symm)))
  let h := Equiv.ofBijective p (Finite.injective_iff_bijective.1 one)
  refine ⟨h,fun x y => ?_,fun x => ?_⟩
  · have z := f.map_rel_iff (a:=Sum.inr x) (b:=Sum.inr y)
    rw [hp,hp] at z
    exact z
  · have lo := f.map_rel_iff (a:=Sum.inr x) (b:=Sum.inl 0)
    have hi := f.map_rel_iff (a:=Sum.inl 0) (b:=Sum.inr x)
    rw [hp,fixed] at lo hi
    change v (p x)=2 ↔ u x=0 at lo
    change v (p x)=0 ↔ u x=2 at hi
    change u x+v (p x)=2
    have := ub x
    have := vb (p x)
    omega

#print axioms extract_mark
end
end DeckFork.SeventeenAnchor.FourReversal

