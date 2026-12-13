import DeckLocal.IdealThreeData
import Mathlib.Logic.Equiv.Fintype

/-! For at most three exceptional columns, a proper row mask is either a
singleton or the complement of a singleton. Its tagged histogram is recovered
from the separate column counts in each joint degree class. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

theorem masks_of_columns {α β : Type*} [DecidableEq β] (C : Finset β) (E : Finset α)
    (F G : α → Finset β) (S : Finset β) (small : C.card≤3)
    (subF : ∀ x∈E,F x⊆C) (subG : ∀ x∈E,G x⊆C)
    (proper : ∀ x∈E,0<(F x).card ∧ (F x).card<C.card)
    (same : ∀ x∈E,(F x).card=(G x).card)
    (mode : ∀ x∈E,∀ y∈E,(F x).card=(F y).card)
    (counts : ∀ y∈C,(E.filter (y∈F ·)).card=(E.filter (y∈G ·)).card) :
    (E.filter (F ·=S)).card=(E.filter (G ·=S)).card := by
  classical
  by_cases hit : ∃ a∈E,F a=S ∨ G a=S
  · obtain ⟨a,ha,which⟩ := hit
    have m : (F a).card=S.card := which.elim (fun h => h ▸ rfl) (fun h => (same a ha).trans (congrArg Finset.card h))
    have sub : S⊆C := which.elim (fun h => h ▸ subF a ha) (fun h => h ▸ subG a ha)
    have sizeF (x) (hx : x∈E) : (F x).card=S.card := (mode x hx a ha).trans m
    have sizeG (x) (hx : x∈E) : (G x).card=S.card := (same x hx).symm.trans (sizeF x hx)
    have pos := proper a ha
    have shape : S.card=1 ∨ C.card=S.card+1 := by omega
    rcases shape with one|co
    · obtain ⟨y,ys⟩ := card_eq_one.mp one
      have recognize (T : Finset β) (sz : T.card=S.card) : T=S ↔ y∈T := by
        constructor
        · rintro rfl
          rw [ys]
          exact mem_singleton_self _
        · intro hy
          apply Eq.symm
          apply eq_of_subset_of_card_le _ sz.le
          simpa [ys] using hy
      have left : E.filter (F ·=S)=E.filter (y∈F ·) := filter_congr fun x hx => recognize _ (sizeF x hx)
      have right : E.filter (G ·=S)=E.filter (y∈G ·) := filter_congr fun x hx => recognize _ (sizeG x hx)
      rw [left,right]
      exact counts y (sub (ys ▸ mem_singleton_self _))
    · have size : (C\S).card=1 := by rw [card_sdiff_of_subset sub]; omega
      obtain ⟨y,ys⟩ := card_eq_one.mp size
      have hy : y∈C\S := ys ▸ mem_singleton_self _
      have recognize (T : Finset β) (tC : T⊆C) (sz : T.card=S.card) : T=S ↔ y∉T := by
        constructor
        · rintro rfl
          exact (mem_sdiff.mp hy).2
        · intro no
          apply eq_of_subset_of_card_le _ sz.ge
          intro z hz
          by_contra nz
          have mm : z∈C\S := mem_sdiff.mpr ⟨tC hz,nz⟩
          have eq : z=y := mem_singleton.mp (ys ▸ mm)
          exact no (eq ▸ hz)
      have left : E.filter (F ·=S)=E.filter (y∉F ·) := filter_congr fun x hx => recognize _ (subF x hx) (sizeF x hx)
      have right : E.filter (G ·=S)=E.filter (y∉G ·) := filter_congr fun x hx => recognize _ (subG x hx) (sizeG x hx)
      rw [left,right]
      have aa := E.card_filter_add_card_filter_not (y∈F ·)
      have bb := E.card_filter_add_card_filter_not (y∈G ·)
      have cc := counts y (mem_sdiff.mp hy).1
      omega
  · push Not at hit
    have l : E.filter (F ·=S)=∅ := filter_eq_empty_iff.mpr fun x hx => (hit x hx).1
    have r : E.filter (G ·=S)=∅ := filter_eq_empty_iff.mpr fun x hx => (hit x hx).2
    rw [l,r]

private theorem card_refinement {α : Type*} [DecidableEq α] (E : Finset α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {x : E // p x.val} = (E.filter p).card := by
  let eqn : {x : E // p x.val} ≃ ↥(E.filter p) := {
    toFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.2,x.2⟩⟩
    invFun := fun x => ⟨⟨x.1,(mem_filter.mp x.2).1⟩,(mem_filter.mp x.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  simpa using Fintype.card_congr eqn

variable {n : ℕ}

def tagRows (r : Fin n → Fin n → Prop) [DecidableRel r] (C : Finset (Fin n)) (t : Height.Degree) :=
  (partialRows r C).filter fun x => Height.label r x=t

structure RowGeometry (r : Fin n → Fin n → Prop) [DecidableRel r] (C : Finset (Fin n)) : Prop where
  outside : ∀ {x y z},x∈partialRows r C → y∈partialRows r C → z∉C → (r x z ↔ r y z)
  column : ∀ {x y},x∈partialRows r C → y∈partialRows r C → Height.label r x=Height.label r y →
    ∀ z,r z x ↔ r z y

theorem RowGeometry.mode {r : Fin n → Fin n → Prop} [DecidableRel r] {C : Finset (Fin n)} (geo : RowGeometry r C)
    {x y} (hx : x∈partialRows r C) (hy : y∈partialRows r C) (d : outDeg r x=outDeg r y) :
    (rowMask r C x).card=(rowMask r C y).card := by
  have same : rowMask r (univ\C) x=rowMask r (univ\C) y := by
    ext z
    by_cases hz : z∈C
    · simp [rowMask,hz]
    · simp [rowMask,hz,geo.outside hx hy hz]
  rw [row_split r C x,row_split r C y,same] at d
  exact Nat.add_right_cancel d

theorem iso_of_tagged_rows (P : CausalSet (Fin n)) [DecidableRel P.before]
    (s : Fin n → Fin n → Prop) [DecidableRel s] (C : Finset (Fin n))
    (h : RegionAligned P.before s C) (geo : RowGeometry P.before C) (small : C.card≤3)
    (named : ∀ t,∀ z∈C,((tagRows P.before C t).filter (P.before · z)).card =
      ((tagRows P.before C t).filter (s · z)).card) : Nonempty (P.before ≃r s) := by
  classical
  let E := partialRows P.before C
  let u (x : ↥E) := (Height.label P.before x.1,rowMask P.before C x.1)
  let v (x : ↥E) := (Height.label P.before x.1,rowMask s C x.1)
  have tags (t : Height.Degree × Finset (Fin n)) :
      Fintype.card {x : ↥E // u x=t}=Fintype.card {x : ↥E // v x=t} := by
    obtain ⟨t,S⟩ := t
    rw [card_refinement E (fun x => (Height.label P.before x,rowMask P.before C x)=(t,S)),
      card_refinement E (fun x => (Height.label P.before x,rowMask s C x)=(t,S))]
    let Z := tagRows P.before C t
    have raw (q : Fin n → Fin n → Prop) [DecidableRel q] :
        E.filter (fun x => (Height.label P.before x,rowMask q C x)=(t,S))=Z.filter (rowMask q C ·=S) := by
      ext x
      simp [E,Z,tagRows,and_assoc]
    rw [raw,raw]
    apply masks_of_columns C Z _ _ S small
    · exact fun x _ => filter_subset _ _
    · exact fun x _ => filter_subset _ _
    · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
    · exact fun x _ => h.mask_card x
    · intro x hx y hy
      exact geo.mode (mem_filter.mp hx).1 (mem_filter.mp hy).1
        (congrArg Prod.fst ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    · intro z hz
      simpa [rowMask,hz] using named t z hz
  let pieces t := Fintype.equivOfCardEq (tags t)
  let m : Equiv.Perm (↥E) := Equiv.ofFiberEquiv pieces
  let p := m.subtypeCongr (Equiv.refl {x // x∉E})
  have matchTag (x : E) : v (m x)=u x := Equiv.ofFiberEquiv_map pieces x
  have row (x z : Fin n) : s (p x) z ↔ P.before x z := by
    by_cases act : x∈E
    · let i : E := ⟨x,act⟩
      have pi : p x=(m i).1 := Equiv.Perm.subtypeCongr.left_apply m _ act
      rw [pi]
      by_cases cz : z∈C
      · have masks : rowMask s C (m i).1=rowMask P.before C x := congrArg Prod.snd (matchTag i)
        have looks : z∈rowMask s C (m i).1 ↔ z∈rowMask P.before C x := masks ▸ Iff.rfl
        simpa [rowMask,cz] using looks
      exact (h.fixed _ z cz).symm.trans (geo.outside (m i).2 act cz)
    · have pi : p x=x := Equiv.Perm.subtypeCongr.right_apply m _ act
      rw [pi]
      exact (h.nonpartial act z).symm
  have col (x z : Fin n) : P.before x (p z) ↔ P.before x z := by
    by_cases act : z∈E
    · let i : E := ⟨z,act⟩
      have pi : p z=(m i).1 := Equiv.Perm.subtypeCongr.left_apply m _ act
      rw [pi]
      exact geo.column (m i).2 act (congrArg Prod.fst (matchTag i)) x
    have pi : p z=z := Equiv.Perm.subtypeCongr.right_apply m _ act
    rw [pi]
  exact ⟨⟨p,fun {x y} => (row x (p y)).trans (col x y)⟩⟩

theorem iso_of_named_columns (P : CausalSet (Fin n)) [DecidableRel P.before]
    (s : Fin n → Fin n → Prop) [DecidableRel s] (C : Finset (Fin n))
    (h : RegionAligned P.before s C) (cl : IsExceptionClass P.before C) (small : C.card≤3)
    (named : ∀ t,∀ z∈C,((tagRows P.before C t).filter (P.before · z)).card =
      ((tagRows P.before C t).filter (s · z)).card) : Nonempty (P.before ≃r s) := by
  apply iso_of_tagged_rows P s C h ⟨cl.outside_rows,?_⟩ small named
  intro x y hx _ eqn
  exact equal_ideals (cl.1 x (cl.partial_ordinary P hx)) (congrArg Prod.snd eqn)

#print axioms masks_of_columns
#print axioms iso_of_named_columns

end DeckLocal.Ideal

