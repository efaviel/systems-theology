import DeckFork.SeventeenAnchorFiveAll
import DeckFork.SeventeenAnchorSevenOutside
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Defs

/-! Concrete representatives of the two possible multiple-cycle prime
actions with prime at least five on fourteen points. -/

namespace DeckFork.SeventeenAnchor.PrimeSymmetry
open Equiv Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Fin.CommRing

abbrev V := Fin 14

def aut {A : Type} (q : A→A→Prop) : Subgroup (Equiv.Perm A) where
  carrier := {σ : Equiv.Perm A | ∀x y,q (σ x) (σ y) ↔ q x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (ha _ _).trans (hb x y)
  inv_mem' := fun {σ} ha x y => by simpa using (ha (σ⁻¹ x) (σ⁻¹ y)).symm

def five : Equiv.Perm V where
  toFun := ModFive.rotate
  invFun := ![4,0,1,2,3,9,5,6,7,8,10,11,12,13]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def seven : Equiv.Perm V where
  toFun := ![1,2,3,4,5,6,0,8,9,10,11,12,13,7]
  invFun := ![6,0,1,2,3,4,5,13,7,8,9,10,11,12]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem twice_type {p : ℕ} [Fact p.Prime] (s : Equiv.Perm V) (hyp : s^p=1) (non : s≠1)
    (size : s.support.card=p+p) : s.cycleType=Multiset.replicate 2 p := by
  have ord : orderOf s=p := orderOf_eq_prime hyp non
  have prime : (orderOf s).Prime := by rw [ord]; exact Fact.out
  obtain ⟨c,h⟩ := Equiv.Perm.cycleType_prime_order (σ:=s) prime
  rw [ord] at h
  have counts := s.sum_cycleType
  rw [h,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,size] at counts
  have pp : 0<p := (Fact.out : p.Prime).pos
  have ct : c+1=2 := Nat.eq_of_mul_eq_mul_right pp (by simpa only [two_mul] using counts)
  simpa only [ct] using h

theorem five_type : five.cycleType=Multiset.replicate 2 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact twice_type five (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seven_type : seven.cycleType=Multiset.replicate 2 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact twice_type seven (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def split : (Bool × Fin 7) ≃ (Fin 7 ⊕ Fin 7) where
  toFun x := if x.1 then .inr x.2 else .inl x.2
  invFun := Sum.elim (fun x => (false,x)) (fun x => (true,x))
  left_inv := by rintro ⟨(_|_),x⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

def numberSeven := split.trans finSumFinEquiv

private theorem seven_power : ∀ (b : Bool) (i t : Fin 7),
    (seven^t.val) (numberSeven (b,i))=numberSeven (b,i+t) := by decide +kernel

theorem conjugacy {q : V→V→Prop} {p s : Equiv.Perm V} (hs : s∈aut q) (con : IsConj p s) :
    ∃ l : Equiv.Perm V,∀a b,q (l (p a)) (l (p b)) ↔ q (l a) (l b) := by
  obtain ⟨l,eq⟩ := isConj_iff.1 con
  have comm (a : V) : s (l a)=l (p a) := by
    rw [←eq]
    simp
  exact ⟨l,fun a b => by simpa only [comm] using hs (l a) (l b)⟩

theorem seven_reverses {q : V→V→Prop} (irr : ∀x,¬q x x) (tr : ∀{x y z},q x y → q y z → q x z)
    (l : Equiv.Perm V) (cyc : ∀a b,q (l (seven a)) (l (seven b)) ↔ q (l a) (l b)) :
    Nonempty (q ≃r (fun x y => q y x)) := by
  let v (x y : V) := q (l x) (l y)
  have member : seven∈aut v := cyc
  let e := numberSeven.trans l
  let r (x y : Bool × Fin 7) := q (e x) (e y)
  have translates : TwoOrbits.TranslationInvariant r := by
    intro b i d j t
    have step : seven^t.val∈aut v := (aut v).pow_mem member _
    have val := step (numberSeven (b,i)) (numberSeven (d,j))
    simpa only [seven_power,r,v,e,Equiv.trans_apply] using val
  obtain ⟨g⟩ := TwoOrbits.self_dual (r:=r) (fun x => irr (e x)) (fun h k => tr h k) translates
  let source : r ≃r q := ⟨e,Iff.rfl⟩
  let rev : (fun x y => r y x) ≃r (fun x y => q y x) := ⟨e,Iff.rfl⟩
  exact ⟨source.symm.trans (g.trans rev)⟩

#print axioms five_type
#print axioms seven_type
#print axioms seven_reverses
end DeckFork.SeventeenAnchor.PrimeSymmetry

