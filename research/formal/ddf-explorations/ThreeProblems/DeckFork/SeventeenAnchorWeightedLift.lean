import DeckFork.SeventeenAnchorPrimeModels

/-! Every quotient automorphism preserving the fiber sizes has a lift
that preserves the index inside each fiber. The lift of a prime-order
element has the same order. This establishes the group restriction for
the weighted twin quotient even when the original order has large twin
classes. -/

namespace DeckFork.SeventeenAnchor.PrimeSymmetry
open Equiv DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

def weighted {I : Type} (H : I→I→Prop) (w : I→ℕ) : Subgroup (Equiv.Perm I) where
  carrier := {g : Equiv.Perm I | g∈aut H ∧ ∀i,w (g i)=w i}
  one_mem' := ⟨(aut H).one_mem,fun _ => rfl⟩
  mul_mem' := fun ha hb => ⟨(aut H).mul_mem ha.1 hb.1,fun i => (ha.2 _).trans (hb.2 i)⟩
  inv_mem' := fun {g} hg => ⟨(aut H).inv_mem hg.1,fun i => by simpa using (hg.2 (g⁻¹ i)).symm⟩

abbrev Coords {I : Type} (w : I→ℕ) := {z : I × ℕ // z.2<w z.1}

private def coordinates {I : Type} (w : I→ℕ) : (Σ i,Fin (w i)) ≃ Coords w where
  toFun x := ⟨(x.1,x.2.val),x.2.isLt⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def encode {A I : Type} [Fintype A] (c : A→I) : A ≃ Coords (fiberSize c) :=
  (Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight (fun i =>
    Fintype.equivFinOfCardEq (show Fintype.card {x // c x=i}=fiberSize c i from Nat.card_eq_fintype_card.symm))).trans
      (coordinates (fiberSize c)))

private theorem first {A I : Type} [Fintype A] (c : A→I) (x : A) : ((encode c x).val).1=c x := rfl

private def move {I : Type} {w : I→ℕ} (g : Equiv.Perm I) (hw : ∀i,w (g i)=w i) : Equiv.Perm (Coords w) where
  toFun x := ⟨(g x.val.1,x.val.2),by rw [hw]; exact x.property⟩
  invFun x := ⟨(g.symm x.val.1,x.val.2),by rw [←hw (g.symm x.val.1),g.apply_symm_apply]; exact x.property⟩
  left_inv x := Subtype.ext (Prod.ext (g.symm_apply_apply _) rfl)
  right_inv x := Subtype.ext (Prod.ext (g.apply_symm_apply _) rfl)

/-- The lifted permutation records exactly the action on the quotient in
its first coordinate and preserves its second coordinate. -/
theorem lift_prime {q : V→V→Prop} {p : ℕ} (prime : p.Prime)
    (g : weighted (quotientRel q) (fiberSize (classOf q))) (ord : orderOf g.val=p) :
    ∃ s : Equiv.Perm V,s∈aut q ∧ orderOf s=p ∧ ∀x,classOf q (s x)=g.val (classOf q x) := by
  let c := classOf q
  let label := encode c
  let s := label.trans ((move g.val g.property.2).trans label.symm)
  have step (x : V) : label (s x)=move g.val g.property.2 (label x) := label.apply_symm_apply _
  have classes (x : V) : c (s x)=g.val (c x) := congrArg (fun u => u.val.1) (step x)
  have preserves : s∈aut q := by
    intro x y
    apply (quotient_pull q _ _).symm.trans
    change quotientRel q (c (s x)) (c (s y)) ↔ q x y
    rw [classes,classes]
    exact (g.property.1 _ _).trans (quotient_pull q x y)
  have powers (k : ℕ) (x : V) : (label ((s^k) x)).val=((g.val^k) (c x),(label x).val.2) := by
    induction k with
    | zero => exact Prod.ext (first c x) rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step]
      change (g.val ((label ((s^k) x)).val.1),(label ((s^k) x)).val.2)=_
      rw [ih]
  have pow : s^p=1 := by
    apply Equiv.ext
    intro x
    apply label.injective
    apply Subtype.ext
    have h := powers p x
    have gPow : g.val^p=1 := by rw [←ord,pow_orderOf_eq_one]
    rw [gPow,Equiv.Perm.one_apply] at h
    exact h.trans (Prod.ext (first c x).symm rfl)
  have ne : s≠1 := by
    intro unit
    have gone : g.val=1 := by
      apply Equiv.ext
      intro i
      obtain ⟨x,rfl⟩ := class_onto q i
      simpa only [unit,Equiv.Perm.one_apply] using (classes x).symm
    rw [gone,orderOf_one] at ord
    exact prime.ne_one ord.symm
  let : Fact p.Prime := ⟨prime⟩
  exact ⟨s,preserves,orderOf_eq_prime pow ne,classes⟩

#print axioms lift_prime
end
end DeckFork.SeventeenAnchor.PrimeSymmetry

