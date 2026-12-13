import DeckFork.SeventeenAnchorFiveMarks
import DeckFork.SeventeenAnchorTwinMark
import DeckLocal.DeletionClasses

/-! Two separate five-twin extension cards impose one joint reversal on
the four fixed points. -/

namespace DeckFork.SeventeenAnchor.FourReversal
open Finset DeckLocal.Deletion
open scoped BigOperators Classical
noncomputable section

private theorem balance (h : Equiv.Perm (Fin 4)) (v : Fin 4→ℕ) (eq : ∀ x,v x+v (h x)=2) :
    ∑ x,v x=4 := by
  have total : (∑ x,(v x+v (h x)))=∑ _ : Fin 4,2 := Finset.sum_congr rfl (fun x _ => eq x)
  have same : (∑ x,v (h x))=∑ x,v x := by
    apply Fintype.sum_equiv h
    exact fun _ => rfl
  rw [sum_add_distrib,same] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  omega

def signatureCards (F : Fin 4→Fin 4→Prop) (d : Fin 4→Mark) : Multiset Shape :=
  {shape (pointed F (leftSign ∘ d)),shape (pointed F (rightSign ∘ d))}

def reversedCards (F : Fin 4→Fin 4→Prop) (d : Fin 4→Mark) : Multiset Shape :=
  {shape (fun x y => pointed F (leftSign ∘ d) y x),shape (fun x y => pointed F (rightSign ∘ d) y x)}

theorem fixed_reversal {F : Fin 4→Fin 4→Prop} (irr : ∀x,¬F x x) (tr : ∀{x y z},F x y → F y z → F x z)
    (d : Fin 4→Mark) (two : signatureCards F d=reversedCards F d) :
    ∃ g : Equiv.Perm (Fin 4),(∀x y,F (g y) (g x) ↔ F x y) ∧ ∀x,d (g x)=reverseMark (d x) := by
  classical
  let A := leftSign ∘ d
  let B := rightSign ∘ d
  let a := shape (pointed F A)
  let b := shape (pointed F B)
  let u := shape (fun x y => pointed F A y x)
  let v := shape (fun x y => pointed F B y x)
  change a ::ₘ {b}=u ::ₘ {v} at two
  have leA (i) : A i≤2 := (show ∀ m : Mark,leftSign m≤2 by decide +kernel) (d i)
  have leB (i) : B i≤2 := (show ∀ m : Mark,rightSign m≤2 by decide +kernel) (d i)
  have neg (i) : leftSign (reverseMark (d i))=2-B i :=
    (show ∀m : Mark,leftSign (reverseMark m)=2-rightSign m by decide +kernel) (d i)
  have picked : a=u ∨ a=v := by
    have hit : a∈a ::ₘ {b} := by simp
    rwa [two,Multiset.mem_cons,Multiset.mem_singleton] at hit
  rcases picked with same|swap
  · rw [same,Multiset.cons_inj_right,Multiset.singleton_inj] at two
    obtain ⟨p,pr,pa⟩ := extract_mark leA leA (shape_eq_iff.1 same)
    obtain ⟨q,_,qb⟩ := extract_mark leB leB (shape_eq_iff.1 two)
    have sumA := balance p A pa
    have sumB := balance q B qb
    have le (i) : B i≤A i := (show ∀ m : Mark,rightSign m≤leftSign m by decide +kernel) (d i)
    have eqAB (i) : A i=B i := by
      by_contra diff
      have less := sum_lt_sum (s:=(univ:Finset (Fin 4))) (fun x _ => le x)
        ⟨i,mem_univ _,lt_of_le_of_ne (le i) (Ne.symm diff)⟩
      omega
    apply four_joint irr tr p pr d
    intro x
    rw [neg,←eqAB]
    change A x=2-A (p x)
    have := pa x
    omega
  · obtain ⟨p,pr,pa⟩ := extract_mark leA leB (shape_eq_iff.1 swap)
    apply four_joint irr tr p pr d
    intro x
    rw [neg]
    change A x=2-B (p x)
    have := pa x
    omega

#print axioms fixed_reversal
end
end DeckFork.SeventeenAnchor.FourReversal

