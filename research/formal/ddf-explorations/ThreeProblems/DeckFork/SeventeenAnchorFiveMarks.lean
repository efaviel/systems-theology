import DeckFork.SeventeenAnchorFourReversal

/-! Joint attachment profiles on either side of a nonempty incomplete
comparison block. There are five possible signs. A point strictly between
the two moving orbits would force the comparison block to be complete. -/

namespace DeckFork.SeventeenAnchor.FourReversal
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Mark := Fin 5

def leftSign (u : Mark) : ℕ := (u.val+1)/2
def rightSign (u : Mark) : ℕ := u.val/2
def reverseMark (u : Mark) : Mark := ⟨4-u.val,by omega⟩

private theorem opposite : ∀ u : Mark,leftSign (reverseMark u)=2-rightSign u ∧
    rightSign (reverseMark u)=2-leftSign u ∧ leftSign u≤2 ∧ rightSign u≤2 := by decide +kernel
@[simp] theorem reverse_twice : ∀ u : Mark,reverseMark (reverseMark u)=u := by decide +kernel

private def leftValue (m : Mark) (v : ℕ) : ℤ :=
  match m.val with
  | 0 => if v=0 then 1 else 0
  | 1 => if v=0 then -1 else 0
  | 2 => if v≤1 then 1 else 0
  | 3 => if v≤1 then -1 else 0
  | _ => 0

private def rightValue (m : Mark) (v : ℕ) : ℤ :=
  match m.val with
  | 0 => 0
  | 1 => if v=0 then 1 else 0
  | 2 => if v=0 then -1 else 0
  | 3 => if v≤1 then 1 else 0
  | _ => if v=2 then 1 else 0

private theorem additive : ∀ m u : Mark,(if u=m then (1:ℤ) else 0)=
    leftValue m (leftSign u)+rightValue m (rightSign u) := by decide +kernel

/-- The two separate sign margins determine the joint signs within each
color. The color is allowed to change under h, but not under h squared. -/
theorem align {V K : Type} [Fintype V] (h : Equiv.Perm V) (color : V→K) (d : V→Mark)
    (square : ∀x,color (h (h x))=color x)
    (moves : ∀x,leftSign (d x)=leftSign (reverseMark (d (h x)))) :
    ∃ g : Equiv.Perm V,∀x,color (h.symm (g x))=color x ∧ d (g x)=reverseMark (d x) := by
  classical
  let a (x : V) := (color x,d x)
  let b (y : V) := (color (h.symm y),reverseMark (d y))
  have back (x : V) : rightSign (d x)=rightSign (reverseMark (d (h.symm x))) := by
    have m := moves (h.symm x)
    rw [h.apply_symm_apply,(opposite _).1] at m
    rw [(opposite _).2.1]
    have := (opposite (d x)).2.2.2
    omega
  have backColor (x : V) : color (h.symm (h.symm x))=color x := by
    simpa using (square (h.symm (h.symm x))).symm
  have sizes (z : K × Mark) : Nat.card {x // a x=z}=Nat.card {y // b y=z} := by
    rcases z with ⟨t,m⟩
    have lin : (∑ x,if color x=t then leftValue m (leftSign (d x)) else 0)=
        ∑ y,if color (h.symm y)=t then leftValue m (leftSign (reverseMark (d y))) else 0 := by
      apply Fintype.sum_equiv h
      intro x
      rw [h.symm_apply_apply,moves x]
    have rin : (∑ x,if color x=t then rightValue m (rightSign (d x)) else 0)=
        ∑ y,if color (h.symm y)=t then rightValue m (rightSign (reverseMark (d y))) else 0 := by
      apply Fintype.sum_equiv h.symm
      intro x
      rw [backColor,back x]
    have split (c : V→K) (v : V→Mark) :
        (Nat.card {x // (c x,v x)=(t,m)} : ℤ) =
        (∑ x,if c x=t then leftValue m (leftSign (v x)) else 0)+
        ∑ x,if c x=t then rightValue m (rightSign (v x)) else 0 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←sum_boole,←sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases co : c x=t
      · simpa only [Prod.mk.injEq,co,true_and,ite_true] using additive m (v x)
      · simp [co]
    have eq := (split color d).trans ((congrArg₂ (·+·) lin rin).trans (split (color ∘ h.symm) (reverseMark ∘ d)).symm)
    exact_mod_cast eq
  let pieces (t : K × Mark) : {x // a x=t} ≃ {y // b y=t} := by
    apply Fintype.equivOfCardEq
    simpa only [Nat.card_eq_fintype_card] using sizes t
  let g := Equiv.ofFiberEquiv pieces
  refine ⟨g,fun x => ?_⟩
  have eq := Equiv.ofFiberEquiv_map pieces x
  have signs : reverseMark (d (g x))=d x := congrArg Prod.snd eq
  exact ⟨congrArg Prod.fst eq,by simpa only [reverse_twice] using congrArg reverseMark signs⟩

/-- A reversal of the four fixed points sending one sign margin to the
opposite margin can be adjusted within twins to send both simultaneously. -/
theorem four_joint {r : Fin 4 → Fin 4 → Prop} (irr : ∀ x,¬r x x)
    (tr : ∀{x y z},r x y → r y z → r x z) (h : Equiv.Perm (Fin 4)) (anti : ∀x y,r (h y) (h x) ↔ r x y)
    (d : Fin 4→Mark) (moves : ∀x,leftSign (d x)=leftSign (reverseMark (d (h x)))) :
    ∃ g : Equiv.Perm (Fin 4),(∀ x y,r (g y) (g x) ↔ r x y) ∧ ∀ x,d (g x)=reverseMark (d x) := by
  let c (x : Fin 4) := fun z => (r x z,r z x)
  have sq (x : Fin 4) : c (h (h x))=c x := by
    funext z
    have v := square_twins r irr tr h anti x z
    exact Prod.ext (propext v.1) (propext v.2)
  obtain ⟨g,profiles⟩ := align h c d sq moves
  refine ⟨g,fun x y => ?_,fun x => (profiles x).2⟩
  let u := h.symm (g x)
  let v := h.symm (g y)
  have left : r u v ↔ r x v := Iff.of_eq (congrArg Prod.fst (congrFun (profiles x).1 v))
  have right : r x v ↔ r x y := Iff.of_eq (congrArg Prod.snd (congrFun (profiles y).1 x))
  have rev := anti u v
  rw [show h u=g x from h.apply_symm_apply _,show h v=g y from h.apply_symm_apply _] at rev
  exact rev.trans (left.trans right)

#print axioms align
#print axioms four_joint
end
end DeckFork.SeventeenAnchor.FourReversal

