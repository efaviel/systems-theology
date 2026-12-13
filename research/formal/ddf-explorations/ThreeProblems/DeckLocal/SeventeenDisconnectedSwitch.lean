import DeckLocal.SeventeenDisconnectedIndependence
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators

/-! Antichain generating functions for the two six-point boundary attachments. -/

namespace DeckLocal.Seventeen.Switch

open Finset

def free : Finset (Fin 6) := {0,1,4,5}

def boundary (sw : Bool) (i j : Fin 6) : Prop :=
  if sw then (i=0 ∧ (j=2 ∨ j=4)) ∨ (i=1 ∧ (j=3 ∨ j=5))
  else (i=0 ∧ (j=4 ∨ j=5)) ∨ (i=1 ∧ (j=2 ∨ j=3))

instance boundaryDecidable (sw : Bool) : DecidableRel (boundary sw) :=
  fun i j => by unfold boundary; split <;> infer_instance

def joined {A : Type} (r : A → A → Prop) (sw : Bool) : A ⊕ Fin 6 → A ⊕ Fin 6 → Prop
  | .inl a,.inl b => r a b
  | .inl _,.inr j => j∉free
  | .inr _,.inl _ => False
  | .inr i,.inr j => boundary sw i j

instance joinedDecidable {A : Type} (r : A → A → Prop) [DecidableRel r] (sw : Bool) :
    DecidableRel (joined r sw) := fun i j => by cases i <;> cases j <;> unfold joined <;> infer_instance

private theorem disj_anti {A : Type} (r : A → A → Prop) (sw : Bool) (s : Finset A) (t : Finset (Fin 6)) :
    AntiSet (joined r sw) (s.disjSum t) ↔ AntiSet r s ∧ AntiSet (boundary sw) t ∧ (s=∅ ∨ t⊆free) := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h (.inl x) (by simpa using hx) (.inl y) (by simpa using hy),
      fun x hx y hy => h (.inr x) (by simpa using hx) (.inr y) (by simpa using hy),?_⟩
    by_cases empty : s=∅
    · exact Or.inl empty
    · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
      right
      intro j hj
      by_contra outside
      exact h (.inl v) (by simpa using hv) (.inr j) (by simpa using hj) outside
  · rintro ⟨hr,hb,compatible⟩ x hx y hy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hr a (by simpa using hx) b (by simpa using hy)
      | inr b =>
        rcases compatible with e|allowed
        · simp [e] at hx
        · exact fun bad => bad (allowed (by simpa using hy))
    | inr a =>
      cases y with
      | inl b => exact id
      | inr b => exact hb a (by simpa using hx) b (by simpa using hy)

private def weight {A : Type} (r : A → A → Prop) [DecidableRel r] (z : ℚ) (s : Finset A) : ℚ :=
  if AntiSet r s then z^s.card else 0

private theorem sum_weight {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop) [DecidableRel r] (z : ℚ) :
    (∑ s : Finset A,weight r z s)=independence r univ z := by simp [independence,weight]

private theorem free_weight (sw : Bool) (z : ℚ) :
    (∑ t : Finset (Fin 6),if t⊆free then weight (boundary sw) z t else 0)=independence (boundary sw) free z := by
  rw [←sum_filter]
  have eq : univ.filter (fun t : Finset (Fin 6) => t⊆free)=free.powerset := by ext t; simp
  rw [eq]
  rfl

theorem joined_formula {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop) [DecidableRel r] (sw : Bool) (z : ℚ) :
    independence (joined r sw) univ z = independence (boundary sw) univ z+
      (independence r univ z-1)*independence (boundary sw) free z := by
  classical
  let w := weight (joined r sw) z
  let f := independence (boundary sw) free z
  let b := independence (boundary sw) univ z
  have split : (∑ q : Finset (A ⊕ Fin 6),w q) = ∑ s : Finset A, ∑ t : Finset (Fin 6),w (s.disjSum t) := by
    calc
      _ = ∑ p : Finset A × Finset (Fin 6),w (p.1.disjSum p.2) :=
        (Equiv.sum_comp (Finset.sumEquiv.symm.toEquiv) w).symm
      _ = _ := Fintype.sum_prod_type _
  have inner (s : Finset A) : (∑ t : Finset (Fin 6),w (s.disjSum t)) =
      (if s=∅ then b-f else 0)+weight r z s*f := by
    by_cases empty : s=∅
    · subst s
      have eq (t : Finset (Fin 6)) : w ((∅ : Finset A).disjSum t)=weight (boundary sw) z t := by
        have ea : AntiSet r (∅ : Finset A) := by intro x hx; simp at hx
        have iff : AntiSet (joined r sw) ((∅ : Finset A).disjSum t) ↔ AntiSet (boundary sw) t :=
          (disj_anti r sw ∅ t).trans (by simp [ea])
        simp only [w,weight,iff,card_disjSum,card_empty,zero_add]
      have ea : AntiSet r (∅ : Finset A) := by intro x hx; simp at hx
      have total : (∑ t : Finset (Fin 6),w ((∅ : Finset A).disjSum t))=b :=
        (sum_congr rfl (fun t _ => eq t)).trans (sum_weight (boundary sw) z)
      rw [total,show weight r z (∅ : Finset A)=1 by simp [weight,ea]]
      simp
    · have eq (t : Finset (Fin 6)) : w (s.disjSum t)=weight r z s*(if t⊆free then weight (boundary sw) z t else 0) := by
        by_cases a : AntiSet r s <;> by_cases b : AntiSet (boundary sw) t <;> by_cases c : t⊆free <;>
          simp [w,weight,disj_anti,empty,a,b,c,pow_add]
      simp only [eq,←mul_sum,free_weight,empty,ite_false,zero_add,f]
  rw [←sum_weight,←show (∑ q : Finset (A ⊕ Fin 6),w q)=(∑ q,weight (joined r sw) z q) from rfl,split]
  simp only [inner,sum_add_distrib,←sum_mul,sum_weight,Finset.sum_ite_eq',mem_univ,ite_true]
  dsimp only [b,f]
  ring

private theorem independence_coeff {A : Type} [DecidableEq A] (r : A → A → Prop) [DecidableRel r] (U : Finset A) (z : ℚ) :
    independence r U z= ∑ j∈range (U.card+1),(((U.powersetCard j).filter (AntiSet r)).card:ℚ)*z^j := by
  rw [independence,sum_powerset]
  apply sum_congr rfl
  intro j _
  have eq : (∑ s∈U.powersetCard j,if AntiSet r s then z^s.card else 0)=
      ∑ s∈U.powersetCard j,if AntiSet r s then z^j else 0 := by
    apply sum_congr rfl
    intro s hs
    rw [(mem_powersetCard.mp hs).2]
  rw [eq,←sum_filter,sum_const,nsmul_eq_mul]

def count (sw full : Bool) (j : ℕ) : ℕ :=
  (((if full then univ else free).powersetCard j).filter (AntiSet (boundary sw))).card

private theorem count_data (sw full : Bool) (j : ℕ) (fit : j≤6) :
    count sw full j=(if full then [1,6,11,6,1,0,0] else if sw then [1,4,4,0,0,0,0] else [1,4,4,1,0,0,0]).getD j 0 := by
  have cert : ∀ (s f : Bool) (i : Fin 7),count s f i=(if f then [1,6,11,6,1,0,0] else if s then [1,4,4,0,0,0,0] else [1,4,4,1,0,0,0]).getD i 0 := by decide +kernel
  exact cert sw full ⟨j,by omega⟩

theorem boundary_values (sw : Bool) (z : ℚ) :
    independence (boundary sw) univ z=(1+3*z+z^2)^2 ∧
    independence (boundary sw) free z=(if sw then (1+2*z)^2 else 1+4*z+4*z^2+z^3) := by
  constructor
  · rw [independence_coeff]
    change (∑ j∈range 7,(count sw true j:ℚ)*z^j)=_
    simp (disch := decide) [sum_range_succ,count_data]; ring
  · rw [independence_coeff,show free.card=4 by decide]
    change (∑ j∈range 5,(count sw false j:ℚ)*z^j)=_
    cases sw <;> simp (disch := decide) [sum_range_succ,count_data]
    ring

#print axioms joined_formula
#print axioms boundary_values

end DeckLocal.Seventeen.Switch
