import DeckLocal.IdealThreeData
import DeckLocal.IdealTwinData
import DeckLocal.HeightNine

/-! Isolate one exceptional column by its ambient joint degree and take
the remaining moments of the full joint degree code of each changed row. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {C : Finset (Fin n)}

def tagCode (n : ℕ) (p : Height.Degree) := p.2+p.1*(n+1)
def rowCode (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) := tagCode n (Height.label r x)

theorem rowCode_inj (r : Fin n → Fin n → Prop) [DecidableRel r] {x y : Fin n}
    (eqn : rowCode r x=rowCode r y) : Height.label r x=Height.label r y := by
  change inDeg r x+outDeg r x*(n+1)=inDeg r y+outDeg r y*(n+1) at eqn
  have low (z : Fin n) : inDeg r z<n+1 := by
    simpa [inDeg,Nat.lt_succ_iff] using card_le_univ (univ.filter (fun i => r i z))
  have head := congrArg (·%(n+1)) eqn
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (low x),Nat.mod_eq_of_lt (low y)] at head
  rw [head] at eqn
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_left_cancel eqn)) head

private def sourceFactor (n : ℕ) : Height.Cut := ⟨0,n+1,1,0,0⟩
private def targetFactor (n a : ℕ) : Height.Cut := ⟨-(a:ℤ),0,0,n+1,1⟩

private theorem source_eval (p q : Height.Degree) :
    (sourceFactor n).eval p q=(tagCode n p : ℤ) := by simp [sourceFactor,Height.Cut.eval,tagCode]; ring

private theorem target_eval (p q : Height.Degree) (a : ℕ) :
    (targetFactor n a).eval p q=(tagCode n q : ℤ)-a := by simp [targetFactor,Height.Cut.eval,tagCode]; ring

theorem RegionAligned.target_power (h : RegionAligned r s C) (names : Set.InjOn (Height.label r) ↑C)
    (mom : Height.MomentData r s k) (z : Fin n) (hz : z∈C) (i : ℕ) (budget : i+C.card+1≤k) :
    powers (lost r s z) (rowCode r) i=powers (lost s r z) (rowCode r) i := by
  classical
  let D := C.erase z
  let J := Fin i ⊕ ↥D
  let e := Fintype.equivFin J
  let G : J → Height.Cut := Sum.elim (fun _ => sourceFactor n) (fun x => targetFactor n (rowCode r x.1))
  let F (j : Fin (Fintype.card J)) := G (e.symm j)
  let W (q : Height.Degree) : ℤ := ∏ j : ↥D,((tagCode n q : ℤ)-rowCode r j.1)
  have wt (p q : Height.Degree) : Height.weight F p q=(tagCode n p : ℤ)^i * W q := by
    unfold Height.weight
    have t := Fintype.prod_equiv e (fun j => (G j).eval p q) (fun j => (F j).eval p q) (fun j => by simp [F])
    rw [← t,Fintype.prod_sum_type]
    simp [G,source_eval,target_eval,W]
  have dim : Fintype.card J+2≤k := by
    have := card_erase_add_one hz
    change Fintype.card (Fin i ⊕ ↥D)+2≤k
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    dsimp [D]
    omega
  have nz : W (Height.label r z)≠0 := by
    apply prod_ne_zero_iff.mpr
    intro y _
    apply sub_ne_zero.mpr
    have hs : rowCode r z≠rowCode r y.1 := fun eqn =>
      (mem_erase.mp y.2).1.symm (names hz (mem_erase.mp y.2).2 (rowCode_inj r eqn))
    exact_mod_cast hs
  have zero (y : Fin n) (hy : y∈C) (ne : y≠z) : W (Height.label r y)=0 :=
    prod_eq_zero (mem_univ (⟨y,mem_erase.mpr ⟨ne,hy⟩⟩ : D)) (sub_self _)
  have labs (x : Fin n) : Height.label s x=Height.label r x := Prod.ext (h.out_eq x).symm (h.in_eq x).symm
  have eqn := sub_eq_zero.mpr (mom _ dim F)
  simp only [Height.edgeMoment,labs,wt,←sum_sub_distrib] at eqn
  let V (x : Fin n) : ℤ := (rowCode r x : ℤ)^i
  have each (x y : Fin n) :
      (if r x y then V x * W (Height.label r y) else 0) -
        (if s x y then V x * W (Height.label r y) else 0) =
      if y=z then ((if x∈lost r s z then V x else 0)-(if x∈lost s r z then V x else 0))*W (Height.label r z) else 0 := by
    by_cases yz : y=z
    · subst y
      by_cases a : r x z <;> by_cases b : s x z <;> simp [a,b]
    · by_cases cy : y∈C
      · simp [yz,zero y cy yz]
      · simp [yz,h.fixed x y cy]
  change (∑ x,∑ y,((if r x y then V x * W (Height.label r y) else 0)-
    (if s x y then V x * W (Height.label r y) else 0)))=0 at eqn
  simp only [each,sum_ite_eq',mem_univ,ite_true,←sum_mul,sum_sub_distrib] at eqn
  apply sub_eq_zero.mp
  simpa only [powers,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,V] using (mul_eq_zero.mp eqn).resolve_right nz

theorem momentData_congr {q : Fin n → Fin n → Prop} [DecidableRel q]
    (f : s ≃r q) (mom : Height.MomentData r q k) : Height.MomentData r s k := by
  intro i hi F
  apply (mom i hi F).trans
  symm
  apply Fintype.sum_equiv f.toEquiv
  intro x
  apply Fintype.sum_equiv f.toEquiv
  intro y
  have labels z : Height.label q (f z)=Height.label s z := Prod.ext (outDeg_congr f z).symm (inDeg_congr f z).symm
  change (if s x y then Height.weight F (Height.label s x) (Height.label s y) else 0)=
    (if q (f x) (f y) then Height.weight F (Height.label q (f x)) (Height.label q (f y)) else 0)
  simp only [f.map_rel_iff,labels]

#print axioms RegionAligned.target_power

end DeckLocal.Ideal

