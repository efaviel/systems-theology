import Core.ThreeRows
import DeckLocal.HeightNine
import DeckLocal.SeparationMoments

/-! Directed edges between named nonempty rows can be read by separating
the two endpoint labels. A single outgoing witness excludes empty target
rows. -/

namespace ThreeProblems.Core.ActiveEdges

open Finset DeckLocal.Height SmallSource
open DeckLocal.Separation (degreeCode)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
abbrev Rest (i : I) := {a : I // a≠i}
def poly (C : I → ℤ) (i : I) (v : ℤ) : ℤ := ∏ a : Rest i, (v-C a.1)

private theorem poly_vanish (C : I → ℤ) (i j : I) (ne : j≠i) : poly C i (C j)=0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨j,ne⟩ : Rest i)) (sub_self _)

private theorem poly_live (C : I → ℤ) (inj : Function.Injective C) (i : I) : poly C i (C i)≠0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => sub_ne_zero.mpr fun h => a.2 (inj h).symm

def test (n : ℕ) (C : I → ℤ) (i j : I) : Option (Rest i ⊕ Rest j) → Cut
  | none => ⟨0,0,0,1,0⟩
  | some (.inl a) => ⟨-C a.1,(n:ℤ)+1,1,0,0⟩
  | some (.inr b) => ⟨-C b.1,0,0,(n:ℤ)+1,1⟩

private theorem test_value (q : Fin n → Fin n → Prop) [DecidableRel q] (C : I → ℤ)
    (i j : I) (x y : Fin n) :
    (∏ a, (test n C i j a).eval (label q x) (label q y)) =
      (outDeg q y:ℤ) * (poly C i (degreeCode q x) * poly C j (degreeCode q y)) := by
  rw [Fintype.prod_option,Fintype.prod_sum_type]
  simp only [test,Cut.eval,label,poly,degreeCode,zero_mul,one_mul,zero_add,add_zero]
  congr 1
  apply congrArg₂ (· * ·) <;> apply Finset.prod_congr rfl <;> intro a _ <;> ring

private theorem eval (q : Fin n → Fin n → Prop) [DecidableRel q] (L : I ≃ ↥(active q))
    (C : I → ℤ) (codes : ∀ i,degreeCode q (L i).1=C i) (i j : I) :
    (∑ x,∑ y,if q x y then
        (outDeg q y:ℤ)*(poly C i (degreeCode q x)*poly C j (degreeCode q y)) else 0) =
      if q (L i).1 (L j).1 then (outDeg q (L j).1:ℤ)*(poly C i (C i)*poly C j (C j)) else 0 := by
  classical
  have vanish (i : I) (x : Fin n) (live : x∈active q) (different : x≠(L i).1) :
      poly C i (degreeCode q x)=0 := by
    let a := L.symm ⟨x,live⟩
    have place : (L a).1=x := by simp [a]
    have diff : a≠i := fun e => different (e ▸ place.symm)
    rw [← place,codes,poly_vanish C i a diff]
  rw [Finset.sum_eq_single (L i).1]
  · rw [Finset.sum_eq_single (L j).1]
    · rw [codes,codes]
    · intro y _ different
      by_cases yes : y∈active q
      · simp [vanish j y yes different]
      · have zero : outDeg q y=0 := by simpa [active] using yes
        simp [zero]
    · simp
  · intro x _ different
    apply Finset.sum_eq_zero
    intro y _
    by_cases edge : q x y
    · simp [edge,vanish i x ((active_iff _ _).2 ⟨_,edge⟩) different]
    · simp [edge]
  · simp

private theorem observe {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k ≤ n) (pos : 0 < n)
    {J : Type} [Fintype J] (cuts : J → Cut) (budget : Fintype.card J+2≤k) :
    (∑ x, ∑ y, if r x y then ∏ j,(cuts j).eval (label r x) (label r y) else 0) =
      ∑ x, ∑ y, if s x y then ∏ j,(cuts j).eval (label s x) (label s y) else 0 := by
  let e := Fintype.equivFin J
  have h := momentData_of_sameDeck deck kn pos _ budget (fun t => cuts (e.symm t))
  have convert (q : Fin n → Fin n → Prop) [DecidableRel q] (x y : Fin n) :
      weight (fun t => cuts (e.symm t)) (label q x) (label q y) =
        ∏ j,(cuts j).eval (label q x) (label q y) :=
    e.symm.prod_comp (fun j => (cuts j).eval (label q x) (label q y))
  simpa only [edgeMoment,convert] using h

/-- Under distinct row degree labels, a (2p+1)-deck matches the entire
directed subrelation on the p nonempty rows. -/
theorem aligned {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k ≤ n) (A : I ≃ ↥(active r)) (B : I ≃ ↥(active s))
    (C : I → ℤ) (inj : Function.Injective C) (ra : ∀ i,degreeCode r (A i).1=C i)
    (sb : ∀ i,degreeCode s (B i).1=C i) (budget : 2*Fintype.card I+1≤k) (i j : I) :
    r (A i).1 (A j).1 ↔ s (B i).1 (B j).1 := by
  have pos : 0 < n := (A i).1.isLt.trans_le' (Nat.zero_le _)
  have rest (a : I) : Fintype.card (Rest a)=Fintype.card I-1 := by
    simp [Rest,Fintype.card_subtype_compl]
  have live : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have h := observe deck kn pos (test n C i j) (by
    simp only [Fintype.card_option,Fintype.card_sum,rest]; omega)
  simp only [test_value,eval r A C ra i j,eval s B C sb i j] at h
  have left : (outDeg r (A j).1:ℤ)*(poly C i (C i)*poly C j (C j)) ≠ 0 := by
    have v : 0<outDeg r (A j).1 := (mem_filter.mp (A j).2).2
    exact mul_ne_zero (by exact_mod_cast v.ne') (mul_ne_zero (poly_live C inj i) (poly_live C inj j))
  have right : (outDeg s (B j).1:ℤ)*(poly C i (C i)*poly C j (C j)) ≠ 0 := by
    have v : 0<outDeg s (B j).1 := (mem_filter.mp (B j).2).2
    exact mul_ne_zero (by exact_mod_cast v.ne') (mul_ne_zero (poly_live C inj i) (poly_live C inj j))
  by_cases p : r (A i).1 (A j).1 <;> by_cases q : s (B i).1 (B j).1 <;> simp_all

#print axioms aligned

end
end ThreeProblems.Core.ActiveEdges
