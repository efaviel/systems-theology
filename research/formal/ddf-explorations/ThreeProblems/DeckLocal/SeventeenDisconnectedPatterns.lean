import DeckLocal.SeventeenDisconnectedMoments
import DeckLocal.Overlaps

/-! Affine degree moments on arbitrary named induced patterns. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private abbrev View (I : Type) := (I → I → Bool) × (I → I → Bool)

private def view {I : Type} {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : I → Fin n) : View I :=
  (fun i j => decide (a i=a j),fun i j => decide (r (a i) (a j)))

open scoped Classical in
private theorem signed {I : Type} [Fintype I] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (hd : SameDeck r s k) (fit : k≤n)
    (W : View I → ℤ) (budget : Fintype.card I≤k) :
    (∑ f,W (view r f)) = ∑ g,W (view s g) := by
  classical
  have pos := DeckLocal.allMapWeight_eq hd fit (fun A B => (W (A,B)).toNat) budget
  have neg := DeckLocal.allMapWeight_eq hd fit (fun A B => (-(W (A,B))).toNat) budget
  have both (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ f,W (view q f)) = ((∑ f,(W (view q f)).toNat : ℕ):ℤ)-((∑ f,(-(W (view q f))).toNat : ℕ):ℤ) := by
    simp only [Nat.cast_sum,←sum_sub_distrib,Int.toNat_sub_toNat_neg]
  rw [both r,both s]
  change (∑ f,(W (view r f)).toNat) = ∑ g,(W (view s g)).toNat at pos
  change (∑ f,(-(W (view r f))).toNat) = ∑ g,(-(W (view s g))).toNat at neg
  rw [pos,neg]

private def weightTerm (L : Line) (eq out inn : Bool) : ℤ :=
  (if eq then L.c else 0)+(if out then L.a else 0)+(if inn then L.b else 0)

private theorem weightTerm_sum {n : ℕ} (L : Line) (q : Fin n → Fin n → Prop) [DecidableRel q] (x : Fin n) :
    (∑ z,weightTerm L (decide (x=z)) (decide (q x z)) (decide (q z x)))=L.eval (color q x) := by
  have sumif (p : Fin n → Prop) [DecidablePred p] (b : ℤ) : (∑ z,if p z then b else 0)=((univ.filter p).card:ℤ)*b := by
    rw [←sum_filter]
    simp
  have single : (∑ z : Fin n,if x=z then L.c else 0)=L.c := by simp
  simp only [weightTerm,decide_eq_true_eq,sum_add_distrib,Line.eval,color,outDeg,inDeg]
  rw [single,sumif,sumif]
  ring

private def seen {I J : Type} (H : I → I → Bool) (v : View (I ⊕ J)) : Prop :=
  (∀ i j : I,v.1 (.inl i) (.inl j)=true ↔ i=j) ∧ ∀ i j : I,v.2 (.inl i) (.inl j)=H i j

private theorem seen_view {n : ℕ} {I J : Type} (H : I → I → Bool) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (a : I → Fin n) (b : J → Fin n) :
    seen H (view q (Sum.elim a b)) ↔ IsCopy H q a := by
  simp only [seen,view,Sum.elim_inl,IsCopy]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun {i j} eq => (h i j).mp (decide_eq_true eq),k⟩
  · rintro ⟨h,k⟩
    exact ⟨fun _ _ => ⟨fun eq => h (of_decide_eq_true eq),fun eq => decide_eq_true (congrArg a eq)⟩,k⟩

theorem pattern_factors {I J : Type} [Fintype I] [Fintype J] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (hd : SameDeck r s k) (fit : k≤n)
    (H : I → I → Bool) (f : J → I × Line) (budget : Fintype.card I+Fintype.card J≤k) :
    (∑ a∈copies H r,∏ j,(f j).2.eval (color r (a (f j).1))) =
      ∑ a∈copies H s,∏ j,(f j).2.eval (color s (a (f j).1)) := by
  classical
  let W (v : View (I ⊕ J)) : ℤ := if seen H v then ∏ j,weightTerm (f j).2
    (v.1 (.inl (f j).1) (.inr j)) (v.2 (.inl (f j).1) (.inr j)) (v.2 (.inr j) (.inl (f j).1)) else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ g,W (view q g))=∑ a∈copies H q,∏ j,(f j).2.eval (color q (a (f j).1)) := by
    let e := Equiv.sumArrowEquivProdArrow I J (Fin n)
    calc
      _ = ∑ p : (I → Fin n) × (J → Fin n),W (view q (e.symm p)) :=
        Fintype.sum_equiv e _ _ (fun g => by rw [Equiv.symm_apply_apply])
      _ = ∑ a : I → Fin n,∑ b : J → Fin n,W (view q (Sum.elim a b)) := Fintype.sum_prod_type _
      _ = _ := by
        rw [copies,sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases flag : IsCopy H q a
        · simp only [W,seen_view,flag,ite_true]
          simp only [view,Sum.elim_inl,Sum.elim_inr]
          let term (j : J) (z : Fin n) := weightTerm (f j).2 (decide (a (f j).1=z))
            (decide (q (a (f j).1) z)) (decide (q z (a (f j).1)))
          calc
            _ = ∏ j,∑ z,term j z := (Fintype.prod_sum term).symm
            _ = _ := prod_congr rfl fun j _ => weightTerm_sum .. 
        · simp only [W,seen_view,flag,ite_false,sum_const_zero]
  rw [←one r,←one s]
  convert! signed hd fit W (by simpa using budget) using 2 <;>
    exact congrArg (@Fintype.elems (I ⊕ J → Fin n)) (Subsingleton.elim _ _)

#print axioms pattern_factors

end DeckLocal.Seventeen
