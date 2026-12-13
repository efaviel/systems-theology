import DeckLocal.CardCount
import DeckLocal.Overlaps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod

/-! Signed products of the ambient degrees of a named induced pattern.
Each linear factor uses one extra index of the ordinary directed deck.
The free indices may coincide with each other and with the anchor. -/

namespace DeckLocal.Separation

open Finset DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I J : Type} [Fintype I] [Fintype J] {n k : ℕ}
variable {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

def degreeCode (q : Fin n → Fin n → Prop) [DecidableRel q] (x : Fin n) : ℤ :=
  (inDeg q x : ℤ)+(outDeg q x : ℤ)*(n+1)

theorem degreeCode_inj {x y : Fin n} (h : degreeCode r x = degreeCode s y) :
    outDeg r x = outDeg s y ∧ inDeg r x = inDeg s y := by
  unfold degreeCode at h
  have eq : inDeg r x + (n+1)*outDeg r x = inDeg s y + (n+1)*outDeg s y := by
    rw [Nat.mul_comm (n+1),Nat.mul_comm (n+1)]
    exact_mod_cast h
  have lr : inDeg r x < n+1 := Nat.lt_succ_of_le (by simpa [inDeg] using card_le_univ (univ.filter (fun z => r z x)))
  have ls : inDeg s y < n+1 := Nat.lt_succ_of_le (by simpa [inDeg] using card_le_univ (univ.filter (fun z => s z y)))
  have div := congrArg (fun z => z/(n+1)) eq
  have out : outDeg r x = outDeg s y := by
    simpa only [Nat.add_mul_div_left _ _ (Nat.succ_pos n),Nat.div_eq_of_lt lr,
      Nat.div_eq_of_lt ls,zero_add] using div
  rw [out] at eq
  exact ⟨out,Nat.add_right_cancel eq⟩

private abbrev View (I : Type) := (I → I → Bool) × (I → I → Bool)

private def diagram {I : Type} (q : Fin n → Fin n → Prop) [DecidableRel q] (a : I → Fin n) : View I :=
  (fun i j => decide (a i=a j),fun i j => decide (q (a i) (a j)))

open scoped Classical in
private theorem signed_weights (h : SameDeck r s k) (hkn : k ≤ n) (W : View I → ℤ)
    (small : Fintype.card I ≤ k) :
    (∑ a : I → Fin n, W (diagram r a)) = ∑ a : I → Fin n, W (diagram s a) := by
  classical
  have plus := DeckLocal.allMapWeight_eq h hkn (fun A B => (W (A,B)).toNat) small
  have minus := DeckLocal.allMapWeight_eq h hkn (fun A B => (-(W (A,B))).toNat) small
  change (∑ a : I → Fin n, (W (diagram r a)).toNat) = ∑ a : I → Fin n, (W (diagram s a)).toNat at plus
  change (∑ a : I → Fin n, (-(W (diagram r a))).toNat) = ∑ a : I → Fin n, (-(W (diagram s a))).toNat at minus
  have difference (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ a : I → Fin n, W (diagram q a)) =
      ((∑ a : I → Fin n, (W (diagram q a)).toNat : ℕ) : ℤ)-
      ((∑ a : I → Fin n, (-(W (diagram q a))).toNat : ℕ) : ℤ) := by
    simp only [Nat.cast_sum,← sum_sub_distrib,Int.toNat_sub_toNat_neg]
  rw [difference r,difference s,plus,minus]

private def term (n : ℕ) (cut : ℤ) (back forward equal : Bool) : ℤ :=
  (if back then 1 else 0) + (if forward then (n:ℤ)+1 else 0) - (if equal then cut else 0)

private theorem term_sum (q : Fin n → Fin n → Prop) [DecidableRel q] (x : Fin n) (c : ℤ) :
    (∑ y, term n c (decide (q y x)) (decide (q x y)) (decide (x=y))) = degreeCode q x - c := by
  classical
  simp only [term,decide_eq_true_eq,sum_sub_distrib,sum_add_distrib]
  have into : (∑ y, if q y x then (1:ℤ) else 0) = (inDeg q x : ℤ) := by
    simp [inDeg,sum_boole]
  have away : (∑ y, if q x y then (n+1:ℤ) else 0) = (outDeg q x : ℤ)*(n+1) := by
    rw [← sum_filter]
    simp [outDeg]
  rw [into,away]
  simp [degreeCode]

private def sees (H : I → I → Bool) (v : View (I ⊕ J)) : Prop :=
  (∀ i j : I, v.1 (.inl i) (.inl j) = true ↔ i=j) ∧
    ∀ i j : I, v.2 (.inl i) (.inl j) = H i j

omit [Fintype I] [Fintype J] in
private theorem sees_append (q : Fin n → Fin n → Prop) [DecidableRel q]
    (H : I → I → Bool) (a : I → Fin n) (z : J → Fin n) :
    sees H (diagram q (Sum.elim a z)) ↔ IsCopy H q a := by
  simp only [sees,diagram,Sum.elim_inl,IsCopy]
  constructor
  · rintro ⟨inj,rel⟩
    exact ⟨fun {i j} eq => (inj i j).mp (decide_eq_true eq),rel⟩
  · rintro ⟨inj,rel⟩
    exact ⟨fun i j => ⟨fun h => inj (of_decide_eq_true h),fun h => decide_eq_true (congrArg a h)⟩,rel⟩

/-- Every integer product of shifted named degree codes is read by the
deck on the named indices together with one free index per factor. -/
theorem rooted_factors (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (pick : J → I) (cut : J → ℤ) (budget : Fintype.card I+Fintype.card J ≤ k) :
    (∑ a ∈ copies H r, ∏ j, (degreeCode r (a (pick j)) - cut j)) =
      ∑ a ∈ copies H s, ∏ j, (degreeCode s (a (pick j)) - cut j) := by
  classical
  let W (v : View (I ⊕ J)) : ℤ := if sees H v then
    ∏ j, term n (cut j) (v.2 (.inr j) (.inl (pick j))) (v.2 (.inl (pick j)) (.inr j))
      (v.1 (.inl (pick j)) (.inr j)) else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ g : I ⊕ J → Fin n, W (diagram q g)) =
      ∑ a ∈ copies H q, ∏ j, (degreeCode q (a (pick j))-cut j) := by
    let e := Equiv.sumArrowEquivProdArrow I J (Fin n)
    calc
      _ = ∑ u : (I → Fin n) × (J → Fin n), W (diagram q (e.symm u)) :=
        Fintype.sum_equiv e _ _ (fun g => by rw [Equiv.symm_apply_apply])
      _ = ∑ a : I → Fin n, ∑ z : J → Fin n, W (diagram q (Sum.elim a z)) :=
        Fintype.sum_prod_type _
      _ = _ := by
        rw [copies,sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases valid : IsCopy H q a
        · simp only [W,sees_append,valid,ite_true]
          simp only [diagram,Sum.elim_inl,Sum.elim_inr]
          let f (j : J) (y : Fin n) := term n (cut j) (decide (q y (a (pick j))))
            (decide (q (a (pick j)) y)) (decide (a (pick j)=y))
          calc
            _ = ∏ j, ∑ y, f j y := by
              exact (Fintype.prod_sum f).symm
            _ = _ := prod_congr rfl fun j _ => term_sum q _ (cut j)
        · simp only [W,sees_append,valid,ite_false,sum_const_zero]
  rw [← one r,← one s]
  convert! signed_weights h hkn W (by simpa using budget) using 2 <;>
    exact congrArg (@Fintype.elems (I ⊕ J → Fin n)) (Subsingleton.elim _ _)

#print axioms rooted_factors

end DeckLocal.Separation

