import DeckLocal.RigidCoreComplementRect
import DeckLocal.CardCount

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def posBit (b : Bool) : ℕ := if b then 1 else 0
private def negBit (b : Bool) : ℕ := if b then 0 else 1

def outCount {A : Type*} [Fintype A] (r : A → A → Prop) [DecidableRel r] (x : A) : ℕ :=
  ∑ y, posBit (decide (r x y))

def nonedgeValue {A : Type*} (r : A → A → Prop) [DecidableRel r] (x y : A) : ℤ :=
  negBit (decide (r x y))

theorem outCount_pos_iff {A : Type*} [Fintype A] (r : A → A → Prop) [DecidableRel r] (x : A) :
    0 < outCount r x ↔ ∃ y, r x y := by
  classical
  simp only [outCount,posBit,decide_eq_true_eq,Finset.sum_boole,Nat.cast_id,Finset.card_pos]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,(mem_filter.mp hy).2⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

theorem nonedge_of_false {A : Type*} (r : A → A → Prop) [DecidableRel r] {x y : A} (h : ¬ r x y) :
    nonedgeValue r x y = 1 := by simp [nonedgeValue,negBit,h]

theorem nonedge_of_true {A : Type*} (r : A → A → Prop) [DecidableRel r] {x y : A} (h : r x y) :
    nonedgeValue r x y = 0 := by simp [nonedgeValue,negBit,h]

theorem raw_star_power {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) (d : ℕ) (bound : d+1 ≤ k) :
    (∑ x, outCount r x ^ d) = ∑ x, outCount s x ^ d := by
  let W := fun (_ : Fin (d+1) → Fin (d+1) → Bool) (A : Fin (d+1) → Fin (d+1) → Bool) =>
    ∏ j : Fin d, posBit (A 0 j.succ)
  have equal := DeckLocal.allMapWeight_eq deck hkn W (by simpa only [Fintype.card_fin] using bound)
  have val (R : Fin n → Fin n → Prop) [DecidableRel R] :
      (∑ f : Fin (d+1) → Fin n, W (fun i j => decide (f i=f j)) (fun i j => decide (R (f i) (f j)))) =
        ∑ x, outCount R x ^ d := by
    let E := (Fin.consEquiv (fun _ : Fin (d+1) => Fin n)).symm
    let term := fun t : Fin n × (Fin d → Fin n) => ∏ j, posBit (decide (R t.1 (t.2 j)))
    calc
      _ = ∑ t, term t := Fintype.sum_equiv E _ term (fun _ => rfl)
      _ = _ := by simp only [Fintype.sum_prod_type,term,outCount,Fintype.sum_pow]
  rw [← val r,← val s]
  convert! equal using 2 <;> exact congrArg (@Fintype.elems (Fin (d+1) → Fin n)) (Subsingleton.elim _ _)

theorem raw_complement_rectangle {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) (p q : ℕ) (bound : p+q ≤ k) :
    rectangleMoment (nonedgeValue r) p q = rectangleMoment (nonedgeValue s) p q := by
  let D := Fin p ⊕ Fin q
  let W := fun (_ : D → D → Bool) (A : D → D → Bool) => ∏ i : Fin p, ∏ j : Fin q, negBit (A (.inl i) (.inr j))
  have h := DeckLocal.allMapWeight_eq deck hkn W (by simpa only [D,Fintype.card_sum,Fintype.card_fin] using bound)
  have val (R : Fin n → Fin n → Prop) [DecidableRel R] :
      ((∑ f : D → Fin n, W (fun i j => decide (f i=f j)) (fun i j => decide (R (f i) (f j))) : ℕ) : ℤ) =
        rectangleMoment (nonedgeValue R) p q := by
    let E := Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) (Fin n)
    let term := fun t : (Fin p → Fin n) × (Fin q → Fin n) => ∏ i, ∏ j, negBit (decide (R (t.1 i) (t.2 j)))
    have split : (∑ f : D → Fin n, W (fun i j => decide (f i=f j)) (fun i j => decide (R (f i) (f j)))) =
        ∑ t, term t := Fintype.sum_equiv E _ term (fun _ => rfl)
    rw [split,Fintype.sum_prod_type,sum_comm]
    simp only [rectangleMoment,Fintype.sum_pow,term,nonedgeValue,Nat.cast_sum,Nat.cast_prod]
  rw [← val r,← val s]
  apply congrArg ((↑) : ℕ → ℤ)
  convert! h using 2 <;> exact congrArg (@Fintype.elems (D → Fin n)) (Subsingleton.elim _ _)

private theorem cut_powers {A B : Type} [Fintype A] [Fintype B] (u : A → ℤ) (v : B → ℤ) (m : ℕ)
    (mom : ∀ d ≤ m, (∑ i, u i^d) = ∑ j, v j^d) (S : Finset ℕ) (p : ℕ) (budget : S.card+p ≤ m) :
    (∑ i, u i^p * ∏ a ∈ S, (u i - a)) = ∑ j, v j^p * ∏ a ∈ S, (v j - a) := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simpa using mom p (by simpa using budget)
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at budget
    have expand {T : Type} [Fintype T] (f : T → ℤ) :
        (∑ i, f i^p * ∏ b ∈ insert a S, (f i - b)) =
        (∑ i, f i^(p+1) * ∏ b ∈ S, (f i - b)) - a * ∑ i, f i^p * ∏ b ∈ S, (f i - b) := by
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [prod_insert ha,pow_succ]
      ring
    rw [expand u,expand v,ih (p+1) (by omega),ih p (by omega)]

theorem zero_degree_count {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) (S : Finset ℕ) (nonzero : 0 ∉ S)
    (src : ∀ i, outCount r i = 0 ∨ outCount r i ∈ S) (dst : ∀ i, outCount s i = 0 ∨ outCount s i ∈ S)
    (budget : S.card < k) :
    Fintype.card {i // outCount r i = 0} = Fintype.card {i // outCount s i = 0} := by
  classical
  let c := ∏ a ∈ S, (0-(a : ℤ))
  have nc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact sub_ne_zero.mpr (by exact_mod_cast (show 0 ≠ a from fun h => nonzero (h ▸ ha)))
  have atZero (u : Fin n → ℕ) (support : ∀ i, u i = 0 ∨ u i ∈ S) :
      (∑ i, ∏ a ∈ S, ((u i : ℤ)-a)) = (Fintype.card {i // u i = 0} : ℤ) * c := by
    calc
      _ = ∑ i, if u i = 0 then c else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : u i = 0
        · rw [ite_eq_left h,h]
          rfl
        · rw [ite_eq_right h]
          exact prod_eq_zero ((support i).resolve_left h) (sub_self _)
      _ = _ := by rw [← sum_filter,sum_const,Fintype.card_subtype,nsmul_eq_mul]
  have h := cut_powers (fun i => (outCount r i : ℤ)) (fun i => (outCount s i : ℤ)) S.card
    (fun d hd => by exact_mod_cast raw_star_power deck hkn d (by omega)) S 0 (by omega)
  simp only [pow_zero,one_mul] at h
  exact_mod_cast mul_right_cancel₀ nc (((atZero _ src).symm.trans h).trans (atZero _ dst))

#print axioms raw_complement_rectangle
#print axioms zero_degree_count

end DeckLocal.RigidCore

