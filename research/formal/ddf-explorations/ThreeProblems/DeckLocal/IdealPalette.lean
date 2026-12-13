import DeckLocal.IdealForkAlgebra

/-! A known integer palette limits the number of power sums needed to
distinguish two exchanged predecessor classes. -/

namespace DeckLocal.Ideal

open Finset

private def mixed {α : Type*} (T : Finset ℕ) (i : ℕ) (A : Finset α) (f : α → ℕ) : ℤ :=
  ∑ x∈A,(f x : ℤ)^i * ∏ d∈T,((f x : ℤ)-d)

private theorem mixed_insert {α : Type*} (d : ℕ) (T : Finset ℕ) (hd : d∉T)
    (i : ℕ) (A : Finset α) (f : α → ℕ) :
    mixed (insert d T) i A f=mixed T (i+1) A f-(d : ℤ)*mixed T i A f := by
  simp only [mixed,Finset.prod_insert hd,mul_sum,← sum_sub_distrib,pow_succ]
  apply sum_congr rfl
  intro x _
  ring

private theorem mixed_eq {α : Type*} (A B : Finset α) (f : α → ℕ) (m : ℕ)
    (eqn : ∀ i ≤ m,powers A f i=powers B f i) (T : Finset ℕ) (i : ℕ) (budget : T.card+i ≤ m) :
    mixed T i A f=mixed T i B f := by
  induction T using Finset.induction_on generalizing i with
  | empty => simpa [mixed,powers] using eqn i (by simpa using budget)
  | @insert d T hd ih =>
    rw [mixed_insert d T hd,mixed_insert d T hd,ih (i+1) (by simp [hd] at budget; omega),
      ih i (by simp [hd] at budget; omega)]

theorem palette_powers {α : Type*} (A B : Finset α) (f : α → ℕ) (U : Finset ℕ)
    (inA : ∀ x∈A,f x∈U) (inB : ∀ x∈B,f x∈U)
    (eqn : ∀ i ≤ U.card-1,powers A f i=powers B f i) : A.val.map f=B.val.map f := by
  classical
  apply Multiset.ext.mpr
  intro z
  by_cases hz : z∈U
  · let T := U.erase z
    let p (v : ℕ) := ∏ d∈T,((v : ℤ)-d)
    have nz : p z≠0 := prod_ne_zero_iff.mpr (fun d hd =>
      sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hd).1.symm))
    have vanish {v : ℕ} (hv : v∈U) (ne : v≠z) : p v=0 :=
      prod_eq_zero (mem_erase.mpr ⟨ne,hv⟩) (sub_self (v:ℤ))
    have one (V : Finset α) (inside : ∀ x∈V,f x∈U) :
        mixed T 0 V f=((V.val.map f).count z : ℤ)*p z := by
      have cnt : (V.val.map f).count z=(V.filter (fun x => f x=z)).card := by
        simp [Multiset.count,Multiset.countP_map,← Finset.filter_val,eq_comm]
      rw [cnt]
      simp only [mixed,pow_zero,one_mul]
      change (∑ x∈V,p (f x))=_
      calc
        _ = ∑ x∈V,if f x=z then p z else 0 := by
          apply sum_congr rfl
          intro x hx
          by_cases he : f x=z
          · simp [he]
          · simp [he,vanish (inside x hx) he]
        _ = _ := by rw [← sum_filter]; simp
    have he := mixed_eq A B f (U.card-1) eqn T 0 (by simp [T,card_erase_of_mem hz])
    rw [one A inA,one B inB] at he
    exact_mod_cast mul_right_cancel₀ nz he
  · have zero (V : Finset α) (inside : ∀ x∈V,f x∈U) : z∉V.val.map f := by
      rintro hit
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hit
      exact hz (inside x hx)
    simp [Multiset.count_eq_zero.mpr (zero A inA),Multiset.count_eq_zero.mpr (zero B inB)]

theorem matched_bounded {α : Type*} [Fintype α] (A B : Finset α) (f : α → ℕ) (U : Finset ℕ)
    (cards : A.card=B.card) (inA : ∀ x∈A,f x∈U) (inB : ∀ x∈B,f x∈U)
    (eqn : ∀ i ≤ min A.card (U.card-1),powers A f i=powers B f i) : A.val.map f=B.val.map f := by
  rcases le_total A.card (U.card-1) with h|h
  · exact matched_rows_of_powers A B f cards (by simpa [min_eq_left h] using eqn)
  · exact palette_powers A B f U inA inB (by simpa [min_eq_right h] using eqn)

theorem fork_palette_disjunction {α : Type*} [Fintype α] (A B C D : Finset α)
    (f : α → ℕ) (U : Finset ℕ) (ab : A.card=B.card) (cd : C.card=D.card)
    (inA : ∀ x∈A,f x∈U) (inB : ∀ x∈B,f x∈U) (inC : ∀ x∈C,f x∈U) (inD : ∀ x∈D,f x∈U)
    (vanish : ∀ i j,i+j ≤ min A.card (U.card-1)+min C.card (U.card-1) →
      (powers A f i-powers B f i)*(powers C f j-powers D f j) +
        (powers C f i-powers D f i)*(powers A f j-powers B f j)=0) :
    A.val.map f=B.val.map f ∨ C.val.map f=D.val.map f := by
  rcases first_difference_pair _ _ _ _ vanish with left|right
  · exact Or.inl (matched_bounded A B f U ab inA inB (fun i hi => sub_eq_zero.mp (left i hi)))
  · exact Or.inr (matched_bounded C D f U cd inC inD (fun i hi => sub_eq_zero.mp (right i hi)))

#print axioms fork_palette_disjunction

end DeckLocal.Ideal

