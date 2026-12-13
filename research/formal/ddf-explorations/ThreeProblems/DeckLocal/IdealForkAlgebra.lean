import DeckLocal.CoreBoundDiscrepancy

/-! When two ambiguous columns are not named, the mixed terms
distinguish either the changed rows or the unchanged rows up to exchange. -/

namespace DeckLocal.Ideal

open Finset

def powers {α : Type*} (A : Finset α) (f : α → ℕ) (i : ℕ) : ℤ :=
  ∑ x ∈ A, (f x : ℤ)^i

private theorem matched_of_powers {α : Type*} [Fintype α] (A B : Finset α) (f : α → ℕ)
    (sizes : A.card=B.card) (h : ∀ i ≤ A.card, powers A f i = powers B f i) :
    A.val.map f = B.val.map f := by
  classical
  have raw (T : Finset α) (i : ℕ) : (∑ x : T, (f x.val : ℤ)^i) = powers T f i := by
    rw [univ_eq_attach T,Finset.sum_attach T (fun x => (f x : ℤ)^i)]
    rfl
  have eq := CoreBound.multiset_eq_of_powers (fun a : A => f a.1) (fun b : B => f b.1)
    (by simpa using sizes) (fun i hi => by
      have zz := (raw A i).trans ((h i (by simpa using hi)).trans (raw B i).symm)
      exact_mod_cast zz)
  have mapped (T : Finset α) :
      (univ : Finset T).val.map (fun z => f z.1) = T.val.map f := by
    simpa [Subtype.restrict_def,Finset.filter_mem_eq_inter] using
      (univ_val_map_subtype_restrict f (· ∈ T))
  simpa only [mapped] using eq

theorem first_difference_pair (X Y : ℕ → ℤ) (a b : ℕ)
    (vanish : ∀ i j, i+j ≤ a+b → X i*Y j + Y i*X j = 0) :
    (∀ i ≤ a, X i=0) ∨ ∀ j ≤ b, Y j=0 := by
  classical
  by_contra both
  push Not at both
  obtain ⟨⟨i,hi,xi⟩,⟨j,hj,yj⟩⟩ := both
  have hx : ∃ i, i ≤ a ∧ X i ≠ 0 := ⟨i,hi,xi⟩
  have hy : ∃ j, j ≤ b ∧ Y j ≠ 0 := ⟨j,hj,yj⟩
  let u := Nat.find hx
  let v := Nat.find hy
  obtain ⟨ua,xu⟩ := Nat.find_spec hx
  obtain ⟨vb,yv⟩ := Nat.find_spec hy
  have h := vanish u v (Nat.add_le_add ua vb)
  rcases lt_trichotomy u v with small | eqn | large
  · have before : Y u=0 := by
      by_contra nz
      exact (Nat.find_min hy small) ⟨by omega,nz⟩
    rw [before,zero_mul,add_zero] at h
    exact (mul_ne_zero xu yv) h
  · rw [eqn, mul_comm (Y v)] at h
    have zero : X v * Y v = 0 := by omega
    exact (mul_ne_zero (eqn ▸ xu) yv) zero
  · have before : X v=0 := by
      by_contra nz
      exact (Nat.find_min hx large) ⟨by omega,nz⟩
    rw [before,mul_zero,add_zero] at h
    exact (mul_ne_zero xu yv) h

theorem fork_disjunction {α : Type*} [Fintype α] (A B C D : Finset α) (f : α → ℕ)
    (ab : A.card=B.card) (cd : C.card=D.card)
    (vanish : ∀ i j, i+j ≤ A.card+C.card →
      (powers A f i-powers B f i)*(powers C f j-powers D f j) +
        (powers C f i-powers D f i)*(powers A f j-powers B f j)=0) :
    A.val.map f=B.val.map f ∨ C.val.map f=D.val.map f := by
  rcases first_difference_pair _ _ A.card C.card vanish with left | right
  · exact Or.inl (matched_of_powers A B f ab fun i hi => sub_eq_zero.mp (left i hi))
  · exact Or.inr (matched_of_powers C D f cd fun j hj => sub_eq_zero.mp (right j hj))

theorem matched_rows_of_powers {α : Type*} [Fintype α] (A B : Finset α) (f : α → ℕ)
    (ab : A.card=B.card) (same : ∀ i ≤ A.card, powers A f i = powers B f i) :
    A.val.map f=B.val.map f := matched_of_powers A B f ab same

#print axioms fork_disjunction

end DeckLocal.Ideal

