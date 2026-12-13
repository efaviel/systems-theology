import DeckLocal.RigidCorePolynomials

/-! A labelled profile cloud with t entries is determined by its polynomial
moments through degree 2t-1 under any known, nonvanishing integral mass. -/

namespace DeckLocal.RigidCore

open Finset MvPolynomial

variable {J T : Type*} [Fintype J] [Fintype T]

theorem weighted_profiles_identified (w v : J → T → ℕ) (mass : (T → ℕ) → ℤ)
    (positive : ∀ j, mass (w j) ≠ 0) (positive' : ∀ j, mass (v j) ≠ 0)
    (mom : ∀ d : T → ℕ, (∑ i, d i) + 1 ≤ 2 * Fintype.card J →
      (∑ j, mass (w j) * ∏ i, (w j i : ℤ) ^ d i) = ∑ j, mass (v j) * ∏ i, (v j i : ℤ) ^ d i) :
    ∃ e : J ≃ J, ∀ j, w j = v (e j) := by
  classical
  let S := univ.image w ∪ univ.image v
  have wmem (j : J) : w j ∈ S := mem_union_left _ (mem_image_of_mem w (mem_univ j))
  have vmem (j : J) : v j ∈ S := mem_union_right _ (mem_image_of_mem v (mem_univ j))
  have size : S.card ≤ 2 * Fintype.card J := by
    have s := Finset.card_union_le (univ.image w) (univ.image v)
    have a := Finset.card_image_le (f := w) (s := univ)
    have b := Finset.card_image_le (f := v) (s := univ)
    simp only [card_univ] at a b
    dsimp [S]
    omega
  have transfer (p : MvPolynomial T ℤ) (pd : p.totalDegree + 1 ≤ 2 * Fintype.card J) :
      (∑ j, mass (w j) * eval (fun i => (w j i : ℤ)) p) =
        ∑ j, mass (v j) * eval (fun i => (v j i : ℤ)) p := by
    have expand (u : J → T → ℕ) : (∑ j, mass (u j) * eval (fun i => (u j i : ℤ)) p) =
        ∑ m ∈ p.support, p.coeff m * ∑ j, mass (u j) * ∏ i, (u j i : ℤ) ^ m i := by
      simp_rw [eval_eq',mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro j _
      ring
    rw [expand,expand]
    apply sum_congr rfl
    intro m hm
    have bound := le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun (_ : T) (a : ℕ) => a) (fun _ => rfl)] at bound
    rw [mom m (by omega)]
  have count (z : T → ℕ) : Fintype.card {j // w j = z} = Fintype.card {j // v j = z} := by
    by_cases hz : z ∈ S
    · let A := S.erase z
      have diff (y : T → ℕ) (hy : y ∈ A) : ∃ i, z i ≠ y i := by
        by_contra! same
        exact (mem_erase.mp hy).1 (funext same).symm
      let pick := fun y : A => Classical.choose (diff y.val y.property)
      let P : MvPolynomial T ℤ := ∏ y : A, (X (pick y) - C (y.val (pick y) : ℤ))
      let ev := fun u : T → ℕ => eval (fun i => (u i : ℤ)) P
      have degree : P.totalDegree ≤ A.card := by
        apply (totalDegree_finsetProd _ _).trans
        calc
          _ ≤ ∑ _y : A, 1 := sum_le_sum fun i _ => (totalDegree_sub_C_le _ _).trans (by simp only [totalDegree_X,Nat.le_refl])
          _ = _ := by simp
      have evaluate (u : T → ℕ) : ev u = ∏ y : A, ((u (pick y) : ℤ) - y.val (pick y)) := by simp [ev,P]
      have positiveEval : ev z ≠ 0 := by
        rw [evaluate]
        apply Finset.prod_ne_zero_iff.mpr
        intro y _
        exact sub_ne_zero.mpr (by exact_mod_cast Classical.choose_spec (diff y.val y.property))
      have off (u : T → ℕ) (hu : u ∈ S) (ne : u ≠ z) : ev u = 0 := by
        let y : A := ⟨u,mem_erase.mpr ⟨ne,hu⟩⟩
        rw [evaluate]
        exact Finset.prod_eq_zero (mem_univ y) (sub_self _)
      have value (u : J → T → ℕ) (member : ∀ j, u j ∈ S) :
          (∑ j, mass (u j) * ev (u j)) = (Fintype.card {j // u j = z} : ℤ) * (mass z * ev z) := by
        calc
          _ = ∑ j : J, if u j = z then mass z * ev z else 0 := by
            apply sum_congr rfl
            intro j _
            by_cases h : u j = z
            · rw [h,ite_eq_left rfl]
            · rw [ite_eq_right h,off _ (member j) h,mul_zero]
          _ = _ := by rw [← sum_filter,sum_const,Fintype.card_subtype,nsmul_eq_mul]
      have mpos : mass z ≠ 0 := by
        rcases mem_union.mp hz with h|h
        · obtain ⟨j,_,rfl⟩ := mem_image.mp h
          exact positive j
        · obtain ⟨j,_,rfl⟩ := mem_image.mp h
          exact positive' j
      have cardErase : A.card+1 = S.card := Finset.card_erase_add_one hz
      have eq := ((value w wmem).symm.trans (transfer P (by omega))).trans (value v vmem)
      exact_mod_cast mul_right_cancel₀ (mul_ne_zero mpos positiveEval) eq
    · have zero (u : J → T → ℕ) (mem : ∀ j, u j ∈ S) : Fintype.card {j // u j = z} = 0 := by
        rw [Fintype.card_subtype]
        exact Finset.card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j h => hz ((mem_filter.mp h).2 ▸ mem j))
      exact (zero _ wmem).trans (zero _ vmem).symm
  let fibers := fun z => Fintype.equivOfCardEq (count z)
  exact ⟨Equiv.ofFiberEquiv fibers,fun j => (Equiv.ofFiberEquiv_map fibers j).symm⟩

#print axioms weighted_profiles_identified

end DeckLocal.RigidCore

