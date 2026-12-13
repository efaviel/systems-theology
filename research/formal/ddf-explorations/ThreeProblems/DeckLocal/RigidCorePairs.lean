import DeckLocal.RigidCorePolynomials

/-! A permutation action on fixed points and individually invariant pairs
has a separating weight moment that uses one mark per pair. -/

namespace DeckLocal.RigidCore

open Finset MvPolynomial

variable {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]

theorem invariant_value (perm : G → I ≃ I) (idg : G) (w v : I → ℕ) (b : ℕ)
    (mom : HasMoments (fun g i => perm g i) w v b) (p : MvPolynomial I ℤ) (dp : p.totalDegree ≤ b)
    (constant : ∀ (u : I → ℕ) (g : G),
      eval (fun i => (u (perm g i) : ℤ)) p = eval (fun i => (u i : ℤ)) p) :
    eval (fun i => (w i : ℤ)) p = eval (fun i => (v i : ℤ)) p := by
  have eq := eval_moments _ _ _ _ mom p dp
  simp_rw [constant] at eq
  simp only [sum_const,card_univ,nsmul_eq_mul] at eq
  have c : (Fintype.card G : ℤ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨idg⟩).ne'
  exact mul_left_cancel₀ c eq

/-- Each given pair is preserved as a set by every allowed permutation.
All unpaired coordinates are fixed. -/
theorem pair_action_alignment (perm : G → I ≃ I) (idg : G) (unit : ∀ i, perm idg i = i)
    (l r : J → I)
    (pairs : ∀ g j, (perm g (l j) = l j ∧ perm g (r j) = r j) ∨
      (perm g (l j) = r j ∧ perm g (r j) = l j))
    (rest : ∀ i, (∀ j, i ≠ l j ∧ i ≠ r j) → ∀ g, perm g i = i)
    (w v : I → ℕ) (b : ℕ) (two : 2 ≤ b) (slots : Fintype.card J ≤ b)
    (mom : HasMoments (fun g i => perm g i) w v b) :
    ∃ g : G, ∀ i, w i = v (perm g i) := by
  classical
  have ss (j : J) : (w (l j) : ℤ)+w (r j) = v (l j)+v (r j) := by
    let p := (X (l j) + X (r j) : MvPolynomial I ℤ)
    have deg : p.totalDegree ≤ b := (totalDegree_add _ _).trans (by rw [totalDegree_X,totalDegree_X]; omega)
    have c (u : I → ℕ) (g : G) : eval (fun i => (u (perm g i) : ℤ)) p = eval (fun i => (u i : ℤ)) p := by
      rcases pairs g j with h|h <;> simp [p,h.1,h.2,add_comm]
    simpa [p] using invariant_value perm idg _ _ _ mom p deg c
  have pp (j : J) : (w (l j) : ℤ)*w (r j) = v (l j)*v (r j) := by
    let p := (X (l j) * X (r j) : MvPolynomial I ℤ)
    have deg : p.totalDegree ≤ b := (totalDegree_mul _ _).trans (by rw [totalDegree_X,totalDegree_X]; omega)
    have c (u : I → ℕ) (g : G) : eval (fun i => (u (perm g i) : ℤ)) p = eval (fun i => (u i : ℤ)) p := by
      rcases pairs g j with h|h <;> simp [p,h.1,h.2,mul_comm]
    simpa [p] using invariant_value perm idg _ _ _ mom p deg c
  have unordered (j : J) : (v (l j) = w (l j) ∧ v (r j) = w (r j)) ∨
      (v (l j) = w (r j) ∧ v (r j) = w (l j)) := by
    have s := ss j
    have p := pp j
    have root : ((v (l j) : ℤ)-w (l j))*((v (l j) : ℤ)-w (r j)) = 0 := by
      linear_combination - (v (l j) : ℤ) * s + p
    rcases mul_eq_zero.mp root with h|h
    · left
      have e := sub_eq_zero.mp h
      constructor
      · exact_mod_cast e
      · exact_mod_cast (show (v (r j) : ℤ) = w (r j) by omega)
    · right
      have e := sub_eq_zero.mp h
      constructor
      · exact_mod_cast e
      · exact_mod_cast (show (v (r j) : ℤ) = w (l j) by omega)
  let flag := fun j : J => if w (l j) = w (r j) then (1 : MvPolynomial I ℤ)
    else C ((w (l j) : ℤ)-w (r j)) * (X (l j) - C (w (r j) : ℤ))
  let P := ∏ j, flag j
  have fd (j : J) : (flag j).totalDegree ≤ 1 := by
    dsimp [flag]
    split
    · simp
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (totalDegree_sub_C_le _ _).trans (by rw [totalDegree_X])
  have pd : P.totalDegree ≤ b := by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _j : J, 1 := sum_le_sum fun j _ => fd j
      _ = Fintype.card J := by simp
      _ ≤ _ := slots
  have value (u : I → ℕ) (j : J) : eval (fun i => (u i : ℤ)) (flag j) =
      if w (l j) = w (r j) then 1 else ((w (l j) : ℤ)-w (r j))*((u (l j) : ℤ)-w (r j)) := by
    by_cases h : w (l j) = w (r j) <;> simp [flag,h]
  have in_pair (u : I → ℕ) (hu : ∀ j, (u (l j) = w (l j) ∧ u (r j) = w (r j)) ∨
      (u (l j) = w (r j) ∧ u (r j) = w (l j))) (g : G) (j : J) :
      u (perm g (l j)) = w (l j) ∨ u (perm g (l j)) = w (r j) := by
    rcases pairs g j with h|h <;> rw [h.1] <;> rcases hu j with d|d <;> simp [d]
  have nonneg (u : I → ℕ) (hu : ∀ j, (u (l j) = w (l j) ∧ u (r j) = w (r j)) ∨
      (u (l j) = w (r j) ∧ u (r j) = w (l j))) (g : G) (j : J) :
      0 ≤ eval (fun i => (u (perm g i) : ℤ)) (flag j) := by
    rw [value]
    split
    · decide
    · rcases in_pair u hu g j with h|h
      · rw [h]
        exact mul_self_nonneg _
      · simp [h]
  have own (j : J) : (w (l j) = w (l j) ∧ w (r j) = w (r j)) ∨
      (w (l j) = w (r j) ∧ w (r j) = w (l j)) := Or.inl ⟨rfl,rfl⟩
  have idpos : 0 < eval (fun i => (w (perm idg i) : ℤ)) P := by
    simp only [P,map_prod,unit]
    apply prod_pos
    intro j _
    rw [value]
    split
    · decide
    · rename_i neq
      apply mul_self_pos.mpr
      exact sub_ne_zero.mpr (by exact_mod_cast neq)
  have all (g : G) : 0 ≤ eval (fun i => (w (perm g i) : ℤ)) P := by
    simp only [P,map_prod]
    exact prod_nonneg fun j _ => nonneg w own g j
  have sourcePos := idpos.trans_le (single_le_sum (fun g _ => all g) (mem_univ idg))
  have compared := eval_moments _ _ _ _ mom P pd
  rw [compared] at sourcePos
  have some : ∃ g : G, eval (fun i => (v (perm g i) : ℤ)) P ≠ 0 := by
    by_contra! no
    simp only [no,sum_const_zero] at sourcePos
    omega
  obtain ⟨g,good⟩ := some
  have left (j : J) : v (perm g (l j)) = w (l j) := by
    by_cases h : w (l j) = w (r j)
    · rcases in_pair v unordered g j with yes|yes
      · exact yes
      · exact yes.trans h.symm
    · rcases in_pair v unordered g j with yes|bad
      · exact yes
      · exfalso
        apply good
        simp only [P,map_prod]
        apply prod_eq_zero (mem_univ j)
        rw [value,ite_eq_right h,bad,sub_self,mul_zero]
  have right (j : J) : v (perm g (r j)) = w (r j) := by
    have sum := ss j
    have hh := left j
    rcases pairs g j with h|h <;> rw [h.1] at hh <;> rw [h.2] <;> omega
  refine ⟨g,fun i => ?_⟩
  by_cases used : ∃ j, i = l j ∨ i = r j
  · obtain ⟨j,h|h⟩ := used
    · rw [h,left]
    · rw [h,right]
  · have fixed := rest i (by simpa only [not_exists,not_or] using used)
    have deg : (X i : MvPolynomial I ℤ).totalDegree ≤ b := by rw [totalDegree_X]; omega
    have c (u : I → ℕ) (a : G) :
        eval (fun j => (u (perm a j) : ℤ)) (X i) = eval (fun j => (u j : ℤ)) (X i) := by simp [fixed]
    have h := invariant_value perm idg _ _ _ mom (X i) deg c
    rw [fixed]
    exact_mod_cast (by simpa using h : (w i : ℤ) = v i)

#print axioms pair_action_alignment

end DeckLocal.RigidCore

