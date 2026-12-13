import Mathlib

/-! A polynomial of degree at most the order of a permutation group separates
two distinct orbits of integral weight vectors. -/

namespace DeckLocal.RigidCore

open Finset MvPolynomial

variable {I G : Type*} [Fintype I] [Fintype G]

def HasMoments (move : G → I → I) (w v : I → ℕ) (b : ℕ) : Prop :=
  ∀ d : I → ℕ, (∑ i, d i) ≤ b →
    (∑ g, ∏ i, w (move g i) ^ d i) = ∑ g, ∏ i, v (move g i) ^ d i

theorem eval_moments (move : G → I → I) (w v : I → ℕ) (b : ℕ)
    (mom : HasMoments move w v b) (p : MvPolynomial I ℤ) (deg : p.totalDegree ≤ b) :
    (∑ g, eval (fun i => (w (move g i) : ℤ)) p) =
      ∑ g, eval (fun i => (v (move g i) : ℤ)) p := by
  classical
  have expansion (u : I → ℕ) :
      (∑ g, eval (fun i => (u (move g i) : ℤ)) p) =
        ∑ m ∈ p.support, p.coeff m * ∑ g, ∏ i, (u (move g i) : ℤ) ^ m i := by
    simp_rw [eval_eq']
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [expansion,expansion]
  apply sum_congr rfl
  intro m hm
  have bound : (∑ i, m i) ≤ b := by
    have t := (le_totalDegree hm).trans deg
    rw [Finsupp.sum_fintype m (fun (_ : I) (a : ℕ) => a) (fun _ => rfl)] at t
    exact t
  exact congrArg (p.coeff m * ·) (by exact_mod_cast mom m bound)

private theorem digits_eq_sum (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ j, b^j.val * f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Nat.ofDigits_cons,Fin.sum_univ_succ,ih,mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

noncomputable def digitWeight (b : ℕ) (i : I) : ℕ := b ^ (Fintype.equivFin I i).val

private theorem weighted_digits (b : ℕ) (f : I → ℕ) :
    (∑ i, digitWeight b i * f i) = Nat.ofDigits b (List.ofFn (f ∘ (Fintype.equivFin I).symm)) := by
  rw [digits_eq_sum]
  apply Fintype.sum_equiv (Fintype.equivFin I)
  intro i
  simp [digitWeight]

theorem digit_injective (b : ℕ) (hb : 1 < b) (f h : I → ℕ)
    (hf : ∀ i, f i < b) (hh : ∀ i, h i < b)
    (eq : (∑ i, digitWeight b i * f i) = ∑ i, digitWeight b i * h i) : f = h := by
  rw [weighted_digits,weighted_digits] at eq
  have lists := Nat.ofDigits_inj_of_len_eq hb (by simp)
    (fun l hl => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact hf _)
    (fun l hl => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact hh _) eq
  have functions := List.ofFn_injective lists
  funext i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun functions (Fintype.equivFin I i)

private noncomputable def linear (weights : I → ℕ) (f : I → I) : MvPolynomial I ℤ :=
  ∑ i, C (weights i : ℤ) * X (f i)

private theorem degree_linear (weights : I → ℕ) (f : I → I) :
    (linear weights f).totalDegree ≤ 1 := by
  classical
  have bound (S : Finset I) : (∑ i ∈ S, (C (weights i : ℤ) * X (f i) : MvPolynomial I ℤ)).totalDegree ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi]
      apply (totalDegree_add _ _).trans
      apply max_le _ ih
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,totalDegree_X]
  exact bound univ

private noncomputable def orbitPoly (move : G → I → I) (weights : I → ℕ) (k : ℕ) :
    MvPolynomial I ℤ := ∏ g, (linear weights (move g) - C (k : ℤ))

private theorem degree_orbitPoly (move : G → I → I) (weights : I → ℕ) (k : ℕ) :
    (orbitPoly move weights k).totalDegree ≤ Fintype.card G := by
  classical
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _g : G, 1 := by
      apply sum_le_sum
      intro g _
      exact (totalDegree_sub_C_le _ _).trans (degree_linear _ _)
    _ = _ := by simp

private theorem eval_orbitPoly (move : G → I → I) (weights : I → ℕ) (k : ℕ) (w : I → ℕ) :
    eval (fun i => (w i : ℤ)) (orbitPoly move weights k) =
      ∏ g, (((∑ i, weights i * w (move g i) : ℕ) : ℤ) - (k : ℤ)) := by
  classical
  simp [orbitPoly,linear]

/-- Orbit moments through the number of group elements identify the orbit itself. -/
theorem orbit_identified (move : G → I → I) (identity : G) (unit : ∀ i, move identity i = i)
    (permute : ∀ z : G, ∃ e : G ≃ G, ∀ g i, move (e g) i = move z (move g i))
    (w v : I → ℕ) (mom : HasMoments move w v (Fintype.card G)) :
    ∃ a : G, ∀ i, v (move a i) = w i := by
  classical
  let b := 2 + (∑ i, w i) + ∑ i, v i
  have boundW (i : I) : w i < b := by
    have h := single_le_sum (f := w) (fun j _ => Nat.zero_le (w j)) (mem_univ i)
    dsimp [b]
    omega
  have boundV (i : I) : v i < b := by
    have h := single_le_sum (f := v) (fun j _ => Nat.zero_le (v j)) (mem_univ i)
    dsimp [b]
    omega
  let weight : I → ℕ := digitWeight b
  let encode := fun f : I → ℕ => ∑ i, weight i * f i
  let p := orbitPoly move weight (encode w)
  let value := fun x : I → ℕ => eval (fun i => (x i : ℤ)) p
  have same (x : I → ℕ) (z : G) : value (fun i => x (move z i)) = value x := by
    obtain ⟨e,he⟩ := permute z
    dsimp only [value,p]
    rw [eval_orbitPoly,eval_orbitPoly]
    apply Fintype.prod_equiv e
    intro g
    simp only [he]
  have sums := eval_moments move w v _ mom p (degree_orbitPoly ..)
  change (∑ g, value (fun i => w (move g i))) = ∑ g, value (fun i => v (move g i)) at sums
  simp_rw [same] at sums
  simp only [sum_const,card_univ,nsmul_eq_mul] at sums
  have cardpos : (Fintype.card G : ℤ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨identity⟩).ne'
  have eqVal := mul_left_cancel₀ cardpos sums
  have wp : value w = 0 := by
    rw [show value w = _ from eval_orbitPoly move weight (encode w) w]
    apply prod_eq_zero (mem_univ identity)
    simp [unit,encode]
  have vp : value v = 0 := eqVal.symm.trans wp
  change eval (fun i => (v i : ℤ)) (orbitPoly move weight (encode w)) = 0 at vp
  rw [eval_orbitPoly] at vp
  obtain ⟨g,_,hg⟩ := prod_eq_zero_iff.mp vp
  have digits : encode (fun i => v (move g i)) = encode w := by
    have heq := sub_eq_zero.mp hg
    exact_mod_cast heq
  have equals := digit_injective b (by dsimp [b]; omega) _ _ (fun i => boundV (move g i)) boundW digits
  exact ⟨g,fun i => congrFun equals i⟩

#print axioms orbit_identified

end DeckLocal.RigidCore
