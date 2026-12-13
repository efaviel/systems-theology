import Mathlib

/-! Four coordinate marks determine the support of two positively weighted
vectors. The argument uses the product of two squared coordinate differences. -/

namespace DeckLocal.EightAtSeventeen.Separate

def PairMoments {I : Type*} (a b c d : I → ℤ) (A B C D : ℤ) : Prop :=
  ∀ i j, ∀ p q : ℕ, p ≤ 2 → q ≤ 2 →
    A*(a i)^p*(a j)^q + B*(b i)^p*(b j)^q =
    C*(c i)^p*(c j)^q + D*(d i)^p*(d j)^q

private theorem in_support {I : Type*} {a b c d : I → ℤ} {A B C D : ℤ}
    (positive : 0 < C) (nonnegative : 0 ≤ D) (mom : PairMoments a b c d A B C D) :
    c = a ∨ c = b := by
  classical
  by_contra! fail
  obtain ⟨i,hi⟩ := Function.ne_iff.mp fail.1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp fail.2
  have expand :
      A*(a i-a i)^2*(a j-b j)^2 + B*(b i-a i)^2*(b j-b j)^2 =
      C*(c i-a i)^2*(c j-b j)^2 + D*(d i-a i)^2*(d j-b j)^2 := by
    linear_combination
      (mom i j 2 2 (by decide) (by decide))
      - 2*(b j)*(mom i j 2 1 (by decide) (by decide))
      + (b j)^2*(mom i j 2 0 (by decide) (by decide))
      - 2*(a i)*(mom i j 1 2 (by decide) (by decide))
      + 4*(a i)*(b j)*(mom i j 1 1 (by decide) (by decide))
      - 2*(a i)*(b j)^2*(mom i j 1 0 (by decide) (by decide))
      + (a i)^2*(mom i j 0 2 (by decide) (by decide))
      - 2*(a i)^2*(b j)*(mom i j 0 1 (by decide) (by decide))
      + (a i)^2*(b j)^2*(mom i j 0 0 (by decide) (by decide))
  have left : 0 < C*(c i-a i)^2*(c j-b j)^2 :=
    mul_pos (mul_pos positive (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))
  have right : 0 ≤ D*(d i-a i)^2*(d j-b j)^2 :=
    mul_nonneg (mul_nonneg nonnegative (sq_nonneg _)) (sq_nonneg _)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at expand
  omega

theorem two_weighted_populations {I : Type*} {a b c d : I → ℤ} {A B C D : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (mom : PairMoments a b c d A B C D) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have cHit := in_support hC hD.le mom
  have dHit := in_support hD hC.le (a:=a) (b:=b) (c:=d) (d:=c) (A:=A) (B:=B)
    (fun i j p q hp hq => (mom i j p q hp hq).trans (add_comm _ _))
  have aHit := in_support hA hB.le (a:=c) (b:=d) (c:=a) (d:=b) (A:=C) (B:=D)
    (fun i j p q hp hq => (mom i j p q hp hq).symm)
  have bHit := in_support hB hA.le (a:=c) (b:=d) (c:=b) (d:=a) (A:=C) (B:=D)
    (fun i j p q hp hq => (mom i j p q hp hq).symm.trans (add_comm _ _))
  tauto

#print axioms two_weighted_populations

end DeckLocal.EightAtSeventeen.Separate
