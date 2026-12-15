module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelSparse

/-!
# The observable projection of a three-bit detector

Pair data identify the orthogonal projection away from parity. Sparsity
controls the lost energy. For the symmetric family the minimum singular
value survives exactly.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace SelfTest
variable {I : Type} [DecidableEq I] {S : Finset (Finset I)}
  {k : ℕ} {f : Finset I → ℝ} {h : ℝ}

open Conditioning Trade
variable [Fintype I] {g : Finset I → ℝ}

def normSq (f : Finset I → ℝ) := ∑ w, (f w)^2

def moment (f : Finset I → ℝ) := ∑ w, sign w * f w

def visible (f : Finset I → ℝ) (w : Finset I) := f w - sign w * (moment f/8)


omit [DecidableEq I] [Fintype I] in
theorem sign2 (w : Finset I) : sign w * sign w = 1 := by
  rcases sign_cases w with e|e <;> rw [e] <;> norm_num

theorem silent_shape (n : Fintype.card I = 3) (same : Silent f 2) (w : Finset I) :
    f w = sign w * f ∅ := by
  have e (v : Finset I) : proj f univ v = f v := by simp [proj,sum_filter]
  have flat : Flat f univ := by
    intro U _ lt B sub
    rw [card_univ,n] at lt
    exact same U (by omega) B sub
  induction w using Finset.induction_on with
  | empty => simp [sign]
  | @insert i w no ih =>
    have l := flip flat (mem_univ i) (subset_univ w) no
    rw [e,e,ih] at l
    rw [l,sign,sign,card_insert_of_notMem no,pow_succ]
    ring

omit [DecidableEq I] in
theorem size8 (n : Fintype.card I = 3) : Fintype.card (Finset I) = 8 := by
  rw [Fintype.card_finset,n]; rfl

theorem identified (n : Fintype.card I = 3)
    (same : ∀ T : Finset I, T.card ≤ 2 → ∀ A ⊆ T, proj f T A = proj g T A) :
    visible f = visible g := by
  have t : Silent (fun w => f w - g w) 2 := by
    intro T ht A ha
    simpa only [proj,sum_sub_distrib,sub_eq_zero] using same T ht A ha
  have l (w : Finset I) : f w - g w = sign w*(f ∅ - g ∅) := silent_shape n t w
  have q : moment f - moment g = 8*(f ∅ - g ∅) := by
    unfold moment
    rw [← sum_sub_distrib]
    have u (w : Finset I) : sign w*f w - sign w*g w = f ∅-g ∅ := by
      rw [← mul_sub,l,← mul_assoc,sign2,one_mul]
    simp_rw [u]
    rw [sum_const,card_univ,size8 n,nsmul_eq_mul]; norm_num
  funext w
  unfold visible
  linarith only [l w,congrArg (sign w * ·) q]

omit [DecidableEq I] in
theorem remove_parity (n : Fintype.card I = 3) (f : Finset I → ℝ) :
    normSq (visible f) = normSq f - (moment f)^2/8 := by
  have eq (w : Finset I) : visible f w ^ 2 = f w^2 - (moment f/4)*(sign w*f w)
      + (moment f)^2/64 := by
    unfold visible
    linarith only [congrArg (· * moment f ^ 2) (sign2 w)]
  unfold normSq
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,size8 n,nsmul_eq_mul]
  change _ - moment f/4*moment f + _ = _
  push_cast
  ring

omit [DecidableEq I] in
theorem concentration (supp : ∀ w ∉ S, f w = 0) :
    (moment f)^2 ≤ S.card*normSq f := by
  have e : moment f = ∑ w ∈ S, sign w*f w := by
    symm
    exact sum_subset (subset_univ _) (fun w _ out => by rw [supp w out,mul_zero])
  have k : ∑ w ∈ S, sign w^2 = (S.card:ℝ) := by
    simp only [sq,sign2,sum_const,nsmul_eq_mul,mul_one]
  rw [e]
  apply (sum_mul_sq_le_sq_mul_sq S sign f).trans
  rw [k]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)) (by positivity)

omit [DecidableEq I] in
theorem projection_bounds (n : Fintype.card I = 3) (supp : ∀ w ∉ S, f w = 0) :
    (1-(S.card:ℝ)/8)*normSq f ≤ normSq (visible f) ∧ normSq (visible f) ≤ normSq f := by
  rw [remove_parity n]
  constructor <;> linarith [concentration supp,sq_nonneg (moment f)]

omit [DecidableEq I] in
theorem factor_two (n : Fintype.card I = 3) (supp : ∀ w ∉ S, f w = 0) (c : S.card ≤ 6) :
    normSq f ≤ 4*normSq (visible f) := by
  have s : (S.card:ℝ) ≤ 6 := by exact_mod_cast c
  have l : 0 ≤ normSq f := sum_nonneg fun _ _ => sq_nonneg _
  linarith [(projection_bounds n supp).1,mul_le_mul_of_nonneg_right s l]

namespace Symmetry
open _root_.DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Balanced

def oddContrast (t : ℝ) (X : Herm) :=
  (∑ i, even t 0 X i) - ∑ i, odd t 0 X i

def pairEnergy (t : ℝ) (X : Herm) := energy t X - oddContrast t X ^ 2/8

theorem pair_identity (t : ℝ) (X : Herm) :
    pairEnergy t X = (X.a+X.b)^2/8 + (3/4-6*t^2+12*t^4)*X.b^2 +
      2*t^2*(X.u^2+X.v^2) := by
  rw [pairEnergy,formula]
  norm_num [oddContrast,even,odd,phase,Fin.sum_univ_succ]
  ring

theorem lower {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) (X : Herm) :
    t^2*norm2 X ≤ pairEnergy t X := by
  have e : t^2 ≤ 1/16 := by nlinarith
  rw [pair_identity,norm2]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg X.a),
    mul_le_mul_of_nonneg_right e (sq_nonneg X.b),sq_nonneg (X.a+2*X.b),
    sq_nonneg (t^2*X.b),sq_nonneg X.b]

/-- Every parameter in the five-row family has the same minimum squared
singular value before and after orthogonally removing parity. -/
theorem exact_recovery {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    IsLeast {r : ℝ | ∃ X : Herm, 0 < norm2 X ∧ energy t X = r*norm2 X} (t^2) ∧
    IsLeast {r : ℝ | ∃ X : Herm, 0 < norm2 X ∧ pairEnergy t X = r*norm2 X} (t^2) := by
  refine ⟨exact_floor ht hu,?_,?_⟩
  · refine ⟨⟨0,0,1,0⟩,by norm_num [norm2],?_⟩
    rw [pair_identity]; norm_num [norm2]; ring
  rintro r ⟨X,p,q⟩
  exact le_of_mul_le_mul_right ((lower ht.le hu X).trans_eq q) p

end Symmetry
end SelfTest
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
