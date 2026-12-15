module
public import Mathlib.Tactic.LinearCombination
public import DDF.UnifiedReality.QuantumAndRelativity.PanelObservable

/-!
# Recovery of the Gram matrix

Qubit effects with determinant zero and common proper panels have the
same trace vector and Gram matrix. In arbitrary dimension the second
proof directly computes both from a representative modulo parity and
the equality of squared trace and Hilbert-Schmidt norm squared.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical

namespace Reflection

/-- Coefficients of a I + x X + y Y + z Z in the Pauli basis. -/
structure P where
  a : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def dot (u v : P) := u.a*v.a+u.x*v.x+u.y*v.y+u.z*v.z
def det (u : P) := u.a^2-u.x^2-u.y^2-u.z^2
def shift (u : P) (s : ℝ) (h : P) : P :=
  ⟨u.a+s*h.a,u.x+s*h.x,u.y+s*h.y,u.z+s*h.z⟩
def minus (u v : P) : P := ⟨u.a-v.a,u.x-v.x,u.y-v.y,u.z-v.z⟩

theorem affine (u v h : P) (s : ℝ) :
    dot (shift u s h) v = dot u v + s*dot h v := by
  simp only [dot,shift]
  ring

theorem constraint {u h : P} {s : ℝ} (sq : s*s = 1)
    (a : det u = 0) (b : det (shift u s h) = 0) :
    4*h.a*u.a - 2*dot u h + s*det h = 0 := by
  have e : s*(4*h.a*u.a - 2*dot u h + s*det h) = 0 := by
    unfold det at a b
    simp only [shift] at b
    unfold dot det
    linarith only [a,b]
  exact (mul_eq_zero.mp e).resolve_left (by intro k; simp [k] at sq)

open Conditioning SelfTest Trade

variable {I : Type} [DecidableEq I] [Fintype I]
variable {M N : Finset I → P}

def unit (M : Finset I → P) :=
  ∀ h, ∑ w, dot (M w) h = h.a

def Same (M N : Finset I → P) :=
  ∀ h, ∀ T : Finset I, T.card < Fintype.card I → ∀ A ⊆ T,
    proj (fun w => dot (M w) h) T A = proj (fun w => dot (N w) h) T A

theorem motion (eq : Same M N) :
    ∃ h, ∀ w, N w = shift (M w) (sign w) h := by
  let H := minus (N ∅) (M ∅)
  have l (v : P) (w : Finset I) : dot (N w) v - dot (M w) v = sign w * dot H v := by
    let f (u : Finset I) := dot (N u) v - dot (M u) v
    have p : Flat f univ := by
      intro U _ lt B bs
      rw [card_univ] at lt
      unfold f proj
      rw [sum_sub_distrib,sub_eq_zero]
      exact (eq v U lt B bs).symm
    have e (a : Finset I) : proj f univ a = f a := by simp [proj,sum_filter]
    have g (a : Finset I) : f a = sign a*f ∅ := by
      induction a using Finset.induction_on with
      | empty => simp [sign]
      | @insert i a hi ih =>
        have k := Trade.flip p (mem_univ i) (subset_univ a) hi
        rw [e,e,ih] at k
        rw [k,sign,sign,card_insert_of_notMem hi,pow_succ]
        ring
    change f w = _
    rw [g w]
    unfold f H minus dot
    ring
  refine ⟨H,fun w => ?_⟩
  have e (v : P) : dot (N w) v = dot (shift (M w) (sign w) H) v := by
    rw [affine]
    linarith [l v w]
  have ext (a b : P) (z : ∀ v, dot a v = dot b v) : a = b := by
    have a₁ := z ⟨1,0,0,0⟩
    have a₂ := z ⟨0,1,0,0⟩
    have a₃ := z ⟨0,0,1,0⟩
    have a₄ := z ⟨0,0,0,1⟩
    cases a; cases b
    simp [dot] at a₁ a₂ a₃ a₄
    simp [a₁,a₂,a₃,a₄]
  exact ext _ _ e

/-- A common displacement between rank-one effects is traceless and
preserves their Gram matrix. This remains true for zero effects. -/
theorem gram [Nonempty I] (norm : unit M) (eq : Same M N)
    (m : ∀ w, det (M w) = 0) (n : ∀ w, det (N w) = 0) :
    (∀ w, (M w).a = (N w).a) ∧ ∀ v w, dot (M v) (M w) = dot (N v) (N w) := by
  obtain ⟨h,move⟩ := motion eq
  have c (w) : 4*h.a*(M w).a - 2*dot (M w) h + sign w*det h = 0 :=
    constraint (sign2 w) (m w) (by rw [← move]; exact n w)
  have a : ∑ w, (M w).a = 1 := by simpa [dot] using norm ⟨1,0,0,0⟩
  have b : ∑ w : Finset I, sign w = 0 := by
    have t := signs (univ : Finset I) univ_nonempty
    have pu : (univ : Finset I).powerset = univ := by ext w; simp
    rwa [pu] at t
  have z := sum_eq_zero (s:=univ) (fun w _ => c w)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,a,norm,b] at z
  have tr : h.a = 0 := by linarith
  constructor
  · intro w; rw [move]; simp [shift,tr]
  intro v w
  rw [move,move]
  have k := c v
  have l := c w
  simp only [dot,det,tr] at k l
  simp only [dot,shift,tr]
  linear_combination (sign w / 2)*k + (sign v / 2)*l

end Reflection

namespace Gram
open Conditioning SelfTest
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type}
  [Fintype I] (J : E) (M : Finset I → E)

def tr (x : E) : ℝ := ⟪x,J⟫_ℝ
def defect (x : E) := (tr J x)^2 - ⟪x,x⟫_ℝ

/-- The observable difference. A parity shift disappears exactly. -/
def delta (v w : Finset I) := sign v • M v - sign w • M w

omit [Fintype I] in
theorem independent (L : E) (v w : Finset I) :
    delta (fun u => M u - sign u • L) v w = delta M v w := by
  simp only [delta,smul_sub,smul_smul,sign2,one_smul]
  abel

def contrast (v w : Finset I) :=
  -sign v * sign w * defect J (delta M v w) / 2

def weight (v : Finset I) := (∑ w, contrast J M v w)/(tr J J - 1)

def estimate (v w : Finset I) := weight J M v * weight J M w - contrast J M v w

omit [Fintype I] in
theorem polar (v w : Finset I) :
    contrast J M v w = tr J (M v)*tr J (M w) - ⟪M v,M w⟫_ℝ -
      sign v*sign w*(defect J (M v)+defect J (M w))/2 := by
  simp only [contrast,defect,delta,tr,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (M w) (M v)]
  rcases sign_cases v with a|a <;> rcases sign_cases w with b|b <;>
    rw [a,b] <;> ring

theorem weight_error [Nonempty I] (normal : ∑ w, M w = J) (d : 1 < tr J J) (v : Finset I) :
    weight J M v = tr J (M v) - sign v * (∑ w, sign w * defect J (M w))/(2*(tr J J-1)) := by
  classical
  have b : ∑ w : Finset I, sign w = 0 := by
    have t := signs (univ : Finset I) univ_nonempty
    have pu : (univ : Finset I).powerset = univ := by ext w; simp
    rwa [pu] at t
  have a : ∑ w, tr J (M w) = tr J J := by
    simp only [tr,← sum_inner,normal]
  have u : ∑ w, ⟪M v,M w⟫_ℝ = tr J (M v) := by rw [← inner_sum,normal]; rfl
  have k (w) : sign v*sign w*(defect J (M v)+defect J (M w))/2 =
      (sign v*defect J (M v)/2)*sign w + (sign v/2)*(sign w*defect J (M w)) := by ring
  unfold weight
  simp_rw [polar,k]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,a,b,u]
  have h : tr J J - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem reconstruct [Nonempty I] (normal : ∑ w, M w = J) (d : 1 < tr J J)
    (pure : ∀ w, defect J (M w) = 0) (v w : Finset I) :
    weight J M v = tr J (M v) ∧ estimate J M v w = ⟪M v,M w⟫_ℝ := by
  have e (u) : weight J M u = tr J (M u) := by
    rw [weight_error J M normal d]
    simp [pure]
  refine ⟨e _,?_⟩
  rw [estimate,e,e,polar,pure,pure]
  ring

end Gram
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
