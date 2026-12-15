module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelBoundary

/-!
# A four-bit certificate for three-level inputs

Every invisible scalar response is a linear combination of the five high
Walsh characters. The integer tables certify a nonnegative pair statistic
for each coordinate and interpolation from five words in each group.
The quantitative bound takes the orthogonal-complement inequalities as input.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset
noncomputable section
namespace FourBit

abbrev Word := Fin 16
abbrev Axis := Fin 3
abbrev Feature := Fin 5

def parity (w : Word) (i : Feature) : ℤ :=
  let bitSign (j : ℕ) := (1 : ℤ) - 2 * ((w.val / (2^j)) % 2 : ℕ)
  bitSign 0 * bitSign 1 * bitSign 2 * bitSign 3 *
    (if i.val = 0 then 1 else bitSign (i.val-1))

def weight : Axis → Word → ℤ :=
  ![![0,0,0,1,0,1,1,3,0,1,1,3,1,3,3,6],
    ![5,1,2,0,1,0,0,1,3,0,1,0,1,1,1,3],
    ![3,3,1,1,2,1,1,0,1,2,0,1,0,0,0,0]]

def sample : Axis → Feature → Word :=
  ![![0,1,2,4,8], ![3,5,6,9,11], ![7,10,12,13,14]]

/-- Interpolate a high-frequency response from the chosen samples. -/
def coeff : Axis → Word → Feature → ℤ :=
  ![![![1,0,0,0,0],
      ![0,1,0,0,0],
      ![0,0,1,0,0],
      ![-1,-1,-1,0,0],
      ![0,0,0,1,0],
      ![-1,-1,0,-1,0],
      ![-1,0,-1,-1,0],
      ![2,1,1,1,0],
      ![0,0,0,0,1],
      ![-1,-1,0,0,-1],
      ![-1,0,-1,0,-1],
      ![2,1,1,0,1],
      ![-1,0,0,-1,-1],
      ![2,1,0,1,1],
      ![2,0,1,1,1],
      ![-3,-1,-1,-1,-1]],
    ![![1,-1,1,2,2],
      ![-1,0,0,-1,-1],
      ![-1,1,-1,-1,-1],
      ![1,0,0,0,0],
      ![0,0,-1,-1,-1],
      ![0,1,0,0,0],
      ![0,0,1,0,0],
      ![0,-1,0,1,1],
      ![0,1,-1,-2,-1],
      ![0,0,0,1,0],
      ![0,-1,1,1,0],
      ![0,0,0,0,1],
      ![-1,0,1,1,0],
      ![1,-1,0,0,1],
      ![1,0,-1,0,1],
      ![-1,1,0,-1,-2]],
    ![![-1,1,2,1,2],
      ![1,-1,-1,0,-2],
      ![1,-1,-1,-1,-1],
      ![-1,1,0,0,1],
      ![1,0,-2,-1,-1],
      ![-1,0,1,0,1],
      ![-1,0,1,1,0],
      ![1,0,0,0,0],
      ![0,-1,-1,0,-1],
      ![0,1,0,-1,1],
      ![0,1,0,0,0],
      ![0,-1,1,1,0],
      ![0,0,1,0,0],
      ![0,0,0,1,0],
      ![0,0,0,0,1],
      ![0,0,-1,-1,-1]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem cancellation : ∀ g : Axis, ∀ i : Feature,
    ∑ w, weight g w * parity w i = 0 := by decide +kernel

theorem costs : ∀ g : Axis, (∑ w, weight g w) ≤ 24 ∧
    (∀ w, 0 ≤ weight g w) ∧
    ∀ (j : Axis), j ≠ g → ∀ k, 1 ≤ weight g (sample j k) := by decide +kernel

theorem interpolation : ∀ g : Axis, ∀ w : Word,
    (∑ k, |coeff g w k|) ≤ 7 ∧
    ∀ i, (∑ k, coeff g w k * parity (sample g k) i) = parity w i := by decide +kernel

def mode (x : Feature → ℝ) (w : Word) := ∑ i, (parity w i : ℝ)*x i

theorem balance (g : Axis) (x : Feature → ℝ) :
    ∑ w, (weight g w : ℝ)*mode x w = 0 := by
  simp only [mode,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,← Int.cast_mul,← Int.cast_sum,cancellation,Int.cast_zero,zero_mul,sum_const_zero]

/-- A one-sided lower bound off a group gives an upper bound there. -/
theorem diagonal (g : Axis) (x : Feature → ℝ) (h : ℝ) (hn : 0 ≤ h)
    (lower : ∀ w, 1 ≤ weight g w → 0 ≤ mode x w + h)
    (w : Word) (hw : 1 ≤ weight g w) : mode x w + h ≤ 24*h := by
  have nn (u : Word) (_ : u ∈ univ) : 0 ≤ (weight g u : ℝ)*(mode x u + h) := by
    have a := (costs g).2.1 u
    by_cases b : weight g u = 0
    · simp [b]
    exact mul_nonneg (by exact_mod_cast a) (lower u (by omega))
  have z := single_le_sum nn (mem_univ w)
  simp only [mul_add,sum_add_distrib,balance,zero_add,← sum_mul,← Int.cast_sum] at z
  rw [← mul_add] at z
  exact (le_mul_of_one_le_left (lower w hw) (by exact_mod_cast hw :
    (1:ℝ) ≤ weight g w)).trans (z.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (costs g).1 : ((∑ w, weight g w : ℤ) : ℝ) ≤ 24) hn))

theorem interpolate (g : Axis) (x : Feature → ℝ) (w : Word) :
    (∑ k, (coeff g w k : ℝ) * mode x (sample g k)) = mode x w := by
  simp only [mode,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,← Int.cast_mul,← Int.cast_sum,(interpolation g w).2]

theorem extend_bound (g : Axis) (x : Feature → ℝ) (h : ℝ) (hn : 0 ≤ h)
    (samples : ∀ k, |mode x (sample g k)| ≤ 24*h) (w : Word) : |mode x w| ≤ 168*h := by
  rw [← interpolate g x w]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,← Int.cast_abs]
  calc
    _ ≤ ∑ k, ((|coeff g w k| : ℤ) : ℝ)*(24*h) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (samples k) (by positivity)
    _ = ((∑ k, |coeff g w k| : ℤ) : ℝ)*(24*h) := by rw [← sum_mul,Int.cast_sum]
    _ ≤ 7*(24*h) := mul_le_mul_of_nonneg_right (by exact_mod_cast (interpolation g w).1)
      (by positivity)
    _ = _ := by ring

/-- A real part of either phase of an off-diagonal entry satisfies
the same scalar bound, using the squared two-by-two minor condition. -/
theorem entries (i j g : Axis) (ig : i ≠ g) (jg : j ≠ g)
    (x y z : Feature → ℝ) (h : ℝ) (hn : 0 ≤ h)
    (px : ∀ w, 1 ≤ weight i w → 0 ≤ mode x w + h)
    (py : ∀ w, 1 ≤ weight j w → 0 ≤ mode y w + h)
    (minor : ∀ w, 1 ≤ weight i w → 1 ≤ weight j w →
      (mode z w)^2 ≤ (mode x w + h)*(mode y w + h))
    (w : Word) : |mode z w| ≤ 168*h := by
  apply extend_bound g z h hn _ w
  intro k
  have a := (costs i).2.2 g (Ne.symm ig) k
  have b := (costs j).2.2 g (Ne.symm jg) k
  have s := (minor _ a b).trans (mul_le_mul (diagonal i x h hn px _ a)
    (diagonal j y h hn py _ b) (py _ b) (by positivity))
  rw [← sq] at s
  exact (sq_le_sq.mp s).trans (abs_of_nonneg (by positivity : 0 ≤ 24*h)).le

theorem diag_entries (i g : Axis) (ig : i ≠ g) (x : Feature → ℝ) (h : ℝ)
    (hn : 0 ≤ h) (px : ∀ w, 1 ≤ weight i w → 0 ≤ mode x w + h)
    (w : Word) : |mode x w| ≤ 168*h := by
  apply extend_bound g x h hn _ w
  intro k
  have a := (costs i).2.2 g (Ne.symm ig) k
  rw [abs_le]
  constructor <;> linarith [px _ a,diagonal i x h hn px _ a]

theorem stability {T δ ε : ℝ} (e : 1008*ε < 1)
    (control : T ≤ 2*δ + 3*(168*(2*δ+2*ε*T))) :
    T ≤ 1010*δ/(1-1008*ε) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-1008*ε)]
  linarith
end FourBit
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
