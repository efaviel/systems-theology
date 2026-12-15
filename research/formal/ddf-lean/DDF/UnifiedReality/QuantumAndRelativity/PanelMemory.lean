module
public import Mathlib.Tactic.LinearCombination
public import DDF.UnifiedReality.QuantumAndRelativity.PanelProjection

/-!
# A shot lower bound against purified strategies with memory

The two dilations differ by a hidden flag on the null side. Their cross
operator is scalar on the qubit and on every memory extension. The trial
interface retains only the inner products preserved by the intervening
controls. At zero false alarms a two-pair statistic meets the bound.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical

namespace Memory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {t : ℝ}

def r (t : ℝ) : ℝ := Real.sqrt (1-4*t^2)

theorem r2 (lo : 0 ≤ t) (hi : t ≤ 1/4) : r t ^ 2 = 1-4*t^2 :=
  Real.sq_sqrt (by nlinarith)

def phase (i : Fin 4) : ℂ :=
  if i = 0 then 1 else if i = 1 then -1 else if i = 2 then Complex.I else -Complex.I

def arm (t : ℝ) (x : E × E) (i : Fin 4) :=
  (2⁻¹:ℂ) • x.1 + ((t:ℂ)*phase i) • x.2

def pair (x y : E × E) : ℂ := ⟪x.1,y.1⟫_ℂ + ⟪x.2,y.2⟫_ℂ

def arms (t s : ℝ) (x y : E × E) : ℂ := ∑ i, ⟪arm t x i,arm s y i⟫_ℂ

def last (t : ℝ) (x : E × E) := (r t : ℂ) • x.2


theorem product (t s : ℝ) (x y : E × E) :
    arms t s x y = ⟪x.1,y.1⟫_ℂ + 4*t*s*⟪x.2,y.2⟫_ℂ := by
  simp only [arms,arm,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  norm_num [Fin.sum_univ_succ,phase,map_ofNat]
  ring_nf
  norm_num [Complex.I_sq]
  ring

theorem residual (t s : ℝ) (x y : E × E) :
    ⟪last t x,last s y⟫_ℂ = (r t:ℂ)*r s*⟪x.2,y.2⟫_ℂ := by
  unfold last
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

theorem isometry (lo : 0 ≤ t) (hi : t ≤ 1/4) (x y : E × E) :
    arms t t x y + ⟪last t x,last t y⟫_ℂ = pair x y := by
  have e : (r t:ℂ)^2 = 1-4*(t:ℂ)^2 := by exact_mod_cast r2 lo hi
  rw [product,residual,pair]
  linear_combination ⟪x.2,y.2⟫_ℂ * e

/-- The extra components are hidden by the detector. They change the
purification of the null channel while leaving every reported outcome intact. -/
def flag (t : ℝ) (x : E × E) (i : Fin 4) : E × E :=
  ((r t:ℂ) • arm 0 x i, ((2*t:ℝ):ℂ) • arm 0 x i)

theorem flag_norm (lo : 0 ≤ t) (hi : t ≤ 1/4) (x y : E × E) (i : Fin 4) :
    pair (flag t x i) (flag t y i) = ⟪arm 0 x i,arm 0 y i⟫_ℂ := by
  have e : (r t:ℂ)^2 = 1-4*(t:ℂ)^2 := by exact_mod_cast r2 lo hi
  simp only [pair,flag,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  push_cast
  linear_combination ⟪arm 0 x i,arm 0 y i⟫_ℂ * e

def cross (t : ℝ) (x y : E × E) : ℂ :=
  (∑ i, pair (flag t x i) (arm t y i,0)) + ⟪last 0 x,last t y⟫_ℂ

theorem overlap_step (t : ℝ) (x y : E × E) : cross t x y = (r t:ℂ) * pair x y := by
  have e (i) : pair (flag t x i) (arm t y i,0) =
      (r t:ℂ)*⟪arm 0 x i,arm t y i⟫_ℂ := by
    simp only [pair,flag,inner_zero_right,add_zero,inner_smul_left,Complex.conj_ofReal]
  have z : r 0 = 1 := by norm_num [r]
  unfold cross
  simp_rw [e]
  rw [← mul_sum,residual,z,← arms,product,pair]
  push_cast
  ring

/-- Purify the experimenter's controls, including the final binary decision.
Each control preserves the previous inner product. A uniform memory space
suffices by padding all intermediate spaces to the largest size. -/
structure Trial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (t : ℝ) (n : ℕ) where
  null : ℕ → E × E
  alt : ℕ → E × E
  start : pair (null 0) (alt 0) = 1
  control : ∀ j < n, pair (null (j+1)) (alt (j+1)) = cross t (null j) (alt j)
  unit₀ : ‖(null n).1‖^2 + ‖(null n).2‖^2 = 1
  unit₁ : ‖(alt n).1‖^2 + ‖(alt n).2‖^2 = 1

variable {n : ℕ}

theorem multistep (a : Trial E t n) (j : ℕ) (p : j ≤ n) :
    pair (a.null j) (a.alt j) = (r t:ℂ)^j := by
  induction j with
  | zero => rw [pow_zero,a.start]
  | succ j ih =>
    rw [a.control j p,overlap_step,ih (by omega),pow_succ']

/-- The second final branch reports the alternative. -/
def falseAlarm (a : Trial E t n) := ‖(a.null n).2‖^2
def miss (a : Trial E t n) := ‖(a.alt n).1‖^2

theorem overlap_bound (lo : 0 ≤ t) (hi : t ≤ 1/4) (a : Trial E t n) :
    (1-4*t^2)^n ≤ (‖(a.null n).1‖ * ‖(a.alt n).1‖ +
        ‖(a.null n).2‖ * ‖(a.alt n).2‖)^2 := by
  have z : ‖pair (a.null n) (a.alt n)‖^2 = (1-4*t^2)^n := by
    rw [multistep a n le_rfl,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ r t from Real.sqrt_nonneg _),← pow_mul,mul_comm,
      pow_mul,r2 lo hi]
  rw [← z]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_add_le ..).trans (add_le_add (norm_inner_le_norm ..) (norm_inner_le_norm ..))

theorem zero_alarm (lo : 0 ≤ t) (hi : t ≤ 1/4) (a : Trial E t n)
    (perfect : falseAlarm a = 0) :
    (1-4*t^2)^n ≤ miss a := by
  have h := a.unit₀
  unfold falseAlarm at perfect
  rw [perfect,add_zero] at h
  have z := overlap_bound lo hi a
  rw [sq_eq_zero_iff.mp perfect,zero_mul,add_zero,mul_pow,h,one_mul] at z
  exact z

theorem two_sided (lo : 0 ≤ t) (hi : t ≤ 1/4) (a : Trial E t n)
    {α : ℝ} (p : α ≤ 1/2) (fp : falseAlarm a ≤ α) (fn₁ : miss a ≤ α) :
    (1-4*t^2)^n ≤ 4*α*(1-α) := by
  have z := overlap_bound lo hi a
  have u := a.unit₀
  have v := a.unit₁
  unfold falseAlarm at fp
  unfold miss at fn₁
  generalize ‖(a.null n).1‖ = x at u z
  generalize ‖(a.null n).2‖ = y at u z fp
  generalize ‖(a.alt n).1‖ = w at v z fn₁
  generalize ‖(a.alt n).2‖ = b at v z
  have d : (1-2*α)^2 ≤ (x^2-w^2)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have e : (x*w+y*b)^2 + (x^2-w^2)^2 + (x*y-w*b)^2 = 1 := by
    linear_combination (x^2+b^2)*u + (w^2+1-x^2)*v
  linarith only [e,z,d,sq_nonneg (x*y-w*b)]

theorem query_cost (lo : 0 ≤ t) (hi : t ≤ 1/4) (a : Trial E t n)
    {α : ℝ} (p : α ≤ 1/2) (fp : falseAlarm a ≤ α) (fn₁ : miss a ≤ α) :
    (1-2*α)^2 ≤ 4*n*t^2 := by
  have l := one_add_mul_le_pow (show -2 ≤ -(4*t^2) by nlinarith) n
  rw [← sub_eq_add_neg] at l
  linarith only [l,two_sided lo hi a p fp fn₁]

open _root_.DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Balanced
/-- Both retained pairs must be 11. The rule can be evaluated from the
two histograms by requiring both 11 counts to equal the shot count. -/
def stay (b : Bool) : Finset (Fin 4) :=
  select b 0 1 true true ∩ select b 1 2 true true

theorem stay_cells : stay false = ∅ ∧ stay true = {3} := by decide

def quiet (t : ℝ) := total t 0 ⟨0,1,0,0⟩ (stay false) (stay true)

theorem quiet_formula (t : ℝ) : quiet t = 1-4*t^2 := by
  rw [quiet,stay_cells.1,stay_cells.2]
  norm_num [total,odd]

/-- The all-quiet event on independent copies is optimal at zero false
alarms, even compared with a purified experiment with memory. -/
theorem optimal (lo : 0 ≤ t) (hi : t ≤ 1/4) (n : ℕ) :
    (∏ _ : Fin n, quiet 0) = 1 ∧
    (∏ _ : Fin n, quiet t) = (1-4*t^2)^n ∧
    ∀ (a : Trial E t n), falseAlarm a = 0 → (∏ _ : Fin n, quiet t) ≤ miss a := by
  simp only [prod_const,card_univ,Fintype.card_fin,quiet_formula]
  exact ⟨by norm_num,trivial,zero_alarm lo hi⟩

theorem example_cutoff :
    quiet (1/10)^74 < 1/20 ∧ 1/20 < quiet (1/10)^73 := by
  rw [quiet_formula]
  norm_num
end Memory
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
