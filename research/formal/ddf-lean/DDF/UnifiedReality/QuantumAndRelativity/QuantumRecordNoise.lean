import DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
import DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
import Lean.Util.CollectAxioms

/-!
# Disagreement and calibration in two binary records

In ordinary runs read both bits. In calibration runs first read a sharp
reference bit with a Lüders instrument, then send the residual state
through the same device. Compare each indication with that saved reference.
The source state is the same in both protocols. Calibration can disturb it.

The sum of the two error rates is in [0,2]. We retain the quadratic term
by completing a square before summing over outcomes. No individual pointer
is assumed accurate, unbiased or nondisturbing.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise

open DDF.Physics.QuantumCore
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
open Matrix Finset
open scoped Matrix ComplexOrder

noncomputable section

variable {S R W : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]

omit [DecidableEq S] in
theorem square_bound (ρ : Density S) (X Y : Matrix R S ℂ) (t : ℝ) :
    2*t * (ρ.expect (Xᴴ * X) - ρ.expect (Yᴴ * Y)) ≤
    ρ.expect ((X+Y)ᴴ * (X+Y)) + t^2 *
      (2 * (ρ.expect (Xᴴ * X) + ρ.expect (Yᴴ * Y)) - ρ.expect ((X+Y)ᴴ * (X+Y))) := by
  have pos := ρ.expect_nonneg
    (posSemidef_conjTranspose_mul_self ((X + Y) - t • (X - Y)))
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, star_trivial,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Density.expect_sub, Density.expect_add, Density.expect_smul] at pos ⊢
  linarith

variable (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
  (f g : W → Bool)

def reference (w : W) (b : Bool) :=
  ((Device.measure P).follow (fun _ => M)).prob ρ (b,w)

def weight (w : W) := reference M ρ P w false + reference M ρ P w true

theorem weight_total : ∑ w, weight M ρ P w = 1 := by
  have h := ((Device.measure P).follow (fun _ => M)).total ρ
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm] at h
  simpa only [weight, reference, Finset.sum_add_distrib] using h

theorem split_amplitude (w : W) (b : Bool) :
    M.K w * P.proj b + M.K w * P.proj (!b) = M.K w := by
  have h := P.complete
  rw [Fintype.sum_bool] at h
  rw [← Matrix.mul_add]
  cases b
  · rw [Bool.not_false, add_comm, h, Matrix.mul_one]
  · rw [Bool.not_true, h, Matrix.mul_one]

theorem branch_bound (w : W) (t : ℝ) :
    2*t * (weight M ρ P w - (reference M ρ P w (!(f w)) + reference M ρ P w (!(g w)))) ≤
    (M.prob ρ w - (if f w = g w then 0 else M.prob ρ w)) +
      t^2 * (2 * weight M ρ P w - M.prob ρ w) := by
  let X := M.K w * P.proj (f w)
  let Y := M.K w * P.proj (!(f w))
  have join : X + Y = M.K w := split_amplitude M P w (f w)
  have both : weight M ρ P w = ρ.expect (Xᴴ * X) + ρ.expect (Yᴴ * Y) := by
    change _ = reference M ρ P w (f w) + reference M ρ P w (!(f w))
    cases f w <;> simp [weight, add_comm]
  by_cases e : f w = g w
  · rw [ite_eq_left e, ← e, both, sub_zero]
    have bound := square_bound ρ X Y t
    rw [join] at bound
    change 2*t * (_ - (ρ.expect (Yᴴ * Y) + ρ.expect (Yᴴ * Y))) ≤ _
    rw [show ρ.expect (Xᴴ * X) + ρ.expect (Yᴴ * Y) -
      (ρ.expect (Yᴴ * Y) + ρ.expect (Yᴴ * Y)) = ρ.expect (Xᴴ * X) - ρ.expect (Yᴴ * Y) by ring]
    exact bound
  · have both' : reference M ρ P w (!(f w)) + reference M ρ P w (!(g w)) = weight M ρ P w := by
      cases a : f w <;> cases b : g w <;> simp_all [weight, add_comm]
    rw [ite_eq_right e, both', sub_self, sub_self, mul_zero, zero_add, both]
    have bound := Device.sum_amplitude_bound ρ X Y
    rw [join] at bound
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr bound)

/-- The whole tradeoff, including systematic inversion of both pointers.
Completeness gives a unit total in both protocols. -/
theorem quadratic_bound :
    M.disagreement ρ f g + (1 - (M.errorRate ρ P f + M.errorRate ρ P g))^2 ≤ 1 := by
  let t := 1 - (M.errorRate ρ P f + M.errorRate ρ P g)
  have agg := Finset.sum_le_sum (s := univ) (fun w _ => branch_bound M ρ P f g w t)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, weight_total,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, weight_total, M.total] at agg
  change 2*t*t ≤ 1 - M.disagreement ρ f g + t^2 * (2*1 - 1) at agg
  change M.disagreement ρ f g + t^2 ≤ 1
  linarith

/-- The extra measurement changes no branch probabilities if it leaves
the input invariant. This is a sufficient condition for the linear bound. -/
theorem reference_unchanged (fixed : pinch P ρ.matrix = ρ.matrix) (w : W) :
    weight M ρ P w = M.prob ρ w := by
  have h : weight M ρ P w =
      (Matrix.trace (pinch P ρ.matrix * M.effect w)).re := by
    rw [pinch, Matrix.sum_mul, trace_sum, Complex.re_sum, Fintype.sum_bool, add_comm]
    have term (b : Bool) : reference M ρ P w b =
        ((P.proj b * ρ.matrix * P.proj b * M.effect w).trace).re := by
      simp only [reference, Device.prob, Device.follow, Device.measure, Device.effect,
        Density.expect, conjTranspose_mul, (P.hermitian b).eq, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    exact congrArg₂ (· + ·) (term false) (term true)
  rw [h, fixed]
  rfl

/-- A violation certifies coherence relative to P, conditional on the
two protocols really using the same state and downstream instrument. -/
theorem incoherent_bound (fixed : pinch P ρ.matrix = ρ.matrix) :
    M.disagreement ρ f g ≤ M.errorRate ρ P f + M.errorRate ρ P g := by
  unfold Device.disagreement Device.errorRate
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  split
  · exact add_nonneg (Device.nonneg _ _ _) (Device.nonneg _ _ _)
  · rename_i e
    rw [← reference_unchanged M ρ P fixed w]
    change weight M ρ P w ≤ reference M ρ P w (!(f w)) + reference M ρ P w (!(g w))
    cases a : f w <;> cases b : g w <;> simp_all [weight, add_comm]


namespace Tight

open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords (plus_entry)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)

/-- A three-port isometry. The two ordinary ports give equal indications.
The extra port gives opposite indications. The control e changes the
amplitudes, with normalization proved below for the full interval. -/
def row (e : ℝ) : Option Bool → Bool → ℝ
  | none, _ => Real.sqrt (e * (1-e/2))
  | some a, b => if a = b then 1-e/2 else -e/2

def first : Option Bool → Bool := fun w => w.getD false
def second : Option Bool → Bool := fun w => w.getD true

variable {e : ℝ}

theorem sq (he : e ∈ Set.Icc (0:ℝ) 2) :
    Real.sqrt (e * (1-e/2)) ^ 2 = e * (1-e/2) :=
  Real.sq_sqrt (mul_nonneg he.1 (by linarith [he.2]))

def pulse (e : ℝ) (w : Option Bool) : Matrix Unit Bool ℂ := fun _ b => row e w b

theorem pulse_apply (w : Option Bool) (i : Unit) (b : Bool) :
    pulse e w i b = (row e w b : ℂ) := rfl

def detector (he : e ∈ Set.Icc (0:ℝ) 2) : Device Bool Unit (Option Bool) where
  K := pulse e
  complete := by
    have k : (Real.sqrt (e * (1-e/2)) : ℂ) ^ 2 = (e : ℂ) * (1-e/2) := by
      exact_mod_cast sq he
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.sum_apply, Fintype.sum_option, Matrix.mul_apply,
        pulse_apply, row] <;> linear_combination k

/-- A single real row acting on DDF's normalized plus state. -/
theorem real_row_prob {L : Type*} [Fintype L] (N : Device Bool Unit L) (w : L)
    (x : Bool → ℝ) (hx : ∀ a, N.K w () a = (x a : ℂ)) :
    N.prob (qubitState false) w = (x false + x true)^2 / 2 := by
  have k : ((qubitState false).matrix * N.effect w).trace =
      (((x false + x true)^2 / 2 : ℝ) : ℂ) := by
    simp [Device.effect, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      plus_entry, hx]
    ring
  rw [Device.prob, Density.expect, k, Complex.ofReal_re]

theorem reference_prob (he : e ∈ Set.Icc (0:ℝ) 2) (w : Option Bool) (b : Bool) :
    reference (detector he) (qubitState false) Z w b = (row e w b)^2 / 2 := by
  let N := (Device.measure Z).follow (fun _ => detector he)
  have h (a : Bool) : N.K (b,w) () a = ((if b = a then row e w b else 0 : ℝ) : ℂ) := by
    cases a <;> cases b <;> simp [N, Device.follow, Device.measure, detector, pulse_apply, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
  change N.prob _ _ = _
  rw [real_row_prob N (b,w) (fun a => if b = a then row e w b else 0) h]
  cases b <;> simp

theorem observed_error (he : e ∈ Set.Icc (0:ℝ) 2) :
    (detector he).errorRate (qubitState false) Z first +
    (detector he).errorRate (qubitState false) Z second = e := by
  change (∑ w, reference (detector he) (qubitState false) Z w (!(first w))) +
    (∑ w, reference (detector he) (qubitState false) Z w (!(second w))) = _
  simp only [reference_prob, Fintype.sum_option, Fintype.sum_bool]
  simp [first, second, row, sq he]
  ring

theorem observed_disagreement (he : e ∈ Set.Icc (0:ℝ) 2) :
    (detector he).disagreement (qubitState false) first second = 1 - (1-e)^2 := by
  simp [Device.disagreement, Fintype.sum_option, first, second]
  rw [real_row_prob (detector he) none (row e none) (fun _ => rfl)]
  simp only [row]
  linear_combination 2 * sq he

/-- Every point of the upper curve is attained by finite amplitudes. -/
theorem attainable (he : e ∈ Set.Icc (0:ℝ) 2) :
    ∃ N : Device Bool Unit (Option Bool),
      N.errorRate (qubitState false) Z first + N.errorRate (qubitState false) Z second = e ∧
      N.disagreement (qubitState false) first second = 1 - (1-e)^2 :=
  ⟨detector he, observed_error he, observed_disagreement he⟩

end Tight

end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
