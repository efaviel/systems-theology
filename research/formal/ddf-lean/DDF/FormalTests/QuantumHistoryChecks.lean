import DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
import DDF.Meta.KernelHygieneAndVacuityAudit
import Lean.Util.CollectAxioms

/-!
# Regression tests for record consistency, disturbance and selection

All inputs are finite matrices and DDF's original normalized qubit state.
The numerical outputs are computed by theorems from the amplitudes.
-/

namespace DDF.FormalTests.QuantumHistoryChecks

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords (plus_entry)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas
open DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
open Matrix Finset
open scoped Matrix

noncomputable section

def repeated := (Device.measure Z).follow (fun _ => Device.measure Z)

theorem both_calibrated :
    repeated.Calibrated Prod.fst Z ∧ repeated.Calibrated Prod.snd Z := by
  refine ⟨(Device.measure_calibrated Z).retain (fun _ => Device.measure Z),
    Device.second_calibrated Z Z ?_⟩
  intro a b
  by_cases e : a = b
  · subst b
    exact Commute.refl _
  · exact (Z.orthogonal a b e).trans (Z.orthogonal b a (Ne.symm e)).symm

theorem repeated_law (a b : Bool) :
    repeated.prob (qubitState false) (a,b) = if a = b then 1/2 else 0 := by
  split
  · subst b
    have h := balanced_probability a
    simpa only [repeated, Device.prob, Device.effect, Device.follow, Device.measure,
      Z.idempotent] using h
  · rename_i ne
    apply (repeated.zero_iff _ _).mpr
    rw [both_calibrated.1.agreement both_calibrated.2 (w := (a,b)) ne, Matrix.zero_mul]

def sees (_ : Bool) (_ : Unit) : Prop := True
def answers (i : Bool) (_ : Unit) (w : Bool × Bool) := if i then w.2 else w.1

theorem repeated_accurate : Accurate repeated sees answers (fun _ => Z) := by
  intro i p _
  cases i
  · exact both_calibrated.1
  · exact both_calibrated.2

theorem reconstruction_without_selection :
    (∀ w, 0 < repeated.prob (qubitState false) w → ∃! x, Fits sees (report answers w) x) ∧
    ¬ (∃! x, ∃ w, 0 < repeated.prob (qubitState false) w ∧ Fits sees (report answers w) x) := by
  refine ⟨fun _ hw => one_reconstruction repeated_accurate (fun _ => ⟨false, trivial⟩) _ hw, ?_⟩
  intro unique
  have possible (b : Bool) :
      ∃ w, 0 < repeated.prob (qubitState false) w ∧ Fits sees (report answers w) (fun _ => b) := by
    obtain ⟨w, hw, left, right⟩ := two_shared_answers both_calibrated.1 both_calibrated.2 b
    refine ⟨w, hw, fun i _ _ => ?_⟩
    cases i
    · exact left.symm
    · exact right.symm
  exact Bool.false_ne_true (congrFun (unique.unique (possible false) (possible true)) ())

/-- Matching one preparation's histograms cannot certify calibration. -/
theorem fair_but_opposite :
    (∀ b, (Device.measure Z).prob (qubitState false) b =
      (Device.measure Z).prob (qubitState false) (!b)) ∧
    (Device.measure Z).disagreement (qubitState false) id Bool.not = 1 ∧
    ¬ (Device.measure Z).Calibrated Bool.not Z := by
  refine ⟨fun b => by rw [balanced_probability, balanced_probability], ?_, ?_⟩
  · simp [Device.disagreement, balanced_probability]
  · intro h
    have z := (Device.measure_calibrated Z).agreement h (w := false) (by decide)
    have bad := ((Device.measure Z).zero_iff (qubitState false) false).mpr (by
      rw [z, Matrix.zero_mul])
    rw [balanced_probability] at bad
    norm_num at bad

/-- The X projector is built from DDF's plus state. -/
def plus : Operator Bool := (qubitState false).matrix

theorem plus_idem : plus * plus = plus := by
  ext a b
  simp [plus, Matrix.mul_apply, plus_entry]

def X : ProjectiveMeasurement Bool Bool where
  proj b := if b then 1 - plus else plus
  hermitian b := by
    have h : plusᴴ = plus := (qubitState false).hermitian
    cases b <;> simp [Matrix.IsHermitian, h]
  idempotent b := by
    cases b <;> simp [Matrix.sub_mul, Matrix.mul_sub, plus_idem]
  orthogonal a b ne := by
    cases a <;> cases b <;> simp_all [Matrix.sub_mul, Matrix.mul_sub, plus_idem]
  complete := by simp

theorem initial_X : (qubitState false).expect (X.proj false) = 1 := by
  change (plus * plus).trace.re = 1
  rw [plus_idem, plus, (qubitState false).trace_one, Complex.one_re]

theorem interrupted_X :
    (∑ a, ((Device.measure Z).follow (fun _ => Device.measure X)).prob
        (qubitState false) (a,false)) = 1/2 := by
  rw [intervening_measurement]
  have hp : pinch Z (X.proj false) = (1/2 : ℝ) • (1 : Operator Bool) := by
    ext i j
    cases i <;> cases j <;>
      simp [pinch, X, plus, Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
        plus_entry, Complex.real_smul]
  rw [hp, Density.expect_smul, Density.expect_one, mul_one]

/-- Sequential measurement is possible, but no choice of instrument
can simultaneously give two perfectly calibrated original X and Z bits. -/
theorem incompatible {W R : Type*} [Fintype W] [Fintype R]
    (D : Device Bool R W) (f g : W → Bool) :
    ¬ (D.Calibrated f Z ∧ D.Calibrated g X) := by
  rintro ⟨hz, hx⟩
  have fixed := (pinch_fixed_iff Z (X.proj false)).mpr (fun a => hz.commute hx a false)
  have bad := interrupted_X
  rw [intervening_measurement, fixed, initial_X] at bad
  norm_num at bad


/-- Both fine histories continue with a certain bit. A recipient who
has not received the first bit has no certain prediction of the second. -/
theorem access_changes_certainty :
    (∀ b, ∀ v, 0 < repeated.prob (qubitState false) (b,v) → v = b) ∧
    (¬ ∃ b, Z.proj b * (conditioned (Device.measure Z) (qubitState false) univ
      (by rw [mass, Device.total]; exact one_pos)).matrix =
      (conditioned (Device.measure Z) (qubitState false) univ
      (by rw [mass, Device.total]; exact one_pos)).matrix) := by
  constructor
  · intro b v pos
    by_contra ne
    rw [repeated_law, ite_eq_right (Ne.symm ne)] at pos
    exact lt_irrefl _ pos
  · rintro ⟨b, fixed⟩
    have ht : 0 < mass (Device.measure Z) (qubitState false) univ := by
      rw [mass, Device.total]; exact one_pos
    have all := (personal_future_iff (Device.measure Z) (qubitState false) _ ht
      (Device.measure_calibrated Z) b).mpr fixed
    have bad := all (!b) (mem_univ _) (!b) (by
      change 0 < repeated.prob _ _
      rw [repeated_law, ite_eq_left rfl]
      norm_num)
    cases b <;> contradiction

/-- An exact witness that one cannot use the classical union bound on
the undisturbed input with calibration rates from a disturbed input. -/
theorem coherent_excess :
    ∃ M : Device Bool Unit (Option Bool),
      M.errorRate (qubitState false) Z Tight.first +
        M.errorRate (qubitState false) Z Tight.second = 1/2 ∧
      M.disagreement (qubitState false) Tight.first Tight.second = 3/4 ∧
      pinch Z (qubitState false).matrix ≠ (qubitState false).matrix := by
  obtain ⟨M, h, k⟩ := Tight.attainable (e := 1/2) (by norm_num)
  refine ⟨M, h, by rw [k]; norm_num, fun fixed => ?_⟩
  have bad := incoherent_bound M (qubitState false) Z Tight.first Tight.second fixed
  rw [k, h] at bad
  norm_num at bad

/-- The symmetry exchanges the outcomes but fixes their probabilities.
Choosing either supported label would break the symmetry. -/
theorem label_breaks_symmetry :
    (∃ b, 0 < (Device.measure Z).prob (qubitState false) b) ∧
    (∀ b, DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.flip b ≠ b) ∧
    (∀ b, (Device.measure Z).prob (qubitState false) (DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.flip b) =
      (Device.measure Z).prob (qubitState false) b) := by
  exact ⟨Device.supported _ _, by decide, related_prob balanced_symmetry⟩


open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion

/-- The first three rates fix a prediction for a separate intervention.
Both existence and impossibility are tested, including normalization. -/
theorem phase_prediction (r : ℝ) :
    (∃ M : Device Bool Unit Realization.Port,
      M.errorRate (qubitState false) Z Realization.left = 1/4 ∧
      M.errorRate (qubitState false) Z Realization.right = 1/4 ∧
      M.disagreement (qubitState false) Realization.left Realization.right = 3/4 ∧
      (phased M Z).disagreement (qubitState false) Realization.left Realization.right = r) ↔
    r = 0 := by
  rw [realizable_iff]
  constructor
  · exact fun h => (extremal_prediction h (by norm_num) (by norm_num)).1
  · rintro rfl
    norm_num [Region]

/-- The strict d < 1 in the extremal prediction is necessary. -/
theorem unit_disagreement_exception (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : Device Bool Unit Realization.Port,
      M.errorRate (qubitState false) Z Realization.left = 1/2 ∧
      M.errorRate (qubitState false) Z Realization.right = 1/2 ∧
      M.disagreement (qubitState false) Realization.left Realization.right = 1 ∧
      (phased M Z).disagreement (qubitState false) Realization.left Realization.right = r := by
  rw [realizable_iff]
  refine ⟨by norm_num, hr, by norm_num, ?_⟩
  simpa using hr.1

/-- Asymmetric error rates `(a, b, d) = (1/10, 3/10, 1/2)` test both
Cauchy-Schwarz inequalities independently: the exact feasible phase-disagreement
interval is `[2/25, 7/25]`, `r = 0` violates only the asymmetric second
inequality `(b - a)^2 ≤ d * r`, `r = 1/2` violates only the first inequality
`(1 - a - b)^2 ≤ (1 - d) * (1 - r)`, and both boundary points (`2/25`, `7/25`)
plus the interior point (`1/5`) lie in `Region` and are realized by a qubit
instrument. -/
theorem asymmetric_phase_interval_and_individual_inequalities :
    (∀ r : ℝ,
      (∃ M : Device Bool Unit Realization.Port,
        M.errorRate (qubitState false) Z Realization.left = 1/10 ∧
        M.errorRate (qubitState false) Z Realization.right = 3/10 ∧
        M.disagreement (qubitState false) Realization.left Realization.right = 1/2 ∧
        (phased M Z).disagreement (qubitState false) Realization.left Realization.right = r) ↔
      (2/25 ≤ r ∧ r ≤ 7/25)) ∧
    (∀ r : ℝ, Region (1/10) (3/10) (1/2) r ↔ 2/25 ≤ r ∧ r ≤ 7/25) ∧
    (((1 - (1/10 : ℝ) - 3/10)^2 ≤ (1 - 1/2) * (1 - 0)) ∧
      ¬ ((3/10 - (1/10 : ℝ))^2 ≤ (1/2) * 0) ∧
      ¬ Region (1/10) (3/10) (1/2) 0) ∧
    (¬ ((1 - (1/10 : ℝ) - 3/10)^2 ≤ (1 - 1/2) * (1 - 1/2)) ∧
      ((3/10 - (1/10 : ℝ))^2 ≤ (1/2) * (1/2)) ∧
      ¬ Region (1/10) (3/10) (1/2) (1/2)) ∧
    (Region (1/10) (3/10) (1/2) (2/25) ∧
      Region (1/10) (3/10) (1/2) (1/5) ∧
      Region (1/10) (3/10) (1/2) (7/25)) := by
  have hReg : ∀ r : ℝ, Region (1/10) (3/10) (1/2) r ↔ 2/25 ≤ r ∧ r ≤ 7/25 := by
    intro r
    unfold Region
    constructor
    · rintro ⟨_, _, h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨by norm_num [Set.mem_Icc], ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> nlinarith
  refine ⟨fun r => (realizable_iff _ _ _ _).trans (hReg r), hReg, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    rw [hReg]
    norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    rw [hReg]
    norm_num
  · refine ⟨(hReg _).mpr (by norm_num), (hReg _).mpr (by norm_num), (hReg _).mpr (by norm_num)⟩

/-- Any-dimensional protocols reduce to one qubit for these four rates.
This says nothing about other observables or a device's internal dimension. -/
theorem four_rate_reduction {S R W : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f g : W → Bool) :
    ∃ N : Device Bool Unit Realization.Port,
      N.errorRate (qubitState false) Z Realization.left = M.errorRate ρ P f ∧
      N.errorRate (qubitState false) Z Realization.right = M.errorRate ρ P g ∧
      N.disagreement (qubitState false) Realization.left Realization.right = M.disagreement ρ f g ∧
      (phased N Z).disagreement (qubitState false) Realization.left Realization.right =
        (phased M P).disagreement ρ f g :=
  (realizable_iff _ _ _ _).mpr (necessary M ρ P f g)


end

end DDF.FormalTests.QuantumHistoryChecks

#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement.Device.recordable_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement.Device.same_history_law
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics.history_support_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics.unique_prediction_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics.personal_future_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics.pinch_fixed_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.physical_selector_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.no_natural_choice
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.quadratic_bound
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.Tight.attainable
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas.addressed_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryAtlas.sharp_envelope

#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.necessary
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.realizable_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.phase_interval_iff
#ddf_check_nonvacuous DDF.FormalTests.QuantumHistoryChecks.asymmetric_phase_interval_and_individual_inequalities
#ddf_check_nonvacuous DDF.FormalTests.QuantumHistoryChecks.four_rate_reduction

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
