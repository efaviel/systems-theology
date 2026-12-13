import DDF.Meta.KernelHygieneAndVacuityAudit
import Physlib.QuantumMechanics.PlanckConstant
import Physlib.QuantumMechanics.FiniteTarget
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import DDF.Physics.PhysicalLawContingencyAndFineTuning
import DDF.Physics.QuantumStatesAndObservables

/-!
# Finite Hamiltonian evolution and quantum uncertainty

A finite target supplies a continuous unitary group. Sampling this group gives
the unique history of a discrete initial value problem. Its transition amplitudes
are invariant under a common shift of the time origin.

In an orthonormal basis a positive trace-one operator defines a density matrix.
The trace pairing makes its predictions independent of the basis. Differentiating
the Heisenberg observable and applying the matrix Robertson inequality bounds
the instantaneous rate of change of its mean in terms of the energy variance.
-/

namespace DDF.Groundings.PhyslibQuantumMechanicsBridge

open Constants QuantumMechanics Matrix
open DDF.Physics.QuantumStatesAndObservables
open DDF.Physics.PhysicalLawContingencyAndFineTuning (Dynamics InitialProblem trajectory Solves solves_iff)
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {n : ℕ}

section Histories

/-- One sample of the dynamics, with the sampling interval as parameter. -/
def sampledDynamics : Dynamics (FiniteTarget H n) ℝ H :=
  fun A τ ψ => A.timeEvolution τ ψ

/-- Sampling the unitary group solves the recurrence for every real step size. -/
theorem sampled_trajectory (c : InitialProblem (FiniteTarget H n) ℝ H) (k : ℕ) :
    trajectory sampledDynamics c k = c.law.timeEvolution (k * c.parameter) c.boundary := by
  induction k with
  | zero =>
    simp only [trajectory, Nat.cast_zero, zero_mul]
    change c.boundary = c.law.unitaryTimeEvolution.toAddChar 0 c.boundary
    rw [AddChar.map_zero_eq_one]
    rfl
  | succ k ih =>
    rw [trajectory, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
    change _ = c.law.unitaryTimeEvolution.toAddChar _ c.boundary
    rw [AddChar.map_add_eq_mul]
    rfl

/-- The boundary vector and Hamiltonian determine the entire sampled history. -/
theorem solves_iff_unitary_orbit (c : InitialProblem (FiniteTarget H n) ℝ H) (u : ℕ → H) :
    Solves sampledDynamics c u ↔
      ∀ k : ℕ, u k = c.law.timeEvolution (k * c.parameter) c.boundary := by
  rw [solves_iff]
  exact ⟨fun h k => (congrFun h k).trans (sampled_trajectory c k),
    fun h => funext fun k => (h k).trans (sampled_trajectory c k).symm⟩

/-- Shifting both measurement times preserves the complex transition amplitude. -/
theorem transition_amplitude_shift (A : FiniteTarget H n) (φ ψ : H) (s t δ : ℝ) :
    ⟪A.timeEvolution (δ + s) φ, A.timeEvolution (δ + t) ψ⟫_ℂ =
      ⟪A.timeEvolution s φ, A.timeEvolution t ψ⟫_ℂ := by
  let U := A.unitaryTimeEvolution.toAddChar
  change ⟪U (δ + s) φ, U (δ + t) ψ⟫_ℂ = ⟪U s φ, U t ψ⟫_ℂ
  rw [U.map_add_eq_mul, U.map_add_eq_mul]
  exact ContinuousLinearMap.inner_map_map_of_mem_unitary
    (A.unitaryTimeEvolution.mem_unitary δ) _ _

end Histories

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representation of a bounded operator in a measurement basis. -/
def matrixRep (b : OrthonormalBasis ι ℂ H) : (H →L[ℂ] H) →ₗ[ℂ] Matrix ι ι ℂ :=
  (LinearMap.toMatrix b.toBasis b.toBasis).toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem matrixRep_mul (b : OrthonormalBasis ι ℂ H) (S T : H →L[ℂ] H) :
    matrixRep b (S * T) = matrixRep b S * matrixRep b T :=
  LinearMap.toMatrix_mul b.toBasis _ _

/-- A self-adjoint operator gives a DDF observable in every orthonormal basis. -/
def observableIn (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    Observable ι where
  matrix := matrixRep b T
  hermitian := (LinearMap.isHermitian_toMatrix_iff b).2 hT.isSymmetric

/-- A positive operator of trace one gives a DDF density state. -/
def densityIn (b : OrthonormalBasis ι ℂ H) (R : H →ₗ[ℂ] H)
    (hR : R.IsPositive) (h₁ : LinearMap.trace ℂ H R = 1) : DensityState ι where
  matrix := LinearMap.toMatrix b.toBasis b.toBasis R
  positive := (LinearMap.posSemidef_toMatrix_iff b).2 hR
  trace_one := (LinearMap.trace_eq_matrix_trace ℂ b.toBasis R).symm.trans h₁

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The complex moment in coordinates equals the intrinsic operator trace. -/
theorem moment_eq_operator_trace (b : OrthonormalBasis ι ℂ H) (R : H →ₗ[ℂ] H)
    (hR : R.IsPositive) (h₁ : LinearMap.trace ℂ H R = 1) (T : H →L[ℂ] H) :
    moment (densityIn b R hR h₁) (matrixRep b T) = LinearMap.trace ℂ H (R * T.toLinearMap) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, LinearMap.toMatrix_mul]
  rfl

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- Two measurement bases give the same mean for the same state and operator.
The types used to label the two bases may differ. -/
theorem expectation_basis_independent {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℂ H) (c : OrthonormalBasis κ ℂ H) (R : H →ₗ[ℂ] H)
    (hR : R.IsPositive) (h₁ : LinearMap.trace ℂ H R = 1) (T : H →L[ℂ] H) :
    expectation (densityIn b R hR h₁) (matrixRep b T) =
      expectation (densityIn c R hR h₁) (matrixRep c T) := by
  simp only [expectation, moment_eq_operator_trace]

/-- The energy observable uses the Hamiltonian stored in the finite target. -/
def energy (A : FiniteTarget H n) (b : OrthonormalBasis ι ℂ H) : Observable ι :=
  observableIn b A.Ham A.Ham_selfAdjoint

/-- The Hamiltonian is recovered from the Stone generator in every measurement basis. -/
theorem energy_eq_scaled_generator (A : FiniteTarget H n) (b : OrthonormalBasis ι ℂ H) :
    (energy A b).matrix = (ℏ : ℂ) • matrixRep b A.unitaryTimeEvolution.generator := by
  rw [A.unitaryTimeEvolution_generator, map_smul, smul_smul,
    mul_inv_cancel₀ ℏ_ofReal_ne_zero, one_smul]
  rfl

end Coordinates

section Uncertainty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A commutator with moment iℏc forces an uncertainty product of at least
ℏ|c|/2. The calibration concerns a single state, so it applies to finite spin
systems with a state-dependent commutator. -/
theorem uncertainty_of_commutator_moment (ρ : DensityState ι) (A B : Observable ι) (c : ℝ)
    (hc : moment ρ (commutator A.matrix B.matrix) = Complex.I * (ℏ : ℂ) * (c : ℂ)) :
    (ℏ : ℝ) * |c| / 2 ≤ √(variance ρ A) * √(variance ρ B) := by
  rw [← Real.sqrt_mul (variance_nonneg ρ A)]
  apply Real.le_sqrt_of_sq_le
  have bound := robertson_heisenberg ρ A B
  rwa [hc, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ℏ_pos] at bound

end Uncertainty

section Rates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Heisenberg observable for a time-independent Schrödinger observable. -/
def heisenbergOperator (A : FiniteTarget H n) (T : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  star (A.unitaryTimeEvolution t) * T * A.unitaryTimeEvolution t

theorem heisenberg_selfAdjoint (A : FiniteTarget H n) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (t : ℝ) : IsSelfAdjoint (heisenbergOperator A T t) := by
  simp only [isSelfAdjoint_iff, heisenbergOperator, star_mul, star_star, hT.star_eq, mul_assoc]

/-- The Hamiltonian is conserved as an operator under its own evolution. -/
theorem heisenberg_energy (A : FiniteTarget H n) (t : ℝ) :
    heisenbergOperator A A.Ham t = A.Ham := by
  let U := A.unitaryTimeEvolution
  have recover : (ℏ : ℂ) • U.generator = A.Ham := by
    rw [A.unitaryTimeEvolution_generator, smul_smul, mul_inv_cancel₀ ℏ_ofReal_ne_zero, one_smul]
  have commute : Commute A.Ham (U t) := recover ▸ (U.commute_generator t).smul_left (ℏ : ℂ)
  change star (U t) * A.Ham * U t = A.Ham
  rw [mul_assoc, commute.eq, ← mul_assoc, Unitary.star_mul_self_of_mem (U.mem_unitary t), one_mul]

/-- Differentiating the unitary group gives the Heisenberg equation at every time. -/
theorem heisenberg_hasDerivAt (A : FiniteTarget H n) (T : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (heisenbergOperator A T)
      ((Complex.I / (ℏ : ℂ)) •
        (A.Ham * heisenbergOperator A T t - heisenbergOperator A T t * A.Ham)) t := by
  let U := A.unitaryTimeEvolution
  have comm : star (U t) * U.generator = U.generator * star (U t) := by
    rw [ContinuousLinearMap.star_eq_adjoint, U.adjoint_eq]
    exact (U.commute_generator (-t)).eq.symm
  have d := ((U.hasDerivAt_star t).mul_const T).mul (U.hasDerivAt t)
  apply d.congr_deriv
  calc
    _ = Complex.I • ((star (U t) * U.generator) * T * U t -
        (star (U t) * T * U t) * U.generator) := by
      simp only [mul_neg, mul_smul_comm, smul_mul_assoc, sub_eq_add_neg, smul_add, smul_neg,
        mul_assoc]
    _ = Complex.I • (U.generator * heisenbergOperator A T t -
        heisenbergOperator A T t * U.generator) := by
      rw [comm]
      simp only [heisenbergOperator, U, mul_assoc]
    _ = _ := by
      simp only [U, A.unitaryTimeEvolution_generator, smul_mul_assoc, mul_smul_comm,
        ← smul_sub, smul_smul, div_eq_mul_inv]

/-- The mixed-state trace pairing as a continuous functional on operators. -/
def momentFunctional (b : OrthonormalBasis ι ℂ H) (ρ : DensityState ι) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap ι ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ ρ.matrix).comp (matrixRep b))).toContinuousLinearMap

/-- The real mean along the Heisenberg orbit, with the density held fixed. -/
def meanAt (A : FiniteTarget H n) (b : OrthonormalBasis ι ℂ H) (ρ : DensityState ι)
    (T : H →L[ℂ] H) (t : ℝ) : ℝ :=
  expectation ρ (matrixRep b (heisenbergOperator A T t))

/-- The derivative of the mean is the real part of the commutator moment times i/ℏ. -/
theorem meanAt_hasDerivAt (A : FiniteTarget H n) (b : OrthonormalBasis ι ℂ H)
    (ρ : DensityState ι) (T : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (meanAt A b ρ T)
      ((Complex.I / (ℏ : ℂ)) * moment ρ
        (commutator (energy A b).matrix (matrixRep b (heisenbergOperator A T t)))).re t := by
  let L := momentFunctional b ρ
  have d := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (heisenberg_hasDerivAt A T t)
  have realRate := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d
  change HasDerivAt (meanAt A b ρ T) (L ((Complex.I / (ℏ : ℂ)) • _)).re t at realRate
  rw [map_smul, smul_eq_mul] at realRate
  change HasDerivAt _ ((Complex.I / (ℏ : ℂ)) * moment ρ (matrixRep b (_ - _))).re t at realRate
  simpa only [map_sub, matrixRep_mul, DDF.Physics.QuantumStatesAndObservables.commutator,
    energy, observableIn] using realRate

/-- The instantaneous Mandelstam-Tamm bound. The two variances belong to the
same state and the observable is evaluated at the time of differentiation. -/
theorem energy_variance_bounds_rate (A : FiniteTarget H n) (b : OrthonormalBasis ι ℂ H)
    (ρ : DensityState ι) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    ((ℏ : ℝ) * |deriv (meanAt A b ρ T) t| / 2) ^ 2 ≤
      variance ρ (energy A b) *
        variance ρ (observableIn b _ (heisenberg_selfAdjoint A hT t)) := by
  let B := observableIn b _ (heisenberg_selfAdjoint A hT t)
  let z := moment ρ (commutator (energy A b).matrix B.matrix)
  have rate : deriv (meanAt A b ρ T) t = ((Complex.I / (ℏ : ℂ)) * z).re :=
    (meanAt_hasDerivAt A b ρ T t).deriv
  have bound : (ℏ : ℝ) * |deriv (meanAt A b ρ T) t| ≤ ‖z‖ := by
    rw [rate]
    calc
      _ ≤ (ℏ : ℝ) * ‖(Complex.I / (ℏ : ℂ)) * z‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) ℏ_nonneg
      _ = ‖z‖ := by
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ℏ_pos]
        field_simp [ℏ_ne_zero]
  apply le_trans _ (robertson_heisenberg ρ (energy A b) B)
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg ℏ_nonneg (abs_nonneg _)) (by norm_num))
    (div_le_div_of_nonneg_right bound (by norm_num)) 2

end Rates

section Spin

/-! ## A two-level target attaining the rate bound -/

/-- Reconstruct a bounded operator from an observable in a specified basis. -/
def operatorFor {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H)
    (B : Observable ι) : H →L[ℂ] H :=
  ((LinearMap.toMatrix b.toBasis b.toBasis).symm B.matrix).toContinuousLinearMap

omit [CompleteSpace H] in
theorem matrixRep_operatorFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (B : Observable ι) :
    matrixRep b (operatorFor b B) = B.matrix :=
  (LinearMap.toMatrix b.toBasis b.toBasis).apply_symm_apply _

theorem operatorFor_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (B : Observable ι) : IsSelfAdjoint (operatorFor b B) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  apply (LinearMap.isHermitian_toMatrix_iff b).mp
  change (matrixRep b (operatorFor b B)).IsHermitian
  rw [matrixRep_operatorFor]
  exact B.hermitian

/-- Half the signed splitting for a spin precessing with angular frequency ω. -/
def halfSplitting (ω : ℝ) : ℝ := (ℏ : ℝ) * ω / 2

abbrev spinBasis := EuclideanSpace.basisFun (Fin 2) ℂ

/-- A transverse field gives the two-level Hamiltonian (ℏω/2) σₓ. -/
def spinEnergy (ω : ℝ) : Observable (Fin 2) where
  matrix := (halfSplitting ω : ℂ) • pauliX
  hermitian := spinX.hermitian.smul (k := (halfSplitting ω : ℂ)) (by simp [IsSelfAdjoint])

/-- The spin Hamiltonian as a Physlib finite target. -/
def spinTarget (ω : ℝ) : FiniteTarget (EuclideanSpace ℂ (Fin 2)) 2 where
  hdim := by simp
  Ham := operatorFor spinBasis (spinEnergy ω)
  Ham_selfAdjoint := operatorFor_selfAdjoint _ _

/-- Both signs of the splitting occur, and they exhaust the spectrum. -/
theorem spin_energy_levels (ω : ℝ) (z : ℂ) :
    Module.End.HasEigenvalue (spinTarget ω).Ham.toLinearMap z ↔
      z = (halfSplitting ω : ℂ) ∨ z = -(halfSplitting ω : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← LinearMap.charpoly_toMatrix _ spinBasis.toBasis]
  change (matrixRep spinBasis (operatorFor spinBasis (spinEnergy ω))).charpoly.IsRoot z ↔ _
  rw [matrixRep_operatorFor, Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two,
    ← sq_eq_sq_iff_eq_or_eq_neg]
  simp [spinEnergy, pauliX, Matrix.scalar_apply, smul_eq_mul, ← sq, sub_eq_zero]

private theorem moment_smul {ι : Type*} [Fintype ι] (ρ : DensityState ι)
    (c : ℂ) (M : Matrix ι ι ℂ) : moment ρ (c • M) = c * moment ρ M := by
  simp only [moment, mul_smul_comm, trace_smul, smul_eq_mul]

/-- Rescaling a measurement rescales its variance quadratically. -/
theorem variance_of_scaled_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityState ι)
    (A B : Observable ι) (r : ℝ) (h : A.matrix = (r : ℂ) • B.matrix) :
    variance ρ A = r ^ 2 * variance ρ B := by
  rw [variance_eq_second_moment, variance_eq_second_moment, h]
  simp only [sq, smul_mul_assoc, mul_smul_comm, expectation, moment_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem spin_energy_matrix (ω : ℝ) :
    (energy (spinTarget ω) spinBasis).matrix = (halfSplitting ω : ℂ) • pauliX :=
  matrixRep_operatorFor spinBasis (spinEnergy ω)

private theorem heisenberg_zero (A : FiniteTarget H n) (T : H →L[ℂ] H) :
    heisenbergOperator A T 0 = T := by
  change star (A.unitaryTimeEvolution.toAddChar 0) * T * A.unitaryTimeEvolution.toAddChar 0 = T
  simp

/-- At the north pole the transverse spin has initial slope -ω. -/
theorem spin_initial_rate (ω : ℝ) :
    deriv (meanAt (spinTarget ω) spinBasis spinPlusZ (operatorFor spinBasis spinY)) 0 = -ω := by
  rw [(meanAt_hasDerivAt ..).deriv, heisenberg_zero, matrixRep_operatorFor, spin_energy_matrix]
  have comm (c : ℂ) : DDF.Physics.QuantumStatesAndObservables.commutator (c • pauliX) spinY.matrix =
      c • DDF.Physics.QuantumStatesAndObservables.commutator pauliX pauliY := by
    simp only [DDF.Physics.QuantumStatesAndObservables.commutator, spinY,
      smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [comm, moment_smul, pauli_saturation.2.2]
  have value : Complex.I / (ℏ : ℂ) * ((halfSplitting ω : ℂ) * (2 * Complex.I)) =
      (Complex.I * Complex.I) * (ω : ℂ) := by
    push_cast [halfSplitting]
    field_simp [ℏ_ofReal_ne_zero]
  rw [value, Complex.I_mul_I]
  simp

/-- The bound is attained with strictly positive variance product at every
positive frequency. The probe is σᵧ and the initial state is polarized along z. -/
theorem spin_rate_bound_sharp (ω : ℝ) (hω : 0 < ω) :
    let rate := deriv (meanAt (spinTarget ω) spinBasis spinPlusZ (operatorFor spinBasis spinY)) 0
    let product := variance spinPlusZ (energy (spinTarget ω) spinBasis) * variance spinPlusZ spinY
    0 < product ∧ ((ℏ : ℝ) * |rate| / 2) ^ 2 = product := by
  dsimp only
  rw [spin_initial_rate, abs_neg, abs_of_pos hω,
    variance_of_scaled_matrix spinPlusZ _ spinX _ (spin_energy_matrix ω),
    pauli_saturation.1, pauli_saturation.2.1, mul_one, mul_one]
  exact ⟨sq_pos_of_pos (div_pos (mul_pos ℏ_pos hω) zero_lt_two), rfl⟩

end Spin

end

#ddf_audit_axioms

end DDF.Groundings.PhyslibQuantumMechanicsBridge
