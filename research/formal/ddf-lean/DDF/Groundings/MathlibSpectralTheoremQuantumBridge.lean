import Mathlib.Analysis.InnerProductSpace.Spectrum
import DDF.Physics.QuantumStatesAndObservables

/-!
# The spectral theorem and finite quantum measurements

For a symmetric complex linear map, the coordinates of a vector in the
spectral basis determine its measurement statistics. Parseval's identity gives
the total mass, and diagonal action gives the expectation. The proofs keep the
norm explicit until the vector is assumed to be a unit vector.

For a matrix observable, conjugating the coordinate projections into the
eigenbasis gives a projective measurement in the original coordinates.
The trace expectation of any density state is the average of its spectral
readouts. In a pure state the individual probabilities are squared overlaps.
-/

namespace DDF.Groundings.MathlibSpectralTheoremQuantumBridge

open Finset Matrix
open scoped ComplexConjugate
open DDF.Foundations.InformationAndCoding
open DDF.Physics.QuantumStatesAndObservables

noncomputable section

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : E →ₗ[ℂ] E}

/-- Reality holds for every complex eigenvalue, including one specified
independently of a choice of basis. -/
theorem eigenvalue_im_eq_zero (hA : A.IsSymmetric) {z : ℂ}
    (hz : Module.End.HasEigenvalue A z) : z.im = 0 :=
  Complex.conj_eq_iff_im.mp (hA.conj_eigenvalue_eq_self hz)

private theorem overlap_mul_reverse (x y : E) :
    inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖ ^ 2 : ℝ) := by
  rw [← inner_conj_symm y x, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable [FiniteDimensional ℂ E]

/-- Readouts are indexed with multiplicity. Each basis vector is a genuine
eigenvector, and every complex eigenvalue occurs in this real list. -/
theorem exists_orthonormal_eigenbasis (hA : A.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (r : Fin (Module.finrank ℂ E) → ℝ),
      (∀ i, Module.End.HasEigenvector A (r i : ℂ) (b i)) ∧
      (∀ z : ℂ, Module.End.HasEigenvalue A z ↔ ∃ i, (r i : ℂ) = z) := by
  refine ⟨hA.eigenvectorBasis rfl, hA.eigenvalues rfl,
    hA.hasEigenvector_eigenvectorBasis rfl, fun z ↦ ⟨hA.exists_eigenvalues_eq rfl, ?_⟩⟩
  rintro ⟨i, rfl⟩
  exact hA.hasEigenvalue_eigenvalues rfl i

/-- The squared overlap with a single member of the spectral basis. -/
def bornWeight (hA : A.IsSymmetric) (ψ : E) (i : Fin (Module.finrank ℂ E)) : ℝ :=
  ‖inner ℂ (hA.eigenvectorBasis rfl i) ψ‖ ^ 2

/-- Parseval's identity also covers vectors before normalization. -/
theorem sum_bornWeight (hA : A.IsSymmetric) (ψ : E) :
    ∑ i, bornWeight hA ψ i = ‖ψ‖ ^ 2 :=
  (hA.eigenvectorBasis rfl).sum_sq_norm_inner_right ψ

/-- On the unit sphere the spectral weights define a DDF probability law. -/
theorem bornWeight_isProbabilityOn (hA : A.IsSymmetric) {ψ : E} (unit : ‖ψ‖ = 1) :
    IsProbabilityOn univ (bornWeight hA ψ) := by
  refine ⟨fun i _ ↦ sq_nonneg _, ?_⟩
  rw [sum_bornWeight, unit, one_pow]

/-- In each spectral coordinate, application of the operator multiplies the
amplitude by the associated real eigenvalue. -/
theorem inner_apply_eq_eigenvalue_mul (hA : A.IsSymmetric) (ψ : E)
    (i : Fin (Module.finrank ℂ E)) :
    inner ℂ (hA.eigenvectorBasis rfl i) (A ψ) =
      (hA.eigenvalues rfl i : ℂ) * inner ℂ (hA.eigenvectorBasis rfl i) ψ := by
  rw [← (hA.eigenvectorBasis rfl).repr_apply_apply (A ψ) i,
    ← (hA.eigenvectorBasis rfl).repr_apply_apply ψ i]
  exact hA.eigenvectorBasis_apply_self_apply rfl ψ i

/-- The complex quadratic form itself equals the inclusion of a real sum.
This identity is homogeneous of degree two in the state vector. -/
theorem inner_apply_eq_spectral_sum (hA : A.IsSymmetric) (ψ : E) :
    inner ℂ ψ (A ψ) = ((∑ i, hA.eigenvalues rfl i * bornWeight hA ψ i : ℝ) : ℂ) := by
  let b := hA.eigenvectorBasis rfl
  rw [← b.sum_inner_mul_inner ψ (A ψ), Complex.ofReal_sum]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [Complex.ofReal_mul, bornWeight, ← overlap_mul_reverse, inner_apply_eq_eigenvalue_mul]
  change inner ℂ ψ (b i) * (_ * inner ℂ (b i) ψ) =
    _ * (inner ℂ (b i) ψ * inner ℂ ψ (b i))
  ring

/-- Reality of the expectation follows directly from its spectral expansion. -/
theorem expectation_im_eq_zero (hA : A.IsSymmetric) (ψ : E) :
    (inner ℂ ψ (A ψ)).im = 0 := by
  rw [inner_apply_eq_spectral_sum hA, Complex.ofReal_im]

/-- The expectation of a unit state is a convex combination of real
eigenvalues with its squared spectral amplitudes as coefficients. -/
theorem unit_expectation_convex_combination (hA : A.IsSymmetric) {ψ : E}
    (unit : ‖ψ‖ = 1) :
    IsProbabilityOn univ (bornWeight hA ψ) ∧
    (inner ℂ ψ (A ψ)).re = ∑ i, hA.eigenvalues rfl i * bornWeight hA ψ i := by
  exact ⟨bornWeight_isProbabilityOn hA unit,
    congrArg Complex.re (inner_apply_eq_spectral_sum hA ψ)⟩

/-- Any interval containing the spectral readouts contains the mean of a
normalized vector. No extremum or nonempty index type needs to be chosen. -/
theorem unit_expectation_mem_Icc (hA : A.IsSymmetric) {ψ : E} (unit : ‖ψ‖ = 1)
    {lo hi : ℝ} (bounds : ∀ i, hA.eigenvalues rfl i ∈ Set.Icc lo hi) :
    (inner ℂ ψ (A ψ)).re ∈ Set.Icc lo hi := by
  obtain ⟨mass, mean⟩ := unit_expectation_convex_combination hA unit
  have constant_mean (c : ℝ) : ∑ i, c * bornWeight hA ψ i = c := by
    rw [← Finset.mul_sum, mass.2, mul_one]
  rw [mean]
  constructor
  · calc
      lo = _ := (constant_mean lo).symm
      _ ≤ _ := Finset.sum_le_sum fun i hi' ↦
        mul_le_mul_of_nonneg_right (bounds i).1 (mass.1 i hi')
  · calc
      _ ≤ _ := Finset.sum_le_sum fun i hi' ↦
        mul_le_mul_of_nonneg_right (bounds i).2 (mass.1 i hi')
      _ = hi := constant_mean hi

/-- A vector belongs to the eigenspace for a readout precisely when it has no
weight at any different readout. This includes degenerate eigenspaces. -/
theorem eigenstate_iff_bornWeight_vanishes (hA : A.IsSymmetric) (ψ : E) (r : ℝ) :
    A ψ = (r : ℂ) • ψ ↔ ∀ i, hA.eigenvalues rfl i ≠ r → bornWeight hA ψ i = 0 := by
  let b := hA.eigenvectorBasis rfl
  have coord (i : Fin (Module.finrank ℂ E)) :
      b.repr (A ψ) i = (hA.eigenvalues rfl i : ℂ) * b.repr ψ i :=
    hA.eigenvectorBasis_apply_self_apply rfl ψ i
  have zero_iff (i) : bornWeight hA ψ i = 0 ↔ b.repr ψ i = 0 := by
    simp [bornWeight, b, OrthonormalBasis.repr_apply_apply]
  constructor
  · intro h i hne
    apply (zero_iff i).mpr
    have eq := coord i
    rw [h, map_smul, PiLp.smul_apply, smul_eq_mul] at eq
    by_contra hn
    exact hne (Complex.ofReal_injective (mul_right_cancel₀ hn eq).symm)
  · intro h
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [coord, map_smul, PiLp.smul_apply, smul_eq_mul]
    by_cases he : hA.eigenvalues rfl i = r
    · rw [he]
    · rw [(zero_iff i).mp (h i he), mul_zero, mul_zero]

end Operators

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pure density matrix trace evaluates the same quadratic form as
Euclidean matrix action. This identity applies to arbitrary complex matrices. -/
theorem pureState_moment_eq_inner (ψ : EuclideanSpace ℂ ι) (unit : ‖ψ‖ = 1)
    (B : Matrix ι ι ℂ) :
    moment (pureState ψ unit) B = inner ℂ ψ (B.toEuclideanLin ψ) := by
  change (ketBra ψ * B).trace = _
  rw [trace_mul_comm, ketBra, mul_vecMulVec, trace_vecMulVec]
  rfl

/-- The operator theorem applied to a DDF observable computes its actual
pure-state moment in the spectral basis of its Euclidean linear map. -/
theorem observable_pureState_spectral_sum (O : Observable ι) (ψ : EuclideanSpace ℂ ι)
    (unit : ‖ψ‖ = 1) :
    let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr O.hermitian
    moment (pureState ψ unit) O.matrix =
      ((∑ i, hA.eigenvalues rfl i * bornWeight hA ψ i : ℝ) : ℂ) := by
  rw [pureState_moment_eq_inner]
  exact inner_apply_eq_spectral_sum _ ψ

/-- Conjugate the coordinate projections by the eigenvector unitary. Outcomes
index basis vectors and can therefore share the same numerical readout. -/
def spectralMeasurement (O : Observable ι) : ProjectiveMeasurement ι ι :=
  let U := Unitary.conjStarAlgAut ℂ _ O.hermitian.eigenvectorUnitary
  let M := coordinateMeasurement ι
  { proj := fun i ↦ U (M.proj i)
    hermitian := fun i ↦ by
      change star (U (M.proj i)) = U (M.proj i)
      rw [← map_star, (M.hermitian i).isSelfAdjoint.star_eq]
    idempotent := fun i ↦ by rw [← map_mul, M.idempotent]
    orthogonal := fun i j hij ↦ by rw [← map_mul, M.orthogonal i j hij, map_zero]
    complete := by rw [← map_sum, M.complete, map_one] }

/-- In the original coordinates each spectral projection is the outer product
of the corresponding unit eigenvector with its adjoint. -/
theorem spectralMeasurement_proj_eq_ketBra (O : Observable ι) (i : ι) :
    (spectralMeasurement O).proj i = ketBra (O.hermitian.eigenvectorBasis i) := by
  change Unitary.conjStarAlgAut ℂ _ _ (Matrix.single i i 1) = _
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ketBra, vecMulVec_apply, Matrix.star_apply]
  · intro l _ hli
    simp [Matrix.mul_single_apply_of_ne, hli]
  · simp

/-- The matrix observable is the sum of its real readouts times the spectral
projections, as an identity before evaluation in any state. -/
theorem observable_eq_sum_spectral_projections (O : Observable ι) :
    O.matrix = ∑ i, (O.hermitian.eigenvalues i : ℂ) • (spectralMeasurement O).proj i := by
  let U := Unitary.conjStarAlgAut ℂ _ O.hermitian.eigenvectorUnitary
  calc
    O.matrix = U (Matrix.diagonal (fun i ↦ (O.hermitian.eigenvalues i : ℂ))) :=
      O.hermitian.spectral_theorem
    _ = U (∑ i, Matrix.single i i (O.hermitian.eigenvalues i : ℂ)) := by
      rw [Matrix.sum_single_eq_diagonal]
    _ = _ := by
      rw [map_sum]
      apply Fintype.sum_congr
      intro i
      change U (Matrix.single i i _) = _ • U (Matrix.single i i 1)
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The trace of a mixed state against an observable is the mean of the
spectral readouts under the state's projective Born law. -/
theorem densityState_spectral_measurement (ρ : DensityState ι) (O : Observable ι) :
    IsProbabilityOn univ (fun i ↦ expectation ρ ((spectralMeasurement O).proj i)) ∧
    expectation ρ O.matrix =
      ∑ i, O.hermitian.eigenvalues i * expectation ρ ((spectralMeasurement O).proj i) := by
  refine ⟨born_isProbabilityOn ρ (spectralMeasurement O), ?_⟩
  unfold expectation moment
  conv_lhs => rw [observable_eq_sum_spectral_projections O]
  simp only [Matrix.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A pure state's Born probability for a spectral projector in the original
coordinates equals the squared overlap with the corresponding eigenvector. -/
theorem pureState_spectral_probability (O : Observable ι) (ψ : EuclideanSpace ℂ ι)
    (unit : ‖ψ‖ = 1) (i : ι) :
    expectation (pureState ψ unit) ((spectralMeasurement O).proj i) =
      ‖inner ℂ (O.hermitian.eigenvectorBasis i) ψ‖ ^ 2 := by
  let e := O.hermitian.eigenvectorBasis i
  rw [expectation, pureState_moment_eq_inner, spectralMeasurement_proj_eq_ketBra]
  change (inner ℂ ψ ((Matrix.toEuclideanLin (Matrix.vecMulVec e (star ⇑e))) ψ)).re = _
  rw [← InnerProductSpace.symm_toEuclideanLin_rankOne, LinearEquiv.apply_symm_apply]
  change (inner ℂ ψ (inner ℂ e ψ • e)).re = _
  rw [inner_smul_right, overlap_mul_reverse, Complex.ofReal_re]

/-- Both DDF's trace expectation and its Born law can be read solely from
the eigenvalues and amplitudes of the prepared unit vector. -/
theorem pureState_spectral_measurement (O : Observable ι) (ψ : EuclideanSpace ℂ ι)
    (unit : ‖ψ‖ = 1) :
    IsProbabilityOn univ (fun i ↦ ‖inner ℂ (O.hermitian.eigenvectorBasis i) ψ‖ ^ 2) ∧
    expectation (pureState ψ unit) O.matrix =
      ∑ i, O.hermitian.eigenvalues i * ‖inner ℂ (O.hermitian.eigenvectorBasis i) ψ‖ ^ 2 := by
  simpa only [pureState_spectral_probability] using
    densityState_spectral_measurement (pureState ψ unit) O

end Matrices

end

end DDF.Groundings.MathlibSpectralTheoremQuantumBridge
