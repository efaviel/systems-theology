import DDF.Foundations.InformationAndCoding
import DDF.Physics.QuantumCore
import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Finite quantum states and observables

A state assigns a normalized positive functional to complex matrices. Evaluation on
an observable is real. The complex extension also evaluates products and commutators.
All vector norms below are Euclidean. The index type may be any finite type.
-/

namespace DDF.Physics.QuantumStatesAndObservables

open Matrix Finset
open scoped ComplexConjugate ComplexOrder Matrix
open DDF.Foundations.InformationAndCoding

noncomputable section

variable {ι κ : Type*}

/-- A finite observable with its self-adjointness certificate. -/
structure Observable (ι : Type*) where
  matrix : Matrix ι ι ℂ
  hermitian : matrix.IsHermitian

/-- A positive semidefinite Hermitian matrix of unit trace. -/
abbrev DensityState := DDF.Physics.QuantumCore.Density

variable [Fintype ι]

theorem DensityState.hermitian (ρ : DensityState ι) : ρ.matrixᴴ = ρ.matrix :=
  DDF.Physics.QuantumCore.Density.hermitian ρ

/-- The quadratic form criterion in real coordinates, including the converse. -/
theorem posSemidef_iff_quadratic (R : Matrix ι ι ℂ) :
    R.PosSemidef ↔ R.IsHermitian ∧ ∀ v, 0 ≤ (star v ⬝ᵥ R.mulVec v).re := by
  classical
  refine ⟨fun h ↦ ⟨h.isHermitian, h.re_dotProduct_nonneg⟩, ?_⟩
  rintro ⟨hR, hv⟩
  exact hR.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hR.eigenvalues_eq i ▸ hv _

def moment (ρ : DensityState ι) (A : Matrix ι ι ℂ) : ℂ := (ρ.matrix * A).trace

def expectation (ρ : DensityState ι) (A : Matrix ι ι ℂ) : ℝ := (moment ρ A).re

theorem moment_adjoint (ρ : DensityState ι) (A : Matrix ι ι ℂ) :
    moment ρ Aᴴ = conj (moment ρ A) := by
  change _ = star (ρ.matrix * A).trace
  rw [← trace_conjTranspose, conjTranspose_mul, ρ.hermitian, trace_mul_comm]
  rfl

theorem moment_of_hermitian (ρ : DensityState ι) (A : Observable ι) :
    (expectation ρ A.matrix : ℂ) = moment ρ A.matrix := by
  apply Complex.conj_eq_iff_re.mp
  rw [← moment_adjoint, A.hermitian.eq]

/-- The outer product of the amplitude column and its conjugate row. -/
def ketBra (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ := vecMulVec ⇑ψ (star ⇑ψ)

theorem trace_ketBra (ψ : EuclideanSpace ℂ ι) :
    (ketBra ψ).trace = (‖ψ‖ ^ 2 : ℝ) := by
  rw [ketBra, trace_vecMulVec]
  change inner ℂ ψ ψ = _
  simp

def pureState (ψ : EuclideanSpace ℂ ι) (unit : ‖ψ‖ = 1) : DensityState ι where
  matrix := ketBra ψ
  positive := posSemidef_vecMulVec_self_star _
  trace_one := by simp [trace_ketBra, unit]

def IsPure (ρ : DensityState ι) : Prop :=
  ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ ρ.matrix = ketBra ψ

theorem ketBra_idempotent {ψ : EuclideanSpace ℂ ι} (unit : ‖ψ‖ = 1) :
    ketBra ψ * ketBra ψ = ketBra ψ := by
  have h : star ⇑ψ ⬝ᵥ ⇑ψ = (1 : ℂ) := by
    rw [dotProduct_comm, ← trace_vecMulVec]
    change (ketBra ψ).trace = 1
    simp [trace_ketBra, unit]
  simp [ketBra, vecMulVec_mul_vecMulVec, h]

def purity (ρ : DensityState ι) : ℝ := expectation ρ ρ.matrix

theorem IsPure.purity_one {ρ : DensityState ι} (h : IsPure ρ) : purity ρ = 1 := by
  obtain ⟨ψ, unit, hψ⟩ := h
  simp [purity, expectation, moment, hψ, ketBra_idempotent unit, trace_ketBra, unit]

variable [DecidableEq ι]

/-- A finite resolution of the identity by pairwise orthogonal projections. -/
abbrev ProjectiveMeasurement := DDF.Physics.QuantumCore.ProjectiveMeasurement

omit [DecidableEq ι] in
/-- Cyclicity writes the Born weight as the trace of a positive compression. -/
theorem projection_probability_nonneg (ρ : DensityState ι) {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hid : P * P = P) : 0 ≤ expectation ρ P := by
  have h := (ρ.positive.mul_mul_conjTranspose_same P).trace_nonneg
  rw [hP.eq, trace_mul_cycle, hid, trace_mul_comm] at h
  exact (Complex.nonneg_iff.mp h).1

variable [Fintype κ]

theorem born_isProbabilityOn (ρ : DensityState ι) (M : ProjectiveMeasurement ι κ) :
    IsProbabilityOn univ (fun k ↦ expectation ρ (M.proj k)) := by
  refine ⟨fun k _ ↦ projection_probability_nonneg ρ (M.hermitian k) (M.idempotent k), ?_⟩
  simp only [expectation, moment, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum,
    M.complete, Matrix.mul_one, ρ.trace_one, Complex.one_re]

theorem born_probability_le_one (ρ : DensityState ι) (M : ProjectiveMeasurement ι κ) (k : κ) :
    expectation ρ (M.proj k) ≤ 1 := (born_isProbabilityOn ρ M).le_one (mem_univ k)

/-! ## Variance and the commutator -/

def centered (ρ : DensityState ι) (A : Observable ι) : Matrix ι ι ℂ :=
  A.matrix - (expectation ρ A.matrix : ℂ) • 1

theorem centered_hermitian (ρ : DensityState ι) (A : Observable ι) :
    (centered ρ A).IsHermitian := by
  apply A.hermitian.sub
  apply isHermitian_one.smul
  simp [IsSelfAdjoint]

def variance (ρ : DensityState ι) (A : Observable ι) : ℝ :=
  expectation ρ (centered ρ A * centered ρ A)

/-- The centered definition agrees with the second moment minus the square of the mean. -/
theorem variance_eq_second_moment (ρ : DensityState ι) (A : Observable ι) :
    variance ρ A = expectation ρ (A.matrix ^ 2) - (expectation ρ A.matrix) ^ 2 := by
  let μ : ℂ := expectation ρ A.matrix
  have expand : centered ρ A * centered ρ A =
      A.matrix ^ 2 - μ • A.matrix - μ • A.matrix + (μ * μ) • 1 := by
    simp only [centered, μ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, sq, mul_smul, smul_sub]
    abel
  have real_mean : (ρ.matrix * A.matrix).trace = μ := (moment_of_hermitian ρ A).symm
  unfold variance expectation moment
  rw [expand]
  simp only [Matrix.mul_add, Matrix.mul_sub, mul_smul_comm, trace_add,
    trace_sub, trace_smul, smul_eq_mul, ρ.trace_one, mul_one, real_mean]
  simp [μ, Complex.mul_re]
  ring

def commutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - B * A

theorem commutator_centered (ρ : DensityState ι) (A B : Observable ι) :
    commutator (centered ρ A) (centered ρ B) = commutator A.matrix B.matrix := by
  simp only [commutator, centered, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_sub, smul_comm (expectation ρ B.matrix : ℂ)
      (expectation ρ A.matrix : ℂ)]
  abel

omit [DecidableEq ι] in
private theorem trace_weighted (ρ : DensityState ι) (A B : Matrix ι ι ℂ) :
    (B * ρ.matrix * Aᴴ).trace = moment ρ (Aᴴ * B) := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rfl

omit [DecidableEq ι] in
/-- Cauchy-Schwarz for the possibly degenerate form induced by a mixed state. -/
theorem moment_cauchy_schwarz (ρ : DensityState ι) (A B : Matrix ι ι ℂ) :
    ‖moment ρ (Aᴴ * B)‖ ^ 2 ≤ expectation ρ (Aᴴ * A) * expectation ρ (Bᴴ * B) := by
  let : SeminormedAddCommGroup (Matrix ι ι ℂ) :=
    ρ.matrix.toMatrixSeminormedAddCommGroup ι ρ.positive
  let : InnerProductSpace ℂ (Matrix ι ι ℂ) := ρ.matrix.toMatrixInnerProductSpace ι ρ.positive
  have h := inner_mul_inner_self_le (𝕜 := ℂ) A B
  rw [norm_inner_symm (𝕜 := ℂ) B A] at h
  change ‖(B * ρ.matrix * Aᴴ).trace‖ * ‖(B * ρ.matrix * Aᴴ).trace‖ ≤
    (A * ρ.matrix * Aᴴ).trace.re * (B * ρ.matrix * Bᴴ).trace.re at h
  simpa only [expectation, trace_weighted, sq] using h

theorem variance_nonneg (ρ : DensityState ι) (A : Observable ι) : 0 ≤ variance ρ A := by
  let X := centered ρ A
  have h := (ρ.positive.mul_mul_conjTranspose_same X).trace_nonneg
  rw [(centered_hermitian ρ A).eq, trace_mul_cycle, trace_mul_comm] at h
  exact (Complex.nonneg_iff.mp h).1

/-- The absolute value is the complex modulus of the commutator moment. -/
theorem robertson_heisenberg (ρ : DensityState ι) (A B : Observable ι) :
    (‖moment ρ (commutator A.matrix B.matrix)‖ / 2) ^ 2 ≤ variance ρ A * variance ρ B := by
  let X := centered ρ A
  let Y := centered ρ B
  have hx : Xᴴ = X := (centered_hermitian ρ A).eq
  have hy : Yᴴ = Y := (centered_hermitian ρ B).eq
  have cs := moment_cauchy_schwarz ρ X Y
  rw [hx, hy] at cs
  have flip : moment ρ (Y * X) = conj (moment ρ (X * Y)) := by
    rw [← moment_adjoint, conjTranspose_mul, hx, hy]
  have diff : moment ρ (commutator A.matrix B.matrix) =
      moment ρ (X * Y) - conj (moment ρ (X * Y)) := by
    rw [← commutator_centered ρ A B, ← flip]
    exact congrArg trace (Matrix.mul_sub ..) |>.trans (trace_sub ..)
  rw [diff]
  apply le_trans _ cs
  apply pow_le_pow_left₀ (by positivity)
  have h := norm_sub_le (moment ρ (X * Y)) (conj (moment ρ (X * Y)))
  rw [Complex.norm_conj] at h
  linarith


/-! ## The qubit Bloch ball -/

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def pauliX : QubitMatrix := !![0, 1; 1, 0]
def pauliY : QubitMatrix := !![0, -Complex.I; Complex.I, 0]
def pauliZ : QubitMatrix := !![1, 0; 0, -1]

/-- Coordinates are oriented so that the lower off-diagonal entry has imaginary part y/2. -/
def bloch (x y z : ℝ) : QubitMatrix :=
  !![⟨(1 + z) / 2, 0⟩, ⟨x / 2, -(y / 2)⟩;
     ⟨x / 2, y / 2⟩, ⟨(1 - z) / 2, 0⟩]

def radiusSq (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2

theorem bloch_pauli (x y z : ℝ) :
    bloch x y z = (1 / 2 : ℂ) •
      (1 + (x : ℂ) • pauliX + (y : ℂ) • pauliY + (z : ℂ) • pauliZ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [bloch, pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.smul_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

theorem bloch_hermitian (x y z : ℝ) : (bloch x y z).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [bloch, conjTranspose_apply]

@[simp] theorem trace_bloch (x y z : ℝ) : (bloch x y z).trace = 1 := by
  apply Complex.ext <;> norm_num [bloch, trace, Fin.sum_univ_two]
  ring

theorem det_bloch (x y z : ℝ) :
    (bloch x y z).det = (((1 - radiusSq x y z) / 4 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [bloch, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im, radiusSq, pow_two] <;> ring

/-- The identity holds as a complex trace even outside the physical ball. -/
theorem trace_bloch_sq (x y z : ℝ) :
    ((bloch x y z) ^ 2).trace = (((1 + radiusSq x y z) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [bloch, sq, trace, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, radiusSq] <;> ring

private theorem eigenvalue_sum_pair {R : QubitMatrix} (h : R.IsHermitian) (ht : R.trace = 1) :
    h.eigenvalues 0 + h.eigenvalues 1 = 1 := by
  rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at ht
  simpa using congrArg Complex.re ht

private theorem eigenvalue_product_pair {R : QubitMatrix} (h : R.IsHermitian) :
    R.det.re = h.eigenvalues 0 * h.eigenvalues 1 := by
  rw [h.det_eq_prod_eigenvalues, Fin.prod_univ_two]
  simp

/-- For a trace-one Hermitian pair, the sum and product of the eigenvalues decide positivity. -/
theorem bloch_posSemidef_iff (x y z : ℝ) :
    (bloch x y z).PosSemidef ↔ radiusSq x y z ≤ 1 := by
  let h := bloch_hermitian x y z
  have hp := eigenvalue_product_pair h
  rw [det_bloch, Complex.ofReal_re] at hp
  have hs := eigenvalue_sum_pair h (trace_bloch ..)
  constructor
  · intro hR
    have hd := (Complex.nonneg_iff.mp hR.det_nonneg).1
    rw [det_bloch, Complex.ofReal_re] at hd
    linarith
  · intro hr
    apply h.posSemidef_iff_eigenvalues_nonneg.mpr
    have hprod : 0 ≤ h.eigenvalues 0 * h.eigenvalues 1 := by linarith
    rcases mul_nonneg_iff.mp hprod with hh | hh
    · intro i
      fin_cases i
      exact hh.1
      exact hh.2
    · linarith [hh.1, hh.2]

def blochState (x y z : ℝ) (h : radiusSq x y z ≤ 1) : DensityState (Fin 2) where
  matrix := bloch x y z
  positive := (bloch_posSemidef_iff ..).2 h
  trace_one := trace_bloch ..

/-- The inverse coordinates are twice the lower off-diagonal entry and the diagonal difference. -/
theorem matrix_eq_bloch (ρ : DensityState (Fin 2)) :
    ρ.matrix = bloch (2 * (ρ.matrix 1 0).re) (2 * (ρ.matrix 1 0).im)
      ((ρ.matrix 0 0).re - (ρ.matrix 1 1).re) := by
  have h := ρ.positive.isHermitian
  have h₀ := congrArg Complex.im (h.apply 0 0)
  have h₁ := congrArg Complex.im (h.apply 1 1)
  have hᵣ := congrArg Complex.re (h.apply 0 1)
  have hᵢ := congrArg Complex.im (h.apply 0 1)
  have ht := congrArg Complex.re ρ.trace_one
  simp [trace, Fin.sum_univ_two] at h₀ h₁ hᵣ hᵢ ht
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [bloch] <;> linarith

theorem exists_bloch (ρ : DensityState (Fin 2)) :
    ∃ x y z : ℝ, radiusSq x y z ≤ 1 ∧ ρ.matrix = bloch x y z := by
  have h := matrix_eq_bloch ρ
  exact ⟨_, _, _, (bloch_posSemidef_iff ..).1 (h ▸ ρ.positive), h⟩

theorem purity_bloch {ρ : DensityState (Fin 2)} {x y z : ℝ} (h : ρ.matrix = bloch x y z) :
    purity ρ = (1 + radiusSq x y z) / 2 := by
  unfold purity expectation moment
  rw [h, ← sq, trace_bloch_sq, Complex.ofReal_re]

theorem qubit_purity_bounds (ρ : DensityState (Fin 2)) : 1 / 2 ≤ purity ρ ∧ purity ρ ≤ 1 := by
  obtain ⟨x, y, z, hball, h⟩ := exists_bloch ρ
  rw [purity_bloch h]
  have h₀ : 0 ≤ radiusSq x y z := by unfold radiusSq; positivity
  constructor <;> linarith

theorem purity_one_iff_radius {ρ : DensityState (Fin 2)} {x y z : ℝ}
    (h : ρ.matrix = bloch x y z) : purity ρ = 1 ↔ radiusSq x y z = 1 := by
  rw [purity_bloch h]
  constructor <;> intro heq <;> linarith

/-- A single unit eigenvalue gives the outer product of the corresponding normalized eigenvector. -/
private theorem ketBra_of_point_spectrum (ρ : DensityState ι) (k : ι)
    (e : ∀ j, ρ.positive.isHermitian.eigenvalues j = if j = k then 1 else 0) : IsPure ρ := by
  let h := ρ.positive.isHermitian
  refine ⟨h.eigenvectorBasis k, h.eigenvectorBasis.orthonormal.1 k, ?_⟩
  calc
    ρ.matrix = _ := h.spectral_theorem
    _ = ketBra (h.eigenvectorBasis k) := by
      rw [Unitary.conjStarAlgAut_apply]
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal, ketBra, e, apply_ite Complex.ofReal, ite_mul, mul_ite,
        Matrix.star_apply, vecMulVec_apply]

/-- At the surface the determinant vanishes and the two eigenvalues are zero and one. -/
theorem qubit_pure_iff_purity_one (ρ : DensityState (Fin 2)) : IsPure ρ ↔ purity ρ = 1 := by
  refine ⟨IsPure.purity_one, fun hp ↦ ?_⟩
  obtain ⟨x, y, z, _, hR⟩ := exists_bloch ρ
  have hr := (purity_one_iff_radius hR).1 hp
  let h := ρ.positive.isHermitian
  have hs := eigenvalue_sum_pair h ρ.trace_one
  have hd := eigenvalue_product_pair h
  have hz : ρ.matrix.det.re = 0 := by rw [hR, det_bloch, hr]; norm_num
  have hp₀ := mul_eq_zero.mp (hd.symm.trans hz)
  rcases hp₀ with h₀ | h₁
  · apply ketBra_of_point_spectrum ρ 1
    intro j
    fin_cases j <;> simp <;> change h.eigenvalues _ = _ <;> linarith
  · apply ketBra_of_point_spectrum ρ 0
    intro j
    fin_cases j <;> simp <;> change h.eigenvalues _ = _ <;> linarith

theorem pure_iff_radius {ρ : DensityState (Fin 2)} {x y z : ℝ} (h : ρ.matrix = bloch x y z) :
    IsPure ρ ↔ radiusSq x y z = 1 :=
  (qubit_pure_iff_purity_one ρ).trans (purity_one_iff_radius h)


/-! ## Measurements and explicit states -/

/-- Measuring the coordinate lines gives a projection-valued measurement in any dimension. -/
def coordinateMeasurement (ι : Type*) [Fintype ι] [DecidableEq ι] : ProjectiveMeasurement ι ι where
  proj i := Matrix.single i i 1
  hermitian i := by simp [Matrix.IsHermitian]
  idempotent i := by simp
  orthogonal i j hij := by simp [hij]
  complete := Matrix.sum_single_one

theorem coordinate_probability (ρ : DensityState ι) (i : ι) :
    expectation ρ ((coordinateMeasurement ι).proj i) = (ρ.matrix i i).re := by
  simp [expectation, moment, coordinateMeasurement, trace_mul_single]

/-- For a pure state the coordinate Born law is squared amplitude. -/
theorem coordinate_probability_pure (ψ : EuclideanSpace ℂ ι) (unit : ‖ψ‖ = 1) (i : ι) :
    expectation (pureState ψ unit) ((coordinateMeasurement ι).proj i) = ‖ψ i‖ ^ 2 := by
  rw [coordinate_probability, ← Complex.normSq_eq_norm_sq]
  change (ψ i * conj (ψ i)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

def maximallyMixed : DensityState (Fin 2) := blochState 0 0 0 (by norm_num [radiusSq])

def spinPlusX : DensityState (Fin 2) := blochState 1 0 0 (by norm_num [radiusSq])

def spinPlusZ : DensityState (Fin 2) := blochState 0 0 1 (by norm_num [radiusSq])

/-- An explicit normalized amplitude vector for the north pole. -/
theorem spinPlusZ_ket :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 ∧
      spinPlusZ.matrix = ketBra (EuclideanSpace.single 0 1) := by
  constructor
  · simp
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [spinPlusZ, blochState, bloch, ketBra, vecMulVec_apply, PiLp.single_apply] <;> rfl

theorem maximallyMixed_purity : purity maximallyMixed = 1 / 2 := by
  rw [purity_bloch (show maximallyMixed.matrix = bloch 0 0 0 from rfl)]
  norm_num [radiusSq]

theorem spinPlusX_pure : IsPure spinPlusX :=
  (pure_iff_radius (show spinPlusX.matrix = bloch 1 0 0 from rfl)).2 (by norm_num [radiusSq])

/-- Even the full distribution of one basis measurement can coincide for a pure and a mixed state. -/
theorem coordinate_laws_coincide (i : Fin 2) :
    expectation spinPlusX ((coordinateMeasurement _).proj i) =
      expectation maximallyMixed ((coordinateMeasurement _).proj i) := by
  have diagonal_agreement (x y u v z : ℝ) (j : Fin 2) :
      bloch x y z j j = bloch u v z j j := by fin_cases j <;> rfl
  calc
    _ = (spinPlusX.matrix i i).re := coordinate_probability _ _
    _ = (maximallyMixed.matrix i i).re := congrArg Complex.re (diagonal_agreement 1 0 0 0 0 i)
    _ = _ := (coordinate_probability _ _).symm

/-- No predicate of a single coordinate distribution recognizes all pure qubits. -/
theorem purity_undetectable_from_coordinate_law :
    ¬ ∃ S : Set (Fin 2 → ℝ), {ρ : DensityState (Fin 2) | IsPure ρ} =
      (fun ρ i ↦ expectation ρ ((coordinateMeasurement _).proj i)) ⁻¹' S := by
  intro decoded
  let law (ρ : DensityState (Fin 2)) := fun i ↦ expectation ρ ((coordinateMeasurement _).proj i)
  have fiber := (DDF.Reality.TruthEncounterAndEpistemicLight.truth_recoverable_iff_constant_on_fibers
    law {ρ | IsPure ρ}).mp decoded spinPlusX maximallyMixed (funext coordinate_laws_coincide)
  have h := IsPure.purity_one (ρ := maximallyMixed) (fiber.mp spinPlusX_pure)
  rw [maximallyMixed_purity] at h
  norm_num at h

/-- A Hermitian trace-one matrix beyond the north pole assigns negative weight to outcome one. -/
theorem outside_ball_counterexample :
    (bloch 0 0 2).IsHermitian ∧ (bloch 0 0 2).trace = 1 ∧
      ¬ (bloch 0 0 2).PosSemidef ∧
      ((bloch 0 0 2 * (coordinateMeasurement _).proj 1).trace).re = -(1 / 2) := by
  refine ⟨bloch_hermitian .., trace_bloch .., ?_, ?_⟩
  · rw [bloch_posSemidef_iff]
    norm_num [radiusSq]
  · change ((bloch 0 0 2 * Matrix.single 1 1 1).trace).re = _
    rw [trace_mul_single]
    norm_num [bloch]

def spinX : Observable (Fin 2) where
  matrix := pauliX
  hermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, conjTranspose_apply]

def spinY : Observable (Fin 2) where
  matrix := pauliY
  hermitian := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pauliY, conjTranspose_apply]

/-- A polarized qubit realizes both unit variances and the nonzero commutator moment 2i. -/
theorem pauli_saturation :
    variance spinPlusZ spinX = 1 ∧ variance spinPlusZ spinY = 1 ∧
      moment spinPlusZ (commutator pauliX pauliY) = 2 * Complex.I := by
  norm_num [spinPlusZ, blochState, bloch, spinX, spinY, pauliX, pauliY, variance,
    expectation, centered, moment, commutator, trace, Fin.sum_univ_two, Matrix.mul_apply]
  change 1 * (Complex.I + Complex.I) + 0 * (-Complex.I - Complex.I) = 2 * Complex.I
  ring

end

end DDF.Physics.QuantumStatesAndObservables
