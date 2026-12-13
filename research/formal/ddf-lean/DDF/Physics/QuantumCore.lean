import DDF.Foundations.InformationAndCoding
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Shared finite-dimensional quantum state, measurement, and partial-trace core

Provides one canonical finite-dimensional density operator structure (`Density`),
its Born expectation functional (`Density.expect`) with linearity and variance
inequality (`Density.born_variance`), unitary evolution (`IsUnitary`, `evolve`,
`Density.evolved`, `Density.evolutionEquiv`), spectral von Neumann entropy in bits
(`Density.entropyBits`), finite POVMs and projective measurements (`POVM`,
`ProjectiveMeasurement`, `ProjectiveMeasurement.toPOVM`), and partial trace
(`partialTrace`, `Density.reduced`, `Density.expect_kronecker_one`).
-/

namespace DDF.Physics.QuantumCore

open Finset Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix
open DDF.Foundations.InformationAndCoding

noncomputable section

/-- Complex matrix operator in a chosen finite basis. -/
abbrev Operator (S : Type*) := Matrix S S ℂ

/-- A positive semidefinite complex matrix of unit trace on a finite basis. -/
@[ext] structure Density (ι : Type*) [Fintype ι] where
  matrix : Matrix ι ι ℂ
  positive : matrix.PosSemidef
  trace_one : matrix.trace = 1

/-- A finite positive operator valued measurement on the space indexed by `ι`. -/
structure POVM (ι A : Type*) [DecidableEq ι] [Fintype A] where
  effect : A → Matrix ι ι ℂ
  positive : ∀ a, (effect a).PosSemidef
  complete : ∑ a, effect a = 1

/-- A finite resolution of the identity by pairwise orthogonal projections. -/
structure ProjectiveMeasurement (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  proj : κ → Matrix ι ι ℂ
  hermitian : ∀ k, (proj k).IsHermitian
  idempotent : ∀ k, proj k * proj k = proj k
  orthogonal : ∀ i j, i ≠ j → proj i * proj j = 0
  complete : ∑ k, proj k = 1

/-- Every finite projective measurement induces a POVM whose effects are its projections. -/
def ProjectiveMeasurement.toPOVM {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : ProjectiveMeasurement ι κ) : POVM ι κ where
  effect := M.proj
  positive k := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (M.proj k)
    rwa [(M.hermitian k).eq, M.idempotent k] at h
  complete := M.complete

section DensityExpectation

variable {ι : Type*} [Fintype ι]

theorem Density.hermitian (ρ : Density ι) : ρ.matrixᴴ = ρ.matrix :=
  ρ.positive.isHermitian.eq

/-- Born expectation of an operator in a density state. -/
def Density.expect (ρ : Density ι) (T : Matrix ι ι ℂ) : ℝ :=
  (ρ.matrix * T).trace.re

/-- Trace cyclicity writes the expectation of a positive effect as the trace of
a positive matrix. The state and the effect need not commute. -/
theorem Density.expect_nonneg (ρ : Density ι) {T : Matrix ι ι ℂ} (hT : T.PosSemidef) :
    0 ≤ ρ.expect T := by
  classical
  open scoped MatrixOrder in
    obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.positive.nonneg
  unfold Density.expect
  rw [hD, Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hT.mul_mul_conjTranspose_same D).trace_nonneg).1

/-- Finite coarse graining commutes with taking a Born expectation. -/
theorem Density.expect_sum {I : Type*} [Fintype I] (ρ : Density ι) (f : I → Matrix ι ι ℂ) :
    ρ.expect (∑ i, f i) = ∑ i, ρ.expect (f i) := by
  simp only [Density.expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem Density.expect_add (ρ : Density ι) (M N : Matrix ι ι ℂ) :
    ρ.expect (M + N) = ρ.expect M + ρ.expect N := by
  simp [Density.expect, mul_add]

theorem Density.expect_sub (ρ : Density ι) (M N : Matrix ι ι ℂ) :
    ρ.expect (M - N) = ρ.expect M - ρ.expect N := by
  simp [Density.expect, mul_sub]

theorem Density.expect_smul (ρ : Density ι) (k : ℝ) (M : Matrix ι ι ℂ) :
    ρ.expect (k • M) = k * ρ.expect M := by
  simp [Density.expect, trace_smul, Complex.real_smul]

theorem Density.expect_one [DecidableEq ι] (ρ : Density ι) : ρ.expect 1 = 1 := by
  simp [Density.expect, ρ.trace_one]

/-- Nonnegativity of Born variance for any Hermitian operator, via centering before squaring. -/
theorem Density.born_variance [DecidableEq ι] (ρ : Density ι) (M : Matrix ι ι ℂ)
    (h : M.IsHermitian) :
    ρ.expect M ^ 2 ≤ ρ.expect (M * M) := by
  let m := ρ.expect M
  let D := M - m • (1 : Matrix ι ι ℂ)
  have hD : Dᴴ = D := by simp [D, conjTranspose_sub, conjTranspose_smul, h.eq]
  have pos := ρ.expect_nonneg (posSemidef_conjTranspose_mul_self D)
  rw [hD] at pos
  simp only [D, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    Density.expect_sub, Density.expect_smul, Density.expect_one, m] at pos
  nlinarith

end DensityExpectation

section UnitaryEvolution

variable {S : Type*} [Fintype S] [DecidableEq S]

def IsUnitary (U : Operator S) : Prop := Uᴴ * U = 1

omit [DecidableEq S] in
def evolve (U A : Operator S) : Operator S := U * A * Uᴴ

/-- Cyclicity removes the change of basis from every trace moment. -/
theorem trace_power_evolve {U : Operator S} (hU : IsUnitary U) (A : Operator S) (n : ℕ) :
    ((evolve U A) ^ n).trace = (A ^ n).trace := by
  rw [evolve, Matrix.trace_mul_pow_comm, ← mul_assoc, (show Uᴴ * U = 1 from hU), one_mul]

/-- Reversing the joint dynamics recovers every matrix entry, including its phase. -/
theorem undo_evolution {U : Operator S} (hU : IsUnitary U) (A : Operator S) :
    evolve Uᴴ (evolve U A) = A := by
  simp only [evolve, conjTranspose_conjTranspose, ← mul_assoc]
  simp only [show Uᴴ * U = 1 from hU, one_mul, mul_assoc, one_mul, mul_one]

def Density.evolved (ρ : Density S) (U : Operator S) (hU : IsUnitary U) : Density S where
  matrix := evolve U ρ.matrix
  positive := ρ.positive.mul_mul_conjTranspose_same U
  trace_one := by simpa [ρ.trace_one] using trace_power_evolve hU ρ.matrix 1

/-- Joint evolution is a bijection of physical states with inverse given by the adjoint. -/
def Density.evolutionEquiv {U : Operator S} (hU : IsUnitary U) : Density S ≃ Density S :=
  let back : IsUnitary Uᴴ := by
    simpa only [IsUnitary, conjTranspose_conjTranspose] using (mul_eq_one_comm.mp hU)
  { toFun := fun ρ ↦ ρ.evolved U hU
    invFun := fun ρ ↦ ρ.evolved Uᴴ back
    left_inv := fun ρ ↦ Density.ext (undo_evolution hU ρ.matrix)
    right_inv := fun ρ ↦ Density.ext (by
      change evolve U (evolve Uᴴ ρ.matrix) = ρ.matrix
      simpa only [conjTranspose_conjTranspose] using undo_evolution back ρ.matrix) }

/-- Von Neumann entropy evaluated on the eigenvalues with multiplicity, in bits. -/
def Density.entropyBits (ρ : Density S) : ℝ := entropy univ ρ.positive.isHermitian.eigenvalues

theorem Density.entropyBits_evolved (ρ : Density S) {U : Operator S} (hU : IsUnitary U) :
    (ρ.evolved U hU).entropyBits = ρ.entropyBits := by
  apply congrArg (entropy univ)
  apply ((ρ.evolved U hU).positive.isHermitian.eigenvalues_eq_eigenvalues_iff
    ρ.positive.isHermitian).2
  change (U * ρ.matrix * Uᴴ).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, (show Uᴴ * U = 1 from hU), one_mul]

end UnitaryEvolution

section PartialTrace

variable {S E : Type*}

/-- Sum the diagonal environment blocks, retaining both system indices. -/
def partialTrace [Fintype E] (A : Operator (S × E)) : Operator S :=
  ∑ e : E, A.submatrix (fun s ↦ (s, e)) (fun s ↦ (s, e))

theorem partialTrace_apply [Fintype E] (A : Operator (S × E)) (i j : S) :
    partialTrace A i j = ∑ e, A (i, e) (j, e) := by
  simp [partialTrace, Matrix.sum_apply, submatrix_apply]

theorem trace_partialTrace [Fintype S] [Fintype E] (A : Operator (S × E)) :
    (partialTrace A).trace = A.trace := by
  simp [Matrix.trace, Matrix.diag, partialTrace_apply, Fintype.sum_prod_type]

def Density.reduced [Fintype S] [Fintype E] (ρ : Density (S × E)) : Density S where
  matrix := partialTrace ρ.matrix
  positive := Matrix.posSemidef_sum univ fun e _ ↦ ρ.positive.submatrix (fun s ↦ (s, e))
  trace_one := (trace_partialTrace ρ.matrix).trans ρ.trace_one

/-- Tracing a bipartite operator against a local operator tensored with the right identity
equals tracing the reduced operator against that local operator. -/
theorem trace_mul_kronecker_one [Fintype S] [Fintype E] [DecidableEq E]
    (A : Operator (S × E)) (T : Operator S) :
    (A * (T ⊗ₖ (1 : Operator E))).trace = (partialTrace A * T).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, partialTrace_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ e : E, ∑ j : S, ∑ f : E, A (i, e) (j, f) * (T j i * (1 : Operator E) f e)
        = ∑ e : E, ∑ j : S, A (i, e) (j, e) * T j i := by
          refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single e]
          · simp
          · intro f _ hfe
            simp [Matrix.one_apply_ne hfe]
          · intro he
            exact absurd (Finset.mem_univ e) he
    _ = ∑ j : S, ∑ e : E, A (i, e) (j, e) * T j i := Finset.sum_comm

/-- The Born expectation of a local operator tensored with the right identity equals
the Born expectation of that local operator in the reduced density state. -/
theorem Density.expect_kronecker_one [Fintype S] [Fintype E] [DecidableEq E]
    (ρ : Density (S × E)) (T : Operator S) :
    ρ.expect (T ⊗ₖ (1 : Operator E)) = ρ.reduced.expect T :=
  congrArg Complex.re (trace_mul_kronecker_one ρ.matrix T)

end PartialTrace

end

end DDF.Physics.QuantumCore
