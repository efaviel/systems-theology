import DDF.Physics.QuantumStatesAndObservables
import Mathlib

/-!
# Hilbert-Schmidt bounds and pinching by orthogonal projections

The trace pairing is the Euclidean inner product of vectorized matrices.
For a positive input, the quadratic form supplies a second geometry, possibly
degenerate. In this geometry the vectors in the pinching estimate are the
projected components of a single test vector. Their pairwise discrepancies
measure the entire deficit, including for singular inputs.
-/

namespace DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds

open Matrix Finset
open DDF.Physics.QuantumStatesAndObservables
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

variable {m n k : ℕ}

section HilbertSchmidt

/-- Column stacking with the Euclidean norm on the space of entries. -/
private def entries (A : Matrix (Fin m) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n × Fin m) :=
  WithLp.toLp 2 A.vec

private theorem inner_entries (A B : Matrix (Fin m) (Fin n) ℂ) :
    inner ℂ (entries A) (entries B) = (Aᴴ * B).trace := by
  rw [entries, entries, EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_vec_dotProduct_vec]

private theorem entries_norm_sq (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖entries A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [← inner_entries, @norm_sq_eq_re_inner ℂ, RCLike.re_eq_complex_re]

/-- Squared Hilbert-Schmidt Cauchy-Schwarz, also for rectangular matrices. -/
theorem hilbertSchmidt_cauchySchwarz (A B : Matrix (Fin m) (Fin n) ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  rw [← inner_entries, ← entries_norm_sq, ← entries_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The complex-order formulation retains the Gram traces themselves. -/
theorem hilbertSchmidt_trace_bound (A B : Matrix (Fin m) (Fin n) ℂ) :
    (↑(‖(Aᴴ * B).trace‖ ^ 2) : ℂ) ≤ (Aᴴ * A).trace * (Bᴴ * B).trace := by
  have gram (X : Matrix (Fin m) (Fin n) ℂ) :
      ((Xᴴ * X).trace.re : ℂ) = (Xᴴ * X).trace := by
    rw [← inner_entries, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [← gram A, ← gram B, ← Complex.ofReal_mul]
  exact_mod_cast hilbertSchmidt_cauchySchwarz A B

/-- Equality includes either zero matrix and all complex scalar multiples. -/
theorem hilbertSchmidt_eq_iff (A B : Matrix (Fin m) (Fin n) ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 = (Aᴴ * A).trace.re * (Bᴴ * B).trace.re ↔
      A = 0 ∨ ∃ c : ℂ, B = c • A := by
  rw [← inner_entries, ← entries_norm_sq, ← entries_norm_sq, ← mul_pow,
    sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have criterion := (norm_inner_eq_norm_tfae ℂ (entries A) (entries B)).out 1 3
  refine criterion.trans ?_
  change (entries A = 0 ∨ ∃ c : ℂ, entries B = c • entries A) ↔ _
  have hz : entries A = 0 ↔ A = 0 := by
    simp only [entries, WithLp.toLp_eq_zero, vec_eq_zero_iff]
  have hs (c : ℂ) : entries B = c • entries A ↔ B = c • A := by
    rw [entries, entries, ← WithLp.toLp_smul, (WithLp.toLp_injective 2).eq_iff,
      ← vec_smul, vec_inj]
  simp only [hz, hs]

end HilbertSchmidt

abbrev Operator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable (P : ProjectiveMeasurement (Fin n) (Fin k))

/-- Compress the matrix to each diagonal block of the measurement. -/
def pinch (A : Operator n) : Operator n := ∑ i, P.proj i * A * P.proj i

/-- Each compression contributes exactly one copy of its diagonal trace. -/
theorem trace_pinch (A : Operator n) : (pinch P A).trace = A.trace := by
  unfold pinch
  rw [trace_sum]
  simp_rw [trace_mul_cycle (P.proj _) A, P.idempotent]
  rw [← trace_sum, ← Matrix.sum_mul, P.complete, Matrix.one_mul]

theorem pinch_posSemidef {ρ : Operator n} (hρ : ρ.PosSemidef) :
    (pinch P ρ).PosSemidef := by
  apply posSemidef_sum
  intro i _
  simpa only [(P.hermitian i).eq] using hρ.mul_mul_conjTranspose_same (P.proj i)

/-- A pinched density matrix again has unit trace and is positive. -/
def pinchedState (ρ : DensityState (Fin n)) : DensityState (Fin n) where
  matrix := pinch P ρ.matrix
  positive := pinch_posSemidef P ρ.positive
  trace_one := (trace_pinch P _).trans ρ.trace_one

/-- Left multiplication recovers the selected diagonal block. -/
theorem proj_mul_pinch (A : Operator n) (i : Fin k) :
    P.proj i * pinch P A = P.proj i * A * P.proj i := by
  unfold pinch
  rw [Matrix.mul_sum, Fintype.sum_eq_single i]
  · simp only [← Matrix.mul_assoc, P.idempotent]
  · intro j hji
    simp only [← Matrix.mul_assoc, P.orthogonal i j hji.symm, Matrix.zero_mul]

/-- The same block is obtained by multiplication on the right. -/
theorem pinch_mul_proj (A : Operator n) (i : Fin k) :
    pinch P A * P.proj i = P.proj i * A * P.proj i := by
  unfold pinch
  rw [Matrix.sum_mul, Fintype.sum_eq_single i]
  · rw [Matrix.mul_assoc (P.proj i * A), P.idempotent]
  · intro j hji
    rw [Matrix.mul_assoc (P.proj j * A), P.orthogonal j i hji, Matrix.mul_zero]

theorem pinch_commutes (A : Operator n) (i : Fin k) :
    Commute (P.proj i) (pinch P A) :=
  (proj_mul_pinch P A i).trans (pinch_mul_proj P A i).symm

/-- Pinching fixes precisely the common commutant of the projections. -/
theorem pinch_eq_self_iff (A : Operator n) :
    pinch P A = A ↔ ∀ i, Commute (P.proj i) A := by
  constructor
  · intro h i
    exact h ▸ pinch_commutes P A i
  · intro h
    unfold pinch
    simp_rw [(h _).eq, Matrix.mul_assoc, P.idempotent]
    rw [← Matrix.mul_sum, P.complete, Matrix.mul_one]

theorem pinch_idempotent (A : Operator n) : pinch P (pinch P A) = pinch P A :=
  (pinch_eq_self_iff P _).2 (pinch_commutes P A)

section TraceGeometry

theorem pinch_sub (A B : Operator n) : pinch P (A - B) = pinch P A - pinch P B := by
  simp only [pinch, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]

theorem pinch_conjTranspose (A : Operator n) : pinch P Aᴴ = (pinch P A)ᴴ := by
  simp only [pinch, conjTranspose_sum, conjTranspose_mul, (P.hermitian _).eq, Matrix.mul_assoc]

/-- Cyclicity of trace transfers pinching between the two arguments of the trace pairing. -/
theorem trace_pinch_mul (A B : Operator n) :
    (pinch P A * B).trace = (A * pinch P B).trace := by
  simp only [pinch, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (P.proj i * (A * P.proj i * B)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A * P.proj i * B) * P.proj i).trace := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The discarded part pairs to zero with every matrix in the common commutant. -/
theorem trace_residual_orthogonal (A B : Operator n) (hB : pinch P B = B) :
    ((A - pinch P A)ᴴ * B).trace = 0 := by
  rw [conjTranspose_sub, Matrix.sub_mul, trace_sub, ← pinch_conjTranspose, trace_pinch_mul,
    hB, sub_self]

/-- Among block-diagonal approximants, the excess squared Frobenius error is
exactly the squared distance from the pinched matrix. -/
theorem frobenius_pythagoras (A B : Operator n) (hB : pinch P B = B) :
    ((A - B)ᴴ * (A - B)).trace.re =
      ((A - pinch P A)ᴴ * (A - pinch P A)).trace.re +
        ((pinch P A - B)ᴴ * (pinch P A - B)).trace.re := by
  let R := A - pinch P A
  let D := pinch P A - B
  have fixedD : pinch P D = D := by simp only [D, pinch_sub, pinch_idempotent, hB]
  have orthogonal : inner ℂ (entries R) (entries D) = 0 := by
    rw [inner_entries]
    exact trace_residual_orthogonal P A D fixedD
  have decomposition : entries (A - B) = entries R + entries D := by
    rw [show A - B = R + D by dsimp [R, D]; abel]
    simp only [entries, vec_add, WithLp.toLp_add]
  change _ = (Rᴴ * R).trace.re + (Dᴴ * D).trace.re
  rw [← entries_norm_sq, ← entries_norm_sq, ← entries_norm_sq, decomposition,
    @norm_add_sq ℂ, orthogonal]
  simp

end TraceGeometry

/-- The double sum of pairwise block differences gives twice the operator deficit.
This identity is algebraic and holds for every complex input. -/
theorem pinching_pairwise_identity (A : Operator n) :
    ∑ i, ∑ j, (P.proj i - P.proj j) * A * (P.proj i - P.proj j) =
      2 • (k • pinch P A - A) := by
  have diagonalSum : ∑ i, ∑ _j : Fin k, P.proj i * A * P.proj i = k • pinch P A := by
    simp only [sum_const, card_univ, Fintype.card_fin, pinch, Finset.smul_sum]
  have diagonalSum' : ∑ _i : Fin k, ∑ j, P.proj j * A * P.proj j = k • pinch P A :=
    Finset.sum_comm.trans diagonalSum
  have crossSum : ∑ i, ∑ j, P.proj i * A * P.proj j = A := by
    simp_rw [← Matrix.mul_sum, P.complete, Matrix.mul_one]
    rw [← Matrix.sum_mul, P.complete, Matrix.one_mul]
  have crossSum' : ∑ i, ∑ j, P.proj j * A * P.proj i = A :=
    Finset.sum_comm.trans crossSum
  simp only [Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib,
    diagonalSum, diagonalSum', crossSum, crossSum']
  abel

/-- The real quadratic form of a complex matrix. -/
def quadratic (A : Operator n) (v : Fin n → ℂ) : ℝ := (star v ⬝ᵥ A.mulVec v).re

private theorem quadratic_compress (A Q : Operator n) (hQ : Q.IsHermitian) (v : Fin n → ℂ) :
    quadratic (Q * A * Q) v = quadratic A (Q *ᵥ v) := by
  unfold quadratic
  rw [star_mulVec, hQ.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem quadratic_pinch (A : Operator n) (v : Fin n → ℂ) :
    quadratic (pinch P A) v = ∑ i, quadratic A (P.proj i *ᵥ v) := by
  unfold pinch
  simp only [quadratic, sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ quadratic_compress A _ (P.hermitian i) v

private theorem sum_projected (v : Fin n → ℂ) : ∑ i, P.proj i *ᵥ v = v := by
  rw [← sum_mulVec, P.complete, one_mulVec]

section Seminorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Triangle inequality and Cauchy-Schwarz against one on the contributing indices. -/
private theorem norm_sum_sq_bound (s : Finset (Fin k)) (x : Fin k → E)
    (hx : ∀ i ∉ s, x i = 0) :
    ‖∑ i, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
  have restrictSum := Finset.sum_subset (subset_univ s) (fun i _ hi ↦ hx i hi)
  have restrictEnergy := Finset.sum_subset (f := fun i ↦ ‖x i‖ ^ 2) (subset_univ s)
    (fun i _ hi ↦ by simp [hx i hi])
  rw [← restrictSum, ← restrictEnergy]
  calc
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq s (fun _ : Fin k ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)

end Seminorm

/-- A Gram factor represents the input seminorm in ordinary Euclidean space. -/
private def gramImage (C : Operator n) (w : Fin n → ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (C *ᵥ w)

private theorem gramImage_norm_sq (C : Operator n) (w : Fin n → ℂ) :
    ‖gramImage C w‖ ^ 2 = quadratic (Cᴴ * C) w := by
  rw [@norm_sq_eq_re_inner ℂ, RCLike.re_eq_complex_re, gramImage,
    EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec]
  rfl

private theorem sum_gramImage_projected (C : Operator n) (v : Fin n → ℂ) :
    ∑ i, gramImage C (P.proj i *ᵥ v) = gramImage C v := by
  simp only [gramImage, ← WithLp.toLp_sum, ← mulVec_sum, sum_projected]

/-- Direct Cauchy-Schwarz on the projected components in the input seminorm. -/
theorem hayashi_pinching_quadratic {ρ : Operator n} (hρ : ρ.PosSemidef) (v : Fin n → ℂ) :
    (star v ⬝ᵥ ρ.mulVec v).re ≤ (k : ℝ) * (star v ⬝ᵥ (pinch P ρ).mulVec v).re := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  change ρ = Cᴴ * C at hC
  change quadratic ρ v ≤ (k : ℝ) * quadratic (pinch P ρ) v
  simpa only [hC, sum_gramImage_projected, gramImage_norm_sq, quadratic_pinch,
    card_univ, Fintype.card_fin] using
    norm_sum_sq_bound univ (fun i ↦ gramImage C (P.proj i *ᵥ v)) (by simp)

/-- The matrix inequality in the Loewner order, with a real scalar coefficient. -/
theorem hayashi_pinching {ρ : Operator n} (hρ : ρ.PosSemidef) :
    ρ ≤ (k : ℝ) • pinch P ρ := by
  apply Matrix.le_iff.mpr
  apply (posSemidef_iff_quadratic _).2
  refine ⟨((pinch_posSemidef P hρ).isHermitian.smul (by simp [IsSelfAdjoint])).sub
    hρ.isHermitian, fun v ↦ ?_⟩
  have h := hayashi_pinching_quadratic P hρ v
  simpa only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, sub_nonneg] using h

private theorem quadratic_sum {ι : Type*} [Fintype ι] (A : ι → Operator n) (v : Fin n → ℂ) :
    quadratic (∑ i, A i) v = ∑ i, quadratic (A i) v := by
  simp only [quadratic, sum_mulVec, dotProduct_sum, Complex.re_sum]

private theorem quadratic_nsmul (r : ℕ) (A : Operator n) (v : Fin n → ℂ) :
    quadratic (r • A) v = (r : ℝ) * quadratic A v := by
  unfold quadratic
  rw [smul_mulVec, dotProduct_smul, nsmul_eq_mul]
  simp [Complex.mul_re]

/-- Twice the scalar deficit is the sum of the energies of all ordered block differences. -/
theorem pinching_deficit_identity (A : Operator n) (v : Fin n → ℂ) :
    ∑ i, ∑ j, quadratic A (P.proj i *ᵥ v - P.proj j *ᵥ v) =
      2 * ((k : ℝ) * quadratic (pinch P A) v - quadratic A v) := by
  have h := congrArg (fun B ↦ quadratic B v) (pinching_pairwise_identity P A)
  have hdiff (i j : Fin k) := (P.hermitian i).sub (P.hermitian j)
  have hsub (B D : Operator n) : quadratic (B - D) v = quadratic B v - quadratic D v := by
    simp only [quadratic, sub_mulVec, dotProduct_sub, Complex.sub_re]
  simpa only [quadratic_sum, quadratic_compress _ _ (hdiff _ _), sub_mulVec, quadratic_nsmul,
    Nat.cast_ofNat, hsub] using h

/-- For a positive input, zero real energy detects its kernel. -/
theorem quadratic_eq_zero_iff {ρ : Operator n} (hρ : ρ.PosSemidef) (v : Fin n → ℂ) :
    quadratic ρ v = 0 ↔ ρ *ᵥ v = 0 := by
  rw [← hρ.dotProduct_mulVec_zero_iff]
  constructor
  · intro h
    apply Complex.ext
    · exact h
    · exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).2.symm
  · exact congrArg Complex.re

/-- The blocks of the test vector that survive application of the positive input. -/
def activeBlocks (ρ : Operator n) (v : Fin n → ℂ) : Finset (Fin k) :=
  univ.filter fun i ↦ ρ *ᵥ (P.proj i *ᵥ v) ≠ 0

/-- Only the projected components outside the kernel are needed in Cauchy-Schwarz.
The effective coefficient is allowed to vanish when every component lies in the kernel. -/
theorem hayashi_pinching_activeBlocks {ρ : Operator n} (hρ : ρ.PosSemidef) (v : Fin n → ℂ) :
    quadratic ρ v ≤ ((activeBlocks P ρ v).card : ℝ) * quadratic (pinch P ρ) v := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  change ρ = Cᴴ * C at hC
  have hx (i : Fin k) (hi : i ∉ activeBlocks P ρ v) : gramImage C (P.proj i *ᵥ v) = 0 := by
    have hker : ρ *ᵥ (P.proj i *ᵥ v) = 0 := by simpa [activeBlocks] using hi
    have hz := (quadratic_eq_zero_iff hρ _).2 hker
    rw [hC, ← gramImage_norm_sq] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  simpa only [hC, sum_gramImage_projected, gramImage_norm_sq, quadratic_pinch] using
    norm_sum_sq_bound (activeBlocks P ρ v) (fun i ↦ gramImage C (P.proj i *ᵥ v)) hx

/-- Equality on a test vector means that all projected components agree modulo the kernel. -/
theorem hayashi_pinching_eq_iff {ρ : Operator n} (hρ : ρ.PosSemidef) (v : Fin n → ℂ) :
    quadratic ρ v = (k : ℝ) * quadratic (pinch P ρ) v ↔
      ∀ i j, ρ *ᵥ (P.proj i *ᵥ v) = ρ *ᵥ (P.proj j *ᵥ v) := by
  let d (i j : Fin k) := quadratic ρ (P.proj i *ᵥ v - P.proj j *ᵥ v)
  have hd (i j) : 0 ≤ d i j := hρ.re_dotProduct_nonneg _
  have hsum : (∑ i, ∑ j, d i j) = 0 ↔ ∀ i j, d i j = 0 := by
    simp only [sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ hd i j)),
      sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd _ j), mem_univ, forall_const]
  have gap := pinching_deficit_identity P ρ v
  change (∑ i, ∑ j, d i j) = _ at gap
  have hz : ∀ i j, d i j = 0 ↔ ρ *ᵥ (P.proj i *ᵥ v) = ρ *ᵥ (P.proj j *ᵥ v) := by
    intro i j
    dsimp only [d]
    rw [quadratic_eq_zero_iff hρ, mulVec_sub, sub_eq_zero]
  rw [← show (∀ i j, d i j = 0) ↔ _ from forall_congr' fun i ↦ forall_congr' (hz i),
    ← hsum, gap]
  constructor <;> intro h <;> linarith

/-- With at least two outcomes, a positive definite input has strict inequality at
every nonzero vector, even though singular inputs can attain the universal coefficient. -/
theorem hayashi_pinching_strict (hk : 2 ≤ k) {ρ : Operator n} (hρ : ρ.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    quadratic ρ v < (k : ℝ) * quadratic (pinch P ρ) v := by
  refine lt_of_le_of_ne (hayashi_pinching_quadratic P hρ.posSemidef v) ?_
  intro heq
  have equalBlocks := (hayashi_pinching_eq_iff P hρ.posSemidef v).1 heq
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have zeroBlock (i : Fin k) : P.proj i *ᵥ v = 0 := by
    obtain ⟨j, hji⟩ := exists_ne i
    have h := congrArg (P.proj i).mulVec (hρ.mulVec_injective (equalBlocks i j))
    simpa only [mulVec_mulVec, P.idempotent, P.orthogonal i j hji.symm, zero_mulVec] using h
  apply hv
  rw [← sum_projected P v]
  simp only [zeroBlock, sum_const_zero]

section Optimality

/-- Measurement in the coordinate basis, with one rank-one projection per outcome. -/
def coordinateMeasurement (k : ℕ) : ProjectiveMeasurement (Fin k) (Fin k) where
  proj i := Matrix.single i i 1
  hermitian i := by simp [IsHermitian]
  idempotent i := by simp
  orthogonal i j hij := by simp [hij]
  complete := Matrix.sum_single_one

/-- Coordinate pinching discards precisely the off-diagonal entries. -/
theorem coordinate_pinch (A : Operator k) :
    pinch (coordinateMeasurement k) A = diagonal A.diag := by
  simp only [pinch, coordinateMeasurement, single_mul_mul_single, one_mul, mul_one]
  exact sum_single_eq_diagonal _

/-- The outer product of the all-ones column, without trace normalization. -/
def coherentMatrix (k : ℕ) : Operator k := vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)

theorem coherentMatrix_posSemidef (k : ℕ) : (coherentMatrix k).PosSemidef := by
  have h : star (fun _ : Fin k ↦ (1 : ℂ)) = fun _ ↦ 1 := by ext; simp
  simpa only [coherentMatrix, h] using posSemidef_vecMulVec_self_star (fun _ : Fin k ↦ (1 : ℂ))

theorem pinch_coherentMatrix (k : ℕ) : pinch (coordinateMeasurement k) (coherentMatrix k) = 1 := by
  rw [coordinate_pinch]
  congr 1
  funext i
  simp [coherentMatrix, Matrix.diag, vecMulVec]

/-- The all-ones vector sees energy squared in the dimension before pinching. -/
theorem coherent_energy (k : ℕ) : quadratic (coherentMatrix k) (fun _ ↦ 1) = (k : ℝ) ^ 2 := by
  simp [quadratic, coherentMatrix, vecMulVec, mulVec, dotProduct, sq]

/-- The same vector sees energy linear in the dimension after pinching. -/
theorem pinched_coherent_energy (k : ℕ) :
    quadratic (pinch (coordinateMeasurement k) (coherentMatrix k)) (fun _ ↦ 1) = (k : ℝ) := by
  simp [pinch_coherentMatrix, quadratic, dotProduct]

/-- Every positive number of outcomes has a single explicit witness against every smaller
coefficient. The universal quantifiers include arbitrary finite input dimensions. -/
theorem universal_pinching_constant_iff (hk : 0 < k) (c : ℝ) :
    (∀ (n : ℕ) (M : ProjectiveMeasurement (Fin n) (Fin k)) (ρ : Operator n),
      ρ.PosSemidef → ∀ v, quadratic ρ v ≤ c * quadratic (pinch M ρ) v) ↔ (k : ℝ) ≤ c := by
  constructor
  · intro h
    have test := h k (coordinateMeasurement k) (coherentMatrix k) (coherentMatrix_posSemidef k)
      (fun _ ↦ 1)
    rw [coherent_energy, pinched_coherent_energy, sq] at test
    exact le_of_mul_le_mul_right test (by exact_mod_cast hk)
  · intro hc n M ρ hρ v
    exact (hayashi_pinching_quadratic M hρ v).trans
      (mul_le_mul_of_nonneg_right hc ((pinch_posSemidef M hρ).re_dotProduct_nonneg v))

end Optimality

end

-- Audit both public results and private proofs when this file is elaborated.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut foundBound := false
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      count := count + 1
      if name == ``hayashi_pinching then foundBound := true
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
  unless foundBound do throwError "The pinching theorem was missing from the audit"
  logInfo m!"Checked foundational dependencies of {count} local theorem declarations."

end DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds
