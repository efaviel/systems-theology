import DDF.DeepReality.QuantumErrorCorrectionAndStabilizers

/-!
# Knill-Laflamme conditions for finite quantum codes

The coefficient matrix is a Gram matrix up to a positive scalar. For a complete
recovery operation it is also the Gram matrix of the branch amplitudes.
Diagonal coefficients give an explicit decoder, including a Kraus operator on
the unused subspace. The repetition code realizes the construction on three qubits.
-/

namespace DDF.FrontierDiscovery.QuantumErrorCorrectionKnillLaflammeConditions

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

noncomputable section

abbrev Operator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {ι κ : Type*}

structure CodeProjection (P : Operator n) : Prop where
  hermitian : Pᴴ = P
  idempotent : P * P = P

/-- All pairs of errors have scalar compression to the code. -/
def KnillLaflamme (P : Operator n) (E : ι → Operator n) (C : Matrix ι ι ℂ) : Prop :=
  ∀ a b, P * (E a)ᴴ * E b * P = C a b • P

private theorem compressed_overlap {P : Operator n} (hP : CodeProjection P)
    (A B : Operator n) : (A * P)ᴴ * (B * P) = P * Aᴴ * B * P := by
  rw [conjTranspose_mul, hP.hermitian, Matrix.mul_assoc (P * Aᴴ)]

/-- A nonzero column of the projector supplies the same positive norm factor
for every pair of error images. Dividing their Gram matrix by it recovers C. -/
theorem coefficient_posSemidef {P : Operator n} (hP : CodeProjection P) (hne : P ≠ 0)
    {E : ι → Operator n} {C : Matrix ι ι ℂ} (h : KnillLaflamme P E C) :
    C.PosSemidef := by
  obtain ⟨j, hj⟩ : ∃ j, (fun i ↦ P i j) ≠ 0 := by
    by_contra! hz
    exact hne (Matrix.ext fun i k ↦ congrFun (hz k) i)
  have normColumn : star (fun i ↦ P i j) ⬝ᵥ (fun i ↦ P i j) = P j j :=
    Matrix.ext_iff.mpr ((congrArg (· * P) hP.hermitian).trans hP.idempotent) j j
  have hd : 0 < P j j := normColumn ▸ (Matrix.dotProduct_star_self_pos_iff.mpr hj)
  let B : Matrix (Fin n) ι ℂ := of fun i a ↦ (E a * P) i j
  have gram : Bᴴ * B = P j j • C := by
    refine Matrix.ext fun a b ↦ ?_
    have e := Matrix.ext_iff.mpr ((compressed_overlap hP (E a) (E b)).trans (h a b)) j j
    exact e.trans (mul_comm _ _)
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hd
  have hc : ((P j j).re : ℂ) = P j j := Complex.ext rfl him
  have scale : 0 ≤ (((P j j).re)⁻¹ : ℝ) := (inv_pos.mpr hre).le
  have psd := (Matrix.posSemidef_conjTranspose_mul_self B).smul
    (show (0 : ℂ) ≤ ((((P j j).re)⁻¹ : ℝ) : ℂ) by exact_mod_cast scale)
  rw [gram, Complex.ofReal_inv, hc, smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at psd
  exact psd

theorem coefficient_hermitian {P : Operator n} (hP : CodeProjection P) (hne : P ≠ 0)
    {E : ι → Operator n} {C : Matrix ι ι ℂ} (h : KnillLaflamme P E C) :
    C.IsHermitian :=
  (coefficient_posSemidef hP hne h).isHermitian

/-- Completeness of the recovery Kraus operators makes the recovery trace preserving. -/
def KrausComplete [Fintype κ] (R : κ → Operator n) : Prop := ∑ r, (R r)ᴴ * R r = 1

/-- Insert the Kraus resolution of the identity between the two error images. -/
theorem recovery_necessitates_knillLaflamme [Fintype κ] {P : Operator n}
    (hP : CodeProjection P) {E : ι → Operator n} {R : κ → Operator n}
    (complete : KrausComplete R) {L : Matrix κ ι ℂ}
    (branch : ∀ r a, R r * E a * P = L r a • P) :
    KnillLaflamme P E (Lᴴ * L) := by
  intro a b
  let A := E a * P
  let B := E b * P
  calc
    _ = Aᴴ * B := (compressed_overlap hP (E a) (E b)).symm
    _ = Aᴴ * (∑ r, (R r)ᴴ * R r) * B := by rw [complete, Matrix.mul_one]
    _ = ∑ r, (R r * A)ᴴ * (R r * B) := by
      simp only [Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ r, (star (L r a) * L r b) • P := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [A, B, ← Matrix.mul_assoc (R r), branch, conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, hP.hermitian, hP.idempotent, smul_smul, mul_comm]
    _ = (Lᴴ * L) a b • P := (Finset.sum_smul ..).symm

/-- Normalized branch amplitudes additionally give a unit diagonal. -/
theorem normalized_recovery_coefficients [Fintype κ] {P : Operator n}
    (hP : CodeProjection P) {E : ι → Operator n} {R : κ → Operator n}
    (complete : KrausComplete R) {L : Matrix κ ι ℂ}
    (branch : ∀ r a, R r * E a * P = L r a • P)
    (normalized : ∀ a, ∑ r, ‖L r a‖ ^ 2 = 1) :
    ∃ C, KnillLaflamme P E C ∧ ∀ a, C a a = 1 := by
  refine ⟨Lᴴ * L, recovery_necessitates_knillLaflamme hP complete branch, fun a ↦ ?_⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  exact_mod_cast normalized a

section Orthogonal

variable [Fintype ι] [DecidableEq ι]

/-- Normalize each restricted error by its real amplitude. Inversion at zero
is harmless since a zero diagonal forces the restricted error itself to vanish. -/
def syndromeIsometry (P : Operator n) (E : ι → Operator n) (s : ι → ℝ) (a : ι) :
    Operator n := (s a : ℂ)⁻¹ • (E a * P)

def syndromeProjection (P : Operator n) (E : ι → Operator n) (s : ι → ℝ) : Operator n :=
  ∑ a, syndromeIsometry P E s a * (syndromeIsometry P E s a)ᴴ

/-- Each observed syndrome is decoded by the adjoint partial isometry.
The extra outcome is the projection onto the orthogonal complement. -/
def orthogonalRecovery (P : Operator n) (E : ι → Operator n) (s : ι → ℝ) :
    Option ι → Operator n
  | some a => (syndromeIsometry P E s a)ᴴ
  | none => 1 - syndromeProjection P E s

theorem orthogonal_recovery {P : Operator n} (hP : CodeProjection P)
    {E : ι → Operator n} {s : ι → ℝ}
    (h : KnillLaflamme P E (diagonal fun a ↦ (s a : ℂ) ^ 2)) :
    KrausComplete (orthogonalRecovery P E s) ∧
      ∀ r a, orthogonalRecovery P E s r * E a * P =
        (if r = some a then (s a : ℂ) else 0) • P := by
  let V := syndromeIsometry P E s
  let Q := syndromeProjection P E s
  have overlap (a b : ι) : (V a)ᴴ * (E b * P) =
      if a = b then (s b : ℂ) • P else 0 := by
    change (((s a : ℂ)⁻¹ • (E a * P))ᴴ) * (E b * P) = _
    rw [conjTranspose_smul, Matrix.smul_mul, compressed_overlap hP, h]
    by_cases hab : a = b
    · subst b
      by_cases hs : s a = 0
      · simp [hs]
      · have hn : (s a : ℂ) ≠ 0 := by exact_mod_cast hs
        simp [smul_smul, sq, hn]
    · simp [diagonal, hab]
  have restore (a : ι) : (s a : ℂ) • V a = E a * P := by
    by_cases hs : s a = 0
    · have hz : (E a * P)ᴴ * (E a * P) = 0 := by
        rw [compressed_overlap hP, h]
        simp [hs]
      simp [hs, Matrix.conjTranspose_mul_self_eq_zero.mp hz]
    · have hn : (s a : ℂ) ≠ 0 := by exact_mod_cast hs
      simp [V, syndromeIsometry, smul_smul, hn]
  have rightP (a : ι) : V a * P = V a := by
    simp [V, syndromeIsometry, Matrix.mul_assoc, hP.idempotent]
  have fixes (b : ι) : Q * (E b * P) = E b * P := by
    change (∑ a, V a * (V a)ᴴ) * (E b * P) = _
    simp only [Finset.sum_mul, Matrix.mul_assoc, overlap, mul_ite, Matrix.mul_zero,
      Finset.sum_ite_eq', mem_univ, ite_true, Matrix.mul_smul, rightP, restore]
  have fixesV (a : ι) : Q * V a = V a := by
    simp only [V, syndromeIsometry, Matrix.mul_smul, fixes]
  have selfAdj : Qᴴ = Q := by
    simp [Q, syndromeProjection, conjTranspose_sum, conjTranspose_mul]
  have idem : Q * Q = Q := by
    change Q * (∑ a, V a * (V a)ᴴ) = ∑ a, V a * (V a)ᴴ
    simp only [Finset.mul_sum, ← Matrix.mul_assoc, fixesV]
  constructor
  · unfold KrausComplete
    rw [Fintype.sum_option]
    change (1 - Q)ᴴ * (1 - Q) + ∑ a, ((V a)ᴴ)ᴴ * (V a)ᴴ = 1
    simp only [conjTranspose_sub, conjTranspose_one, selfAdj, conjTranspose_conjTranspose]
    change (1 - Q) * (1 - Q) + Q = 1
    rw [sub_mul, one_mul, mul_sub, mul_one, idem]
    abel
  · intro r a
    rw [Matrix.mul_assoc]
    cases r with
    | none =>
      change (1 - Q) * (E a * P) = _
      simp [sub_mul, fixes]
    | some b =>
      change (V b)ᴴ * (E a * P) = _
      by_cases hb : b = a <;> simp [overlap, hb]

end Orthogonal

/-- Summing the recovered branches fixes every operator supported on the code,
including the off-diagonal terms of an encoded density matrix. -/
theorem recovered_operator [Fintype κ] {P X : Operator n} (hP : CodeProjection P)
    (supported : P * X * P = X) {A : κ → Operator n} {l : κ → ℂ}
    (branch : ∀ r, A r * P = l r • P) (normalized : ∑ r, ‖l r‖ ^ 2 = 1) :
    ∑ r, A r * X * (A r)ᴴ = X := by
  have insertP (B : Operator n) : (B * P) * X * (B * P)ᴴ = B * X * Bᴴ := by
    rw [conjTranspose_mul, hP.hermitian]
    calc
      _ = B * (P * X * P) * Bᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [supported]
  have mass : ∑ r, (l r * conj (l r)) = 1 := by
    simp only [Complex.mul_conj']
    exact_mod_cast normalized
  calc
    _ = ∑ r, (l r * conj (l r)) • X := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← insertP, branch, conjTranspose_smul, hP.hermitian]
      simp only [Matrix.smul_mul, Matrix.mul_smul, supported, smul_smul, Complex.star_def,
        mul_comm]
    _ = X := by rw [← Finset.sum_smul, mass, one_smul]

/-- For a trace-preserving noise channel with diagonal error overlaps, the
decoder obtained from the diagonal fixes the full algebra on the code. -/
theorem orthogonal_channel_exact [Fintype ι] [DecidableEq ι] {P : Operator n}
    (hP : CodeProjection P) (hne : P ≠ 0) {E : ι → Operator n} (noise : KrausComplete E)
    {d : ι → ℂ} (h : KnillLaflamme P E (diagonal d)) :
    let R := orthogonalRecovery P E (fun a ↦ Real.sqrt (d a).re)
    KrausComplete R ∧ ∀ X, P * X * P = X →
      ∑ a, ∑ r, (R r * E a) * X * (R r * E a)ᴴ = X := by
  let s (a : ι) := Real.sqrt (d a).re
  have positive := coefficient_posSemidef hP hne h
  have weight (a : ι) : (s a : ℂ) ^ 2 = d a := by
    have hd := Complex.nonneg_iff.mp ((posSemidef_diagonal_iff.mp positive) a)
    rw [← Complex.ofReal_pow, show s a ^ 2 = (d a).re from Real.sq_sqrt hd.1]
    exact Complex.ext rfl hd.2
  have total : ∑ a, d a = 1 := by
    apply smul_left_injective ℂ hne
    change (∑ a, d a) • P = (1 : ℂ) • P
    calc
      _ = ∑ a, P * ((E a)ᴴ * E a) * P := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro a _
        simpa only [diagonal_apply_eq, ← Matrix.mul_assoc] using (h a a).symm
      _ = P * (∑ a, (E a)ᴴ * E a) * P := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by rw [noise, Matrix.mul_one, hP.idempotent, one_smul]
  obtain ⟨complete, branch⟩ := orthogonal_recovery (s := s) hP (by simpa only [weight] using h)
  refine ⟨complete, fun X hX ↦ ?_⟩
  rw [← Fintype.sum_prod_type']
  apply recovered_operator hP hX
    (l := fun ar : ι × Option ι ↦ if ar.2 = some ar.1 then (s ar.1 : ℂ) else 0)
  · exact fun ar ↦ branch ar.2 ar.1
  · rw [Fintype.sum_prod_type]
    simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', mem_univ, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hc : ∑ a, (s a : ℂ) ^ 2 = 1 := by simpa only [weight] using total
    exact_mod_cast hc

section Repetition

open DDF.DeepReality.QuantumErrorCorrectionAndStabilizers (Word flipWord flip_involution)

/-- Big-endian binary coordinates on the eight computational basis states. -/
def wordIndex : Word ≃ Fin 8 :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The absent wire denotes the identity error. Each named wire flips that bit. -/
def flipIndex : Option (Fin 3) → Fin 8 → Fin 8
  | none, j => j
  | some wire, j => wordIndex (flipWord wire (wordIndex.symm j))

private theorem flipIndex_twice (a : Option (Fin 3)) (j : Fin 8) :
    flipIndex a (flipIndex a j) = j := by
  cases a <;> simp [flipIndex, flip_involution]

private theorem flipIndex_eq (a : Option (Fin 3)) (i j : Fin 8) :
    flipIndex a i = j ↔ i = flipIndex a j :=
  ⟨fun h ↦ (flipIndex_twice a i).symm.trans (congrArg (flipIndex a) h),
   fun h ↦ (congrArg (flipIndex a) h).trans (flipIndex_twice a j)⟩

def bitFlipError (a : Option (Fin 3)) : Operator 8 :=
  of fun i j ↦ if flipIndex a i = j then 1 else 0

/-- Binary masks for the three wires in the computational basis. -/
theorem single_flip_mask : ∀ (wire : Fin 3) (j : Fin 8),
    (flipIndex (some wire) j).val = j.val ^^^ (![4, 2, 1] wire : ℕ) := by decide

theorem bitFlipError_none : bitFlipError none = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [bitFlipError, flipIndex, Matrix.one_apply, hij]

private theorem bitFlipError_hermitian (a : Option (Fin 3)) : (bitFlipError a)ᴴ = bitFlipError a := by
  ext i j
  by_cases h : flipIndex a i = j
  · simp [bitFlipError, conjTranspose_apply, h, ((flipIndex_eq a i j).mp h).symm]
  · have hn : flipIndex a j ≠ i := fun e ↦ h ((flipIndex_eq a i j).mpr e.symm)
    simp [bitFlipError, conjTranspose_apply, h, hn]

private theorem mul_error_apply (M : Operator 8) (a : Option (Fin 3)) (i j : Fin 8) :
    (M * bitFlipError a) i j = M i (flipIndex a j) := by
  simp [Matrix.mul_apply, bitFlipError, flipIndex_eq a _ j, mul_ite]

private theorem error_mul_apply (M : Operator 8) (a : Option (Fin 3)) (i j : Fin 8) :
    (bitFlipError a * M) i j = M (flipIndex a i) j := by
  simp [Matrix.mul_apply, bitFlipError, ite_mul]

private def isCodeIndex (j : Fin 8) : Bool := j == 0 || j == 7

/-- Projection onto the span of |000⟩ and |111⟩. -/
def bitFlipCode : Operator 8 := diagonal fun j ↦ if isCodeIndex j then 1 else 0

theorem bitFlipCode_mulVec (v : Fin 8 → ℂ) (j : Fin 8) :
    bitFlipCode.mulVec v j = if j = 0 ∨ j = 7 then v j else 0 := by
  simp [bitFlipCode, mulVec_diagonal, isCodeIndex, ite_mul]

private theorem bitFlipCode_apply (i j : Fin 8) :
    bitFlipCode i j = if i = j then (if isCodeIndex j then 1 else 0) else 0 := by
  by_cases h : i = j <;> simp [bitFlipCode, h]

private theorem mul_code_apply (M : Operator 8) (i j : Fin 8) :
    (M * bitFlipCode) i j = M i j * (if isCodeIndex j then 1 else 0) :=
  Matrix.mul_diagonal _ _ _ _

theorem bitFlipCode_projection : CodeProjection bitFlipCode where
  hermitian := by
    ext i j
    by_cases hij : i = j <;> simp [bitFlipCode, conjTranspose_apply, hij, Ne.symm]
  idempotent := by
    unfold bitFlipCode
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    cases isCodeIndex i <;> simp

theorem bitFlipCode_ne_zero : bitFlipCode ≠ 0 := by
  intro hz
  have e := Matrix.ext_iff.mpr hz 0 0
  simp [bitFlipCode, isCodeIndex] at e

/-- This finite check is purely about bit strings. Two different error labels
cannot take a codeword back to either of the two codewords. -/
private theorem distinct_flips_leave_code : ∀ (a b : Option (Fin 3)) (j : Fin 8),
    a ≠ b → isCodeIndex j = true → isCodeIndex (flipIndex a (flipIndex b j)) = false := by
  decide

theorem bitFlip_knillLaflamme :
    KnillLaflamme bitFlipCode bitFlipError (1 : Matrix (Option (Fin 3)) _ ℂ) := by
  intro a b
  rw [bitFlipError_hermitian]
  ext i j
  rw [mul_code_apply, mul_error_apply, mul_error_apply]
  by_cases hab : a = b
  · subst b
    simp only [flipIndex_twice, Matrix.smul_apply, Matrix.one_apply_eq, one_smul]
    rw [bitFlipCode_apply]
    split_ifs <;> simp_all
  · cases hj : isCodeIndex j with
    | false => simp [hab]
    | true =>
      have outside := distinct_flips_leave_code a b j hab hj
      simp [bitFlipCode_apply, outside, hj, hab]

/-- Every basis word decodes to precisely one of the four syndromes. -/
private theorem unique_bitFlip_syndrome : ∀ i : Fin 8,
    ∃! a : Option (Fin 3), isCodeIndex (flipIndex a i) = true := by
  unfold ExistsUnique
  decide

private theorem bitFlip_range (a : Option (Fin 3)) :
    (bitFlipError a * bitFlipCode) * (bitFlipError a * bitFlipCode)ᴴ =
      diagonal (fun i ↦ if isCodeIndex (flipIndex a i) then 1 else 0) := by
  rw [conjTranspose_mul, bitFlipCode_projection.hermitian, bitFlipError_hermitian,
    ← Matrix.mul_assoc, Matrix.mul_assoc (bitFlipError a) bitFlipCode bitFlipCode,
    bitFlipCode_projection.idempotent]
  ext i j
  rw [mul_error_apply, error_mul_apply, bitFlipCode_apply, diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · have hn : flipIndex a i ≠ flipIndex a j :=
      fun e ↦ h (by simpa only [flipIndex_twice] using congrArg (flipIndex a) e)
    simp [h, hn]

/-- All eight dimensions are occupied, so four Kraus operators suffice. -/
def bitFlipRecovery (a : Option (Fin 3)) : Operator 8 := (bitFlipError a * bitFlipCode)ᴴ

theorem bitFlipRecovery_complete : KrausComplete bitFlipRecovery := by
  unfold KrausComplete bitFlipRecovery
  simp only [conjTranspose_conjTranspose, bitFlip_range]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply, diagonal_apply_eq, Matrix.one_apply_eq]
    obtain ⟨a, ha, unique⟩ := unique_bitFlip_syndrome i
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hb
      exact ite_eq_right (fun e ↦ hb (unique b e))
    · simp
  · simp [Matrix.sum_apply, h]

theorem bitFlipRecovery_branch (r a : Option (Fin 3)) :
    bitFlipRecovery r * bitFlipError a * bitFlipCode =
      if r = a then bitFlipCode else 0 := by
  rw [Matrix.mul_assoc, bitFlipRecovery, compressed_overlap bitFlipCode_projection,
    bitFlip_knillLaflamme r a]
  by_cases h : r = a <;> simp [Matrix.one_apply, h]

/-- A single decoder recovers every encoded operator after each of the four errors. -/
theorem bitFlip_exact_recovery (a : Option (Fin 3)) {X : Operator 8}
    (supported : bitFlipCode * X * bitFlipCode = X) :
    ∑ r, (bitFlipRecovery r * bitFlipError a) * X * (bitFlipRecovery r * bitFlipError a)ᴴ = X := by
  apply recovered_operator bitFlipCode_projection supported (l := fun r ↦ if r = a then 1 else 0)
  · intro r
    rw [bitFlipRecovery_branch]
    by_cases hr : r = a <;> simp [hr]
  · simp [apply_ite, ite_pow]

end Repetition

end

end DDF.FrontierDiscovery.QuantumErrorCorrectionKnillLaflammeConditions
