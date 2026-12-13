import DDF.Physics.QuantumStatesAndObservables
import DDF.Foundations.InformationAndCoding

/-!
# Three-qubit repetition codes

Adjacent parity checks label four sectors of the three-qubit amplitude space.
Within each sector they reveal the error location while preserving both logical
amplitudes. Changing to the Hadamard basis exchanges bit and phase errors.
The independent classical noise law counts failures of the same decoder.
-/

namespace DDF.DeepReality.QuantumErrorCorrectionAndStabilizers

open Finset
open DDF.Foundations.InformationAndCoding
open DDF.Physics.QuantumStatesAndObservables

abbrev Bit := Fin 2
abbrev Word := Bit × Bit × Bit
abbrev Syndrome := Bit × Bit
abbrev Ket := Word → ℂ

def codeword (b : Bit) : Word := (b, b, b)

def site (w : Word) (i : Fin 3) : Bit := ![w.1, w.2.1, w.2.2] i

def mask (i : Fin 3) : Word := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i

def flipWord (i : Fin 3) (w : Word) : Word := w + mask i

def syndrome (w : Word) : Syndrome := (w.1 + w.2.1, w.2.1 + w.2.2)

def column (i : Fin 3) : Syndrome := syndrome (mask i)

theorem syndrome_add : ∀ u v : Word, syndrome (u + v) = syndrome u + syndrome v := by
  decide

theorem zero_syndrome_iff : ∀ w : Word, syndrome w = 0 ↔ w = codeword w.1 := by
  decide

theorem flip_involution : ∀ (i : Fin 3) (w : Word), flipWord i (flipWord i w) = w := by
  decide

theorem single_syndrome : ∀ (i : Fin 3) (b : Bit),
    syndrome (flipWord i (codeword b)) = column i := by decide

theorem flip_has_zero_syndrome : ∀ (i : Fin 3) (w : Word),
    syndrome (flipWord i w) = 0 ↔ syndrome w = column i := by decide

theorem column_table : (column 0, column 1, column 2) = ((1, 0), (1, 1), (0, 1)) := by
  decide

theorem column_ne_zero : ∀ i : Fin 3, column i ≠ 0 := by decide

/-- The zero syndrome calls for no correction. -/
def locate (s : Syndrome) : Option (Fin 3) :=
  if s.1 = 0 then (if s.2 = 0 then none else some 2)
  else if s.2 = 0 then some 0 else some 1

theorem locate_column : ∀ i : Fin 3, locate (column i) = some i := by decide

theorem column_injective : Function.Injective column := by
  intro i j h
  exact Option.some.inj ((locate_column i).symm.trans ((congrArg locate h).trans (locate_column j)))

theorem unique_error_of_nonzero (s : Syndrome) (h : s ≠ 0) : ∃! i, column i = s := by
  have covers : ∀ t : Syndrome, t ≠ 0 → ∃ i : Fin 3, column i = t := by decide
  obtain ⟨i, hi⟩ := covers s h
  exact ⟨i, hi, fun j hj ↦ column_injective (hj.trans hi.symm)⟩

def majority (w : Word) : Bit := if w.1 = w.2.1 then w.1 else w.2.2

def correctAt (s : Syndrome) (w : Word) : Word :=
  match locate s with
  | none => w
  | some i => flipWord i w

def correctWord (w : Word) : Word := correctAt (syndrome w) w

theorem correctWord_eq_majority : ∀ w : Word, correctWord w = codeword (majority w) := by
  decide

def weight (w : Word) : ℕ := w.1.val + w.2.1.val + w.2.2.val

theorem majority_fails_iff : ∀ (b : Bit) (e : Word),
    majority (codeword b + e) ≠ b ↔ 2 ≤ weight e := by decide

/-- A double flip has the same syndrome as a single flip on the remaining wire. -/
theorem double_flip_miscorrection :
    syndrome (1, 1, 0) = column 2 ∧ correctWord (1, 1, 0) = codeword 1 := by decide

noncomputable section

/-- Coordinates of a computational basis vector. -/
def basisKet {ι : Type*} [DecidableEq ι] (a : ι) (x : ι) : ℂ := if x = a then 1 else 0

def encode : (Bit → ℂ) →ₗ[ℂ] Ket where
  toFun v w := if syndrome w = 0 then v w.1 else 0
  map_add' u v := by ext w; by_cases h : syndrome w = 0 <;> simp [h]
  map_smul' c v := by ext w; by_cases h : syndrome w = 0 <;> simp [h]

theorem encode_basis (b : Bit) : encode (basisKet b) = basisKet (codeword b) := by
  funext w
  change (if syndrome w = 0 then basisKet b w.1 else 0) = basisKet (codeword b) w
  by_cases h : syndrome w = 0
  · rw [ite_eq_left h]
    have hw := (zero_syndrome_iff w).mp h
    have heq : w = codeword b ↔ w.1 = b :=
      ⟨fun e ↦ congrArg Prod.fst e, fun e ↦ hw.trans (congrArg codeword e)⟩
    simp [basisKet, heq]
  · have hn : w ≠ codeword b := by
      rintro rfl
      exact h ((zero_syndrome_iff _).mpr rfl)
    simp [basisKet, h, hn]

theorem encode_superposition (α β : ℂ) :
    encode (α • basisKet (0 : Bit) + β • basisKet (1 : Bit)) =
      α • basisKet (0, 0, 0) + β • basisKet (1, 1, 1) := by
  rw [map_add, map_smul, map_smul, encode_basis, encode_basis]
  rfl

theorem encode_at_codeword (v : Bit → ℂ) (b : Bit) : encode v (codeword b) = v b := by
  exact ite_eq_left ((zero_syndrome_iff _).mpr rfl)

theorem encode_injective : Function.Injective encode := by
  intro u v h
  funext b
  simpa only [encode_at_codeword] using congrFun h (codeword b)

def bitFlip (i : Fin 3) : Ket →ₗ[ℂ] Ket where
  toFun v w := v (flipWord i w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bitFlip_twice (i : Fin 3) (v : Ket) : bitFlip i (bitFlip i v) = v := by
  funext w
  exact congrArg v (flip_involution i w)

private def signInt (b : Bit) : ℤ := if b = 0 then 1 else -1

def phaseSign (b : Bit) : ℂ := (signInt b : ℂ)

private theorem phaseSign_add (a b : Bit) : phaseSign (a + b) = phaseSign a * phaseSign b := by
  have h : ∀ x y : Bit, signInt (x + y) = signInt x * signInt y := by decide
  unfold phaseSign
  exact_mod_cast h a b

def phaseFlip (i : Fin 3) : Ket →ₗ[ℂ] Ket where
  toFun v w := phaseSign (site w i) * v w
  map_add' u v := by ext w; exact mul_add _ _ _
  map_smul' c v := by ext w; exact mul_left_comm _ _ _

/-- A sector is the joint eigenspace for a fixed pair of adjacent parities. -/
def InSector (s : Syndrome) (v : Ket) : Prop := ∀ w, syndrome w ≠ s → v w = 0

theorem encoded_sector (v : Bit → ℂ) : InSector 0 (encode v) := by
  intro w h
  exact ite_eq_right h

theorem encoded_iff_zero_sector (v : Ket) : (∃ u, encode u = v) ↔ InSector 0 v := by
  constructor
  · rintro ⟨u, rfl⟩
    exact encoded_sector u
  · intro hv
    refine ⟨fun b ↦ v (codeword b), ?_⟩
    funext w
    by_cases h : syndrome w = 0
    · exact (ite_eq_left h).trans (congrArg v ((zero_syndrome_iff w).mp h).symm)
    · exact (ite_eq_right h).trans (hv w h).symm

theorem single_error_sector (i : Fin 3) (v : Bit → ℂ) :
    InSector (column i) (bitFlip i (encode v)) := by
  intro w hw
  exact ite_eq_right (fun h ↦ hw ((flip_has_zero_syndrome i w).mp h))

def project (s : Syndrome) : Ket →ₗ[ℂ] Ket where
  toFun v w := if syndrome w = s then v w else 0
  map_add' u v := by ext w; by_cases h : syndrome w = s <;> simp [h]
  map_smul' c v := by ext w; by_cases h : syndrome w = s <;> simp [h]

theorem projected_sector (s : Syndrome) (v : Ket) : InSector s (project s v) :=
  fun _ h ↦ ite_eq_right h

/-- The matching measurement branch leaves the entire vector intact. -/
theorem project_of_sector {s : Syndrome} {v : Ket} (h : InSector s v) (t : Syndrome) :
    project t v = if t = s then v else 0 := by
  funext w
  by_cases hw : syndrome w = s
  · by_cases ht : t = s <;> simp [project, hw, ht, eq_comm (a := s) (b := t)]
  · by_cases ht : t = s <;> simp [project, ht, h w hw]

theorem project_complete (v : Ket) : ∑ s : Syndrome, project s v = v := by
  funext w
  simp [Finset.sum_apply, project]

private def sectorMatrix (s : Syndrome) : Matrix Word Word ℂ :=
  Matrix.diagonal (fun w ↦ basisKet s (syndrome w))

/-- A projective measurement in the finite quantum state formalism. -/
def syndromeMeasurement : ProjectiveMeasurement Word Syndrome where
  proj := sectorMatrix
  hermitian s := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro w
    by_cases h : syndrome w = s <;> simp [basisKet, h, IsSelfAdjoint]
  idempotent s := by
    unfold sectorMatrix
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext w
    by_cases h : syndrome w = s <;> simp [basisKet, h]
  orthogonal s t hst := by
    unfold sectorMatrix
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext w
    by_cases h : syndrome w = s <;> simp [basisKet, h, hst]
  complete := by
    ext u v
    by_cases h : u = v <;>
      simp [sectorMatrix, Matrix.sum_apply, Matrix.one_apply, h, basisKet]

theorem measurement_mulVec (s : Syndrome) (v : Ket) :
    (syndromeMeasurement.proj s).mulVec v = project s v := by
  funext w
  change (Matrix.diagonal _).mulVec v w = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : syndrome w = s <;> simp [basisKet, project, h]

/-- An initialized ancilla tensored with a data vector, in amplitude coordinates. -/
def withRegister (s : Syndrome) (v : Ket) (a : Syndrome) (w : Word) : ℂ :=
  if a = s then v w else 0

/-- Reversible parity extraction adds both checks into a separate two-bit register. -/
def extractSyndrome : (Syndrome → Ket) →ₗ[ℂ] (Syndrome → Ket) where
  toFun joint a w := joint (a + syndrome w) w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extractSyndrome_twice (joint : Syndrome → Ket) :
    extractSyndrome (extractSyndrome joint) = joint := by
  have cancel : ∀ a s : Syndrome, a + s + s = a := by decide
  funext a w
  change joint (a + syndrome w + syndrome w) w = joint a w
  rw [cancel]

/-- The syndrome register factors from the data even before any measurement. -/
theorem extract_of_sector {s : Syndrome} {v : Ket} (h : InSector s v) :
    extractSyndrome (withRegister 0 v) = withRegister s v := by
  have cancel : ∀ a t : Syndrome, a + t = 0 ↔ a = t := by decide
  funext a w
  change (if a + syndrome w = 0 then v w else 0) = if a = s then v w else 0
  by_cases hw : syndrome w = s
  · simp [cancel, hw]
  · simp [h w hw]

theorem single_error_ancilla (i : Fin 3) (v : Bit → ℂ) :
    extractSyndrome (withRegister 0 (bitFlip i (encode v))) =
      withRegister (column i) (bitFlip i (encode v)) :=
  extract_of_sector (single_error_sector i v)

/-- The register controls a permutation of the data without a measurement. -/
def controlledCorrection : (Syndrome → Ket) →ₗ[ℂ] (Syndrome → Ket) where
  toFun joint a w := joint a (correctAt a w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coherent_single_error_recovery (i : Fin 3) (v : Bit → ℂ) :
    controlledCorrection (extractSyndrome (withRegister 0 (bitFlip i (encode v)))) =
      withRegister (column i) (encode v) := by
  rw [single_error_ancilla]
  funext a w
  by_cases h : a = column i
  · subst a
    simp [controlledCorrection, withRegister, correctAt, locate_column, bitFlip, flip_involution]
  · simp [controlledCorrection, withRegister, h]

theorem z_checks_of_sector {s : Syndrome} {v : Ket} (h : InSector s v) :
    phaseFlip 0 (phaseFlip 1 v) = phaseSign s.1 • v ∧
    phaseFlip 1 (phaseFlip 2 v) = phaseSign s.2 • v := by
  constructor <;> funext w <;> by_cases hw : syndrome w = s
  · subst s
    change phaseSign w.1 * (phaseSign w.2.1 * v w) = phaseSign (w.1 + w.2.1) * v w
    rw [phaseSign_add, mul_assoc]
  · simp [phaseFlip, h w hw]
  · subst s
    change phaseSign w.2.1 * (phaseSign w.2.2 * v w) = phaseSign (w.2.1 + w.2.2) * v w
    rw [phaseSign_add, mul_assoc]
  · simp [phaseFlip, h w hw]

/-- Unnormalized output of measuring the syndrome and correcting that branch. -/
def recover (s : Syndrome) (v : Ket) : Ket :=
  match locate s with
  | none => project s v
  | some i => bitFlip i (project s v)

theorem recover_clean (v : Bit → ℂ) : recover 0 (encode v) = encode v := by
  change project 0 (encode v) = encode v
  simp [project_of_sector (encoded_sector v)]

/-- Exact vector equality recovers the relative phase as well as both amplitudes. -/
theorem exact_single_error_recovery (i : Fin 3) (v : Bit → ℂ) (s : Syndrome) :
    recover s (bitFlip i (encode v)) = if s = column i then encode v else 0 := by
  unfold recover
  rw [project_of_sector (single_error_sector i v)]
  by_cases h : s = column i
  · subst s
    simp [locate_column, bitFlip_twice]
  · simp only [ite_eq_right h]
    cases locate s <;> simp

/-! ## The Hadamard basis and phase errors -/

def parity (u v : Word) : Bit := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def characterValue (u v : Word) : ℂ := phaseSign (parity u v)

private theorem character_orthogonal (u v : Word) :
    ∑ w : Word, characterValue u w * characterValue w v = if u = v then 8 else 0 := by
  have table : ∀ a b : Word, (∑ w : Word, signInt (parity a w) * signInt (parity w b)) =
      if a = b then 8 else 0 := by decide
  have h := table u v
  unfold characterValue phaseSign
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- The three-qubit Hadamard coefficient is one over the square root of eight. -/
def hadamardCoefficient : ℂ := ((Real.sqrt 2 / 4 : ℝ) : ℂ)

private abbrev scale := hadamardCoefficient

private theorem scale_normalization : scale * (scale * 8) = 1 := by
  unfold scale hadamardCoefficient
  exact_mod_cast (show (Real.sqrt 2 / 4) * (Real.sqrt 2 / 4 * 8) = 1 by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

def hadamard : Ket →ₗ[ℂ] Ket where
  toFun v x := scale * ∑ y : Word, characterValue x y * v y
  map_add' u v := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

theorem hadamard_twice (v : Ket) : hadamard (hadamard v) = v := by
  funext x
  change scale * (∑ y : Word, characterValue x y *
    (scale * ∑ z : Word, characterValue y z * v z)) = v x
  calc
    _ = scale * (scale * ∑ y : Word, ∑ z : Word,
          characterValue x y * characterValue y z * v z) := by
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = scale * (scale * ∑ z : Word,
          (∑ y : Word, characterValue x y * characterValue y z) * v z) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = v x := by
      simp only [character_orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
      rw [← mul_assoc scale 8, ← mul_assoc, scale_normalization]
      simp

private theorem parity_flip : ∀ (i : Fin 3) (x y : Word),
    parity (flipWord i x) y = parity x y + site y i := by decide

theorem bitFlip_hadamard (i : Fin 3) (v : Ket) :
    bitFlip i (hadamard v) = hadamard (phaseFlip i v) := by
  funext x
  change scale * (∑ y : Word, phaseSign (parity (flipWord i x) y) * v y) =
    scale * ∑ y : Word, phaseSign (parity x y) * (phaseSign (site y i) * v y)
  simp only [parity_flip, phaseSign_add, mul_assoc]

theorem phaseFlip_hadamard (i : Fin 3) (v : Ket) :
    phaseFlip i (hadamard v) = hadamard (bitFlip i v) := by
  rw [← hadamard_twice (phaseFlip i (hadamard v)), ← bitFlip_hadamard, hadamard_twice]

def phaseEncode : (Bit → ℂ) →ₗ[ℂ] Ket := hadamard.comp encode

/-- Each logical basis vector becomes a tensor product of three plus or minus states. -/
theorem phaseEncode_basis (b : Bit) (w : Word) :
    phaseEncode (basisKet b) w = hadamardCoefficient * phaseSign (parity w (codeword b)) := by
  change hadamard (encode (basisKet b)) w = _
  rw [encode_basis]
  simp [hadamard, basisKet, characterValue]

theorem x_checks_of_sector {s : Syndrome} {v : Ket} (h : InSector s v) :
    bitFlip 0 (bitFlip 1 (hadamard v)) = phaseSign s.1 • hadamard v ∧
    bitFlip 1 (bitFlip 2 (hadamard v)) = phaseSign s.2 • hadamard v := by
  obtain ⟨h₀, h₁⟩ := z_checks_of_sector h
  simp only [bitFlip_hadamard, h₀, h₁, map_smul, and_self]

theorem phase_error_stabilizers (i : Fin 3) (v : Bit → ℂ) :
    let e := phaseFlip i (phaseEncode v)
    bitFlip 0 (bitFlip 1 e) = phaseSign (column i).1 • e ∧
      bitFlip 1 (bitFlip 2 e) = phaseSign (column i).2 • e := by
  simpa only [phaseEncode, LinearMap.comp_apply, phaseFlip_hadamard] using
    x_checks_of_sector (single_error_sector i v)

def phaseProject (s : Syndrome) : Ket →ₗ[ℂ] Ket := hadamard.comp ((project s).comp hadamard)

theorem phase_syndrome_measurement (i : Fin 3) (v : Bit → ℂ) (s : Syndrome) :
    phaseProject s (phaseFlip i (phaseEncode v)) =
      if s = column i then phaseFlip i (phaseEncode v) else 0 := by
  change hadamard (project s (hadamard (phaseFlip i (hadamard (encode v))))) =
    if s = column i then phaseFlip i (hadamard (encode v)) else 0
  rw [phaseFlip_hadamard, hadamard_twice, project_of_sector (single_error_sector i v)]
  split_ifs <;> simp

def phaseRecover (s : Syndrome) (v : Ket) : Ket := hadamard (recover s (hadamard v))

theorem exact_phase_error_recovery (i : Fin 3) (v : Bit → ℂ) (s : Syndrome) :
    phaseRecover s (phaseFlip i (phaseEncode v)) = if s = column i then phaseEncode v else 0 := by
  change hadamard (recover s (hadamard (phaseFlip i (hadamard (encode v))))) =
    if s = column i then hadamard (encode v) else 0
  rw [phaseFlip_hadamard, hadamard_twice, exact_single_error_recovery]
  split_ifs <;> simp

/-! ## Independent noise on the three wires -/

def bitMass (p : ℝ) (b : Bit) : ℝ := if b = 0 then 1 - p else p

def noiseMass (p : ℝ) (e : Word) : ℝ :=
  bitMass p e.1 * bitMass p e.2.1 * bitMass p e.2.2

theorem noiseMass_probability {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityOn univ (noiseMass p) := by
  constructor
  · have hb (b : Bit) : 0 ≤ bitMass p b := by
      unfold bitMass
      split <;> linarith [hp.1, hp.2]
    exact fun e _ ↦ mul_nonneg (mul_nonneg (hb _) (hb _)) (hb _)
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, noiseMass, bitMass]
    ring

/-- Sum the mass of exactly those masks for which the decoded logical bit is wrong. -/
def logicalErrorRate (p : ℝ) (b : Bit) : ℝ :=
  ∑ e : Word, if majority (codeword b + e) ≠ b then noiseMass p e else 0

theorem logical_error_polynomial (p : ℝ) (b : Bit) :
    logicalErrorRate p b = 3 * p ^ 2 - 2 * p ^ 3 := by
  simp [logicalErrorRate, majority_fails_iff, Fintype.sum_prod_type, Fin.sum_univ_two,
    noiseMass, bitMass, weight]
  ring

theorem threshold_factorization (p : ℝ) (b : Bit) :
    p - logicalErrorRate p b = p * (1 - p) * (1 - 2 * p) := by
  rw [logical_error_polynomial]
  ring

theorem threshold_gain {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) (b : Bit) :
    logicalErrorRate p b < p := by
  apply sub_pos.mp
  rw [threshold_factorization]
  exact mul_pos (mul_pos hp (by linarith)) (by linarith)

theorem threshold_loss {p : ℝ} (hh : 1 / 2 < p) (hp : p < 1) (b : Bit) :
    p < logicalErrorRate p b := by
  apply sub_neg.mp
  rw [threshold_factorization]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)

theorem threshold_equality (p : ℝ) (b : Bit) :
    logicalErrorRate p b = p ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 := by
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, threshold_factorization]
  simp only [mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem threshold_examples (b : Bit) :
    logicalErrorRate (1 / 4) b = 5 / 32 ∧ logicalErrorRate (3 / 4) b = 27 / 32 := by
  norm_num [logical_error_polynomial]

end

end DDF.DeepReality.QuantumErrorCorrectionAndStabilizers
