import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Exact copying, deletion, and optimal symmetric qubit cloning

Kets have complex Euclidean coordinates. Tensor factors are ordered by their
product index. The fidelity of a clone is its marginal Born probability in the
input ray. All environment indices in the approximate cloning model are finite.
-/

namespace DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting

noncomputable section

open scoped BigOperators InnerProductSpace ComplexConjugate

abbrev Ket (ι : Type*) := EuclideanSpace ℂ ι
abbrev Qubit := Ket (Fin 2)

/-- Coordinates of a simple tensor in the product orthonormal basis. -/
def tensor {ι κ : Type*} (u : Ket ι) (v : Ket κ) : Ket (ι × κ) :=
  WithLp.toLp 2 fun ij ↦ u ij.1 * v ij.2

@[simp] theorem tensor_apply {ι κ : Type*} (u : Ket ι) (v : Ket κ) (i : ι) (j : κ) :
    tensor u v (i, j) = u i * v j := rfl

theorem inner_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u v : Ket ι) (x y : Ket κ) :
    ⟪tensor u x, tensor v y⟫_ℂ = ⟪u, v⟫_ℂ * ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type,
    tensor_apply, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem idempotent_overlap {s : ℂ} (h : s = s ^ 2) : s = 0 ∨ s = 1 := by
  have h' : s * (s - 1) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h').imp_right sub_eq_zero.mp

/-- Exact vector cloning fixes the overlap under squaring. For normalized
inputs the nonorthogonal case even forces equality of the chosen kets. -/
theorem quantum_no_cloning {ι : Type*} [Fintype ι]
    (U : Ket (ι × ι) →ₗᵢ[ℂ] Ket (ι × ι)) {ψ φ blank : Ket ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hb : ‖blank‖ = 1)
    (cψ : U (tensor ψ blank) = tensor ψ ψ) (cφ : U (tensor φ blank) = tensor φ φ) :
    ⟪ψ, φ⟫_ℂ = ⟪ψ, φ⟫_ℂ ^ 2 ∧ (⟪ψ, φ⟫_ℂ = 0 ∨ (‖⟪ψ, φ⟫_ℂ‖ = 1 ∧ ψ = φ)) := by
  have h := U.inner_map_map (tensor ψ blank) (tensor φ blank)
  rw [cψ, cφ, inner_tensor, inner_tensor, inner_self_eq_one_of_norm_eq_one hb, mul_one] at h
  have hs : ⟪ψ, φ⟫_ℂ = ⟪ψ, φ⟫_ℂ ^ 2 := by simpa [sq] using h.symm
  refine ⟨hs, (idempotent_overlap hs).imp_right fun h1 ↦ ?_⟩
  exact ⟨by simp [h1], (inner_eq_one_iff_of_norm_eq_one hψ hφ).mp h1⟩

/-- Even with separate global phases on the cloned outputs, nonorthogonal
inputs must differ by a complex scalar of modulus one. -/
theorem quantum_no_cloning_rays {ι : Type*} [Fintype ι]
    (U : Ket (ι × ι) →ₗᵢ[ℂ] Ket (ι × ι)) {ψ φ blank : Ket ι} {a b : ℂ}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hb : ‖blank‖ = 1) (ha : ‖a‖ = 1) (hb' : ‖b‖ = 1)
    (cψ : U (tensor ψ blank) = a • tensor ψ ψ) (cφ : U (tensor φ blank) = b • tensor φ φ) :
    ⟪ψ, φ⟫_ℂ = 0 ∨ ∃ z : ℂ, ‖z‖ = 1 ∧ φ = z • ψ := by
  by_cases hz : ⟪ψ, φ⟫_ℂ = 0
  · exact Or.inl hz
  have overlap := U.inner_map_map (tensor ψ blank) (tensor φ blank)
  rw [cψ, cφ, inner_smul_left, inner_smul_right, inner_tensor, inner_tensor,
    inner_self_eq_one_of_norm_eq_one hb, mul_one] at overlap
  have hnorm := congrArg norm overlap
  simp only [norm_mul, Complex.norm_conj, ha, hb', one_mul] at hnorm
  have hone : ‖⟪ψ, φ⟫_ℂ‖ = 1 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr hz) (hnorm.trans (mul_one _).symm)
  have hψ₀ : ψ ≠ 0 := fun he ↦ by simp [he] at hψ
  have hφ₀ : φ ≠ 0 := fun he ↦ by simp [he] at hφ
  obtain ⟨z, _, hzφ⟩ := (norm_inner_eq_norm_iff hψ₀ hφ₀).mp (by simpa [hψ, hφ] using hone)
  refine Or.inr ⟨z, ?_, hzφ⟩
  simpa [hzφ, norm_smul, hψ] using hφ

def ketZero : Qubit := !₂[1, 0]
def ketOne : Qubit := !₂[0, 1]

private def r : ℝ := Real.sqrt (1 / 2)
private theorem r_sq : r * r = 1 / 2 := Real.mul_self_sqrt (by norm_num)
private theorem r_ne : r ≠ 0 := by unfold r; positivity

/-- The normalized equatorial ket for a phase of modulus one. -/
def equator (z : ℂ) : Qubit := !₂[(r : ℂ), (r : ℂ) * z]

def ketPlus : Qubit := equator 1

/-- The mixed coordinate of the tensor square detects the failure of linearity. -/
theorem no_universal_linear_cloner (blank : Qubit) :
    ¬ ∃ L : Ket (Fin 2 × Fin 2) →ₗ[ℂ] Ket (Fin 2 × Fin 2),
      L (tensor ketZero blank) = tensor ketZero ketZero ∧
      L (tensor ketOne blank) = tensor ketOne ketOne ∧
      L (tensor ketPlus blank) = tensor ketPlus ketPlus := by
  rintro ⟨L, h0, h1, hp⟩
  have expand : tensor ketPlus blank =
      (r : ℂ) • (tensor ketZero blank + tensor ketOne blank) := by
    ext ⟨i, j⟩
    fin_cases i <;> simp [ketPlus, equator, ketZero, ketOne, PiLp.smul_apply, PiLp.add_apply]
  rw [expand, map_smul, map_add, h0, h1] at hp
  have off := congrArg (fun v : Ket (Fin 2 × Fin 2) ↦ v (0, 1)) hp
  simp [ketZero, ketOne, ketPlus, equator, PiLp.smul_apply, PiLp.add_apply, r_ne] at off

/-- On a nonorthogonal pair, deleting the second copy transfers its complex
overlap to the environment. The final environment may depend on the input. -/
theorem deletion_ancilla_overlap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Ket ((ι × ι) × κ) →ₗᵢ[ℂ] Ket ((ι × ι) × κ)) {ψ φ blank : Ket ι}
    {a b c : Ket κ} (ha : ‖a‖ = 1) (hb : ‖blank‖ = 1) (hn : ⟪ψ, φ⟫_ℂ ≠ 0)
    (dψ : U (tensor (tensor ψ ψ) a) = tensor (tensor ψ blank) b)
    (dφ : U (tensor (tensor φ φ) a) = tensor (tensor φ blank) c) :
    ⟪b, c⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h := U.inner_map_map (tensor (tensor ψ ψ) a) (tensor (tensor φ φ) a)
  rw [dψ, dφ] at h
  simp only [inner_tensor, inner_self_eq_one_of_norm_eq_one ha,
    inner_self_eq_one_of_norm_eq_one hb, mul_one] at h
  exact mul_left_cancel₀ hn h

/-- A reversible device with fixed final ancilla cannot delete the duplicate
of two distinct, nonorthogonal unit kets, hence cannot delete an unknown copy. -/
theorem quantum_no_deleting {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ψ φ blank : Ket ι} {a final : Ket κ}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hb : ‖blank‖ = 1)
    (ha : ‖a‖ = 1) (hf : ‖final‖ = 1) (hn : ⟪ψ, φ⟫_ℂ ≠ 0) (hd : ψ ≠ φ) :
    ¬ ∃ U : Ket ((ι × ι) × κ) ≃ₗᵢ[ℂ] Ket ((ι × ι) × κ),
      U (tensor (tensor ψ ψ) a) = tensor (tensor ψ blank) final ∧
      U (tensor (tensor φ φ) a) = tensor (tensor φ blank) final := by
  rintro ⟨U, dψ, dφ⟩
  have h := deletion_ancilla_overlap U.toLinearIsometry ha hb hn dψ dφ
  rw [inner_self_eq_one_of_norm_eq_one hf] at h
  exact hd ((inner_eq_one_iff_of_norm_eq_one hψ hφ).mp h.symm)

/-! ## A six-state upper bound for general finite-environment cloners -/

abbrev Branch := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- A Kraus matrix for each environment outcome. Its indices are the first
output, the second output, and the input. Completeness is written as
preservation of total output probability for every input amplitude pair. -/
structure QubitCloner (κ : Type*) [Fintype κ] where
  kraus : κ → Branch
  complete : ∀ x y : ℂ, (∑ k, ∑ i, ∑ j,
    Complex.normSq (kraus k i j 0 * x + kraus k i j 1 * y)) =
      Complex.normSq x + Complex.normSq y

/-- The diagonal entries and the lower-left entry of a pure input projector. -/
structure Probe where
  p : ℝ
  q : ℝ
  s : ℂ

def projector (ψ : Qubit) : Probe :=
  ⟨Complex.normSq (ψ 0), Complex.normSq (ψ 1), conj (ψ 0) * ψ 1⟩

/-- Squared contraction of a two-by-two Kraus slice with the input projector. -/
def Probe.score (P : Probe) (M : Fin 2 → Fin 2 → ℂ) : ℝ :=
  Complex.normSq (P.p * M 0 0 + P.s * M 0 1 + conj P.s * M 1 0 + P.q * M 1 1)

/-- For a ket the score is precisely the Born weight of the projected output. -/
theorem score_projector (ψ : Qubit) (M : Fin 2 → Fin 2 → ℂ) :
    (projector ψ).score M = Complex.normSq
      (conj (ψ 0) * (M 0 0 * ψ 0 + M 0 1 * ψ 1) +
       conj (ψ 1) * (M 1 0 * ψ 0 + M 1 1 * ψ 1)) := by
  unfold Probe.score projector
  simp only [Complex.normSq_eq_conj_mul_self, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  congr 1
  ring

def swapOutputs (K : Branch) : Branch := fun i j t ↦ K j i t

/-- Sum over the unobserved output qubit in a single environment branch. -/
def marginal (P : Probe) (K : Branch) : ℝ :=
  ∑ j, P.score (fun i t ↦ K i j t)

/-- The two single-copy fidelities after tracing out the unused registers. -/
def fidelityA {κ : Type*} [Fintype κ] (C : QubitCloner κ) (ψ : Qubit) : ℝ :=
  ∑ k, marginal (projector ψ) (C.kraus k)

def fidelityB {κ : Type*} [Fintype κ] (C : QubitCloner κ) (ψ : Qubit) : ℝ :=
  ∑ k, marginal (projector ψ) (swapOutputs (C.kraus k))

def sixKets : Fin 6 → Qubit :=
  ![ketZero, ketOne, equator 1, equator (-1), equator Complex.I, equator (-Complex.I)]

def equatorialProbe (z : ℂ) : Probe := ⟨1/2, 1/2, (1/2 : ℂ) * z⟩

def sixProbes : Fin 6 → Probe :=
  ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, equatorialProbe 1, equatorialProbe (-1),
    equatorialProbe Complex.I, equatorialProbe (-Complex.I)]

theorem equator_projector (z : ℂ) (hz : Complex.normSq z = 1) :
    projector (equator z) = equatorialProbe z := by
  change Probe.mk (Complex.normSq (r : ℂ)) (Complex.normSq ((r : ℂ) * z))
    (conj (r : ℂ) * ((r : ℂ) * z)) = _
  simp [equatorialProbe, map_mul, hz, Complex.normSq_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, r_sq]

theorem projector_six (t : Fin 6) : projector (sixKets t) = sixProbes t := by
  fin_cases t <;> first
    | apply equator_projector; norm_num
    | norm_num [sixKets, sixProbes, ketZero, ketOne, projector]

theorem qubit_mass (ψ : Qubit) :
    Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = ‖ψ‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]

theorem six_unit (t : Fin 6) : ‖sixKets t‖ = 1 := by
  have h := congrArg (fun P : Probe ↦ P.p + P.q) (projector_six t)
  change Complex.normSq _ + Complex.normSq _ = _ at h
  rw [qubit_mass] at h
  have ht : (sixProbes t).p + (sixProbes t).q = 1 := by
    fin_cases t <;> norm_num [sixProbes, equatorialProbe]
  nlinarith [norm_nonneg (sixKets t)]

/-- The concrete inputs zero and plus already rule out a reversible universal deleter. -/
theorem no_universal_deleter {κ : Type*} [Fintype κ] (blank : Qubit) (a final : Ket κ)
    (hb : ‖blank‖ = 1) (ha : ‖a‖ = 1) (hf : ‖final‖ = 1) :
    ¬ ∃ U : Ket ((Fin 2 × Fin 2) × κ) ≃ₗᵢ[ℂ] Ket ((Fin 2 × Fin 2) × κ),
      ∀ ψ : Qubit, ‖ψ‖ = 1 →
        U (tensor (tensor ψ ψ) a) = tensor (tensor ψ blank) final := by
  rintro ⟨U, h⟩
  have h₀ : ‖ketZero‖ = 1 := six_unit 0
  have hPlus : ‖ketPlus‖ = 1 := six_unit 2
  have hov : ⟪ketZero, ketPlus⟫_ℂ ≠ 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, ketZero, ketPlus, equator, r_ne]
  have hd : ketZero ≠ ketPlus := by
    intro he
    have he1 := congrArg (fun v : Qubit ↦ v 1) he
    simp [ketZero, ketPlus, equator] at he1
    exact (Complex.ofReal_ne_zero.mpr r_ne) he1.symm
  exact quantum_no_deleting h₀ hPlus hb ha hf hov hd ⟨U, h _ h₀, h _ hPlus⟩

/-- The six Pauli eigenstates integrate the squared contraction exactly. -/
theorem six_score (M : Fin 2 → Fin 2 → ℂ) :
    (∑ t, (sixProbes t).score M) =
      Complex.normSq (M 0 0) + Complex.normSq (M 0 1) + Complex.normSq (M 1 0) +
      Complex.normSq (M 1 1) + Complex.normSq (M 0 0 + M 1 1) := by
  norm_num [Fin.sum_univ_succ, sixProbes, equatorialProbe, Probe.score,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private def mass (K : Branch) : ℝ :=
  ∑ i, ∑ j, (Complex.normSq (K i j 0) + Complex.normSq (K i j 1))

/-- The slack of the overlapping contractions is a sum of two squares. -/
private theorem contraction_bound (a f g : ℂ) :
    Complex.normSq (a + f) + Complex.normSq (a + g) ≤
      3 * (Complex.normSq a + Complex.normSq f + Complex.normSq g) := by
  have slack : 3 * (Complex.normSq a + Complex.normSq f + Complex.normSq g) -
      (Complex.normSq (a + f) + Complex.normSq (a + g)) =
      Complex.normSq (a - f - g) + Complex.normSq (f - g) := by
    simp [Complex.normSq_apply]
    ring
  linarith [Complex.normSq_nonneg (a - f - g), Complex.normSq_nonneg (f - g)]

private theorem branch_bound (K : Branch) :
    (∑ t, (marginal (sixProbes t) K + marginal (sixProbes t) (swapOutputs K))) ≤
      5 * mass K := by
  simp only [marginal, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin 6) (α := Fin 2)]
  simp only [six_score, mass, swapOutputs, Fin.sum_univ_two]
  have h₀ := contraction_bound (K 0 0 0) (K 0 1 1) (K 1 0 1)
  have h₁ := contraction_bound (K 1 1 1) (K 0 1 0) (K 1 0 0)
  rw [add_comm (K 1 1 1) (K 0 1 0), add_comm (K 1 1 1) (K 1 0 0)] at h₁
  linarith [Complex.normSq_nonneg (K 0 0 1), Complex.normSq_nonneg (K 1 1 0)]

private theorem total_mass {κ : Type*} [Fintype κ] (C : QubitCloner κ) :
    (∑ k, mass (C.kraus k)) = 2 := by
  have h₀ := C.complete 1 0
  have h₁ := C.complete 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add, map_one, map_zero] at h₀ h₁
  simp only [mass, Finset.sum_add_distrib, h₀, h₁]
  norm_num

/-- Universal lower guarantees for the two copies obey the six-state trade-off. -/
theorem universal_cloning_tradeoff {κ : Type*} [Fintype κ] (C : QubitCloner κ)
    {F G : ℝ} (hA : ∀ ψ : Qubit, ‖ψ‖ = 1 → F ≤ fidelityA C ψ)
    (hB : ∀ ψ : Qubit, ‖ψ‖ = 1 → G ≤ fidelityB C ψ) : F + G ≤ 5 / 3 := by
  have lower := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
    add_le_add (hA (sixKets t) (six_unit t)) (hB (sixKets t) (six_unit t))
  simp only [fidelityA, fidelityB, projector_six, ← Finset.sum_add_distrib] at lower
  rw [Finset.sum_comm] at lower
  have upper := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ branch_bound (C.kraus k)
  rw [← Finset.mul_sum, total_mass] at upper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at lower
  linarith

/-- No symmetric universal one-to-two qubit cloner exceeds single-copy fidelity 5/6. -/
theorem symmetric_cloning_fidelity_bound {κ : Type*} [Fintype κ] (C : QubitCloner κ)
    {F : ℝ} (h : ∀ ψ : Qubit, ‖ψ‖ = 1 → F ≤ fidelityA C ψ ∧ F ≤ fidelityB C ψ) :
    F ≤ 5 / 6 := by
  have bound := universal_cloning_tradeoff C (fun ψ hp ↦ (h ψ hp).1) (fun ψ hp ↦ (h ψ hp).2)
  linarith

/-- Perfect marginal recovery at both outputs would broadcast every pure qubit. -/
theorem no_universal_broadcaster {κ : Type*} [Fintype κ] (C : QubitCloner κ) :
    ¬ ∀ ψ : Qubit, ‖ψ‖ = 1 → fidelityA C ψ = 1 ∧ fidelityB C ψ = 1 := by
  intro h
  have bound := symmetric_cloning_fidelity_bound C (F := 1)
    (fun ψ hp ↦ ⟨(h ψ hp).1.ge, (h ψ hp).2.ge⟩)
  norm_num at bound

/-! ## A channel attaining the bound on every pure input -/

private def bhWeight : ℂ := (Real.sqrt (1 / 6) : ℝ)

private theorem bhWeight_mass : Complex.normSq bhWeight = 1 / 6 := by
  rw [bhWeight, Complex.normSq_ofReal]
  exact Real.mul_self_sqrt (by norm_num)

/-- The two terms place the input in opposite output slots. The environment
label fills the other slot, so each Kraus matrix is symmetric in its outputs. -/
private def bhRaw (k : Fin 2) : Branch := fun i j t ↦
  (if i = k ∧ j = t then 1 else 0) + (if j = k ∧ i = t then 1 else 0)

private theorem scaled_output (w a b x y : ℂ) :
    Complex.normSq (w * a * x + w * b * y) =
      Complex.normSq w * Complex.normSq (a * x + b * y) := by
  rw [← map_mul]
  congr 1
  ring

/-- The Bužek-Hillery one-to-two machine, with a two-dimensional environment. -/
def buzekHillery : QubitCloner (Fin 2) where
  kraus k i j t := bhWeight * bhRaw k i j t
  complete x y := by
    simp only [scaled_output, bhWeight_mass, Fin.sum_univ_two]
    norm_num [bhRaw, add_mul, ← two_mul, map_mul]
    ring

private theorem score_scale (P : Probe) (w : ℂ) (M : Fin 2 → Fin 2 → ℂ) :
    P.score (fun i t ↦ w * M i t) = Complex.normSq w * P.score M := by
  unfold Probe.score
  rw [← map_mul]
  congr 1
  ring

private theorem bh_marginal_sum (P : Probe) :
    (∑ k, marginal P (buzekHillery.kraus k)) =
      (1 / 6 : ℝ) * ((2 * P.p + P.q)^2 + (P.p + 2 * P.q)^2 + 2 * Complex.normSq P.s) := by
  simp only [buzekHillery, marginal, score_scale, bhWeight_mass, Fin.sum_univ_two]
  norm_num [Probe.score, bhRaw, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Both fidelities of the explicit channel equal 5/6, including for inputs
with genuinely complex relative phase. -/
theorem buzek_hillery_fidelity (ψ : Qubit) (hψ : ‖ψ‖ = 1) :
    fidelityA buzekHillery ψ = 5 / 6 ∧ fidelityB buzekHillery ψ = 5 / 6 := by
  have massψ := qubit_mass ψ
  rw [hψ, one_pow] at massψ
  have hA : fidelityA buzekHillery ψ = 5 / 6 := by
    rw [fidelityA, bh_marginal_sum]
    simp only [projector, map_mul, Complex.normSq_conj]
    calc
      _ = 5 / 6 * (Complex.normSq (ψ 0) + Complex.normSq (ψ 1)) ^ 2 := by ring
      _ = _ := by rw [massψ]; norm_num
  have symm (k : Fin 2) : swapOutputs (buzekHillery.kraus k) = buzekHillery.kraus k := by
    funext i j t
    change bhWeight * (_ + _) = bhWeight * (_ + _)
    rw [add_comm]
  exact ⟨hA, by simpa only [fidelityB, fidelityA, symm] using hA⟩

/-- A universal symmetric fidelity guarantee is feasible exactly up to 5/6. -/
theorem optimal_symmetric_cloning_fidelity (F : ℝ) :
    (∃ (n : ℕ) (C : QubitCloner (Fin n)), ∀ ψ : Qubit, ‖ψ‖ = 1 →
      F ≤ fidelityA C ψ ∧ F ≤ fidelityB C ψ) ↔ F ≤ 5 / 6 := by
  constructor
  · rintro ⟨n, C, h⟩
    exact symmetric_cloning_fidelity_bound C h
  · intro h
    refine ⟨2, buzekHillery, fun ψ hψ ↦ ?_⟩
    obtain ⟨hA, hB⟩ := buzek_hillery_fidelity ψ hψ
    exact ⟨hA ▸ h, hB ▸ h⟩

end

end DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
