import QuantumInfo.States.Mixed.MState
import QuantumInfo.Channels.CPTP
import QuantumInfo.Channels.DegradableOrder
import QuantumInfo.Entropy.VonNeumann
import QuantumInfo.Entropy.DPI
import QuantumInfo.Entropy.SSA
import QuantumInfo.Measurements.POVM
import QuantumInfo.ResourceTheory.SteinsLemma
import DDF.Physics.QuantumDecoherenceAndMeasurement
import DDF.Interop.MathlibKLDataProcessing

/-!
# Quantum Entropy, Strong Subadditivity, Channel Degradation, and Quantum Stein's Lemma

Grounds DDF's information, observation, and decoherence layer directly in
official `Physlib` / `QuantumInfo` Lean 4 theorems (including the 2025-2026
formalizations of the Data Processing Inequality for sandwiched Rényi relative
entropy, Strong Subadditivity and weak monotonicity, the Degradable Channel
Preorder, and the Generalized Quantum Stein's Lemma):

1. **States, evolution, and restriction:** Keeps every matrix entry in the
   chosen finite basis, identifying joint unitary evolution with unitary
   conjugation and discarding an environment with the right partial trace.
2. **Diagonal states and classical KL:** Proves that quantum relative entropy
   on diagonal preparations matches both DDF's extended KL in bits and Mathlib's
   measure-theoretic `InformationTheory.klDiv` in nats.
3. **Quantum Degradable Channel Order (non-commutative Fiber-Quotient Law):**
   Proves that whenever quantum channel `Λ₁` degrades to `Λ₂`, every sandwiched
   Rényi divergence (`α ≥ 1`) and standard Umegaki relative entropy contracts
   monotonically (`degradable_contracts_sandwichedRenyi`,
   `degradable_contracts_relativeEntropy`).
4. **Strong Subadditivity and Monogamy of Quantum Entanglement:** Proves that
   discarding part of an observation environment can never increase quantum
   mutual information (`I(A; BC) ≥ I(A; B)`), that quantum conditional mutual
   information is always nonnegative (`QCMI ≥ 0`), and that deep quantum
   entanglement is monogamous: if `S(A|B) < 0`, then `S(A|C) > 0` strictly.
5. **Generalized Quantum Stein's Lemma:** Directly bridges Hayashi and
   Yamasaki's theorem (`SteinsLemma.limit_hypotesting_eq_limit_rel_entropy`),
   showing that the exact asymptotic exponential rate of optimal quantum
   hypothesis testing against all free states equals the regularized quantum
   relative entropy of resource (`𝑅ᵣ∞ ρ`).
-/

namespace DDF.Groundings.QuantumInfoEntropyDPIBridge

open Finset
open scoped Matrix ENNReal ComplexOrder
open DDF.Physics.QuantumDecoherenceAndMeasurement
open DDF.Foundations.InformationAndCoding
open DDF.Interop.MathlibKLDataProcessing

noncomputable section

variable {S E T : Type*} [Fintype S] [DecidableEq S]
  [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]

/-! ## States, evolution and restriction -/

/-- Bundle the same positive trace-one matrix in either representation. -/
def stateEquiv : Density S ≃ MState S where
  toFun ρ :=
    { M := ⟨ρ.matrix, ρ.positive.isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr ρ.positive
      tr := congrArg Complex.re ρ.trace_one }
  invFun ρ := ⟨ρ.m, ρ.psd, ρ.tr'⟩
  left_inv _ := Density.ext rfl
  right_inv _ := MState.ext_m rfl

/-- Spectral entropy in bits, expressed entirely in terms of the official state. -/
theorem entropyBits_eq_vonNeumann_div (ρ : Density S) :
    ρ.entropyBits = Sᵥₙ (stateEquiv ρ) / Real.log 2 := by
  unfold Density.entropyBits entropy entropyTerm
  rw [← Finset.sum_div]
  rfl

/-- Transport of a closed evolution to the unitary channel on mixed states. -/
theorem unitaryChannel_evolved (U : Matrix.unitaryGroup S ℂ) (ρ : Density S) :
    CPTPMap.ofUnitary U (stateEquiv ρ) =
      stateEquiv (ρ.evolved U.val U.property.1) := by
  rw [CPTPMap.ofUnitary_eq_conj]
  exact MState.ext_m rfl

/-- Entropy conservation in nats follows from the spectral invariant in bits. -/
theorem vonNeumann_unitaryChannel (U : Matrix.unitaryGroup S ℂ) (ρ : MState S) :
    Sᵥₙ (CPTPMap.ofUnitary U ρ) = Sᵥₙ ρ := by
  obtain ⟨r, rfl⟩ := stateEquiv.surjective ρ
  rw [unitaryChannel_evolved]
  apply (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp
  rw [← entropyBits_eq_vonNeumann_div, ← entropyBits_eq_vonNeumann_div]
  exact r.entropyBits_evolved U.property.1

/-- The environment index summed by the channel is the second DDF index. -/
theorem discard_eq_reduced (ρ : Density (S × E)) :
    (CPTPMap.traceRight (d₁ := S) (d₂ := E)) (stateEquiv ρ) = stateEquiv ρ.reduced := by
  rw [CPTPMap.traceRight_eq_MState_traceRight]
  apply MState.ext_m
  ext i j
  exact (partialTrace_apply ρ.matrix i j).symm

/-- Processing the retained system after discarding the environment obeys DPI. -/
theorem processed_reduced_le (Φ : CPTPMap S T) (ρ σ : Density (S × E)) :
    𝐃(Φ (stateEquiv ρ.reduced)‖Φ (stateEquiv σ.reduced)) ≤
      𝐃(stateEquiv ρ‖stateEquiv σ) := by
  rw [← discard_eq_reduced, ← discard_eq_reduced]
  have hd := sandwichedRenyiEntropy_DPI_eq_one (stateEquiv ρ) (stateEquiv σ)
    (CPTPMap.traceRight (d₁ := S) (d₂ := E))
  exact (sandwichedRenyiEntropy_DPI_eq_one _ _ Φ).trans hd

/-- Tracing out the probe after a joint unitary contracts every sandwiched
Rényi divergence of order at least one. -/
theorem evolved_reduced_renyi_le (a : ℝ) (ha : 1 ≤ a)
    (U : Matrix.unitaryGroup (S × E) ℂ) (ρ σ : Density (S × E)) :
    D̃_ a(stateEquiv (ρ.evolved U.val U.property.1).reduced‖
        stateEquiv (σ.evolved U.val U.property.1).reduced) ≤
      D̃_ a(stateEquiv ρ‖stateEquiv σ) := by
  rw [← discard_eq_reduced, ← discard_eq_reduced,
    ← unitaryChannel_evolved, ← unitaryChannel_evolved]
  have hu := sandwichedRenyiEntropy_DPI ha (stateEquiv ρ) (stateEquiv σ) (CPTPMap.ofUnitary U)
  exact (sandwichedRenyiEntropy_DPI ha _ _ (CPTPMap.traceRight (d₁ := S) (d₂ := E))).trans hu

/-! ## Diagonal states and finite probability laws -/

variable {p q : S → ℝ}

/-- Encode the masses as a density operator in the given basis. -/
def diagonalState (hp : IsProbabilityOn univ p) : MState S :=
  MState.ofClassical (ProbDistribution.mk' p (fun i ↦ hp.1 i (mem_univ i)) hp.2)

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Functional calculus on a diagonal matrix recovers Shannon entropy,
including the contribution of a zero atom. -/
theorem diagonal_vonNeumann (hp : IsProbabilityOn univ p) :
    Sᵥₙ (diagonalState hp) = entropy univ p * Real.log 2 := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  change ((HermitianMat.diagonal ℂ p).cfc Real.negMulLog).trace = _
  rw [HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal, entropy, Finset.sum_mul]
  exact sum_congr rfl fun i _ ↦ (div_mul_cancel₀ _ log_two_pos.ne').symm

/-- Kernel membership of a diagonal density is a coordinatewise test. -/
private theorem mem_diagonal_ker (hp : IsProbabilityOn univ p) (v : EuclideanSpace ℂ S) :
    v ∈ (diagonalState hp).M.ker ↔ ∀ i, (p i : ℂ) * v i = 0 := by
  rw [HermitianMat.mem_ker_iff_mulVec_zero, funext_iff]
  exact forall_congr' fun i ↦ by
    change (Matrix.diagonal (fun j ↦ (p j : ℂ)) *ᵥ ⇑v) i = 0 ↔ _
    rw [Matrix.mulVec_diagonal]

/-- A missing reference atom is witnessed by its basis vector in the kernel. -/
theorem diagonal_ker_le_iff (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    (diagonalState hq).M.ker ≤ (diagonalState hp).M.ker ↔ SupportIncluded univ p q := by
  constructor
  · intro h i _ hi
    by_contra! hz
    have hqz : q i = 0 := le_antisymm hz (hq.1 i (mem_univ i))
    let v : EuclideanSpace ℂ S := WithLp.toLp 2 (Pi.single i 1)
    have hv : v ∈ (diagonalState hq).M.ker := by
      apply (mem_diagonal_ker hq v).2
      intro j
      by_cases hj : j = i <;> simp [v, hj, hqz]
    have hz' := (mem_diagonal_ker hp v).1 (h hv) i
    simp [v, hi.ne'] at hz'
  · intro hs v hv
    apply (mem_diagonal_ker hp v).2
    intro i
    by_cases hi : p i = 0
    · simp [hi]
    · have hqi := (hs i (mem_univ i) ((hp.1 i (mem_univ i)).lt_of_ne (Ne.symm hi))).ne'
      have hv' := (mem_diagonal_ker hq v).1 hv i
      simp [(mul_eq_zero.mp hv').resolve_left (by exact_mod_cast hqi)]

/-- Diagonal logarithms turn the matrix inner product into an atomic sum. -/
private theorem diagonal_log_inner (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    inner ℝ (diagonalState hp).M (diagonalState hq).M.log = ∑ i, p i * Real.log (q i) := by
  change inner ℝ (HermitianMat.diagonal ℂ p) ((HermitianMat.diagonal ℂ q).cfc Real.log) = _
  rw [HermitianMat.cfc_diagonal, HermitianMat.inner_eq_re_trace, HermitianMat.diagonal_mat,
    HermitianMat.diagonal_mat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [← Complex.ofReal_mul, ← Complex.ofReal_sum]

/-- The quantum divergence of two classical preparations is precisely the
extended KL in bits multiplied by the natural logarithm of two. -/
theorem diagonal_relativeEntropy (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    𝐃(diagonalState hp‖diagonalState hq) = ENNReal.ofReal (Real.log 2) * extendedKL hp hq := by
  by_cases hs : SupportIncluded univ p q
  · have hk := (diagonal_ker_le_iff hp hq).2 hs
    have hsum : ∑ i, p i * Real.log (p i / q i) =
        (∑ i, p i * Real.log (p i)) - ∑ i, p i * Real.log (q i) := by
      rw [← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : p i = 0
      · simp [hi]
      · have hqi := (hs i (mem_univ i) ((hp.1 i (mem_univ i)).lt_of_ne (Ne.symm hi))).ne'
        rw [Real.log_div hi hqi, mul_sub]
    have hscale (x : ℝ) : Real.log 2 * (x / Real.log 2) = x := by field_simp [log_two_pos.ne']
    rw [extendedKL_of_supported hp hq hs, ← ENNReal.ofReal_coe_nnreal, coe_finiteKL,
      ← ENNReal.ofReal_mul log_two_pos.le, klDivergence, hscale, hsum]
    have h := congrArg EReal.toReal (qRelativeEnt_ker hk)
    rw [EReal.toReal_coe_ennreal, EReal.toReal_coe, inner_sub_right,
      diagonal_log_inner, diagonal_log_inner] at h
    rw [← h, ENNReal.ofReal_toReal (qRelativeEnt_ne_top_iff.mpr hk)]
  · rw [qRelativeEnt_eq_top_iff.mpr (fun hk ↦ hs ((diagonal_ker_le_iff hp hq).1 hk)),
      extendedKL, dite_eq_right hs, ENNReal.mul_top (ENNReal.ofReal_pos.mpr log_two_pos).ne']

/-- On diagonal preparations the quantum relative entropy is also Mathlib's
measure-theoretic divergence in nats, even with a missing reference atom. -/
theorem diagonal_relativeEntropy_eq_klDiv [MeasurableSpace S] [MeasurableSingletonClass S]
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    𝐃(diagonalState hp‖diagonalState hq) =
      InformationTheory.klDiv (discreteMeasure hp) (discreteMeasure hq) := by
  rw [diagonal_relativeEntropy, klDiv_eq_log_two_mul_extendedKL]

/-! ## Local measurements and classical postprocessing -/

omit [DecidableEq T] in
/-- The probability law read from a Physlib measurement in the DDF convention. -/
theorem outcome_isProbabilityOn (M : POVM T S) (ρ : MState S) :
    IsProbabilityOn univ (fun i ↦ (M.measure ρ i : ℝ)) :=
  ⟨fun i _ ↦ (M.measure ρ i).zero_le_coe, (M.measure ρ).normalized⟩

/-- The classical readout of a subsystem is bounded by the distinguishability
of the joint inputs. The measurement can have any finite set of outcomes. -/
theorem reduced_measurement_KL_le (M : POVM T S) (ρ σ : Density (S × E)) :
    ENNReal.ofReal (Real.log 2) *
      extendedKL (outcome_isProbabilityOn M (stateEquiv ρ.reduced))
        (outcome_isProbabilityOn M (stateEquiv σ.reduced)) ≤ 𝐃(stateEquiv ρ‖stateEquiv σ) := by
  have h := processed_reduced_le M.measureDiscard ρ σ
  rw [POVM.measureDiscard_apply, POVM.measureDiscard_apply] at h
  rw [← diagonal_relativeEntropy]
  exact h

/-- Applying the same stochastic rows to two local measurement records preserves
the joint-state upper bound, including when the input divergence is infinite. -/
theorem recorded_measurement_KL_le {R : Type*} [Fintype R] (M : POVM T S)
    (ρ σ : Density (S × E)) {rows : T → R → ℝ} (hr : ∀ i, IsProbabilityOn univ (rows i)) :
    ENNReal.ofReal (Real.log 2) *
      extendedKL (outputMass_isProbabilityOn (outcome_isProbabilityOn M (stateEquiv ρ.reduced)) hr)
        (outputMass_isProbabilityOn (outcome_isProbabilityOn M (stateEquiv σ.reduced)) hr) ≤
      𝐃(stateEquiv ρ‖stateEquiv σ) :=
  (mul_le_mul_right (extendedKL_outputMass_le _ _ hr) _).trans (reduced_measurement_KL_le M ρ σ)

/-! ## A probe realization of basis dephasing -/

/-- Adjoin an uncorrelated environment in state `τ` by tensor product. -/
def adjoinEnvironment (τ : MState E) : CPTPMap S (S × E) where
  toFun A := Matrix.kroneckerMap (· * ·) A τ.m
  map_add' := by simp [Matrix.add_kronecker]
  map_smul' := by simp [Matrix.smul_kronecker]
  cp := MatrixMap.kron_kronecker_const τ.psd
  TP := by intro; simp [Matrix.trace_kronecker]

private def copyUnitary : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  ⟨copyGate.permMatrix ℂ, copyGate_unitary, mul_eq_one_comm.mp copyGate_unitary⟩

/-- Prepare the probe at zero, apply controlled NOT and discard the probe. -/
def dephasingChannel : CPTPMap Bool Bool :=
  CPTPMap.traceRight.compose ((CPTPMap.ofUnitary copyUnitary).compose
    (adjoinEnvironment (MState.pure (Ket.basis false))))

private theorem prepared_probe_matrix (ρ : MState Bool) :
    (adjoinEnvironment (S := Bool) (MState.pure (Ket.basis false)) ρ).m = readyProbe ρ.m := by
  ext ⟨i, e⟩ ⟨j, f⟩
  change ρ.m i j * (MState.pure (Ket.basis false)).m e f = _
  rw [MState.pure_apply]
  cases e <;> cases f <;> simp [Ket.basis, Ket.apply, readyProbe]

/-- For every input the channel retains exactly the diagonal of its density
matrix. The calculation uses the DDF coupling before tracing the probe out. -/
theorem dephasingChannel_matrix (ρ : MState Bool) :
    (dephasingChannel ρ).m = Matrix.diagonal (fun i ↦ ρ.m i i) := by
  let joint := adjoinEnvironment (S := Bool) (MState.pure (Ket.basis false)) ρ
  have hj : joint.m = readyProbe ρ.m := prepared_probe_matrix ρ
  have hu : (CPTPMap.ofUnitary copyUnitary joint).m = coupled ρ.m := by
    change evolve (copyGate.permMatrix ℂ) joint.m = evolve _ (readyProbe ρ.m)
    rw [hj]
  have hd := discard_eq_reduced (stateEquiv.symm (CPTPMap.ofUnitary copyUnitary joint))
  rw [stateEquiv.apply_symm_apply] at hd
  change ((CPTPMap.traceRight (d₁ := Bool) (d₂ := Bool)) (CPTPMap.ofUnitary copyUnitary joint)).m = _
  rw [hd]
  change partialTrace (CPTPMap.ofUnitary copyUnitary joint).m = _
  rw [hu, reduced_coupled]

/-! ## A Bell pair with a relative sign -/

/-- A DDF normalization in the complex dot product also normalizes a Physlib ket. -/
private def ketOfVector (v : S → ℂ) (hv : v ⬝ᵥ star v = 1) : Ket S where
  vec := v
  normalized' := by
    have h (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    change ∑ i, v i * star (v i) = 1 at hv
    simp_rw [h] at hv
    exact_mod_cast hv

/-- The joint state after coupling the normalized qubit to its probe. -/
def bellState (m : Bool) : MState (Bool × Bool) :=
  stateEquiv (pureState (bellKet m) (bell_normalized m))

/-- Either phase is pure on the joint system. -/
theorem bell_entropy (m : Bool) : Sᵥₙ (bellState m) = 0 := by
  have h : bellState m = MState.pure (ketOfVector _ (bell_normalized m)) := MState.ext_m rfl
  rw [h, Sᵥₙ_of_pure_zero]

/-- The marginal is the classical fair bit for both choices of relative sign. -/
theorem discard_bell (m : Bool) :
    (CPTPMap.traceRight (d₁ := Bool) (d₂ := Bool)) (bellState m) =
      diagonalState fairBit_isProbabilityOn := by
  rw [bellState, discard_eq_reduced]
  apply MState.ext_m
  change partialTrace (projector (bellKet m)) = Matrix.diagonal (fun i ↦ (fairBit i : ℂ))
  rw [reduced_bell]
  simp [mixedQubit, fairBit]

/-- Discarding the probe increases the single-state entropy by exactly one bit. -/
theorem bell_entropy_gain (m : Bool) :
    Sᵥₙ ((CPTPMap.traceRight (d₁ := Bool) (d₂ := Bool)) (bellState m)) -
      Sᵥₙ (bellState m) = Real.log 2 := by
  rw [discard_bell, diagonal_vonNeumann, entropy_fairBit, bell_entropy, one_mul, sub_zero]

/-- The positive-phase ket belongs to the negative-phase kernel but not its own.
Thus the two joint phases have infinite Umegaki divergence. -/
theorem bell_joint_divergence : 𝐃(bellState false‖bellState true) = ⊤ := by
  apply qRelativeEnt_eq_top_iff.mpr
  intro hk
  let v : EuclideanSpace ℂ (Bool × Bool) := WithLp.toLp 2 (bellKet false)
  have horth : star (bellKet true) ⬝ᵥ bellKet false = 0 := by
    simp [dotProduct, Fintype.sum_prod_type, bellKet, qubitKet]
  have hker : v ∈ (bellState true).M.ker := by
    rw [HermitianMat.mem_ker_iff_mulVec_zero]
    change Matrix.vecMulVec (bellKet true) (star (bellKet true)) *ᵥ bellKet false = 0
    rw [Matrix.vecMulVec_mulVec, horth]
    simp
  have hv := (HermitianMat.mem_ker_iff_mulVec_zero _ v).1 (hk hker)
  change Matrix.vecMulVec (bellKet false) (star (bellKet false)) *ᵥ bellKet false = 0 at hv
  rw [Matrix.vecMulVec_mulVec, dotProduct_comm, bell_normalized] at hv
  have hzero : bellKet false = 0 := by simpa using hv
  have hn := bell_normalized false
  simp [hzero] at hn

/-- Even an arbitrary channel on the retained qubit cannot recover the phase
distinguishability lost in the partial trace. -/
theorem bell_strict_contraction (Φ : CPTPMap Bool T) :
    𝐃(Φ (bellState false).traceRight‖Φ (bellState true).traceRight) <
      𝐃(bellState false‖bellState true) := by
  rw [← CPTPMap.traceRight_eq_MState_traceRight, ← CPTPMap.traceRight_eq_MState_traceRight,
    discard_bell, discard_bell, qRelEntropy_self, bell_joint_divergence]
  exact ENNReal.zero_lt_top

/-! ## Quantum Degradable Channel Order (Non-Commutative Fiber-Quotient Law) -/

/-- Whenever quantum channel `Λ₁` degrades to `Λ₂` (meaning `Λ₂ = D ∘ Λ₁` for
some physical post-processing CPTP channel `D`), every sandwiched Rényi
relative entropy of order `α ≥ 1` contracts monotonically. This is the exact
non-commutative quantum generalization of DDF's Fiber-Quotient Law. -/
theorem degradable_contracts_sandwichedRenyi {dIn dOut₁ dOut₂ : Type*}
    [Fintype dIn] [DecidableEq dIn] [Fintype dOut₁] [DecidableEq dOut₁]
    [Fintype dOut₂] [DecidableEq dOut₂]
    {α : ℝ} (hα : 1 ≤ α)
    (Λ₁ : CPTPMap dIn dOut₁) (Λ₂ : CPTPMap dIn dOut₂)
    (hdeg : Λ₁.IsDegradableTo Λ₂) (ρ σ : MState dIn) :
    D̃_ α(Λ₂ ρ‖Λ₂ σ) ≤ D̃_ α(Λ₁ ρ‖Λ₁ σ) := by
  obtain ⟨D, hD⟩ := hdeg
  rw [← hD]
  exact sandwichedRenyiEntropy_DPI hα (Λ₁ ρ) (Λ₁ σ) D

/-- Specialization of degradable channel contraction to standard Umegaki
quantum relative entropy `𝐃(·‖·)`: post-processing degradation can never
increase quantum distinguishability between states. -/
theorem degradable_contracts_relativeEntropy {dIn dOut₁ dOut₂ : Type*}
    [Fintype dIn] [DecidableEq dIn] [Fintype dOut₁] [DecidableEq dOut₁]
    [Fintype dOut₂] [DecidableEq dOut₂]
    (Λ₁ : CPTPMap dIn dOut₁) (Λ₂ : CPTPMap dIn dOut₂)
    (hdeg : Λ₁.IsDegradableTo Λ₂) (ρ σ : MState dIn) :
    𝐃(Λ₂ ρ‖Λ₂ σ) ≤ 𝐃(Λ₁ ρ‖Λ₁ σ) := by
  obtain ⟨D, hD⟩ := hdeg
  rw [← hD]
  exact sandwichedRenyiEntropy_DPI_eq_one (Λ₁ ρ) (Λ₁ σ) D

/-! ## Strong Subadditivity and Monogamy of Quantum Correlation (`SSA`) -/

/-- Strong Subadditivity in mutual-information form: discarding subsystem `C`
can never increase quantum mutual information (`I(A; BC) ≥ I(A; B)`). -/
theorem quantum_mutualInfo_monotone_under_discard
    {d₁ d₂ d₃ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]
    (ρ₁₂₃ : MState (d₁ × d₂ × d₃)) :
    qMutualInfo ρ₁₂₃.assoc'.traceRight ≤ qMutualInfo ρ₁₂₃ :=
  qMutualInfo_strong_subadditivity ρ₁₂₃

/-- Quantum conditional mutual information `I(A : C | B)` is always
nonnegative on every tripartite quantum state. -/
theorem quantum_conditional_mutualInfo_nonneg
    {dA dB dC : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (ρ : MState (dA × dB × dC)) :
    0 ≤ qcmi ρ :=
  qcmi_nonneg ρ

/-- Monogamy of negative quantum conditional entropy (derived directly from
weak monotonicity `S(A|B) + S(A|C) ≥ 0`): if subsystem `A` shares genuine
quantum entanglement with `B` witnessed by strictly negative conditional
entropy `S(A|B) < 0`, then its conditional entropy with any third subsystem `C`
must be strictly positive (`S(A|C) > 0`). Deep quantum coherence cannot be
freely broadcast to multiple independent partners at once. -/
theorem quantum_entanglement_monogamy_conditional_entropy
    {dA dB dC : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (ρ : MState (dA × dB × dC))
    (hEntAB : qConditionalEnt ρ.assoc'.traceRight < 0) :
    0 < qConditionalEnt ρ.SWAP.assoc.traceLeft.SWAP := by
  have hwm := Sᵥₙ_weak_monotonicity ρ
  dsimp only at hwm
  linarith

/-! ## Generalized Quantum Stein's Lemma (Distinguishability = Resource Entropy) -/

section QuantumSteinsLemmaBridge

open NNReal Topology
open ResourcePretheory FreeStateTheory UnitalPretheory UnitalFreeStateTheory
open scoped Prob OptimalHypothesisRate

/-- Direct bridge to the 2025-2026 Lean 4 Generalized Quantum Stein's Lemma
(Hayashi and Yamasaki, formalized in `Physlib`'s `QuantumInfo.ResourceTheory`):
for any state `ρ` in a unital free-state resource theory and any error tolerance
`0 < ε < 1`, there exists a single finite asymptotic limit `d` (the regularized
quantum relative entropy of resource `𝑅ᵣ∞ ρ`) to which BOTH:
1. the optimal asymptotic quantum hypothesis-testing exponent against all free
   states (`-log β_ε(ρ⊗^n ‖ IsFree) / n`), and
2. the regularized minimum quantum relative entropy from all free states
   (`inf_{σ ∈ IsFree} D(ρ⊗^n ‖ σ) / n`)
converge. Epistemic distinguishability and physical resource distance coincide
exactly in the asymptotic limit. -/
theorem quantum_asymptotic_distinguishability_eq_resource_entropy
    {ι : Type*} [UnitalFreeStateTheory ι] {i : ι}
    (ρ : MState (H i)) (ε : Prob) (hε : 0 < ε ∧ ε < 1) :
    ∃ d : ℝ≥0,
      Filter.atTop.Tendsto (fun n ↦ Prob.negLog (β_ ε(ρ ⊗ᵣ^[n]‖IsFree)) / n) (𝓝 d) ∧
      Filter.atTop.Tendsto (fun n ↦ (⨅ σ ∈ IsFree, 𝐃(ρ ⊗ᵣ^[n]‖σ)) / n) (𝓝 d) :=
  SteinsLemma.limit_hypotesting_eq_limit_rel_entropy ρ ε hε

end QuantumSteinsLemmaBridge

end

end DDF.Groundings.QuantumInfoEntropyDPIBridge
