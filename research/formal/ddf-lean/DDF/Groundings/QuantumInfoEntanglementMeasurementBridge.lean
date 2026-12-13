import QuantumInfo.States.Entanglement
import QuantumInfo.States.Pure.BlochSphere
import QuantumInfo.Measurements.POVM
import DDF.Physics.QuantumStatesAndObservables
import DDF.Physics.QuantumEntanglementAndBellInequality

/-!
# Finite measurement probabilities, purity and separability

All state conversions preserve the underlying complex matrix. Thus the trace pairing
identifies individual outcome probabilities even when the effect and state do not commute.
For two systems, the same pairing takes tensor products to products of probabilities.
This connects convex decompositions into product states with finite local models.
-/

namespace DDF.Groundings.QuantumInfoEntanglementMeasurementBridge

open scoped BigOperators ComplexOrder Kronecker HermitianMat RealInnerProductSpace
open DDF.Foundations.InformationAndCoding (IsProbabilityOn)
open DDF.Physics.QuantumStatesAndObservables
open DDF.Physics.QuantumEntanglementAndBellInequality
  (Density joint LocalModel sign responseProbability chsh no_signaling singlet
    spinMeasurement singletCorrelation singlet_joint singlet_chsh_violation)
open DDF.Physics.QuantumEntanglementAndBellInequality renaming POVM → BellPOVM

noncomputable section

variable {d e X Y : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable [Fintype X] [Fintype Y]

/-- The two density-state records classify exactly the same matrices. -/
def densityEquiv : MState d ≃ DensityState d where
  toFun ρ := ⟨ρ.m, ρ.psd, ρ.tr'⟩
  invFun ρ := {
    M := ⟨ρ.matrix, ρ.positive.isHermitian⟩
    nonneg := HermitianMat.zero_le_iff.mpr ρ.positive
    tr := by
      change ρ.matrix.trace.re = 1
      rw [ρ.trace_one, Complex.one_re] }
  left_inv _ := MState.ext_m rfl
  right_inv _ := rfl

/-- The state representation used by the joint Born law. -/
def bellDensityEquiv : MState d ≃ Density d := densityEquiv

/-- Reorder the input and outcome indices and bundle the positive effects as Hermitian matrices. -/
def povmEquiv : POVM X d ≃ BellPOVM d X where
  toFun P := {
    effect := fun x ↦ (P.mats x).mat
    positive := fun x ↦ HermitianMat.zero_le_iff.mp (P.nonneg x)
    complete := by
      simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
        congrArg HermitianMat.mat P.normalized }
  invFun P := {
    mats := fun x ↦ ⟨P.effect x, (P.positive x).isHermitian⟩
    nonneg := fun x ↦ HermitianMat.zero_le_iff.mpr (P.positive x)
    normalized := by
      apply Subtype.ext
      exact (HermitianMat.mat_finset_sum _ _).trans P.complete }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The official outcome weight equals the DDF Born expectation of the very same effect. -/
theorem measure_eq_expectation (P : POVM X d) (ρ : MState d) (x : X) :
    (P.measure ρ x : ℝ) = expectation (densityEquiv ρ) (P.mats x).mat := by
  change ((P.mats x).mat * ρ.m).trace.re = (ρ.m * (P.mats x).mat).trace.re
  rw [Matrix.trace_mul_comm]

/-- Arbitrary positive effects give a normalized probability law in the DDF sense. -/
theorem effects_isProbabilityOn (P : POVM X d) (ρ : MState d) :
    IsProbabilityOn Finset.univ (fun x ↦ expectation (densityEquiv ρ) (P.mats x).mat) := by
  simp_rw [← measure_eq_expectation]
  exact ⟨fun _ _ ↦ Prob.zero_le_coe, (P.measure ρ).normalized⟩

/-- Every finite DDF projective measurement induces an official POVM. -/
def projectivePOVM (P : ProjectiveMeasurement d X) : POVM X d :=
  povmEquiv.symm P.toPOVM

/-- Reading out a projective measurement on the classical output register recovers its Born law. -/
theorem projective_readout (P : ProjectiveMeasurement d X) [DecidableEq X]
    (ρ : DensityState d) (x : X) :
    (((projectivePOVM P).measureDiscard (densityEquiv.symm ρ)).m x x).re =
      expectation ρ (P.proj x) := by
  rw [POVM.measureDiscard_apply]
  change (Matrix.diagonal (fun i : X ↦ ((projectivePOVM P).measure (densityEquiv.symm ρ) i : ℂ))
    x x).re = _
  rw [Matrix.diagonal_apply_eq, Complex.ofReal_re, measure_eq_expectation,
    Equiv.apply_symm_apply]
  rfl

/-! ## Qubit purity and the Bloch sphere -/

/-- Purity as a probability and purity as a real trace agree in every finite dimension. -/
theorem purity_eq_ddf (ρ : MState d) : (ρ.purity : ℝ) = purity (densityEquiv ρ) := by
  exact HermitianMat.inner_eq_re_trace ρ.M ρ.M

/-- A qubit attains the upper endpoint exactly when it is represented by a ket. -/
theorem qubit_purity_interval (ρ : MState (Fin 2)) :
    1 / 2 ≤ (ρ.purity : ℝ) ∧ (ρ.purity : ℝ) ≤ 1 ∧
      (IsPure (densityEquiv ρ) ↔ ∃ ψ, ρ = MState.pure ψ) := by
  obtain ⟨hl, hu⟩ := qubit_purity_bounds (densityEquiv ρ)
  rw [← purity_eq_ddf] at hl hu
  refine ⟨hl, hu, ?_⟩
  rw [qubit_pure_iff_purity_one, ← purity_eq_ddf, MState.pure_iff_purity_one]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- Cartesian coordinates on the official unit sphere saturate the DDF Bloch-ball constraint. -/
theorem sphere_radius (p : BlochSphere) : radiusSq (p.val 0) (p.val 1) (p.val 2) = 1 := by
  have hn : ‖p.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hsq : ‖p.val‖ ^ 2 = 1 := by rw [hn, one_pow]
  simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, radiusSq,
    add_assoc] using hsq

/-- The density state associated with a point of the Bloch sphere. -/
def sphereState (p : BlochSphere) : MState (Fin 2) :=
  densityEquiv.symm (blochState (p.val 0) (p.val 1) (p.val 2) (sphere_radius p).le)

/-- The image of the sphere consists precisely of the pure qubit states. -/
theorem exists_sphereState_iff (ρ : MState (Fin 2)) :
    (∃ p : BlochSphere, sphereState p = ρ) ↔ ∃ ψ, ρ = MState.pure ψ := by
  rw [← (qubit_purity_interval ρ).2.2]
  constructor
  · rintro ⟨p, rfl⟩
    exact (pure_iff_radius (ρ := densityEquiv (sphereState p)) rfl).2 (sphere_radius p)
  · intro hp
    obtain ⟨x, y, z, _, hρ⟩ := exists_bloch (densityEquiv ρ)
    have hr := (pure_iff_radius hρ).1 hp
    let v : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 _).symm ![x, y, z]
    have hv : ‖v‖ ^ 2 = 1 := by
      simpa [v, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, radiusSq,
        add_assoc] using hr
    have hv₁ : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
    let p : BlochSphere := ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hv₁⟩
    exact ⟨p, MState.ext_m hρ.symm⟩

/-- The Born weight for testing one sphere state against the rank-one density effect of another. -/
theorem sphere_overlap (p q : BlochSphere) :
    expectation (densityEquiv (sphereState p)) (sphereState q).m =
      (1 + p.val ⬝ᵥ q.val) / 2 := by
  change ((bloch (p.val 0) (p.val 1) (p.val 2) *
    bloch (q.val 0) (q.val 1) (q.val 2)).trace).re = _
  simp [bloch, Matrix.trace, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_three, Complex.mul_re]
  ring

/-- A density operator and its complement are the effects of a binary measurement.
For a pure test state the positive effect is its rank-one projector. -/
def stateTest (σ : MState d) : POVM Bool d where
  mats b := if b then σ.M else 1 - σ.M
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr σ.le_one
    · exact σ.nonneg
  normalized := by simp

/-- Both probabilities of a spin test follow from the dot product of the two directions. -/
theorem sphere_test_law (p q : BlochSphere) :
    let law := (stateTest (sphereState q)).measure (sphereState p)
    (law true : ℝ) = (1 + p.val ⬝ᵥ q.val) / 2 ∧
      (law false : ℝ) = (1 - p.val ⬝ᵥ q.val) / 2 := by
  dsimp only
  have h := ((stateTest (sphereState q)).measure (sphereState p)).normalized
  rw [Fintype.sum_bool] at h
  have hyes : ((stateTest (sphereState q)).measure (sphereState p) true : ℝ) =
      (1 + p.val ⬝ᵥ q.val) / 2 := by
    rw [measure_eq_expectation]
    exact sphere_overlap p q
  exact ⟨hyes, by linarith⟩

/-- Angular coordinates give the spin transition law, including its azimuthal dependence. -/
theorem angular_overlap (α θ β φ : ℝ) :
    ((stateTest (sphereState (BlochSphere.blochPoint β φ))).measure
      (sphereState (BlochSphere.blochPoint α θ)) true : ℝ) =
      (1 + (Real.sin α * Real.sin β * Real.cos (φ - θ) + Real.cos α * Real.cos β)) / 2 := by
  rw [(sphere_test_law _ _).1, BlochSphere.dot_blochPoint]

/-! ## Tensor products and classical readouts -/

/-- Measuring the two systems separately gives a single POVM with paired outcomes. -/
def productPOVM (P : POVM X d) (Q : POVM Y e) : POVM (X × Y) (d × e) where
  mats ij := P.mats ij.1 ⊗ₖ Q.mats ij.2
  nonneg ij := HermitianMat.kronecker_nonneg (P.nonneg ij.1) (Q.nonneg ij.2)
  normalized := by
    apply Subtype.ext
    change (∑ ij : X × Y, P.mats ij.1 ⊗ₖ Q.mats ij.2).mat = 1
    rw [HermitianMat.mat_finset_sum]
    simp only [HermitianMat.kronecker_mat]
    calc
      _ = (∑ x, (P.mats x).mat) ⊗ₖ (∑ y, (Q.mats y).mat) := by
        ext i j
        simp [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap,
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
      _ = 1 := by
        rw [← HermitianMat.mat_finset_sum, ← HermitianMat.mat_finset_sum, P.normalized,
          Q.normalized, HermitianMat.mat_one, HermitianMat.mat_one, Matrix.one_kronecker_one]

/-- The official probability of the ordered pair is the DDF joint probability. -/
theorem product_measure_eq_joint (P : POVM X d) (Q : POVM Y e) (ρ : MState (d × e))
    (a : X) (b : Y) :
    ((productPOVM P Q).measure ρ (a, b) : ℝ) =
      joint (bellDensityEquiv ρ) (povmEquiv P) (povmEquiv Q) a b := by
  rw [measure_eq_expectation]
  rfl

/-- The marginal laws survive arbitrary changes to the remote POVM and its outcome alphabet. -/
theorem product_measure_no_signaling {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (ρ : MState (d × e)) (P : POVM X d) (Q : POVM Y e) (P' : POVM X' d) (Q' : POVM Y' e) :
    (∀ a, (∑ b, ((productPOVM P Q).measure ρ (a, b) : ℝ)) =
      ∑ b', ((productPOVM P Q').measure ρ (a, b') : ℝ)) ∧
    (∀ b, (∑ a, ((productPOVM P Q).measure ρ (a, b) : ℝ)) =
      ∑ a', ((productPOVM P' Q).measure ρ (a', b) : ℝ)) := by
  simp_rw [product_measure_eq_joint]
  exact no_signaling _ _ _ _ _

/-- The maximally entangled ket gives a uniform local coordinate readout in any dimension. -/
theorem mes_coordinate_marginal [Nonempty d] (i : d) :
    ((projectivePOVM (coordinateMeasurement d)).measure (MState.pure (Ket.MES d)).traceRight i : ℝ)
      = 1 / Fintype.card d := by
  rw [traceRight_pure_MES, measure_eq_expectation]
  change expectation (densityEquiv MState.uniform) ((coordinateMeasurement d).proj i) = _
  rw [coordinate_probability]
  change (Matrix.diagonal (fun j : d ↦ ((ProbDistribution.uniform j : ℝ) : ℂ)) i i).re = _
  simp [ProbDistribution.uniform_def]

omit [DecidableEq d] [DecidableEq e] in
/-- The trace pairing factorizes on simple tensors. Hermiticity makes each local trace real. -/
private theorem tensor_inner (A C : HermitianMat d ℂ) (B D : HermitianMat e ℂ) :
    ⟪A ⊗ₖ B, C ⊗ₖ D⟫ = ⟪A, C⟫ * ⟪B, D⟫ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_mul]
  simp only [← RCLike.ofReal_eq_complex_ofReal, HermitianMat.inner_eq_trace_rc,
    HermitianMat.kronecker_mat, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The expected sign of a binary measurement is fixed by the weight of its positive outcome. -/
private def meanSign (p : ProbDistribution Bool) : ℝ := 2 * (p true : ℝ) - 1

private theorem abs_meanSign_le_one (p : ProbDistribution Bool) : |meanSign p| ≤ 1 := by
  have hp := (p true).property
  unfold meanSign
  exact abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩

private theorem response_meanSign (p : ProbDistribution Bool) (a : Bool) :
    responseProbability (meanSign p) a = (p a : ℝ) := by
  have h := p.normalized
  rw [Fintype.sum_bool] at h
  cases a <;> simp [responseProbability, sign, meanSign]
  linarith

/-- An official separability witness gives one setting-independent DDF local model.
The model reproduces every joint probability at all settings simultaneously. -/
theorem separable_local_model {I J : Type*} {ρ : MState (d × e)} (hρ : ρ.IsSeparable)
    (P : I → POVM Bool d) (Q : J → POVM Bool e) :
    ∃ S : Finset (MState d × MState e), ∃ L : LocalModel S I J,
      ∀ x y a b, L.jointProbability x y a b =
        ((productPOVM (P x) (Q y)).measure ρ (a, b) : ℝ) := by
  obtain ⟨S, w, hmix⟩ := hρ
  let L : LocalModel S I J := {
    weight := fun s ↦ w s
    nonneg := fun _ ↦ Prob.zero_le_coe
    total := w.normalized
    alice := fun x s ↦ meanSign ((P x).measure s.val.1)
    bob := fun y s ↦ meanSign ((Q y).measure s.val.2)
    alice_bound := fun _ _ ↦ abs_meanSign_le_one _
    bob_bound := fun _ _ ↦ abs_meanSign_le_one _ }
  refine ⟨S, L, ?_⟩
  intro x y a b
  change (∑ s : S, (w s : ℝ) * responseProbability (meanSign ((P x).measure s.val.1)) a *
      responseProbability (meanSign ((Q y).measure s.val.2)) b) =
    ⟪(P x).mats a ⊗ₖ (Q y).mats b, ρ.M⟫
  simp_rw [response_meanSign]
  rw [hmix, inner_sum]
  simp only [real_inner_smul_right, tensor_inner, mul_assoc]
  rfl

/-- The correlation of signed outcomes is computed directly from the official measured law. -/
def signedCorrelation (ρ : MState (d × e)) (P : POVM Bool d) (Q : POVM Bool e) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, sign a * sign b * ((productPOVM P Q).measure ρ (a, b) : ℝ)

/-- Every separable state obeys CHSH for arbitrary binary local POVMs. -/
theorem separable_chsh_bound {I J : Type*} {ρ : MState (d × e)} (hρ : ρ.IsSeparable)
    (P : I → POVM Bool d) (Q : J → POVM Bool e) (x₀ x₁ : I) (y₀ y₁ : J) :
    |chsh (fun x y ↦ signedCorrelation ρ (P x) (Q y)) x₀ x₁ y₀ y₁| ≤ 2 := by
  obtain ⟨_, L, hL⟩ := separable_local_model hρ P Q
  have hcorr : L.correlation = fun x y ↦ signedCorrelation ρ (P x) (Q y) := by
    funext x y
    simpa only [hL, signedCorrelation] using (L.jointProbability_spec x y).2.2.symm
  rw [← hcorr]
  exact L.chsh_le_two x₀ x₁ y₀ y₁

/-- DDF's antisymmetric two-spin density as an official bipartite state. -/
def singletState : MState (Fin 2 × Fin 2) := bellDensityEquiv.symm singlet

/-- The binary POVM for spin in the xz plane at polar angle θ. -/
def spinPOVM (θ : ℝ) : POVM Bool (Fin 2) := povmEquiv.symm (spinMeasurement θ)

/-- Entrywise agreement retains the anticorrelation even when both marginals are uniform. -/
theorem singlet_measure (θ φ : ℝ) (a b : Bool) :
    ((productPOVM (spinPOVM θ) (spinPOVM φ)).measure singletState (a, b) : ℝ) =
      (1 - sign a * sign b * Real.cos (θ - φ)) / 4 := by
  simp only [product_measure_eq_joint, singletState, spinPOVM, Equiv.apply_symm_apply, singlet_joint]

theorem singlet_signedCorrelation (θ φ : ℝ) :
    signedCorrelation singletState (spinPOVM θ) (spinPOVM φ) = singletCorrelation θ φ := by
  simp only [signedCorrelation, singletCorrelation, singlet_measure, singlet_joint]

/-- The measured singlet violates the separable CHSH bound and hence has no convex
decomposition into product mixed states in the official sense. -/
theorem singlet_violation_and_nonseparability :
    |chsh (fun θ φ ↦ signedCorrelation singletState (spinPOVM θ) (spinPOVM φ))
      (Real.pi / 2) 0 (Real.pi / 4) (3 * Real.pi / 4)| = 2 * Real.sqrt 2 ∧
      ¬ singletState.IsSeparable := by
  simp only [singlet_signedCorrelation]
  refine ⟨singlet_chsh_violation.1, fun hsep ↦ ?_⟩
  have h := separable_chsh_bound hsep spinPOVM spinPOVM
    (Real.pi / 2) 0 (Real.pi / 4) (3 * Real.pi / 4)
  simp only [singlet_signedCorrelation, singlet_chsh_violation.1] at h
  exact (not_lt_of_ge h) singlet_chsh_violation.2

end

end DDF.Groundings.QuantumInfoEntanglementMeasurementBridge
