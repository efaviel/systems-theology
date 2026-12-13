import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Physics.QuantumCore
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Bipartite spin correlations

A finite local model uses one setting-independent distribution of hidden states.
Conditional factorization turns its correlations into averages of products of
bounded real responses. The CHSH bound follows before any choice of prior.

For a bipartite density matrix, summing the Born probabilities over all outcomes
of a local POVM replaces that measurement by the identity. The singlet supplies
an explicit two-qubit example with uniform marginals and a Bell violation.
-/

namespace DDF.Physics.QuantumEntanglementAndBellInequality

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexOrder Kronecker

/-- The minus sign is attached to the setting pair `(x₁, y₁)`. -/
def chsh {X Y : Type*} (E : X → Y → ℝ) (x₀ x₁ : X) (y₀ y₁ : Y) : ℝ :=
  E x₀ y₀ + E x₀ y₁ + E x₁ y₀ - E x₁ y₁

/-- The local responses are conditional means of signed outcomes. Deterministic
responses take the endpoints of the interval. Both parties use the same prior. -/
structure LocalModel (Λ X Y : Type*) [Fintype Λ] where
  weight : Λ → ℝ
  nonneg : ∀ l, 0 ≤ weight l
  total : ∑ l, weight l = 1
  alice : X → Λ → ℝ
  bob : Y → Λ → ℝ
  alice_bound : ∀ x l, |alice x l| ≤ 1
  bob_bound : ∀ y l, |bob y l| ≤ 1

namespace LocalModel

variable {Λ X Y : Type*} [Fintype Λ]

/-- A finite probability measure supplies the masses of the hidden states. -/
def ofMeasure [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (a : X → Λ → ℝ) (b : Y → Λ → ℝ)
    (ha : ∀ x l, |a x l| ≤ 1) (hb : ∀ y l, |b y l| ≤ 1) : LocalModel Λ X Y where
  weight l := μ.real {l}
  nonneg _ := measureReal_nonneg
  total := by simp
  alice := a
  bob := b
  alice_bound := ha
  bob_bound := hb

/-- Conditional factorization and averaging over the prior. -/
def correlation (M : LocalModel Λ X Y) (x : X) (y : Y) : ℝ :=
  ∑ l, M.weight l * (M.alice x l * M.bob y l)

/-- Before averaging, Bob's two possible responses control the two coefficients
of Alice's responses. The same estimate works for all fractional responses. -/
theorem pointwise_chsh {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1)
    (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  have envelope : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    obtain ⟨hl₀, hu₀⟩ := abs_le.mp hb₀
    obtain ⟨hl₁, hu₁⟩ := abs_le.mp hb₁
    rw [abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
    split_ifs <;> linarith
  calc
    _ = |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| := by
      congr 1
      ring
    _ ≤ |a₀| * |b₀ + b₁| + |a₁| * |b₀ - b₁| := by
      simpa only [abs_mul] using abs_add_le (a₀ * (b₀ + b₁)) (a₁ * (b₀ - b₁))
    _ ≤ 1 * |b₀ + b₁| + 1 * |b₀ - b₁| :=
      add_le_add (mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _))
    _ ≤ 2 := by simpa using envelope

/-- Every finite local model satisfies CHSH for any four settings. -/
theorem chsh_le_two (M : LocalModel Λ X Y) (x₀ x₁ : X) (y₀ y₁ : Y) :
    |chsh M.correlation x₀ x₁ y₀ y₁| ≤ 2 := by
  let s l := M.alice x₀ l * M.bob y₀ l + M.alice x₀ l * M.bob y₁ l +
    M.alice x₁ l * M.bob y₀ l - M.alice x₁ l * M.bob y₁ l
  have bound l : |s l| ≤ 2 := pointwise_chsh (M.alice_bound x₀ l) (M.alice_bound x₁ l)
    (M.bob_bound y₀ l) (M.bob_bound y₁ l)
  calc
    _ = |∑ l, M.weight l * s l| := by
      simp only [chsh, correlation, s, mul_add, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    _ ≤ ∑ l, |M.weight l * s l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, M.weight l * 2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_of_nonneg (M.nonneg l)]
      exact mul_le_mul_of_nonneg_left (bound l) (M.nonneg l)
    _ = 2 := by rw [← Finset.sum_mul, M.total, one_mul]

end LocalModel

/-- A bit encoded as a spin outcome. -/
def sign (bit : Bool) : ℝ := if bit then 1 else -1

/-- Probability of a binary outcome with prescribed signed mean `m`. -/
def responseProbability (m : ℝ) (a : Bool) : ℝ := (1 + sign a * m) / 2

private theorem responseProbability_nonneg {m : ℝ} (hm : |m| ≤ 1) (a : Bool) :
    0 ≤ responseProbability m a := by
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  cases a <;> simp [responseProbability, sign] <;> linarith

namespace LocalModel

variable {Λ X Y : Type*} [Fintype Λ]

/-- Draw the hidden state once and sample the two signed outputs independently
conditional on it. This realizes fractional local responses as actual outcomes. -/
def jointProbability (M : LocalModel Λ X Y) (x : X) (y : Y) (a b : Bool) : ℝ :=
  ∑ l, M.weight l * responseProbability (M.alice x l) a * responseProbability (M.bob y l) b

/-- The factorized binary experiment is a probability distribution whose
product moment recovers the correlation used in the Bell inequality. -/
theorem jointProbability_spec (M : LocalModel Λ X Y) (x : X) (y : Y) :
    (∀ a b, 0 ≤ M.jointProbability x y a b) ∧
    (∑ a, ∑ b, M.jointProbability x y a b) = 1 ∧
    (∑ a, ∑ b, sign a * sign b * M.jointProbability x y a b) = M.correlation x y := by
  refine ⟨fun a b ↦ Finset.sum_nonneg (fun l _ ↦ ?_), ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (M.nonneg l) (responseProbability_nonneg (M.alice_bound x l) a))
      (responseProbability_nonneg (M.bob_bound y l) b)
  · rw [← M.total]
    simp only [Fintype.sum_bool, jointProbability, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp [responseProbability, sign]
    ring
  · simp only [Fintype.sum_bool, jointProbability, Finset.mul_sum, ← Finset.sum_add_distrib,
      correlation]
    apply Finset.sum_congr rfl
    intro l _
    simp [responseProbability, sign]
    ring

end LocalModel

/-- The fair coin from the probability foundations drives a deterministic shared
response. Its two hidden states both occur, and it attains the local bound. -/
theorem fair_shared_bit_saturates :
    ∃ M : LocalModel Bool Bool Bool, (∀ l, M.weight l = 1 / 2) ∧
      (∀ x l, M.alice x l = sign l) ∧ (∀ y l, M.bob y l = sign l) ∧
      chsh M.correlation false true false true = 2 := by
  obtain ⟨μ, hμ, _, _, ht, hf, _⟩ :=
    DDF.Foundations.ProbabilityAndBayesianInference.fair_coin_evidence_cases
  have hsign (_ : Bool) (l : Bool) : |sign l| ≤ 1 := by cases l <;> norm_num [sign]
  let M : LocalModel Bool Bool Bool :=
    .ofMeasure μ (fun _ l ↦ sign l) (fun _ l ↦ sign l) hsign hsign
  have hm (l : Bool) : M.weight l = 1 / 2 := by cases l <;> assumption
  refine ⟨M, hm, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  norm_num [chsh, LocalModel.correlation, Fintype.sum_bool, hm, M, LocalModel.ofMeasure,
    ht, hf, sign]

section BornRule

variable {ι κ A B : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype A] [Fintype B]

export DDF.Physics.QuantumCore (Density POVM)

namespace Density
export DDF.Physics.QuantumCore.Density
  (ext hermitian expect expect_nonneg expect_sum expect_add expect_sub expect_smul expect_one
    born_variance reduced expect_kronecker_one)
end Density

/-- The tensor product of local effects is the joint event. -/
def joint (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B) (a : A) (b : B) : ℝ :=
  ρ.expect (P.effect a ⊗ₖ Q.effect b)

theorem joint_nonneg (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B) (a : A) (b : B) :
    0 ≤ joint ρ P Q a b :=
  ρ.expect_nonneg ((P.positive a).kronecker (Q.positive b))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
private theorem sum_tensor_right (T : Matrix ι ι ℂ) (Q : POVM κ B) :
    (∑ b, T ⊗ₖ Q.effect b) = T ⊗ₖ (1 : Matrix κ κ ℂ) := by
  rw [← Q.complete]
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap, Finset.mul_sum]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private theorem sum_tensor_left (P : POVM ι A) (T : Matrix κ κ ℂ) :
    (∑ a, P.effect a ⊗ₖ T) = (1 : Matrix ι ι ℂ) ⊗ₖ T := by
  rw [← P.complete]
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap, Finset.sum_mul]

/-- The probability of Alice's outcome when all of Bob's outcomes are retained. -/
theorem alice_marginal (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B) (a : A) :
    (∑ b, joint ρ P Q a b) = ρ.expect (P.effect a ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  rw [← sum_tensor_right _ Q, Density.expect_sum]
  rfl

/-- Alice's marginal Born probability equals the Born expectation of her local effect
evaluated in the reduced density state obtained by tracing out Bob. -/
theorem bipartite_marginal_eq_reduced_expect (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B)
    (a : A) :
    (∑ b, joint ρ P Q a b) = ρ.reduced.expect (P.effect a) := by
  rw [alice_marginal, Density.expect_kronecker_one]

/-- Bob's marginal is the expectation of his effect tensored with Alice's identity. -/
theorem bob_marginal (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B) (b : B) :
    (∑ a, joint ρ P Q a b) = ρ.expect ((1 : Matrix ι ι ℂ) ⊗ₖ Q.effect b) := by
  rw [← sum_tensor_left P _, Density.expect_sum]
  rfl

theorem joint_normalized (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B) :
    (∑ a, ∑ b, joint ρ P Q a b) = 1 := by
  simp_rw [alice_marginal]
  rw [← Density.expect_sum, sum_tensor_left, Matrix.one_kronecker_one]
  simp [Density.expect, ρ.trace_one]

/-- No-signaling, even when the two remote measurements have different outcome
types. The equalities compare the full local marginal distributions pointwise. -/
theorem no_signaling {A' B' : Type*} [Fintype A'] [Fintype B']
    (ρ : Density (ι × κ)) (P : POVM ι A) (Q : POVM κ B) (P' : POVM ι A') (Q' : POVM κ B') :
    (∀ a, (∑ b, joint ρ P Q a b) = ∑ b', joint ρ P Q' a b') ∧
    (∀ b, (∑ a, joint ρ P Q a b) = ∑ a', joint ρ P' Q a' b) := by
  constructor
  · intro a
    rw [alice_marginal, alice_marginal]
  · intro b
    rw [bob_marginal, bob_marginal]

end BornRule

section SpinSinglet

open Real Matrix
open scoped Matrix

/-- Twice the density matrix is the outer product of this vector with itself.
The coordinates are in the ordered product basis for two spins. -/
private def antisymmetric (ij : Fin 2 × Fin 2) : ℂ :=
  if ij = (0, 1) then 1 else if ij = (1, 0) then -1 else 0

/-- The rank-one density operator of the antisymmetric two-qubit state. -/
def singlet : Density (Fin 2 × Fin 2) where
  matrix := (2 : ℂ)⁻¹ • vecMulVec antisymmetric (star antisymmetric)
  positive := (posSemidef_vecMulVec_self_star _).smul
    (by norm_num [Complex.nonneg_iff, Complex.inv_re, Complex.inv_im] : 0 ≤ (2 : ℂ)⁻¹)
  trace_one := by
    norm_num [trace, diag, Matrix.smul_apply, vecMulVec_apply, antisymmetric,
      Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply]

/-- Computational-basis formula for the singlet expectation of a tensor product.
The two negative terms come from the coherences between the opposite-spin states. -/
theorem singlet_expect_tensor (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singlet.expect (U ⊗ₖ V) =
      ((U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 1 0 * V 0 1 - U 0 1 * V 1 0) / 2).re := by
  unfold Density.expect
  apply congrArg Complex.re
  norm_num [singlet, trace, diag, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply,
    antisymmetric, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, kronecker_apply]
  ring

/-- The two spectral effects of the spin observable in the real xz plane.
Here the polar angle is measured from the positive z axis. -/
def spinEffect (θ : ℝ) (a : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (!![(1 + sign a * cos θ) / 2, sign a * sin θ / 2;
      sign a * sin θ / 2, (1 - sign a * cos θ) / 2] : Matrix (Fin 2) (Fin 2) ℝ).map
    ((↑) : ℝ → ℂ)

private theorem spinEffect_projection (θ : ℝ) (a : Bool) :
    (spinEffect θ a)ᴴ * spinEffect θ a = spinEffect θ a := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases a <;> apply Complex.ext <;>
    simp [spinEffect, sign, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> nlinarith [sin_sq_add_cos_sq θ]

/-- Planar spin is a complete local projective measurement at every angle. -/
def spinMeasurement (θ : ℝ) : POVM (Fin 2) Bool where
  effect := spinEffect θ
  positive a := spinEffect_projection θ a ▸ posSemidef_conjTranspose_mul_self (spinEffect θ a)
  complete := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fintype.sum_bool, spinEffect, sign, Matrix.one_apply] <;> ring

/-- The singlet joint law, derived from the density matrix and the spin POVMs. -/
theorem singlet_joint (θ φ : ℝ) (a b : Bool) :
    joint singlet (spinMeasurement θ) (spinMeasurement φ) a b =
      (1 - sign a * sign b * cos (θ - φ)) / 4 := by
  unfold joint
  rw [singlet_expect_tensor]
  cases a <;> cases b <;>
    simp [spinMeasurement, spinEffect, sign, cos_sub, Complex.mul_re, Complex.div_ofNat_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
    ring

/-- Both outcomes of either measurement have probability one half, for all angles. -/
theorem singlet_marginals (θ φ : ℝ) (a b : Bool) :
    (∑ t, joint singlet (spinMeasurement θ) (spinMeasurement φ) a t) = 1 / 2 ∧
    (∑ t, joint singlet (spinMeasurement θ) (spinMeasurement φ) t b) = 1 / 2 := by
  constructor
  · cases a <;> simp [singlet_joint, sign] <;> ring
  · cases b <;> simp [singlet_joint, sign] <;> ring

/-- The correlation is the expectation of the product of the recorded signs. -/
def singletCorrelation (θ φ : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, sign a * sign b *
    joint singlet (spinMeasurement θ) (spinMeasurement φ) a b

theorem singlet_correlation (θ φ : ℝ) : singletCorrelation θ φ = -cos (θ - φ) := by
  simp [singletCorrelation, singlet_joint, sign]
  ring

/-- The planar singlet value cannot exceed `2 * √2` at any four angles.
In the Cauchy-Schwarz estimate, the sum and difference of Bob's two unit
directions contribute a total squared length of four. -/
theorem singlet_chsh_bound (x₀ x₁ y₀ y₁ : ℝ) :
    |chsh singletCorrelation x₀ x₁ y₀ y₁| ≤ 2 * √2 := by
  let u : Fin 4 → ℝ := ![cos x₀, sin x₀, cos x₁, sin x₁]
  let v : Fin 4 → ℝ := ![cos y₀ + cos y₁, sin y₀ + sin y₁,
    cos y₀ - cos y₁, sin y₀ - sin y₁]
  have hu : ∑ i, u i ^ 2 = 2 := by
    simp [u, Fin.sum_univ_succ]
    linarith [sin_sq_add_cos_sq x₀, sin_sq_add_cos_sq x₁]
  have hv : ∑ i, v i ^ 2 = 4 := by
    simp [v, Fin.sum_univ_succ]
    nlinarith [sin_sq_add_cos_sq y₀, sin_sq_add_cos_sq y₁]
  have hs : chsh singletCorrelation x₀ x₁ y₀ y₁ = -(∑ i, u i * v i) := by
    simp [chsh, singlet_correlation, cos_sub, u, v, Fin.sum_univ_succ]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu, hv] at cs
  rw [hs, abs_neg]
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [cs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact correlations in the order of the physical directions. The second
entry has the opposite sign to the other three. -/
theorem singlet_angle_table :
    singletCorrelation 0 (π / 4) = -(√2 / 2) ∧
    singletCorrelation 0 (3 * π / 4) = √2 / 2 ∧
    singletCorrelation (π / 2) (π / 4) = -(√2 / 2) ∧
    singletCorrelation (π / 2) (3 * π / 4) = -(√2 / 2) := by
  have h₁ : 3 * π / 4 = π - π / 4 := by ring
  have h₂ : π / 2 - π / 4 = π / 4 := by ring
  have h₃ : π / 2 - 3 * π / 4 = -(π / 4) := by ring
  simp only [singlet_correlation, zero_sub, h₂, h₃, cos_neg]
  rw [h₁, cos_pi_sub, cos_pi_div_four, neg_neg]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- With Alice's directions in ascending order, the displayed CHSH polynomial
cancels exactly at these four angles. -/
theorem singlet_chsh_listed_order : chsh singletCorrelation 0 (π / 2) (π / 4) (3 * π / 4) = 0 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := singlet_angle_table
  rw [chsh, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

/-- Exchanging Alice's setting labels tests another facet of the same local
inequality on exactly the same four measurement directions. -/
theorem singlet_chsh_violation :
    |chsh singletCorrelation (π / 2) 0 (π / 4) (3 * π / 4)| = 2 * √2 ∧ 2 < 2 * √2 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := singlet_angle_table
  constructor
  · rw [chsh, h₁₀, h₁₁, h₀₀, h₀₁, abs_of_nonpos (by have := sqrt_nonneg 2; linarith)]
    ring
  · linarith [one_lt_sqrt_two]

/-- Already the restriction of the singlet table to the two settings on each
side rules out every finite hidden-state representation. -/
theorem no_local_model_for_singlet {Λ : Type*} [Fintype Λ] (M : LocalModel Λ Bool Bool) :
    ¬ ∀ x y, M.correlation x y =
      singletCorrelation (if x then π / 2 else 0) (if y then 3 * π / 4 else π / 4) := by
  intro hmatch
  have bound := M.chsh_le_two true false false true
  have same : chsh M.correlation true false false true =
      chsh singletCorrelation (π / 2) 0 (π / 4) (3 * π / 4) := by simp [chsh, hmatch]
  rw [same, singlet_chsh_violation.1] at bound
  exact (not_lt_of_ge bound) singlet_chsh_violation.2

end SpinSinglet

end

end DDF.Physics.QuantumEntanglementAndBellInequality
