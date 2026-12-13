import DDF.Physics.QuantumEntanglementAndBellInequality
import Mathlib

/-!
# Two CHSH tests with shared Alice settings

The no-signaling proof adds four positivity inequalities at crossed settings.
The quantum proof groups the Bell terms into two Hermitian operators whose
mixed products cancel. Both arguments keep the signs of the two scores free.
-/

namespace DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism

noncomputable section

open DDF.Physics.QuantumEntanglementAndBellInequality
open scoped BigOperators Kronecker Matrix

/-- The first three arguments select the settings, the last three the outcomes. -/
structure NoSignalingBox where
  p : Bool → Bool → Bool → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y z a b c, 0 ≤ p x y z a b c
  normalized : ∀ x y z, ∑ a, ∑ b, ∑ c, p x y z a b c = 1
  ab : ∀ x y z a b, (∑ c, p x y z a b c) = ∑ c, p x y false a b c
  ac : ∀ x y z a c, (∑ b, p x y z a b c) = ∑ b, p x false z a b c
  bc : ∀ x y z b c, (∑ a, p x y z a b c) = ∑ a, p false y z a b c

/-- Signed correlations of two partners of Alice, in the same setting labels. -/
structure Correlations where
  AB : Bool → Bool → ℝ
  AC : Bool → Bool → ℝ

def Correlations.S_AB (E : Correlations) := chsh E.AB false true false true
def Correlations.S_AC (E : Correlations) := chsh E.AC false true false true

namespace NoSignalingBox

variable (P : NoSignalingBox)

/-- These two-party moments use only remote-setting-independent marginals. -/
def correlations : Correlations where
  AB x y := ∑ a, ∑ b, (sign a * sign b) * ∑ c, P.p x y false a b c
  AC x z := ∑ a, ∑ c, (sign a * sign c) * ∑ b, P.p x false z a b c

def bobCharlie (y z : Bool) : ℝ :=
  ∑ b, ∑ c, (sign b * sign c) * ∑ a, P.p false y z a b c

private def mean (x y z : Bool) (f : Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, f a b c * P.p x y z a b c

private theorem mean_mono (x y z : Bool) {f g : Bool → Bool → Bool → ℝ}
    (h : ∀ a b c, f a b c ≤ g a b c) : P.mean x y z f ≤ P.mean x y z g :=
  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_right (h a b c) (P.nonneg x y z a b c)

private theorem in_context (x y z : Bool) :
    P.correlations.AB x y = P.mean x y z (fun a b _ ↦ sign a * sign b) ∧
    P.correlations.AC x z = P.mean x y z (fun a _ c ↦ sign a * sign c) ∧
    P.bobCharlie y z = P.mean x y z (fun _ b c ↦ sign b * sign c) := by
  unfold correlations bobCharlie mean
  constructor
  · simp_rw [← P.ab x y z, Finset.mul_sum]
  constructor
  · simp_rw [← P.ac x y z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · simp_rw [← P.bc x y z, Finset.mul_sum]
    simp only [Fintype.sum_bool]
    abel

/-- A facet of the three-sign moment polytope, integrated in a single context. -/
private theorem facet (x y z : Bool) (u v : ℝ)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    u * P.correlations.AB x y + v * P.correlations.AC x z ≤
      1 + u * v * P.bobCharlie y z := by
  have h := P.mean_mono x y z (f := fun a b c ↦ u * (sign a * sign b) + v * (sign a * sign c))
    (g := fun _ b c ↦ 1 + u * v * (sign b * sign c)) (by
      intro a b c
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        cases a <;> cases b <;> cases c <;> norm_num [sign])
  obtain ⟨hab, hac, hbc⟩ := P.in_context x y z
  rw [hab, hac, hbc, ← P.normalized x y z]
  simp only [mean, Fintype.sum_bool] at h ⊢
  linarith only [h]

private theorem signed_bound (u v : ℝ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    u * P.correlations.S_AB + v * P.correlations.S_AC ≤ 4 := by
  have neg_sign (w : ℝ) (h : w = 1 ∨ w = -1) : -w = 1 ∨ -w = -1 := by
    rcases h with rfl | rfl <;> norm_num
  unfold Correlations.S_AB Correlations.S_AC chsh
  linarith only [P.facet false false true u v hu hv, P.facet true false true u (-v) hu (neg_sign v hv),
    P.facet false true false u v hu hv, P.facet true true false (-u) v (neg_sign u hu) hv]

end NoSignalingBox

/-- Every binary tripartite no-signaling experiment lies in the CHSH diamond. -/
theorem no_signaling_chsh_monogamy (P : NoSignalingBox) :
    |P.correlations.S_AB| + |P.correlations.S_AC| ≤ 4 := by
  rw [abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
  split_ifs <;> first
    | simpa using P.signed_bound 1 1 (by simp) (by simp)
    | simpa using P.signed_bound (-1) 1 (by simp) (by simp)
    | simpa using P.signed_bound 1 (-1) (by simp) (by simp)
    | simpa using P.signed_bound (-1) (-1) (by simp) (by simp)

theorem pr_forces_zero (P : NoSignalingBox) (h : |P.correlations.S_AB| = 4) :
    P.correlations.S_AC = 0 := by
  have bound := no_signaling_chsh_monogamy P
  rw [h] at bound
  exact abs_nonpos_iff.mp (by linarith)

private def parity (x y a b : Bool) : ℝ :=
  (if x && y then -1 else 1) * sign a * sign b

private theorem abs_parity (x y a b : Bool) : |parity x y a b| = 1 := by
  cases x <;> cases y <;> cases a <;> cases b <;> norm_num [parity, sign]

/-- Walsh expansion of a box realizing a prescribed pair of CHSH scores.
At the four vertices it gives signed PR boxes with an independent fair spectator. -/
def diamondBox (s t : ℝ) (h : |s| + |t| ≤ 4) : NoSignalingBox where
  p x y z a b c := (4 + s * parity x y a b + t * parity x z a c) / 32
  nonneg x y z a b c := by
    have lower (r : ℝ) (i j k l : Bool) : -|r| ≤ r * parity i j k l := by
      simpa only [abs_mul, abs_parity, mul_one] using neg_abs_le (r * parity i j k l)
    linarith [lower s x y a b, lower t x z a c]
  normalized x y z := by
    simp [parity, sign]
    ring
  ab x y z a b := by
    simp only [Fintype.sum_bool, parity, show sign true = 1 by rfl, show sign false = -1 by rfl]
    ring
  ac x y z a c := by
    simp only [Fintype.sum_bool, parity, show sign true = 1 by rfl, show sign false = -1 by rfl]
    ring
  bc x y z b c := by
    simp only [Fintype.sum_bool, parity, show sign true = 1 by rfl, show sign false = -1 by rfl]
    ring

theorem diamondBox_scores (s t : ℝ) (h : |s| + |t| ≤ 4) :
    (diamondBox s t h).correlations.S_AB = s ∧ (diamondBox s t h).correlations.S_AC = t := by
  constructor <;>
    norm_num [Correlations.S_AB, Correlations.S_AC, chsh, NoSignalingBox.correlations,
      diamondBox, Fintype.sum_bool, sign, parity] <;> ring

/-- Exact projection of the complete probability polytope onto the two scores. -/
theorem no_signaling_scores_iff (s t : ℝ) :
    (∃ P : NoSignalingBox, P.correlations.S_AB = s ∧ P.correlations.S_AC = t) ↔ |s| + |t| ≤ 4 := by
  constructor
  · rintro ⟨P, rfl, rfl⟩
    exact no_signaling_chsh_monogamy P
  · intro h
    exact ⟨diamondBox s t h, diamondBox_scores s t h⟩

section Operators

open Matrix
open scoped ComplexOrder

abbrev Operator (ι : Type*) := Matrix ι ι ℂ

/-- A local projective spin observable with possible outcomes in {1, -1}. -/
structure Spin (ι : Type*) [Fintype ι] [DecidableEq ι] where
  op : Operator ι
  hermitian : op.IsHermitian
  involution : op * op = 1

/-- A unit Bloch vector acts by its Pauli matrix, including the imaginary Y component. -/
def pauli (x y z : ℝ) (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Spin (Fin 2) where
  op := !![(z : ℂ), (x : ℂ) - y * Complex.I; (x : ℂ) + y * Complex.I, -(z : ℂ)]
  hermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, sub_eq_add_neg]
  involution := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- Product of three local operators in the basis ordered as ((A,B),C). -/
abbrev tensor (A : Operator ι) (B : Operator κ) (C : Operator ν) :=
  (A ⊗ₖ B) ⊗ₖ C

/-- The Born correlation tensors of two reduced pairs of one tripartite state.
The same two operators on Alice occur in both experiments. -/
def quantumCorrelations (ρ : Density ((ι × κ) × ν))
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) : Correlations where
  AB x y := ρ.expect (tensor (A x).op (B y).op (1 : Operator ν))
  AC x z := ρ.expect (tensor (A x).op (1 : Operator κ) (C z).op)

private theorem expect_add (ρ : Density ι) (M N : Operator ι) :
    ρ.expect (M + N) = ρ.expect M + ρ.expect N := by simp [Density.expect, mul_add]

omit [DecidableEq ι] in
private theorem expect_sub (ρ : Density ι) (M N : Operator ι) :
    ρ.expect (M - N) = ρ.expect M - ρ.expect N := by simp [Density.expect, mul_sub]

private theorem expect_smul (ρ : Density ι) (k : ℝ) (M : Operator ι) :
    ρ.expect (k • M) = k * ρ.expect M := by
  simp [Density.expect, trace_smul, Complex.real_smul]

private theorem expect_one (ρ : Density ι) : ρ.expect 1 = 1 := by
  simp [Density.expect, ρ.trace_one]

section BornTable

/-- The two spectral projectors of a signed local observable. -/
def Spin.effect (S : Spin ι) (a : Bool) : Operator ι :=
  (1 / 2 : ℝ) • (1 + sign a • S.op)

private theorem effect_positive (S : Spin ι) (a : Bool) : (S.effect a).PosSemidef := by
  let T := sign a • S.op
  have herm : Tᴴ = T := by simp [T, conjTranspose_smul, S.hermitian.eq]
  have inv : T * T = 1 := by cases a <;> simp [T, sign, S.involution]
  have twice : (1 + T) * (1 + T) = (1 + T) + (1 + T) := by
    simp only [add_mul, mul_add, one_mul, mul_one, inv]
    abel
  have square : (S.effect a)ᴴ * S.effect a = S.effect a := by
    change ((1 / 2 : ℝ) • (1 + T))ᴴ * ((1 / 2 : ℝ) • (1 + T)) = (1 / 2 : ℝ) • (1 + T)
    rw [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_one, herm,
      Matrix.smul_mul, Matrix.mul_smul, twice]
    module
  rw [← square]
  exact posSemidef_conjTranspose_mul_self _

private theorem effect_complete (S : Spin ι) : ∑ a, S.effect a = 1 := by
  simp only [Fintype.sum_bool, Spin.effect, show sign true = 1 by rfl, show sign false = -1 by rfl]
  module

private theorem effect_signed (S : Spin ι) : ∑ a, sign a • S.effect a = S.op := by
  simp only [Fintype.sum_bool, Spin.effect, show sign true = 1 by rfl, show sign false = -1 by rfl]
  module

variable (ρ : Density ((ι × κ) × ν))

private theorem fold_alice (w : Bool → ℝ) (F : Bool → Operator ι) (V : Operator κ) (W : Operator ν) :
    (∑ a, w a * ρ.expect (tensor (F a) V W)) = ρ.expect (tensor (∑ a, w a • F a) V W) := by
  simp only [Fintype.sum_bool, tensor, add_kronecker, smul_kronecker, expect_add, expect_smul]

private theorem fold_bob (w : Bool → ℝ) (U : Operator ι) (F : Bool → Operator κ) (W : Operator ν) :
    (∑ b, w b * ρ.expect (tensor U (F b) W)) = ρ.expect (tensor U (∑ b, w b • F b) W) := by
  simp only [Fintype.sum_bool, tensor, kronecker_add, add_kronecker, kronecker_smul,
    smul_kronecker, expect_add, expect_smul]

private theorem fold_charlie (w : Bool → ℝ) (U : Operator ι) (V : Operator κ) (F : Bool → Operator ν) :
    (∑ c, w c * ρ.expect (tensor U V (F c))) = ρ.expect (tensor U V (∑ c, w c • F c)) := by
  simp only [Fintype.sum_bool, tensor, kronecker_add, kronecker_smul, expect_add, expect_smul]

private theorem sum_alice (S : Spin ι) (V : Operator κ) (W : Operator ν) :
    (∑ a, ρ.expect (tensor (S.effect a) V W)) = ρ.expect (tensor 1 V W) := by
  simpa only [one_mul, one_smul, effect_complete] using fold_alice ρ (fun _ ↦ 1) S.effect V W

private theorem sum_bob (U : Operator ι) (S : Spin κ) (W : Operator ν) :
    (∑ b, ρ.expect (tensor U (S.effect b) W)) = ρ.expect (tensor U 1 W) := by
  simpa only [one_mul, one_smul, effect_complete] using fold_bob ρ (fun _ ↦ 1) U S.effect W

private theorem sum_charlie (U : Operator ι) (V : Operator κ) (S : Spin ν) :
    (∑ c, ρ.expect (tensor U V (S.effect c))) = ρ.expect (tensor U V 1) := by
  simpa only [one_mul, one_smul, effect_complete] using fold_charlie ρ (fun _ ↦ 1) U V S.effect

/-- Born probabilities of all eight outcomes at each setting triple.
Summing a spectator's two effects inserts an identity in that tensor slot. -/
def quantumBox (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) : NoSignalingBox where
  p x y z a b c := ρ.expect (tensor ((A x).effect a) ((B y).effect b) ((C z).effect c))
  nonneg x y z a b c := ρ.expect_nonneg
    (((effect_positive (A x) a).kronecker (effect_positive (B y) b)).kronecker (effect_positive (C z) c))
  normalized x y z := by
    simp_rw [sum_charlie, sum_bob, sum_alice]
    simp [tensor, expect_one]
  ab x y z a b := by rw [sum_charlie, sum_charlie]
  ac x y z a c := by rw [sum_bob, sum_bob]
  bc x y z b c := by rw [sum_alice, sum_alice]

/-- The signed moments of the actual table recover both Pauli correlation tensors. -/
theorem quantumBox_correlations (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) :
    (quantumBox ρ A B C).correlations = quantumCorrelations ρ A B C := by
  unfold NoSignalingBox.correlations quantumCorrelations
  congr 1 <;> funext x y
  · change (∑ a, ∑ b, sign a * sign b * ∑ c, ρ.expect
        (tensor ((A x).effect a) ((B y).effect b) ((C false).effect c))) = _
    simp_rw [sum_charlie, mul_assoc, ← Finset.mul_sum, fold_bob, effect_signed, fold_alice, effect_signed]
  · change (∑ a, ∑ c, sign a * sign c * ∑ b, ρ.expect
        (tensor ((A x).effect a) ((B false).effect b) ((C y).effect c))) = _
    simp_rw [sum_bob, mul_assoc, ← Finset.mul_sum, fold_charlie, effect_signed, fold_alice, effect_signed]

end BornTable

/-- Positivity of the Born variance, by centering the operator before squaring. -/
private theorem born_variance (ρ : Density ι) (M : Operator ι) (h : M.IsHermitian) :
    ρ.expect M ^ 2 ≤ ρ.expect (M * M) := by
  let m := ρ.expect M
  let D := M - m • (1 : Operator ι)
  have hD : Dᴴ = D := by simp [D, conjTranspose_sub, conjTranspose_smul, h.eq]
  have pos := ρ.expect_nonneg (posSemidef_conjTranspose_mul_self D)
  rw [hD] at pos
  simp only [D, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    expect_sub, expect_smul, expect_one, m] at pos
  nlinarith

/-- One crossed block combines a Bob term with a Charlie term. -/
private def crossed (s t : ℝ) (U V : Operator ι) (B : Spin κ) (C : Spin ν) :=
  s • tensor U B.op (1 : Operator ν) + t • tensor V (1 : Operator κ) C.op

omit [Fintype ι] [DecidableEq ι] in
private theorem crossed_hermitian (s t : ℝ) {U V : Operator ι}
    (hU : U.IsHermitian) (hV : V.IsHermitian) (B : Spin κ) (C : Spin ν) :
    (crossed s t U V B C).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [crossed, tensor, conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker,
    hU.eq, hV.eq, B.hermitian.eq, C.hermitian.eq]

private def liftAlice (M : Operator ι) := tensor M (1 : Operator κ) (1 : Operator ν)

private theorem crossed_square (s t : ℝ) (U V : Operator ι) (h : U * V = -(V * U))
    (B : Spin κ) (C : Spin ν) :
    crossed s t U V B C * crossed s t U V B C =
      (s * s) • liftAlice (κ := κ) (ν := ν) (U * U) +
      (t * t) • liftAlice (κ := κ) (ν := ν) (V * V) := by
  have neg_tensor (M : Operator ι) : tensor (-M) B.op C.op = -tensor M B.op C.op := by
    ext i j
    simp [tensor]
  simp only [crossed, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    tensor, ← mul_kronecker_mul, B.involution, C.involution, mul_one, one_mul, h, liftAlice]
  have hn := neg_tensor (V * U)
  unfold tensor at hn
  rw [show t * s = s * t by ring, hn, smul_neg]
  abel

private theorem alice_bisectors (A D : Spin ι) :
    (A.op + D.op) * (A.op - D.op) = -((A.op - D.op) * (A.op + D.op)) ∧
    (A.op + D.op) * (A.op + D.op) + (A.op - D.op) * (A.op - D.op) = (4 : ℝ) • 1 := by
  have four : (4 : ℝ) • (1 : Operator ι) = 1 + 1 + 1 + 1 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
  constructor <;> simp only [add_mul, sub_mul, mul_add, mul_sub, A.involution, D.involution, four] <;> abel

omit [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] in
private theorem tensor_add_left (M N : Operator ι) (B : Operator κ) (C : Operator ν) :
    tensor (M + N) B C = tensor M B C + tensor N B C := by simp [tensor, add_kronecker]

omit [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] in
private theorem tensor_sub_left (M N : Operator ι) (B : Operator κ) (C : Operator ν) :
    tensor (M - N) B C = tensor M B C - tensor N B C := by
  ext i j
  simp [tensor, sub_mul]

/-- The two crossed blocks use complementary bisectors of Alice's measurements. -/
private def blocks (s t : ℝ) (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) :=
  let U := (A false).op + (A true).op
  let V := (A false).op - (A true).op
  (crossed s t U V (B false) (C true), crossed s t V U (B true) (C false))

private theorem blocks_mean (ρ : Density ((ι × κ) × ν)) (s t : ℝ)
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) :
    let K := blocks s t A B C
    let E := quantumCorrelations ρ A B C
    ρ.expect K.1 + ρ.expect K.2 = s * E.S_AB + t * E.S_AC := by
  simp only [blocks, crossed, tensor_add_left, tensor_sub_left, expect_add, expect_smul,
    expect_sub, quantumCorrelations, Correlations.S_AB, Correlations.S_AC, chsh]
  ring

private theorem blocks_second_moment (ρ : Density ((ι × κ) × ν)) (s t : ℝ)
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) :
    let K := blocks s t A B C
    ρ.expect (K.1 * K.1) + ρ.expect (K.2 * K.2) = 4 * (s ^ 2 + t ^ 2) := by
  let U := (A false).op + (A true).op
  let V := (A false).op - (A true).op
  obtain ⟨anti, squares⟩ := alice_bisectors (A false) (A true)
  have rev : V * U = -(U * V) := by rw [show U * V = -(V * U) from anti, neg_neg]
  have total : ρ.expect (liftAlice (U * U)) + ρ.expect (liftAlice (V * V)) = 4 := by
    rw [← expect_add, liftAlice, liftAlice, ← tensor_add_left,
      show U * U + V * V = (4 : ℝ) • 1 from squares]
    simp [tensor, smul_kronecker, expect_smul, expect_one]
  change ρ.expect (crossed s t U V (B false) (C true) * crossed s t U V (B false) (C true)) +
    ρ.expect (crossed s t V U (B true) (C false) * crossed s t V U (B true) (C false)) = _
  rw [crossed_square s t U V anti, crossed_square s t V U rev]
  simp only [expect_add, expect_smul]
  linear_combination (s ^ 2 + t ^ 2) * total

/-- Directional support inequality. The coefficients may have either sign. -/
theorem quantum_chsh_support (ρ : Density ((ι × κ) × ν))
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) (s t : ℝ) :
    let E := quantumCorrelations ρ A B C
    (s * E.S_AB + t * E.S_AC) ^ 2 ≤ 8 * (s ^ 2 + t ^ 2) := by
  obtain hU := (A false).hermitian.add (A true).hermitian
  obtain hV := (A false).hermitian.sub (A true).hermitian
  let K := blocks s t A B C
  have v₁ := born_variance ρ K.1 (crossed_hermitian s t hU hV (B false) (C true))
  have v₂ := born_variance ρ K.2 (crossed_hermitian s t hV hU (B true) (C false))
  have m := blocks_second_moment ρ s t A B C
  change ρ.expect (K.1 * K.1) + ρ.expect (K.2 * K.2) = _ at m
  dsimp only
  rw [← blocks_mean ρ s t A B C]
  change (ρ.expect K.1 + ρ.expect K.2) ^ 2 ≤ _
  nlinarith only [v₁, v₂, m, sq_nonneg (ρ.expect K.1 - ρ.expect K.2)]

/-- The Toner-Verstraete disk, for all finite local dimensions and mixed states. -/
theorem quantum_toner_verstraete (ρ : Density ((ι × κ) × ν))
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) :
    let E := quantumCorrelations ρ A B C
    E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8 := by
  let E := quantumCorrelations ρ A B C
  have h := quantum_chsh_support ρ A B C E.S_AB E.S_AC
  change (E.S_AB * E.S_AB + E.S_AC * E.S_AC) ^ 2 ≤ _ at h
  change E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8
  by_contra! bad
  nlinarith only [h, mul_pos (show 0 < E.S_AB ^ 2 + E.S_AC ^ 2 by linarith)
    (show 0 < E.S_AB ^ 2 + E.S_AC ^ 2 - 8 by linarith)]

theorem tsirelson_forces_zero (ρ : Density ((ι × κ) × ν))
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν)
    (h : |(quantumCorrelations ρ A B C).S_AB| = 2 * Real.sqrt 2) :
    |(quantumCorrelations ρ A B C).S_AC| = 0 := by
  let E := quantumCorrelations ρ A B C
  have hh := congrArg (fun r : ℝ ↦ r ^ 2) h
  change |E.S_AB| ^ 2 = _ at hh
  rw [sq_abs] at hh
  have q : E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8 := quantum_toner_verstraete ρ A B C
  change |E.S_AC| = 0
  apply abs_eq_zero.mpr
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg E.S_AC]

end Operators

section Attainment

open Matrix
open scoped ComplexOrder

abbrev ThreeQubits := (Fin 2 × Fin 2) × Fin 2

private def aliceExcited : ThreeQubits := ((1, 0), 0)
private def bobExcited : ThreeQubits := ((0, 1), 0)
private def charlieExcited : ThreeQubits := ((0, 0), 1)
private def ground : ThreeQubits := ((0, 0), 0)

private def excitation (u v : ℝ) (i : ThreeQubits) : ℂ :=
  if i = aliceExcited then 1 else if i = bobExcited then u else if i = charlieExcited then v else 0

private def vacuum (i : ThreeQubits) : ℂ := if i = ground then 1 else 0

/-- Half the outer product of |100⟩ + u|010⟩ + v|001⟩, completed to trace
one by vacuum population. On the unit circle the vacuum weight vanishes. -/
def diskState (u v : ℝ) (h : u ^ 2 + v ^ 2 ≤ 1) : Density ThreeQubits where
  matrix := (1 / 2 : ℝ) • vecMulVec (excitation u v) (star (excitation u v)) +
    ((1 - u ^ 2 - v ^ 2) / 2) • vecMulVec vacuum (star vacuum)
  positive := ((posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
    ((posSemidef_vecMulVec_self_star _).smul (by linarith : 0 ≤ (1 - u ^ 2 - v ^ 2) / 2))
  trace_one := by
    norm_num [trace_add, trace_smul, trace_vecMulVec, dotProduct, excitation, vacuum,
      aliceExcited, bobExcited, charlieExcited, ground, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]
    ring

/-- Only matrix entries on the vacuum and single-excitation sectors contribute. -/
private theorem disk_expect (u v : ℝ) (h : u ^ 2 + v ^ 2 ≤ 1) (M : Operator ThreeQubits) :
    (diskState u v h).expect M =
      ((M aliceExcited aliceExcited).re +
       u * ((M aliceExcited bobExcited).re + (M bobExcited aliceExcited).re) +
       v * ((M aliceExcited charlieExcited).re + (M charlieExcited aliceExcited).re) +
       u ^ 2 * (M bobExcited bobExcited).re + v ^ 2 * (M charlieExcited charlieExcited).re +
       u * v * ((M bobExcited charlieExcited).re + (M charlieExcited bobExcited).re) +
       (1 - u ^ 2 - v ^ 2) * (M ground ground).re) / 2 := by
  norm_num [Density.expect, diskState, trace, diag, Matrix.mul_apply, Matrix.smul_apply,
    vecMulVec_apply, excitation, vacuum, aliceExcited, bobExcited, charlieExcited, ground,
    Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, sq]
  ring

/-- Alice uses two equatorial bisectors. Her partners both use the X and Y axes. -/
def bisectorSpin (x : Bool) : Spin (Fin 2) :=
  pauli (Real.sqrt 2 / 2) (if x then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2) 0 (by
    cases x <;> simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

def axisSpin (y : Bool) : Spin (Fin 2) :=
  pauli (if y then 0 else 1) (if y then 1 else 0) 0 (by cases y <;> norm_num)

/-- The two equatorial Pauli tensors have isotropic XY blocks u I and v I. -/
theorem disk_equatorial_tensors (u v : ℝ) (h : u ^ 2 + v ^ 2 ≤ 1)
    (x y p q : ℝ) (ha : x ^ 2 + y ^ 2 + (0 : ℝ) ^ 2 = 1)
    (hb : p ^ 2 + q ^ 2 + (0 : ℝ) ^ 2 = 1) :
    (diskState u v h).expect (tensor (pauli x y 0 ha).op (pauli p q 0 hb).op
      (1 : Operator (Fin 2))) = u * (x * p + y * q) ∧
    (diskState u v h).expect (tensor (pauli x y 0 ha).op (1 : Operator (Fin 2))
      (pauli p q 0 hb).op) = v * (x * p + y * q) := by
  constructor <;>
    simp [disk_expect, tensor, pauli, aliceExcited, bobExcited, charlieExcited, ground,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The same six local settings attain the entire disk as the source state varies. -/
theorem diskState_scores (u v : ℝ) (h : u ^ 2 + v ^ 2 ≤ 1) :
    let E := quantumCorrelations (diskState u v h) bisectorSpin axisSpin axisSpin
    E.S_AB = 2 * Real.sqrt 2 * u ∧ E.S_AC = 2 * Real.sqrt 2 * v := by
  dsimp only [Correlations.S_AB, Correlations.S_AC, chsh, quantumCorrelations, bisectorSpin, axisSpin]
  constructor
  · simp [(disk_equatorial_tensors u v h _ _ _ _ _ _).1]
    ring
  · simp [(disk_equatorial_tensors u v h _ _ _ _ _ _).2]
    ring

/-- Exact quantum projection. Even the converse needs only three qubits and
a fixed measurement menu, independent of the two requested scores. -/
theorem three_qubit_scores_iff (s t : ℝ) :
    (∃ ρ : Density ThreeQubits,
      let E := quantumCorrelations ρ bisectorSpin axisSpin axisSpin
      E.S_AB = s ∧ E.S_AC = t) ↔ s ^ 2 + t ^ 2 ≤ 8 := by
  constructor
  · rintro ⟨ρ, hs, ht⟩
    have h := quantum_toner_verstraete ρ bisectorSpin axisSpin axisSpin
    simpa only [hs, ht] using h
  · intro h
    let k := Real.sqrt 2 / 4
    have hk : k ^ 2 = 1 / 8 := by
      dsimp [k]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hu : (k * s) ^ 2 + (k * t) ^ 2 ≤ 1 := by
      rw [mul_pow, mul_pow, hk]
      linarith
    have inv : 2 * Real.sqrt 2 * k = 1 := by
      dsimp [k]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨diskState (k * s) (k * t) hu, ?_⟩
    simpa only [← mul_assoc, inv, one_mul] using diskState_scores (k * s) (k * t) hu

/-- Quantum experiments touch a no-signaling facet precisely at equal absolute
scores of two. This includes all four independent sign choices. -/
theorem quantum_diamond_contact {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (ρ : Density ((ι × κ) × ν))
    (A : Bool → Spin ι) (B : Bool → Spin κ) (C : Bool → Spin ν) :
    let E := quantumCorrelations ρ A B C
    |E.S_AB| + |E.S_AC| = 4 ↔ |E.S_AB| = 2 ∧ |E.S_AC| = 2 := by
  let E := quantumCorrelations ρ A B C
  have bound : E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8 := quantum_toner_verstraete ρ A B C
  rw [← sq_abs E.S_AB, ← sq_abs E.S_AC] at bound
  change |E.S_AB| + |E.S_AC| = 4 ↔ _
  constructor
  · intro h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    have eq : |E.S_AB| = |E.S_AC| := by nlinarith only [bound, hsq, sq_nonneg (|E.S_AB| - |E.S_AC|)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, ht⟩
    linarith

/-- Fix the total absolute CHSH score and measure the imbalance between the partners. -/
def AttainableSplit (m d : ℝ) : Prop :=
  ∃ ρ : Density ThreeQubits,
    let E := quantumCorrelations ρ bisectorSpin axisSpin axisSpin
    |E.S_AB| + |E.S_AC| = m ∧ abs (|E.S_AB| - |E.S_AC|) = d

theorem attainable_split_iff (m d : ℝ) :
    AttainableSplit m d ↔ 0 ≤ d ∧ d ≤ m ∧ m ^ 2 + d ^ 2 ≤ 16 := by
  constructor
  · rintro ⟨ρ, rfl, rfl⟩
    let E := quantumCorrelations ρ bisectorSpin axisSpin axisSpin
    have hx := abs_nonneg E.S_AB
    have hy := abs_nonneg E.S_AC
    have hq : E.S_AB ^ 2 + E.S_AC ^ 2 ≤ 8 := quantum_toner_verstraete ρ _ _ _
    rw [← sq_abs E.S_AB, ← sq_abs E.S_AC] at hq
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · change -(|E.S_AB| + |E.S_AC|) ≤ |E.S_AB| - |E.S_AC|
      linarith
    · change |E.S_AB| - |E.S_AC| ≤ |E.S_AB| + |E.S_AC|
      linarith
    · rw [sq_abs]
      change (|E.S_AB| + |E.S_AC|) ^ 2 + (|E.S_AB| - |E.S_AC|) ^ 2 ≤ 16
      linarith only [hq]
  · rintro ⟨hd, hdm, hq⟩
    let s := (m + d) / 2
    let t := (m - d) / 2
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have ht : 0 ≤ t := by dsimp [t]; linarith
    obtain ⟨ρ, h₁, h₂⟩ := (three_qubit_scores_iff s t).mpr (by dsimp [s, t]; linarith only [hq])
    refine ⟨ρ, ?_⟩
    dsimp only at h₁ h₂ ⊢
    rw [h₁, h₂, abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (show 0 ≤ s - t by
      dsimp [s, t]; linarith)]
    constructor <;> dsimp [s, t] <;> ring

/-- Sharp stability of facet contact. Above total score √8 the curved boundary
sets the largest imbalance. Below it all of the score can belong to one pair. -/
theorem greatest_imbalance {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 4) :
    IsGreatest {d : ℝ | AttainableSplit m d} (min m (Real.sqrt (16 - m ^ 2))) := by
  have rad : 0 ≤ 16 - m ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ 4 + m by linarith)]
  have root := Real.sq_sqrt rad
  have nonneg := le_min hm (Real.sqrt_nonneg (16 - m ^ 2))
  constructor
  · apply (attainable_split_iff _ _).mpr
    refine ⟨nonneg, min_le_left _ _, ?_⟩
    have h := min_le_right m (Real.sqrt (16 - m ^ 2))
    nlinarith only [root, sq_le_sq' (show -Real.sqrt (16 - m ^ 2) ≤ min m _ by
      linarith [Real.sqrt_nonneg (16 - m ^ 2)]) h]
  · intro d hd
    obtain ⟨hd₀, hdm, hdq⟩ := (attainable_split_iff m d).mp hd
    apply le_min hdm
    exact Real.le_sqrt_of_sq_le (by linarith)

/-- Both individual tests can pass the Tsirelson bound strictly while their
pair, even in the interior of the no-signaling diamond, is postquantum. -/
theorem interior_postquantum_example :
    ∃ P : NoSignalingBox,
      P.correlations.S_AB = 8 / 3 ∧ P.correlations.S_AC = 1 ∧
      |P.correlations.S_AB| + |P.correlations.S_AC| < 4 ∧
      max |P.correlations.S_AB| |P.correlations.S_AC| < 2 * Real.sqrt 2 ∧
      8 < P.correlations.S_AB ^ 2 + P.correlations.S_AC ^ 2 := by
  obtain ⟨P, hs, ht⟩ := (no_signaling_scores_iff (8 / 3) 1).mpr (by norm_num)
  refine ⟨P, hs, ht, ?_⟩
  rw [hs, ht]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end Attainment

end

end DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
