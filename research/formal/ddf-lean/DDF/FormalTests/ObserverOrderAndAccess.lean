import DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
import DDF.Groundings.QuantumInfoEntanglementMeasurementBridge
import DDF.Meta.KernelHygieneAndVacuityAudit
import Lean.Util.CollectAxioms

/-!
# Observer order, prediction and counterexample regressions

Two frames reverse the very same detector events. A joint law admits both
sampling orders. Requiring the same hidden seed and local first response
to give the same *individual* outputs in both orders is stronger. The
estimate below quantifies the obstruction for the DDF settings, in the
spirit of the deterministic-order question in Gisin (arXiv:1002.1390).
It concerns coupled simulations, never a rate of physical disagreements
between real observers. The examples exercise other model boundaries.
-/

namespace DDF.FormalTests.ObserverOrderAndAccess

noncomputable section
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
open DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
open DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation
open DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.Physics.QuantumEntanglementAndBellInequality
open scoped InnerProductSpace
open MeasureTheory

theorem opposite_orders :
    Earlier31 toward31 singletExperiment.right singletExperiment.left ∧
    Earlier31 away31 singletExperiment.left singletExperiment.right := by
  have clock (f : Frame31) (p q : Event31) :
      Earlier31 f p q ↔
      p.1 - f.val.2 * ⟪f.val.1, p.2⟫_ℝ < q.1 - f.val.2 * ⟪f.val.1, q.2⟫_ℝ :=
    mul_lt_mul_iff_right₀ (gamma_pos f.property.2)
  norm_num [clock, toward31, away31, axisFrame, singletExperiment,
    EuclideanSpace.inner_single_left]

/-- Draw a fair first bit, then use this conditional probability for
the second. Either order realizes exactly the DDF joint probability. -/
def second (x y : ℝ) (a b : Bool) := (1 - sign a * sign b * Real.cos (x-y)) / 2

theorem two_sampling_orders (x y : ℝ) (a b : Bool) :
    0 ≤ second x y a b ∧
    (∑ z : Bool, second x y a z) = 1 ∧ (∑ z : Bool, second x y z b) = 1 ∧
    1/2 * second x y a b = singletExperiment.probability x y a b ∧
    1/2 * second y x b a = singletExperiment.probability x y a b := by
  have scale (u v : Bool) : second x y u v = 2 * singletExperiment.probability x y u v := by
    rw [second, born_cell]
    ring
  have flip : second y x b a = second x y a b := by
    rw [second, second, show y-x = -(x-y) by ring, Real.cos_neg, mul_comm (sign b)]
  simp only [flip, scale, ← Finset.mul_sum, (detector_statistics.marginal x y a b).1,
    (detector_statistics.marginal x y a b).2]
  refine ⟨mul_nonneg (by norm_num) (born_nonneg _ _ _ _), ?_⟩
  norm_num
  ring

section Coupling
variable {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]

/-- A signed binary response differs from another by either zero or two. -/
def mismatch (B C : Λ → ℝ) := (∫ k, |B k - C k| ∂μ) / 2

theorem binary_cost {b c : ℝ} (hb : |b| = 1) (hc : |c| = 1) :
    |b-c| / 2 = if b = c then 0 else 1 := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with rfl | rfl <;> norm_num

theorem discrepancy (A B C : Λ → ℝ) (ma : Measurable A) (mb : Measurable B)
    (mc : Measurable C) (ha : ∀ k, |A k| = 1) (hb : ∀ k, |B k| = 1)
    (hc : ∀ k, |C k| = 1) :
    |(∫ k, A k * C k ∂μ) - ∫ k, A k * B k ∂μ| ≤ 2 * mismatch μ B C := by
  have int (D : Λ → ℝ) (md : Measurable D) (hd : ∀ k, |D k| = 1) :
      Integrable (fun k => A k * D k) μ := by
    apply Integrable.of_bound (ma.mul md).aestronglyMeasurable 1
    exact ae_of_all _ fun k => by simp [Real.norm_eq_abs, ha k, hd k]
  rw [← integral_sub (int C mc hc) (int B mb hb), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← mul_sub, Real.norm_eq_abs, abs_mul, ha, one_mul, abs_sub_comm (C _)]
  rw [mismatch]
  exact le_of_eq (by ring)

/-- Shared seed k is distributed independently of the settings. A x k and
B y k are each wing's response when first. C x y k is the right response
when second, allowed to use both settings. If the left-first simulation
matches the four singlet correlations, switching to the right-first rule
must change the right result on at least this fraction of uniformly sampled
setting pairs and seeds. No restrictions on the other second response. -/
theorem order_disagreement_floor (A B : Bool → Λ → ℝ) (C : Bool → Bool → Λ → ℝ)
    (ma : ∀ x, Measurable (A x)) (mb : ∀ y, Measurable (B y))
    (mc : ∀ x y, Measurable (C x y)) (ha : ∀ x k, |A x k| = 1)
    (hb : ∀ y k, |B y k| = 1) (hc : ∀ x y k, |C x y k| = 1)
    (fit : ∀ x y, singletExperiment.table x y = ∫ k, A x k * C x y k ∂μ) :
    let d := fun x y => mismatch μ (B y) (C x y)
    (Real.sqrt 2 - 1) / 4 ≤
      (d true false + d true true + d false false + d false true) / 4 := by
  dsimp only
  let E := fun x y => ∫ k, A x k * B y k ∂μ
  have budget (x y : Bool) : |singletExperiment.table x y - E x y| ≤
      2 * mismatch μ (B y) (C x y) := by
    rw [fit]
    exact discrepancy μ _ _ _ (ma x) (mb y) (mc x y) (ha x) (hb y) (hc x y)
  have localBound : |chsh E true false false true| ≤ 2 :=
    local_integral_chsh μ A B ma mb (fun x k => (ha x k).le) (fun y k => (hb y k).le)
  have quantum := detector_statistics.chshValue
  have b₁ := abs_le.mp (budget true false)
  have b₂ := abs_le.mp (budget true true)
  have b₃ := abs_le.mp (budget false false)
  have b₄ := abs_le.mp (budget false true)
  rw [abs_le, chsh] at localBound
  rw [chsh, abs_eq_max_neg, max_def] at quantum
  split at quantum <;> linarith

end Coupling

example : (1035 : ℝ) / 10000 < (Real.sqrt 2 - 1) / 4 := by
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-! ## Matching finite construction

A hidden seed chooses one exceptional setting pair uniformly, an
independent fair simultaneous sign flip, and a repair flag of probability
√2 - 1. The first responses are local. They miss the desired parity
only on the exceptional setting. Only the second response may be repaired.
The same seed space and weights work for *both* orders and all settings.
-/

namespace Sharp
open DDF.Foundations.InformationAndCoding

abbrev Seed := Bool × Bool × Bool × Bool

def weight (k : Seed) : ℝ :=
  if k.2.2.1 then (Real.sqrt 2 - 1)/8 else (2 - Real.sqrt 2)/8

theorem valid_weights : IsProbabilityOn Finset.univ weight := by
  constructor
  · intro k _
    unfold weight
    split <;> nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · simp [Fintype.sum_prod_type, weight]
    ring

/-- True means opposite bits. DDF uses the exceptional CHSH sign at (false,true). -/
def opposite (x y : Bool) := !(!x && y)
def exceptional (x y : Bool) (k : Seed) := (x == k.1) && (y == k.2.1)
def parity (x y : Bool) (k : Seed) := opposite x y ^^ exceptional x y k
def firstL (x : Bool) (k : Seed) := k.2.2.2 ^^ parity x false k
def firstR (y : Bool) (k : Seed) := k.2.2.2 ^^ parity false y k ^^ parity false false k

theorem first_parity (x y : Bool) (k : Seed) :
    (firstL x k ^^ firstR y k) = parity x y k := by
  revert x y k
  decide +kernel

def draw (rightFirst x y : Bool) (k : Seed) : Bool × Bool :=
  let fix := k.2.2.1 && exceptional x y k
  if rightFirst then (firstL x k ^^ fix, firstR y k)
  else (firstL x k, firstR y k ^^ fix)

theorem order_locality (x y : Bool) (k : Seed) :
    (draw false x y k).1 = firstL x k ∧ (draw true x y k).2 = firstR y k := ⟨rfl, rfl⟩

/- Exactly the floor of the integral bound, for each setting pair. -/
set_option maxHeartbeats 1200000 in
theorem attains_floor (x y : Bool) :
    (∑ k : Seed, if (draw false x y k).2 = (draw true x y k).2 then 0 else weight k) =
      (Real.sqrt 2 - 1)/4 := by
  cases x <;> cases y <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight, draw, firstL, firstR, parity,
      opposite, exceptional] <;> ring

/- Check all 32 ordered Born cells, including the fair individual
marginals, directly against the density-derived probabilities. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem attains_joint (rightFirst x y a b : Bool) :
    (∑ k : Seed, if draw rightFirst x y k = (a,b) then weight k else 0) =
      singletExperiment.probability (aliceAngle x) (bobAngle y) a b := by
  have convert : singletExperiment.probability (aliceAngle x) (bobAngle y) a b =
      (1 + sign a * sign b * singletCorrelation (aliceAngle x) (bobAngle y)) / 4 := by
    rw [born_cell, singlet_correlation]
    ring
  rw [convert]
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := singlet_angle_table
  cases x <;> cases y <;> cases rightFirst <;> cases a <;> cases b <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight, draw, firstL, firstR, parity,
      opposite, exceptional, aliceAngle, bobAngle, sign, h₀₀, h₀₁, h₁₀, h₁₁] <;> ring

/-- The full pair disagrees exactly as often as the right bit. -/
theorem pair_disagreement (x y : Bool) (k : Seed) :
    draw false x y k ≠ draw true x y k ↔
      (draw false x y k).2 ≠ (draw true x y k).2 := by
  revert x y k
  decide +kernel

end Sharp

/-! ## Independent QuantumInfo checks

The external route uses purification and separability of a pure state
with a pure marginal. It also covers mixed quantum side information and
arbitrary finite measurement alphabets. The marginal must be the entire
pure source, not a single reduced spin of an entangled pair.
-/
namespace QuantumCheck

open DDF.Groundings.QuantumInfoEntanglementMeasurementBridge
open scoped Kronecker HermitianMat RealInnerProductSpace

variable {T S R X Y : Type*} [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
  [Fintype R] [DecidableEq R] [Fintype X] [Fintype Y]

/-- Discard a purifying reference while leaving the tag and the test system. -/
theorem discard_ref (σ : MState (R × T)) (ω : MState S) :
    (σ ⊗ᴹ ω).assoc.traceLeft = σ.traceLeft ⊗ᴹ ω := by
  apply MState.ext_m
  ext i j
  change (∑ a : R, σ.m (a,i.1) (a,j.1) * ω.m i.2 j.2) =
    (∑ a : R, σ.m (a,i.1) (a,j.1)) * ω.m i.2 j.2
  rw [Finset.sum_mul]

/-- Any extension of a pure marginal is a product. The side system can
include correlated observers and an arbitrary unobserved environment. -/
theorem pure_marginal_splits (ρ : MState (T × S))
    (hp : ∃ ψ, ρ.traceLeft = MState.pure ψ) :
    ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft := by
  let P := MState.pure ρ.purify
  let e : ((T × S) × T) × S ≃ (T × S) × (T × S) :=
    (Equiv.prodAssoc (T × S) T S).trans (Equiv.prodComm _ _)
  obtain ⟨ψ, hψ⟩ := MState.relabel_pure_exists ρ.purify e
  change P.SWAP.assoc' = MState.pure ψ at hψ
  have marg : (MState.pure ψ).traceLeft = ρ.traceLeft := by
    rw [← hψ, MState.traceLeft_assoc', MState.traceLeft_SWAP]
    exact congrArg MState.traceLeft ρ.purify_spec
  obtain ⟨ω, hω⟩ := hp
  have sep := (MState.pure_separable_iff_traceLeft_pure ψ).mpr ⟨ω, (marg.trans hω).symm⟩
  obtain ⟨u,v,hv⟩ := (MState.pure_separable_iff_IsProd ψ).mp sep
  have fact : ρ = (MState.pure u).traceLeft ⊗ᴹ MState.pure v := by
    calc
      ρ = P.SWAP.assoc'.assoc.traceLeft := by
        rw [MState.assoc_assoc', MState.traceLeft_SWAP]
        exact ρ.purify_spec.symm
      _ = _ := by rw [hψ, hv, MState.pure_prod_pure, discard_ref]
  rw [fact, MState.traceRight_prod_eq, MState.traceLeft_prod_eq]

/-- The complete joint distribution factors for every pair of local
POVMs, including different outcome alphabets on the two sides. -/
theorem side_measurement_independent (ρ : MState (T × S))
    (hp : ∃ ψ, ρ.traceLeft = MState.pure ψ)
    (P : _root_.POVM X T) (Q : _root_.POVM Y S) (i : X) (j : Y) :
    ((productPOVM P Q).measure ρ (i,j) : ℝ) =
      (P.measure ρ.traceRight i : ℝ) * (Q.measure ρ.traceLeft j : ℝ) := by
  conv_lhs => rw [pure_marginal_splits ρ hp]
  change ⟪P.mats i ⊗ₖ Q.mats j, ρ.traceRight.M ⊗ₖ ρ.traceLeft.M⟫ =
    ⟪P.mats i, ρ.traceRight.M⟫ * ⟪Q.mats j, ρ.traceLeft.M⟫
  rw [← Complex.ofReal_inj, Complex.ofReal_mul]
  simp only [← RCLike.ofReal_eq_complex_ofReal, HermitianMat.inner_eq_trace_rc,
    HermitianMat.kronecker_mat, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem singlet_pure : ∃ ψ, singletState = MState.pure ψ := by
  apply (MState.pure_iff_purity_one singletState).mpr
  apply Subtype.ext
  change (singletState.purity : ℝ) = 1
  rw [purity_eq_ddf]
  change (singlet.matrix * singlet.matrix).trace.re = 1
  have h : singlet.matrix * 1 * singlet.matrix =
      (1 * singlet.matrix).trace • singlet.matrix := by
    obtain ⟨c, v, hv⟩ := singlet_is_rank_one
    rw [hv]
    exact rank_one_sandwich c v 1
  rw [mul_one, one_mul, singlet.trace_one, one_smul] at h
  rw [h, singlet.trace_one, Complex.one_re]

/-- Every accessible tag outcome is independent of the *pair*, provided
the full two-spin marginal is the DDF singlet and all readouts are fixed. -/
theorem tag_and_pair (ρ : MState (T × SpinIndex)) (source : ρ.traceLeft = singletState)
    (P : _root_.POVM X T) (i : X) (x y : ℝ) (a b : Bool) :
    ((productPOVM P (productPOVM (spinPOVM x) (spinPOVM y))).measure ρ (i,a,b) : ℝ) =
      (P.measure ρ.traceRight i : ℝ) * singletExperiment.probability x y a b := by
  have hp : ∃ ψ, ρ.traceLeft = MState.pure ψ := source.symm ▸ singlet_pure
  rw [side_measurement_independent _ hp, source, singlet_measure, born_cell]

/-- Independent check of both ordered simulations against the official
QuantumInfo product measurement on the two-spin state. -/
theorem ordered_quantumInfo (order x y a b : Bool) :
    (∑ k : Sharp.Seed, if Sharp.draw order x y k = (a,b) then Sharp.weight k else 0) =
      ((productPOVM (spinPOVM (aliceAngle x)) (spinPOVM (bobAngle y))).measure
        singletState (a,b) : ℝ) := by
  rw [Sharp.attains_joint, singlet_measure, born_cell]

/-- Dropping the pure-marginal hypothesis matters. Regard one spin as
the tag and the other as the target. At equal angles the two bits are
certainly opposite, and both opposite pairs occur with probability 1/2. -/
theorem one_spin_exception (x : ℝ) :
    (¬ ∃ ψ, singletState.traceLeft = MState.pure ψ) ∧
    ∀ a b, ((productPOVM (spinPOVM x) (spinPOVM x)).measure singletState (a,b) : ℝ) =
      if a = b then 0 else 1/2 := by
  constructor
  · intro hp
    apply singlet_violation_and_nonseparability.2
    rw [pure_marginal_splits singletState hp]
    exact MState.IsSeparable_prod _ _
  · intro a b
    cases a <;> cases b <;> norm_num [singlet_measure, sign]

end QuantumCheck

/-! ## Checked numerical and logical edge cases -/

example (v : ℝ) (hv : 0 < v) : ∃ d w : ℝ, 0 < d ∧ 0 < w ∧ 21 = d/v + w :=
  unspecified_distance (by norm_num) hv

example : FitsDelay 1 21 (1/20) ∧ FitsDelay 1 21 1 ∧ ¬ FitsDelay 1 21 (1/22) := by
  rw [fitsDelay_iff (by norm_num : (0 : ℝ) < 1/20), fitsDelay_iff one_pos,
    fitsDelay_iff (by norm_num : (0 : ℝ) < 1/22)]
  norm_num

example : observed 1 (3/5) = observed (1-2/5) 1 ∧
    plusReturn (DDF.Physics.QuantumDecoherenceAndMeasurement.coupled (observed 1 (3/5))) = 4/5 := by
  rw [observed_eq_iff (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]),
    (observed_return _ (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])).1]
  norm_num

example (p : ℝ) :
    (p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ r ∈ Set.Icc (0 : ℝ) 1,
     observed (1-p) r = observed 1 (3/5)) ↔ p ∈ Set.Icc (0 : ℝ) (2/5) := by
  rw [collapse_interval (by norm_num [Set.mem_Icc])]
  norm_num

example : ¬ ∃ w : Fin 3 → Bool, (∃ i, w i = false) ∧ ∀ i ∈ (Set.univ : Set (Fin 3)), w i = true := by
  rw [missing_law_scope]
  simp

example (i : Fin 3) : ∃ w : Fin 3 → Bool,
    (∃ j, w j = false) ∧ ∀ j ∈ ({i}ᶜ : Set (Fin 3)), w j = true := by
  rw [missing_law_scope]
  exact ⟨i, by simp⟩

example : SharedRecord jointTag.q ∧ Dominated jointTag.q 0 ∧ ¬ SourcePart jointTag :=
  ⟨shared_of_slice _, joint_tag_separation⟩

example : ∀ n : ℕ, 0 < n → |2 * jointTag.left 0 - jointTag.mass| ≤ Real.pi^2/(8*n) := by
  intro n hn
  simpa using jointTag.finite_bias 0 n hn (ε := 0)
    (fun _ _ => ⟨jointTag_dominated _ _, jointTag_dominated _ _⟩)
    (jointTag_dominated _ _) (jointTag_dominated _ _)

end

end DDF.FormalTests.ObserverOrderAndAccess

-- Keep the main cross-model implications under the strict hypothesis check.
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.CausalAccess.positive_locality_iff
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality.one_life_does_not_decide_reversal
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality.SharedRecord.no_personal_bias
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords.collapse_interval
#ddf_check_nonvacuous DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords.read_without_recovery_iff
#ddf_check_nonvacuous DDF.FormalTests.ObserverOrderAndAccess.order_disagreement_floor
#ddf_check_nonvacuous DDF.FormalTests.ObserverOrderAndAccess.QuantumCheck.pure_marginal_splits
#ddf_check_nonvacuous DDF.FormalTests.ObserverOrderAndAccess.QuantumCheck.tag_and_pair

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
