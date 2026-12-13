import DDF.Foundations.InformationAndCoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite probability distributions, selection identities, and exponential tilting

This module develops finite discrete probability distributions over any strictly
ordered field `K` (instantiating both `ℚ` and `ℝ`), together with moments,
independence on product spaces, hierarchical total covariance, the Robertson-Price
selection law, two-stratum mediant truncation shifts, and real-valued relative
entropy, total variation distance, exponential tilting, the Gibbs variational
identity, and finite exponential Jensen bounds.
-/

namespace DDF.Foundations.FiniteProbabilityAndTilting

open scoped BigOperators

/-! ## Section 1: Polymorphic Finite Probability Distributions, Moments, and Total Covariance -/

/-- A finite discrete probability distribution on a finite type `Ω` over an ordered field `K`. -/
@[ext]
structure FiniteLaw (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Ω : Type*) [Fintype Ω] where
  prob : Ω → K
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω, prob ω = 1

section FiniteMoments

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section SingleSpace

variable {Ω : Type*} [Fintype Ω]

/-- Every atom of a finite probability law has mass at most `1`. -/
theorem FiniteLaw.le_one (μ : FiniteLaw K Ω) (ω : Ω) : μ.prob ω ≤ 1 :=
  μ.sum_one ▸ Finset.single_le_sum (fun i _ => μ.nonneg i) (Finset.mem_univ ω)

/-- Every finite probability law assigns strictly positive mass to at least one atom. -/
theorem FiniteLaw.exists_pos (μ : FiniteLaw K Ω) : ∃ ω : Ω, 0 < μ.prob ω := by
  have hsum : (0 : K) < ∑ ω : Ω, μ.prob ω := by
    rw [μ.sum_one]
    exact zero_lt_one
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => μ.nonneg i)).mp hsum
  exact ⟨ω, hω⟩

/-- Expectation `E_μ[X] = ∑ ω, μ.prob ω * X ω` under a finite probability law `μ`. -/
def expectation (μ : FiniteLaw K Ω) (X : Ω → K) : K :=
  ∑ ω, μ.prob ω * X ω

/-- Centered fluctuation `X ω - E_μ[X]` under a finite probability law `μ`. -/
def centered (μ : FiniteLaw K Ω) (X : Ω → K) (ω : Ω) : K :=
  X ω - expectation μ X

/-- Covariance `Cov_μ(X, Y) = E_μ[(X - E_μ[X]) * (Y - E_μ[Y])]` under `μ`. -/
def covariance (μ : FiniteLaw K Ω) (X Y : Ω → K) : K :=
  expectation μ (fun ω => centered μ X ω * centered μ Y ω)

/-- Variance `Var_μ(X) = Cov_μ(X, X)` under `μ`. -/
def variance (μ : FiniteLaw K Ω) (X : Ω → K) : K :=
  covariance μ X X

/-- Probability `P_μ(E)` of a decidable event `E` under `μ`. -/
def eventProb (μ : FiniteLaw K Ω) (E : Ω → Prop) [DecidablePred E] : K :=
  ∑ ω, if E ω then μ.prob ω else 0

theorem eventProb_nonneg (μ : FiniteLaw K Ω) (E : Ω → Prop) [DecidablePred E] :
    0 ≤ eventProb μ E := by
  unfold eventProb
  apply Finset.sum_nonneg
  intro ω _
  by_cases h : E ω
  · simp only [ite_eq_left h]
    exact μ.nonneg ω
  · simp only [ite_eq_right h]
    exact le_rfl

theorem eventProb_le_one (μ : FiniteLaw K Ω) (E : Ω → Prop) [DecidablePred E] :
    eventProb μ E ≤ 1 := by
  unfold eventProb
  calc
    (∑ ω, if E ω then μ.prob ω else 0) ≤ ∑ ω, μ.prob ω := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : E ω
      · simp only [ite_eq_left h]
        exact le_rfl
      · simp only [ite_eq_right h]
        exact μ.nonneg ω
    _ = 1 := μ.sum_one

theorem expectation_congr {μ : FiniteLaw K Ω} {X Y : Ω → K} (h : ∀ ω, X ω = Y ω) :
    expectation μ X = expectation μ Y := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro ω _
  rw [h ω]

theorem expectation_nonneg (μ : FiniteLaw K Ω) {X : Ω → K} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ expectation μ X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hX ω)

theorem expectation_mono (μ : FiniteLaw K Ω) {X Y : Ω → K} (h : ∀ ω, X ω ≤ Y ω) :
    expectation μ X ≤ expectation μ Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem expectation_const (μ : FiniteLaw K Ω) (c : K) :
    expectation μ (fun _ => c) = c := by
  unfold expectation
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

theorem expectation_add (μ : FiniteLaw K Ω) (X Y : Ω → K) :
    expectation μ (fun ω => X ω + Y ω) = expectation μ X + expectation μ Y := by
  unfold expectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_sub (μ : FiniteLaw K Ω) (X Y : Ω → K) :
    expectation μ (fun ω => X ω - Y ω) = expectation μ X - expectation μ Y := by
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_neg (μ : FiniteLaw K Ω) (X : Ω → K) :
    expectation μ (fun ω => -X ω) = -expectation μ X := by
  unfold expectation
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_const_mul (μ : FiniteLaw K Ω) (c : K) (X : Ω → K) :
    expectation μ (fun ω => c * X ω) = c * expectation μ X := by
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expectation_finset_sum {ι : Type*} (μ : FiniteLaw K Ω) (t : Finset ι)
    (F : ι → Ω → K) :
    expectation μ (fun ω => ∑ i ∈ t, F i ω) = ∑ i ∈ t, expectation μ (F i) := by
  unfold expectation
  calc
    ∑ ω, μ.prob ω * ∑ i ∈ t, F i ω = ∑ ω, ∑ i ∈ t, μ.prob ω * F i ω := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ t, ∑ ω, μ.prob ω * F i ω := Finset.sum_comm

theorem expectation_centered_eq_zero (μ : FiniteLaw K Ω) (X : Ω → K) :
    expectation μ (centered μ X) = 0 := by
  change expectation μ (fun ω => X ω - expectation μ X) = 0
  rw [expectation_sub, expectation_const, sub_self]

theorem covariance_eq_mixed_moment (μ : FiniteLaw K Ω) (X Y : Ω → K) :
    covariance μ X Y = expectation μ (fun ω => X ω * Y ω) - expectation μ X * expectation μ Y := by
  unfold covariance centered
  have h :
      (fun ω => (X ω - expectation μ X) * (Y ω - expectation μ Y)) =
        fun ω =>
          X ω * Y ω - expectation μ Y * X ω - expectation μ X * Y ω +
            expectation μ X * expectation μ Y := by
    funext ω
    ring
  rw [h, expectation_add, expectation_sub, expectation_sub,
    expectation_const_mul, expectation_const_mul, expectation_const]
  ring

theorem covariance_symm (μ : FiniteLaw K Ω) (X Y : Ω → K) :
    covariance μ X Y = covariance μ Y X := by
  unfold covariance expectation
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem covariance_const_left (μ : FiniteLaw K Ω) (c : K) (Y : Ω → K) :
    covariance μ (fun _ => c) Y = 0 := by
  rw [covariance_eq_mixed_moment, expectation_const_mul, expectation_const, sub_self]

theorem covariance_const_right (μ : FiniteLaw K Ω) (X : Ω → K) (c : K) :
    covariance μ X (fun _ => c) = 0 := by
  rw [covariance_symm, covariance_const_left]

theorem covariance_add_left (μ : FiniteLaw K Ω) (X₁ X₂ Y : Ω → K) :
    covariance μ (fun ω => X₁ ω + X₂ ω) Y = covariance μ X₁ Y + covariance μ X₂ Y := by
  rw [covariance_eq_mixed_moment, covariance_eq_mixed_moment, covariance_eq_mixed_moment]
  have h : (fun ω => (X₁ ω + X₂ ω) * Y ω) = (fun ω => X₁ ω * Y ω + X₂ ω * Y ω) := by
    funext ω
    ring
  rw [h, expectation_add, expectation_add]
  ring

theorem covariance_add_right (μ : FiniteLaw K Ω) (X Y₁ Y₂ : Ω → K) :
    covariance μ X (fun ω => Y₁ ω + Y₂ ω) = covariance μ X Y₁ + covariance μ X Y₂ := by
  rw [covariance_symm, covariance_add_left, covariance_symm μ Y₁ X, covariance_symm μ Y₂ X]

theorem covariance_sub_left (μ : FiniteLaw K Ω) (X₁ X₂ Y : Ω → K) :
    covariance μ (fun ω => X₁ ω - X₂ ω) Y = covariance μ X₁ Y - covariance μ X₂ Y := by
  rw [covariance_eq_mixed_moment, covariance_eq_mixed_moment, covariance_eq_mixed_moment]
  have h : (fun ω => (X₁ ω - X₂ ω) * Y ω) = (fun ω => X₁ ω * Y ω - X₂ ω * Y ω) := by
    funext ω
    ring
  rw [h, expectation_sub, expectation_sub]
  ring

theorem covariance_sub_right (μ : FiniteLaw K Ω) (X Y₁ Y₂ : Ω → K) :
    covariance μ X (fun ω => Y₁ ω - Y₂ ω) = covariance μ X Y₁ - covariance μ X Y₂ := by
  rw [covariance_symm, covariance_sub_left, covariance_symm μ Y₁ X, covariance_symm μ Y₂ X]

theorem covariance_const_mul_left (μ : FiniteLaw K Ω) (c : K) (X Y : Ω → K) :
    covariance μ (fun ω => c * X ω) Y = c * covariance μ X Y := by
  rw [covariance_eq_mixed_moment, covariance_eq_mixed_moment]
  have h : (fun ω => (c * X ω) * Y ω) = (fun ω => c * (X ω * Y ω)) := by
    funext ω
    ring
  rw [h, expectation_const_mul, expectation_const_mul]
  ring

theorem covariance_const_mul_right (μ : FiniteLaw K Ω) (c : K) (X Y : Ω → K) :
    covariance μ X (fun ω => c * Y ω) = c * covariance μ X Y := by
  rw [covariance_symm, covariance_const_mul_left, covariance_symm]

theorem variance_nonneg (μ : FiniteLaw K Ω) (X : Ω → K) : 0 ≤ variance μ X := by
  unfold variance covariance expectation
  apply Finset.sum_nonneg
  intro ω _
  have hsq : 0 ≤ centered μ X ω * centered μ X ω := by
    rw [← sq]
    exact sq_nonneg (centered μ X ω)
  exact mul_nonneg (μ.nonneg ω) hsq

theorem variance_eq_second_moment (μ : FiniteLaw K Ω) (X : Ω → K) :
    variance μ X = expectation μ (fun ω => X ω ^ 2) - expectation μ X ^ 2 := by
  unfold variance
  rw [covariance_eq_mixed_moment]
  have h : (fun ω => X ω * X ω) = (fun ω => X ω ^ 2) := by
    funext ω
    ring
  rw [h]
  ring

theorem variance_add (μ : FiniteLaw K Ω) (X Y : Ω → K) :
    variance μ (fun ω => X ω + Y ω) =
      variance μ X + 2 * covariance μ X Y + variance μ Y := by
  unfold variance
  rw [covariance_add_left, covariance_add_right, covariance_add_right, covariance_symm μ Y X]
  ring

theorem variance_const_mul (μ : FiniteLaw K Ω) (c : K) (X : Ω → K) :
    variance μ (fun ω => c * X ω) = c ^ 2 * variance μ X := by
  unfold variance
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

end SingleSpace

/-! ### Independent Product Laws -/

/-- Independent product law on `Ω₁ × Ω₂`. -/
def prodLaw {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂) : FiniteLaw K (Ω₁ × Ω₂) where
  prob := fun p => μ.prob p.1 * ν.prob p.2
  nonneg := fun p => mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Fintype.sum_mul_sum μ.prob ν.prob, μ.sum_one, ν.sum_one, mul_one]

theorem expectation_prod_left {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂) (X : Ω₁ → K) :
    expectation (prodLaw μ ν) (fun p => X p.1) = expectation μ X := by
  unfold expectation prodLaw
  rw [Fintype.sum_prod_type]
  dsimp only
  apply Finset.sum_congr rfl
  intro a _
  have hmul :
      ∑ b : Ω₂, μ.prob a * ν.prob b * X a =
        ∑ b : Ω₂, (μ.prob a * X a) * ν.prob b := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hmul, ← Finset.mul_sum, ν.sum_one, mul_one]

theorem expectation_prod_right {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂) (Y : Ω₂ → K) :
    expectation (prodLaw μ ν) (fun p => Y p.2) = expectation ν Y := by
  unfold expectation prodLaw
  rw [Fintype.sum_prod_type]
  dsimp only
  have hmul :
      ∑ a : Ω₁, ∑ b : Ω₂, μ.prob a * ν.prob b * Y b =
        ∑ a : Ω₁, μ.prob a * ∑ b : Ω₂, ν.prob b * Y b := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hmul, ← Finset.sum_mul, μ.sum_one, one_mul]

theorem expectation_prod_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂) (X : Ω₁ → K) (Y : Ω₂ → K) :
    expectation (prodLaw μ ν) (fun p => X p.1 * Y p.2) = expectation μ X * expectation ν Y := by
  unfold expectation prodLaw
  rw [Fintype.sum_prod_type]
  dsimp only
  have hmul :
      ∑ a : Ω₁, ∑ b : Ω₂, μ.prob a * ν.prob b * (X a * Y b) =
        ∑ a : Ω₁, ∑ b : Ω₂, (μ.prob a * X a) * (ν.prob b * Y b) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hmul, ← Fintype.sum_mul_sum (fun a => μ.prob a * X a) (fun b => ν.prob b * Y b)]

theorem covariance_indep_prod_eq_zero {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂) (X : Ω₁ → K) (Y : Ω₂ → K) :
    covariance (prodLaw μ ν) (fun p => X p.1) (fun p => Y p.2) = 0 := by
  rw [covariance_eq_mixed_moment, expectation_prod_mul, expectation_prod_left,
    expectation_prod_right, sub_self]

theorem eventProb_prod_left {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂)
    (E : Ω₁ → Prop) [DecidablePred E] :
    eventProb (prodLaw μ ν) (fun p => E p.1) = eventProb μ E := by
  unfold eventProb prodLaw
  rw [Fintype.sum_prod_type]
  dsimp only
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a
  · simp only [ite_eq_left h]
    rw [← Finset.mul_sum, ν.sum_one, mul_one]
  · simp only [ite_eq_right h, Finset.sum_const_zero]

theorem eventProb_prod_right {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ : FiniteLaw K Ω₁) (ν : FiniteLaw K Ω₂)
    (E : Ω₂ → Prop) [DecidablePred E] :
    eventProb (prodLaw μ ν) (fun p => E p.2) = eventProb ν E := by
  unfold eventProb prodLaw
  rw [Fintype.sum_prod_type]
  dsimp only
  have hrow : ∀ a : Ω₁,
      (∑ b : Ω₂, if E b then μ.prob a * ν.prob b else 0) =
        μ.prob a * ∑ b : Ω₂, if E b then ν.prob b else 0 := by
    intro a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : E b
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, mul_zero]
  simp_rw [hrow]
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-! ### Hierarchical Mixture Laws and Law of Total Covariance -/

/-- Hierarchical finite mixture law on the dependent fiber space `Σ g, Ω g`. -/
def mixtureLaw {G : Type*} [Fintype G] {Ω : G → Type*} [∀ g, Fintype (Ω g)]
    (q : FiniteLaw K G) (ν : ∀ g, FiniteLaw K (Ω g)) : FiniteLaw K (Σ g, Ω g) where
  prob := fun x => q.prob x.1 * (ν x.1).prob x.2
  nonneg := fun x => mul_nonneg (q.nonneg x.1) ((ν x.1).nonneg x.2)
  sum_one := by
    rw [Fintype.sum_sigma]
    dsimp only
    have hinner : ∀ g : G, ∑ ω : Ω g, q.prob g * (ν g).prob ω = q.prob g := by
      intro g
      rw [← Finset.mul_sum, (ν g).sum_one, mul_one]
    simp_rw [hinner]
    exact q.sum_one

/-- Law of total expectation for a finite hierarchical mixture law. -/
theorem law_of_total_expectation {G : Type*} [Fintype G] {Ω : G → Type*} [∀ g, Fintype (Ω g)]
    (q : FiniteLaw K G) (ν : ∀ g, FiniteLaw K (Ω g)) (X : (Σ g, Ω g) → K) :
    expectation (mixtureLaw q ν) X =
      expectation q (fun g => expectation (ν g) (fun ω => X ⟨g, ω⟩)) := by
  unfold expectation mixtureLaw
  rw [Fintype.sum_sigma]
  dsimp only
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Law of total covariance: total covariance equals between-stratum covariance of
conditional means plus expected within-stratum covariance. -/
theorem law_of_total_covariance {G : Type*} [Fintype G] {Ω : G → Type*} [∀ g, Fintype (Ω g)]
    (q : FiniteLaw K G) (ν : ∀ g, FiniteLaw K (Ω g)) (X Y : (Σ g, Ω g) → K) :
    covariance (mixtureLaw q ν) X Y =
      covariance q
          (fun g => expectation (ν g) (fun ω => X ⟨g, ω⟩))
          (fun g => expectation (ν g) (fun ω => Y ⟨g, ω⟩)) +
        expectation q
          (fun g => covariance (ν g) (fun ω => X ⟨g, ω⟩) (fun ω => Y ⟨g, ω⟩)) := by
  rw [covariance_eq_mixed_moment, covariance_eq_mixed_moment]
  have hwithin :
      (fun g => covariance (ν g) (fun ω => X ⟨g, ω⟩) (fun ω => Y ⟨g, ω⟩)) =
        fun g =>
          expectation (ν g) (fun ω => X ⟨g, ω⟩ * Y ⟨g, ω⟩) -
            expectation (ν g) (fun ω => X ⟨g, ω⟩) * expectation (ν g) (fun ω => Y ⟨g, ω⟩) := by
    funext g
    exact covariance_eq_mixed_moment (ν g) (fun ω => X ⟨g, ω⟩) (fun ω => Y ⟨g, ω⟩)
  rw [hwithin, expectation_sub, ← law_of_total_expectation q ν (fun x => X x * Y x),
    ← law_of_total_expectation q ν X, ← law_of_total_expectation q ν Y]
  ring

/-- Law of total variance: total variance equals between-stratum variance of conditional
means plus expected within-stratum variance. -/
theorem law_of_total_variance {G : Type*} [Fintype G] {Ω : G → Type*} [∀ g, Fintype (Ω g)]
    (q : FiniteLaw K G) (ν : ∀ g, FiniteLaw K (Ω g)) (X : (Σ g, Ω g) → K) :
    variance (mixtureLaw q ν) X =
      variance q (fun g => expectation (ν g) (fun ω => X ⟨g, ω⟩)) +
        expectation q (fun g => variance (ν g) (fun ω => X ⟨g, ω⟩)) :=
  law_of_total_covariance q ν X X

end FiniteMoments

/-! ## Section 2: The Robertson-Price Selection Law and Two-Stratum Mediant Truncation -/

section SelectionAndMediant

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section RobertsonPrice

variable {Ω : Type*} [Fintype Ω]

/-- Selection-reweighted expectation `E_μ[w * Y] / E_μ[w]` under weights `w`. -/
def weightedExpectation (μ : FiniteLaw K Ω) (w Y : Ω → K) : K :=
  expectation μ (fun ω => w ω * Y ω) / expectation μ w

/-- Normalized post-selection law `μ_w(ω) = μ(ω) * w(ω) / E_μ[w]` for nonnegative weights
with strictly positive mean weight. -/
def afterSelectionLaw (μ : FiniteLaw K Ω) (w : Ω → K)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < expectation μ w) : FiniteLaw K Ω where
  prob := fun ω => μ.prob ω * w ω / expectation μ w
  nonneg := fun ω => div_nonneg (mul_nonneg (μ.nonneg ω) (hw_nn ω)) hw_pos.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hw_pos.ne'

theorem expectation_afterSelectionLaw (μ : FiniteLaw K Ω) (w Y : Ω → K)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < expectation μ w) :
    expectation (afterSelectionLaw μ w hw_nn hw_pos) Y = weightedExpectation μ w Y := by
  unfold expectation afterSelectionLaw weightedExpectation
  dsimp only [expectation]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Robertson-Price selection identity: reweighting a distribution by `w` shifts the mean
of `Y` by exactly `Cov_μ(w, Y) / E_μ[w]`. -/
theorem robertson_price_selection_identity (μ : FiniteLaw K Ω) (w Y : Ω → K)
    (hw : expectation μ w ≠ 0) :
    weightedExpectation μ w Y - expectation μ Y = covariance μ w Y / expectation μ w := by
  unfold weightedExpectation
  rw [covariance_eq_mixed_moment, sub_div, mul_div_cancel_left₀ _ hw]

/-- Under positive mean weight, selection reweighting is unbiased on `Y` if and only if
the selection weight `w` and outcome `Y` have zero covariance. -/
theorem robertson_price_zero_bias_iff (μ : FiniteLaw K Ω) (w Y : Ω → K)
    (hw : 0 < expectation μ w) :
    weightedExpectation μ w Y = expectation μ Y ↔ covariance μ w Y = 0 := by
  rw [← sub_eq_zero, robertson_price_selection_identity μ w Y hw.ne',
    div_eq_zero_iff, or_iff_left hw.ne']

/-- Under positive mean weight, selection reweighting strictly raises the mean of `Y`
if and only if `Cov_μ(w, Y) > 0`. -/
theorem robertson_price_pos_bias_iff (μ : FiniteLaw K Ω) (w Y : Ω → K)
    (hw : 0 < expectation μ w) :
    expectation μ Y < weightedExpectation μ w Y ↔ 0 < covariance μ w Y := by
  rw [← sub_pos, robertson_price_selection_identity μ w Y hw.ne',
    div_pos_iff_of_pos_right hw]

/-- Under positive mean weight, selection reweighting strictly lowers the mean of `Y`
if and only if `Cov_μ(w, Y) < 0`. -/
theorem robertson_price_neg_bias_iff (μ : FiniteLaw K Ω) (w Y : Ω → K)
    (hw : 0 < expectation μ w) :
    weightedExpectation μ w Y < expectation μ Y ↔ covariance μ w Y < 0 := by
  rw [← sub_lt_zero, robertson_price_selection_identity μ w Y hw.ne',
    div_lt_iff₀ hw, zero_mul]

/-- Linear leakage identity: if `Cov(X, Y) = 0`, mixing `β * Y` into `α * X` manufactures
covariance `β * Var(Y)` with `Y`. -/
theorem linear_leakage_manufactures_covariance (μ : FiniteLaw K Ω) (α β : K)
    (X Y : Ω → K) (hXY : covariance μ X Y = 0) :
    covariance μ (fun ω => α * X ω + β * Y ω) Y = β * variance μ Y := by
  rw [covariance_add_left, covariance_const_mul_left, covariance_const_mul_left, hXY]
  unfold variance
  ring

theorem linear_leakage_pos_covariance_iff (μ : FiniteLaw K Ω) (α β : K)
    (X Y : Ω → K) (hXY : covariance μ X Y = 0) :
    0 < covariance μ (fun ω => α * X ω + β * Y ω) Y ↔ 0 < β * variance μ Y := by
  rw [linear_leakage_manufactures_covariance μ α β X Y hXY]

theorem linear_leakage_pos_covariance_iff_pos_weight (μ : FiniteLaw K Ω) (α β : K)
    (X Y : Ω → K) (hXY : covariance μ X Y = 0) (hvar : 0 < variance μ Y) :
    0 < covariance μ (fun ω => α * X ω + β * Y ω) Y ↔ 0 < β := by
  rw [linear_leakage_manufactures_covariance μ α β X Y hXY, mul_pos_iff_of_pos_right hvar]

/-- Exact Price equation with selection weight `w`, pre-selection trait `z`, and
transmission change `Δz`: the mean trait shift equals the selection covariance term plus
the weight-averaged transmission term. -/
theorem price_equation_exact (μ : FiniteLaw K Ω) (w z Δz : Ω → K)
    (hw : expectation μ w ≠ 0) :
    weightedExpectation μ w (fun ω => z ω + Δz ω) - expectation μ z =
      covariance μ w z / expectation μ w +
        expectation μ (fun ω => w ω * Δz ω) / expectation μ w := by
  unfold weightedExpectation
  have hmul : (fun ω => w ω * (z ω + Δz ω)) = fun ω => w ω * z ω + w ω * Δz ω := by
    funext ω
    ring
  rw [hmul, expectation_add, add_div]
  have hsel := robertson_price_selection_identity μ w z hw
  unfold weightedExpectation at hsel
  rw [← hsel]
  ring

/-- Unnormalized form of the exact Price equation: `E[w] * ΔE[z] = Cov(w, z) + E[w * Δz]`. -/
theorem price_equation_mul_exact (μ : FiniteLaw K Ω) (w z Δz : Ω → K)
    (hw : expectation μ w ≠ 0) :
    expectation μ w *
        (weightedExpectation μ w (fun ω => z ω + Δz ω) - expectation μ z) =
      covariance μ w z + expectation μ (fun ω => w ω * Δz ω) := by
  rw [price_equation_exact μ w z Δz hw, mul_add, mul_div_cancel₀ _ hw,
    mul_div_cancel₀ _ hw]

/-- Under faithful transmission (`Δz = 0`), the Price equation reduces identically to the
Robertson-Price selection identity. -/
theorem price_equation_faithful_transmission (μ : FiniteLaw K Ω) (w z : Ω → K)
    (hw : expectation μ w ≠ 0) :
    weightedExpectation μ w z - expectation μ z =
      covariance μ w z / expectation μ w := by
  have h := price_equation_exact μ w z (fun _ => 0) hw
  have h0 : (fun ω => w ω * (0 : K)) = fun _ => 0 := by
    funext ω
    ring
  have hz : (fun ω => z ω + (0 : K)) = z := by
    funext ω
    ring
  rw [hz, h0, expectation_const, zero_div, add_zero] at h
  exact h

end RobertsonPrice

/-- Exact two-level Price equation on a finite hierarchical population, decomposing total
selection covariance into between-group and expected within-group components plus
transmission change. -/
theorem two_level_price_equation_exact {G : Type*} [Fintype G]
    {Ω : G → Type*} [∀ g, Fintype (Ω g)]
    (q : FiniteLaw K G) (ν : ∀ g, FiniteLaw K (Ω g))
    (w z Δz : (Σ g, Ω g) → K)
    (hw : expectation (mixtureLaw q ν) w ≠ 0) :
    weightedExpectation (mixtureLaw q ν) w (fun x => z x + Δz x) -
        expectation (mixtureLaw q ν) z =
      (covariance q
          (fun g => expectation (ν g) (fun ω => w ⟨g, ω⟩))
          (fun g => expectation (ν g) (fun ω => z ⟨g, ω⟩)) +
        expectation q
          (fun g => covariance (ν g) (fun ω => w ⟨g, ω⟩) (fun ω => z ⟨g, ω⟩)) +
        expectation (mixtureLaw q ν) (fun x => w x * Δz x)) /
        expectation (mixtureLaw q ν) w := by
  rw [price_equation_exact (mixtureLaw q ν) w z Δz hw,
    law_of_total_covariance q ν w z, ← add_div]

/-! ### Two-Stratum Mediant Truncation -/

/-- Exact two-stratum mediant shift for arbitrary positive stratum weights `wS, wD`. -/
theorem weighted_two_stratum_mediant_shift
    {wS wD mS mD : K} (hwS : 0 < wS) (hwD : 0 < wD) :
    mS - (wS * mS + wD * mD) / (wS + wD) =
      (wD / (wS + wD)) * (mS - mD) := by
  have hsum : wS + wD ≠ 0 := (add_pos hwS hwD).ne'
  apply mul_right_cancel₀ hsum
  rw [sub_mul, div_mul_cancel₀ _ hsum, mul_right_comm (wD / (wS + wD)),
    div_mul_cancel₀ _ hsum]
  ring

/-- The pooled two-stratum weighted average lies strictly below the retained stratum mean
if and only if the dropped stratum mean lies strictly below the retained stratum mean. -/
theorem weighted_two_stratum_mediant_shift_lt_iff
    {wS wD mS mD : K} (hwS : 0 < wS) (hwD : 0 < wD) :
    (wS * mS + wD * mD) / (wS + wD) < mS ↔ mD < mS := by
  have hshare : 0 < wD / (wS + wD) := div_pos hwD (add_pos hwS hwD)
  rw [← sub_pos, weighted_two_stratum_mediant_shift hwS hwD,
    mul_pos_iff_of_pos_left hshare, sub_pos]

/-- Arithmetic mean of an observable `f` over a finite cohort `S`. -/
def cohortMean {α : Type*} (S : Finset α) (f : α → K) : K :=
  (∑ x ∈ S, f x) / (S.card : K)

theorem cohortMean_congr {α : Type*} {S : Finset α} {f₁ f₀ : α → K}
    (h : ∀ x ∈ S, f₁ x = f₀ x) :
    cohortMean S f₁ = cohortMean S f₀ := by
  dsimp only [cohortMean]
  rw [Finset.sum_congr rfl h]

/-- Exact weighted-average decomposition of `cohortMean` over two disjoint nonempty strata. -/
theorem cohortMean_disjUnion {α : Type*}
    (S D : Finset α) (hdisj : Disjoint S D)
    (hS : S.Nonempty) (hD : D.Nonempty) (f : α → K) :
    cohortMean (S.disjUnion D hdisj) f =
      ((S.card : K) * cohortMean S f + (D.card : K) * cohortMean D f) /
        ((S.card : K) + (D.card : K)) := by
  have hnS : (0 : K) < (S.card : K) := Nat.cast_pos.mpr hS.card_pos
  have hnD : (0 : K) < (D.card : K) := Nat.cast_pos.mpr hD.card_pos
  dsimp only [cohortMean]
  rw [Finset.sum_disjUnion hdisj, Finset.card_disjUnion, Nat.cast_add,
    mul_div_cancel₀ _ hnS.ne', mul_div_cancel₀ _ hnD.ne']

/-- Two-stratum mediant truncation identity: dropping a disjoint stratum `D` shifts the
observed cohort mean by the dropped share times the stratum-mean gap. -/
theorem two_stratum_mediant_shift {α : Type*}
    (S D : Finset α) (hdisj : Disjoint S D)
    (hS : S.Nonempty) (hD : D.Nonempty) (f : α → K) :
    cohortMean S f - cohortMean (S.disjUnion D hdisj) f =
      ((D.card : K) / ((S.card : K) + (D.card : K))) *
        (cohortMean S f - cohortMean D f) := by
  have hnS : (0 : K) < (S.card : K) := Nat.cast_pos.mpr hS.card_pos
  have hnD : (0 : K) < (D.card : K) := Nat.cast_pos.mpr hD.card_pos
  rw [cohortMean_disjUnion S D hdisj hS hD f]
  exact weighted_two_stratum_mediant_shift hnS hnD

/-- Truncating a disjoint stratum `D` strictly raises the mean (`cohortMean (S ⊔ D) f <
cohortMean S f`) if and only if the dropped stratum has strictly lower mean than `S`. -/
theorem two_stratum_mediant_shift_lt_iff {α : Type*}
    (S D : Finset α) (hdisj : Disjoint S D)
    (hS : S.Nonempty) (hD : D.Nonempty) (f : α → K) :
    cohortMean (S.disjUnion D hdisj) f < cohortMean S f ↔
      cohortMean D f < cohortMean S f := by
  have hnS : (0 : K) < (S.card : K) := Nat.cast_pos.mpr hS.card_pos
  have hnD : (0 : K) < (D.card : K) := Nat.cast_pos.mpr hD.card_pos
  rw [cohortMean_disjUnion S D hdisj hS hD f]
  exact weighted_two_stratum_mediant_shift_lt_iff hnS hnD

/-- Companion gap between the pooled two-stratum mean and the dropped stratum mean. -/
theorem two_stratum_mediant_displaced_shift {α : Type*}
    (S D : Finset α) (hdisj : Disjoint S D)
    (hS : S.Nonempty) (hD : D.Nonempty) (f : α → K) :
    cohortMean (S.disjUnion D hdisj) f - cohortMean D f =
      ((S.card : K) / ((S.card : K) + (D.card : K))) *
        (cohortMean S f - cohortMean D f) := by
  have hnS : (0 : K) < (S.card : K) := Nat.cast_pos.mpr hS.card_pos
  have hnD : (0 : K) < (D.card : K) := Nat.cast_pos.mpr hD.card_pos
  have hsum : (S.card : K) + (D.card : K) ≠ 0 := (add_pos hnS hnD).ne'
  rw [cohortMean_disjUnion S D hdisj hS hD f]
  apply mul_right_cancel₀ hsum
  rw [sub_mul, div_mul_cancel₀ _ hsum,
    mul_right_comm ((S.card : K) / ((S.card : K) + (D.card : K))),
    div_mul_cancel₀ _ hsum]
  ring

theorem two_stratum_mediant_displaced_lt_iff {α : Type*}
    (S D : Finset α) (hdisj : Disjoint S D)
    (hS : S.Nonempty) (hD : D.Nonempty) (f : α → K) :
    cohortMean D f < cohortMean (S.disjUnion D hdisj) f ↔
      cohortMean D f < cohortMean S f := by
  have hnS : (0 : K) < (S.card : K) := Nat.cast_pos.mpr hS.card_pos
  have hnD : (0 : K) < (D.card : K) := Nat.cast_pos.mpr hD.card_pos
  have hshare : 0 < (S.card : K) / ((S.card : K) + (D.card : K)) :=
    div_pos hnS (add_pos hnS hnD)
  rw [← sub_pos, two_stratum_mediant_displaced_shift S D hdisj hS hD f,
    mul_pos_iff_of_pos_left hshare, sub_pos]

end SelectionAndMediant

/-! ## Section 3: KL Divergence in Nats, Total Variation, Tilting, and Gibbs Variational Identity -/

noncomputable section RealDivergenceAndTilting

/-- Canonical strict positivity of `Real.log 2`. -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

section RealFiniteLaws

variable {Ω : Type*} [Fintype Ω]

/-- Every real `FiniteLaw` satisfies `InformationAndCoding.IsProbabilityOn Finset.univ`. -/
theorem FiniteLaw.isProbabilityOn (p : FiniteLaw ℝ Ω) :
    DDF.Foundations.InformationAndCoding.IsProbabilityOn Finset.univ p.prob :=
  ⟨fun ω _ => p.nonneg ω, p.sum_one⟩

/-- Bundle a normalized nonnegative mass function on `Finset.univ` as a `FiniteLaw ℝ Ω`. -/
def FiniteLaw.ofIsProbabilityOn {p : Ω → ℝ}
    (hp : DDF.Foundations.InformationAndCoding.IsProbabilityOn Finset.univ p) :
    FiniteLaw ℝ Ω where
  prob := p
  nonneg := fun ω => hp.1 ω (Finset.mem_univ ω)
  sum_one := hp.2

/-! ### KL Divergence in Nats -/

/-- Kullback-Leibler divergence `D_KL(q ‖ p)` in nats on a finite alphabet. -/
def klNats (q p : Ω → ℝ) : ℝ :=
  ∑ ω, q ω * Real.log (q ω / p ω)

/-- Exact unit-conversion bridge between KL divergence in nats and `klDivergence` in bits. -/
theorem klNats_eq_bits_mul_log_two (q p : Ω → ℝ) :
    klNats q p =
      DDF.Foundations.InformationAndCoding.klDivergence Finset.univ q p * Real.log 2 := by
  unfold klNats DDF.Foundations.InformationAndCoding.klDivergence
  exact (div_mul_cancel₀ _ log_two_pos.ne').symm

/-- Log-difference expansion of `klNats` under support inclusion. -/
theorem klNats_eq_sum_log_sub (q p : FiniteLaw ℝ Ω)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    klNats q.prob p.prob =
      ∑ ω, q.prob ω * (Real.log (q.prob ω) - Real.log (p.prob ω)) := by
  unfold klNats
  apply Finset.sum_congr rfl
  intro ω _
  rcases (q.nonneg ω).eq_or_lt with hq0 | hqpos
  · simp [← hq0]
  · rw [Real.log_div hqpos.ne' (hsup ω hqpos).ne']

/-- Exact f-divergence representation of `klNats` via Mathlib's `InformationTheory.klFun`. -/
theorem klNats_eq_sum_klFun (q p : FiniteLaw ℝ Ω) (hpos : ∀ ω, 0 < p.prob ω) :
    klNats q.prob p.prob =
      ∑ ω, p.prob ω * InformationTheory.klFun (q.prob ω / p.prob ω) := by
  calc
    klNats q.prob p.prob
        = ∑ ω, (q.prob ω * Real.log (q.prob ω / p.prob ω) + p.prob ω - q.prob ω) := by
          simp [klNats, Finset.sum_sub_distrib, Finset.sum_add_distrib, q.sum_one, p.sum_one]
    _ = ∑ ω, p.prob ω * InformationTheory.klFun (q.prob ω / p.prob ω) := by
          apply Finset.sum_congr rfl
          intro ω _
          unfold InformationTheory.klFun
          have hp : p.prob ω ≠ 0 := (hpos ω).ne'
          calc
            q.prob ω * Real.log (q.prob ω / p.prob ω) + p.prob ω - q.prob ω
                = p.prob ω * (q.prob ω / p.prob ω) * Real.log (q.prob ω / p.prob ω) +
                    p.prob ω - p.prob ω * (q.prob ω / p.prob ω) := by
                  rw [mul_div_cancel₀ _ hp]
            _ = p.prob ω * (q.prob ω / p.prob ω * Real.log (q.prob ω / p.prob ω) +
                  1 - q.prob ω / p.prob ω) := by
                  ring

/-- Gibbs' inequality in nats under support inclusion (`0 < q ω → 0 < p ω`). -/
theorem klNats_nonneg (q p : FiniteLaw ℝ Ω)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    0 ≤ klNats q.prob p.prob := by
  rw [klNats_eq_bits_mul_log_two]
  exact mul_nonneg
    (DDF.Foundations.InformationAndCoding.klDivergence_nonneg
      q.isProbabilityOn p.isProbabilityOn (fun ω _ h => hsup ω h))
    log_two_pos.le

/-- Gibbs' inequality in nats for a strictly positive reference law. -/
theorem klNats_nonneg_of_pos (q p : FiniteLaw ℝ Ω) (hpos : ∀ ω, 0 < p.prob ω) :
    0 ≤ klNats q.prob p.prob :=
  klNats_nonneg q p (fun ω _ => hpos ω)

/-- Equality characterization in Gibbs' inequality under support inclusion. -/
theorem klNats_eq_zero_iff (q p : FiniteLaw ℝ Ω)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    klNats q.prob p.prob = 0 ↔ q.prob = p.prob := by
  rw [klNats_eq_bits_mul_log_two, mul_eq_zero, or_iff_left log_two_pos.ne',
    DDF.Foundations.InformationAndCoding.klDivergence_eq_zero_iff
      q.isProbabilityOn p.isProbabilityOn (fun ω _ h => hsup ω h)]
  simp only [Finset.mem_univ, true_implies, funext_iff]

/-- Equality characterization in Gibbs' inequality for a strictly positive reference law. -/
theorem klNats_eq_zero_iff_of_pos (q p : FiniteLaw ℝ Ω) (hpos : ∀ ω, 0 < p.prob ω) :
    klNats q.prob p.prob = 0 ↔ q.prob = p.prob :=
  klNats_eq_zero_iff q p (fun ω _ => hpos ω)

theorem klNats_self (p : FiniteLaw ℝ Ω) : klNats p.prob p.prob = 0 :=
  (klNats_eq_zero_iff p p (fun _ h => h)).mpr rfl

/-! ### Total Variation Distance and Overlap -/

/-- Total variation distance `TV(p, q) = (1 / 2) * ∑ ω, |p ω - q ω|`. -/
def tvDist (p q : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ω, |p ω - q ω|

/-- Pointwise overlap `∑ ω, min (p ω) (q ω)` between two mass functions. -/
def overlap (p q : Ω → ℝ) : ℝ :=
  ∑ ω, min (p ω) (q ω)

theorem overlap_nonneg (p q : FiniteLaw ℝ Ω) : 0 ≤ overlap p.prob q.prob :=
  Finset.sum_nonneg fun ω _ => le_min (p.nonneg ω) (q.nonneg ω)

theorem overlap_self (p : FiniteLaw ℝ Ω) : overlap p.prob p.prob = 1 := by
  simp [overlap, p.sum_one]

theorem overlap_symm (p q : Ω → ℝ) : overlap p q = overlap q p := by
  unfold overlap
  apply Finset.sum_congr rfl
  intro ω _
  exact min_comm (p ω) (q ω)

theorem overlap_le_one (p q : FiniteLaw ℝ Ω) : overlap p.prob q.prob ≤ 1 := by
  calc
    overlap p.prob q.prob = ∑ ω, min (p.prob ω) (q.prob ω) := rfl
    _ ≤ ∑ ω, p.prob ω := Finset.sum_le_sum fun ω _ => min_le_left _ _
    _ = 1 := p.sum_one

/-- For two finite probability laws, total variation equals one minus overlap. -/
theorem tvDist_eq_one_sub_overlap (p q : FiniteLaw ℝ Ω) :
    tvDist p.prob q.prob = 1 - overlap p.prob q.prob := by
  have ha : ∀ ω, |p.prob ω - q.prob ω| =
      p.prob ω + q.prob ω - 2 * min (p.prob ω) (q.prob ω) := by
    intro ω
    rcases le_total (p.prob ω) (q.prob ω) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [tvDist, overlap, ha, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, p.sum_one, q.sum_one]
  ring

theorem tvDist_nonneg (p q : Ω → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun ω _ => abs_nonneg _)

theorem tvDist_le_one (p q : FiniteLaw ℝ Ω) : tvDist p.prob q.prob ≤ 1 := by
  rw [tvDist_eq_one_sub_overlap]
  exact sub_le_self 1 (overlap_nonneg p q)

theorem tvDist_symm (p q : Ω → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  exact abs_sub_comm (p ω) (q ω)

theorem tvDist_eq_zero_iff (p q : Ω → ℝ) : tvDist p q = 0 ↔ p = q := by
  unfold tvDist
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf,
    Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => abs_nonneg _)]
  simp only [Finset.mem_univ, true_implies, abs_eq_zero, sub_eq_zero, funext_iff]

theorem tvDist_self (p : Ω → ℝ) : tvDist p p = 0 :=
  (tvDist_eq_zero_iff p p).mpr rfl

/-! ### Exponential Tilting and the Gibbs Variational Identity -/

/-- Partition function `Z(p, S, β) = ∑ ω, p(ω) * exp(β * S(ω))`. -/
def partitionZ (p : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ) : ℝ :=
  ∑ ω, p.prob ω * Real.exp (β * S ω)

theorem partitionZ_pos (p : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ) :
    0 < partitionZ p S β := by
  obtain ⟨ω₀, hω₀⟩ := p.exists_pos
  exact Finset.sum_pos'
    (fun ω _ => mul_nonneg (p.nonneg ω) (Real.exp_pos _).le)
    ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (Real.exp_pos _)⟩

theorem partitionZ_zero (p : FiniteLaw ℝ Ω) (S : Ω → ℝ) :
    partitionZ p S 0 = 1 := by
  simp [partitionZ, p.sum_one]

/-- Exponentially tilted Gibbs law `p_{S, β}(ω) = p(ω) * exp(β * S(ω)) / Z(p, S, β)`. -/
def tiltedLaw (p : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ) : FiniteLaw ℝ Ω where
  prob := fun ω => p.prob ω * Real.exp (β * S ω) / partitionZ p S β
  nonneg := fun ω =>
    div_nonneg (mul_nonneg (p.nonneg ω) (Real.exp_pos _).le) (partitionZ_pos p S β).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (partitionZ_pos p S β).ne'

theorem tiltedLaw_zero (p : FiniteLaw ℝ Ω) (S : Ω → ℝ) :
    tiltedLaw p S 0 = p := by
  ext ω
  simp [tiltedLaw, partitionZ_zero]

theorem tiltedLaw_prob_pos_of_pos (p : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ)
    {ω : Ω} (h : 0 < p.prob ω) :
    0 < (tiltedLaw p S β).prob ω :=
  div_pos (mul_pos h (Real.exp_pos _)) (partitionZ_pos p S β)

/-- Exact Gibbs variational identity: for any law `q` supported on positive-mass atoms of `p`,
the variational free-energy gap `D_KL(q ‖ p) - β * E_q[S] + log Z(p, S, β)` equals the
relative entropy `D_KL(q ‖ tiltedLaw p S β)`. -/
theorem gibbs_variational_identity (p q : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    klNats q.prob p.prob - β * expectation q S + Real.log (partitionZ p S β) =
      klNats q.prob (tiltedLaw p S β).prob := by
  have hZ : 0 < partitionZ p S β := partitionZ_pos p S β
  have hterm : ∀ ω,
      q.prob ω * Real.log (q.prob ω / (tiltedLaw p S β).prob ω) =
        q.prob ω * Real.log (q.prob ω / p.prob ω) - β * (q.prob ω * S ω) +
          q.prob ω * Real.log (partitionZ p S β) := by
    intro ω
    rcases (q.nonneg ω).eq_or_lt with hq0 | hqpos
    · simp [← hq0]
    · have hppos : 0 < p.prob ω := hsup ω hqpos
      have hexp : 0 < Real.exp (β * S ω) := Real.exp_pos (β * S ω)
      have htpos : 0 < (tiltedLaw p S β).prob ω := div_pos (mul_pos hppos hexp) hZ
      have hlog_tilt :
          Real.log ((tiltedLaw p S β).prob ω) =
            Real.log (p.prob ω) + β * S ω - Real.log (partitionZ p S β) := by
        dsimp only [tiltedLaw]
        rw [Real.log_div (mul_pos hppos hexp).ne' hZ.ne',
          Real.log_mul hppos.ne' hexp.ne', Real.log_exp]
      rw [Real.log_div hqpos.ne' htpos.ne', Real.log_div hqpos.ne' hppos.ne', hlog_tilt]
      ring
  symm
  calc
    klNats q.prob (tiltedLaw p S β).prob
        = ∑ ω, (q.prob ω * Real.log (q.prob ω / p.prob ω) - β * (q.prob ω * S ω) +
            q.prob ω * Real.log (partitionZ p S β)) :=
          Finset.sum_congr rfl fun ω _ => hterm ω
    _ = (∑ ω, q.prob ω * Real.log (q.prob ω / p.prob ω)) -
          (∑ ω, β * (q.prob ω * S ω)) +
          (∑ ω, q.prob ω * Real.log (partitionZ p S β)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = klNats q.prob p.prob - β * expectation q S + Real.log (partitionZ p S β) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, q.sum_one, one_mul]
          rfl

/-- Gibbs variational lower bound: the free-energy gap is always nonnegative. -/
theorem gibbs_variational_lower_bound (p q : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    0 ≤ klNats q.prob p.prob - β * expectation q S + Real.log (partitionZ p S β) := by
  rw [gibbs_variational_identity p q S β hsup]
  exact klNats_nonneg q (tiltedLaw p S β)
    (fun ω hq => tiltedLaw_prob_pos_of_pos p S β (hsup ω hq))

/-- Donsker-Varadhan / Gibbs free-energy upper bound on `β * E_q[S] - D_KL(q ‖ p)`. -/
theorem gibbs_free_energy_bound (p q : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    β * expectation q S - klNats q.prob p.prob ≤ Real.log (partitionZ p S β) := by
  linarith [gibbs_variational_lower_bound p q S β hsup]

/-- Unique minimizer characterization: the Gibbs variational gap vanishes if and only if
`q` coincides with the exponentially tilted law `tiltedLaw p S β`. -/
theorem gibbs_variational_eq_zero_iff (p q : FiniteLaw ℝ Ω) (S : Ω → ℝ) (β : ℝ)
    (hsup : ∀ ω, 0 < q.prob ω → 0 < p.prob ω) :
    klNats q.prob p.prob - β * expectation q S + Real.log (partitionZ p S β) = 0 ↔
      q.prob = (tiltedLaw p S β).prob := by
  rw [gibbs_variational_identity p q S β hsup]
  exact klNats_eq_zero_iff q (tiltedLaw p S β)
    (fun ω hq => tiltedLaw_prob_pos_of_pos p S β (hsup ω hq))

/-! ### Finite Exponential Jensen Inequality -/

/-- Finite exponential Jensen inequality: `exp(E_p[X]) ≤ E_p[exp(X)]`. -/
theorem exp_mean_le_mean_exp (p : FiniteLaw ℝ Ω) (X : Ω → ℝ) :
    Real.exp (expectation p X) ≤ expectation p (fun ω => Real.exp (X ω)) := by
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := p.prob) (p := X)
    (fun ω _ => p.nonneg ω) p.sum_one (fun ω _ => Set.mem_univ (X ω))
  simpa only [expectation, smul_eq_mul] using hj

/-- Equality case of finite exponential Jensen: equality holds if and only if `X` is constant
on the support of `p`. -/
theorem exp_mean_eq_mean_exp_iff (p : FiniteLaw ℝ Ω) (X : Ω → ℝ) :
    Real.exp (expectation p X) = expectation p (fun ω => Real.exp (X ω)) ↔
      ∀ ω, p.prob ω ≠ 0 → X ω = expectation p X := by
  have hj := strictConvexOn_exp.map_sum_eq_iff' (t := Finset.univ) (w := p.prob) (p := X)
    (fun ω _ => p.nonneg ω) p.sum_one (fun ω _ => Set.mem_univ (X ω))
  simpa only [expectation, smul_eq_mul, Finset.mem_univ, true_implies] using hj

/-- Exponential fluctuation-identity Jensen corollary: `E_p[exp(-X)] = 1` implies `0 ≤ E_p[X]`. -/
theorem expectation_nonneg_of_mean_exp_neg_eq_one (p : FiniteLaw ℝ Ω) (X : Ω → ℝ)
    (h : expectation p (fun ω => Real.exp (-X ω)) = 1) :
    0 ≤ expectation p X := by
  have hj := exp_mean_le_mean_exp p (fun ω => -X ω)
  rw [h, ← Real.exp_zero, Real.exp_le_exp, expectation_neg] at hj
  exact neg_nonpos.mp hj

/-- Equality case of the exponential fluctuation-identity bound: `E_p[X] = 0` holds if and
only if `X` vanishes on every positive-mass atom of `p`. -/
theorem expectation_eq_zero_iff_of_mean_exp_neg_eq_one (p : FiniteLaw ℝ Ω) (X : Ω → ℝ)
    (h : expectation p (fun ω => Real.exp (-X ω)) = 1) :
    expectation p X = 0 ↔ ∀ ω, p.prob ω ≠ 0 → X ω = 0 := by
  constructor
  · intro h0 ω hω
    have hneg : expectation p (fun x => -X x) = 0 := by
      rw [expectation_neg, h0, neg_zero]
    have heq : Real.exp (expectation p (fun x => -X x)) =
        expectation p (fun x => Real.exp (-X x)) := by
      rw [hneg, Real.exp_zero, h]
    have hval := (exp_mean_eq_mean_exp_iff p (fun x => -X x)).mp heq ω hω
    rw [hneg] at hval
    exact neg_eq_zero.mp hval
  · intro hall
    unfold expectation
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hω : p.prob ω = 0
    · rw [hω, zero_mul]
    · rw [hall ω hω, mul_zero]

end RealFiniteLaws

end RealDivergenceAndTilting

section Selection

variable {Ω : Type*} [Fintype Ω]

/-- Exact entropy gap for arbitrary nonnegative selection weights. Only the comparison law's
positive atoms need positive weight. Exponential selection recovers the Gibbs identity. -/
theorem selection_fenchel_gap (p q : FiniteLaw ℝ Ω) (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 < expectation p w)
    (support : ∀ x, 0 < q.prob x → 0 < p.prob x ∧ 0 < w x) :
    let tilted := afterSelectionLaw p w hw hz
    let gap := klNats q.prob p.prob - expectation q (fun x => Real.log (w x)) +
      Real.log (expectation p w)
    gap = klNats q.prob tilted.prob ∧ 0 ≤ gap ∧ (gap = 0 ↔ q.prob = tilted.prob) := by
  let tilted := afterSelectionLaw p w hw hz
  have ht (x) (hx : 0 < q.prob x) : 0 < tilted.prob x :=
    div_pos (mul_pos (support x hx).1 (support x hx).2) hz
  have id : klNats q.prob p.prob - expectation q (fun x => Real.log (w x)) +
      Real.log (expectation p w) = klNats q.prob tilted.prob := by
    rw [← expectation_const q (Real.log (expectation p w))]
    unfold klNats expectation
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases (q.nonneg x).eq_or_lt with z | pos
    · simp [← z]
    · obtain ⟨px, wx⟩ := support x pos
      rw [Real.log_div pos.ne' (ht x pos).ne', Real.log_div pos.ne' px.ne']
      change _ = _ * (_ - Real.log (p.prob x*w x / expectation p w))
      rw [Real.log_div (mul_pos px wx).ne' hz.ne', Real.log_mul px.ne' wx.ne']
      unfold expectation
      ring
  exact ⟨id, id ▸ klNats_nonneg q tilted ht, id ▸ klNats_eq_zero_iff q tilted ht⟩

/-- A candidate density attains the separable Fenchel dual exactly when every positive-mass
atom attains its supporting line. The scalar multiplier enforces normalization. -/
theorem selection_fenchel_young_identity (μ : FiniteLaw ℝ Ω) (f dual : ℝ → ℝ)
    (young : ∀ x a, x*a ≤ f x + dual a) (d score : Ω → ℝ) (price : ℝ)
    (unitMean : expectation μ d = 1) :
    let slack := fun i => f (d i) + dual (score i - price) - d i * (score i - price)
    let gap := expectation μ (fun i => f (d i)) + price + expectation μ (fun i => dual (score i - price))
      - expectation μ (fun i => d i * score i)
    gap = expectation μ slack ∧ 0 ≤ gap ∧ (gap = 0 ↔ ∀ i, 0 < μ.prob i → slack i = 0) := by
  dsimp only
  have eqn : expectation μ (fun i => f (d i)) + price + expectation μ (fun i => dual (score i - price))
      - expectation μ (fun i => d i * score i) =
      expectation μ (fun i => f (d i) + dual (score i - price) - d i * (score i - price)) := by
    have adj : (fun i => d i * (score i - price)) = fun i => d i * score i - price * d i := by
      funext i; ring
    rw [expectation_sub, expectation_add, adj, expectation_sub, expectation_const_mul, unitMean]
    ring
  rw [eqn]
  have nn i := sub_nonneg.mpr (young (d i) (score i-price))
  refine ⟨rfl, expectation_nonneg μ nn, ?_⟩
  unfold expectation
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (μ.nonneg i) (nn i))]
  constructor
  · exact fun h i hi => (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'
  · intro h i _
    rcases (μ.nonneg i).eq_or_lt with z | pos
    · rw [← z, zero_mul]
    · rw [h i pos, mul_zero]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A shift of size at least ε requires an absolute covariance of at least ε times mean weight. -/
theorem correlation_obstruction (μ : FiniteLaw K Ω) (w Y : Ω → K) (ε : K)
    (hz : 0 < expectation μ w) :
    ε ≤ |weightedExpectation μ w Y - expectation μ Y| ↔
      ε * expectation μ w ≤ |covariance μ w Y| := by
  rw [robertson_price_selection_identity μ w Y hz.ne', abs_div, abs_of_pos hz, le_div_iff₀ hz]

/-- The density ratio is bounded by r₁ and the outcome ranges from m to r₂ m. -/
theorem bounded_selection_rr (μ : FiniteLaw K Ω) (w Y : Ω → K) (r₁ r₂ m : K)
    (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) (hm : 0 < m)
    (hw : ∀ i, 0 ≤ w i) (hz : 0 < expectation μ w)
    (weight : ∀ i, w i ≤ r₁ * expectation μ w) (outcome : ∀ i, m ≤ Y i ∧ Y i ≤ r₂*m) :
    weightedExpectation μ w Y / expectation μ Y ≤ (r₁*r₂)/(r₁+r₂-1) := by
  let q := afterSelectionLaw μ w hw hz
  have upper : weightedExpectation μ w Y ≤ r₂*m := by
    rw [← expectation_afterSelectionLaw μ w Y hw hz, ← expectation_const q (r₂*m)]
    exact expectation_mono q fun i => (outcome i).2
  have lower : m ≤ expectation μ Y := by
    rw [← expectation_const μ m]
    exact expectation_mono μ fun i => (outcome i).1
  have shifted := expectation_mono μ (fun i => mul_le_mul_of_nonneg_right (weight i)
    (sub_nonneg.mpr (outcome i).1))
  change expectation μ (fun i => w i * (Y i-m)) ≤
    expectation μ (fun i => (r₁*expectation μ w) * (Y i-m)) at shifted
  have expand : (fun i => w i*(Y i-m)) = fun i => w i*Y i-m*w i := by funext i; ring
  rw [expand, expectation_sub, expectation_const_mul, expectation_const_mul, expectation_sub,
    expectation_const] at shifted
  have bound : weightedExpectation μ w Y ≤ r₁ * expectation μ Y - (r₁-1)*m := by
    apply (div_le_iff₀ hz).mpr
    nlinarith only [shifted]
  rw [div_le_div_iff₀ (hm.trans_le lower) (by linarith : 0 < r₁+r₂-1)]
  nlinarith only [mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left bound (zero_le_one.trans h₂)]

/-- Two atoms attain the ceiling for every pair of admissible ratios, including either ratio one. -/
theorem bounded_selection_rr_sharp (r₁ r₂ : K) (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) :
    ∃ (μ : FiniteLaw K (Fin 2)) (w Y : Fin 2 → K),
      expectation μ w = 1 ∧ (∀ i, 0 ≤ w i ∧ w i ≤ r₁ * expectation μ w) ∧
      (∀ i, 1 ≤ Y i ∧ Y i ≤ r₂) ∧
      weightedExpectation μ w Y / expectation μ Y = (r₁*r₂)/(r₁+r₂-1) := by
  have pos := zero_lt_one.trans_le h₁
  have inv : r₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  let μ : FiniteLaw K (Fin 2) := {
    prob := fun i => if i = 0 then r₁⁻¹ else 1-r₁⁻¹
    nonneg := fun i => by split <;> first | exact inv_nonneg.mpr pos.le | exact sub_nonneg.mpr inv
    sum_one := by simp [Fin.sum_univ_two] }
  let w (i : Fin 2) := if i = 0 then r₁ else 0
  let Y (i : Fin 2) := if i = 0 then r₂ else 1
  have mean : expectation μ w = 1 := by simp [expectation, μ, w, pos.ne']
  refine ⟨μ, w, Y, mean, fun i => ?_, fun i => ?_, ?_⟩
  · rw [mean, mul_one]
    by_cases hi : i = 0 <;> simp [w, hi, pos.le]
  · by_cases hi : i = 0 <;> simp [Y, hi, h₂]
  · rw [weightedExpectation, mean, div_one]
    simp [expectation, μ, w, Y, Fin.sum_univ_two, pos.ne']
    have hd : r₁+r₂-1 ≠ 0 := ne_of_gt (by linarith)
    have hd' : r₁⁻¹*r₂ + (1-r₁⁻¹) ≠ 0 := by
      have : 0 < r₁⁻¹*r₂ := mul_pos (inv_pos.mpr pos) (zero_lt_one.trans_le h₂)
      linarith
    field_simp
    ring

end Selection

end DDF.Foundations.FiniteProbabilityAndTilting
