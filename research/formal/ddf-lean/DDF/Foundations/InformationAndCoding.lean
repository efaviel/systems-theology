import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Logic.Equiv.Bool

/-!
# Finite information in bits

Weights are real functions restricted to a finite alphabet. Finite KL in bits
requires support inclusion. Extended KL takes value infinity on singular pairs.
Conditional entropy is the marginal-weighted entropy of the posterior laws
at outputs of positive mass. The binary symmetric channel table has a bundled
probability law `bscLaw` for flip rates in the closed unit interval.
-/

namespace DDF.Foundations.InformationAndCoding

open Finset
open scoped BigOperators NNReal ENNReal

noncomputable section

variable {α β γ δ : Type*}

/-- Nonnegative masses with total mass one on the chosen alphabet. -/
def IsProbabilityOn (s : Finset α) (p : α → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ p i) ∧ ∑ i ∈ s, p i = 1

theorem IsProbabilityOn.le_one {s : Finset α} {p : α → ℝ}
    (hp : IsProbabilityOn s p) {i : α} (hi : i ∈ s) : p i ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum hp.1 hi

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Contribution of one atom to Shannon entropy in bits, including at zero mass. -/
def entropyTerm (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2

theorem entropyTerm_eq (x : ℝ) : entropyTerm x = -x * Real.logb 2 x := by
  unfold entropyTerm Real.negMulLog Real.logb
  ring

theorem entropyTerm_mul (x y : ℝ) :
    entropyTerm (x * y) = y * entropyTerm x + x * entropyTerm y := by
  rw [entropyTerm, Real.negMulLog_mul]
  unfold entropyTerm
  ring

/-- Shannon entropy in bits on a finite alphabet. -/
def entropy (s : Finset α) (p : α → ℝ) : ℝ := ∑ i ∈ s, entropyTerm (p i)

theorem entropy_nonneg {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p) :
    0 ≤ entropy s p :=
  Finset.sum_nonneg fun i hi ↦
    div_nonneg (Real.negMulLog_nonneg (hp.1 i hi) (hp.le_one hi)) log_two_pos.le

/-- Uniform mass function evaluated on the alphabet over which it is summed. -/
def uniformMass (s : Finset α) : α → ℝ := fun _ ↦ (s.card : ℝ)⁻¹

theorem uniformMass_isProbabilityOn {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityOn s (uniformMass s) := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  exact ⟨fun _ _ ↦ by dsimp [uniformMass]; positivity, by simp [uniformMass, hc]⟩

theorem entropy_uniform {s : Finset α} (hs : s.Nonempty) :
    entropy s (uniformMass s) = Real.logb 2 s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [entropy, uniformMass, entropyTerm_eq, hc]

theorem entropy_uniform_fin {n : ℕ} (hn : 0 < n) :
    entropy (univ : Finset (Fin n)) (fun _ ↦ (n : ℝ)⁻¹) = Real.logb 2 n := by
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have h := entropy_uniform hs
  change entropy univ (fun _ : Fin n ↦ ((univ : Finset (Fin n)).card : ℝ)⁻¹) = _ at h
  simpa using h

theorem entropy_pointMass [DecidableEq α] (s : Finset α) (a : α) :
    entropy s (fun x ↦ if x = a then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = a <;> simp [h, entropyTerm]

/-- A point mass restricts to a probability law exactly on alphabets containing its atom. -/
theorem pointMass_isProbabilityOn_iff [DecidableEq α] (s : Finset α) (a : α) :
    IsProbabilityOn s (fun x ↦ if x = a then 1 else 0) ↔ a ∈ s := by
  by_cases ha : a ∈ s <;> simp [IsProbabilityOn, ha, ite_nonneg]

/-- Binary entropy in bits, obtained by converting Mathlib's binary entropy in nats. -/
def binaryEntropy (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

theorem binaryEntropy_eq (p : ℝ) :
    binaryEntropy p = entropyTerm p + entropyTerm (1 - p) := by
  rw [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_div]
  rfl

theorem binaryEntropy_le_one (p : ℝ) : binaryEntropy p ≤ 1 := by
  simpa [binaryEntropy, div_le_iff₀ log_two_pos] using Real.binEntropy_le_log_two (p := p)

theorem binaryEntropy_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) : 0 ≤ binaryEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp.1 hp.2) log_two_pos.le

@[simp] theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  simp [binaryEntropy, div_self log_two_pos.ne']

/-- The fair input puts half the mass on each bit. -/
def fairBit : Bool → ℝ := fun _ ↦ 1 / 2

theorem fairBit_isProbabilityOn : IsProbabilityOn univ fairBit := by
  constructor <;> norm_num [fairBit, Fintype.sum_bool]

/-! ## Divergence on a finite alphabet -/

/-- Support inclusion on the summation alphabet. Masses outside it are unrestricted. -/
def SupportIncluded (s : Finset α) (p q : α → ℝ) : Prop :=
  ∀ i ∈ s, 0 < p i → 0 < q i

/-- Raw real KL sum in bits. Totalized division and logarithms can give zero
or a negative value at a support violation. Use `finiteKL` for supported laws. -/
def klDivergence (s : Finset α) (p q : α → ℝ) : ℝ :=
  (∑ i ∈ s, p i * Real.log (p i / q i)) / Real.log 2

private theorem klTerm_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) :
    x - y ≤ x * Real.log (x / y) ∧ (x ≠ y → x - y < x * Real.log (x / y)) := by
  obtain rfl | hx := hx.eq_or_lt
  · simp only [zero_sub, zero_mul]
    exact ⟨by linarith, fun h ↦ by have := lt_of_le_of_ne hy h; linarith⟩
  have hy' := hs hx
  have hscale : x * (y / x - 1) = y - x := by field_simp
  have hlog : Real.log (x / y) = -Real.log (y / x) := by
    rw [Real.log_div hx.ne' hy'.ne', Real.log_div hy'.ne' hx.ne']
    ring
  rw [hlog]
  constructor
  · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy' hx)) hx.le
    linarith
  · intro h
    have hne : y / x ≠ 1 := by simpa [div_eq_one_iff_eq hx.ne'] using Ne.symm h
    have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hy' hx) hne) hx
    linarith

private theorem sum_kl_gap {s : Finset α} {p q : α → ℝ}
    (hp : IsProbabilityOn s p) (hq : IsProbabilityOn s q) :
    ∑ i ∈ s, (p i * Real.log (p i / q i) - (p i - q i)) =
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  simp only [Finset.sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]

/-- Gibbs' inequality, allowing zero atoms of either law under support inclusion. -/
theorem klDivergence_nonneg {s : Finset α} {p q : α → ℝ}
    (hp : IsProbabilityOn s p) (hq : IsProbabilityOn s q)
    (hs : SupportIncluded s p q) : 0 ≤ klDivergence s p q := by
  apply div_nonneg _ log_two_pos.le
  rw [← sum_kl_gap hp hq]
  exact Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr
    (klTerm_bounds (hp.1 i hi) (hq.1 i hi) (hs i hi)).1

/-- Equality in Gibbs' inequality forces equal masses on the whole alphabet. -/
theorem klDivergence_eq_zero_iff {s : Finset α} {p q : α → ℝ}
    (hp : IsProbabilityOn s p) (hq : IsProbabilityOn s q)
    (hs : SupportIncluded s p q) :
    klDivergence s p q = 0 ↔ ∀ i ∈ s, p i = q i := by
  have hgap := fun i hi ↦ klTerm_bounds (hp.1 i hi) (hq.1 i hi) (hs i hi)
  constructor
  · intro h i hi
    have hz := (div_eq_zero_iff.mp h).resolve_right log_two_pos.ne'
    rw [← sum_kl_gap hp hq] at hz
    have heq := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      sub_nonneg.mpr (hgap j hj).1).mp hz i hi
    by_contra hne
    exact (sub_pos.mpr ((hgap i hi).2 hne)).ne' heq
  · intro h
    apply div_eq_zero_iff.mpr ∘ Or.inl
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i hi]
    by_cases hq₀ : q i = 0 <;> simp [hq₀]

theorem klDivergence_eq_crossEntropy_sub_entropy {s : Finset α} {p q : α → ℝ}
    (hp : IsProbabilityOn s p) (hs : SupportIncluded s p q) :
    klDivergence s p q = -(∑ i ∈ s, p i * Real.logb 2 (q i)) - entropy s p := by
  rw [klDivergence, Finset.sum_div, entropy, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases (hp.1 i hi).eq_or_lt with hz | hpos
  · simp [← hz, entropyTerm]
  · rw [Real.log_div hpos.ne' (hs i hi hpos).ne', entropyTerm_eq]
    unfold Real.logb
    ring

/-- Among probability laws on a fixed alphabet, the uniform law attains maximum entropy. -/
theorem uniform_maximizes {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p)
    (hs : s.Nonempty) : entropy s p ≤ entropy s (uniformMass s) := by
  have hu : 0 < (s.card : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hs.card_pos)
  have hsup : SupportIncluded s p (uniformMass s) := fun _ _ _ ↦ hu
  have hkl := klDivergence_nonneg hp (uniformMass_isProbabilityOn hs) hsup
  rw [klDivergence_eq_crossEntropy_sub_entropy hp hsup] at hkl
  simpa [uniformMass, ← Finset.sum_mul, hp.2, entropy_uniform hs, sub_nonneg] using hkl

/-- KL in bits for two normalized laws with finite divergence. -/
def finiteKL {s : Finset α} {p q : α → ℝ} (hp : IsProbabilityOn s p)
    (hq : IsProbabilityOn s q) (hs : SupportIncluded s p q) : ℝ≥0 :=
  ⟨klDivergence s p q, klDivergence_nonneg hp hq hs⟩

@[simp] theorem coe_finiteKL {s : Finset α} {p q : α → ℝ} (hp : IsProbabilityOn s p)
    (hq : IsProbabilityOn s q) (hs : SupportIncluded s p q) :
    (finiteKL hp hq hs : ℝ) = klDivergence s p q := rfl

theorem finiteKL_eq_zero_iff {s : Finset α} {p q : α → ℝ} (hp : IsProbabilityOn s p)
    (hq : IsProbabilityOn s q) (hs : SupportIncluded s p q) :
    finiteKL hp hq hs = 0 ↔ ∀ i ∈ s, p i = q i :=
  (Subtype.ext_iff).trans (klDivergence_eq_zero_iff hp hq hs)

/-- Extended KL in bits, including pairs of laws with incompatible supports. -/
def extendedKL {s : Finset α} {p q : α → ℝ} (hp : IsProbabilityOn s p)
    (hq : IsProbabilityOn s q) : ℝ≥0∞ := by
  classical
  exact if hs : SupportIncluded s p q then ↑(finiteKL hp hq hs) else ⊤

theorem extendedKL_of_supported {s : Finset α} {p q : α → ℝ} (hp : IsProbabilityOn s p)
    (hq : IsProbabilityOn s q) (hs : SupportIncluded s p q) :
    extendedKL hp hq = ↑(finiteKL hp hq hs) := dite_eq_left hs

theorem extendedKL_eq_top_iff {s : Finset α} {p q : α → ℝ} (hp : IsProbabilityOn s p)
    (hq : IsProbabilityOn s q) :
    extendedKL hp hq = ⊤ ↔ ∃ i ∈ s, 0 < p i ∧ q i = 0 := by
  classical
  by_cases hs : SupportIncluded s p q
  · rw [extendedKL_of_supported hp hq hs]
    simpa using fun i hi hpi ↦ (hs i hi hpi).ne'
  · rw [extendedKL, dite_eq_right hs]
    unfold SupportIncluded at hs
    push Not at hs
    obtain ⟨i, hi, hpi, hqi⟩ := hs
    exact iff_of_true rfl ⟨i, hi, hpi, le_antisymm hqi (hq.1 i hi)⟩

/-- Disjoint point masses exhibit the failure of a real KL formula outside
its support hypothesis, since division and the logarithm are total on reals. -/
theorem klDivergence_disjoint_pointMass :
    ∃ p q : Bool → ℝ, IsProbabilityOn univ p ∧ IsProbabilityOn univ q ∧
      p true = 1 ∧ q true = 0 ∧ klDivergence univ p q = 0 := by
  refine ⟨(fun b ↦ if b then 1 else 0), (fun b ↦ if b then 0 else 1), ?_⟩
  norm_num [IsProbabilityOn, klDivergence]

/-- At a fair source and a reference point mass, the raw real sum is negative
while extended KL records the missing reference support. -/
theorem klDivergence_fair_pointMass :
    ∃ q : Bool → ℝ, ∃ hq : IsProbabilityOn univ q,
      q true = 1 ∧ q false = 0 ∧ klDivergence univ fairBit q = -(1 / 2) ∧
      extendedKL fairBit_isProbabilityOn hq = ⊤ := by
  let q (b : Bool) : ℝ := if b = true then 1 else 0
  have hq : IsProbabilityOn univ q := (pointMass_isProbabilityOn_iff _ _).2 (mem_univ _)
  refine ⟨q, hq, rfl, rfl, ?_, (extendedKL_eq_top_iff _ _).2 ⟨false, mem_univ _, by
    norm_num [fairBit], rfl⟩⟩
  simp [klDivergence, fairBit, q, Real.log_inv]
  field_simp [log_two_pos.ne']

/-! ## Joint laws and posterior entropy -/

section Joint

variable [Fintype α] [Fintype β]

/-- Marginal mass on the first coordinate of a joint table. -/
def firstMarginal (j : α × β → ℝ) (x : α) : ℝ := ∑ y, j (x, y)

/-- Marginal mass on the second coordinate of a joint table. -/
def secondMarginal (j : α × β → ℝ) (y : β) : ℝ := ∑ x, j (x, y)

/-- Conditional entropy of the first coordinate given the second, in bits. -/
def conditionalEntropy (j : α × β → ℝ) : ℝ :=
  entropy univ j - entropy univ (secondMarginal j)

/-- Mutual information computed from the joint law and both marginals. -/
def mutualInformation (j : α × β → ℝ) : ℝ :=
  entropy univ (firstMarginal j) - conditionalEntropy j

variable {j : α × β → ℝ}

/-- The independent coupling of two marginals is a normalized law. -/
theorem product_isProbabilityOn {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    IsProbabilityOn univ (fun z : α × β ↦ p z.1 * q z.2) := by
  refine ⟨fun z _ ↦ mul_nonneg (hp.1 _ (mem_univ _)) (hq.1 _ (mem_univ _)), ?_⟩
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hq.2, mul_one, hp.2]

theorem firstMarginal_isProbabilityOn (hj : IsProbabilityOn univ j) :
    IsProbabilityOn univ (firstMarginal j) := by
  refine ⟨fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ hj.1 (x, y) (mem_univ _)), ?_⟩
  simpa [firstMarginal, Fintype.sum_prod_type] using hj.2

theorem secondMarginal_isProbabilityOn (hj : IsProbabilityOn univ j) :
    IsProbabilityOn univ (secondMarginal j) := by
  refine ⟨fun y _ ↦ Finset.sum_nonneg (fun x _ ↦ hj.1 (x, y) (mem_univ _)), ?_⟩
  unfold secondMarginal
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hj.2

omit [Fintype β] in
theorem joint_le_secondMarginal (hn : ∀ z, 0 ≤ j z) (x : α) (y : β) :
    j (x, y) ≤ secondMarginal j y :=
  Finset.single_le_sum (fun i _ ↦ hn (i, y)) (mem_univ x)

omit [Fintype α] in
theorem joint_le_firstMarginal (hn : ∀ z, 0 ≤ j z) (x : α) (y : β) :
    j (x, y) ≤ firstMarginal j x :=
  Finset.single_le_sum (fun i _ ↦ hn (x, i)) (mem_univ y)

theorem supportIncluded_product_marginals (hj : IsProbabilityOn univ j) :
    SupportIncluded univ j (fun z ↦ firstMarginal j z.1 * secondMarginal j z.2) :=
  fun ⟨x, y⟩ _ h ↦ mul_pos
    (h.trans_le (joint_le_firstMarginal (fun z ↦ hj.1 z (mem_univ _)) x y))
    (h.trans_le (joint_le_secondMarginal (fun z ↦ hj.1 z (mem_univ _)) x y))

/-- Mutual information is divergence from the independent coupling in bits. -/
theorem mutualInformation_eq_kl (hj : IsProbabilityOn univ j) :
    mutualInformation j =
      klDivergence univ j (fun z ↦ firstMarginal j z.1 * secondMarginal j z.2) := by
  have splitLog (z : α × β) :
      j z * Real.logb 2 (firstMarginal j z.1 * secondMarginal j z.2) =
        j z * Real.logb 2 (firstMarginal j z.1) + j z * Real.logb 2 (secondMarginal j z.2) := by
    rcases (hj.1 z (mem_univ _)).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hn := fun t ↦ hj.1 t (mem_univ _)
      rw [Real.logb_mul (hpos.trans_le (joint_le_firstMarginal hn z.1 z.2)).ne'
        (hpos.trans_le (joint_le_secondMarginal hn z.1 z.2)).ne', mul_add]
  have first : (∑ z, j z * Real.logb 2 (firstMarginal j z.1)) =
      -entropy univ (firstMarginal j) := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, entropy, entropyTerm_eq, neg_mul,
      Finset.sum_neg_distrib, neg_neg, firstMarginal]
  have second : (∑ z, j z * Real.logb 2 (secondMarginal j z.2)) =
      -entropy univ (secondMarginal j) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, entropy, entropyTerm_eq, neg_mul, Finset.sum_neg_distrib,
      neg_neg, secondMarginal]
  rw [klDivergence_eq_crossEntropy_sub_entropy hj (supportIncluded_product_marginals hj)]
  simp only [splitLog, Finset.sum_add_distrib, first, second, mutualInformation, conditionalEntropy]
  ring

theorem mutualInformation_nonneg (hj : IsProbabilityOn univ j) : 0 ≤ mutualInformation j := by
  rw [mutualInformation_eq_kl hj]
  exact klDivergence_nonneg hj
    (product_isProbabilityOn (firstMarginal_isProbabilityOn hj) (secondMarginal_isProbabilityOn hj))
    (supportIncluded_product_marginals hj)

/-- Zero mutual information characterizes independent coordinates, including null rows or columns. -/
theorem mutualInformation_eq_zero_iff (hj : IsProbabilityOn univ j) :
    mutualInformation j = 0 ↔ ∀ z, j z = firstMarginal j z.1 * secondMarginal j z.2 := by
  rw [mutualInformation_eq_kl hj, klDivergence_eq_zero_iff hj
    (product_isProbabilityOn (firstMarginal_isProbabilityOn hj) (secondMarginal_isProbabilityOn hj))
    (supportIncluded_product_marginals hj)]
  simp

/-- The input mass given an output, with the totalized quotient zero at a null output. -/
def posteriorMass (j : α × β → ℝ) (x : α) (y : β) : ℝ :=
  j (x, y) / secondMarginal j y

theorem posteriorMass_isProbabilityOn (hj : IsProbabilityOn univ j) {y : β}
    (hy : 0 < secondMarginal j y) : IsProbabilityOn univ (fun x ↦ posteriorMass j x y) := by
  refine ⟨fun x _ ↦ div_nonneg (hj.1 (x, y) (mem_univ _)) hy.le, ?_⟩
  simp only [posteriorMass, ← Finset.sum_div]
  exact div_self hy.ne'

/-- Average entropy of the input conditioned on the observed output. -/
def posteriorEntropy (j : α × β → ℝ) : ℝ :=
  ∑ y, secondMarginal j y * entropy univ (fun x ↦ posteriorMass j x y)

/-- Finite chain rule, including output columns of mass zero. -/
theorem posteriorEntropy_eq_conditionalEntropy (hj : IsProbabilityOn univ j) :
    posteriorEntropy j = conditionalEntropy j := by
  have col (y : β) : (∑ x, entropyTerm (j (x, y))) =
      entropyTerm (secondMarginal j y) +
        secondMarginal j y * entropy univ (fun x ↦ posteriorMass j x y) := by
    rcases ((secondMarginal_isProbabilityOn hj).1 y (mem_univ _)).eq_or_lt with hz | hy
    · have zero_col (x : α) : j (x, y) = 0 :=
        le_antisymm ((joint_le_secondMarginal (fun z ↦ hj.1 z (mem_univ _)) x y).trans hz.ge)
          (hj.1 _ (mem_univ _))
      simp [← hz, zero_col, entropyTerm]
    · have hfac (x : α) : secondMarginal j y * posteriorMass j x y = j (x, y) := by
        unfold posteriorMass
        field_simp
      calc
        _ = ∑ x, entropyTerm (secondMarginal j y * posteriorMass j x y) := by simp_rw [hfac]
        _ = _ := by
          simp only [entropyTerm_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, (posteriorMass_isProbabilityOn hj hy).2, one_mul, entropy]
  apply eq_sub_of_add_eq
  simp only [posteriorEntropy, entropy, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun x y ↦ entropyTerm (j (x, y)))]
  simp only [col, Finset.sum_add_distrib, entropy, add_comm]

end Joint

/-! ## Capacity of a finite channel -/

/-- A bundled source represented by Mathlib's standard probability simplex. -/
abbrev Source (α : Type*) := Convexity.StdSimplex ℝ α

def Source.mass (p : Source α) (x : α) : ℝ := p.weights x

theorem Source.isProbabilityOn [Fintype α] (p : Source α) : IsProbabilityOn univ p.mass :=
  ⟨fun x _ ↦ p.weights_nonneg x, p.total_of_fintype⟩

def Source.ofMass [Fintype α] (p : α → ℝ) (hp : IsProbabilityOn univ p) : Source α where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg x := by simpa using hp.1 x (mem_univ _)
  total := by simpa [Finsupp.sum_fintype] using hp.2

@[simp] theorem Source.mass_ofMass [Fintype α] (p : α → ℝ) (hp : IsProbabilityOn univ p) :
    (Source.ofMass p hp).mass = p := by
  funext x
  simp [Source.mass, Source.ofMass]

/-- The joint table for an input weight function and a family of channel rows. -/
def channelJoint (p : α → ℝ) (rows : α → β → ℝ) (z : α × β) : ℝ := p z.1 * rows z.1 z.2

theorem channelJoint_isProbabilityOn [Fintype α] [Fintype β] {p : α → ℝ} {rows : α → β → ℝ}
    (hp : IsProbabilityOn univ p) (hr : ∀ x, IsProbabilityOn univ (rows x)) :
    IsProbabilityOn univ (channelJoint p rows) := by
  refine ⟨fun z _ ↦ mul_nonneg (hp.1 _ (mem_univ _)) ((hr z.1).1 _ (mem_univ _)), ?_⟩
  simp only [Fintype.sum_prod_type, channelJoint, ← Finset.mul_sum, fun x ↦ (hr x).2, mul_one, hp.2]

/-- A finite channel's single-use mutual information attains its maximum on the input simplex. -/
theorem finite_channel_attains_maximum [Fintype α] [Nonempty α] [Fintype β] (rows : α → Source β) :
    ∃ best : Source α, ∀ p : Source α,
      mutualInformation (channelJoint p.mass (fun x ↦ (rows x).mass)) ≤
      mutualInformation (channelJoint best.mass (fun x ↦ (rows x).mass)) := by
  let score (p : Source α) := mutualInformation (channelJoint p.mass (fun x ↦ (rows x).mass))
  have hterm : Continuous entropyTerm := Real.continuous_negMulLog.div_const _
  have hc : Continuous score := by
    unfold score mutualInformation conditionalEntropy entropy firstMarginal secondMarginal
      channelJoint Source.mass
    fun_prop
  obtain ⟨best, _, hbest⟩ := isCompact_univ.exists_isMaxOn
    ⟨Convexity.StdSimplex.single (Classical.arbitrary α), Set.mem_univ _⟩ hc.continuousOn
  exact ⟨best, fun p ↦ isMaxOn_iff.mp hbest p (Set.mem_univ _)⟩

/-! ## Relabeling finite alphabets -/

theorem entropy_map (e : α ≃ β) (s : Finset α) (p : α → ℝ) :
    entropy (s.map e.toEmbedding) (p ∘ e.symm) = entropy s p := by
  simp [entropy]

theorem IsProbabilityOn.map {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p)
    (e : α ≃ β) : IsProbabilityOn (s.map e.toEmbedding) (p ∘ e.symm) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    simpa using hp.1 x hx
  · simpa using hp.2

theorem entropy_relabel [Fintype α] [Fintype β] (e : α ≃ β) (p : α → ℝ) :
    entropy univ (p ∘ e.symm) = entropy univ p :=
  e.symm.sum_comp (fun x ↦ entropyTerm (p x))

/-- Push a joint law forward by separate bijections of the two alphabets. -/
def relabelJoint (e : α ≃ γ) (f : β ≃ δ) (j : α × β → ℝ) : γ × δ → ℝ :=
  j ∘ (e.prodCongr f).symm

section Relabel

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (e : α ≃ γ) (f : β ≃ δ) (j : α × β → ℝ)

omit [Fintype α] [Fintype γ] in
theorem firstMarginal_relabel :
    firstMarginal (relabelJoint e f j) = firstMarginal j ∘ e.symm := by
  ext x
  exact f.symm.sum_comp (fun y ↦ j (e.symm x, y))

omit [Fintype β] [Fintype δ] in
theorem secondMarginal_relabel :
    secondMarginal (relabelJoint e f j) = secondMarginal j ∘ f.symm := by
  ext y
  exact e.symm.sum_comp (fun x ↦ j (x, f.symm y))

/-- In particular, either alphabet can be permuted while the other is fixed. -/
theorem mutualInformation_relabel :
    mutualInformation (relabelJoint e f j) = mutualInformation j := by
  unfold mutualInformation conditionalEntropy
  rw [firstMarginal_relabel, secondMarginal_relabel]
  simp only [relabelJoint, entropy_relabel]

end Relabel

theorem mutualInformation_swap [Fintype α] [Fintype β] (j : α × β → ℝ) :
    mutualInformation (j ∘ Prod.swap) = mutualInformation j := by
  have hj : entropy univ (j ∘ Prod.swap) = entropy univ j :=
    entropy_relabel (Equiv.prodComm α β) j
  unfold mutualInformation conditionalEntropy
  rw [hj]
  change entropy univ (secondMarginal j) - (entropy univ j - entropy univ (firstMarginal j)) = _
  ring

/-! ## The binary symmetric channel -/

theorem entropy_bool_eq {p : Bool → ℝ} (h : ∑ x, p x = 1) :
    entropy univ p = binaryEntropy (p true) := by
  rw [Fintype.sum_bool] at h
  rw [entropy, Fintype.sum_bool, binaryEntropy_eq, show 1 - p true = p false by linarith]

/-- The transition weight from a sent bit to a received bit at a given flip rate. -/
def bscRow (ε : ℝ) (x y : Bool) : ℝ := if x = y then 1 - ε else ε

theorem bscRow_isProbabilityOn {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) (x : Bool) :
    IsProbabilityOn univ (bscRow ε x) := by
  refine ⟨fun y _ ↦ ite_nonneg (sub_nonneg.mpr hε.2) hε.1, ?_⟩
  cases x <;> simp [bscRow]

/-- Joint weight table for the binary symmetric channel. -/
def bscJoint (p : Bool → ℝ) (ε : ℝ) (xy : Bool × Bool) : ℝ :=
  channelJoint p (bscRow ε) xy

theorem firstMarginal_bscJoint (p : Bool → ℝ) (ε : ℝ) :
    firstMarginal (bscJoint p ε) = p := by
  funext x
  cases x <;> simp [firstMarginal, bscJoint, channelJoint, bscRow] <;> ring

theorem bscJoint_isProbabilityOn {p : Bool → ℝ} (hp : IsProbabilityOn univ p)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) : IsProbabilityOn univ (bscJoint p ε) :=
  channelJoint_isProbabilityOn hp (bscRow_isProbabilityOn hε)

/-- Joint probability law of the sent and received bits for an admissible flip rate. -/
def bscLaw (p : Source Bool) (ε : Set.Icc (0 : ℝ) 1) : Source (Bool × Bool) :=
  Source.ofMass (bscJoint p.mass ε) (bscJoint_isProbabilityOn p.isProbabilityOn ε.property)

@[simp] theorem bscLaw_mass (p : Source Bool) (ε : Set.Icc (0 : ℝ) 1) :
    (bscLaw p ε).mass = bscJoint p.mass ε := Source.mass_ofMass _ _

/-- For any input law, normalization and nonnegativity of the joint table
characterize exactly the admissible flip rates. -/
theorem bscJoint_isProbabilityOn_iff {p : Bool → ℝ} (hp : IsProbabilityOn univ p) (ε : ℝ) :
    IsProbabilityOn univ (bscJoint p ε) ↔ ε ∈ Set.Icc 0 1 := by
  refine ⟨fun hj ↦ ?_, bscJoint_isProbabilityOn hp⟩
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra! h
    have hsum := hp.2
    rw [Fintype.sum_bool] at hsum
    linarith [h true, h false]
  have same : 0 ≤ p x * (1 - ε) := by
    simpa [bscJoint, channelJoint, bscRow] using hj.1 (x, x) (mem_univ _)
  have flip : 0 ≤ p x * ε := by
    have h := hj.1 (x, !x) (mem_univ _)
    cases x <;> simpa [bscJoint, channelJoint, bscRow] using h
  exact ⟨nonneg_of_mul_nonneg_right flip hx, sub_nonneg.mp (nonneg_of_mul_nonneg_right same hx)⟩

/-- Algebraic entropy identity for the joint table of a normalized input. -/
theorem entropy_bscJoint {p : Bool → ℝ} (hp : IsProbabilityOn univ p) (ε : ℝ) :
    entropy univ (bscJoint p ε) = entropy univ p + binaryEntropy ε := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, (entropyTerm (p x) + p x * binaryEntropy ε) := by
      apply Finset.sum_congr rfl
      intro x _
      cases x <;> simp [bscJoint, channelJoint, bscRow, entropyTerm_mul, binaryEntropy_eq] <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]

theorem mutualInformation_bscJoint {p : Bool → ℝ} (hp : IsProbabilityOn univ p) (ε : ℝ) :
    mutualInformation (bscJoint p ε) = entropy univ (secondMarginal (bscJoint p ε)) -
      binaryEntropy ε := by
  rw [mutualInformation, conditionalEntropy, firstMarginal_bscJoint, entropy_bscJoint hp]
  ring

@[simp] theorem entropy_fairBit : entropy univ fairBit = 1 := by
  rw [entropy_bool_eq fairBit_isProbabilityOn.2]
  exact binaryEntropy_half

theorem secondMarginal_fair_bscJoint (ε : ℝ) :
    secondMarginal (bscJoint fairBit ε) = fairBit := by
  funext y
  cases y <;> simp [secondMarginal, bscJoint, channelJoint, bscRow, fairBit] <;> ring

/-- Algebraic fair-input posterior formula. A channel law also requires a valid flip rate. -/
theorem posterior_fair_bscJoint (ε : ℝ) (x y : Bool) :
    bscJoint fairBit ε (x, y) / secondMarginal (bscJoint fairBit ε) y =
      if x = y then 1 - ε else ε := by
  rw [secondMarginal_fair_bscJoint]
  unfold bscJoint channelJoint bscRow fairBit
  ring

/-- For fair input, conditioning on either received bit gives the corresponding
binary symmetric row, as a normalized law even at the endpoint rates. -/
theorem posteriorLaw_fair_bscJoint {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) (y : Bool) :
    IsProbabilityOn univ (fun x ↦ posteriorMass (bscJoint fairBit ε) x y) ∧
      ∀ x, posteriorMass (bscJoint fairBit ε) x y = bscRow ε y x := by
  have hy : 0 < secondMarginal (bscJoint fairBit ε) y := by
    rw [secondMarginal_fair_bscJoint]
    norm_num [fairBit]
  refine ⟨posteriorMass_isProbabilityOn (bscJoint_isProbabilityOn fairBit_isProbabilityOn hε) hy, ?_⟩
  intro x
  simp only [posteriorMass, posterior_fair_bscJoint, bscRow, eq_comm]

/-- Entropy of the explicit posterior for each received bit, in bits. -/
theorem posteriorEntropy_fair_bscJoint {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) (y : Bool) :
    entropy univ (fun x ↦ posteriorMass (bscJoint fairBit ε) x y) = binaryEntropy ε := by
  obtain ⟨hp, hrow⟩ := posteriorLaw_fair_bscJoint hε y
  rw [entropy_bool_eq hp.2, hrow]
  cases y <;> simp [bscRow, binaryEntropy]

/-- Algebraic identity for the fair table. At valid rates it gives the reverse
conditional entropy of the channel. -/
theorem conditionalEntropy_fair_bscJoint (ε : ℝ) :
    conditionalEntropy (bscJoint fairBit ε) = binaryEntropy ε := by
  rw [conditionalEntropy, entropy_bscJoint fairBit_isProbabilityOn,
    secondMarginal_fair_bscJoint, entropy_fairBit]
  ring

theorem mutualInformation_fair_bscJoint (ε : ℝ) :
    mutualInformation (bscJoint fairBit ε) = 1 - binaryEntropy ε := by
  rw [mutualInformation_bscJoint fairBit_isProbabilityOn, secondMarginal_fair_bscJoint,
    entropy_fairBit]

theorem conditionalEntropy_fair_bscJoint_mem_unitInterval {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    conditionalEntropy (bscJoint fairBit ε) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [conditionalEntropy_fair_bscJoint]
  exact ⟨binaryEntropy_nonneg hε, binaryEntropy_le_one _⟩

theorem mutualInformation_fair_bscJoint_mem_unitInterval {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    mutualInformation (bscJoint fairBit ε) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mutualInformation_fair_bscJoint]
  exact ⟨sub_nonneg.mpr (binaryEntropy_le_one _), sub_le_self _ (binaryEntropy_nonneg hε)⟩

/-- The single-use mutual information maximum over all Boolean input laws.
Fair input attains the maximum, including at the boundary noise rates. -/
theorem bsc_capacity {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    IsGreatest {r : ℝ | ∃ p, IsProbabilityOn univ p ∧ mutualInformation (bscJoint p ε) = r}
      (1 - binaryEntropy ε) := by
  refine ⟨⟨fairBit, fairBit_isProbabilityOn, mutualInformation_fair_bscJoint ε⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hsum := (secondMarginal_isProbabilityOn (bscJoint_isProbabilityOn hp hε)).2
  rw [mutualInformation_bscJoint hp, entropy_bool_eq hsum]
  exact sub_le_sub_right (binaryEntropy_le_one _) _

theorem mutualInformation_bscJoint_bounds {p : Bool → ℝ} (hp : IsProbabilityOn univ p)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    mutualInformation (bscJoint p ε) ∈ Set.Icc 0 (1 - binaryEntropy ε) :=
  ⟨mutualInformation_nonneg (bscJoint_isProbabilityOn hp hε), (bsc_capacity hε).2 ⟨p, hp, rfl⟩⟩

/-! ## The quarter-flip example -/

theorem binaryEntropy_quarter_mul_log_two :
    binaryEntropy (1 / 4) * Real.log 2 = 2 * Real.log 2 - (3 / 4) * Real.log 3 := by
  rw [binaryEntropy, div_mul_cancel₀ _ log_two_pos.ne', Real.binEntropy,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.log_inv, Real.log_inv,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]]
  ring

/-- A rational enclosure of the quarter-flip entropy in bits. -/
theorem binaryEntropy_quarter_bounds_sharp :
    0.8112775 < binaryEntropy (1 / 4) ∧ binaryEntropy (1 / 4) < 0.8112782 := by
  constructor
  · apply lt_of_mul_lt_mul_right (a := Real.log 2) _ log_two_pos.le
    rw [binaryEntropy_quarter_mul_log_two]
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · apply lt_of_mul_lt_mul_right (a := Real.log 2) _ log_two_pos.le
    rw [binaryEntropy_quarter_mul_log_two]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

theorem binaryEntropy_quarter_bounds :
    0.81127 < binaryEntropy (1 / 4) ∧ binaryEntropy (1 / 4) < 0.81128 := by
  obtain ⟨hl, hu⟩ := binaryEntropy_quarter_bounds_sharp
  constructor <;> linarith

theorem quarter_flip_information_bounds_sharp :
    0.1887218 < mutualInformation (bscJoint fairBit (1 / 4)) ∧
      mutualInformation (bscJoint fairBit (1 / 4)) < 0.1887225 := by
  rw [mutualInformation_fair_bscJoint]
  obtain ⟨hl, hu⟩ := binaryEntropy_quarter_bounds_sharp
  constructor <;> linarith

theorem quarter_flip_bounds :
    (0.811 < binaryEntropy (1 / 4) ∧ binaryEntropy (1 / 4) < 0.812) ∧
    (0.188 < 1 - binaryEntropy (1 / 4) ∧ 1 - binaryEntropy (1 / 4) < 0.189) := by
  obtain ⟨hl, hu⟩ := binaryEntropy_quarter_bounds
  constructor <;> constructor <;> linarith

/-! ## Truth under a fixed interpretation -/

/-- Mass of reports which, under a supplied interpretation, match the world state. -/
def agreementMass [Fintype α] [Fintype β] [DecidableEq α]
    (interpret : β → α) (j : α × β → ℝ) : ℝ :=
  ∑ xy, if interpret xy.2 = xy.1 then j xy else 0

theorem agreementMass_fair_bscJoint (ε : ℝ) :
    agreementMass id (bscJoint fairBit ε) = 1 - ε := by
  simp [agreementMass, Fintype.sum_prod_type, bscJoint, channelJoint, bscRow, fairBit]

theorem agreementMass_fair_bscJoint_mem_unitInterval {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    agreementMass id (bscJoint fairBit ε) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [agreementMass_fair_bscJoint]
  exact ⟨sub_nonneg.mpr hε.2, sub_le_self _ hε.1⟩

/-- Probability mass for which the first coordinate belongs to the set
interpreted by the second coordinate. -/
def satisfactionMass [Fintype α] [Fintype β] (A : β → Set α) (j : α × β → ℝ) : ℝ := by
  classical
  exact ∑ z, if z.1 ∈ A z.2 then j z else 0

theorem satisfactionMass_relabel [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (e : α ≃ γ) (f : β ≃ δ) (A : β → Set α) (j : α × β → ℝ) :
    satisfactionMass (fun t ↦ {w | e.symm w ∈ A (f.symm t)}) (relabelJoint e f j) =
      satisfactionMass A j := by
  classical
  exact (e.prodCongr f).symm.sum_comp (fun z ↦ if z.1 ∈ A z.2 then j z else 0)

theorem agreementMass_eq_satisfactionMass [Fintype α] [Fintype β] [DecidableEq α]
    (d : β → α) (j : α × β → ℝ) :
    agreementMass d j = satisfactionMass (fun t ↦ {d t}) j := by
  classical
  simp [agreementMass, satisfactionMass, eq_comm]

theorem agreementMass_relabel [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq γ] (e : α ≃ γ) (f : β ≃ δ) (d : β → α)
    (j : α × β → ℝ) :
    agreementMass (e ∘ d ∘ f.symm) (relabelJoint e f j) = agreementMass d j := by
  rw [agreementMass_eq_satisfactionMass, agreementMass_eq_satisfactionMass,
    ← satisfactionMass_relabel e f]
  apply congrArg (fun A ↦ satisfactionMass A (relabelJoint e f j))
  ext t w
  simp [Equiv.symm_apply_eq]

theorem relabel_output_not_fair_bscJoint (ε : ℝ) :
    relabelJoint (Equiv.refl Bool) Equiv.boolNot (bscJoint fairBit ε) =
      bscJoint fairBit (1 - ε) := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [relabelJoint, bscJoint, channelJoint, bscRow, fairBit]

/-- A target factors through the observed range exactly when it is constant on each fiber. -/
theorem readout_exists_iff (observe : α → β) (target : α → γ) :
    (∃ readout : Set.range observe → γ, ∀ x, readout ⟨observe x, x, rfl⟩ = target x) ↔
      ∀ x y, observe x = observe y → target x = target y := by
  constructor
  · rintro ⟨readout, h⟩ x y hxy
    rw [← h x, ← h y]
    exact congrArg readout (Subtype.ext hxy)
  · intro h
    refine ⟨fun z ↦ target (Classical.choose z.property), fun x ↦ ?_⟩
    exact h _ _ (Classical.choose_spec (show observe x ∈ Set.range observe from ⟨x, rfl⟩))

theorem no_readout_of_collision {observe : α → β} {target : α → γ} {x y : α}
    (hobs : observe x = observe y) (hdiff : target x ≠ target y) :
    ¬ ∃ readout : β → γ, ∀ w, readout (observe w) = target w := by
  rintro ⟨readout, h⟩
  exact hdiff ((h x).symm.trans ((congrArg readout hobs).trans (h y)))

/-- The two normalized fair copy and inversion laws have the same one-bit statistics. -/
theorem fair_bscJoint_agreement_collision :
    ∃ j k : Bool × Bool → ℝ, IsProbabilityOn univ j ∧ IsProbabilityOn univ k ∧
      (entropy univ (secondMarginal j), mutualInformation j) = (1, 1) ∧
      (entropy univ (secondMarginal k), mutualInformation k) = (1, 1) ∧
      agreementMass id j = 1 ∧ agreementMass id k = 0 := by
  refine ⟨bscJoint fairBit 0, bscJoint fairBit 1,
    bscJoint_isProbabilityOn fairBit_isProbabilityOn (by constructor <;> norm_num),
    bscJoint_isProbabilityOn fairBit_isProbabilityOn (by constructor <;> norm_num), ?_⟩
  simp only [secondMarginal_fair_bscJoint, entropy_fairBit, mutualInformation_fair_bscJoint,
    agreementMass_fair_bscJoint]
  norm_num [binaryEntropy]

/-- A fair truthful reporter and its negation have the same output entropy
and mutual information, but opposite agreement rates under the identity reading. -/
theorem no_agreementMass_from_information :
    ¬ ∃ readRate : ℝ → ℝ → ℝ, ∀ j : Bool × Bool → ℝ, IsProbabilityOn univ j →
      readRate (entropy univ (secondMarginal j)) (mutualInformation j) = agreementMass id j := by
  let Law := {j : Bool × Bool → ℝ // IsProbabilityOn univ j}
  let observe (p : Law) := (entropy univ (secondMarginal p.val), mutualInformation p.val)
  let target (p : Law) := agreementMass id p.val
  obtain ⟨j, k, hj, hk, hjstats, hkstats, hjrate, hkrate⟩ := fair_bscJoint_agreement_collision
  have hobs : observe ⟨j, hj⟩ = observe ⟨k, hk⟩ := hjstats.trans hkstats.symm
  have hdiff : target ⟨j, hj⟩ ≠ target ⟨k, hk⟩ := by
    change agreementMass id j ≠ agreementMass id k
    simp [hjrate, hkrate]
  rintro ⟨readRate, h⟩
  exact no_readout_of_collision hobs hdiff ⟨Function.uncurry readRate, fun p ↦ h p.val p.property⟩

/-! ## Quadratic scoring for binary forecasts -/

/-- Squared error for a forecast of the probability of the outcome `true`. -/
def brierOutcomeLoss (q : ℝ) (outcome : Bool) : ℝ :=
  if outcome then (1 - q) ^ 2 else q ^ 2

/-- Expected binary squared error when the success probability is `p` and the forecast is `q`. -/
def brierLoss (p q : ℝ) : ℝ := p * (1 - q) ^ 2 + (1 - p) * q ^ 2

theorem expected_brierOutcomeLoss {p : Bool → ℝ} (hp : IsProbabilityOn univ p) (q : ℝ) :
    (∑ y, p y * brierOutcomeLoss q y) = brierLoss (p true) q := by
  have hsum := hp.2
  rw [Fintype.sum_bool] at hsum
  simp [brierOutcomeLoss, brierLoss, show 1 - p true = p false by linarith]

theorem brier_excess (p q : ℝ) : brierLoss p q - brierLoss p p = (q - p) ^ 2 := by
  unfold brierLoss
  ring

/-- Any forecast different from the true probability has strictly greater expected loss. -/
theorem brier_strictlyProper {p : Bool → ℝ} (hp : IsProbabilityOn univ p)
    {q : ℝ} (hne : q ≠ p true) :
    (∑ y, p y * brierOutcomeLoss (p true) y) < ∑ y, p y * brierOutcomeLoss q y := by
  rw [expected_brierOutcomeLoss hp, expected_brierOutcomeLoss hp, ← sub_pos, brier_excess]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

end

end DDF.Foundations.InformationAndCoding
