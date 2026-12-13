import Mathlib
import DDF.Foundations.ProbabilityAndBayesianInference

/-!
# Finite population genetics

At a diploid locus, independent draws from one gamete pool give the three
unordered genotype frequencies. Counting copies of each allele recovers the
gamete frequencies and makes a second round of random mating a fixed point.

For a finite set of parental types, reproductive output reweights their
frequencies. The Price equation compares a parental trait with the mean trait
among the descendants of each parental type. Taking fitness itself as a
faithfully transmitted trait gives the discrete selection identity.
-/

namespace DDF.Biology.EvolutionaryPopulationGenetics

noncomputable section

/-! ## Random mating at a two-allele locus -/

/-- Frequencies of AA homozygotes, AB heterozygotes, and BB homozygotes. -/
structure Genotypes where
  homA : ℝ
  hetero : ℝ
  homB : ℝ

namespace Genotypes

/-- The three genotype classes form a probability distribution. -/
def Valid (g : Genotypes) : Prop :=
  0 ≤ g.homA ∧ 0 ≤ g.hetero ∧ 0 ≤ g.homB ∧ g.homA + g.hetero + g.homB = 1

/-- Each heterozygote contributes one copy of A among its two alleles. -/
def alleleA (g : Genotypes) : ℝ := g.homA + g.hetero / 2

/-- Each heterozygote also contributes one copy of B. -/
def alleleB (g : Genotypes) : ℝ := g.homB + g.hetero / 2

/-- Independent union of two gametes. Either parental order gives a heterozygote. -/
def randomMating (p q : ℝ) : Genotypes := ⟨p ^ 2, 2 * p * q, q ^ 2⟩

/-- Hardy-Weinberg normalization for complementary allele frequencies. -/
theorem hardy_weinberg {p q : ℝ} (h : p + q = 1) :
    p ^ 2 + 2 * p * q + q ^ 2 = 1 := by
  calc
    _ = (p + q) ^ 2 := by ring
    _ = 1 := by rw [h, one_pow]

theorem randomMating_valid {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    (randomMating p q).Valid :=
  ⟨sq_nonneg p, mul_nonneg (mul_nonneg (by norm_num) hp) hq, sq_nonneg q, hardy_weinberg h⟩

/-- Counting allele copies after independent mating recovers both input frequencies. -/
theorem randomMating_alleles {p q : ℝ} (h : p + q = 1) :
    (randomMating p q).alleleA = p ∧ (randomMating p q).alleleB = q := by
  constructor
  · calc
      _ = p * (p + q) := by unfold randomMating alleleA; ring
      _ = p := by rw [h, mul_one]
  · calc
      _ = q * (p + q) := by unfold randomMating alleleB; ring
      _ = q := by rw [h, mul_one]

/-- Gamete frequencies obtained by Mendelian segregation sum to one. -/
theorem allele_sum {g : Genotypes} (hg : g.Valid) : g.alleleA + g.alleleB = 1 := by
  unfold alleleA alleleB
  linarith [hg.2.2.2]

/-- One deterministic generation of segregation and random mating. -/
def offspring (g : Genotypes) : Genotypes := randomMating g.alleleA g.alleleB

/-- Random mating from any initial genotype distribution preserves both alleles. -/
theorem offspring_preserves_alleles {g : Genotypes} (hg : g.Valid) :
    g.offspring.alleleA = g.alleleA ∧ g.offspring.alleleB = g.alleleB :=
  randomMating_alleles (allele_sum hg)

theorem offspring_valid {g : Genotypes} (hg : g.Valid) : g.offspring.Valid := by
  apply randomMating_valid _ _ (allele_sum hg)
  · exact add_nonneg hg.1 (div_nonneg hg.2.1 (by norm_num))
  · exact add_nonneg hg.2.2.1 (div_nonneg hg.2.1 (by norm_num))

/-- The genotype distribution reaches equilibrium after a single generation. -/
theorem offspring_idempotent {g : Genotypes} (hg : g.Valid) :
    g.offspring.offspring = g.offspring := by
  obtain ⟨hA, hB⟩ := offspring_preserves_alleles hg
  exact congrArg₂ randomMating hA hB

/-- The observable equilibrium criterion is the squared heterozygote frequency
being four times the product of the homozygote frequencies. -/
theorem offspring_eq_self_iff {g : Genotypes} (hg : g.Valid) :
    g.offspring = g ↔ g.hetero ^ 2 = 4 * g.homA * g.homB := by
  constructor
  · intro fixed
    rw [← fixed]
    unfold offspring randomMating
    ring
  · intro hd
    have ht := hg.2.2.2
    obtain ⟨a, t, b⟩ := g
    change a + t + b = 1 at ht
    change t ^ 2 = 4 * a * b at hd
    change Genotypes.mk ((a + t / 2) ^ 2) (2 * (a + t / 2) * (b + t / 2))
      ((b + t / 2) ^ 2) = ⟨a, t, b⟩
    congr 1
    · linear_combination a * ht + hd / 4
    · linear_combination t * ht - hd / 2
    · linear_combination b * ht + hd / 4

/-- An all-heterozygote population keeps its alleles while its heterozygosity halves. -/
theorem heterozygote_counterexample :
    ∃ g : Genotypes, g.Valid ∧ g.hetero = 1 ∧ g.offspring.hetero = 1 / 2 ∧
      g.offspring.alleleA = g.alleleA ∧ g.offspring.alleleB = g.alleleB := by
  refine ⟨⟨0, 1, 0⟩, ?_, rfl, ?_, ?_⟩
  · norm_num [Valid]
  · norm_num [offspring, randomMating, alleleA, alleleB]
  · exact offspring_preserves_alleles (by norm_num [Valid])

end Genotypes

/-! ## Frequencies and centered moments -/

/-- A population on finitely many possible types. Absent types have frequency zero. -/
structure Population (ι : Type*) [Fintype ι] where
  freq : ι → ℝ
  nonneg : ∀ i, 0 ≤ freq i
  total : ∑ i, freq i = 1

namespace Population

variable {ι : Type*} [Fintype ι] (P : Population ι)

/-- Frequency-weighted mean of a real trait. -/
def mean (z : ι → ℝ) : ℝ := ∑ i, P.freq i * z i

/-- Center both variables at their parental means. -/
def covariance (x y : ι → ℝ) : ℝ :=
  P.mean fun i ↦ (x i - P.mean x) * (y i - P.mean y)

/-- Mean squared deviation from the parental mean. -/
def variance (z : ι → ℝ) : ℝ := P.mean fun i ↦ (z i - P.mean z) ^ 2

theorem mean_const (c : ℝ) : P.mean (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, P.total, one_mul]

theorem mean_sub (x y : ι → ℝ) :
    P.mean (fun i ↦ x i - y i) = P.mean x - P.mean y := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const (x : ι → ℝ) (c : ℝ) :
    P.mean (fun i ↦ x i * c) = P.mean x * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

/-- Normalization makes the mean positive whenever every type has positive fitness. -/
theorem mean_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) : 0 < P.mean w := by
  have occupied : ∃ i, 0 < P.freq i := by
    by_contra! h
    have hz (i : ι) : P.freq i = 0 := le_antisymm (h i) (P.nonneg i)
    simpa [hz] using P.total
  obtain ⟨i, hi⟩ := occupied
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (P.nonneg j) (hw j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hw i)⟩

/-- Expanding the centered product gives the mixed moment minus the product of means. -/
theorem covariance_eq_mixed_moment (x y : ι → ℝ) :
    P.covariance x y = P.mean (fun i ↦ x i * y i) - P.mean x * P.mean y := by
  calc
    _ = P.mean (fun i ↦ (x i * y i - x i * P.mean y) -
          (y i * P.mean x - P.mean x * P.mean y)) := by
      unfold covariance
      apply congrArg (fun f ↦ P.mean f)
      funext i
      ring
    _ = _ := by
      rw [P.mean_sub, P.mean_sub, P.mean_sub, P.mean_mul_const, P.mean_mul_const, P.mean_const]
      ring

/-- The second raw moment differs from the variance by the square of the mean. -/
theorem variance_eq_second_moment (z : ι → ℝ) :
    P.variance z = P.mean (fun i ↦ z i ^ 2) - P.mean z ^ 2 := by
  simpa only [covariance, variance, pow_two] using P.covariance_eq_mixed_moment z z

theorem variance_nonneg (z : ι → ℝ) : 0 ≤ P.variance z :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.nonneg i) (sq_nonneg _)

/-- Only occupied types constrain the equality case of the variance bound. -/
theorem variance_eq_zero_iff (z : ι → ℝ) :
    P.variance z = 0 ↔ ∀ i, 0 < P.freq i → z i = P.mean z := by
  have hn (i : ι) : 0 ≤ P.freq i * (z i - P.mean z) ^ 2 :=
    mul_nonneg (P.nonneg i) (sq_nonneg _)
  constructor
  · intro h i hi
    have terms := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun j _ ↦ hn j)).1 h
    have hs := (mul_eq_zero.mp (terms i (Finset.mem_univ i))).resolve_left hi.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rcases (P.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    · simp [h i hi]

/-! ## Selection and transmission -/

variable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < P.mean w)

/-- The fraction of descendants attributable to a parental type is proportional
to its frequency times its reproductive output. Types may have zero output. -/
def afterSelection : Population ι where
  freq i := P.freq i * w i / P.mean w
  nonneg i := div_nonneg (mul_nonneg (P.nonneg i) (hw i)) hm.le
  total := by rw [← Finset.sum_div]; exact div_self hm.ne'

/-- Descendant frequencies convert an offspring mean into a weighted parental mean. -/
theorem mean_afterSelection (z : ι → ℝ) :
    (P.afterSelection w hw hm).mean z = P.mean (fun i ↦ w i * z i) / P.mean w := by
  rw [mean, mean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change P.freq i * w i / P.mean w * z i = P.freq i * (w i * z i) / P.mean w
  ring

/-- The finite Price equation. Here `z' i` is the average trait among descendants
of parental type `i`. For a type with zero output its assigned value is immaterial. -/
theorem price_equation (z z' : ι → ℝ) :
    (P.afterSelection w hw hm).mean z' - P.mean z =
      P.covariance w z / P.mean w + P.mean (fun i ↦ w i * (z' i - z i)) / P.mean w := by
  have bias : P.mean (fun i ↦ w i * (z' i - z i)) =
      P.mean (fun i ↦ w i * z' i) - P.mean (fun i ↦ w i * z i) := by
    simpa only [mul_sub] using P.mean_sub (fun i ↦ w i * z' i) (fun i ↦ w i * z i)
  rw [P.mean_afterSelection, P.covariance_eq_mixed_moment, bias]
  field_simp [hm.ne']
  ring

/-- Faithful transmission leaves precisely the selection covariance term. -/
theorem selection_response (z : ι → ℝ) :
    (P.afterSelection w hw hm).mean z - P.mean z = P.covariance w z / P.mean w := by
  simpa only [sub_self, mul_zero, P.mean_const, zero_div, add_zero] using
    P.price_equation w hw hm z z

/-- The offspring mean of a fixed fitness function is its parental second moment
divided by parental mean fitness. -/
theorem mean_fitness_afterSelection :
    (P.afterSelection w hw hm).mean w = P.mean (fun i ↦ w i ^ 2) / P.mean w := by
  simpa only [pow_two] using P.mean_afterSelection w hw hm w

/-- Fisher's discrete selection identity for fixed, faithfully inherited type fitness. -/
theorem fisher_fundamental_theorem :
    (P.afterSelection w hw hm).mean w - P.mean w = P.variance w / P.mean w := by
  simpa only [variance, covariance, pow_two] using P.selection_response w hw hm w

theorem mean_fitness_nondecreasing :
    P.mean w ≤ (P.afterSelection w hw hm).mean w := by
  rw [← sub_nonneg, P.fisher_fundamental_theorem]
  exact div_nonneg (P.variance_nonneg w) hm.le

theorem mean_fitness_strict_iff :
    P.mean w < (P.afterSelection w hw hm).mean w ↔ 0 < P.variance w := by
  rw [← sub_pos, P.fisher_fundamental_theorem, div_pos_iff_of_pos_right hm]

/-- Equality permits arbitrary fitness on absent types. -/
theorem mean_fitness_unchanged_iff :
    (P.afterSelection w hw hm).mean w = P.mean w ↔ ∀ i, 0 < P.freq i → w i = P.mean w := by
  rw [← sub_eq_zero, P.fisher_fundamental_theorem, div_eq_zero_iff, or_iff_left hm.ne',
    P.variance_eq_zero_iff]

end Population

/-- The finite-sum form of Fisher's identity, given only normalized frequencies
and strictly positive fitnesses. The denominator is positive as a consequence. -/
theorem fisher_finite_sum {ι : Type*} [Fintype ι] {p w : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hw : ∀ i, 0 < w i) :
    let m := ∑ i, p i * w i
    0 < m ∧ (∑ i, p i * w i ^ 2) / m - m = (∑ i, p i * (w i - m) ^ 2) / m := by
  let P : Population ι := ⟨p, hp, ht⟩
  have hm := P.mean_pos hw
  have gain := P.fisher_fundamental_theorem w (fun i ↦ (hw i).le) hm
  rw [P.mean_fitness_afterSelection] at gain
  exact ⟨hm, gain⟩

/-! ## Two-type populations and exact examples -/

/-- Assign frequency `p` to the first type and its complement to the second. -/
def twoTypes (p : unitInterval) : Population Bool where
  freq i := if i then p.val else 1 - p.val
  nonneg i := by cases i <;> simp [p.property.1, sub_nonneg.mpr p.property.2]
  total := by simp

/-- An interior type increases in frequency precisely when its viability is higher. -/
theorem twoTypes_viability_favors_iff (p : unitInterval) (v : Bool → unitInterval)
    (hp : 0 < p.val) (hq : p.val < 1) (hm : 0 < (twoTypes p).mean (fun i ↦ (v i).val)) :
    (twoTypes p).freq true <
      ((twoTypes p).afterSelection (fun i ↦ (v i).val) (fun i ↦ (v i).property.1) hm).freq true ↔
      (v false).val < (v true).val := by
  have avg : (twoTypes p).mean (fun i ↦ (v i).val) =
      p.val * (v true).val + (1 - p.val) * (v false).val := by
    simp [Population.mean, twoTypes]
  change p.val < p.val * (v true).val / (twoTypes p).mean (fun i ↦ (v i).val) ↔ _
  rw [avg]
  exact DDF.Foundations.ProbabilityAndBayesianInference.viability_evidence_favors_iff
    p (v true) (v false) hp hq (avg ▸ hm)

namespace Examples

/-- Both types occur at equal parental frequency. -/
def balanced : Population Bool := twoTypes ⟨1 / 2, by constructor <;> norm_num⟩

/-- The first type has three times the reproductive output of the second. -/
def fitness (i : Bool) : ℝ := if i then 3 else 1

private theorem fitness_pos (i : Bool) : 0 < fitness i := by cases i <;> norm_num [fitness]

/-- Descendant distribution under the two specified fitnesses. -/
def selected (P : Population Bool) : Population Bool :=
  P.afterSelection fitness (fun i ↦ (fitness_pos i).le) (P.mean_pos fitness_pos)

/-- Positive variance gives an exact increase of one half in this population. -/
theorem strict_fisher_witness :
    balanced.mean fitness = 2 ∧ balanced.variance fitness = 1 ∧
      (selected balanced).mean fitness = 5 / 2 := by
  norm_num [selected, Population.afterSelection, Population.variance, Population.mean,
    Fintype.sum_bool, balanced, twoTypes, fitness]

/-- The indicated trait is initially present exactly in the more fecund type. -/
def trait (i : Bool) : ℝ := if i then 1 else 0

/-- Transmission to trait value zero reverses the positive selection response. -/
theorem price_reversal_counterexample :
    balanced.covariance fitness trait / balanced.mean fitness = 1 / 4 ∧
      balanced.mean (fun i ↦ fitness i * (0 - trait i)) / balanced.mean fitness = -(3 / 4) ∧
      (selected balanced).mean (fun _ ↦ 0) - balanced.mean trait = -(1 / 2) := by
  norm_num [selected, Population.afterSelection, Population.covariance, Population.mean,
    Fintype.sum_bool, balanced, twoTypes, fitness, trait]

/-- Variation confined to an absent type gives no change in mean fitness. -/
theorem absent_type_counterexample :
    ∃ P : Population Bool, P.freq true = 0 ∧ fitness true ≠ fitness false ∧
      P.variance fitness = 0 ∧ (selected P).mean fitness = P.mean fitness := by
  refine ⟨twoTypes 0, ?_⟩
  norm_num [selected, Population.afterSelection, Population.variance, Population.mean,
    Fintype.sum_bool, twoTypes, fitness]

end Examples

end

end DDF.Biology.EvolutionaryPopulationGenetics
