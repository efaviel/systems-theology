import DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
import DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure
import DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum
import Lean.Util.CollectAxioms

/-!
# General finite-policy Goodhart monotonicity and lumpable causal emergence

This module establishes two general characterizations for finite systems:

1. For an arbitrary finite policy space `ι`, proxy score `P : ι → ℝ`, and true
   value `V : ι → ℝ`, the Gibbs / KL-regularized expected true value is
   monotone nondecreasing in optimization pressure `β` for every strictly
   positive prior `π` if and only if `P` and `V` are comonotone
   (`∀ i j, P i < P j → V i ≤ V j`). On spaces of cardinality at most two,
   expected true value is always globally monotone or globally antitone;
   whenever an interior value peak occurs (`P i < P j < P k` with
   `V i < V j` and `V k < V j`), there exists a strictly positive prior
   producing a strict rise near `β = 0` followed by a strict decline.
2. For an arbitrary strongly lumpable finite Markov chain `T` with surjective
   coarse-graining `f : X → Y` and induced macro kernel `T_macro`, micro mutual
   information decomposes exactly as macro mutual information plus the
   output-weighted conditional micro-channel mutual information given the next
   macro state. Under matched interventions (`push f p_X = p_Y`), macro
   information never exceeds micro information. Strict uniform-intervention
   effective-information gain (`EI T_macro > EI T`) therefore requires strict
   intervention reweighting and unequal fiber sizes.
-/

namespace DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence

open Finset
open scoped BigOperators

noncomputable section

private theorem continuous_finset_sum_univ {α : Type*} [Fintype α] {g : α → ℝ → ℝ}
    (hg : ∀ a, Continuous (g a)) : Continuous (fun t => ∑ a, g a t) := by
  have hgen : ∀ s : Finset α, Continuous (fun t => ∑ a ∈ s, g a t) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hfun : (fun t => ∑ b ∈ insert a s, g b t) = fun t => g a t + ∑ b ∈ s, g b t := by
        funext t
        exact Finset.sum_insert ha
      rw [hfun]
      exact (hg a).add ih
  exact hgen univ

private theorem tendsto_finset_sum_univ {α : Type*} [Fintype α] {g : α → ℝ → ℝ} {l : α → ℝ}
    (hg : ∀ a, Filter.Tendsto (g a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun t => ∑ a, g a t) Filter.atTop (nhds (∑ a, l a)) := by
  have hgen : ∀ s : Finset α,
      Filter.Tendsto (fun t => ∑ a ∈ s, g a t) Filter.atTop (nhds (∑ a ∈ s, l a)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun t => ∑ b ∈ insert a s, g b t) = fun t => g a t + ∑ b ∈ s, g b t := by
        funext t
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact (hg a).add ih
  exact hgen univ

/-! ## Part 1: General `n`-Policy Goodhart Monotonicity and Reversal Threshold -/

section Goodhart

open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift

variable {ι : Type*} [Fintype ι]

/-- A strictly positive probability law on a finite policy space. -/
def IsStrictPrior (π : ι → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∑ i, π i = 1

theorem IsStrictPrior.isLaw {π : ι → ℝ} (hπ : IsStrictPrior π) : IsLaw π :=
  ⟨fun i => (hπ.1 i).le, hπ.2⟩

theorem IsStrictPrior.nonempty {π : ι → ℝ} (hπ : IsStrictPrior π) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have hsum := hπ.2
  simp at hsum

/-- Expected true value under exponential tilting of prior `π` along proxy `P`. -/
def expectedTrueValue (π P V : ι → ℝ) (β : ℝ) : ℝ :=
  mean π P V β

/-- Proxy score `P` and true value `V` are comonotone (proxy-order consistent). -/
def ProxyOrderConsistent (P V : ι → ℝ) : Prop :=
  ∀ i j, P i < P j → V i ≤ V j

omit [Fintype ι] in
theorem proxyOrderConsistent_iff_prod_nonneg (P V : ι → ℝ) :
    ProxyOrderConsistent P V ↔ ∀ i j, 0 ≤ (V i - V j) * (P i - P j) := by
  constructor
  · intro h i j
    rcases lt_trichotomy (P i) (P j) with hlt | heq | hgt
    · have hV : V i ≤ V j := h i j hlt
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hV) (sub_nonpos.mpr hlt.le)
    · simp [heq]
    · have hV : V j ≤ V i := h j i hgt
      exact mul_nonneg (sub_nonneg.mpr hV) (sub_nonneg.mpr hgt.le)
  · intro h i j hlt
    have hprod := h j i
    have hP : 0 < P j - P i := sub_pos.mpr hlt
    have hV : 0 ≤ V j - V i := nonneg_of_mul_nonneg_left hprod hP
    linarith

/-- Unnormalized double-sum covariance numerator for exponential tilting. -/
def covNum (w P V : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, ∑ j, weight w P β i * weight w P β j * ((V i - V j) * (P i - P j))

/-- Exact double-sum representation of the proxy-value covariance. -/
theorem cov_eq_covNum_div (w P V : ι → ℝ) (β : ℝ) (hZ : partition w P β ≠ 0) :
    cov w P V P β = covNum w P V β / (2 * partition w P β ^ 2) := by
  have hnum : covNum w P V β =
      2 * (partition w P β * moment w P (fun i => V i * P i) β -
        moment w P V β * moment w P P β) := by
    unfold covNum partition moment payoff
    have hsplit : ∀ i j : ι,
        weight w P β i * weight w P β j * ((V i - V j) * (P i - P j)) =
          weight w P β j * (weight w P β i * (V i * P i)) +
          weight w P β i * (weight w P β j * (V j * P j)) -
          (weight w P β i * V i) * (weight w P β j * P j) -
          (weight w P β i * P i) * (weight w P β j * V j) := fun i j => by ring
    simp_rw [hsplit, sum_sub_distrib, sum_add_distrib]
    have h1 : (∑ i, ∑ j, weight w P β j * (weight w P β i * (V i * P i))) =
        (∑ j, weight w P β j) * ∑ i, weight w P β i * (V i * P i) := by
      simp_rw [← sum_mul, ← mul_sum]
    have h2 : (∑ i, ∑ j, weight w P β i * (weight w P β j * (V j * P j))) =
        (∑ i, weight w P β i) * ∑ j, weight w P β j * (V j * P j) := by
      simp_rw [← mul_sum, ← sum_mul]
    have h3 : (∑ i, ∑ j, (weight w P β i * V i) * (weight w P β j * P j)) =
        (∑ i, weight w P β i * V i) * ∑ j, weight w P β j * P j := by
      simp_rw [← mul_sum, ← sum_mul]
    have h4 : (∑ i, ∑ j, (weight w P β i * P i) * (weight w P β j * V j)) =
        (∑ i, weight w P β i * P i) * ∑ j, weight w P β j * V j := by
      simp_rw [← mul_sum, ← sum_mul]
    rw [h1, h2, h3, h4]
    ring
  rw [hnum]
  unfold cov mean
  field_simp [hZ]

/-- Scaling positive weights by a nonzero constant leaves `mean` unchanged. -/
theorem mean_scale (w P V : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    mean (fun i => w i / c) P V β = mean w P V β := by
  have hpart : partition (fun i => w i / c) P β = partition w P β / c := by
    unfold partition weight
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  have hmom : moment (fun i => w i / c) P V β = moment w P V β / c := by
    unfold moment payoff weight
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  unfold mean
  rw [hmom, hpart, div_div_div_cancel_right₀ hc]

/-- Scaling weights by a nonzero constant leaves `cov` unchanged. -/
theorem cov_scale (w P V : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    cov (fun i => w i / c) P V P β = cov w P V P β := by
  unfold cov
  rw [mean_scale w P (fun i => V i * P i) hc β, mean_scale w P V hc β, mean_scale w P P hc β]

theorem expectedTrueValue_hasDerivAt {π : ι → ℝ} (hπ : IsLaw π) (P V : ι → ℝ) (β : ℝ) :
    HasDerivAt (expectedTrueValue π P V) (cov π P V P β) β :=
  hasDerivAt_mean π P V β (partition_pos_of_law hπ P β).ne'

theorem expectedTrueValue_differentiable {π : ι → ℝ} (hπ : IsLaw π) (P V : ι → ℝ) :
    Differentiable ℝ (expectedTrueValue π P V) :=
  fun β => (expectedTrueValue_hasDerivAt hπ P V β).differentiableAt

private theorem exists_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hd : d < 0) :
    ∃ y, x < y ∧ f y < f x := by
  have hslope := hf.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ * (f (x + t) - f x) < 0 ∧ 0 < t :=
    (hslope.eventually (Iio_mem_nhds hd)).and self_mem_nhdsWithin
  obtain ⟨t, hneg, ht⟩ := hev.exists
  refine ⟨x + t, by linarith, ?_⟩
  have hsub : f (x + t) - f x < 0 := by
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ t⁻¹ * (f (x + t) - f x) := mul_nonneg (inv_nonneg.mpr ht.le) hge
    linarith
  linarith

private theorem exists_gt_in_Ioo_of_hasDerivAt_pos {f : ℝ → ℝ} {x d b : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) (hb : x < b) :
    ∃ y, x < y ∧ y < b ∧ f x < f y := by
  have hslope := hf.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 < t⁻¹ * (f (x + t) - f x) ∧ 0 < t) ∧ t < b - x :=
    ((hslope.eventually (Ioi_mem_nhds hd)).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hb)))
  obtain ⟨t, ⟨hpos, ht⟩, htb⟩ := hev.exists
  refine ⟨x + t, by linarith, by linarith, ?_⟩
  have hsub : 0 < f (x + t) - f x := by
    have hmul := mul_pos ht hpos
    rwa [mul_inv_cancel_left₀ ht.ne'] at hmul
  linarith

/-- Comonotonicity of `P` and `V` implies monotonicity of `expectedTrueValue`
for every probability law `π` on `ι`. -/
theorem expectedTrueValue_monotone_of_proxyOrderConsistent {P V : ι → ℝ}
    (hcons : ProxyOrderConsistent P V) {π : ι → ℝ} (hπ : IsLaw π) :
    Monotone (expectedTrueValue π P V) := by
  have hprod := (proxyOrderConsistent_iff_prod_nonneg P V).mp hcons
  apply monotone_of_deriv_nonneg (expectedTrueValue_differentiable hπ P V)
  intro β
  have hZ : 0 < partition π P β := partition_pos_of_law hπ P β
  rw [(expectedTrueValue_hasDerivAt hπ P V β).deriv, cov_eq_covNum_div π P V β hZ.ne']
  apply div_nonneg _ (by positivity)
  unfold covNum
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have hwi : 0 ≤ weight π P β i := mul_nonneg (hπ.1 i) (Real.exp_pos _).le
  have hwj : 0 ≤ weight π P β j := mul_nonneg (hπ.1 j) (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg hwi hwj) (hprod i j)

/-- Any violation of proxy-order consistency yields a strictly positive prior
whose marginal Goodhart response at `β = 0` is strictly negative. -/
theorem exists_strictPrior_neg_deriv_zero_of_not_proxyOrderConsistent {P V : ι → ℝ}
    (hnot : ¬ ProxyOrderConsistent P V) :
    ∃ π : ι → ℝ, IsStrictPrior π ∧ deriv (expectedTrueValue π P V) 0 < 0 := by
  classical
  unfold ProxyOrderConsistent at hnot
  push Not at hnot
  obtain ⟨i₀, j₀, hP, hV⟩ := hnot
  have hij : i₀ ≠ j₀ := fun h => hP.ne (congrArg P h)
  let d : ι → ι → ℝ := fun i j => (V i - V j) * (P i - P j)
  have ha₀ : d i₀ j₀ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hV) (sub_neg.mpr hP)
  have hsym : d j₀ i₀ = d i₀ j₀ := by simp only [d]; ring
  let M : ℝ := ∑ i, ∑ j, |d i j|
  have hM : 0 ≤ M := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  let ε : ℝ := min 1 (-d i₀ j₀ / (M + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr ha₀) (by linarith))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_bound : ε * M ≤ -d i₀ j₀ := by
    have h1 : ε ≤ -d i₀ j₀ / (M + 1) := min_le_right _ _
    have h2 : ε * M ≤ (-d i₀ j₀ / (M + 1)) * M := mul_le_mul_of_nonneg_right h1 hM
    have h3 : (-d i₀ j₀ / (M + 1)) * M ≤ -d i₀ j₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    exact h2.trans h3
  let w : ι → ℝ := fun i => if i = i₀ ∨ i = j₀ then 1 else ε
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    dsimp [w]
    split_ifs <;> linarith
  have hw_le_one : ∀ i, w i ≤ 1 := by
    intro i
    dsimp [w]
    split_ifs <;> linarith
  let Z0 : ℝ := ∑ i, w i
  have : Nonempty ι := ⟨i₀⟩
  have hZ0_pos : 0 < Z0 := sum_pos (fun i _ => hw_pos i) univ_nonempty
  let π : ι → ℝ := fun i => w i / Z0
  have hπ : IsStrictPrior π := by
    refine ⟨fun i => div_pos (hw_pos i) hZ0_pos, ?_⟩
    simp only [π, ← sum_div]
    exact div_self hZ0_pos.ne'
  refine ⟨π, hπ, ?_⟩
  have hZp : 0 < partition w P 0 := partition_pos hw_pos P 0
  rw [(expectedTrueValue_hasDerivAt hπ.isLaw P V 0).deriv]
  change cov (fun i => w i / Z0) P V P 0 < 0
  rw [cov_scale w P V hZ0_pos.ne' 0, cov_eq_covNum_div w P V 0 hZp.ne']
  apply div_neg_of_neg_of_pos _ (by positivity)
  let core : Finset (ι × ι) := {(i₀, j₀), (j₀, i₀)}
  have hpair_ne : (i₀, j₀) ≠ (j₀, i₀) := fun h => hij (congrArg Prod.fst h)
  have hcov_prod : covNum w P V 0 = ∑ p : ι × ι, w p.1 * w p.2 * d p.1 p.2 := by
    symm
    rw [Fintype.sum_prod_type]
    unfold covNum
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [weight, d]
  have hsplit : (∑ p : ι × ι, w p.1 * w p.2 * d p.1 p.2) =
      (∑ p ∈ core, w p.1 * w p.2 * d p.1 p.2) +
      (∑ p ∈ univ \ core, w p.1 * w p.2 * d p.1 p.2) := by
    rw [← Finset.sum_sdiff (subset_univ core), add_comm]
  rw [hcov_prod, hsplit]
  have hcore_sum : (∑ p ∈ core, w p.1 * w p.2 * d p.1 p.2) = 2 * d i₀ j₀ := by
    simp [core, hpair_ne, w, hsym]
    ring
  have hrest_le : (∑ p ∈ univ \ core, w p.1 * w p.2 * d p.1 p.2) ≤ ε * M := by
    calc
      (∑ p ∈ univ \ core, w p.1 * w p.2 * d p.1 p.2)
          ≤ ∑ p ∈ univ \ core, ε * |d p.1 p.2| := by
        refine sum_le_sum fun p hp => ?_
        have hnotcore : p ∉ core := (mem_sdiff.mp hp).2
        by_cases hdiag : p.1 = p.2
        · simp [d, hdiag]
        · have hnotboth : ¬ ((p.1 = i₀ ∨ p.1 = j₀) ∧ (p.2 = i₀ ∨ p.2 = j₀)) := by
            rintro ⟨h1, h2⟩
            apply hnotcore
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact False.elim (hdiag (h1.trans h2.symm))
            · simp [core, Prod.ext_iff, h1, h2]
            · simp [core, Prod.ext_iff, h1, h2]
            · exact False.elim (hdiag (h1.trans h2.symm))
          have hprod_le : w p.1 * w p.2 ≤ ε := by
            by_cases h1 : p.1 = i₀ ∨ p.1 = j₀
            · have h2 : ¬ (p.2 = i₀ ∨ p.2 = j₀) := fun h2 => hnotboth ⟨h1, h2⟩
              have hw1 : w p.1 = 1 := by simp [w, h1]
              have hw2 : w p.2 = ε := by simp [w, h2]
              rw [hw1, hw2, one_mul]
            · have hw1 : w p.1 = ε := by simp [w, h1]
              rw [hw1]
              nlinarith [hw_le_one p.2, hε_pos]
          have h1 : w p.1 * w p.2 * d p.1 p.2 ≤ w p.1 * w p.2 * |d p.1 p.2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hw_pos _).le (hw_pos _).le)
          have h2 : w p.1 * w p.2 * |d p.1 p.2| ≤ ε * |d p.1 p.2| :=
            mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
          exact h1.trans h2
      _ ≤ ∑ p : ι × ι, ε * |d p.1 p.2| :=
        sum_le_univ_sum_of_nonneg fun p => mul_nonneg hε_pos.le (abs_nonneg _)
      _ = ε * M := by
        rw [Fintype.sum_prod_type]
        simp_rw [← mul_sum, M]
  linarith

/-- **Theorem 1A (General `n`-Policy Goodhart Monotonicity `iff` Criterion):**
Expected true value under exponential tilting is monotone nondecreasing in
optimization pressure `β` for every strictly positive prior `π` if and only if
the proxy score `P` and true value `V` are comonotone. -/
theorem goodhart_monotone_for_all_priors_iff_proxy_order_consistent (P V : ι → ℝ) :
    (∀ π : ι → ℝ, IsStrictPrior π → Monotone (expectedTrueValue π P V)) ↔
      ProxyOrderConsistent P V := by
  constructor
  · intro hmono
    by_contra hnot
    obtain ⟨π, hπ, hneg⟩ := exists_strictPrior_neg_deriv_zero_of_not_proxyOrderConsistent hnot
    have hderiv : HasDerivAt (expectedTrueValue π P V) (deriv (expectedTrueValue π P V) 0) 0 := by
      have h0 := expectedTrueValue_hasDerivAt hπ.isLaw P V 0
      rwa [h0.deriv]
    obtain ⟨β, hβ_pos, hlt⟩ := exists_lt_of_hasDerivAt_neg hderiv hneg
    have hle := hmono π hπ hβ_pos.le
    linarith
  · intro hcons π hπ
    exact expectedTrueValue_monotone_of_proxyOrderConsistent hcons hπ.isLaw

/-- **KL-Regularized Safety Characterization:**
For every strictly positive prior `π` and every positive inverse temperature
`ρ > 0`, the unique KL-regularized proxy optimizer never degrades expected true
value below baseline if and only if `P` and `V` are comonotone. -/
theorem kl_regularized_never_harms_iff_proxy_order_consistent (P V : ι → ℝ) :
    (∀ π : ι → ℝ, IsStrictPrior π → ∀ ρ : ℝ, 0 < ρ →
      ∀ q : ι → ℝ, Maximizes (objective π P ρ) q → payoff π V ≤ payoff q V) ↔
      ProxyOrderConsistent P V := by
  constructor
  · intro hsafe
    by_contra hnot
    obtain ⟨π, hπ, hneg⟩ := exists_strictPrior_neg_deriv_zero_of_not_proxyOrderConsistent hnot
    have : Nonempty ι := hπ.nonempty
    have hderiv : HasDerivAt (expectedTrueValue π P V) (deriv (expectedTrueValue π P V) 0) 0 := by
      have h0 := expectedTrueValue_hasDerivAt hπ.isLaw P V 0
      rwa [h0.deriv]
    obtain ⟨ρ, hρ_pos, hlt⟩ := exists_lt_of_hasDerivAt_neg hderiv hneg
    have hmax : Maximizes (objective π P ρ) (tilt π P ρ) :=
      (maximizes_iff_eq_tilt hπ.1 P hρ_pos).mpr rfl
    have hge := hsafe π hπ ρ hρ_pos (tilt π P ρ) hmax
    have hbase : expectedTrueValue π P V 0 = payoff π V := by
      rw [expectedTrueValue, mean_eq_payoff, tilt_zero hπ.isLaw]
    have hopt : expectedTrueValue π P V ρ = payoff (tilt π P ρ) V := by
      rw [expectedTrueValue, mean_eq_payoff]
    linarith
  · intro hcons π hπ ρ hρ q hq
    have : Nonempty ι := hπ.nonempty
    have hq_eq : q = tilt π P ρ := (maximizes_iff_eq_tilt hπ.1 P hρ).mp hq
    have hbase : payoff π V = expectedTrueValue π P V 0 := by
      rw [expectedTrueValue, mean_eq_payoff, tilt_zero hπ.isLaw]
    have hopt : payoff q V = expectedTrueValue π P V ρ := by
      rw [hq_eq, expectedTrueValue, mean_eq_payoff]
    rw [hbase, hopt]
    exact expectedTrueValue_monotone_of_proxyOrderConsistent hcons hπ.isLaw hρ.le

/-- **Theorem 1B (No Goodhart Reversal on Cardinality at Most Two):**
Whenever `|ι| ≤ 2`, expected true value is either globally monotone
nondecreasing or globally monotone nonincreasing for every probability law `π`. -/
theorem no_reversal_on_card_le_two (hcard : Fintype.card ι ≤ 2)
    {π : ι → ℝ} (hπ : IsLaw π) (P V : ι → ℝ) :
    Monotone (expectedTrueValue π P V) ∨ Antitone (expectedTrueValue π P V) := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    have hsum := hπ.2
    simp at hsum
  by_cases hsub : Subsingleton ι
  · left
    apply expectedTrueValue_monotone_of_proxyOrderConsistent _ hπ
    intro i j hlt
    exact False.elim (lt_irrefl (P i) (Subsingleton.elim i j ▸ hlt))
  · have htwo : (univ : Finset ι).card = 2 := by
      have hgt : 1 < Fintype.card ι :=
        Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hsub)
      rw [card_univ]
      omega
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp htwo
    have hall : ∀ x : ι, x = a ∨ x = b := by
      intro x
      have hx : x ∈ (univ : Finset ι) := mem_univ x
      rw [huniv] at hx
      simpa using hx
    have hpair : ∀ i j : ι, i ≠ j → (V i - V j) * (P i - P j) = (V a - V b) * (P a - P b) := by
      intro i j hij
      rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
      · exact False.elim (hij rfl)
      · rfl
      · ring
      · exact False.elim (hij rfl)
    rcases le_total 0 ((V a - V b) * (P a - P b)) with hnn | hnp
    · left
      apply expectedTrueValue_monotone_of_proxyOrderConsistent _ hπ
      rw [proxyOrderConsistent_iff_prod_nonneg]
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · rw [hpair i j hij]; exact hnn
    · right
      apply antitone_of_deriv_nonpos (expectedTrueValue_differentiable hπ P V)
      intro β
      have hZ : 0 < partition π P β := partition_pos_of_law hπ P β
      rw [(expectedTrueValue_hasDerivAt hπ P V β).deriv, cov_eq_covNum_div π P V β hZ.ne']
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      unfold covNum
      refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
      have hwi : 0 ≤ weight π P β i := mul_nonneg (hπ.1 i) (Real.exp_pos _).le
      have hwj : 0 ≤ weight π P β j := mul_nonneg (hπ.1 j) (Real.exp_pos _).le
      have hd : (V i - V j) * (P i - P j) ≤ 0 := by
        by_cases hij : i = j
        · simp [hij]
        · rw [hpair i j hij]; exact hnp
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hwi hwj) hd

/-- On spaces of cardinality at most two, expected true value can never have
a strict interior peak (rising from `β₁` to `β₂` and falling from `β₂` to `β₃`). -/
theorem no_interior_peak_on_card_le_two (hcard : Fintype.card ι ≤ 2)
    {π : ι → ℝ} (hπ : IsLaw π) (P V : ι → ℝ) {β₁ β₂ β₃ : ℝ}
    (h12 : β₁ ≤ β₂) (h23 : β₂ ≤ β₃) :
    ¬ (expectedTrueValue π P V β₁ < expectedTrueValue π P V β₂ ∧
       expectedTrueValue π P V β₃ < expectedTrueValue π P V β₂) := by
  rintro ⟨hup, hdn⟩
  rcases no_reversal_on_card_le_two hcard hπ P V with hmono | hanti
  · linarith [hmono h23]
  · linarith [hanti h12]

/-- If `k` is the unique maximizer of the proxy score `P`, then for every
strictly positive prior `π`, expected true value converges to `V k` as `β → +∞`. -/
theorem expectedTrueValue_tendsto_topProxy {π P V : ι → ℝ} (hπ : IsStrictPrior π)
    {k : ι} (hk : ∀ m, m ≠ k → P m < P k) :
    Filter.Tendsto (expectedTrueValue π P V) Filter.atTop (nhds (V k)) := by
  classical
  have hrewrite : ∀ β : ℝ,
      expectedTrueValue π P V β =
        (∑ m, π m * Real.exp (β * (P m - P k)) * V m) /
        (∑ m, π m * Real.exp (β * (P m - P k))) := by
    intro β
    have he : Real.exp (β * P k) ≠ 0 := (Real.exp_pos _).ne'
    have hnum : (∑ m, π m * Real.exp (β * (P m - P k)) * V m) =
        moment π P V β / Real.exp (β * P k) := by
      unfold moment payoff weight
      rw [sum_div]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sub, Real.exp_sub]
      field_simp [he]
    have hden : (∑ m, π m * Real.exp (β * (P m - P k))) =
        partition π P β / Real.exp (β * P k) := by
      unfold partition weight
      rw [sum_div]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sub, Real.exp_sub]
      field_simp [he]
    rw [hnum, hden, div_div_div_cancel_right₀ he]
    rfl
  rw [show expectedTrueValue π P V = fun β =>
      (∑ m, π m * Real.exp (β * (P m - P k)) * V m) /
      (∑ m, π m * Real.exp (β * (P m - P k))) from funext hrewrite]
  have hterm : ∀ m : ι, Filter.Tendsto (fun β => π m * Real.exp (β * (P m - P k)))
      Filter.atTop (nhds (if m = k then π k else 0)) := by
    intro m
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact tendsto_const_nhds
    · simp only [hmk, ite_false]
      have hneg : 0 < P k - P m := sub_pos.mpr (hk m hmk)
      have hlin : Filter.Tendsto (fun β => β * (P m - P k)) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun β => β * (P k - P m)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hneg Filter.tendsto_id
        have heq : (fun β => β * (P m - P k)) = (Neg.neg ∘ fun β => β * (P k - P m)) := by
          funext β; simp [Function.comp]; ring
        rw [heq]
        exact Filter.tendsto_neg_atTop_atBot.comp h1
      have hexp : Filter.Tendsto (fun β => Real.exp (β * (P m - P k))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul (π m)
  have hnum_lim : Filter.Tendsto (fun β => ∑ m, π m * Real.exp (β * (P m - P k)) * V m)
      Filter.atTop (nhds (π k * V k)) := by
    have hsum := tendsto_finset_sum_univ fun m => (hterm m).mul_const (V m)
    simpa [ite_mul] using hsum
  have hden_lim : Filter.Tendsto (fun β => ∑ m, π m * Real.exp (β * (P m - P k)))
      Filter.atTop (nhds (π k)) := by
    have hsum := tendsto_finset_sum_univ fun m => hterm m
    simpa using hsum
  have hdiv : Filter.Tendsto
      (fun β => (∑ m, π m * Real.exp (β * (P m - P k)) * V m) /
        (∑ m, π m * Real.exp (β * (P m - P k))))
      Filter.atTop (nhds (π k * V k / π k)) := hnum_lim.div hden_lim (hπ.1 k).ne'
  simpa [mul_div_cancel_left₀ _ (hπ.1 k).ne'] using hdiv

private theorem tendsto_exp_mul_neg_const {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun β : ℝ => Real.exp (-(β * c))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun β : ℝ => β * c) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hc Filter.tendsto_id
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlin)

/-- Helper computing the three-point unnormalized partition, moment, and covariance
numerator when all states outside `{i, j, k}` carry weight `0`. -/
private theorem three_point_zero_formulas [DecidableEq ι] (P V : ι → ℝ)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (M δ β : ℝ) :
    let w : ι → ℝ := fun x => if x = i then 1 else if x = j then M else if x = k then δ else 0
    partition w P β = Real.exp (β * P i) + M * Real.exp (β * P j) + δ * Real.exp (β * P k) ∧
    moment w P V β =
      Real.exp (β * P i) * V i + M * Real.exp (β * P j) * V j + δ * Real.exp (β * P k) * V k ∧
    covNum w P V β =
      2 * (M * Real.exp (β * (P i + P j)) * ((V i - V j) * (P i - P j)) +
           δ * Real.exp (β * (P i + P k)) * ((V i - V k) * (P i - P k)) +
           M * δ * Real.exp (β * (P j + P k)) * ((V j - V k) * (P j - P k))) := by
  intro w
  let s : Finset ι := {i, j, k}
  have hsupp : ∀ x : ι, x ∉ s → w x = 0 := by
    intro x hx
    simp only [s, mem_insert, mem_singleton, not_or] at hx
    simp [w, hx.1, hx.2.1, hx.2.2]
  have hsum_w : ∀ g : ι → ℝ, (∑ x, w x * g x) = g i + M * g j + δ * g k := by
    intro g
    rw [← Finset.sum_subset (subset_univ s) (fun x _ hx => by simp [hsupp x hx])]
    simp [s, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, w]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [partition, weight] using hsum_w (fun x => Real.exp (β * P x))
  · simpa [moment, payoff, weight, mul_assoc] using hsum_w (fun x => Real.exp (β * P x) * V x)
  · unfold covNum weight
    have hinner : ∀ x : ι,
        (∑ y, (w x * Real.exp (β * P x)) * (w y * Real.exp (β * P y)) *
          ((V x - V y) * (P x - P y))) =
          w x * (Real.exp (β * P x) *
            (Real.exp (β * P i) * ((V x - V i) * (P x - P i)) +
             M * (Real.exp (β * P j) * ((V x - V j) * (P x - P j))) +
             δ * (Real.exp (β * P k) * ((V x - V k) * (P x - P k))))) := by
      intro x
      have hr : (∑ y, (w x * Real.exp (β * P x)) * (w y * Real.exp (β * P y)) *
          ((V x - V y) * (P x - P y))) =
          w x * Real.exp (β * P x) *
            ∑ y, w y * (Real.exp (β * P y) * ((V x - V y) * (P x - P y))) := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by ring
      rw [hr, hsum_w]
      ring
    simp_rw [hinner]
    rw [hsum_w]
    have eij : Real.exp (β * P i) * Real.exp (β * P j) = Real.exp (β * (P i + P j)) := by
      rw [← Real.exp_add]; congr 1; ring
    have eik : Real.exp (β * P i) * Real.exp (β * P k) = Real.exp (β * (P i + P k)) := by
      rw [← Real.exp_add]; congr 1; ring
    have ejk : Real.exp (β * P j) * Real.exp (β * P k) = Real.exp (β * (P j + P k)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [sub_self, mul_zero, add_zero, zero_add]
    calc
      Real.exp (β * P i) * (M * (Real.exp (β * P j) * ((V i - V j) * (P i - P j))) +
          δ * (Real.exp (β * P k) * ((V i - V k) * (P i - P k)))) +
        M * (Real.exp (β * P j) * (Real.exp (β * P i) * ((V j - V i) * (P j - P i)) +
          δ * (Real.exp (β * P k) * ((V j - V k) * (P j - P k))))) +
        δ * (Real.exp (β * P k) * (Real.exp (β * P i) * ((V k - V i) * (P k - P i)) +
          M * (Real.exp (β * P j) * ((V k - V j) * (P k - P j)))))
          = 2 * (M * (Real.exp (β * P i) * Real.exp (β * P j)) * ((V i - V j) * (P i - P j)) +
                 δ * (Real.exp (β * P i) * Real.exp (β * P k)) * ((V i - V k) * (P i - P k)) +
                 M * δ * (Real.exp (β * P j) * Real.exp (β * P k)) *
                   ((V j - V k) * (P j - P k))) := by ring
      _ = _ := by rw [eij, eik, ejk]

/-- **Theorem 1B (Three-Policy Interior Goodhart Reversal on General `ι`):**
Whenever `ι` contains an interior value peak in proxy order
(`P i < P j < P k` with `V i < V j` and `V k < V j`), there exists a strictly
positive prior `π` and pressures `0 < β_peak < β_drop` where expected true value
strictly rises at `β = 0`, peaks above baseline at `β_peak`, and then strictly
decreases at `β_drop` to a value strictly below baseline (and strictly below `V j`).
In particular, `expectedTrueValue π P V` is neither monotone nor antitone. -/
theorem nonmonotone_three_point_reverses {P V : ι → ℝ} {i j k : ι}
    (hPij : P i < P j) (hPjk : P j < P k) (hVij : V i < V j) (hVkj : V k < V j) :
    3 ≤ Fintype.card ι ∧
    ∃ (π : ι → ℝ) (β_peak β_drop : ℝ),
      IsStrictPrior π ∧ 0 < β_peak ∧ β_peak < β_drop ∧
      0 < deriv (expectedTrueValue π P V) 0 ∧
      deriv (expectedTrueValue π P V) β_drop < 0 ∧
      expectedTrueValue π P V 0 < expectedTrueValue π P V β_peak ∧
      expectedTrueValue π P V β_drop < expectedTrueValue π P V 0 ∧
      expectedTrueValue π P V β_drop < V j ∧
      ¬ Monotone (expectedTrueValue π P V) ∧ ¬ Antitone (expectedTrueValue π P V) := by
  classical
  have hij : i ≠ j := fun h => hPij.ne (congrArg P h)
  have hjk : j ≠ k := fun h => hPjk.ne (congrArg P h)
  have hik : i ≠ k := fun h => (hPij.trans hPjk).ne (congrArg P h)
  have hcard3 : 3 ≤ Fintype.card ι := by
    have hsub : ({i, j, k} : Finset ι) ⊆ univ := subset_univ _
    have hlen : ({i, j, k} : Finset ι).card = 3 := by
      simp [hij, hik, hjk]
    simpa [hlen] using Finset.card_le_card hsub
  let mid : ℝ := (V j + V k) / 2
  have hVk_mid : V k < mid := by dsimp [mid]; linarith
  have hmid_Vj : mid < V j := by dsimp [mid]; linarith
  let d₁ : ℝ := (V i - V j) * (P i - P j)
  let d₂ : ℝ := (V j - V k) * (P k - P j)
  let d₃ : ℝ := (V i - V k) * (P i - P k)
  have hd₁ : 0 < d₁ := mul_pos_of_neg_of_neg (sub_neg.mpr hVij) (sub_neg.mpr hPij)
  have hd₂ : 0 < d₂ := mul_pos (sub_pos.mpr hVkj) (sub_pos.mpr hPjk)
  let M : ℝ := max 1 ((|mid - V i| + 1) / (V j - mid))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gap : 0 < V i + M * V j - (1 + M) * mid := by
    have h1 : (|mid - V i| + 1) / (V j - mid) ≤ M := le_max_right _ _
    have h2 : |mid - V i| + 1 ≤ M * (V j - mid) :=
      (div_le_iff₀ (sub_pos.mpr hmid_Vj)).mp h1
    have h3 : mid - V i ≤ |mid - V i| := le_abs_self _
    linarith
  let gapV : ℝ := V i + M * V j - (1 + M) * mid
  let δ : ℝ := min (gapV / (2 * (mid - V k))) (M * d₁ / (2 * (|d₃ - M * d₂| + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos hM_gap (by linarith))
      (div_pos (mul_pos hM_pos hd₁) (by positivity))
  have hδ_val : (1 + M + δ) * mid < V i + M * V j + δ * V k := by
    have h1 : δ ≤ gapV / (2 * (mid - V k)) := min_le_left _ _
    have h2 : δ * (2 * (mid - V k)) ≤ gapV :=
      (le_div_iff₀ (by linarith)).mp h1
    have h3 : 0 < δ * (mid - V k) := mul_pos hδ_pos (sub_pos.mpr hVk_mid)
    dsimp [gapV] at h2
    linarith
  have hδ_cov : 0 < M * d₁ + δ * (d₃ - M * d₂) := by
    have h1 : δ ≤ M * d₁ / (2 * (|d₃ - M * d₂| + 1)) := min_le_right _ _
    have h2 : δ * (2 * (|d₃ - M * d₂| + 1)) ≤ M * d₁ :=
      (le_div_iff₀ (by positivity)).mp h1
    have h3 : -(d₃ - M * d₂) ≤ |d₃ - M * d₂| := neg_le_abs _
    have h4 : δ * (-(d₃ - M * d₂)) ≤ δ * |d₃ - M * d₂| :=
      mul_le_mul_of_nonneg_left h3 hδ_pos.le
    nlinarith
  let w : ℝ → ι → ℝ := fun ε x =>
    if x = i then 1 else if x = j then M else if x = k then δ else ε
  have hZ0_pos : ∀ β : ℝ, 0 < partition (w 0) P β := by
    intro β
    rw [(three_point_zero_formulas P V hij hjk hik M δ β).1]
    positivity
  have hcov0 : 0 < cov (w 0) P V P 0 := by
    have hZ0 : 0 < partition (w 0) P 0 := hZ0_pos 0
    rw [cov_eq_covNum_div (w 0) P V 0 hZ0.ne',
      (three_point_zero_formulas P V hij hjk hik M δ 0).2.2]
    apply div_pos _ (by positivity)
    simp only [zero_mul, Real.exp_zero, mul_one]
    have hneg : (V j - V k) * (P j - P k) = -d₂ := by dsimp [d₂]; ring
    rw [hneg]
    change 0 < 2 * (M * d₁ + δ * d₃ + M * δ * -d₂)
    linarith
  have hmean0 : mid < mean (w 0) P V 0 := by
    unfold mean
    rw [(three_point_zero_formulas P V hij hjk hik M δ 0).1,
      (three_point_zero_formulas P V hij hjk hik M δ 0).2.1]
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have htend_cov : Filter.Tendsto
      (fun β => covNum (w 0) P V β / (2 * Real.exp (β * (P j + P k))))
      Filter.atTop (nhds (-(M * δ * d₂))) := by
    have hrew : ∀ β : ℝ,
        covNum (w 0) P V β / (2 * Real.exp (β * (P j + P k))) =
          M * Real.exp (-(β * (P k - P i))) * d₁ +
          δ * Real.exp (-(β * (P j - P i))) * d₃ - M * δ * d₂ := by
      intro β
      rw [(three_point_zero_formulas P V hij hjk hik M δ β).2.2]
      have hneg : (V j - V k) * (P j - P k) = -d₂ := by dsimp [d₂]; ring
      rw [hneg]
      have he : Real.exp (β * (P j + P k)) ≠ 0 := (Real.exp_pos _).ne'
      have e1 : Real.exp (β * (P i + P j)) / Real.exp (β * (P j + P k)) =
          Real.exp (-(β * (P k - P i))) := by
        rw [← Real.exp_sub]; congr 1; ring
      have e2 : Real.exp (β * (P i + P k)) / Real.exp (β * (P j + P k)) =
          Real.exp (-(β * (P j - P i))) := by
        rw [← Real.exp_sub]; congr 1; ring
      change 2 * (M * Real.exp (β * (P i + P j)) * d₁ +
          δ * Real.exp (β * (P i + P k)) * d₃ +
          M * δ * Real.exp (β * (P j + P k)) * -d₂) /
        (2 * Real.exp (β * (P j + P k))) = _
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), add_div, add_div]
      rw [show M * Real.exp (β * (P i + P j)) * d₁ / Real.exp (β * (P j + P k)) =
            M * (Real.exp (β * (P i + P j)) / Real.exp (β * (P j + P k))) * d₁ by ring,
          show δ * Real.exp (β * (P i + P k)) * d₃ / Real.exp (β * (P j + P k)) =
            δ * (Real.exp (β * (P i + P k)) / Real.exp (β * (P j + P k))) * d₃ by ring,
          show M * δ * Real.exp (β * (P j + P k)) * -d₂ / Real.exp (β * (P j + P k)) =
            -(M * δ * d₂) by field_simp [he]]
      rw [e1, e2]
      ring
    simp_rw [hrew]
    have h1 := ((tendsto_exp_mul_neg_const (sub_pos.mpr (hPij.trans hPjk))).const_mul M).mul_const d₁
    have h2 := ((tendsto_exp_mul_neg_const (sub_pos.mpr hPij)).const_mul δ).mul_const d₃
    simpa using (h1.add h2).sub tendsto_const_nhds
  have htend_mean : Filter.Tendsto (fun β => mean (w 0) P V β) Filter.atTop (nhds (V k)) := by
    have hrew : ∀ β : ℝ,
        mean (w 0) P V β =
          (Real.exp (-(β * (P k - P i))) * V i +
           M * Real.exp (-(β * (P k - P j))) * V j + δ * V k) /
          (Real.exp (-(β * (P k - P i))) +
           M * Real.exp (-(β * (P k - P j))) + δ) := by
      intro β
      unfold mean
      rw [(three_point_zero_formulas P V hij hjk hik M δ β).1,
        (three_point_zero_formulas P V hij hjk hik M δ β).2.1]
      have he : Real.exp (β * P k) ≠ 0 := (Real.exp_pos _).ne'
      have e1 : Real.exp (β * P i) = Real.exp (-(β * (P k - P i))) * Real.exp (β * P k) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (β * P j) = Real.exp (-(β * (P k - P j))) * Real.exp (β * P k) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2]
      have hnum : Real.exp (-(β * (P k - P i))) * Real.exp (β * P k) * V i +
          M * (Real.exp (-(β * (P k - P j))) * Real.exp (β * P k)) * V j +
          δ * Real.exp (β * P k) * V k =
          (Real.exp (-(β * (P k - P i))) * V i +
           M * Real.exp (-(β * (P k - P j))) * V j + δ * V k) * Real.exp (β * P k) := by ring
      have hden : Real.exp (-(β * (P k - P i))) * Real.exp (β * P k) +
          M * (Real.exp (-(β * (P k - P j))) * Real.exp (β * P k)) +
          δ * Real.exp (β * P k) =
          (Real.exp (-(β * (P k - P i))) +
           M * Real.exp (-(β * (P k - P j))) + δ) * Real.exp (β * P k) := by ring
      rw [hnum, hden, mul_div_mul_right _ _ he]
    simp_rw [hrew]
    have h1 := (tendsto_exp_mul_neg_const (sub_pos.mpr (hPij.trans hPjk))).mul_const (V i)
    have h2 := ((tendsto_exp_mul_neg_const (sub_pos.mpr hPjk)).const_mul M).mul_const (V j)
    have h3 := tendsto_exp_mul_neg_const (sub_pos.mpr (hPij.trans hPjk))
    have h4 := (tendsto_exp_mul_neg_const (sub_pos.mpr hPjk)).const_mul M
    have hnum_l : Filter.Tendsto
        (fun β => Real.exp (-(β * (P k - P i))) * V i +
          M * Real.exp (-(β * (P k - P j))) * V j + δ * V k)
        Filter.atTop (nhds (δ * V k)) := by
      simpa using (h1.add h2).add (tendsto_const_nhds (x := δ * V k))
    have hden_l : Filter.Tendsto
        (fun β => Real.exp (-(β * (P k - P i))) +
          M * Real.exp (-(β * (P k - P j))) + δ)
        Filter.atTop (nhds δ) := by
      simpa using (h3.add h4).add (tendsto_const_nhds (x := δ))
    have hdiv : Filter.Tendsto
        (fun β => (Real.exp (-(β * (P k - P i))) * V i +
            M * Real.exp (-(β * (P k - P j))) * V j + δ * V k) /
          (Real.exp (-(β * (P k - P i))) +
            M * Real.exp (-(β * (P k - P j))) + δ))
        Filter.atTop (nhds (δ * V k / δ)) := hnum_l.div hden_l hδ_pos.ne'
    simpa [mul_div_cancel_left₀ _ hδ_pos.ne'] using hdiv
  have hev_drop : ∀ᶠ β in Filter.atTop,
      0 < β ∧ cov (w 0) P V P β < 0 ∧ mean (w 0) P V β < mid := by
    have h1 : ∀ᶠ β in Filter.atTop, (0 : ℝ) < β := Filter.eventually_gt_atTop 0
    have h2 : ∀ᶠ β in Filter.atTop,
        covNum (w 0) P V β / (2 * Real.exp (β * (P j + P k))) < 0 :=
      htend_cov.eventually (Iio_mem_nhds (by nlinarith [mul_pos (mul_pos hM_pos hδ_pos) hd₂]))
    have h3 : ∀ᶠ β in Filter.atTop, mean (w 0) P V β < mid :=
      htend_mean.eventually (Iio_mem_nhds hVk_mid)
    filter_upwards [h1, h2, h3] with β hβ hcn hm
    refine ⟨hβ, ?_, hm⟩
    have hZβ : 0 < partition (w 0) P β := hZ0_pos β
    rw [cov_eq_covNum_div (w 0) P V β hZβ.ne']
    have hnum_neg : covNum (w 0) P V β < 0 := by
      have hpos : 0 < 2 * Real.exp (β * (P j + P k)) := by positivity
      have hmul := mul_neg_of_neg_of_pos hcn hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  obtain ⟨β_drop, hβ_drop_pos, hcov_drop0, hmean_drop0⟩ := hev_drop.exists
  have hw_cont : ∀ x : ι, Continuous (fun ε : ℝ => w ε x) := by
    intro x
    dsimp [w]
    split_ifs <;> fun_prop
  have hpart_cont : ∀ β : ℝ, Continuous (fun ε : ℝ => partition (w ε) P β) := by
    intro β
    unfold partition weight
    exact continuous_finset_sum_univ fun x => (hw_cont x).mul continuous_const
  have hmom_cont : ∀ (f : ι → ℝ) (β : ℝ), Continuous (fun ε : ℝ => moment (w ε) P f β) := by
    intro f β
    unfold moment payoff weight
    exact continuous_finset_sum_univ fun x => ((hw_cont x).mul continuous_const).mul continuous_const
  have hmean_contAt : ∀ (f : ι → ℝ) (β : ℝ), ContinuousAt (fun ε : ℝ => mean (w ε) P f β) 0 :=
    fun f β => (hmom_cont f β).continuousAt.div (hpart_cont β).continuousAt (hZ0_pos β).ne'
  have hcov_contAt : ∀ β : ℝ, ContinuousAt (fun ε : ℝ => cov (w ε) P V P β) 0 := fun β =>
    (hmean_contAt (fun x => V x * P x) β).sub
      ((hmean_contAt V β).mul (hmean_contAt P β))
  have hev_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ 0 < cov (w ε) P V P 0 ∧ cov (w ε) P V P β_drop < 0 ∧
      mid < mean (w ε) P V 0 ∧ mean (w ε) P V β_drop < mid := by
    have h1 := self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < cov (w ε) P V P 0 :=
      nhdsWithin_le_nhds ((hcov_contAt 0).eventually (Ioi_mem_nhds hcov0))
    have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), cov (w ε) P V P β_drop < 0 :=
      nhdsWithin_le_nhds ((hcov_contAt β_drop).eventually (Iio_mem_nhds hcov_drop0))
    have h4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), mid < mean (w ε) P V 0 :=
      nhdsWithin_le_nhds ((hmean_contAt V 0).eventually (Ioi_mem_nhds hmean0))
    have h5 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), mean (w ε) P V β_drop < mid :=
      nhdsWithin_le_nhds ((hmean_contAt V β_drop).eventually (Iio_mem_nhds hmean_drop0))
    filter_upwards [h1, h2, h3, h4, h5] with ε h1' h2' h3' h4' h5'
    exact ⟨h1', h2', h3', h4', h5'⟩
  obtain ⟨ε, hε_pos, hcov0_ε, hcovd_ε, hmean0_ε, hmeand_ε⟩ := hev_eps.exists
  have hwε_pos : ∀ x, 0 < w ε x := by
    intro x; dsimp [w]; split_ifs <;> first | exact zero_lt_one | assumption
  have : Nonempty ι := ⟨i⟩
  let Z : ℝ := ∑ x, w ε x
  have hZ_pos : 0 < Z := sum_pos (fun x _ => hwε_pos x) univ_nonempty
  let π : ι → ℝ := fun x => w ε x / Z
  have hπ : IsStrictPrior π := by
    refine ⟨fun x => div_pos (hwε_pos x) hZ_pos, ?_⟩
    simp only [π, ← sum_div]
    exact div_self hZ_pos.ne'
  have hderiv0 : 0 < deriv (expectedTrueValue π P V) 0 := by
    rw [(expectedTrueValue_hasDerivAt hπ.isLaw P V 0).deriv]
    simpa [π, cov_scale (w ε) P V hZ_pos.ne' 0] using hcov0_ε
  have hderivd : deriv (expectedTrueValue π P V) β_drop < 0 := by
    rw [(expectedTrueValue_hasDerivAt hπ.isLaw P V β_drop).deriv]
    simpa [π, cov_scale (w ε) P V hZ_pos.ne' β_drop] using hcovd_ε
  have hm0 : mid < expectedTrueValue π P V 0 := by
    simpa [expectedTrueValue, π, mean_scale (w ε) P V hZ_pos.ne' 0] using hmean0_ε
  have hmd : expectedTrueValue π P V β_drop < mid := by
    simpa [expectedTrueValue, π, mean_scale (w ε) P V hZ_pos.ne' β_drop] using hmeand_ε
  have hhd0 : HasDerivAt (expectedTrueValue π P V) (deriv (expectedTrueValue π P V) 0) 0 := by
    have h0 := expectedTrueValue_hasDerivAt hπ.isLaw P V 0
    rwa [h0.deriv]
  obtain ⟨β_peak, hβp_pos, hβp_lt, hgain⟩ :=
    exists_gt_in_Ioo_of_hasDerivAt_pos hhd0 hderiv0 hβ_drop_pos
  refine ⟨hcard3, π, β_peak, β_drop, hπ, hβp_pos, hβp_lt, hderiv0, hderivd, hgain,
    hmd.trans hm0, hmd.trans hmid_Vj, ?_, ?_⟩
  · intro hmono
    linarith [hmono hβ_drop_pos.le]
  · intro hanti
    linarith [hanti hβp_pos.le]

/-- **Asymptotic Tail Collapse for Top-Two Proxy Order:**
When `k` is the unique top proxy policy and `j` is the unique runner-up proxy
policy with `V k < V j` and `V i < V j`, there exists a strictly positive prior
`π` and a threshold `β₀ > 0` such that expected true value strictly increases at
`β = 0`, strictly decreases for every `β ≥ β₀`, falls strictly below baseline
and below `V j` for all `β ≥ β₀`, and converges to `V k` as `β → +∞`. -/
theorem three_point_top_tail_collapse {P V : ι → ℝ} {i j k : ι}
    (hPij : P i < P j) (hPjk : P j < P k) (hVij : V i < V j) (hVkj : V k < V j)
    (htop : ∀ m, m ≠ k → P m < P k) (hrunner : ∀ m, m ≠ k → m ≠ j → P m < P j) :
    ∃ (π : ι → ℝ) (β₀ : ℝ),
      IsStrictPrior π ∧ 0 < β₀ ∧
      0 < deriv (expectedTrueValue π P V) 0 ∧
      (∀ β, β₀ ≤ β → deriv (expectedTrueValue π P V) β < 0) ∧
      (∀ β, β₀ ≤ β → expectedTrueValue π P V β < expectedTrueValue π P V 0) ∧
      (∀ β, β₀ ≤ β → expectedTrueValue π P V β < V j) ∧
      Filter.Tendsto (expectedTrueValue π P V) Filter.atTop (nhds (V k)) := by
  classical
  have hij : i ≠ j := fun h => hPij.ne (congrArg P h)
  have hjk : j ≠ k := fun h => hPjk.ne (congrArg P h)
  have hik : i ≠ k := fun h => (hPij.trans hPjk).ne (congrArg P h)
  let mid : ℝ := (V j + V k) / 2
  have hVk_mid : V k < mid := by dsimp [mid]; linarith
  have hmid_Vj : mid < V j := by dsimp [mid]; linarith
  let d₁ : ℝ := (V i - V j) * (P i - P j)
  let d₂ : ℝ := (V j - V k) * (P k - P j)
  let d₃ : ℝ := (V i - V k) * (P i - P k)
  have hd₁ : 0 < d₁ := mul_pos_of_neg_of_neg (sub_neg.mpr hVij) (sub_neg.mpr hPij)
  have hd₂ : 0 < d₂ := mul_pos (sub_pos.mpr hVkj) (sub_pos.mpr hPjk)
  let M : ℝ := max 1 ((|mid - V i| + 1) / (V j - mid))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gap : 0 < V i + M * V j - (1 + M) * mid := by
    have h1 : (|mid - V i| + 1) / (V j - mid) ≤ M := le_max_right _ _
    have h2 : |mid - V i| + 1 ≤ M * (V j - mid) :=
      (div_le_iff₀ (sub_pos.mpr hmid_Vj)).mp h1
    have h3 : mid - V i ≤ |mid - V i| := le_abs_self _
    linarith
  let gapV : ℝ := V i + M * V j - (1 + M) * mid
  let δ : ℝ := min (gapV / (2 * (mid - V k))) (M * d₁ / (2 * (|d₃ - M * d₂| + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos hM_gap (by linarith)) (div_pos (mul_pos hM_pos hd₁) (by positivity))
  have hδ_val : (1 + M + δ) * mid < V i + M * V j + δ * V k := by
    have h1 : δ ≤ gapV / (2 * (mid - V k)) := min_le_left _ _
    have h2 : δ * (2 * (mid - V k)) ≤ gapV := (le_div_iff₀ (by linarith)).mp h1
    have h3 : 0 < δ * (mid - V k) := mul_pos hδ_pos (sub_pos.mpr hVk_mid)
    dsimp [gapV] at h2
    linarith
  have hδ_cov : 0 < M * d₁ + δ * (d₃ - M * d₂) := by
    have h1 : δ ≤ M * d₁ / (2 * (|d₃ - M * d₂| + 1)) := min_le_right _ _
    have h2 : δ * (2 * (|d₃ - M * d₂| + 1)) ≤ M * d₁ := (le_div_iff₀ (by positivity)).mp h1
    have h3 : -(d₃ - M * d₂) ≤ |d₃ - M * d₂| := neg_le_abs _
    have h4 : δ * (-(d₃ - M * d₂)) ≤ δ * |d₃ - M * d₂| :=
      mul_le_mul_of_nonneg_left h3 hδ_pos.le
    nlinarith
  let w : ℝ → ι → ℝ := fun ε x =>
    if x = i then 1 else if x = j then M else if x = k then δ else ε
  have hZ0_pos : 0 < partition (w 0) P 0 := by
    rw [(three_point_zero_formulas P V hij hjk hik M δ 0).1]
    positivity
  have hcov0 : 0 < cov (w 0) P V P 0 := by
    rw [cov_eq_covNum_div (w 0) P V 0 hZ0_pos.ne',
      (three_point_zero_formulas P V hij hjk hik M δ 0).2.2]
    apply div_pos _ (by positivity)
    simp only [zero_mul, Real.exp_zero, mul_one]
    have hneg : (V j - V k) * (P j - P k) = -d₂ := by dsimp [d₂]; ring
    rw [hneg]
    change 0 < 2 * (M * d₁ + δ * d₃ + M * δ * -d₂)
    linarith
  have hmean0 : mid < mean (w 0) P V 0 := by
    unfold mean
    rw [(three_point_zero_formulas P V hij hjk hik M δ 0).1,
      (three_point_zero_formulas P V hij hjk hik M δ 0).2.1]
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hw_cont : ∀ x : ι, Continuous (fun ε : ℝ => w ε x) := by
    intro x; dsimp [w]; split_ifs <;> fun_prop
  have hpart_cont : Continuous (fun ε : ℝ => partition (w ε) P 0) := by
    unfold partition weight
    exact continuous_finset_sum_univ fun x => (hw_cont x).mul continuous_const
  have hmom_cont : ∀ f : ι → ℝ, Continuous (fun ε : ℝ => moment (w ε) P f 0) := by
    intro f
    unfold moment payoff weight
    exact continuous_finset_sum_univ fun x => ((hw_cont x).mul continuous_const).mul continuous_const
  have hmean_contAt : ∀ f : ι → ℝ, ContinuousAt (fun ε : ℝ => mean (w ε) P f 0) 0 :=
    fun f => (hmom_cont f).continuousAt.div hpart_cont.continuousAt hZ0_pos.ne'
  have hcov_contAt : ContinuousAt (fun ε : ℝ => cov (w ε) P V P 0) 0 :=
    (hmean_contAt (fun x => V x * P x)).sub ((hmean_contAt V).mul (hmean_contAt P))
  have hev_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ 0 < cov (w ε) P V P 0 ∧ mid < mean (w ε) P V 0 := by
    have h1 := self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < cov (w ε) P V P 0 :=
      nhdsWithin_le_nhds (hcov_contAt.eventually (Ioi_mem_nhds hcov0))
    have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), mid < mean (w ε) P V 0 :=
      nhdsWithin_le_nhds ((hmean_contAt V).eventually (Ioi_mem_nhds hmean0))
    filter_upwards [h1, h2, h3] with ε h1' h2' h3'
    exact ⟨h1', h2', h3'⟩
  obtain ⟨ε, hε_pos, hcov0_ε, hmean0_ε⟩ := hev_eps.exists
  have hwε_pos : ∀ x, 0 < w ε x := by
    intro x; dsimp [w]; split_ifs <;> first | exact zero_lt_one | assumption
  have : Nonempty ι := ⟨i⟩
  let Z : ℝ := ∑ x, w ε x
  have hZ_pos : 0 < Z := sum_pos (fun x _ => hwε_pos x) univ_nonempty
  let π : ι → ℝ := fun x => w ε x / Z
  have hπ : IsStrictPrior π := by
    refine ⟨fun x => div_pos (hwε_pos x) hZ_pos, ?_⟩
    simp only [π, ← sum_div]
    exact div_self hZ_pos.ne'
  have hderiv0 : 0 < deriv (expectedTrueValue π P V) 0 := by
    rw [(expectedTrueValue_hasDerivAt hπ.isLaw P V 0).deriv]
    simpa [π, cov_scale (w ε) P V hZ_pos.ne' 0] using hcov0_ε
  have hm0 : mid < expectedTrueValue π P V 0 := by
    simpa [expectedTrueValue, π, mean_scale (w ε) P V hZ_pos.ne' 0] using hmean0_ε
  have htend_val : Filter.Tendsto (expectedTrueValue π P V) Filter.atTop (nhds (V k)) :=
    expectedTrueValue_tendsto_topProxy hπ htop
  have hterm_lim : ∀ p : ι × ι,
      Filter.Tendsto
        (fun β : ℝ => π p.1 * π p.2 * Real.exp (β * (P p.1 + P p.2 - (P j + P k))) *
          ((V p.1 - V p.2) * (P p.1 - P p.2)))
        Filter.atTop
        (nhds (if p = (j, k) ∨ p = (k, j) then -(π j * π k * d₂) else 0)) := by
    intro ⟨x, y⟩
    by_cases hlead : (x, y) = (j, k) ∨ (x, y) = (k, j)
    · simp only [hlead, ite_true]
      rcases hlead with h | h
      · rcases Prod.mk.inj h with ⟨hx, hy⟩
        rw [hx, hy]
        have hval : ∀ β : ℝ,
            π j * π k * Real.exp (β * (P j + P k - (P j + P k))) *
              ((V j - V k) * (P j - P k)) = -(π j * π k * d₂) := by
          intro β; dsimp [d₂]; simp; ring
        simp_rw [hval]
        exact tendsto_const_nhds
      · rcases Prod.mk.inj h with ⟨hx, hy⟩
        rw [hx, hy]
        have hval : ∀ β : ℝ,
            π k * π j * Real.exp (β * (P k + P j - (P j + P k))) *
              ((V k - V j) * (P k - P j)) = -(π j * π k * d₂) := by
          intro β
          have hzero : P k + P j - (P j + P k) = 0 := by ring
          rw [hzero, mul_zero, Real.exp_zero, mul_one]
          dsimp [d₂]
          ring
        simp_rw [hval]
        exact tendsto_const_nhds
    · simp only [hlead, ite_false]
      by_cases hxy : x = y
      · rw [hxy]
        simp
      · have hlt : P x + P y < P j + P k := by
          by_cases hxk : x = k
          · rw [hxk]
            have hyk : y ≠ k := fun h => hxy (hxk.trans h.symm)
            have hyj : y ≠ j := fun h => hlead (Or.inr (Prod.ext hxk h))
            linarith [hrunner y hyk hyj]
          · by_cases hyk : y = k
            · rw [hyk]
              have hxj : x ≠ j := fun h => hlead (Or.inl (Prod.ext h hyk))
              linarith [hrunner x hxk hxj]
            · have hxle : P x ≤ P j := by
                by_cases hxj : x = j
                · simp [hxj]
                · exact (hrunner x hxk hxj).le
              have hyle : P y ≤ P j := by
                by_cases hyj : y = j
                · simp [hyj]
                · exact (hrunner y hyk hyj).le
              linarith [hPjk]
        have hneg : 0 < P j + P k - (P x + P y) := sub_pos.mpr hlt
        have heq_exp : ∀ β : ℝ,
            Real.exp (β * (P x + P y - (P j + P k))) =
              Real.exp (-(β * (P j + P k - (P x + P y)))) := fun β => by congr 1; ring
        simp_rw [heq_exp]
        have h1 := ((tendsto_exp_mul_neg_const hneg).const_mul (π x * π y)).mul_const
          ((V x - V y) * (P x - P y))
        simpa [mul_assoc] using h1
  have htend_cov : Filter.Tendsto
      (fun β : ℝ => covNum π P V β / Real.exp (β * (P j + P k)))
      Filter.atTop (nhds (-(2 * π j * π k * d₂))) := by
    have hrew : ∀ β : ℝ,
        covNum π P V β / Real.exp (β * (P j + P k)) =
          ∑ p : ι × ι, π p.1 * π p.2 * Real.exp (β * (P p.1 + P p.2 - (P j + P k))) *
            ((V p.1 - V p.2) * (P p.1 - P p.2)) := by
      intro β
      symm
      rw [Fintype.sum_prod_type]
      unfold covNum weight
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun y _ => ?_
      have hexp : Real.exp (β * P x) * Real.exp (β * P y) / Real.exp (β * (P j + P k)) =
          Real.exp (β * (P x + P y - (P j + P k))) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      rw [← hexp]
      ring
    simp_rw [hrew]
    have hsum := tendsto_finset_sum_univ fun p => hterm_lim p
    have hpair_ne : (j, k) ≠ (k, j) := fun h => hjk (congrArg Prod.fst h)
    have hsum_val : (∑ p : ι × ι, if p = (j, k) ∨ p = (k, j) then -(π j * π k * d₂) else 0) =
        -(2 * π j * π k * d₂) := by
      let pairSet : Finset (ι × ι) := {(j, k), (k, j)}
      rw [← Finset.sum_subset (subset_univ pairSet) (fun p _ hp => by
        simp only [pairSet, mem_insert, mem_singleton, not_or] at hp
        simp [hp.1, hp.2])]
      simp [pairSet, hpair_ne]
      ring
    rwa [hsum_val] at hsum
  have hev_all : ∀ᶠ β in Filter.atTop,
      0 < β ∧ deriv (expectedTrueValue π P V) β < 0 ∧
      expectedTrueValue π P V β < expectedTrueValue π P V 0 ∧
      expectedTrueValue π P V β < V j := by
    have h1 := Filter.eventually_gt_atTop (0 : ℝ)
    have h2 : ∀ᶠ β in Filter.atTop, covNum π P V β / Real.exp (β * (P j + P k)) < 0 :=
      htend_cov.eventually (Iio_mem_nhds (by nlinarith [mul_pos (mul_pos (hπ.1 j) (hπ.1 k)) hd₂]))
    have h3 := htend_val.eventually (Iio_mem_nhds (hVk_mid.trans hm0))
    have h4 := htend_val.eventually (Iio_mem_nhds hVkj)
    filter_upwards [h1, h2, h3, h4] with β hβ hcn hv1 hv2
    refine ⟨hβ, ?_, hv1, hv2⟩
    have hZ : 0 < partition π P β := partition_pos hπ.1 P β
    rw [(expectedTrueValue_hasDerivAt hπ.isLaw P V β).deriv, cov_eq_covNum_div π P V β hZ.ne']
    have hnum_neg : covNum π P V β < 0 := by
      have hpos : 0 < Real.exp (β * (P j + P k)) := Real.exp_pos _
      have hmul := mul_neg_of_neg_of_pos hcn hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨B, hB⟩ := hev_all
  let β₀ := max 1 B
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨π, β₀, hπ, hβ₀_pos, hderiv0,
    fun β hβ => (hB β ((le_max_right 1 B).trans hβ)).2.1,
    fun β hβ => (hB β ((le_max_right 1 B).trans hβ)).2.2.1,
    fun β hβ => (hB β ((le_max_right 1 B).trans hβ)).2.2.2,
    htend_val⟩

/-! ## The converse. A strict interior peak forces a peak in three scores. -/

private theorem exp_line (x y : ℝ) : Real.exp y * (x-y+1) ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rwa [← Real.exp_add, add_sub_cancel] at h

private theorem exp_chord (t : ℝ) {x y z : ℝ} (u : x ≤ y) (v : y ≤ z) :
    (z-x)*Real.exp (t*y) ≤ (z-y)*Real.exp (t*x)+(y-x)*Real.exp (t*z) := by
  linarith only [mul_le_mul_of_nonneg_left (exp_line (t*x) (t*y)) (sub_nonneg.mpr v),
    mul_le_mul_of_nonneg_left (exp_line (t*z) (t*y)) (sub_nonneg.mpr u)]

/-- A positive mixture of the two outside tilts separates the interval of
sublevel scores from both tails. A tied interval uses the tangent at its point. -/
private theorem tilt_separator {a b l u : ℝ} (ha : a < 0) (hb : 0 < b) (lu : l ≤ u) :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧
      (∀ x, l ≤ x → x ≤ u → A * Real.exp (a*x)+B * Real.exp (b*x) ≤ K) ∧
      (∀ x, (x ≤ l ∨ u ≤ x) → K ≤ A * Real.exp (a*x)+B * Real.exp (b*x)) := by
  have apos : 0 < -a := neg_pos.mpr ha
  rcases lu.eq_or_lt with rfl|h
  · refine ⟨b*Real.exp (b*l),(-a)*Real.exp (a*l),
      b*Real.exp (b*l)*Real.exp (a*l)+(-a)*Real.exp (a*l)*Real.exp (b*l),
      by positivity, by positivity, ?_, ?_⟩
    · intro x p q
      rw [le_antisymm q p]
    · intro x _
      linarith only [mul_le_mul_of_nonneg_left (exp_line (a*x) (a*l))
        (show 0 ≤ b * Real.exp (b*l) by positivity),
        mul_le_mul_of_nonneg_left (exp_line (b*x) (b*l))
        (show 0 ≤ -a * Real.exp (a*l) by positivity)]
  let A := Real.exp (b*u) - Real.exp (b*l)
  let B := Real.exp (a*l) - Real.exp (a*u)
  have pa : 0 < A := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hb))
  have pb : 0 < B := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h ha))
  let F (x : ℝ) := A * Real.exp (a*x)+B * Real.exp (b*x)
  have eq : F l = F u := by unfold F A B; ring
  have chord (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z) :
      (z-x)*F y ≤ (z-y)*F x+(y-x)*F z := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (exp_chord a xy yz) pa.le,
      mul_le_mul_of_nonneg_left (exp_chord b xy yz) pb.le]
  refine ⟨A,B,F l,pa,pb,?_,?_⟩
  · intro x p q
    change F x ≤ F l
    have := chord l x u p q
    rw [← eq] at this
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith
  · intro x out
    change F l ≤ F x
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    rcases out with p|p
    · have := chord x l u p h.le
      rw [← eq] at this
      linarith
    · have := chord l u x h.le p
      rw [← eq] at this
      linarith

private theorem centered_tilt (π P V : ι → ℝ) (hπ : IsLaw π) (d b t : ℝ) :
    (∑ i, weight π P b i * (V i-t) * Real.exp ((d-b)*P i)) =
    partition π P d * (expectedTrueValue π P V d - t) := by
  unfold expectedTrueValue mean
  rw [mul_sub, mul_div_cancel₀ _ (partition_pos_of_law hπ P d).ne']
  unfold moment payoff partition
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold weight
  rw [show d*P i = b*P i+(d-b)*P i by ring, Real.exp_add]
  ring

/-- Zero prior weights and tied proxy scores are allowed. No regularity
argument or assumption about the number of stationary points is needed. -/
theorem peak_forces_three {π P V : ι → ℝ} (hπ : IsLaw π)
    {a b c : ℝ} (ab : a < b) (bc : b < c)
    (up : expectedTrueValue π P V a < expectedTrueValue π P V b)
    (down : expectedTrueValue π P V c < expectedTrueValue π P V b) :
    ∃ i j k, P i < P j ∧ P j < P k ∧ V i < V j ∧ V k < V j := by
  classical
  let t := expectedTrueValue π P V b
  let C (i : ι) := weight π P b i * (V i-t)
  have nonneg (i : ι) : 0 ≤ weight π P b i :=
    mul_nonneg (hπ.1 i) (Real.exp_pos _).le
  have low : (∑ i, C i * Real.exp ((a-b)*P i)) < 0 := by
    unfold C
    rw [centered_tilt π P V hπ]
    exact mul_neg_of_pos_of_neg (partition_pos_of_law hπ P a) (sub_neg.mpr up)
  have high : (∑ i, C i * Real.exp ((c-b)*P i)) < 0 := by
    unfold C
    rw [centered_tilt π P V hπ]
    exact mul_neg_of_pos_of_neg (partition_pos_of_law hπ P c) (sub_neg.mpr down)
  have zero : ∑ i, C i = 0 := by
    simpa [C,t] using centered_tilt π P V hπ b b t
  let s := univ.filter (fun i => V i < t)
  have ne : s.Nonempty := by
    by_contra no
    apply low.not_ge
    apply sum_nonneg
    intro i hi
    have hi' : t ≤ V i := le_of_not_gt fun lt => no ⟨i, mem_filter.mpr ⟨hi,lt⟩⟩
    exact mul_nonneg (mul_nonneg (nonneg i) (sub_nonneg.mpr hi')) (Real.exp_pos _).le
  obtain ⟨i,mi,left⟩ := s.exists_min_image P ne
  obtain ⟨k,mk,right⟩ := s.exists_max_image P ne
  obtain ⟨A,B,K,ap,bp,inside,outside⟩ := tilt_separator (sub_neg.mpr ab)
    (sub_pos.mpr bc) (left k mk)
  by_contra no
  have pos : 0 ≤ ∑ j, C j *
      (A * Real.exp ((a-b)*P j)+B * Real.exp ((c-b)*P j)-K) := by
    apply sum_nonneg
    intro j hj
    rcases lt_trichotomy (V j) t with lt|eq|gt
    · have mj : j ∈ s := mem_filter.mpr ⟨hj,lt⟩
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (nonneg j) (sub_nonpos.mpr lt.le))
        (sub_nonpos.mpr (inside _ (left j mj) (right j mj)))
    · simp [C,eq]
    · have out : P j ≤ P i ∨ P k ≤ P j := by
        by_contra! mid
        exact no ⟨i,j,k,mid.1,mid.2,lt_trans (mem_filter.mp mi).2 gt,
          lt_trans (mem_filter.mp mk).2 gt⟩
      exact mul_nonneg (mul_nonneg (nonneg j) (sub_nonneg.mpr gt.le))
        (sub_nonneg.mpr (outside _ out))
  have h : 0 ≤ A * (∑ i, C i * Real.exp ((a-b)*P i)) +
      B * (∑ i, C i * Real.exp ((c-b)*P i)) - K * ∑ i, C i := by
    apply pos.trans
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact le_of_eq (sum_congr rfl (fun _ _ => by ring))
  rw [zero,mul_zero,sub_zero] at h
  exact (add_neg (mul_neg_of_pos_of_neg ap low) (mul_neg_of_pos_of_neg bp high)).not_ge h

theorem peak_iff_three (P V : ι → ℝ) :
    (∃ (π : ι → ℝ) (a b c : ℝ), IsLaw π ∧ 0 ≤ a ∧ a < b ∧ b < c ∧
      expectedTrueValue π P V a < expectedTrueValue π P V b ∧
      expectedTrueValue π P V c < expectedTrueValue π P V b) ↔
    ∃ i j k, P i < P j ∧ P j < P k ∧ V i < V j ∧ V k < V j := by
  constructor
  · rintro ⟨π,a,b,c,hπ,_,ab,bc,up,down⟩
    exact peak_forces_three hπ ab bc up down
  · rintro ⟨i,j,k,p,q,r,s⟩
    obtain ⟨_,π,b,c,hπ,hb,hc,_,_,gain,drop,_⟩ := nonmonotone_three_point_reverses p q r s
    exact ⟨π,0,b,c,hπ.isLaw,le_rfl,hb,hc,gain,drop.trans gain⟩

end Goodhart

/-! ## Part 2: General Strongly Lumpable Markov Chains and Causal Emergence -/

section Lumpable

open DDF.Foundations.InformationAndCoding
open DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum

/-- A finite Markov transition kernel on an arbitrary finite state space `X`. -/
@[ext] structure MarkovKernel (X : Type*) [Fintype X] where
  row : X → X → ℝ
  stochastic : ∀ x, IsProbabilityOn univ (row x)

namespace MarkovKernel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Uniform intervention distribution on a finite state space `X`. -/
def uniformLaw (X : Type*) [Fintype X] : X → ℝ := uniformMass (univ : Finset X)

@[simp] theorem uniformLaw_apply (x : X) :
    uniformLaw X x = (Fintype.card X : ℝ)⁻¹ := by
  simp [uniformLaw, uniformMass]

theorem uniformLaw_isProb [Nonempty X] : IsProbabilityOn univ (uniformLaw X) :=
  uniformMass_isProbabilityOn univ_nonempty

/-- One-step output marginal when the input is drawn from intervention law `p`. -/
def output (T : MarkovKernel X) (p : X → ℝ) : X → ℝ :=
  secondMarginal (channelJoint p T.row)

theorem output_apply (T : MarkovKernel X) (p : X → ℝ) (x' : X) :
    T.output p x' = ∑ x, p x * T.row x x' := rfl

theorem output_isProb (T : MarkovKernel X) {p : X → ℝ} (hp : IsProbabilityOn univ p) :
    IsProbabilityOn univ (T.output p) :=
  secondMarginal_isProbabilityOn (channelJoint_isProbabilityOn hp T.stochastic)

/-- Input marginal of the one-step channel joint table equals the intervention law `p`. -/
theorem firstMarginal_channel (T : MarkovKernel X) (p : X → ℝ) :
    firstMarginal (channelJoint p T.row) = p := by
  funext x
  simp [firstMarginal, channelJoint, ← Finset.mul_sum, (T.stochastic x).2]

/-- Mutual information in bits transmitted by `T` under intervention law `p`. -/
def info (T : MarkovKernel X) (p : X → ℝ) : ℝ :=
  mutualInformation (channelJoint p T.row)

/-- Effective information (mutual information under the uniform intervention). -/
def EI (T : MarkovKernel X) : ℝ :=
  T.info (uniformLaw X)

/-- Forward chain rule for `MarkovKernel.info`. -/
theorem info_eq (T : MarkovKernel X) (p : X → ℝ) :
    T.info p = entropy univ (T.output p) - ∑ x, p x * entropy univ (T.row x) := by
  have hj : entropy univ (channelJoint p T.row) =
      entropy univ p + ∑ x, p x * entropy univ (T.row x) := by
    simp only [entropy, Fintype.sum_prod_type, channelJoint, entropyTerm_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      fun x => (T.stochastic x).2, one_mul]
  unfold info mutualInformation conditionalEntropy
  rw [firstMarginal_channel, hj]
  unfold output
  ring

/-- Convert a `MarkovKernel X` to the `Law X`-valued kernel representation of
`CoarseGrainingVariationalFreeEnergyMinimum`. -/
def toLawKernel (T : MarkovKernel X) (x : X) : Law X :=
  ⟨T.row x, T.stochastic x⟩

/-- Identity Markov kernel on a finite space `X`. -/
def idKernel (X : Type*) [Fintype X] [DecidableEq X] : MarkovKernel X where
  row x y := if y = x then 1 else 0
  stochastic x := (pointMass_isProbabilityOn_iff ..).2 (mem_univ x)

/-- Embed an ordinal `Transition n` from `EmergentDownwardCausationInformationMeasure`
as a `MarkovKernel (Fin n)`. -/
def ofTransition {n : ℕ}
    (T : DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.Transition n) :
    MarkovKernel (Fin n) where
  row := T.row
  stochastic := T.stochastic

theorem ofTransition_info {n : ℕ}
    (T : DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.Transition n)
    (p : Fin n → ℝ) :
    (ofTransition T).info p =
      DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.information T p := rfl

theorem ofTransition_ei {n : ℕ}
    (T : DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.Transition n) :
    (ofTransition T).EI =
      DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.EI T := rfl

end MarkovKernel

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Strong lumpability (Kemeny-Snell): the projected one-step distribution
`push f (T.row x)` depends on `x` only through `f x` and equals `T_macro.row (f x)`. -/
def StronglyLumpable (f : X → Y) (T : MarkovKernel X) (T_macro : MarkovKernel Y) : Prop :=
  ∀ x y', push f (T.row x) y' = T_macro.row (f x) y'

/-- The canonical coarse Markov kernel induced by uniform-in-fiber lifting,
matching Hoel's coarse-graining construction and `CoarseGrainingVariationalFreeEnergyMinimum.lift`. -/
def coarseKernel (f : X → Y) (hf : Function.Surjective f) (T : MarkovKernel X) :
    MarkovKernel Y where
  row y := push f (T.output (lift f (fun y' => if y' = y then 1 else 0)))
  stochastic y :=
    push_law f (T.output_isProb (lift_law f hf ((pointMass_isProbabilityOn_iff ..).2 (mem_univ y))))

/-- Under strong lumpability, pushing forward the micro output equals applying the
macro kernel to the pushed-forward input distribution. -/
theorem push_output_of_stronglyLumpable {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro) (p : X → ℝ) :
    push f (T.output p) = T_macro.output (push f p) := by
  funext y'
  calc
    push f (T.output p) y'
        = ∑ x' ∈ fiber f y', ∑ x, p x * T.row x x' := rfl
    _ = ∑ x, p x * push f (T.row x) y' := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]; rfl
    _ = ∑ x, p x * T_macro.row (f x) y' :=
        sum_congr rfl fun x _ => by rw [hlump x y']
    _ = ∑ y, ∑ x ∈ fiber f y, p x * T_macro.row (f x) y' :=
        (sum_fiberwise univ f _).symm
    _ = ∑ y, push f p y * T_macro.row y y' := by
        refine sum_congr rfl fun y _ => ?_
        calc
          ∑ x ∈ fiber f y, p x * T_macro.row (f x) y'
              = ∑ x ∈ fiber f y, p x * T_macro.row y y' :=
            sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]
          _ = (∑ x ∈ fiber f y, p x) * T_macro.row y y' := (sum_mul ..).symm
          _ = push f p y * T_macro.row y y' := rfl

/-- Strong lumpability uniquely determines the macro kernel as `coarseKernel f hf T`. -/
theorem stronglyLumpable_eq_coarseKernel {f : X → Y} (hf : Function.Surjective f)
    {T : MarkovKernel X} {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro) :
    T_macro = coarseKernel f hf T := by
  ext y y'
  change T_macro.row y y' = push f (T.output (lift f (fun b => if b = y then 1 else 0))) y'
  rw [push_output_of_stronglyLumpable hlump, push_lift f hf]
  unfold MarkovKernel.output secondMarginal channelJoint
  simp [ite_mul]

/-- On ordinal grainings, `coarseKernel` coincides with `Graining.coarse`. -/
theorem coarseKernel_ofTransition_eq {n m : ℕ}
    (c : DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.Graining n m)
    (T : DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.Transition n) :
    coarseKernel c.label c.onto (MarkovKernel.ofTransition T) =
      MarkovKernel.ofTransition (c.coarse T) := by
  ext a b
  change push c.label ((MarkovKernel.ofTransition T).output
      (lift c.label (fun y' => if y' = a then 1 else 0))) b =
    c.push (DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.output T (c.within a)) b
  have hl : lift c.label (fun y' => if y' = a then 1 else 0) = c.within a := by
    rw [lift_eq_graining_lift]
    funext x
    simp [DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.Graining.lift,
      ite_mul]
  rw [hl]
  rfl

/-- Conditional distribution on `X` given that `f x = y` (zero outside the fiber
and zero if the fiber carries zero probability). -/
def condOnFiber (f : X → Y) (r : X → ℝ) (y : Y) (x : X) : ℝ :=
  if f x = y then r x / push f r y else 0

omit [Fintype Y] in
theorem condOnFiber_isProb (f : X → Y) {r : X → ℝ} (hr : IsProbabilityOn univ r)
    {y : Y} (hy : 0 < push f r y) :
    IsProbabilityOn univ (condOnFiber f r y) := by
  refine ⟨fun x _ => ?_, ?_⟩
  · dsimp [condOnFiber]
    split_ifs
    · exact div_nonneg (hr.1 x (mem_univ _)) hy.le
    · exact le_rfl
  · simp only [condOnFiber, ← sum_filter]
    change (∑ x ∈ fiber f y, r x / push f r y) = 1
    rw [← sum_div]
    exact div_self hy.ne'

/-- Exact entropy grouping (chain rule) along the fibers of `f : X → Y`. -/
theorem entropy_eq_push_add_condOnFiber (f : X → Y) {r : X → ℝ} (hr : IsProbabilityOn univ r) :
    entropy univ r =
      entropy univ (push f r) + ∑ y, push f r y * entropy univ (condOnFiber f r y) := by
  have hfiber : entropy univ r = ∑ y, ∑ x ∈ fiber f y, entropyTerm (r x) :=
    (sum_fiberwise univ f (fun x => entropyTerm (r x))).symm
  rw [hfiber, entropy, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hpy_nn : 0 ≤ push f r y := sum_nonneg fun x _ => hr.1 x (mem_univ _)
  rcases hpy_nn.eq_or_lt with hzero | hpos
  · have hrx0 : ∀ x ∈ fiber f y, r x = 0 := fun x hx =>
      (sum_eq_zero_iff_of_nonneg (fun z _ => hr.1 z (mem_univ _))).mp hzero.symm x hx
    rw [← hzero, zero_mul, add_zero]
    simp only [entropyTerm, Real.negMulLog_zero, zero_div]
    exact sum_eq_zero fun x hx => by simp [hrx0 x hx]
  · have hcond_ent : entropy univ (condOnFiber f r y) =
        ∑ x ∈ fiber f y, entropyTerm (r x / push f r y) := by
      unfold entropy condOnFiber
      rw [← sum_subset (subset_univ (fiber f y)) (fun x _ hx => by
        simp [mem_fiber.not.mp hx, entropyTerm])]
      exact sum_congr rfl fun x hx => by simp [mem_fiber.mp hx]
    rw [hcond_ent]
    have hterm : ∀ x ∈ fiber f y,
        entropyTerm (r x) =
          (r x / push f r y) * entropyTerm (push f r y) +
          push f r y * entropyTerm (r x / push f r y) := by
      intro x _
      have hfac : r x = push f r y * (r x / push f r y) := by
        field_simp [hpos.ne']
      conv_lhs => rw [hfac]
      exact entropyTerm_mul (push f r y) (r x / push f r y)
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_div]
    change (push f r y / push f r y) * entropyTerm (push f r y) + _ = _
    rw [div_self hpos.ne', one_mul]

/-- Conditional joint distribution of `(X_0, X_1)` given the next macro state `Y_1 = y'`. -/
def fiberCondJoint (f : X → Y) (T : MarkovKernel X) (T_macro : MarkovKernel Y)
    (p : X → ℝ) (y' : Y) (z : X × X) : ℝ :=
  if f z.2 = y' then p z.1 * T.row z.1 z.2 / T_macro.output (push f p) y' else 0

/-- Output-weighted conditional micro-channel mutual information `I(X_0; X_1 | Y_1)`. -/
def conditionalMicroInfo (f : X → Y) (T : MarkovKernel X) (T_macro : MarkovKernel Y)
    (p : X → ℝ) : ℝ :=
  ∑ y', T_macro.output (push f p) y' *
    mutualInformation (fiberCondJoint f T T_macro p y')

theorem fiberCondJoint_firstMarginal {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    (p : X → ℝ) (y' : Y) (x : X) :
    firstMarginal (fiberCondJoint f T T_macro p y') x =
      p x * T_macro.row (f x) y' / T_macro.output (push f p) y' := by
  unfold firstMarginal fiberCondJoint
  rw [← sum_filter]
  change (∑ x' ∈ fiber f y', p x * T.row x x' / T_macro.output (push f p) y') = _
  rw [← sum_div, ← mul_sum]
  change p x * push f (T.row x) y' / _ = _
  rw [hlump x y']

theorem fiberCondJoint_secondMarginal {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    (p : X → ℝ) (y' : Y) (x' : X) :
    secondMarginal (fiberCondJoint f T T_macro p y') x' =
      condOnFiber f (T.output p) y' x' := by
  unfold secondMarginal fiberCondJoint condOnFiber
  rw [push_output_of_stronglyLumpable hlump p]
  by_cases hfx : f x' = y'
  · simp only [hfx, ite_true, ← sum_div]
    rfl
  · simp [hfx]

theorem fiberCondJoint_isProb {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p : X → ℝ} (hp : IsProbabilityOn univ p)
    {y' : Y} (hy' : 0 < T_macro.output (push f p) y') :
    IsProbabilityOn univ (fiberCondJoint f T T_macro p y') := by
  refine ⟨fun z _ => ?_, ?_⟩
  · dsimp [fiberCondJoint]
    split_ifs
    · exact div_nonneg (mul_nonneg (hp.1 z.1 (mem_univ _)) ((T.stochastic z.1).1 z.2 (mem_univ _)))
        hy'.le
    · exact le_rfl
  · have hsum : (∑ z : X × X, fiberCondJoint f T T_macro p y' z) =
        ∑ x', secondMarginal (fiberCondJoint f T T_macro p y') x' := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    rw [hsum]
    simp_rw [fiberCondJoint_secondMarginal hlump p y']
    have hy_push : 0 < push f (T.output p) y' := by
      rwa [push_output_of_stronglyLumpable hlump p]
    exact (condOnFiber_isProb f (T.output_isProb hp) hy_push).2

theorem conditionalMicroInfo_nonneg {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p : X → ℝ} (hp : IsProbabilityOn univ p) :
    0 ≤ conditionalMicroInfo f T T_macro p := by
  unfold conditionalMicroInfo
  refine sum_nonneg fun y' _ => ?_
  have hq : 0 ≤ T_macro.output (push f p) y' :=
    (T_macro.output_isProb (push_law f hp)).1 y' (mem_univ _)
  rcases hq.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · exact mul_nonneg hpos.le (mutualInformation_nonneg (fiberCondJoint_isProb hlump hp hpos))

/-- Exact per-output entropy decomposition for `fiberCondJoint`. -/
private theorem fiberCondJoint_term_identity {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p : X → ℝ} (hp : IsProbabilityOn univ p) (y' : Y) :
    T_macro.output (push f p) y' * mutualInformation (fiberCondJoint f T T_macro p y') =
      T_macro.output (push f p) y' * entropy univ (condOnFiber f (T.output p) y') -
        ∑ x, p x * T_macro.row (f x) y' * entropy univ (condOnFiber f (T.row x) y') := by
  have hq_nn : 0 ≤ T_macro.output (push f p) y' :=
    (T_macro.output_isProb (push_law f hp)).1 y' (mem_univ _)
  rcases hq_nn.eq_or_lt with hzero | hpos
  · have hzero' : T_macro.output (push f p) y' = 0 := hzero.symm
    have hsum0 : (∑ x, p x * T_macro.row (f x) y') = 0 := by
      have hcomm := congrFun (push_output_of_stronglyLumpable hlump p) y'
      have h1 : push f (T.output p) y' = ∑ x, p x * T_macro.row (f x) y' := by
        calc
          push f (T.output p) y' = ∑ x' ∈ fiber f y', ∑ x, p x * T.row x x' := rfl
          _ = ∑ x, p x * push f (T.row x) y' := by
              rw [Finset.sum_comm]; exact sum_congr rfl fun x _ => by rw [← mul_sum]; rfl
          _ = ∑ x, p x * T_macro.row (f x) y' := sum_congr rfl fun x _ => by rw [hlump x y']
      linarith
    have hterm0 : ∀ x : X, p x * T_macro.row (f x) y' = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg fun z _ =>
        mul_nonneg (hp.1 z (mem_univ _)) ((T_macro.stochastic (f z)).1 y' (mem_univ _))).mp
        hsum0 x (mem_univ _)
    simp only [hzero', zero_mul, zero_sub]
    symm
    exact neg_eq_zero.mpr (sum_eq_zero fun x _ => by simp [hterm0 x])
  · have hj_eq : ∀ x x' : X,
        fiberCondJoint f T T_macro p y' (x, x') =
          firstMarginal (fiberCondJoint f T T_macro p y') x * condOnFiber f (T.row x) y' x' := by
      intro x x'
      rw [fiberCondJoint_firstMarginal hlump p y' x]
      unfold fiberCondJoint condOnFiber
      by_cases hfx : f x' = y'
      · simp only [hfx, ite_true]
        have htm_nn : 0 ≤ T_macro.row (f x) y' := (T_macro.stochastic (f x)).1 y' (mem_univ _)
        rcases htm_nn.eq_or_lt with ht0 | htpos
        · have hpush0 : push f (T.row x) y' = 0 := by rw [hlump x y', ← ht0]
          have htx0 : T.row x x' = 0 :=
            (sum_eq_zero_iff_of_nonneg fun z _ => (T.stochastic x).1 z (mem_univ _)).mp
              hpush0 x' (mem_fiber.mpr hfx)
          simp [← ht0, htx0]
        · rw [hlump x y']
          field_simp [htpos.ne', hpos.ne']
      · simp [hfx]
    have hent_joint : entropy univ (fiberCondJoint f T T_macro p y') =
        entropy univ (firstMarginal (fiberCondJoint f T T_macro p y')) +
          ∑ x, firstMarginal (fiberCondJoint f T T_macro p y') x *
            entropy univ (condOnFiber f (T.row x) y') := by
      unfold entropy
      rw [Fintype.sum_prod_type]
      simp_rw [hj_eq]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hu_nn : 0 ≤ firstMarginal (fiberCondJoint f T T_macro p y') x := by
        rw [fiberCondJoint_firstMarginal hlump p y' x]
        exact div_nonneg (mul_nonneg (hp.1 x (mem_univ _))
          ((T_macro.stochastic (f x)).1 y' (mem_univ _))) hpos.le
      rcases hu_nn.eq_or_lt with huz | hupos
      · have huz' : firstMarginal (fiberCondJoint f T T_macro p y') x = 0 := huz.symm
        simp [huz', entropyTerm]
      · have htpos : 0 < push f (T.row x) y' := by
          rw [hlump x y']
          have hprod : 0 < p x * T_macro.row (f x) y' := by
            rw [fiberCondJoint_firstMarginal hlump p y' x, div_pos_iff_of_pos_right hpos] at hupos
            exact hupos
          exact pos_of_mul_pos_right hprod (hp.1 x (mem_univ _))
        have hcond_sum : (∑ x', condOnFiber f (T.row x) y' x') = 1 :=
          (condOnFiber_isProb f (T.stochastic x) htpos).2
        simp only [entropyTerm_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hcond_sum, one_mul]
    have hsec : secondMarginal (fiberCondJoint f T T_macro p y') =
        condOnFiber f (T.output p) y' :=
      funext (fiberCondJoint_secondMarginal hlump p y')
    have hmi : mutualInformation (fiberCondJoint f T T_macro p y') =
        entropy univ (condOnFiber f (T.output p) y') -
          ∑ x, firstMarginal (fiberCondJoint f T T_macro p y') x *
            entropy univ (condOnFiber f (T.row x) y') := by
      unfold mutualInformation conditionalEntropy
      rw [hent_joint, hsec]
      ring
    rw [hmi, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [fiberCondJoint_firstMarginal hlump p y' x]
    field_simp [hpos.ne']

/-- **General Matched-Intervention Decomposition for Strongly Lumpable Chains:**
For any strongly lumpable Markov chain `(T, T_macro)` and any micro intervention
law `p`, micro mutual information equals macro mutual information under the
induced macro law `push f p` plus the nonnegative conditional micro-channel
information `conditionalMicroInfo f T T_macro p`. -/
theorem lumpable_matched_info_decomposition {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p : X → ℝ} (hp : IsProbabilityOn univ p) :
    T.info p = T_macro.info (push f p) + conditionalMicroInfo f T T_macro p := by
  rw [T.info_eq p, T_macro.info_eq (push f p)]
  rw [entropy_eq_push_add_condOnFiber f (T.output_isProb hp),
    push_output_of_stronglyLumpable hlump p]
  have hrows : (∑ x, p x * entropy univ (T.row x)) =
      (∑ y, push f p y * entropy univ (T_macro.row y)) +
      ∑ y', ∑ x, p x * T_macro.row (f x) y' * entropy univ (condOnFiber f (T.row x) y') := by
    have hrow_each : ∀ x : X,
        p x * entropy univ (T.row x) =
          p x * entropy univ (T_macro.row (f x)) +
          ∑ y', p x * T_macro.row (f x) y' * entropy univ (condOnFiber f (T.row x) y') := by
      intro x
      rw [entropy_eq_push_add_condOnFiber f (T.stochastic x)]
      have hpr : push f (T.row x) = T_macro.row (f x) := funext (hlump x)
      rw [hpr, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun y' _ => by ring
    simp_rw [hrow_each, sum_add_distrib]
    congr 1
    · rw [← sum_fiberwise univ f (fun x => p x * entropy univ (T_macro.row (f x)))]
      refine sum_congr rfl fun y _ => ?_
      calc
        ∑ x ∈ fiber f y, p x * entropy univ (T_macro.row (f x))
            = ∑ x ∈ fiber f y, p x * entropy univ (T_macro.row y) :=
          sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]
        _ = push f p y * entropy univ (T_macro.row y) := (sum_mul ..).symm
    · exact Finset.sum_comm
  rw [hrows]
  unfold conditionalMicroInfo
  simp_rw [fiberCondJoint_term_identity hlump hp, sum_sub_distrib]
  ring

/-- **Theorem 2A (General Matched-Interventions No-Emergence Law):**
Whenever the micro intervention `p_X` induces the macro marginal `p_Y`
(`push f p_X = p_Y`), macro mutual information never exceeds micro mutual
information, with exact deficit `-conditionalMicroInfo f T T_macro p_X`. -/
theorem lumpable_matched_interventions_nonpositive_gain {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p_X : X → ℝ} (hp : IsProbabilityOn univ p_X) {p_Y : Y → ℝ} (hmatch : push f p_X = p_Y) :
    T_macro.info p_Y - T.info p_X = -conditionalMicroInfo f T T_macro p_X ∧
      T_macro.info p_Y ≤ T.info p_X := by
  have hdec := lumpable_matched_info_decomposition hlump hp
  rw [hmatch] at hdec
  have hnn := conditionalMicroInfo_nonneg hlump hp
  exact ⟨by linarith, by linarith⟩

/-- **Exact Zero-Gap Characterization under Matched Interventions:**
Micro and macro mutual information agree under a matched intervention `p` if and
only if `X_0` and `X_1` are conditionally independent given `Y_1 = y'` for every
reachable next macro state `y'`. -/
theorem lumpable_matched_zero_gap_iff {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p : X → ℝ} (hp : IsProbabilityOn univ p) :
    T.info p = T_macro.info (push f p) ↔
      ∀ y', 0 < T_macro.output (push f p) y' →
        ∀ x x', f x' = y' →
          p x * T.row x x' * T_macro.output (push f p) y' =
            p x * T_macro.row (f x) y' * T.output p x' := by
  rw [lumpable_matched_info_decomposition hlump hp, add_eq_left]
  unfold conditionalMicroInfo
  have hterm_nn : ∀ y' ∈ (univ : Finset Y),
      0 ≤ T_macro.output (push f p) y' *
        mutualInformation (fiberCondJoint f T T_macro p y') := by
    intro y' _
    have hq := (T_macro.output_isProb (push_law f hp)).1 y' (mem_univ _)
    rcases hq.eq_or_lt with hz | hpos
    · simp [← hz]
    · exact mul_nonneg hpos.le (mutualInformation_nonneg (fiberCondJoint_isProb hlump hp hpos))
  rw [sum_eq_zero_iff_of_nonneg hterm_nn]
  constructor
  · intro h y' hy' x x' hfx
    have hprod := h y' (mem_univ _)
    have hmi0 : mutualInformation (fiberCondJoint f T T_macro p y') = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hy'.ne'
    have hind := (mutualInformation_eq_zero_iff (fiberCondJoint_isProb hlump hp hy')).mp hmi0 (x, x')
    rw [fiberCondJoint_firstMarginal hlump p y' x,
      fiberCondJoint_secondMarginal hlump p y' x'] at hind
    simp only [fiberCondJoint, condOnFiber, hfx, ite_true,
      push_output_of_stronglyLumpable hlump p] at hind
    have hmul := congrArg (fun t => t * (T_macro.output (push f p) y' ^ 2)) hind
    field_simp [hy'.ne'] at hmul
    linarith
  · intro h y' _
    have hq := (T_macro.output_isProb (push_law f hp)).1 y' (mem_univ _)
    rcases hq.eq_or_lt with hz | hy'
    · simp [← hz]
    · apply mul_eq_zero_of_right
      rw [mutualInformation_eq_zero_iff (fiberCondJoint_isProb hlump hp hy')]
      rintro ⟨x, x'⟩
      rw [fiberCondJoint_firstMarginal hlump p y' x,
        fiberCondJoint_secondMarginal hlump p y' x']
      unfold fiberCondJoint condOnFiber
      rw [push_output_of_stronglyLumpable hlump p]
      by_cases hfx : f x' = y'
      · simp only [hfx, ite_true]
        have heq := h y' hy' x x' hfx
        field_simp [hy'.ne']
        linarith
      · simp [hfx]

/-- **General Two-Law Mutual Information Difference Formula:**
For any macro intervention law `q_Y` and any micro intervention law `p_X`,
the macro-minus-micro mutual information gap splits into the macro intervention
reweighting shift minus the nonnegative conditional micro-channel information. -/
theorem lumpable_general_info_gain_formula {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    {p_X : X → ℝ} (hp : IsProbabilityOn univ p_X) (q_Y : Y → ℝ) :
    T_macro.info q_Y - T.info p_X =
      (T_macro.info q_Y - T_macro.info (push f p_X)) -
        conditionalMicroInfo f T T_macro p_X := by
  rw [lumpable_matched_info_decomposition hlump hp]
  ring

/-- **Theorem 2B (General Lumpable Effective-Information Gain Identity):**
For any strongly lumpable Markov chain `(T, T_macro)` on nonempty finite spaces,
Hoel's uniform-intervention effective-information gain equals the macro
reweighting shift from the size-biased label law `push f (uniformLaw X)` to
`uniformLaw Y`, minus the nonnegative conditional micro-channel information. -/
theorem lumpable_ei_gain_formula [Nonempty X] {f : X → Y} {T : MarkovKernel X}
    {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro) :
    T_macro.EI - T.EI =
      (T_macro.info (MarkovKernel.uniformLaw Y) -
        T_macro.info (push f (MarkovKernel.uniformLaw X))) -
      conditionalMicroInfo f T T_macro (MarkovKernel.uniformLaw X) :=
  lumpable_general_info_gain_formula hlump MarkovKernel.uniformLaw_isProb
    (MarkovKernel.uniformLaw Y)

/-- On any balanced coarse-graining (all fibers of equal size), uniform micro
interventions induce the uniform macro law, so effective information can never
increase under strong lumpability. -/
theorem lumpable_balanced_nonpositive_ei_gain [Nonempty X] [Nonempty Y] {f : X → Y}
    {T : MarkovKernel X} {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    (hbal : ∀ y : Y, (fiber f y).card * Fintype.card Y = Fintype.card X) :
    T_macro.EI ≤ T.EI := by
  have hpush_eq : push f (MarkovKernel.uniformLaw X) = MarkovKernel.uniformLaw Y := by
    funext y
    simp only [push, MarkovKernel.uniformLaw_apply, sum_const, nsmul_eq_mul]
    have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Y)
    have hby : ((fiber f y).card : ℝ) * (Fintype.card Y : ℝ) = (Fintype.card X : ℝ) := by
      exact_mod_cast hbal y
    field_simp [hX, hY]
    linarith
  have hgain := lumpable_ei_gain_formula hlump
  rw [hpush_eq, sub_self, zero_sub] at hgain
  have hnn := conditionalMicroInfo_nonneg hlump (MarkovKernel.uniformLaw_isProb (X := X))
  linarith

/-- **Reweighting Necessity Law:**
Strict uniform-intervention causal emergence (`T.EI < T_macro.EI`) on a strongly
lumpable chain implies both strictly positive macro intervention reweighting and
unequal fiber sizes. -/
theorem lumpable_strict_ei_gain_implies_reweighting [Nonempty X] [Nonempty Y] {f : X → Y}
    {T : MarkovKernel X} {T_macro : MarkovKernel Y} (hlump : StronglyLumpable f T T_macro)
    (hgain : T.EI < T_macro.EI) :
    T_macro.info (push f (MarkovKernel.uniformLaw X)) < T_macro.info (MarkovKernel.uniformLaw Y) ∧
    push f (MarkovKernel.uniformLaw X) ≠ MarkovKernel.uniformLaw Y ∧
    ∃ y : Y, (fiber f y).card * Fintype.card Y ≠ Fintype.card X := by
  have hform := lumpable_ei_gain_formula hlump
  have hnn := conditionalMicroInfo_nonneg hlump (MarkovKernel.uniformLaw_isProb (X := X))
  have hrew : T_macro.info (push f (MarkovKernel.uniformLaw X)) <
      T_macro.info (MarkovKernel.uniformLaw Y) := by linarith
  have hne : push f (MarkovKernel.uniformLaw X) ≠ MarkovKernel.uniformLaw Y := by
    intro heq
    rw [heq] at hrew
    exact lt_irrefl _ hrew
  have hunbal : ∃ y : Y, (fiber f y).card * Fintype.card Y ≠ Fintype.card X := by
    by_contra hbal
    push Not at hbal
    exact hgain.not_ge (lumpable_balanced_nonpositive_ei_gain hlump hbal)
  exact ⟨hrew, hne, hunbal⟩

/-- If a micro kernel factors through `T_macro` and a landing distribution `ν y'`
supported on each output fiber `fiber f y'`, then it is strongly lumpable and
carries zero conditional micro-channel information for every intervention `p`. -/
theorem factorized_kernel_stronglyLumpable_and_zero_microInfo
    {f : X → Y} (T_macro : MarkovKernel Y) (ν : Y → X → ℝ)
    (hν_prob : ∀ y', IsProbabilityOn univ (ν y'))
    (hν_supp : ∀ y' x', f x' ≠ y' → ν y' x' = 0) :
    ∃ T : MarkovKernel X,
      (∀ x x', T.row x x' = T_macro.row (f x) (f x') * ν (f x') x') ∧
      StronglyLumpable f T T_macro ∧
      (∀ p : X → ℝ, IsProbabilityOn univ p →
        conditionalMicroInfo f T T_macro p = 0 ∧ T.info p = T_macro.info (push f p)) := by
  have hsum_fiber : ∀ y' : Y, ∑ x' ∈ fiber f y', ν y' x' = 1 := by
    intro y'
    rw [← (hν_prob y').2]
    exact sum_subset (subset_univ _) fun x' _ hx' => hν_supp y' x' (mem_fiber.not.mp hx')
  let T : MarkovKernel X :=
    { row := fun x x' => T_macro.row (f x) (f x') * ν (f x') x'
      stochastic := fun x => by
        refine ⟨fun x' _ => mul_nonneg ((T_macro.stochastic (f x)).1 _ (mem_univ _))
          ((hν_prob (f x')).1 x' (mem_univ _)), ?_⟩
        rw [← sum_fiberwise univ f]
        calc
          ∑ y', ∑ x' ∈ fiber f y', T_macro.row (f x) (f x') * ν (f x') x'
              = ∑ y', T_macro.row (f x) y' * ∑ x' ∈ fiber f y', ν y' x' := by
            refine sum_congr rfl fun y' _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun x' hx' => by rw [mem_fiber.mp hx']
          _ = ∑ y', T_macro.row (f x) y' := by simp_rw [hsum_fiber, mul_one]
          _ = 1 := (T_macro.stochastic (f x)).2 }
  have hlump : StronglyLumpable f T T_macro := by
    intro x y'
    change (∑ x' ∈ fiber f y', T_macro.row (f x) (f x') * ν (f x') x') = T_macro.row (f x) y'
    calc
      ∑ x' ∈ fiber f y', T_macro.row (f x) (f x') * ν (f x') x'
          = T_macro.row (f x) y' * ∑ x' ∈ fiber f y', ν y' x' := by
        rw [mul_sum]
        exact sum_congr rfl fun x' hx' => by rw [mem_fiber.mp hx']
      _ = T_macro.row (f x) y' := by rw [hsum_fiber, mul_one]
  refine ⟨T, fun _ _ => rfl, hlump, fun p hp => ?_⟩
  have hinfo : T.info p = T_macro.info (push f p) := by
    rw [lumpable_matched_zero_gap_iff hlump hp]
    intro y' _ x x' hfx
    have hout : T.output p x' = T_macro.output (push f p) y' * ν y' x' := by
      calc
        T.output p x' = ∑ z, p z * (T_macro.row (f z) y' * ν y' x') := by
          unfold MarkovKernel.output secondMarginal channelJoint
          exact sum_congr rfl fun z _ => by simp [T, hfx]
        _ = (∑ z, p z * T_macro.row (f z) y') * ν y' x' := by
          rw [sum_mul]
          exact sum_congr rfl fun z _ => by ring
        _ = T_macro.output (push f p) y' * ν y' x' := by
          congr 1
          rw [← sum_fiberwise univ f]
          refine sum_congr rfl fun y _ => ?_
          calc
            ∑ z ∈ fiber f y, p z * T_macro.row (f z) y'
                = ∑ z ∈ fiber f y, p z * T_macro.row y y' :=
              sum_congr rfl fun z hz => by rw [mem_fiber.mp hz]
            _ = push f p y * T_macro.row y y' := (sum_mul ..).symm
    rw [hout]
    change p x * (T_macro.row (f x) (f x') * ν (f x') x') * T_macro.output (push f p) y' = _
    rw [hfx]
    ring
  have hdec := lumpable_matched_info_decomposition hlump hp
  exact ⟨by linarith, hinfo⟩

/-- **Bridge to `CoarseGrainingVariationalFreeEnergyMinimum`:**
For any action-indexed family of strongly lumpable Markov kernels, matched
initial laws yield zero total variation distance between micro-generated and
macro-generated label traces for every adaptive history policy and every horizon. -/
theorem stronglyLumpable_trace_tv_eq_zero {U : Type*} [Fintype U]
    (f : X → Y) (K : U → MarkovKernel X) (L : U → MarkovKernel Y)
    (hlump : ∀ u, StronglyLumpable f (K u) (L u))
    (π : Policy Y U) (p : Law X) (q : Law Y) (hinit : p.project f = q) (t : ℕ) :
    tv (traceLaw f (fun u => (K u).toLawKernel) π p t)
       (traceLaw id (fun u => (L u).toLawKernel) π q t) = 0 := by
  have hle := adaptive_macro_trace_tv_le f
    (fun u => (K u).toLawKernel) (fun u => (L u).toLawKernel) π p q hinit
    (ε := 0) (by norm_num) (fun u x => by
      have heq : ((K u).toLawKernel x).project f = (L u).toLawKernel (f x) := by
        ext y'
        exact hlump u x y'
      rw [heq, tv_eq_one_sub_overlap, overlap_self, sub_self]) t
  have hnn : 0 ≤ tv (traceLaw f (fun u => (K u).toLawKernel) π p t)
      (traceLaw id (fun u => (L u).toLawKernel) π q t) := by
    unfold tv
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hrhs : (1 : ℝ) - (1 - 0) ^ t = 0 := by simp
  linarith

end Lumpable

/-! ## Part 3: Concrete Non-Vacuous Witnesses -/

section GoodhartWitnesses

open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift

/-- Concrete two-policy proxy and value scores that are comonotone (`P false < P true`,
`V false < V true`). -/
def twoPolicyProxy : Bool → ℝ := fun b => if b then 1 else 0
def twoPolicyValue : Bool → ℝ := fun b => if b then 2 else 0

theorem twoPolicy_proxyOrderConsistent :
    ProxyOrderConsistent twoPolicyProxy twoPolicyValue := by
  intro i j hlt
  cases i <;> cases j <;> simp [twoPolicyProxy, twoPolicyValue] at hlt ⊢
  linarith

/-- Concrete two-policy witness: every strictly positive prior yields a globally
monotone expected true value, with explicit evaluation at the uniform prior. -/
theorem twoPolicy_monotone_witness :
    (∀ π : Bool → ℝ, IsStrictPrior π →
      Monotone (expectedTrueValue π twoPolicyProxy twoPolicyValue)) ∧
    expectedTrueValue (fun _ => (1 / 2 : ℝ)) twoPolicyProxy twoPolicyValue 0 = 1 ∧
    expectedTrueValue (fun _ => (1 / 2 : ℝ)) twoPolicyProxy twoPolicyValue (Real.log 3) = 3 / 2 := by
  refine ⟨(goodhart_monotone_for_all_priors_iff_proxy_order_consistent
      twoPolicyProxy twoPolicyValue).mpr twoPolicy_proxyOrderConsistent, ?_, ?_⟩
  · unfold expectedTrueValue mean moment payoff partition weight
    simp [twoPolicyProxy, twoPolicyValue]
  · unfold expectedTrueValue mean moment payoff partition weight
    simp [twoPolicyProxy, twoPolicyValue, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num

/-- Concrete three-policy Goodhart reversal witness on `Fin 3` with explicit
strict prior `(2/3, 1/6, 1/6)` and explicit turning pressure `β₀ = log 2`. -/
def threePolicyPrior : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
def threePolicyProxy : Fin 3 → ℝ := ![0, 1, 2]
def threePolicyValue : Fin 3 → ℝ := ![0, 1, 0]

theorem threePolicyPrior_isStrict : IsStrictPrior threePolicyPrior := by
  refine ⟨fun i => by fin_cases i <;> norm_num [threePolicyPrior], ?_⟩
  norm_num [threePolicyPrior, Fin.sum_univ_three]

theorem threePolicy_reversal_witness :
    IsStrictPrior threePolicyPrior ∧
    0 < Real.log 2 ∧
    0 < deriv (expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue) 0 ∧
    deriv (expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue) (Real.log 4) < 0 ∧
    expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue 0 = 1 / 6 ∧
    expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue (Real.log 2) = 1 / 5 ∧
    expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue (Real.log 4) = 1 / 6 ∧
    (∀ β, Real.log 2 < β →
      deriv (expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue) β < 0) ∧
    Filter.Tendsto (expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue)
      Filter.atTop (nhds 0) := by
  have hscale_mean : ∀ β : ℝ,
      expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue β =
        ThreePolicy.value 2 1 β := by
    intro β
    have hπeq : threePolicyPrior = fun i => ThreePolicy.mass 2 1 i / 6 := by
      funext i; fin_cases i <;> norm_num [threePolicyPrior, ThreePolicy.mass]
    have hpeq : threePolicyProxy = ThreePolicy.score := by
      funext i; fin_cases i <;> norm_num [threePolicyProxy, ThreePolicy.score, proxy,
        ThreePolicy.truth, ThreePolicy.gap]
    have hveq : threePolicyValue = ThreePolicy.truth := by
      funext i; fin_cases i <;> norm_num [threePolicyValue, ThreePolicy.truth]
    rw [expectedTrueValue, hπeq, hpeq, hveq, mean_scale _ _ _ (by norm_num : (6 : ℝ) ≠ 0)]
    rfl
  have hfun : expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue =
      ThreePolicy.value 2 1 := funext hscale_mean
  have hderiv : ∀ β : ℝ,
      deriv (expectedTrueValue threePolicyPrior threePolicyProxy threePolicyValue) β =
        ThreePolicy.response 2 1 β := by
    intro β
    rw [hfun]
    exact (ThreePolicy.value_hasDerivAt (by norm_num) zero_lt_one β).deriv
  obtain ⟨hr0, hv0, hv2, hv4⟩ := ThreePolicy.concrete_landscape
  refine ⟨threePolicyPrior_isStrict, Real.log_pos (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hderiv, hr0]; norm_num
  · rw [hderiv]
    exact (ThreePolicy.response_neg_iff (by norm_num) zero_lt_one _).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  · rw [hfun, hv0]
  · rw [hfun, hv2]
  · rw [hfun, hv4]
  · intro β hβ
    rw [hderiv]
    exact (ThreePolicy.response_neg_iff (by norm_num) zero_lt_one β).mpr hβ
  · rw [hfun]
    exact ThreePolicy.value_tendsto_zero 2 zero_lt_one

end GoodhartWitnesses

section LumpableWitnesses

open DDF.Foundations.InformationAndCoding
open DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum

/-! ### Concrete nontrivial non-identity 4-state-to-2-state lumpable Markov chain

The macro chain is the noisy binary symmetric channel with flip rate `1/4`
(strictly non-identity), while the micro chain splits label `1` into three
micro states `{1, 2, 3}` with landing law `(1/2, 1/4, 1/4)`. -/

namespace FourToTwoNoisyLumpable

def label : Fin 4 → Fin 2 := fun x => if x = 0 then 0 else 1

theorem label_surjective : Function.Surjective label := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Nontrivial noisy binary symmetric macro kernel with flip rate `1/4`. -/
def macroKernel : MarkovKernel (Fin 2) where
  row y y' := if y = y' then 3 / 4 else 1 / 4
  stochastic y := by
    refine ⟨fun y' _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
    fin_cases y <;> norm_num [Fin.sum_univ_two]

/-- Landing distribution inside each output fiber of `label`. -/
def landing (y' : Fin 2) (x' : Fin 4) : ℝ :=
  if y' = 0 then (if x' = 0 then 1 else 0)
  else (if x' = 0 then 0 else if x' = 1 then 1 / 2 else 1 / 4)

theorem landing_isProb (y' : Fin 2) : IsProbabilityOn univ (landing y') := by
  refine ⟨fun x' _ => ?_, ?_⟩
  · fin_cases y' <;> fin_cases x' <;> norm_num [landing]
  · fin_cases y' <;> norm_num [landing, Fin.sum_univ_four]

theorem landing_supp (y' : Fin 2) (x' : Fin 4) (h : label x' ≠ y') : landing y' x' = 0 := by
  fin_cases y' <;> fin_cases x' <;> simp_all [label, landing]

/-- Strictly positive 4-state micro Markov kernel factoring through `macroKernel`
and `landing`. -/
def microKernel : MarkovKernel (Fin 4) where
  row x x' := macroKernel.row (label x) (label x') * landing (label x') x'
  stochastic x := by
    refine ⟨fun x' _ => mul_nonneg ((macroKernel.stochastic _).1 _ (mem_univ _))
      ((landing_isProb _).1 _ (mem_univ _)), ?_⟩
    fin_cases x <;> norm_num [macroKernel, label, landing, Fin.sum_univ_four]

theorem micro_stronglyLumpable : StronglyLumpable label microKernel macroKernel := by
  intro x y'
  fin_cases x <;> fin_cases y' <;>
    simp [push, fiber, sum_filter, microKernel, macroKernel, label, landing,
      Fin.sum_univ_four] <;> norm_num

theorem macro_ne_identity : macroKernel ≠ MarkovKernel.idKernel (Fin 2) := by
  intro h
  have h01 := congrFun (congrFun (congrArg MarkovKernel.row h) 0) 1
  norm_num [macroKernel, MarkovKernel.idKernel] at h01

theorem micro_entry_pos (x x' : Fin 4) : 0 < microKernel.row x x' := by
  fin_cases x <;> fin_cases x' <;> norm_num [microKernel, macroKernel, label, landing]

theorem matched_interventions_zero_gap {p : Fin 4 → ℝ} (hp : IsProbabilityOn univ p) :
    conditionalMicroInfo label microKernel macroKernel p = 0 ∧
    microKernel.info p = macroKernel.info (push label p) := by
  obtain ⟨T, hrow, hlump, hzero⟩ :=
    factorized_kernel_stronglyLumpable_and_zero_microInfo macroKernel landing
      landing_isProb landing_supp
  have hTeq : T = microKernel := by
    ext x x'; exact hrow x x'
  subst hTeq
  exact hzero p hp

private theorem entropy_fin2 {p : Fin 2 → ℝ} (h : ∑ y, p y = 1) :
    entropy univ p = binaryEntropy (p 0) := by
  rw [Fin.sum_univ_two] at h
  rw [entropy, Fin.sum_univ_two, binaryEntropy_eq, show 1 - p 0 = p 1 by linarith]

theorem macroKernel_row_entropy (y : Fin 2) :
    entropy univ (macroKernel.row y) = binaryEntropy (1 / 4) := by
  have h := entropy_fin2 (macroKernel.stochastic y).2
  fin_cases y
  · rw [h]
    have hsym : binaryEntropy (3 / 4 : ℝ) = binaryEntropy (1 / 4) := by
      rw [binaryEntropy_eq, binaryEntropy_eq]; norm_num; ring
    simpa [macroKernel] using hsym
  · simpa [macroKernel] using h

theorem macroKernel_EI : macroKernel.EI = 1 - binaryEntropy (1 / 4) := by
  rw [MarkovKernel.EI, MarkovKernel.info_eq]
  have hout : macroKernel.output (MarkovKernel.uniformLaw (Fin 2)) = fun _ => 1 / 2 := by
    funext y'
    fin_cases y' <;>
      norm_num [MarkovKernel.output, secondMarginal, channelJoint, macroKernel, Fin.sum_univ_two]
  rw [hout, entropy_fin2 (by norm_num [Fin.sum_univ_two]), binaryEntropy_half]
  simp_rw [macroKernel_row_entropy, ← sum_mul]
  rw [(MarkovKernel.uniformLaw_isProb (X := Fin 2)).2, one_mul]

theorem push_uniform_values :
    push label (MarkovKernel.uniformLaw (Fin 4)) = ![1 / 4, 3 / 4] := by
  funext y
  fin_cases y
  · rw [push, fiber, sum_filter]
    simp [MarkovKernel.uniformLaw_apply, label]
  · rw [push, fiber, sum_filter]
    simp [MarkovKernel.uniformLaw_apply, label, Fin.sum_univ_four]
    norm_num

theorem microKernel_EI : microKernel.EI = binaryEntropy (3 / 8) - binaryEntropy (1 / 4) := by
  rw [MarkovKernel.EI, (matched_interventions_zero_gap (MarkovKernel.uniformLaw_isProb (X := Fin 4))).2,
    push_uniform_values, macroKernel.info_eq]
  have hout : macroKernel.output ![1 / 4, 3 / 4] = ![3 / 8, 5 / 8] := by
    funext y'
    fin_cases y' <;>
      norm_num [MarkovKernel.output, secondMarginal, channelJoint, macroKernel, Fin.sum_univ_two]
  rw [hout, entropy_fin2 (by norm_num [Fin.sum_univ_two])]
  simp only [Matrix.cons_val_zero]
  simp_rw [macroKernel_row_entropy, ← sum_mul]
  norm_num [Fin.sum_univ_two]

theorem exact_ei_gain : macroKernel.EI - microKernel.EI = 1 - binaryEntropy (3 / 8) := by
  rw [macroKernel_EI, microKernel_EI]
  ring

theorem strict_ei_gain : microKernel.EI < macroKernel.EI := by
  rw [← sub_pos, exact_ei_gain, sub_pos, binaryEntropy,
    div_lt_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_lt_log_two.mpr (by norm_num)

theorem microKernel_EI_pos : 0 < microKernel.EI := by
  rw [MarkovKernel.EI,
    (matched_interventions_zero_gap (MarkovKernel.uniformLaw_isProb (X := Fin 4))).2]
  have hj := channelJoint_isProbabilityOn
    (push_law label (MarkovKernel.uniformLaw_isProb (X := Fin 4))) macroKernel.stochastic
  have hnn : 0 ≤ macroKernel.info (push label (MarkovKernel.uniformLaw (Fin 4))) :=
    mutualInformation_nonneg hj
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
  have hind := (mutualInformation_eq_zero_iff hj).mp h0 (0, 0)
  rw [macroKernel.firstMarginal_channel] at hind
  change push label (MarkovKernel.uniformLaw (Fin 4)) 0 * macroKernel.row 0 0 =
    push label (MarkovKernel.uniformLaw (Fin 4)) 0 *
      macroKernel.output (push label (MarkovKernel.uniformLaw (Fin 4))) 0 at hind
  rw [push_uniform_values] at hind
  norm_num [MarkovKernel.output, secondMarginal, channelJoint, macroKernel,
    Fin.sum_univ_two] at hind

end FourToTwoNoisyLumpable

end LumpableWitnesses

/-! ## Part 4: Master Unification Theorem -/

/-- **Master Theorem (General Goodhart Monotonicity and Lumpable Causal Emergence):**
Unifies:
1. The exact `iff` characterization of global Goodhart monotonicity across all
   strictly positive priors on an arbitrary finite policy space;
2. The sharp cardinality boundary (`|ι| ≤ 2` forbids reversals, whereas any
   three-point interior value peak produces a strict rise-then-collapse reversal);
3. The general lumpable Markov-chain causal-emergence identity, matched-intervention
   no-emergence law, and reweighting necessity theorem;
4. Concrete non-vacuous witnesses for all three regimes, including a strictly
   positive non-identity 4-to-2 lumpable noisy Markov chain. -/
theorem general_goodhart_and_lumpable_emergence_master :
    (∀ (ι : Type) [Fintype ι] (P V : ι → ℝ),
      ((∀ π : ι → ℝ, IsStrictPrior π → Monotone (expectedTrueValue π P V)) ↔
        ProxyOrderConsistent P V)) ∧
    (∀ (ι : Type) [Fintype ι] (_ : Fintype.card ι ≤ 2) (π P V : ι → ℝ),
      DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift.IsLaw π →
      Monotone (expectedTrueValue π P V) ∨ Antitone (expectedTrueValue π P V)) ∧
    (∀ (ι : Type) [Fintype ι] (P V : ι → ℝ) (i j k : ι),
      P i < P j → P j < P k → V i < V j → V k < V j →
      3 ≤ Fintype.card ι ∧
      ∃ (π : ι → ℝ) (β_peak β_drop : ℝ),
        IsStrictPrior π ∧ 0 < β_peak ∧ β_peak < β_drop ∧
        0 < deriv (expectedTrueValue π P V) 0 ∧
        deriv (expectedTrueValue π P V) β_drop < 0 ∧
        expectedTrueValue π P V 0 < expectedTrueValue π P V β_peak ∧
        expectedTrueValue π P V β_drop < expectedTrueValue π P V 0 ∧
        ¬ Monotone (expectedTrueValue π P V) ∧ ¬ Antitone (expectedTrueValue π P V)) ∧
    (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y]
      (f : X → Y) (T : MarkovKernel X) (T_macro : MarkovKernel Y),
      StronglyLumpable f T T_macro →
      (T_macro.EI - T.EI =
        (T_macro.info (MarkovKernel.uniformLaw Y) -
          T_macro.info (DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum.push f
            (MarkovKernel.uniformLaw X))) -
        conditionalMicroInfo f T T_macro (MarkovKernel.uniformLaw X)) ∧
      (∀ (p_X : X → ℝ) (p_Y : Y → ℝ),
        DDF.Foundations.InformationAndCoding.IsProbabilityOn univ p_X →
        DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum.push f p_X = p_Y →
        T_macro.info p_Y ≤ T.info p_X) ∧
      (T.EI < T_macro.EI →
        ∃ y : Y,
          (DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum.fiber f y).card *
            Fintype.card Y ≠ Fintype.card X)) ∧
    (FourToTwoNoisyLumpable.macroKernel ≠ MarkovKernel.idKernel (Fin 2) ∧
      StronglyLumpable FourToTwoNoisyLumpable.label
        FourToTwoNoisyLumpable.microKernel FourToTwoNoisyLumpable.macroKernel ∧
      0 < FourToTwoNoisyLumpable.microKernel.EI ∧
      FourToTwoNoisyLumpable.microKernel.EI < FourToTwoNoisyLumpable.macroKernel.EI ∧
      FourToTwoNoisyLumpable.macroKernel.EI - FourToTwoNoisyLumpable.microKernel.EI =
        1 - DDF.Foundations.InformationAndCoding.binaryEntropy (3 / 8)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ P V
    exact goodhart_monotone_for_all_priors_iff_proxy_order_consistent P V
  · intro ι _ hcard π P V hπ
    exact no_reversal_on_card_le_two hcard hπ P V
  · intro ι _ P V i j k hPij hPjk hVij hVkj
    obtain ⟨hcard3, π, βp, βd, hπ, hbp, hbpd, hd0, hdd, hgain, hdrop, _, hnm, hna⟩ :=
      nonmonotone_three_point_reverses hPij hPjk hVij hVkj
    exact ⟨hcard3, π, βp, βd, hπ, hbp, hbpd, hd0, hdd, hgain, hdrop, hnm, hna⟩
  · intro X Y _ _ _ _ _ f T T_macro hlump
    refine ⟨lumpable_ei_gain_formula hlump,
      fun p_X p_Y hp hmatch => (lumpable_matched_interventions_nonpositive_gain hlump hp hmatch).2,
      fun hgain => (lumpable_strict_ei_gain_implies_reweighting hlump hgain).2.2⟩
  · exact ⟨FourToTwoNoisyLumpable.macro_ne_identity,
      FourToTwoNoisyLumpable.micro_stronglyLumpable,
      FourToTwoNoisyLumpable.microKernel_EI_pos,
      FourToTwoNoisyLumpable.strict_ei_gain,
      FourToTwoNoisyLumpable.exact_ei_gain⟩

end

end DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence

/- Compile-time axiom firewall verifying every local theorem depends only on
the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
run_cmd do
  let locals := (← Lean.getEnv).constants.map₂
  let master :=
    ``DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence.general_goodhart_and_lumpable_emergence_master
  unless locals.contains master do
    throwError "Missing master theorem in the local environment"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in locals.toList do
    if info.isTheorem then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on disallowed axiom {dep}"
      count := count + 1
  Lean.logInfo m!"Checked the transitive foundations of {count} local theorems."
