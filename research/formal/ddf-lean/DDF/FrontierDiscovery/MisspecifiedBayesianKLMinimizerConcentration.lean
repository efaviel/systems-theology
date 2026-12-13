import DDF.Interop.MathlibKLDataProcessing
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.StrongLaw

/-!
# Bayesian concentration under finite model misspecification

The empirical frequencies determine the likelihood of each observed prefix.
The limiting log evidence of a nonempty set is the largest expected log score
among its members. Subtracting the log evidence of the whole family cancels
the entropy of the data law and gives an exact difference of KL minima.
-/

namespace DDF.FrontierDiscovery.MisspecifiedBayesianKLMinimizerConcentration

open Finset Filter MeasureTheory ProbabilityTheory
open DDF.Foundations.InformationAndCoding DDF.Interop.MathlibKLDataProcessing
open scoped Topology BigOperators

noncomputable section

variable {m k : ℕ}

/-- The data law can assign zero mass to any number of symbols. -/
abbrev Law (k : ℕ) := {p : Fin k → ℝ // IsProbabilityOn univ p}

/-- Positive predictive laws and positive prior weights. A common scaling of
the priors cancels in the posterior. -/
structure Family (m k : ℕ) where
  Q : Fin m → Fin k → ℝ
  positive : ∀ i x, 0 < Q i x
  normalized : ∀ i, ∑ x, Q i x = 1
  prior : Fin m → ℝ
  prior_pos : ∀ i, 0 < prior i

/-- Relative entropy in nats, with a zero contribution from a null atom. -/
def kl (P : Law k) (q : Fin k → ℝ) : ℝ := ∑ x, P.val x * Real.log (P.val x / q x)

def logScore (p q : Fin k → ℝ) : ℝ := ∑ x, p x * Real.log (q x)

private theorem kl_eq_score_sub (P : Law k) (M : Family m k) (i : Fin m) :
    kl P (M.Q i) = logScore P.val P.val - logScore P.val (M.Q i) := by
  rw [kl, logScore, logScore, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P.val x = 0
  · simp [hx]
  · rw [Real.log_div hx (M.positive i x).ne', mul_sub]

/-- The finite sum agrees with the measure-theoretic relative entropy. -/
theorem kl_as_measure_divergence (P : Law k) (M : Family m k) (i : Fin m) :
    InformationTheory.klDiv (discreteMeasure P.property)
      (discreteMeasure (p := M.Q i) ⟨fun x _ ↦ (M.positive i x).le, M.normalized i⟩) =
      ENNReal.ofReal (kl P (M.Q i)) :=
  klDiv_eq_ofReal_sum _ _ (fun x _ _ ↦ M.positive i x)

def minimizers (P : Law k) (M : Family m k) : Finset (Fin m) :=
  univ.filter fun i ↦ ∀ j, kl P (M.Q i) ≤ kl P (M.Q j)

def minKL (P : Law k) (M : Family m k) (s : Finset (Fin m)) (hs : s.Nonempty) : ℝ :=
  s.inf' hs fun i ↦ kl P (M.Q i)

/-- Prior times likelihood, expressed in terms of a frequency vector. -/
def weight (M : Family m k) (p : Fin k → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  M.prior i * Real.exp (n * logScore p (M.Q i))

def posterior (M : Family m k) (p : Fin k → ℝ) (n : ℕ) (s : Finset (Fin m)) : ℝ :=
  (∑ i ∈ s, weight M p n i) / ∑ i, weight M p n i

private theorem weight_pos (M : Family m k) (p : Fin k → ℝ) (n : ℕ) (i : Fin m) :
    0 < weight M p n i := mul_pos (M.prior_pos i) (Real.exp_pos _)

/-- Relative frequency in the first n observations, indexed from zero. -/
def frequency (obs : ℕ → Fin k) (n : ℕ) (x : Fin k) : ℝ :=
  (∑ t ∈ range n, if obs t = x then (1 : ℝ) else 0) / n

/-- On observed counts the exponential score is exactly the ordinary product likelihood. -/
theorem weight_frequency (M : Family m k) (obs : ℕ → Fin k) (n : ℕ) (i : Fin m) :
    weight M (frequency obs n) n i = M.prior i * ∏ t ∈ range n, M.Q i (obs t) := by
  cases n with
  | zero => simp [weight]
  | succ n =>
    unfold weight
    congr 1
    rw [← Real.exp_log (Finset.prod_pos (s := range (n+1)) (fun t _ ↦ M.positive i (obs t)))]
    congr 1
    rw [Real.log_prod (fun t _ ↦ (M.positive i (obs t)).ne')]
    simp only [logScore, frequency, Finset.mul_sum]
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp_rw [← mul_assoc, mul_div_cancel₀ _ hn, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp

private theorem weight_log_limit (P : Law k) (M : Family m k) (p : ℕ → Fin k → ℝ)
    (hp : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (P.val x))) (i : Fin m) :
    Tendsto (fun n ↦ Real.log (weight M (p n) n i) / n) atTop (𝓝 (logScore P.val (M.Q i))) := by
  have hscore : Tendsto (fun n ↦ logScore (p n) (M.Q i)) atTop (𝓝 (logScore P.val (M.Q i))) :=
    tendsto_finsetSum _ fun x _ ↦ (hp x).mul_const _
  have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (M.prior i))).add hscore
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [weight, Real.log_mul (M.prior_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp

/-- A finite sum of positive weights has the rate of its largest term, even
when the maximizing index changes with the sample size. -/
private theorem log_sum_limit {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ℕ → ι → ℝ) (hw : ∀ n i, 0 < w n i) (a : ι → ℝ)
    (ha : ∀ i, Tendsto (fun n : ℕ ↦ Real.log (w n i) / n) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ Real.log (∑ i ∈ s, w n i) / n) atTop (𝓝 (s.sup' hs a)) := by
  let topRate := fun n : ℕ ↦ s.sup' hs (fun i ↦ Real.log (w n i) / n)
  have htop : Tendsto topRate atTop (𝓝 (s.sup' hs a)) :=
    Tendsto.finset_sup'_nhds_apply hs fun i _ ↦ ha i
  have hbounds : ∀ᶠ n : ℕ in atTop,
      topRate n ≤ Real.log (∑ i ∈ s, w n i) / n ∧
      Real.log (∑ i ∈ s, w n i) / n ≤ topRate n + Real.log s.card / n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨j, hj, heq⟩ := s.exists_mem_eq_sup' hs (fun i ↦ Real.log (w n i) / n)
    have hmax (i) (hi : i ∈ s) : w n i ≤ w n j := by
      apply (Real.log_le_log_iff (hw n i) (hw n j)).mp
      apply (div_le_div_iff_of_pos_right hn').mp
      exact heq ▸ s.le_sup' (fun i ↦ Real.log (w n i) / n) hi
    have hsum : 0 < ∑ i ∈ s, w n i := Finset.sum_pos (fun i _ ↦ hw n i) hs
    have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    have hu : ∑ i ∈ s, w n i ≤ (s.card : ℝ) * w n j := by
      simpa using sum_le_sum hmax
    dsimp only [topRate]
    rw [heq]
    constructor
    · exact div_le_div_of_nonneg_right
        (Real.log_le_log (hw n j) (single_le_sum (fun i _ ↦ (hw n i).le) hj)) hn'.le
    · have hlog := Real.log_le_log hsum hu
      rw [Real.log_mul hc.ne' (hw n j).ne', add_comm] at hlog
      simpa [add_div] using div_le_div_of_nonneg_right hlog hn'.le
  apply htop.squeeze' _ (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  simpa using htop.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log s.card))

private theorem evidence_log_limit (P : Law k) (M : Family m k) (p : ℕ → Fin k → ℝ)
    (hp : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (P.val x)))
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    Tendsto (fun n ↦ Real.log (∑ i ∈ s, weight M (p n) n i) / n) atTop
      (𝓝 (logScore P.val P.val - minKL P M s hs)) := by
  have h := log_sum_limit s hs (fun n ↦ weight M (p n) n)
    (fun n ↦ weight_pos M (p n) n) _ (weight_log_limit P M p hp)
  suffices s.sup' hs (fun i ↦ logScore P.val (M.Q i)) = logScore P.val P.val - minKL P M s hs by
    rwa [← this]
  obtain ⟨j, hj, heq⟩ := s.exists_mem_eq_inf' hs (fun i ↦ kl P (M.Q i))
  unfold minKL
  rw [heq, kl_eq_score_sub, sub_sub_cancel]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_)
    (s.le_sup' (fun i ↦ logScore P.val (M.Q i)) hj)
  have hle := s.inf'_le (fun i ↦ kl P (M.Q i)) hi
  rw [heq, kl_eq_score_sub, kl_eq_score_sub] at hle
  linarith

variable [NeZero m]

private theorem posterior_pos (M : Family m k) (p : Fin k → ℝ) (n : ℕ)
    {s : Finset (Fin m)} (hs : s.Nonempty) : 0 < posterior M p n s :=
  div_pos (Finset.sum_pos (fun i _ ↦ weight_pos M p n i) hs)
    (Finset.sum_pos (fun i _ ↦ weight_pos M p n i) univ_nonempty)

/-- In a finite prefix, the log posterior odds accumulate the observed
log likelihood ratios on top of the initial log odds. -/
theorem log_posterior_odds_prefix (M : Family m k) (obs : ℕ → Fin k) (n : ℕ) (i j : Fin m) :
    Real.log (posterior M (frequency obs n) n {i} / posterior M (frequency obs n) n {j}) =
      Real.log (M.prior i / M.prior j) +
        ∑ t ∈ range n, (Real.log (M.Q i (obs t)) - Real.log (M.Q j (obs t))) := by
  have htotal := Finset.sum_pos (fun a _ ↦ weight_pos M (frequency obs n) n a) univ_nonempty
  have hw (a : Fin m) : Real.log (weight M (frequency obs n) n a) =
      Real.log (M.prior a) + ∑ t ∈ range n, Real.log (M.Q a (obs t)) := by
    rw [weight_frequency, Real.log_mul (M.prior_pos a).ne'
      (Finset.prod_pos (fun t _ ↦ M.positive a (obs t))).ne',
      Real.log_prod (fun t _ ↦ (M.positive a (obs t)).ne')]
  simp only [posterior, sum_singleton, div_div_div_cancel_right₀ htotal.ne']
  rw [Real.log_div (weight_pos _ _ _ _).ne' (weight_pos _ _ _ _).ne', hw, hw,
    Real.log_div (M.prior_pos i).ne' (M.prior_pos j).ne', sum_sub_distrib]
  ring

/-- The log posterior rate of any nonempty group is its excess minimum KL, negated. -/
theorem posterior_log_rate (P : Law k) (M : Family m k) (p : ℕ → Fin k → ℝ)
    (hp : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (P.val x)))
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    Tendsto (fun n ↦ Real.log (posterior M (p n) n s) / n) atTop
      (𝓝 (-(minKL P M s hs - minKL P M univ univ_nonempty))) := by
  have h := (evidence_log_limit P M p hp s hs).sub (evidence_log_limit P M p hp univ univ_nonempty)
  convert h using 1
  · funext n
    rw [posterior, Real.log_div (Finset.sum_pos (fun i _ ↦ weight_pos M (p n) n i) hs).ne'
      (Finset.sum_pos (fun i _ ↦ weight_pos M (p n) n i) univ_nonempty).ne', sub_div]
  · congr 1
    ring

/-- The per-observation log odds for two candidates converge to their signed KL difference. -/
theorem posterior_log_odds_rate (P : Law k) (M : Family m k) (p : ℕ → Fin k → ℝ)
    (hp : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (P.val x))) (i j : Fin m) :
    Tendsto (fun n ↦ Real.log (posterior M (p n) n {i} / posterior M (p n) n {j}) / n)
      atTop (𝓝 (kl P (M.Q j) - kl P (M.Q i))) := by
  have h := (posterior_log_rate P M p hp {i} (singleton_nonempty i)).sub
    (posterior_log_rate P M p hp {j} (singleton_nonempty j))
  simp only [minKL, inf'_singleton] at h
  convert h using 1
  · funext n
    rw [Real.log_div (posterior_pos M (p n) n (singleton_nonempty i)).ne'
      (posterior_pos M (p n) n (singleton_nonempty j)).ne', sub_div]
  · congr 1
    ring

/-- Finiteness turns exclusion from the minimizer set into a strictly positive KL gap. -/
theorem kl_gap_pos (P : Law k) (M : Family m k) (hs : (minimizers P M)ᶜ.Nonempty) :
    0 < minKL P M (minimizers P M)ᶜ hs - minKL P M univ univ_nonempty := by
  obtain ⟨j, hj, heq⟩ := (minimizers P M)ᶜ.exists_mem_eq_inf' hs (fun i ↦ kl P (M.Q i))
  have hbad : ¬ ∀ i, kl P (M.Q j) ≤ kl P (M.Q i) := by simpa [minimizers] using hj
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  unfold minKL
  rw [heq, sub_pos]
  exact (univ.inf'_le _ (mem_univ i)).trans_lt hi

/-- Simultaneous concentration and exact exponential rate along any convergent
frequency path. If the whole pool ties, its posterior already equals one. -/
theorem posterior_mass_on_kl_minimizers (P : Law k) (M : Family m k) (p : ℕ → Fin k → ℝ)
    (hp : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (P.val x))) :
    Tendsto (fun n ↦ posterior M (p n) n (minimizers P M)) atTop (𝓝 1) ∧
    ∀ hs : (minimizers P M)ᶜ.Nonempty,
      let rate := -(minKL P M (minimizers P M)ᶜ hs - minKL P M univ univ_nonempty)
      rate < 0 ∧ Tendsto (fun n ↦ Real.log (posterior M (p n) n (minimizers P M)ᶜ) / n)
        atTop (𝓝 rate) := by
  have hrate (hs : (minimizers P M)ᶜ.Nonempty) :=
    posterior_log_rate P M p hp _ hs
  refine ⟨?_, fun hs ↦ ⟨neg_lt_zero.mpr (kl_gap_pos P M hs), hrate hs⟩⟩
  let s := minimizers P M
  have htotal (n : ℕ) : 0 < ∑ i, weight M (p n) n i :=
    Finset.sum_pos (fun i _ ↦ weight_pos M (p n) n i) univ_nonempty
  have hzero : Tendsto (fun n ↦ posterior M (p n) n sᶜ) atTop (𝓝 0) := by
    by_cases hs : sᶜ.Nonempty
    · have hlog := (hrate hs).neg_mul_atTop (neg_lt_zero.mpr (kl_gap_pos P M hs))
          (tendsto_natCast_atTop_atTop (R := ℝ))
      have hl : Tendsto (fun n ↦ Real.log (posterior M (p n) n sᶜ)) atTop atBot := by
        apply hlog.congr'
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
      have hpos (n : ℕ) : 0 < posterior M (p n) n sᶜ :=
        posterior_pos M (p n) n hs
      simpa [Function.comp_def, Real.exp_log (hpos _)] using Real.tendsto_exp_atBot.comp hl
    · simp [posterior, Finset.not_nonempty_iff_eq_empty.mp hs]
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hzero
  rw [sub_zero] at h
  apply h.congr
  intro n
  change 1 - posterior M (p n) n sᶜ = posterior M (p n) n s
  unfold posterior
  field_simp [(htotal n).ne']
  linarith [s.sum_add_sum_compl (weight M (p n) n)]

/-- Independent coordinates, each with the prescribed finite data law. -/
def iidLaw (P : Law k) : Measure (ℕ → Fin k) :=
  Measure.infinitePi fun _ : ℕ ↦ discreteMeasure P.property

instance (P : Law k) : IsProbabilityMeasure (iidLaw P) := by unfold iidLaw; infer_instance

/-- Apply the real strong law to each symbol indicator on the same event. -/
theorem frequency_iid (P : Law k) : ∀ᵐ obs ∂iidLaw P, ∀ x,
    Tendsto (fun n ↦ frequency obs n x) atTop (𝓝 (P.val x)) := by
  rw [ae_all_iff]
  intro x
  let f : Fin k → ℝ := fun y ↦ if y = x then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  have hm (i : ℕ) : HasLaw (fun obs : ℕ → Fin k ↦ obs i)
      (discreteMeasure P.property) (iidLaw P) :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ discreteMeasure P.property)
    (X := fun _ ↦ f) (fun _ ↦ hf)
  have hfint : Integrable f (discreteMeasure P.property) := Integrable.of_finite
  have h := strong_law_ae_real (μ := iidLaw P) (fun i obs ↦ f (obs i))
    ((hm 0).integrable_comp hfint) (fun _ _ hij ↦ hi.indepFun hij)
    (fun i ↦ ((hm i).identDistrib (hm 0)).comp hf)
  have hmean : ∫ obs, f (obs 0) ∂iidLaw P = P.val x := calc
    _ = ∫ y, f y ∂discreteMeasure P.property := (hm 0).integral_comp hf.aestronglyMeasurable
    _ = _ := by rw [integral_fintype hfint]; simp [f, smul_eq_mul]
  rw [hmean] at h
  exact h

/-- Almost surely under arbitrary iid data, the posterior concentrates on
the entire KL minimizer set with the same exact rate outside it. -/
theorem posterior_mass_on_kl_minimizers_ae (P : Law k) (M : Family m k) :
    ∀ᵐ obs ∂iidLaw P,
      Tendsto (fun n ↦ posterior M (frequency obs n) n (minimizers P M)) atTop (𝓝 1) ∧
      ∀ hs : (minimizers P M)ᶜ.Nonempty,
        let rate := -(minKL P M (minimizers P M)ᶜ hs - minKL P M univ univ_nonempty)
        rate < 0 ∧ Tendsto (fun n ↦ Real.log (posterior M (frequency obs n) n
          (minimizers P M)ᶜ) / n) atTop (𝓝 rate) := by
  filter_upwards [frequency_iid P] with obs hobs
  exact posterior_mass_on_kl_minimizers P M (frequency obs) hobs

namespace BinaryWitness

/-- Fair data, with positive probability for both possible observations. -/
def fair : Law 2 := ⟨fun _ ↦ 1 / 2, by
  constructor
  · intro x hx; norm_num
  · norm_num [Fin.sum_univ_two]⟩

private def bias (i : Fin 3) : ℝ := if i = 0 then 2/3 else if i = 1 then 1/3 else 8/9

/-- Each model gives a different probability to the first symbol. -/
def models : Family 3 2 where
  Q i x := if x = 0 then bias i else 1 - bias i
  positive i x := by fin_cases i <;> fin_cases x <;> norm_num [bias]
  normalized i := by simp [Fin.sum_univ_two]
  prior _ := 1/3
  prior_pos _ := by norm_num

theorem all_misspecified (i : Fin 3) : models.Q i ≠ fair.val := by
  intro h
  have he := congrFun h 0
  fin_cases i <;> norm_num [models, bias, fair] at he

theorem tied_predictions_distinct (x : Fin 2) : models.Q 0 x ≠ models.Q 1 x := by
  fin_cases x <;> norm_num [models, bias]

private theorem fair_kl (q : Fin 2 → ℝ) (hq : ∀ x, 0 < q x) :
    kl fair q = (1/2) * Real.log ((1/4) / (q 0 * q 1)) := by
  change (∑ x, (1/2 : ℝ) * Real.log ((1/2) / q x)) = _
  rw [Fin.sum_univ_two, ← mul_add, ← Real.log_mul
    (div_pos (by norm_num) (hq 0)).ne' (div_pos (by norm_num) (hq 1)).ne', div_mul_div_comm]
  norm_num

/-- The shared minimum is strictly positive. The remaining candidate has larger KL. -/
theorem model_kl (i : Fin 3) : kl fair (models.Q i) =
    (1/2) * Real.log (if i = 2 then 81/32 else 9/8) := by
  rw [fair_kl _ (models.positive i)]
  fin_cases i <;> norm_num [models, bias]

theorem witness_gap : kl fair (models.Q 2) - kl fair (models.Q 0) = Real.log (3/2) := by
  rw [model_kl, model_kl]
  norm_num only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide]
  have h : Real.log (81/32) - Real.log (9/8) = 2 * Real.log (3/2) := calc
    _ = Real.log ((81/32) / (9/8)) := (Real.log_div (by norm_num) (by norm_num)).symm
    _ = Real.log ((3/2)^2) := by norm_num
    _ = _ := by rw [Real.log_pow]; norm_num
  linarith

private theorem tied_kl : kl fair (models.Q 0) = kl fair (models.Q 1) := by
  norm_num [model_kl]

private theorem strict_kl : kl fair (models.Q 0) < kl fair (models.Q 2) := by
  have h : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  linarith [witness_gap]

private theorem first_le (j : Fin 3) : kl fair (models.Q 0) ≤ kl fair (models.Q j) := by
  fin_cases j
  · exact le_rfl
  · exact tied_kl.le
  · exact strict_kl.le

theorem witness_minimizers : minimizers fair models = {0, 1} := by
  ext i
  simp only [minimizers, mem_filter, mem_univ, true_and]
  fin_cases i
  · exact iff_of_true (fun j ↦ first_le j) (by decide)
  · exact iff_of_true (fun j ↦ tied_kl ▸ first_le j) (by decide)
  · exact iff_of_false (fun h ↦ strict_kl.not_ge (h 0)) (by decide)

/-- The exact rate for the third candidate on every path with fair limiting counts. -/
theorem worse_model_log_rate (p : ℕ → Fin 2 → ℝ)
    (hp : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 (fair.val x))) :
    Tendsto (fun n ↦ Real.log (posterior models (p n) n {2}) / n) atTop (𝓝 (-Real.log (3/2))) := by
  have hu : minKL fair models univ univ_nonempty = kl fair (models.Q 0) :=
    le_antisymm (univ.inf'_le (fun i ↦ kl fair (models.Q i)) (mem_univ 0))
      (Finset.le_inf' _ _ fun i _ ↦ first_le i)
  have h := posterior_log_rate fair models p hp {2} (singleton_nonempty _)
  rw [hu, minKL, inf'_singleton, witness_gap] at h
  exact h

/-- A single infinite stream, so all sample sizes represent nested observations. -/
def alternating (t : ℕ) : Fin 2 := if t % 2 = 0 then 0 else 1

private theorem pair_count (r : ℕ) (x : Fin 2) :
    (∑ t ∈ range (2*r), if alternating t = x then (1 : ℝ) else 0) = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
    fin_cases x <;> simp [alternating, Nat.add_mod]

theorem alternating_frequency (x : Fin 2) :
    Tendsto (fun n ↦ frequency alternating n x) atTop (𝓝 (fair.val x)) := by
  let c : ℝ := if x = 0 then 1/2 else -(1/2)
  have h := ((tendsto_mod_div_atTop_nhds_zero_nat (m := 2) (by decide)).mul_const c).const_add (1/2)
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨r, rfl | rfl⟩ := n.even_or_odd'
  · rw [frequency, pair_count]
    simp only [Nat.mul_mod_right, Nat.cast_zero, zero_div, zero_mul, add_zero]
    field_simp
    push_cast
    ring
  · rw [frequency, sum_range_succ, pair_count]
    have hmod : (2*r+1) % 2 = 1 := by omega
    rw [hmod]
    fin_cases x <;> simp [alternating, c] <;> field_simp <;> ring

private theorem even_weights_equal (r : ℕ) :
    weight models (frequency alternating (2*r)) (2*r) 0 =
    weight models (frequency alternating (2*r)) (2*r) 1 := by
  have h (x : Fin 2) : frequency alternating (2*r) x = (r : ℝ) / (2*r : ℕ) := by
    rw [frequency, pair_count]
  simp only [weight, logScore, Fin.sum_univ_two, h]
  norm_num [models, bias, add_comm]

private theorem weight_next (n : ℕ) (i : Fin 3) :
    weight models (frequency alternating (n+1)) (n+1) i =
    weight models (frequency alternating n) n i * models.Q i (alternating n) := by
  rw [weight_frequency, weight_frequency, prod_range_succ, mul_assoc]

/-- With an equal prior and alternating observations, neither minimizer can
capture more than two thirds of the posterior at any sample size. -/
theorem neither_wins (n : ℕ) (i : Fin 3) (hi : i ∈ minimizers fair models) :
    posterior models (frequency alternating n) n {i} ≤ 2/3 := by
  let w := weight models (frequency alternating n) n
  have hpos (j) : 0 < w j := weight_pos _ _ _ j
  have hratio : w 0 ≤ 2 * w 1 ∧ w 1 ≤ 2 * w 0 := by
    dsimp only [w]
    obtain ⟨r, rfl | rfl⟩ := n.even_or_odd'
    · rw [even_weights_equal]
      constructor <;> linarith [hpos 1]
    · have h₀ : models.Q 0 (alternating (2*r)) = 2/3 := by norm_num [alternating, models, bias]
      have h₁ : models.Q 1 (alternating (2*r)) = 1/3 := by norm_num [alternating, models, bias]
      rw [weight_next, weight_next, even_weights_equal, h₀, h₁]
      constructor <;> linarith [weight_pos models (frequency alternating (2*r)) (2*r) 1]
  change (∑ j ∈ ({i} : Finset (Fin 3)), w j) / ∑ j, w j ≤ 2/3
  rw [sum_singleton, Fin.sum_univ_three]
  apply (div_le_iff₀ (by linarith [hpos 0, hpos 1, hpos 2])).2
  rw [witness_minimizers, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl <;> linarith [hpos 2]

/-- The explicit stream realizes the negative exponential rate while both
tied candidates remain bounded away from individual certainty. -/
theorem alternating_log_rate :
    Tendsto (fun n ↦ Real.log (posterior models (frequency alternating n) n {2}) / n)
      atTop (𝓝 (-Real.log (3/2))) :=
  worse_model_log_rate (frequency alternating) alternating_frequency

private def flip (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

private theorem reflect_preserves_fair :
    MeasurePreserving (fun (obs : ℕ → Fin 2) t ↦ flip (obs t)) (iidLaw fair) (iidLaw fair) := by
  have hf : Measurable flip := Measurable.of_discrete
  have hm : (discreteMeasure fair.property).map flip = discreteMeasure fair.property := by
    apply Measure.ext_of_singleton
    intro x
    have he : flip ⁻¹' {x} = {flip x} := by
      ext y
      change flip y = x ↔ y = flip x
      fin_cases y <;> fin_cases x <;> decide
    rw [Measure.map_apply hf (measurableSet_singleton x), he, discreteMeasure_singleton,
      discreteMeasure_singleton]
    rfl
  refine ⟨Measurable.of_eval (fun t ↦ hf.comp (measurable_pi_apply t)), ?_⟩
  unfold iidLaw
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ hf)]
  simp_rw [hm]

/-- Divergence to positive infinity is a tail event. Reflection exchanges it
with divergence to negative infinity, so the zero-one law gives it mass zero. -/
private theorem no_upward_drift (g : Fin 2 → ℝ) (hg : ∀ x, g (flip x) = -g x) :
    ∀ᵐ obs ∂iidLaw fair, ¬ Tendsto (fun n ↦ ∑ t ∈ range n, g (obs t)) atTop atTop := by
  let μ := iidLaw fair
  let coord (t : ℕ) := (inferInstance : MeasurableSpace (Fin 2)).comap (fun obs : ℕ → Fin 2 ↦ obs t)
  let A := {obs : ℕ → Fin 2 | Tendsto (fun n ↦ ∑ t ∈ range n, g (obs t)) atTop atTop}
  have htail : MeasurableSet[limsup coord atTop] A := by
    rw [limsup_eq_iInf_iSup_of_nat', MeasurableSpace.measurableSet_iInf]
    intro N
    have he : A = {obs | Tendsto (fun n ↦ ∑ t ∈ range n, g (obs (t+N))) atTop atTop} := by
      ext obs
      change Tendsto _ atTop atTop ↔ Tendsto _ atTop atTop
      rw [← tendsto_add_atTop_iff_nat N]
      simp_rw [Nat.add_comm _ N, sum_range_add]
      constructor
      · intro h
        refine tendsto_atTop.2 fun b ↦ ?_
        filter_upwards [(tendsto_atTop.1 h) ((∑ t ∈ range N, g (obs t)) + b)] with n hn
        exact (le_of_add_le_add_left hn)
      · exact fun h ↦ tendsto_atTop_add_const_left _ _ h
    rw [he]
    refine measurableSet_tendsto atTop fun n ↦ Finset.measurable_fun_sum _ fun t _ ↦ ?_
    exact (Measurable.of_discrete : Measurable g).comp
      (Measurable.of_comap_le (le_iSup (fun i ↦ coord (i+N)) t))
  have hc (t : ℕ) : coord t ≤ (inferInstance : MeasurableSpace (ℕ → Fin 2)) :=
    (measurable_pi_apply t).comap_le
  have hi : iIndep coord μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ discreteMeasure fair.property)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hA : MeasurableSet A := (limsup_le_iSup.trans (iSup_le hc)) _ htail
  rcases measure_zero_or_one_of_measurableSet_limsup_atTop hc hi htail with hzero | hone
  · apply ae_iff.mpr
    simpa [A, μ] using hzero
  · have hfull : ∀ᵐ obs ∂μ, obs ∈ A := (mem_ae_iff_prob_eq_one hA).2 hone
    obtain ⟨obs, h₁, h₂⟩ := (hfull.and (reflect_preserves_fair.quasiMeasurePreserving.ae hfull)).exists
    change Tendsto (fun n ↦ ∑ t ∈ range n, g (flip (obs t))) atTop atTop at h₂
    simp only [hg, sum_neg_distrib, tendsto_neg_atTop_iff] at h₂
    exact False.elim (h₁.not_tendsto disjoint_atTop_atBot h₂)

private theorem drift_of_individual_win (obs : ℕ → Fin 2) (i j : Fin 3) (hij : i ≠ j)
    (hi : Tendsto (fun n ↦ posterior models (frequency obs n) n {i}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∑ t ∈ range n, (Real.log (models.Q i (obs t)) -
      Real.log (models.Q j (obs t)))) atTop atTop := by
  let p (a : Fin 3) (n : ℕ) := posterior models (frequency obs n) n {a}
  have ht (n : ℕ) := Finset.sum_pos (fun a _ ↦ weight_pos models (frequency obs n) n a) univ_nonempty
  have hp (a n) : 0 < p a n := posterior_pos models (frequency obs n) n (singleton_nonempty a)
  have hle (n) : p j n ≤ 1 - p i n := by
    apply le_sub_iff_add_le.mpr
    simp only [p, posterior, sum_singleton, ← add_div, div_le_one (ht n)]
    rw [← Finset.sum_pair hij.symm]
    exact sum_le_univ_sum_of_nonneg fun a ↦ (weight_pos _ _ _ a).le
  have hj : Tendsto (p j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n ↦ (hp j n).le) hle
    simpa using hi.const_sub 1
  have hinv := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hj, Eventually.of_forall (hp j)⟩)
  have hlog := Real.tendsto_log_atTop.comp (hi.pos_mul_atTop zero_lt_one hinv)
  apply hlog.congr
  intro n
  change Real.log (p i n * (p j n)⁻¹) = _
  dsimp only [p]
  rw [← div_eq_mul_inv, log_posterior_odds_prefix]
  norm_num [models]

/-- Even under iid fair sampling, neither of the two tied minimizers has
posterior tending to one almost surely. Their combined mass tends to one. -/
theorem neither_wins_ae : ∀ᵐ obs ∂iidLaw fair, ∀ i ∈ minimizers fair models,
    ¬ Tendsto (fun n ↦ posterior models (frequency obs n) n {i}) atTop (𝓝 1) := by
  let g (x : Fin 2) := Real.log (models.Q 0 x) - Real.log (models.Q 1 x)
  have hg (x) : g (flip x) = -g x := by
    fin_cases x <;> norm_num [g, flip, models, bias]
  filter_upwards [no_upward_drift g hg, no_upward_drift (fun x ↦ -g x)
    (fun x ↦ by rw [hg])] with obs h₀ h₁
  intro i hi hw
  rw [witness_minimizers, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact h₀ (drift_of_individual_win obs 0 1 (by decide) hw)
  · exact h₁ (by simpa only [g, neg_sub] using drift_of_individual_win obs 1 0 (by decide) hw)

end BinaryWitness

end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
      count := count + 1
  unless count > 0 do throwError "No local theorems found"
  logInfo m!"Checked foundational dependencies of {count} local theorems."

end DDF.FrontierDiscovery.MisspecifiedBayesianKLMinimizerConcentration
