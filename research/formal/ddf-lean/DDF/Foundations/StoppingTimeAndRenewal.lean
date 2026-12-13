import DDF.Foundations.DiscreteAffineDynamics
import DDF.Foundations.FiniteProbabilityAndTilting
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

namespace DDF.Foundations.StoppingTimeAndRenewal

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

def rateUnit (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) (i : ℕ) : unitInterval :=
  ⟨rate i, (hrate i).1, (hrate i).2.le⟩

def scheduleLaw (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun i => bernoulliMeasure true false (rateUnit rate hrate i)

instance instIsProbScheduleLaw (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    IsProbabilityMeasure (scheduleLaw rate hrate) := by
  unfold scheduleLaw
  infer_instance

def noHitBefore (n : ℕ) : Set (ℕ → Bool) := {ω | ∀ k < n, ω k = false}

theorem measurableSet_noHitBefore (n : ℕ) : MeasurableSet (noHitBefore n) := by
  have hpi : noHitBefore n = Set.pi (Finset.range n : Set ℕ) (fun _ => ({false} : Set Bool)) := by
    ext ω
    simp [noHitBefore]
  rw [hpi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton false

theorem scheduleLaw_noHitBefore (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) (n : ℕ) :
    scheduleLaw rate hrate (noHitBefore n) =
      ENNReal.ofReal (∏ k ∈ Finset.range n, (1 - rate k)) ∧
    (scheduleLaw rate hrate).real (noHitBefore n) =
      ∏ k ∈ Finset.range n, (1 - rate k) := by
  have hpi : noHitBefore n = Set.pi (Finset.range n : Set ℕ) (fun _ => ({false} : Set Bool)) := by
    ext ω
    simp [noHitBefore]
  have hfalse : ∀ k : ℕ,
      (bernoulliMeasure true false (rateUnit rate hrate k)) {false} =
        ENNReal.ofReal (1 - rate k) := by
    intro k
    have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b; cases b <;> simp
    have htrue : (bernoulliMeasure true false (rateUnit rate hrate k)) {true} =
        ENNReal.ofReal (rate k) := by
      have hreal : (bernoulliMeasure true false (rateUnit rate hrate k)).real {true} = rate k := by
        simp [rateUnit]
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton true), htrue,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (hrate k).1]
  have hMeas : scheduleLaw rate hrate (noHitBefore n) =
      ENNReal.ofReal (∏ k ∈ Finset.range n, (1 - rate k)) := by
    rw [hpi, scheduleLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp_rw [hfalse]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => sub_nonneg.mpr (hrate k).2.le)]
  have hReal : (scheduleLaw rate hrate).real (noHitBefore n) =
      ∏ k ∈ Finset.range n, (1 - rate k) := by
    rw [measureReal_def, hMeas, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hrate k).2.le)]
  exact ⟨hMeas, hReal⟩

def firstHitTime (ω : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ k : ℕ, if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤

theorem measurable_firstHitTime : Measurable firstHitTime :=
  Measurable.iInf fun k =>
    Measurable.ite (by
      change MeasurableSet ((fun ω : ℕ → Bool => ω k) ⁻¹' {true})
      exact (measurable_pi_apply k) (measurableSet_singleton true)) measurable_const measurable_const

theorem firstHitTime_eq_top_iff (ω : ℕ → Bool) :
    firstHitTime ω = ⊤ ↔ ∀ n : ℕ, ω ∈ noHitBefore n := by
  unfold firstHitTime noHitBefore
  constructor
  · intro h n k hk
    have hle : (⨅ j : ℕ, if ω j = true then ((j + 1 : ℕ) : ℝ≥0∞) else ⊤) ≤
        if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤ := iInf_le _ k
    rw [h] at hle
    have hk_top : (if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤) = ⊤ := top_unique hle
    cases hωk : ω k
    · rfl
    · simp [hωk] at hk_top
  · intro h
    refine eq_top_iff.mpr (le_iInf fun k => ?_)
    have hfk : ω k = false := h (k + 1) k (Nat.lt_succ_self k)
    simp [hfk]

theorem firstHitTime_eq_tsum_indicator (ω : ℕ → Bool) :
    firstHitTime ω = ∑' n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases h : ∃ k : ℕ, ω k = true
  · let m : ℕ := Nat.find h
    have hm_true : ω m = true := Nat.find_spec h
    have hm_min : ∀ j < m, ω j = false := by
      intro j hj
      have hne : ω j ≠ true := Nat.find_min h hj
      cases hωj : ω j
      · rfl
      · exact (hne hωj).elim
    have hLHS : firstHitTime ω = ((m + 1 : ℕ) : ℝ≥0∞) := by
      unfold firstHitTime
      refine le_antisymm ?_ (le_iInf fun k => ?_)
      · calc
          (⨅ k : ℕ, if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤)
              ≤ if ω m = true then ((m + 1 : ℕ) : ℝ≥0∞) else ⊤ := iInf_le _ m
          _ = ((m + 1 : ℕ) : ℝ≥0∞) := by simp [hm_true]
      · by_cases hk : ω k = true
        · have hle : m ≤ k := Nat.find_min' h hk
          simp only [hk, ↓reduceIte]
          exact_mod_cast Nat.succ_le_succ hle
        · simp [hk]
    have hRHS : (∑' n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
        ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range (m + 1))]
      · have hsum1 : ∑ n ∈ Finset.range (m + 1),
            (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω =
            ∑ _n ∈ Finset.range (m + 1), (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmem : ω ∈ noHitBefore n := fun j hj =>
            hm_min j (lt_of_lt_of_le hj (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
          simp [hmem]
        rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro n hn
        have hgt : m < n := Nat.lt_of_not_ge fun hle => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        have hnot : ω ∉ noHitBefore n := fun hmem => by
          have hf := hmem m hgt
          rw [hm_true] at hf
          exact Bool.noConfusion hf
        simp [hnot]
    rw [hLHS, hRHS]
  · push Not at h
    have hall : ∀ k : ℕ, ω k = false := fun k => by
      cases hωk : ω k
      · rfl
      · exact (h k hωk).elim
    have hLHS : firstHitTime ω = ⊤ :=
      (firstHitTime_eq_top_iff ω).mpr fun _ k _ => hall k
    have hRHS : (∑' n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω) = ⊤ := by
      have hind : ∀ n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun n => by
        have hmem : ω ∈ noHitBefore n := fun k _ => hall k
        simp [hmem]
      simp_rw [hind]
      have hge : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' _n : ℕ, (1 : ℝ≥0∞) := fun M => by
        calc
          (M : ℝ≥0∞) = ∑ _n ∈ Finset.range M, (1 : ℝ≥0∞) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ ≤ ∑' _n : ℕ, (1 : ℝ≥0∞) := sum_le_tsum (Finset.range M)
      exact ENNReal.eq_top_of_forall_nnreal_le fun r => by
        obtain ⟨M, hM⟩ := exists_nat_ge (r : ℝ)
        have hle : (r : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by exact_mod_cast hM
        exact hle.trans (hge M)
    rw [hLHS, hRHS]

theorem scheduleLaw_firstHitTime_tail_sum
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    ∫⁻ ω, firstHitTime ω ∂scheduleLaw rate hrate =
      ∑' n : ℕ, ENNReal.ofReal (∏ k ∈ Finset.range n, (1 - rate k)) := by
  simp_rw [firstHitTime_eq_tsum_indicator]
  rw [lintegral_tsum (fun n => (measurable_const.indicator (measurableSet_noHitBefore n)).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator (measurableSet_noHitBefore n), setLIntegral_one,
    (scheduleLaw_noHitBefore rate hrate n).1]

/-- The probability of surviving the first n trials. -/
def survival (rate : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (1-rate k)

/-- Positive escape mass, almost sure hitting with infinite mean, and finite mean are
classified by the two series of hazards and survival probabilities. -/
theorem survival_hazard_tri_phase (rate : ℕ → ℝ) (hr : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    let μ := scheduleLaw rate hr
    let never := μ {ω | firstHitTime ω = ⊤}
    let hit := μ {ω | firstHitTime ω < ⊤}
    let mean := ∫⁻ ω, firstHitTime ω ∂μ
    (Summable rate ↔ 0 < never) ∧
    (Summable rate → mean = ⊤) ∧
    ((¬ Summable rate ∧ ¬ Summable (survival rate)) ↔ hit = 1 ∧ mean = ⊤) ∧
    (Summable (survival rate) ↔ hit = 1 ∧ mean < ⊤) := by
  let μ := scheduleLaw rate hr
  let A := {ω | firstHitTime ω = ⊤}
  have event : A = ⋂ n, noHitBefore n := by ext ω; simp [A, firstHitTime_eq_top_iff]
  have meas : MeasurableSet A := event ▸ MeasurableSet.iInter measurableSet_noHitBefore
  have anti : Antitone noHitBefore := fun i j h ω hj k hk => hj k (hk.trans_le h)
  have stay (i) : 0 < 1-rate i := sub_pos.mpr (hr i).2
  have surv (n) : 0 ≤ survival rate n := Finset.prod_nonneg fun i _ => (stay i).le
  have limit : Tendsto (fun n => ENNReal.ofReal (survival rate n)) atTop (𝓝 (μ A)) := by
    rw [event]
    have cont := tendsto_measure_iInter_atTop (μ := μ)
      (fun i => (measurableSet_noHitBefore i).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    exact cont.congr (fun n => (scheduleLaw_noHitBefore rate hr n).1)
  have phase : Summable rate ↔ 0 < μ A := by
    constructor
    · intro hs
      have logs : Summable (fun i => Real.log (1-rate i)) := by
        simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
      have prodLim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp logs.hasSum.tendsto_sum_nat)
      have eqn (n) : Real.exp (∑ k ∈ Finset.range n, Real.log (1-rate k)) = survival rate n := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl (fun i _ => Real.exp_log (stay i))
      have trueLim : Tendsto (fun n => ENNReal.ofReal (survival rate n)) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (∑' k, Real.log (1-rate k))))) :=
        prodLim.congr (fun n => congrArg ENNReal.ofReal (eqn n))
      rw [tendsto_nhds_unique limit trueLim]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    · intro pos
      have realPos : 0 < μ.real A := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
      apply summable_of_sum_range_le (fun i => (hr i).1) (c := -Real.log (μ.real A))
      intro n
      have below : μ.real A ≤ survival rate n := by
        change μ.real A ≤ ∏ k ∈ Finset.range n, (1-rate k)
        rw [← (scheduleLaw_noHitBefore rate hr n).2]
        exact measureReal_mono (fun ω h => (firstHitTime_eq_top_iff ω).mp h n)
      have logged := Real.log_le_log realPos below
      rw [survival, Real.log_prod (fun i _ => (stay i).ne')] at logged
      have term (i) : Real.log (1-rate i) ≤ -rate i := by linarith [Real.log_le_sub_one_of_pos (stay i)]
      have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ => term i)
      rw [Finset.sum_neg_distrib] at h
      linarith
  have finiteMean : (∫⁻ ω, firstHitTime ω ∂μ) ≠ ⊤ ↔ Summable (survival rate) := by
    rw [scheduleLaw_firstHitTime_tail_sum]
    let f (n) : ℝ≥0 := ⟨survival rate n, surv n⟩
    have coe (n : ℕ) : ENNReal.ofReal (survival rate n) = (f n : ℝ≥0∞) :=
      @ENNReal.ofReal_coe_nnreal (f n)
    change (∑' n, ENNReal.ofReal (survival rate n)) ≠ ⊤ ↔ _
    simp_rw [coe]
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe
  have hitEq : {ω | firstHitTime ω < ⊤} = Aᶜ := by ext ω; simp [A, lt_top_iff_ne_top]
  have almost : μ {ω | firstHitTime ω < ⊤} = 1 ↔ ¬ Summable rate := by
    rw [hitEq, prob_compl_eq_one_sub meas, phase, not_lt, nonpos_iff_eq_zero]
    constructor
    · intro h
      have add := measure_add_measure_compl meas (μ := μ)
      rw [prob_compl_eq_one_sub meas, h, measure_univ] at add
      simpa using add
    · intro h; simp [h]
  have finiteHits (hs : Summable (survival rate)) : ¬ Summable rate := by
    intro bad
    have zeroLim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs.tendsto_atTop_zero
    have zero : μ A = 0 := by simpa using tendsto_nhds_unique limit zeroLim
    exact (phase.mp bad).ne' zero
  refine ⟨phase, fun h => ?_, and_congr almost.symm ?_, ?_⟩
  · by_contra finite
    exact finiteHits (finiteMean.mp finite) h
  · exact (not_congr finiteMean.symm).trans Classical.not_not
  · exact ⟨fun h => ⟨almost.mpr (finiteHits h), lt_top_iff_ne_top.mpr (finiteMean.mpr h)⟩,
      fun h => finiteMean.mp h.2.ne⟩

/-- Crossover time for two positive exponential tails with distinct decay rates. -/
theorem log_crossover_trichotomy {x y a b : ℝ} (hy : 0 < y) (hxy : y < x) (hba : b < a) (t : ℝ) :
    let cut := Real.log (x/y)/(a-b)
    0 < cut ∧ (t < cut ↔ y*Real.exp (-b*t) < x*Real.exp (-a*t)) ∧
    (t = cut ↔ y*Real.exp (-b*t) = x*Real.exp (-a*t)) ∧
    (cut < t ↔ x*Real.exp (-a*t) < y*Real.exp (-b*t)) := by
  have hx := hy.trans hxy
  simpa [DiscreteAffineDynamics.crossoverPoint, Real.log_div hx.ne' hy.ne', Real.exp_add,
    Real.exp_log hx, Real.exp_log hy, sub_eq_add_neg, add_comm a] using
    DiscreteAffineDynamics.exp_crossover_trichotomy (Real.log_lt_log hy hxy) (neg_lt_neg hba) t

def ratioMoment {X : Type*} [Fintype X] (p q : X → ℝ) (s : ℝ) :=
  ∑ x, p x * (p x / q x) ^ s

def renyiDivergence {X : Type*} [Fintype X] (p q : X → ℝ) (a : ℝ) :=
  if a = 1 then FiniteProbabilityAndTilting.klNats p q else Real.log (ratioMoment p q (a-1)) / (a-1)

private theorem dominated_orders {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) {w : ℝ} (hw : 0 < w) (dom : ∀ x, w*p x ≤ q x) :
    ∀ a : ℝ, 0 < a → renyiDivergence p q a ≤ -Real.log w := by
  have bound (x) (h : 0 < p x) : 0 < p x/q x ∧ p x/q x ≤ w⁻¹ := by
    have hq := (mul_pos hw h).trans_le (dom x)
    refine ⟨div_pos h hq, (div_le_iff₀ hq).2 ?_⟩
    calc p x = w⁻¹ * (w*p x) := by field_simp
         _ ≤ w⁻¹ * q x := mul_le_mul_of_nonneg_left (dom x) (inv_nonneg.mpr hw.le)
  obtain ⟨x₀,h₀⟩ : ∃ x, 0 < p x := by
    by_contra! h
    have eq (x) := le_antisymm (h x) (hp.1 x)
    simpa [eq] using hp.2
  have pos (s : ℝ) : 0 < ratioMoment p q s := by
    apply Finset.sum_pos' (fun x _ => mul_nonneg (hp.1 x)
      (Real.rpow_nonneg (div_nonneg (hp.1 x) ((mul_nonneg hw.le (hp.1 x)).trans (dom x))) _))
    exact ⟨x₀, Finset.mem_univ _, mul_pos h₀ (Real.rpow_pos_of_pos (bound _ h₀).1 _)⟩
  have avg (c : ℝ) : (∑ x, p x*c) = c := by rw [← Finset.sum_mul, hp.2, one_mul]
  intro a _ha
  unfold renyiDivergence
  split_ifs with h
  · unfold FiniteProbabilityAndTilting.klNats
    rw [← avg (-Real.log w)]
    apply Finset.sum_le_sum
    intro x _
    rcases (hp.1 x).eq_or_lt with hx|hx
    · simp [← hx]
    · exact mul_le_mul_of_nonneg_left (by simpa using Real.log_le_log (bound x hx).1 (bound x hx).2) hx.le
  · rcases lt_or_gt_of_ne h with below|above
    · have s : a-1 < 0 := by linarith
      have lo : w⁻¹ ^ (a-1) ≤ ratioMoment p q (a-1) := by
        rw [← avg (w⁻¹ ^ (a-1))]
        apply Finset.sum_le_sum
        intro x _
        rcases (hp.1 x).eq_or_lt with hx|hx
        · simp [← hx]
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (bound x hx).1 (bound x hx).2 s.le) hx.le
      have l := Real.log_le_log (Real.rpow_pos_of_pos (inv_pos.mpr hw) _) lo
      rw [Real.log_rpow (inv_pos.mpr hw), Real.log_inv] at l
      exact (div_le_iff_of_neg s).2 (by linarith)
    · have s : 0 < a-1 := by linarith
      have hi : ratioMoment p q (a-1) ≤ w⁻¹ ^ (a-1) := by
        rw [← avg (w⁻¹ ^ (a-1))]
        apply Finset.sum_le_sum
        intro x _
        rcases (hp.1 x).eq_or_lt with hx|hx
        · simp [← hx]
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (bound x hx).1.le (bound x hx).2 s.le) hx.le
      have l := Real.log_le_log (pos _) hi
      rw [Real.log_rpow (inv_pos.mpr hw), Real.log_inv] at l
      exact (div_le_iff₀ s).2 (by linarith)

/-- A pointwise likelihood ratio ceiling is equivalent to the same logarithmic ceiling
at every positive Rényi order, including the KL value at order one. -/
theorem pointwise_domination_iff_all_orders {X : Type*} [Fintype X]
    (p q : FiniteProbabilityAndTilting.FiniteLaw ℝ X) (C : ℝ) (hc : 0 < C)
    (support : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    (∀ x, p.prob x ≤ C*q.prob x) ↔
      ∀ a > 0, renyiDivergence p.prob q.prob a ≤ Real.log C := by
  constructor
  · intro dom
    have bound := dominated_orders (q := q.prob) ⟨p.nonneg, p.sum_one⟩ (inv_pos.mpr hc)
      (fun x => (inv_mul_le_iff₀ hc).mpr (dom x))
    simpa using bound
  · intro orders x
    by_contra! bad
    have px : 0 < p.prob x := (mul_nonneg hc.le (q.nonneg x)).trans_lt bad
    have qx := support x px
    let r := p.prob x / q.prob x
    have above : C < r := (lt_div_iff₀ qx).mpr bad
    have gap := sub_pos.mpr (Real.log_lt_log hc above)
    let s := (|Real.log (p.prob x)|+1)/(Real.log r - Real.log C)
    have hs : 0 < s := div_pos (by positivity) gap
    have term : p.prob x*r^s ≤ ratioMoment p.prob q.prob s := Finset.single_le_sum
      (fun y _ => mul_nonneg (p.nonneg y) (Real.rpow_nonneg (div_nonneg (p.nonneg y) (q.nonneg y)) _))
      (Finset.mem_univ x)
    have atom := Real.log_le_log (mul_pos px (Real.rpow_pos_of_pos (hc.trans above) s)) term
    rw [Real.log_mul px.ne' (Real.rpow_pos_of_pos (hc.trans above) s).ne', Real.log_rpow (hc.trans above)] at atom
    have bound := orders (s+1) (by linarith)
    simp only [renyiDivergence, show s + 1 ≠ 1 by linarith, ↓reduceIte, add_sub_cancel_right] at bound
    have upper := (div_le_iff₀ hs).mp bound
    have scale : s*(Real.log r-Real.log C) = |Real.log (p.prob x)|+1 := div_mul_cancel₀ _ gap.ne'
    nlinarith only [atom, upper, scale, neg_abs_le (Real.log (p.prob x))]

end

end DDF.Foundations.StoppingTimeAndRenewal
