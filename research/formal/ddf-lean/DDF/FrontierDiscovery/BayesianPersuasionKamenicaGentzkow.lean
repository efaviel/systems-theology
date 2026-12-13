import Mathlib.Analysis.Convex.Jensen
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Bayesian persuasion with two states

`true` denotes guilt and `false` innocence. A sender commits to a
state-dependent signal distribution. The judge observes the realized signal
and maximizes the probability of a correct decision, convicting at a tie.
-/

namespace DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow

noncomputable section

abbrev Belief := Set.Icc (0 : ℝ) 1

/-- Probabilities on a finite alphabet, allowing unused labels. -/
structure Row (S : Type*) [Fintype S] where
  mass : S → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1

abbrev Experiment (S : Type*) [Fintype S] := Bool → Row S

/-- Each atom carries a belief. Distinct signals may carry the same belief. -/
structure PosteriorLaw (S : Type*) [Fintype S] where
  weights : Row S
  belief : S → Belief

variable {S : Type*} [Fintype S]

def PosteriorLaw.expect (τ : PosteriorLaw S) (v : Belief → ℝ) : ℝ :=
  ∑ s, τ.weights.mass s * v (τ.belief s)

def PosteriorLaw.mean (τ : PosteriorLaw S) : ℝ := τ.expect Subtype.val

def signalMass (μ : Belief) (π : Experiment S) (s : S) : ℝ :=
  μ.val * (π true).mass s + (1 - μ.val) * (π false).mass s

/-- Marginal probabilities and Bayes' rule in joint-mass form. The belief
on a null signal is unrestricted. -/
def Induces (μ : Belief) (π : Experiment S) (τ : PosteriorLaw S) : Prop :=
  ∀ s, τ.weights.mass s = signalMass μ π s ∧
    τ.weights.mass s * (τ.belief s).val = μ.val * (π true).mass s

/-- Ordinary Bayesian conditioning supplies a law for every experiment.
On a null signal choose the prior. -/
theorem experiment_induces_law (μ : Belief) (π : Experiment S) :
    ∃ τ : PosteriorLaw S, Induces μ π τ := by
  let g (s : S) := μ.val * (π true).mass s
  have hg s : 0 ≤ g s := mul_nonneg μ.property.1 ((π true).nonneg s)
  have hle s : g s ≤ signalMass μ π s :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr μ.property.2) ((π false).nonneg s))
  have ht : ∑ s, signalMass μ π s = 1 := by
    simp only [signalMass, Finset.sum_add_distrib, ← Finset.mul_sum, Row.total, mul_one]
    ring
  let q (s : S) : Belief := if h : 0 < signalMass μ π s then
    ⟨g s / signalMass μ π s, div_nonneg (hg s) h.le, (div_le_one h).2 (hle s)⟩ else μ
  refine ⟨⟨⟨signalMass μ π, fun s => (hg s).trans (hle s), ht⟩, q⟩, fun s => ⟨rfl, ?_⟩⟩
  change signalMass μ π s * (q s).val = g s
  by_cases h : 0 < signalMass μ π s
  · simpa only [q, dite_eq_left h] using mul_div_cancel₀ (g s) h.ne'
  · have hz := le_antisymm (le_of_not_gt h) ((hg s).trans (hle s))
    rw [hz, zero_mul]
    exact le_antisymm (hg s) ((hle s).trans_eq hz)

theorem posterior_on_support {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (h : Induces μ π τ) {s : S} (hs : 0 < τ.weights.mass s) :
    (τ.belief s).val = μ.val * (π true).mass s / signalMass μ π s := by
  rw [← (h s).1, eq_div_iff hs.ne', mul_comm]
  exact (h s).2

private theorem normalize_joint (fallback : Row S) (j : S → ℝ)
    (hj : ∀ s, 0 ≤ j s) (c : ℝ) (ht : ∑ s, j s = c) :
    ∃ r : Row S, ∀ s, c * r.mass s = j s := by
  by_cases hc : c = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hj s)).1 (ht.trans hc)
    exact ⟨fallback, fun s => by rw [hc, zero_mul, hz s (Finset.mem_univ s)]⟩
  · have hcpos : 0 < c := lt_of_le_of_ne (ht ▸ Finset.sum_nonneg (fun s _ => hj s)) (Ne.symm hc)
    refine ⟨⟨fun s => j s / c, fun s => div_nonneg (hj s) hcpos.le, ?_⟩, ?_⟩
    · simp only [div_eq_mul_inv, ← Finset.sum_mul, ht, mul_inv_cancel₀ hc]
    · intro s
      exact mul_div_cancel₀ _ hc

/-- A finite law is implementable exactly when its mean equals the prior.
The construction also supplies the row conditioned on a null state. -/
theorem bayes_plausible_iff_signal_exists (μ : Belief) (τ : PosteriorLaw S) :
    τ.mean = μ.val ↔ ∃ π : Experiment S, Induces μ π τ := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := normalize_joint τ.weights (fun s => τ.weights.mass s * (τ.belief s).val)
      (fun s => mul_nonneg (τ.weights.nonneg s) (τ.belief s).property.1) μ.val h
    have hcomp : (∑ s, τ.weights.mass s * (1 - (τ.belief s).val)) = 1 - μ.val := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, τ.weights.total,
        ← h, PosteriorLaw.mean, PosteriorLaw.expect]
    obtain ⟨i, hi⟩ := normalize_joint τ.weights _
      (fun s => mul_nonneg (τ.weights.nonneg s) (sub_nonneg.mpr (τ.belief s).property.2)) _ hcomp
    refine ⟨fun state => if state then g else i, fun s => ⟨?_, (hg s).symm⟩⟩
    change τ.weights.mass s = μ.val * g.mass s + (1 - μ.val) * i.mass s
    rw [hg, hi]
    ring
  · rintro ⟨π, h⟩
    calc
      τ.mean = ∑ s, μ.val * (π true).mass s := Finset.sum_congr rfl (fun s _ => (h s).2)
      _ = μ.val := by rw [← Finset.mul_sum, (π true).total, mul_one]

/-- Every concave majorant bounds the expected sender payoff at the prior.
Both functions have the unit interval as their domain. -/
theorem persuasion_le_concavification (μ : Belief) (π : Experiment S) (τ : PosteriorLaw S)
    (h : Induces μ π τ) (v V : Belief → ℝ) (hmajor : ∀ q, v q ≤ V q)
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) (Set.IccExtend zero_le_one V)) :
    τ.expect v ≤ V μ := by
  have hm := (bayes_plausible_iff_signal_exists μ τ).2 ⟨π, h⟩
  have hj := hconc.le_map_sum (fun s _ => τ.weights.nonneg s) τ.weights.total
    (fun s _ => (τ.belief s).property)
  simp only [smul_eq_mul, Set.IccExtend_val] at hj
  change τ.expect V ≤ Set.IccExtend zero_le_one V τ.mean at hj
  rw [hm, Set.IccExtend_val] at hj
  exact (Finset.sum_le_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (hmajor (τ.belief s)) (τ.weights.nonneg s))).trans hj

/-- Exact feasible payoff set. A vertical slice of the convex hull of the
utility graph consists precisely of the payoffs earned by finite experiments. -/
theorem attainable_iff_mem_convexHull (μ : Belief) (v : Belief → ℝ) (u : ℝ) :
    (∃ (T : Type) (_ : Fintype T) (π : Experiment T) (τ : PosteriorLaw T),
      Induces μ π τ ∧ τ.expect v = u) ↔
    (μ.val, u) ∈ convexHull ℝ (Set.range (fun q : Belief => (q.val, v q))) := by
  constructor
  · rintro ⟨T, inst, π, τ, h, hu⟩
    have hm := (bayes_plausible_iff_signal_exists μ τ).2 ⟨π, h⟩
    refine mem_convexHull_of_exists_fintype τ.weights.mass
      (fun s => ((τ.belief s).val, v (τ.belief s))) τ.weights.nonneg τ.weights.total
      (fun s => ⟨τ.belief s, rfl⟩) (Prod.ext ?_ ?_)
    · simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, PosteriorLaw.mean,
        PosteriorLaw.expect] using hm
    · simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, PosteriorLaw.expect] using hu
  · intro h
    obtain ⟨T, inst, w, z, hw, ht, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose q hq using hz
    let τ : PosteriorLaw T := ⟨⟨w, hw, ht⟩, q⟩
    simp only [← hq] at he
    have hm : τ.mean = μ.val := by
      simpa only [τ, PosteriorLaw.mean, PosteriorLaw.expect, Prod.fst_sum, Prod.smul_fst,
        smul_eq_mul] using congrArg Prod.fst he
    obtain ⟨π, hπ⟩ := (bayes_plausible_iff_signal_exists μ τ).1 hm
    exact ⟨T, inst, π, τ, hπ, by
      simpa only [τ, PosteriorLaw.expect, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using
        congrArg Prod.snd he⟩

/-- A binary signal whose positive value has probability `r`. -/
def binaryRow (r : Belief) : Row Bool where
  mass s := if s then r.val else 1 - r.val
  nonneg s := by
    cases s
    · exact sub_nonneg.mpr r.property.2
    · exact r.property.1
  total := by simp

def binaryLaw (weight low high : Belief) : PosteriorLaw Bool :=
  ⟨binaryRow weight, fun s => if s then high else low⟩

def judge (q : Belief) : Bool := decide (1 / 2 ≤ q.val)

def correctness (q : Belief) (convict : Bool) : ℝ := if convict then q.val else 1 - q.val

/-- The threshold decision maximizes the judge's probability of correctness. -/
theorem judge_best_response (q : Belief) (action : Bool) :
    correctness q action ≤ correctness q (judge q) := by
  by_cases h : 1 / 2 ≤ q.val <;> cases action <;> simp [-one_div, judge, correctness, h] <;> linarith

def conviction (q : Belief) : ℝ := if judge q then 1 else 0

def trialPrior : Belief := ⟨3 / 10, by norm_num, by norm_num⟩

def prosecutorLaw : PosteriorLaw Bool :=
  binaryLaw ⟨3 / 5, by norm_num, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩
    ⟨1 / 2, by norm_num, by norm_num⟩

/-- Always send a positive signal under guilt, and send it with probability
3/7 under innocence. -/
def partialDisclosure : Experiment Bool := fun guilty =>
  binaryRow (if guilty then ⟨1, by norm_num, by norm_num⟩ else ⟨3 / 7, by norm_num, by norm_num⟩)

theorem partialDisclosure_induces : Induces trialPrior partialDisclosure prosecutorLaw := by
  intro s
  cases s <;> norm_num [trialPrior, prosecutorLaw, binaryLaw, binaryRow, partialDisclosure, signalMass]

theorem conviction_le_twice_prior {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (h : Induces μ π τ) : τ.expect conviction ≤ 2 * μ.val := by
  apply persuasion_le_concavification μ π τ h conviction (fun q => 2 * q.val)
  · intro q
    by_cases hq : 1 / 2 ≤ q.val <;> simp [-one_div, conviction, judge, hq] <;> linarith [q.property.1]
  · have hc := (concaveOn_id (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1)).smul (c := (2 : ℝ)) (by norm_num)
    apply hc.congr
    intro x hx
    rw [Set.IccExtend_of_mem _ _ hx]
    rfl

/-- The classic experiment attains the universal bound. Without disclosure
the judge acquits. Both posterior decisions satisfy `judge_best_response`. -/
theorem prosecutor_judge_exact :
    Induces trialPrior partialDisclosure prosecutorLaw ∧ conviction trialPrior = 0 ∧
    prosecutorLaw.expect conviction = 3 / 5 ∧ prosecutorLaw.expect conviction = 2 * trialPrior.val ∧
    conviction trialPrior < prosecutorLaw.expect conviction := by
  refine ⟨partialDisclosure_induces, ?_⟩
  norm_num [trialPrior, conviction, judge, PosteriorLaw.expect, prosecutorLaw, binaryLaw,
    binaryRow, Fintype.sum_bool]

/-- Conviction mass contributed by an observation with guilty and innocent
joint masses `g` and `i`. Null observations contribute zero. -/
def convictedMass (g i : ℝ) : ℝ := if i ≤ g then g + i else 0

theorem convictedMass_eq_bayesian_decision {g i : ℝ} (hg : 0 ≤ g) (hi : 0 ≤ i) (ht : 0 < g + i) :
    convictedMass g i = (g + i) * conviction
      ⟨g / (g + i), div_nonneg hg ht.le, (div_le_one ht).2 (by linarith)⟩ := by
  have h : 1 / 2 ≤ g / (g + i) ↔ i ≤ g := by
    rw [le_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  by_cases hv : i ≤ g <;> simp [-one_div, convictedMass, conviction, judge, h, hv]

/-- Conditional on the state, the verifier is independent of the sender's
signal. Multiply each posterior state mass by the verifier's corresponding
likelihood. Sum the conviction masses for the two possible observations. -/
def verifiedConviction (p q : Belief) : ℝ :=
  convictedMass (q.val * p.val) ((1 - q.val) * (1 - p.val)) +
  convictedMass (q.val * (1 - p.val)) ((1 - q.val) * p.val)

theorem verifiedConviction_thresholds (p q : Belief) :
    verifiedConviction p q =
      (if 1 - p.val ≤ q.val then q.val * p.val + (1 - q.val) * (1 - p.val) else 0) +
      (if p.val ≤ q.val then q.val * (1 - p.val) + (1 - q.val) * p.val else 0) := by
  have hp : (1 - q.val) * (1 - p.val) ≤ q.val * p.val ↔ 1 - p.val ≤ q.val := by
    constructor <;> intro h <;> nlinarith
  have hn : (1 - q.val) * p.val ≤ q.val * (1 - p.val) ↔ p.val ≤ q.val := by
    constructor <;> intro h <;> nlinarith
  simp only [verifiedConviction, convictedMass, hp, hn]

private theorem verifiedConviction_le (p q : Belief) :
    verifiedConviction p q ≤ q.val + (1 - p.val) := by
  have hg := mul_nonneg q.property.1 p.property.1
  have hi := mul_nonneg (sub_nonneg.mpr q.property.2) (sub_nonneg.mpr p.property.2)
  have hn := mul_nonneg q.property.1 (sub_nonneg.mpr p.property.2)
  unfold verifiedConviction convictedMass
  split <;> split <;> nlinarith

/-- Surplus is measured against the verifier acting alone. In the indicated
range the unaided judge follows the verifier on either observation.
The bound holds uniformly over all finite sender experiments. -/
theorem independent_verification_surplus_bound {μ p : Belief} {π : Experiment S}
    {τ : PosteriorLaw S} (h : Induces μ π τ) (hpos : 1 - p.val ≤ μ.val) (hneg : μ.val < p.val) :
    max 0 (τ.expect (verifiedConviction p) - verifiedConviction p μ) ≤ 2 * μ.val * (1 - p.val) := by
  have hm := (bayes_plausible_iff_signal_exists μ τ).2 ⟨π, h⟩
  have he : τ.expect (verifiedConviction p) ≤ μ.val + (1 - p.val) := calc
    _ ≤ ∑ s, τ.weights.mass s * ((τ.belief s).val + (1 - p.val)) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (verifiedConviction_le p (τ.belief s)) (τ.weights.nonneg s))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, τ.weights.total, one_mul]
      change τ.mean + (1 - p.val) = μ.val + (1 - p.val)
      rw [hm]
  rw [verifiedConviction_thresholds p μ, ite_eq_left hpos, ite_eq_right hneg.not_ge, add_zero]
  apply max_le
  · exact mul_nonneg (mul_nonneg (by norm_num) μ.property.1) (sub_nonneg.mpr p.property.2)
  · nlinarith

/-- With perfect independent verification the sender's payoff equals the
true guilty fraction under every finite experiment. -/
theorem perfect_verification {μ p : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (h : Induces μ π τ) (hp : p.val = 1) :
    τ.expect (verifiedConviction p) = μ.val ∧ verifiedConviction p μ = μ.val := by
  have hv (q : Belief) : verifiedConviction p q = q.val := by
    rw [verifiedConviction_thresholds, hp]
    simp only [sub_self, q.property.1, ite_true, mul_one, mul_zero, add_zero, zero_add]
    split
    · rename_i hq
      rw [le_antisymm q.property.2 hq]
      norm_num
    · ring
  constructor
  · simpa only [PosteriorLaw.expect, hv, PosteriorLaw.mean] using!
      (bayes_plausible_iff_signal_exists μ τ).2 ⟨π, h⟩
  · exact hv μ

/-- At accuracy 3/4, a redesigned sender experiment still strictly improves
on the verifier alone. Its two posteriors are 1/4 and 3/4. -/
theorem noisy_verification_counterexample :
    ∃ (p : Belief) (π : Experiment Bool) (τ : PosteriorLaw Bool),
      p.val = 3 / 4 ∧ 1 - trialPrior.val < p.val ∧ Induces trialPrior π τ ∧
      verifiedConviction p trialPrior = 2 / 5 ∧ τ.expect (verifiedConviction p) = 7 / 16 ∧
      τ.expect (verifiedConviction p) - verifiedConviction p trialPrior = 3 / 80 := by
  let p : Belief := ⟨3 / 4, by norm_num, by norm_num⟩
  let τ := binaryLaw ⟨1 / 10, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩ p
  have hm : τ.mean = trialPrior.val := by
    norm_num [p, τ, PosteriorLaw.mean, PosteriorLaw.expect, binaryLaw, binaryRow, trialPrior,
      Fintype.sum_bool]
  obtain ⟨π, h⟩ := (bayes_plausible_iff_signal_exists trialPrior τ).1 hm
  refine ⟨p, π, τ, rfl, ?_, h, ?_⟩ <;>
    norm_num [p, τ, trialPrior, verifiedConviction, convictedMass, PosteriorLaw.expect,
      binaryLaw, binaryRow, Fintype.sum_bool]

/-- Above accuracy 7/10, the original partial-disclosure experiment earns
3/10. Its positive gain over the verifier alone vanishes. -/
theorem original_disclosure_verified_surplus_zero (p : Belief) (hp : 1 - trialPrior.val < p.val) :
    prosecutorLaw.expect (verifiedConviction p) = trialPrior.val ∧
    max 0 (prosecutorLaw.expect (verifiedConviction p) - verifiedConviction p trialPrior) = 0 := by
  change 1 - 3 / 10 < p.val at hp
  have hv₀ (q : Belief) (hq : q.val = 0) : verifiedConviction p q = 0 := by
    rw [verifiedConviction_thresholds, hq]
    split <;> split <;> nlinarith [p.property.2]
  have hv₁ (q : Belief) (hq : q.val = 1 / 2) : verifiedConviction p q = 1 / 2 := by
    rw [verifiedConviction_thresholds, hq, ite_eq_left (by linarith), ite_eq_right (by linarith)]
    ring
  have he : prosecutorLaw.expect (verifiedConviction p) = trialPrior.val := by
    unfold PosteriorLaw.expect
    rw [Fintype.sum_bool, hv₀ (prosecutorLaw.belief false) rfl, hv₁ (prosecutorLaw.belief true) rfl]
    norm_num [trialPrior, prosecutorLaw, binaryLaw, binaryRow]
  refine ⟨he, ?_⟩
  have hpos : 1 - p.val ≤ trialPrior.val := by change 1 - p.val ≤ 3 / 10; linarith
  have hneg : ¬p.val ≤ trialPrior.val := by change ¬p.val ≤ 3 / 10; linarith
  rw [he, verifiedConviction_thresholds, ite_eq_left hpos, ite_eq_right hneg]
  apply max_eq_left
  simp only [trialPrior]
  nlinarith [p.property.2]

/-- After conviction, an independent audit reveals the state with probability
`rate`. A wrongful conviction incurs `fine` when detected. -/
def auditedReward (rate : Belief) (fine : ℝ) (q : Belief) : ℝ :=
  if judge q then 1 - rate.val * fine * (1 - q.val) else 0

def fullDisclosureLaw (μ : Belief) : PosteriorLaw Bool :=
  binaryLaw μ ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩

/-- Report the state without noise. -/
def fullDisclosure : Experiment Bool := fun guilty =>
  binaryRow (if guilty then ⟨1, by norm_num, by norm_num⟩ else ⟨0, by norm_num, by norm_num⟩)

theorem fullDisclosure_induces (μ : Belief) : Induces μ fullDisclosure (fullDisclosureLaw μ) := by
  intro s
  cases s <;> simp [fullDisclosureLaw, fullDisclosure, binaryLaw, binaryRow, signalMass]

theorem fullDisclosure_audited_reward (μ rate : Belief) (fine : ℝ) :
    (fullDisclosureLaw μ).expect (auditedReward rate fine) = μ.val := by
  norm_num [fullDisclosureLaw, PosteriorLaw.expect, auditedReward, judge, binaryLaw,
    binaryRow, Fintype.sum_bool]

/-- An expected sanction of at least one conviction reward makes full
disclosure optimal at every prior. -/
theorem truth_audit_surplus_zero {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (h : Induces μ π τ) (rate : Belief) (fine : ℝ) (hk : 1 ≤ rate.val * fine) :
    τ.expect (auditedReward rate fine) ≤ (fullDisclosureLaw μ).expect (auditedReward rate fine) := by
  rw [fullDisclosure_audited_reward, ← (bayes_plausible_iff_signal_exists μ τ).2 ⟨π, h⟩]
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (τ.weights.nonneg s)
  change auditedReward rate fine (τ.belief s) ≤ (τ.belief s).val
  unfold auditedReward
  split
  · have hcost := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (τ.belief s).property.2)
    linarith
  · exact (τ.belief s).property.1

/-- The cutoff is sharp at the trial prior. Below it, partial disclosure
strictly outperforms truthful reporting even after expected fines. -/
theorem truth_audit_exact_cutoff (rate : Belief) (fine : ℝ) :
    (∀ (T : Type) (_ : Fintype T) (π : Experiment T) (τ : PosteriorLaw T),
      Induces trialPrior π τ →
      τ.expect (auditedReward rate fine) ≤ (fullDisclosureLaw trialPrior).expect (auditedReward rate fine))
      ↔ 1 ≤ rate.val * fine := by
  constructor
  · intro h
    have hp := h Bool inferInstance partialDisclosure prosecutorLaw partialDisclosure_induces
    rw [fullDisclosure_audited_reward] at hp
    norm_num [trialPrior, PosteriorLaw.expect, prosecutorLaw, binaryLaw, binaryRow,
      auditedReward, judge, Fintype.sum_bool] at hp
    linarith
  · intro hk T _ π τ h
    exact truth_audit_surplus_zero h rate fine hk

end

end DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow
