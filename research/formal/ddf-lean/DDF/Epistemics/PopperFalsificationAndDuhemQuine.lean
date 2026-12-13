import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.Probability.Independence.Basic

/-!
# Falsification with a fallible auxiliary

A failed joint prediction leaves three possible truth assignments. Independent
priors give these assignments definite weights. A likelihood for the observation
in each surviving assignment specifies how to update those weights.

Two comparisons matter. The posterior marginal ratio compares the beliefs that
survive the observation. The loss in each marginal compares how much belief
the observation removes. For observation of the failed conjunction itself,
both comparisons have exact expressions in the two prior probabilities.
-/

namespace DDF.Epistemics.PopperFalsificationAndDuhemQuine

section Logic

/-- The prediction follows jointly from the hypothesis and its auxiliary,
and the predicted observation fails. -/
def FailedTest (H A O : Prop) : Prop := (H ∧ A → O) ∧ ¬ O

/-- The joint refutation is constructive. Holding either component fixed
then gives a refutation of the other component. -/
theorem joint_refutation {H A O : Prop} (test : FailedTest H A O) :
    ¬ (H ∧ A) ∧ (A → ¬ H) ∧ (H → ¬ A) := by
  have refuted : ¬ (H ∧ A) := fun joint ↦ test.2 (test.1 joint)
  exact ⟨refuted, fun a h ↦ refuted ⟨h, a⟩, fun h a ↦ refuted ⟨h, a⟩⟩

/-- Classical case analysis locates a false component disjunctively. -/
theorem component_disjunction {H A O : Prop} (test : FailedTest H A O) :
    ¬ H ∨ ¬ A := by
  by_cases h : H
  · exact Or.inr ((joint_refutation test).2.2 h)
  · exact Or.inl h

/-- The three rows with a failed prediction characterize every classical
consequence expressible solely in terms of the two components. -/
theorem failure_consequence_iff (C : Prop → Prop → Prop) :
    (∀ H A O : Prop, FailedTest H A O → C H A) ↔
      C True False ∧ C False True ∧ C False False := by
  constructor
  · intro valid
    exact ⟨valid True False False (by simp [FailedTest]),
      valid False True False (by simp [FailedTest]),
      valid False False False (by simp [FailedTest])⟩
  · rintro ⟨onlyH, onlyA, neither⟩ H A O test
    by_cases h : H <;> by_cases a : A
    · exact ((joint_refutation test).1 ⟨h, a⟩).elim
    · simpa only [h, a] using onlyH
    · simpa only [h, a] using onlyA
    · simpa only [h, a] using neither

/-- Each single-component refutation fails in an explicit truth-table row.
The row with both components false also refutes exclusive failure. -/
theorem no_individual_or_exclusive_refutation :
    (¬ ∀ H A O : Prop, FailedTest H A O → ¬ H) ∧
    (¬ ∀ H A O : Prop, FailedTest H A O → ¬ A) ∧
    (¬ ∀ H A O : Prop, FailedTest H A O → H ∨ A) := by
  exact ⟨fun rule ↦ rule True False False (by simp [FailedTest]) trivial,
    fun rule ↦ rule False True False (by simp [FailedTest]) trivial,
    fun rule ↦ (rule False False False (by simp [FailedTest])).elim id id⟩

end Logic

noncomputable section

open DDF.Foundations.ProbabilityAndBayesianInference

/-- Both truth values have positive prior probability. -/
abbrev Prior := Set.Ioo (0 : ℝ) 1

/-- Mass of an individual truth value in a Bernoulli prior. -/
def bitMass (p : Prior) (b : Bool) : ℝ := if b then p.val else 1 - p.val

/-- The prior on the two truth values is their product distribution. -/
def priorMass (p a : Prior) (h aux : Bool) : ℝ := bitMass p h * bitMass a aux

/-- Sum a table of atomic masses over a Boolean event. -/
def eventMass (w : Bool → Bool → ℝ) (event : Bool → Bool → Bool) : ℝ :=
  ∑ h : Bool, ∑ aux : Bool, if event h aux then w h aux else 0

/-- The product table is normalized, has the specified marginals, and
assigns the product of the marginals to their intersection. -/
theorem independent_prior_table (p a : Prior) :
    eventMass (priorMass p a) (fun _ _ ↦ true) = 1 ∧
    eventMass (priorMass p a) (fun h _ ↦ h) = p.val ∧
    eventMass (priorMass p a) (fun _ aux ↦ aux) = a.val ∧
    eventMass (priorMass p a) (· && ·) = p.val * a.val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eventMass, priorMass, bitMass] <;> ring

/-- Three conditional probabilities of the failed observation. Field names
indicate which component is true in the conditioning assignment. -/
structure FailureChannel where
  onlyH : unitInterval
  onlyA : unitInterval
  neither : unitInterval

namespace FailureChannel

/-- The joint prediction fixes the fourth likelihood at zero. -/
def likelihood (k : FailureChannel) : Bool → Bool → ℝ
  | true, true => 0
  | true, false => k.onlyH.val
  | false, true => k.onlyA.val
  | false, false => k.neither.val

/-- Joint mass of the failed observation and a truth assignment. -/
def joint (k : FailureChannel) (p a : Prior) (h aux : Bool) : ℝ :=
  priorMass p a h aux * k.likelihood h aux

/-- Marginal probability of the failed observation. -/
def evidence (k : FailureChannel) (p a : Prior) : ℝ :=
  eventMass (k.joint p a) (fun _ _ ↦ true)

/-- Conditional probability given failure, used below on positive evidence. -/
def posterior (k : FailureChannel) (p a : Prior) (event : Bool → Bool → Bool) : ℝ :=
  eventMass (k.joint p a) event / k.evidence p a

variable (k : FailureChannel) (p a : Prior)

/-- Every posterior numerator is a nonnegative submass of the evidence. -/
theorem posterior_mem_unitInterval (event : Bool → Bool → Bool)
    (hz : 0 < k.evidence p a) : k.posterior p a event ∈ Set.Icc (0 : ℝ) 1 := by
  have bit_pos (r : Prior) (b : Bool) : 0 < bitMass r b := by
    cases b <;> simp [bitMass, r.property.1, r.property.2]
  have hj (h aux : Bool) : 0 ≤ k.joint p a h aux := by
    apply mul_nonneg (mul_pos (bit_pos p h) (bit_pos a aux)).le
    cases h <;> cases aux <;>
      simp [likelihood, k.onlyH.property.1, k.onlyA.property.1, k.neither.property.1]
  have cell (h aux : Bool) :
      0 ≤ (if event h aux then k.joint p a h aux else 0) ∧
      (if event h aux then k.joint p a h aux else 0) ≤ k.joint p a h aux := by
    cases event h aux <;> simp [hj]
  refine ⟨div_nonneg ?_ hz.le, (div_le_one hz).2 ?_⟩
  · exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun aux _ ↦ (cell h aux).1
  · unfold evidence eventMass
    simp only [↓reduceIte]
    exact Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun aux _ ↦ (cell h aux).2

/-- The three surviving cells give the total evidence probability. -/
theorem evidence_eq :
    k.evidence p a = p.val * (1 - a.val) * k.onlyH.val +
      (1 - p.val) * a.val * k.onlyA.val + (1 - p.val) * (1 - a.val) * k.neither.val := by
  simp [evidence, eventMass, joint, priorMass, bitMass, likelihood]
  ring

/-- Interior priors make failure observable exactly when at least one of
its three free likelihoods is positive. -/
theorem evidence_pos_iff :
    0 < k.evidence p a ↔ 0 < k.onlyH.val ∨ 0 < k.onlyA.val ∨ 0 < k.neither.val := by
  have h₁ := mul_pos p.property.1 (sub_pos.mpr a.property.2)
  have h₂ := mul_pos (sub_pos.mpr p.property.2) a.property.1
  have h₃ := mul_pos (sub_pos.mpr p.property.2) (sub_pos.mpr a.property.2)
  have n₁ := mul_nonneg h₁.le k.onlyH.property.1
  have n₂ := mul_nonneg h₂.le k.onlyA.property.1
  have n₃ := mul_nonneg h₃.le k.neither.property.1
  rw [evidence_eq]
  constructor
  · contrapose!
    rintro ⟨u, v, w⟩
    simp [le_antisymm u k.onlyH.property.1, le_antisymm v k.onlyA.property.1,
      le_antisymm w k.neither.property.1]
  · rintro (u | v | w)
    · linarith [mul_pos h₁ u]
    · linarith [mul_pos h₂ v]
    · linarith [mul_pos h₃ w]

/-- Only one surviving cell contributes to each truth marginal.
Simultaneous truth has zero posterior, and the remaining cells exhaust the mass. -/
theorem posterior_marginals (hz : 0 < k.evidence p a) :
    k.posterior p a (fun h _ ↦ h) = p.val * (1 - a.val) * k.onlyH.val / k.evidence p a ∧
    k.posterior p a (fun _ aux ↦ aux) = (1 - p.val) * a.val * k.onlyA.val / k.evidence p a ∧
    k.posterior p a (· && ·) = 0 ∧ k.posterior p a (fun _ _ ↦ true) = 1 := by
  refine ⟨?_, ?_, ?_, div_self hz.ne'⟩ <;>
    simp [posterior, eventMass, joint, priorMass, bitMass, likelihood]

/-- The auxiliary has positive posterior when its surviving cell supports the
observation. The ratio then factors into prior odds and a cell likelihood ratio.
The likelihood of failure in the doubly false cell cancels. -/
theorem posterior_ratio (hv : 0 < k.onlyA.val) :
    0 < k.posterior p a (fun _ aux ↦ aux) ∧
    k.posterior p a (fun h _ ↦ h) / k.posterior p a (fun _ aux ↦ aux) =
      ((p.val / (1 - p.val)) / (a.val / (1 - a.val))) *
        BayesFactor k.onlyH.val k.onlyA.val k.onlyH.property.1 hv := by
  have hz := (k.evidence_pos_iff p a).2 (Or.inr (Or.inl hv))
  obtain ⟨hH, hA, _⟩ := k.posterior_marginals p a hz
  rw [hH, hA, div_div_div_cancel_right₀ hz.ne', BayesFactor]
  refine ⟨div_pos (mul_pos (mul_pos (sub_pos.mpr p.property.2) a.property.1) hv) hz, ?_⟩
  field_simp [a.property.1.ne', (sub_pos.mpr p.property.2).ne',
    (sub_pos.mpr a.property.2).ne', hv.ne']

/-- This comparison also covers a zero likelihood for either single failure.
The doubly false cell affects both sides through the same normalizer. -/
theorem posterior_lt_iff (hz : 0 < k.evidence p a) :
    k.posterior p a (fun h _ ↦ h) < k.posterior p a (fun _ aux ↦ aux) ↔
      p.val * (1 - a.val) * k.onlyH.val < (1 - p.val) * a.val * k.onlyA.val := by
  obtain ⟨hH, hA, _⟩ := k.posterior_marginals p a hz
  rw [hH, hA, div_lt_div_iff_of_pos_right hz]

/-- Equal positive likelihoods in the single-failure cells preserve the prior ordering. -/
theorem posterior_lt_iff_of_equal_likelihoods (heq : k.onlyH = k.onlyA)
    (hv : 0 < k.onlyA.val) :
    k.posterior p a (fun h _ ↦ h) < k.posterior p a (fun _ aux ↦ aux) ↔ p.val < a.val := by
  have hz := (k.evidence_pos_iff p a).2 (Or.inr (Or.inl hv))
  rw [k.posterior_lt_iff p a hz, heq, mul_lt_mul_iff_left₀ hv]
  constructor <;> intro h <;> linarith

/-- A component has zero posterior precisely when the observation has
zero likelihood in its sole surviving cell. -/
theorem posterior_zero_iff (hz : 0 < k.evidence p a) :
    (k.posterior p a (fun h _ ↦ h) = 0 ↔ k.onlyH.val = 0) ∧
    (k.posterior p a (fun _ aux ↦ aux) = 0 ↔ k.onlyA.val = 0) := by
  obtain ⟨hH, hA, _⟩ := k.posterior_marginals p a hz
  rw [hH, hA]
  simp [hz.ne', p.property.1.ne', a.property.1.ne',
    (sub_pos.mpr p.property.2).ne', (sub_pos.mpr a.property.2).ne']

/-- With symmetric single-failure likelihoods, the gap between the belief
losses depends on how that common likelihood compares with the marginal
probability of the observation. -/
theorem loss_gap_of_equal_likelihoods (hz : 0 < k.evidence p a) (symm : k.onlyH = k.onlyA) :
    (p.val - k.posterior p a (fun h _ ↦ h)) - (a.val - k.posterior p a (fun _ aux ↦ aux)) =
      (a.val - p.val) * (k.onlyA.val - k.evidence p a) / k.evidence p a := by
  obtain ⟨hH, hA, _⟩ := k.posterior_marginals p a hz
  rw [hH, hA, symm]
  field_simp [hz.ne']
  ring

end FailureChannel

/-- Observing failure of the conjunction itself has unit likelihood in
each surviving assignment. -/
def conjunctionFailure : FailureChannel := ⟨1, 1, 1⟩

namespace conjunctionFailure

variable (p a : Prior)

/-- Uniformly thinning the failed observations preserves the entire
conditional distribution. The common detection probability may be below one. -/
theorem posterior_eq_of_uniform_detection (k : FailureChannel) (event : Bool → Bool → Bool)
    (hu : k.onlyH = k.onlyA) (hw : k.neither = k.onlyA) (hv : 0 < k.onlyA.val) :
    k.posterior p a event = conjunctionFailure.posterior p a event := by
  have cell (h aux : Bool) : k.joint p a h aux = conjunctionFailure.joint p a h aux * k.onlyA.val := by
    cases h <;> cases aux <;>
      simp [FailureChannel.joint, FailureChannel.likelihood, conjunctionFailure, hu, hw]
  have scale (s : Bool → Bool → Bool) : eventMass (k.joint p a) s =
      eventMass (conjunctionFailure.joint p a) s * k.onlyA.val := by
    simp only [eventMass, Finset.sum_mul, ite_mul, zero_mul, cell]
  unfold FailureChannel.posterior FailureChannel.evidence
  rw [scale, scale, mul_div_mul_right _ _ hv.ne']

/-- Conditioning on the complement of the joint prediction is always possible. -/
theorem evidence_formula :
    conjunctionFailure.evidence p a = 1 - p.val * a.val ∧ 0 < 1 - p.val * a.val := by
  constructor
  · rw [FailureChannel.evidence_eq]
    change _ * _ * 1 + _ * _ * 1 + _ * _ * 1 = _
    ring
  · exact sub_pos.mpr ((mul_lt_mul_of_pos_left a.property.2 p.property.1).trans_le
      (by simpa using p.property.2.le))

/-- Closed forms for the two posterior marginals and their ratio. -/
theorem posterior_formulas :
    conjunctionFailure.posterior p a (fun h _ ↦ h) = p.val * (1 - a.val) / (1 - p.val * a.val) ∧
    conjunctionFailure.posterior p a (fun _ aux ↦ aux) = (1 - p.val) * a.val / (1 - p.val * a.val) ∧
    conjunctionFailure.posterior p a (fun h _ ↦ h) / conjunctionFailure.posterior p a (fun _ aux ↦ aux) =
      (p.val / (1 - p.val)) / (a.val / (1 - a.val)) := by
  obtain ⟨mass, pos⟩ := evidence_formula p a
  obtain ⟨hH, hA, _⟩ := conjunctionFailure.posterior_marginals p a (mass.symm ▸ pos)
  have ratio := (conjunctionFailure.posterior_ratio p a (by exact zero_lt_one)).2
  rw [mass] at hH hA
  simpa [conjunctionFailure, BayesFactor] using And.intro hH (And.intro hA ratio)

/-- The decline in each marginal equals the eliminated joint mass times the
component's prior failure probability, divided by the surviving mass. -/
theorem belief_losses :
    p.val - conjunctionFailure.posterior p a (fun h _ ↦ h) =
      p.val * a.val * (1 - p.val) / (1 - p.val * a.val) ∧
    a.val - conjunctionFailure.posterior p a (fun _ aux ↦ aux) =
      p.val * a.val * (1 - a.val) / (1 - p.val * a.val) := by
  obtain ⟨hH, hA, _⟩ := posterior_formulas p a
  rw [hH, hA]
  have nz := (evidence_formula p a).2.ne'
  constructor <;> apply (eq_div_iff nz).2 <;> rw [sub_mul, div_mul_cancel₀ _ nz] <;> ring

/-- The ratio of the two absolute declines equals the ratio of their prior
failure probabilities. Both declines are strictly positive. -/
theorem belief_loss_ratio :
    let dH := p.val - conjunctionFailure.posterior p a (fun h _ ↦ h)
    let dA := a.val - conjunctionFailure.posterior p a (fun _ aux ↦ aux)
    0 < dH ∧ 0 < dA ∧ dH / dA = (1 - p.val) / (1 - a.val) := by
  dsimp only
  obtain ⟨hH, hA⟩ := belief_losses p a
  rw [hH, hA, div_div_div_cancel_right₀ (evidence_formula p a).2.ne']
  have joint := mul_pos p.property.1 a.property.1
  exact ⟨div_pos (mul_pos joint (sub_pos.mpr p.property.2)) (evidence_formula p a).2,
    div_pos (mul_pos joint (sub_pos.mpr a.property.2)) (evidence_formula p a).2,
    mul_div_mul_left _ _ joint.ne'⟩

/-- The hypothesis bears over half of the combined absolute decline exactly
when the auxiliary started with the larger prior. -/
theorem majority_loss_iff :
    let dH := p.val - conjunctionFailure.posterior p a (fun h _ ↦ h)
    let dA := a.val - conjunctionFailure.posterior p a (fun _ aux ↦ aux)
    1 / 2 < dH / (dH + dA) ↔ p.val < a.val := by
  dsimp only
  obtain ⟨posH, posA, ratio⟩ := belief_loss_ratio p a
  rw [lt_div_iff₀ (add_pos posH posA)]
  have order := (one_lt_div posA).symm.trans (ratio ▸ one_lt_div (sub_pos.mpr a.property.2))
  constructor
  · intro h
    have := order.mp (by linarith)
    linarith
  · intro h
    have := order.mpr (by linarith)
    linarith

end conjunctionFailure

section MeasureModel

open MeasureTheory ProbabilityTheory Set

/-- Conditional measures on any probability space give the same two
marginals when independent measurable events face a failed conjunction. -/
theorem conditional_marginals_of_indepSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H A : Set Ω}
    (hH : MeasurableSet H) (hA : MeasurableSet A) (indep : IndepSet H A μ) :
    (μ[H | (H ∩ A)ᶜ]).toReal = μ.real H * (1 - μ.real A) / (1 - μ.real H * μ.real A) ∧
    (μ[A | (H ∩ A)ᶜ]).toReal = (1 - μ.real H) * μ.real A / (1 - μ.real H * μ.real A) := by
  have prod : μ.real (H ∩ A) = μ.real H * μ.real A := by
    simp only [measureReal_def, indep.measure_inter_eq_mul, ENNReal.toReal_mul]
  have total := probReal_compl_eq_one_sub (μ := μ) (hH.inter hA)
  have marginal (S : Set Ω) (sub : H ∩ A ⊆ S) :
      (μ[S | (H ∩ A)ᶜ]).toReal = (μ.real S - μ.real (H ∩ A)) / μ.real (H ∩ A)ᶜ := by
    rw [cond_apply (hH.inter hA).compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [inter_comm (H ∩ A)ᶜ S, ← sdiff_eq, ← measureReal_def μ (S \ (H ∩ A)),
      measureReal_sdiff sub (hH.inter hA), div_eq_inv_mul, measureReal_def μ (H ∩ A)ᶜ]
  rw [marginal H inter_subset_left, marginal A inter_subset_right, total, prod]
  constructor <;> ring

end MeasureModel

section Witnesses

/-- One controlled comparison holds the priors fixed at one half and nine
tenths. Detecting every failure assigns five sixths of the loss to the
hypothesis. Selective detection reverses the posterior ordering and assigns
the larger absolute decline to the auxiliary. Both marginals decline in both tests. -/
theorem same_priors_opposite_attributions :
    ∃ (p a : Prior) (k : FailureChannel),
      p.val = 1 / 2 ∧ a.val = 9 / 10 ∧
      conjunctionFailure.posterior p a (fun h _ ↦ h) = 1 / 11 ∧
      conjunctionFailure.posterior p a (fun _ aux ↦ aux) = 9 / 11 ∧
      (let dH := p.val - conjunctionFailure.posterior p a (fun h _ ↦ h)
       let dA := a.val - conjunctionFailure.posterior p a (fun _ aux ↦ aux)
       dH / (dH + dA) = 5 / 6) ∧
      0 < k.evidence p a ∧
      k.posterior p a (fun h _ ↦ h) = 2 / 5 ∧ k.posterior p a (fun _ aux ↦ aux) = 1 / 5 ∧
      p.val - k.posterior p a (fun h _ ↦ h) < a.val - k.posterior p a (fun _ aux ↦ aux) := by
  let p : Prior := ⟨1 / 2, by constructor <;> norm_num⟩
  let a : Prior := ⟨9 / 10, by constructor <;> norm_num⟩
  let k : FailureChannel := ⟨1, ⟨1 / 18, by constructor <;> norm_num⟩, 1⟩
  refine ⟨p, a, k, ?_⟩
  norm_num [p, a, k, conjunctionFailure, FailureChannel.posterior, FailureChannel.evidence,
    eventMass, FailureChannel.joint, priorMass, bitMass, FailureChannel.likelihood]

end Witnesses

end

end DDF.Epistemics.PopperFalsificationAndDuhemQuine
