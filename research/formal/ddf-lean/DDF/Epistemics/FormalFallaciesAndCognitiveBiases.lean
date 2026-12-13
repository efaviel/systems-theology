import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib

/-!
# Finite countermodels for invalid inferences

An event is a set of possible worlds. Inclusion interprets implication across
worlds, while cardinality gives probability under uniform sampling. Diagnostic
tables record natural counts, so all four cells have a finite interpretation.
The last two models distinguish finite derivations from circular dependencies
and observed agreement from agreement on a whole population.
-/

namespace DDF.Epistemics.FormalFallaciesAndCognitiveBiases

open Finset
open DDF.Foundations.ProbabilityAndBayesianInference (PosteriorOdds)

/-- Uniform frequency of an event within the specified reference class.
Statements interpreting it as a conditional probability use nonempty classes. -/
def share {Ω : Type*} [DecidableEq Ω] (sample event : Finset Ω) : ℚ :=
  ((sample ∩ event).card : ℚ) / sample.card

section Implication

variable {Ω : Type*} {a b : Finset Ω}

/-- Once the forward implication holds, both the converse and the inverse
are valid across worlds exactly when the two events coincide. -/
theorem reverse_inferences_iff_eq (h : a ⊆ b) :
    ((∀ w ∈ b, w ∈ a) ↔ a = b) ∧
    ((∀ w, w ∉ a → w ∉ b) ↔ a = b) := by
  classical
  constructor
  · exact ⟨fun rev ↦ Subset.antisymm h rev, fun eq ↦ eq ▸ Subset.rfl⟩
  · constructor
    · intro inv
      apply Subset.antisymm h
      intro w hw
      by_contra ha
      exact inv w ha hw
    · rintro rfl
      exact fun _ hn ↦ hn

/-- The trigger is sufficient for the signal. World 1 produces the signal
without the trigger, while world 2 realizes the forward premise. -/
theorem affirming_consequent_countermodel :
    let trigger : Finset (Fin 3) := {2}
    let signal : Finset (Fin 3) := {1, 2}
    trigger ⊆ signal ∧ 2 ∈ trigger ∧ 1 ∈ signal ∧ 1 ∉ trigger := by
  decide

/-- Two worlds lack the antecedent. Only one of them lacks the consequent,
even though the same implication holds in every world. -/
theorem denying_antecedent_countermodel :
    let a : Finset (Fin 3) := {2}
    let b : Finset (Fin 3) := {1, 2}
    a ⊆ b ∧ 0 ∉ a ∧ 0 ∉ b ∧ 1 ∉ a ∧ 1 ∈ b := by
  decide

end Implication

section DiagnosticInference

/-- Rows are hypothesis and alternative. Columns are evidence and its absence.
The four cells can be realized by disjoint finite sets of these sizes. -/
structure Counts where
  hit : ℕ
  miss : ℕ
  falseAlarm : ℕ
  clear : ℕ

namespace Counts

def cases (t : Counts) : ℝ := t.hit + (t.miss : ℝ)
def controls (t : Counts) : ℝ := t.falseAlarm + (t.clear : ℝ)
def positives (t : Counts) : ℝ := t.hit + (t.falseAlarm : ℝ)
noncomputable def prior (t : Counts) : ℝ := t.cases / (t.cases + t.controls)
noncomputable def sensitivity (t : Counts) : ℝ := t.hit / t.cases
noncomputable def falsePositiveRate (t : Counts) : ℝ := t.falseAlarm / t.controls
noncomputable def posterior (t : Counts) : ℝ := t.hit / t.positives

/-- Each person belongs to exactly one of the four cells. -/
abbrev Person (t : Counts) := (Fin t.hit ⊕ Fin t.miss) ⊕ (Fin t.falseAlarm ⊕ Fin t.clear)

def hypothesis (t : Counts) : Finset t.Person := univ.disjSum ∅

def evidence (t : Counts) : Finset t.Person :=
  (univ.disjSum ∅).disjSum (univ.disjSum ∅)

/-- The two count ratios have the same numerator. This arithmetic identity uses
total division, including when a reference class is empty. See `conditional_probabilities`
for the interpretation under uniform sampling. -/
theorem conditional_frequencies (t : Counts) :
    (share t.hypothesis t.evidence : ℝ) = t.sensitivity ∧
    (share t.evidence t.hypothesis : ℝ) = t.posterior := by
  have joint : t.hypothesis ∩ t.evidence =
      ((univ : Finset (Fin t.hit)).disjSum (∅ : Finset (Fin t.miss))).disjSum ∅ := by
    ext person
    rcases person with (i | i) | (i | i) <;> simp [hypothesis, evidence]
  unfold share
  rw [inter_comm t.evidence t.hypothesis, joint]
  simp [hypothesis, evidence, sensitivity, posterior, cases, positives]

/-- Positive case and positive-test counts supply both conditioning classes.
Sampling uniformly from them gives sensitivity and posterior, respectively. -/
theorem conditional_probabilities (t : Counts) (hc : 0 < t.cases) (hp : 0 < t.positives) :
    t.hypothesis.Nonempty ∧ t.evidence.Nonempty ∧
    (share t.hypothesis t.evidence : ℝ) = t.sensitivity ∧
    (share t.evidence t.hypothesis : ℝ) = t.posterior := by
  have hcases : (0 : ℝ) < t.hypothesis.card := by simpa [hypothesis, cases] using hc
  have hpos : (0 : ℝ) < t.evidence.card := by simpa [evidence, positives] using hp
  refine ⟨card_pos.mp ?_, card_pos.mp ?_, t.conditional_frequencies⟩
  · exact_mod_cast hcases
  · exact_mod_cast hpos

/-- The same positive observation multiplies prior odds by a likelihood ratio.
After cancellation the two competing positive cell counts determine the odds. -/
theorem updated_odds (t : Counts) (hc : 0 < t.cases) (hf : 0 < t.falseAlarm) :
    PosteriorOdds (t.cases / t.controls) [t.sensitivity / t.falsePositiveRate] =
      t.hit / (t.falseAlarm : ℝ) := by
  have hf' : (0 : ℝ) < t.falseAlarm := by exact_mod_cast hf
  have hk : 0 < t.controls := by unfold controls; positivity
  simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one, sensitivity,
    falsePositiveRate]
  field_simp [hc.ne', hk.ne', hf'.ne']

/-- A positive result makes the hypothesis more likely than its alternative
exactly when true positives outnumber false positives in the population. -/
theorem posterior_majority_iff (t : Counts) (hp : 0 < t.positives) :
    1 / 2 < t.posterior ↔ t.falseAlarm < t.hit := by
  rw [posterior, lt_div_iff₀ hp]
  unfold positives
  have cast_iff : (t.falseAlarm : ℝ) < t.hit ↔ t.falseAlarm < t.hit := by exact_mod_cast Iff.rfl
  rw [← cast_iff]
  constructor <;> intro h <;> linarith

/-- With positive overlap, transposing the conditional preserves its value
exactly when the two off-diagonal cells have equal size. -/
theorem transposed_conditionals_iff (t : Counts) (hh : 0 < t.hit) :
    t.sensitivity = t.posterior ↔ t.miss = t.falseAlarm := by
  have hh' : (0 : ℝ) < t.hit := by exact_mod_cast hh
  have hc : 0 < t.cases := by unfold cases; positivity
  have hp : 0 < t.positives := by unfold positives; positivity
  rw [sensitivity, posterior, div_eq_div_iff hc.ne' hp.ne', mul_right_inj' hh'.ne']
  simp [positives, cases, eq_comm]

end Counts

/-- The test has identical sensitivity and false-positive rate in both
populations. Changing prevalence moves the posterior across one half. -/
theorem base_rate_neglect_countermodel :
    let rare : Counts := ⟨9, 1, 99, 891⟩
    let balanced : Counts := ⟨9, 1, 1, 9⟩
    rare.sensitivity = 9 / 10 ∧ balanced.sensitivity = rare.sensitivity ∧
    rare.falsePositiveRate = 1 / 10 ∧ balanced.falsePositiveRate = rare.falsePositiveRate ∧
    rare.prior = 1 / 100 ∧ balanced.prior = 1 / 2 ∧
    rare.posterior = 1 / 12 ∧ balanced.posterior = 9 / 10 ∧
    rare.posterior < 1 / 2 ∧ 1 / 2 < balanced.posterior := by
  norm_num [Counts.sensitivity, Counts.falsePositiveRate, Counts.prior, Counts.posterior,
    Counts.cases, Counts.controls, Counts.positives]

/-- Here the first row means innocence and the evidence is a match. Ten of
ten thousand innocent people match, alongside the single guilty person. -/
theorem prosecutors_fallacy_countermodel :
    let innocent : Counts := ⟨10, 9990, 1, 0⟩
    innocent.sensitivity = 1 / 1000 ∧ innocent.posterior = 10 / 11 ∧
    innocent.sensitivity ≠ innocent.posterior := by
  norm_num [Counts.sensitivity, Counts.posterior, Counts.cases, Counts.positives]

end DiagnosticInference

section Equivocation

/-- Substituting the stronger claim in every successful defense of the weaker
claim preserves validity exactly when the claims have the same extension. -/
theorem defense_transfer_iff {Ω : Type*} {bailey motte : Finset Ω} (h : bailey ⊆ motte) :
    (∀ evidence : Finset Ω, evidence ⊆ motte → evidence ⊆ bailey) ↔ motte = bailey := by
  constructor
  · intro transfer
    exact Subset.antisymm (transfer motte Subset.rfl) h
  · rintro rfl
    exact fun _ supported ↦ supported

/-- Evidence entails the defensible reading and is compatible with the
ambitious reading, yet leaves a specific world falsifying that reading. -/
theorem motte_and_bailey_countermodel :
    let motte : Finset (Fin 4) := {1, 2, 3}
    let bailey : Finset (Fin 4) := {3}
    let evidence : Finset (Fin 4) := {2, 3}
    bailey ⊂ motte ∧ evidence ⊆ motte ∧ 3 ∈ evidence ∩ bailey ∧
    2 ∈ evidence ∧ 2 ∉ bailey := by
  decide

end Equivocation

section Selection

/-- With two disjoint nonempty strata, dropping one raises the observed rate
exactly when the retained stratum has higher frequency than the omitted one. -/
theorem survivor_bias_iff {Ω : Type*} [DecidableEq Ω] {kept lost : Finset Ω}
    (event : Finset Ω) (hd : Disjoint kept lost) (hk : kept.Nonempty) (hl : lost.Nonempty) :
    share (kept ∪ lost) event < share kept event ↔ share lost event < share kept event := by
  have dk : (0 : ℚ) < kept.card := by exact_mod_cast hk.card_pos
  have dl : (0 : ℚ) < lost.card := by exact_mod_cast hl.card_pos
  have hi : Disjoint (kept ∩ event) (lost ∩ event) :=
    Finset.disjoint_of_subset_left inter_subset_left
      (Finset.disjoint_of_subset_right inter_subset_left hd)
  simp only [share, union_inter_distrib_right, card_union_of_disjoint hd,
    card_union_of_disjoint hi, Nat.cast_add]
  rw [div_lt_div_iff₀ (add_pos dk dl) dk, div_lt_div_iff₀ dl dk]
  constructor <;> intro h <;> linarith

/-- Two of the three survivors and two of the five omitted cases succeed.
Restricting observation to survivors raises the success rate from one half to two thirds. -/
theorem survivorship_selection_countermodel :
    let survivors : Finset (Fin 8) := {0, 1, 2}
    let omitted : Finset (Fin 8) := {3, 4, 5, 6, 7}
    let success : Finset (Fin 8) := {0, 1, 3, 4}
    Disjoint survivors omitted ∧ survivors ∪ omitted = univ ∧
    share survivors success = 2 / 3 ∧ share omitted success = 2 / 5 ∧
    share univ success = 1 / 2 ∧ share univ success < share survivors success := by
  refine ⟨by decide, by decide, ?_⟩
  change (2 : ℚ) / 3 = 2 / 3 ∧ (2 : ℚ) / 5 = 2 / 5 ∧
    (4 : ℚ) / 8 = 1 / 2 ∧ (4 : ℚ) / 8 < 2 / 3
  norm_num

end Selection

section Alternatives

/-- Excluding one option licenses the other throughout a population exactly
when the options cover the population. -/
theorem exhaustive_iff {Ω : Type*} [DecidableEq Ω] (population a b : Finset Ω) :
    (∀ w ∈ population, w ∉ a → w ∈ b) ↔ population ⊆ a ∪ b := by
  constructor
  · intro h w hw
    by_cases ha : w ∈ a
    · exact mem_union_left _ ha
    · exact mem_union_right _ (h w hw ha)
  · intro cover w hw ha
    exact (mem_union.mp (cover hw)).resolve_left ha

/-- Two inhabited, mutually exclusive options omit a third realizable outcome. -/
theorem false_dichotomy_countermodel :
    let a : Finset (Fin 3) := {0}
    let b : Finset (Fin 3) := {1}
    a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ (2 : Fin 3) ∉ a ∪ b := by
  decide

end Alternatives

section Aggregation

/-- Mean of two equally weighted individual observations. -/
def pairMean (x y : ℚ) : ℚ := (x + y) / 2

/-- Even fixing a positive group mean leaves the magnitude of one member's
decline unbounded. The second member exactly compensates for that decline. -/
theorem prescribed_mean_with_decline {m d : ℚ} (hm : 0 < m) (hd : 0 < d) :
    ∃ x y : ℚ, x = -d ∧ x < 0 ∧ 0 < y ∧ pairMean x y = m := by
  refine ⟨-d, 2 * m + d, rfl, neg_lt_zero.mpr hd, by linarith, ?_⟩
  unfold pairMean
  ring

/-- Each row is a group of two people observed at coordinates (exposure,
response). Across group means the response rises with exposure. Within each
group the higher-exposure individual has strictly lower response. -/
theorem ecological_fallacy_countermodel :
    let exposure : Bool → Bool → ℚ := fun group member ↦
      (if group then 2 else 0) + (if member then 1 else 0)
    let response : Bool → Bool → ℚ := fun group member ↦
      (if group then 2 else 0) + (if member then 0 else 1)
    let mean := fun (v : Bool → Bool → ℚ) g ↦ pairMean (v g false) (v g true)
    mean exposure false < mean exposure true ∧ mean response false < mean response true ∧
    ∀ g, exposure g false < exposure g true ∧ response g true < response g false := by
  refine ⟨by norm_num [pairMean], by norm_num [pairMean], ?_⟩
  intro g
  cases g <;> norm_num

end Aggregation

section Decisions

/-- Subtracting the same irrecoverable expenditure from every option preserves
the entire set of maximizing actions, including ties. -/
theorem sunk_cost_maximizers {Action : Type*} (menu : Finset Action) (future : Action → ℚ)
    (sunk : ℚ) (a : Action) :
    (a ∈ menu ∧ ∀ b ∈ menu, future b - sunk ≤ future a - sunk) ↔
      (a ∈ menu ∧ ∀ b ∈ menu, future b ≤ future a) := by
  simp only [sub_le_sub_iff_right]

/-- Crediting continuation alone with the sunk amount reverses a strict
decision precisely when that amount exceeds the future loss from continuing. -/
theorem sunk_cost_reversal_iff (stop cont sunk : ℚ) :
    (cont - sunk < stop - sunk ∧ stop < cont + sunk) ↔
      (cont < stop ∧ stop - cont < sunk) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A two-action budget. Stopping realizes a loss of ten and continuing a
loss of fourteen. Crediting continuation for the ten already spent picks it. -/
theorem sunk_cost_countermodel :
    let future : Bool → ℚ := fun continueAction ↦ if continueAction then -4 else 0
    let sunk : ℚ := 10
    future true - sunk = -14 ∧ future false - sunk = -10 ∧
    future true - sunk < future false - sunk ∧ future false < future true + sunk := by
  norm_num

end Decisions

section IndependentTrials

/-- A nonempty history contributes a common factor that cancels in the count
ratio. When the outcome type is empty, both ratios evaluate to zero. -/
theorem product_history_share {H X : Type*} [Fintype H] [Fintype X] [DecidableEq H]
    [DecidableEq X] (hist : Finset H) (event : Finset X) (hh : hist.Nonempty) :
    share (hist ×ˢ (univ : Finset X)) ((univ : Finset H) ×ˢ event) = share univ event := by
  have hcard : (hist.card : ℚ) ≠ 0 := by exact_mod_cast hh.card_pos.ne'
  simp only [share, product_inter_product, inter_univ, univ_inter, card_product, Nat.cast_mul]
  exact mul_div_mul_left _ _ hcard

/-- With an inhabited outcome type, every nonempty history determines a nonempty
conditioning class and preserves the uniform probability of the next event. -/
theorem product_history_probability {H X : Type*} [Fintype H] [Fintype X] [DecidableEq H]
    [DecidableEq X] [Nonempty X] (hist : Finset H) (event : Finset X) (hh : hist.Nonempty) :
    (hist ×ˢ (univ : Finset X)).Nonempty ∧
    share (hist ×ˢ (univ : Finset X)) ((univ : Finset H) ×ˢ event) = share univ event :=
  ⟨hh.product Finset.univ_nonempty, product_history_share hist event hh⟩

/-- After any positive number of heads, tails still has its original fair
probability. The conditioning event itself has mass one in two to the nth power. -/
theorem gamblers_fallacy_countermodel (n : ℕ) (hn : 0 < n) :
    let histories := (univ : Finset (Fin n → Bool))
    let streak : Finset (Fin n → Bool) := {fun _ ↦ true}
    let coin := (univ : Finset Bool)
    share histories streak = 1 / (2 : ℚ) ^ n ∧ share histories streak < 1 ∧
    share coin {false} = 1 / 2 ∧
    share (streak ×ˢ coin) (histories ×ˢ {false}) = share coin {false} := by
  dsimp only
  have mass : share (univ : Finset (Fin n → Bool)) {fun _ ↦ true} = 1 / (2 : ℚ) ^ n := by
    simp [share]
  refine ⟨mass, ?_, by simp [share], (product_history_probability _ _ (singleton_nonempty _)).2⟩
  rw [mass]
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) hn.ne')

end IndependentTrials

section Warrant

/-- Finite proofs begin with a supplied fact and apply directed inference
rules. An edge by itself supplies no starting fact. -/
inductive Grounded {α : Type*} (facts : α → Prop) (step : α → α → Prop) : α → Prop
  | given {a} : facts a → Grounded facts step a
  | infer {a b} : Grounded facts step a → step a b → Grounded facts step b

/-- Adding a self-justification rule for every proposition leaves the entire
derivable theory unchanged, whatever other facts and rules are present. -/
theorem grounded_self_steps_iff {α : Type*} (facts : α → Prop) (step : α → α → Prop) (a : α) :
    Grounded facts (fun x y ↦ step x y ∨ x = y) a ↔ Grounded facts step a := by
  constructor
  · intro proof
    induction proof with
    | given h => exact .given h
    | infer _ edge ih =>
      rcases edge with h | rfl
      · exact .infer ih h
      · exact ih
  · intro proof
    induction proof with
    | given h => exact .given h
    | infer _ edge ih => exact .infer ih (.inl edge)

/-- Even a two-way cycle and both self-loops ground nothing without a seed.
Supplying the conclusion as a premise derives it, and supplying either seed
then grounds both vertices of this particular cycle. -/
theorem circular_proof_countermodel :
    let rules := fun x y : Bool ↦ x = y ∨ x = !y
    (∀ a : Bool, Grounded (fun x ↦ x = a) rules a) ∧
    (∀ a : Bool, ¬ Grounded (fun _ ↦ False) rules a) ∧
    (∀ a b : Bool, Grounded (fun x ↦ x = a) rules b) := by
  dsimp only
  refine ⟨fun _ ↦ .given rfl, ?_, ?_⟩
  · intro a proof
    induction proof with
    | given h => exact h
    | infer _ _ ih => exact ih
  · intro a b
    refine Grounded.infer (a := a) (.given rfl) ?_
    cases a <;> cases b <;> decide

end Warrant

section Extrapolation

/-- Every proper sample leaves two possible population predicates with
identical observations. One holds everywhere and the other fails at a
specific omitted member. -/
theorem proper_sample_underdetermines {Ω : Type*} {sample population : Finset Ω}
    (h : sample ⊂ population) :
    ∃ good bad : Ω → Prop, (∀ x ∈ sample, good x ∧ bad x) ∧
      (∀ x ∈ population, good x) ∧ ∃ x ∈ population, ¬ bad x := by
  obtain ⟨outside, hp, hs⟩ := (ssubset_iff_of_subset h.subset).mp h
  exact ⟨fun x ↦ x ∈ population, fun x ↦ x ∈ sample,
    fun _ hx ↦ ⟨h.subset hx, hx⟩, fun _ hx ↦ hx, outside, hp, hs⟩

/-- A sampler reporting just the two successes has perfect observed frequency.
Exactly half the population passes and a named unsampled member fails. -/
theorem hasty_generalization_countermodel :
    let sample : Finset (Fin 4) := {0, 1}
    let passes : Finset (Fin 4) := {0, 1}
    sample.Nonempty ∧ (∀ x ∈ sample, x ∈ passes) ∧ (3 : Fin 4) ∉ passes ∧
    share sample passes = 1 ∧ share univ passes = 1 / 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change (2 : ℚ) / 2 = 1 ∧ (2 : ℚ) / 4 = 1 / 2
  norm_num

end Extrapolation

end DDF.Epistemics.FormalFallaciesAndCognitiveBiases
