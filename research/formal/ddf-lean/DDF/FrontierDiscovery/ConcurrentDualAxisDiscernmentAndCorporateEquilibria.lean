import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards
import DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture

/-!
# Concurrent Dual-Axis Discernment, Zero-Remainder Inference, and Corporate Strategic Equilibria

This standalone mathematical module formalizes two coupled domains:

## Part I: Concurrent Non-Exclusive Dual-Axis Discernment and the Zero-Remainder-Inference Law

1. **Joint Open-World Dual-Axis Probability Space (`DualAxisModel k`)**:
   Models a finite joint probability distribution over two non-exclusive explanatory axes
   `(A_1, A_2)` on `Option (Fin k) × Bool`. Axis 1 partitions exhaustively into `k`
   enumerated modeled hypotheses `H_i` (`some i`, `i : Fin k`) together with an unmodeled
   open-world residual `U_1` (`none`), while Axis 2 is a non-exclusive binary condition
   (`true` for `A_2`, `false` for `¬ A_2`) carrying an arbitrary joint distribution with
   Axis 1.
2. **Dual-Axis Non-Exclusivity (`positive_axis1_does_not_zero_axis2`)**:
   Proves that confirming any modeled hypothesis `H_i` on Axis 1 is jointly consistent
   with strictly positive Axis 2 posterior `P(A_2 | H_i) > 0`, including exact invariance
   `P(A_2 | H_i) = P(A_2)` under independence and strict elevation `P(A_2 | H_i) > P(A_2)`
   under synergy, refuting mutual-exclusivity reductionism.
3. **Zero-Remainder-Inference Law (`elimination_of_enumerated_hypotheses_bounded_below_one`,
   `elimination_reaches_one_iff_zero_unmodeled_not_axis2`,
   `pure_unmodeled_axis1_yields_zero_axis2_after_elimination`)**:
   Proves that refuting every enumerated Axis 1 hypothesis `H_1, ..., H_k` yields the exact
   closed-form identity
   `P(A_2 | ¬ H_1 ∧ ... ∧ ¬ H_k) = P(U_1 ∧ A_2) / P(U_1) = 1 - P(U_1 ∧ ¬ A_2) / P(U_1)`,
   which (under `P(U_1) > 0`) is strictly less than `1` if and only if `P(U_1 ∧ ¬ A_2) > 0`.
   Whenever the open-world non-Axis-2 residual carries positive mass, refuting an enumerated
   list of Axis 1 causes therefore never forces certainty on Axis 2, and for every `k ≥ 1`
   can even yield `P(A_2 | ¬ H_1 ∧ ... ∧ ¬ H_k) = 0` despite positive Axis 2 prior when all
   unmodeled residual mass lies outside `A_2`.
4. **Concurrent Asymmetric Protection Rule (`concurrent_least_coercive_protection_dominates_serial_waiting`)**:
   Cross-links directly to `DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards.Costs`
   and `Tier`. Proves the exact excess-harm identity for serial waiting relative to
   concurrent least-coercive protection:
   `E[Harm_serial] - E[Harm_concurrent] = p * h_delay + (1 - q) * ((p - c.threshold) * (c.fp + c.fn))`,
   establishing strict expected-harm dominance of concurrent triage whenever acute risk
   meets or exceeds the safety threshold (`c.threshold ≤ p`) and delay hazard is positive
   (`0 < h_delay`), along with strict dominance of lower-coercion protection over higher
   coercion at equal protective efficacy on `c_low.threshold ≤ p < 1` and a sharp
   below-threshold waiting boundary.

## Part II: Corporate Responsibility Without a Corporate Soul

1. **Non-Additive Emergent Harm Without a Group Mind
   (`emergent_harm_nash_despite_universal_local_dispreference`)**:
   Models an `n`-agent institutional strategic game (`Fin n`, `2 ≤ n`) in which every agent
   carries an explicit role tuple `(knowledge, authority, consent, benefit, coercion,
   resistanceOpportunity, currentAuthority)`, chooses `comply` or `disclose`, strictly
   penalizes corporate harm locally, and receives zero private taste for harm. Proves that
   a pure Nash equilibrium `a* = allComply` exists with strictly positive, strictly
   superadditive, provably non-additive corporate harm `H(a*) = h_0 * n^2 > 0`, even though
   every single agent strictly prefers the zero-harm cooperative profile `a_clean = allDisclose`.
2. **Role-Indexed Culpability vs. Inherited Repair Duty Separation
   (`role_indexed_culpability_separates_from_repair_duty`)**:
   Defines an exact monotonic originating culpability index on
   `(knowledge, authority, consent, coercion, resistanceOpportunity)` and an inherited
   institutional repair duty index on `(currentAuthority, benefit)` over unrepaired harm.
   Proves that a successor officer with zero originating consent and zero originating
   knowledge has zero originating guilt yet strictly positive inherited repair duty when
   holding `currentAuthority > 0`, whereas a coerced low-authority subordinate has strictly
   lower culpability than an uncoerced high-authority decision-maker (breaking uniform
   collective-guilt flattening).
3. **Cheap-Talk Apology Equilibrium Invariance and Structural Reform Elimination
   (`cheap_talk_apology_preserves_harm_nash_set`,
   `apology_invariance_vs_structural_reform_elimination`)**:
   Defines a cheap-talk apology operator `apologize` (and arbitrary apology sequences
   `applyApologies`) updating public statements while leaving role authority, access,
   secrecy, payoff matrix, and harm functional unchanged. Proves exact equality of the
   pure Nash equilibrium set (preserving `a*` with `H(a*) > 0`), contrasted against
   structural accountability reform (`structuralReform`), which removes implicated access
   and secrecy, eliminates `a*`, and under full whistleblower protection uniquely
   implements the zero-harm equilibrium `allDisclose`. Cross-links directly to
   `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture`.

## Explicit Scope and Modeling Boundaries

- **Discrete open-world dual-axis space**: Axis 1 partitions into finitely many enumerated
  hypotheses plus one open-world residual `U_1`, and Axis 2 is binary. Continuous state
  spaces and multi-valued Axis 2 spectra extend the same Bayes identity by replacing finite
  sums with integrals.
- **Triage additivity**: Concurrent triage models expected harm as additive across
  false-positive friction, unmitigated acute harm, delay hazard, and shared Axis 2
  assessment cost. Non-linear interaction costs between interventions require a joint
  bivariate loss table.
- **Normal-form corporate games**: Part II studies simultaneous pure-strategy Nash
  equilibria over finite `n`-agent officeholder profiles (`n ≥ 2`). Coalitional deviations,
  repeated-game trigger strategies, and bounded-rationality dynamics alter equilibrium
  selection while preserving cheap-talk payoff invariance.
- **Role-index parameterization**: `originatingCulpability` and `inheritedRepairDuty`
  provide canonical multiplicative indices capturing exact coordinate monotonicity,
  orthogonality of originating guilt and successor office duty, and strict stratification
  by authority and coercion.
-/

namespace DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria

open Finset
open scoped BigOperators

/-! ## Computable Combinatorial Preliminaries -/

/-- Event that modeled hypothesis `H_i` holds on Axis 1. -/
def eventH {k : ℕ} (i : Fin k) : Finset (Option (Fin k) × Bool) :=
  Finset.univ.filter fun ω => ω.1 = some i

/-- Event that the unmodeled open-world residual `U_1` holds on Axis 1. -/
def eventU1 (k : ℕ) : Finset (Option (Fin k) × Bool) :=
  Finset.univ.filter fun ω => ω.1 = none

/-- Event that Axis 2 condition `A_2` holds. -/
def eventA2 (k : ℕ) : Finset (Option (Fin k) × Bool) :=
  Finset.univ.filter fun ω => ω.2 = true

/-- Event that Axis 2 condition `¬ A_2` holds. -/
def eventNotA2 (k : ℕ) : Finset (Option (Fin k) × Bool) :=
  Finset.univ.filter fun ω => ω.2 = false

/-- Event that every enumerated Axis 1 hypothesis `H_1, ..., H_k` is refuted. -/
def eventAllEnumeratedRefuted (k : ℕ) : Finset (Option (Fin k) × Bool) :=
  Finset.univ.filter fun ω => ∀ i : Fin k, ω.1 ≠ some i

/-- Binary institutional action available to each officeholder:
`comply` participates in suppression or cover-up; `disclose` resists and discloses. -/
inductive OfficeAction where
  | comply
  | disclose
  deriving DecidableEq

/-- Unilateral deviation of agent `i` to action `act` in action profile `a`. -/
def deviate {n : ℕ} (a : Fin n → OfficeAction) (i : Fin n) (act : OfficeAction) :
    Fin n → OfficeAction :=
  fun j => if j = i then act else a j

/-- Profile where every agent complies with institutional suppression. -/
def allComply {n : ℕ} : Fin n → OfficeAction := fun _ => .comply

/-- Globally cooperative zero-harm profile where every agent discloses. -/
def allDisclose {n : ℕ} : Fin n → OfficeAction := fun _ => .disclose

/-- Count of officeholders choosing `comply` in profile `a`. -/
def complyCount {n : ℕ} (a : Fin n → OfficeAction) : ℕ :=
  (Finset.univ.filter fun j : Fin n => a j = .comply).card

theorem eventH_eq_pair {k : ℕ} (i : Fin k) :
    eventH i = {(some i, true), (some i, false)} := by
  ext ⟨x, b⟩
  simp only [eventH, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b with
  | true => simp
  | false => simp

theorem eventU1_eq_pair (k : ℕ) :
    eventU1 k = {(none, true), (none, false)} := by
  ext ⟨x, b⟩
  simp only [eventU1, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b with
  | true => simp
  | false => simp

theorem eventA2_inter_eventH {k : ℕ} (i : Fin k) :
    eventA2 k ∩ eventH i = {(some i, true)} := by
  ext ⟨x, b⟩
  simp only [eventA2, eventH, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem eventU1_inter_eventA2 (k : ℕ) :
    eventU1 k ∩ eventA2 k = {(none, true)} := by
  ext ⟨x, b⟩
  simp only [eventU1, eventA2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, Prod.mk.injEq, iff_self]

theorem eventU1_inter_eventNotA2 (k : ℕ) :
    eventU1 k ∩ eventNotA2 k = {(none, false)} := by
  ext ⟨x, b⟩
  simp only [eventU1, eventNotA2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, Prod.mk.injEq, iff_self]

/-- Refuting every enumerated Axis 1 hypothesis `H_1, ..., H_k` coincides identically
with the unmodeled open-world residual event `U_1`. -/
theorem eventAllEnumeratedRefuted_eq_eventU1 (k : ℕ) :
    eventAllEnumeratedRefuted k = eventU1 k := by
  ext ⟨x, b⟩
  simp only [eventAllEnumeratedRefuted, eventU1, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x with
  | none =>
    exact ⟨fun _ => rfl, fun _ i h => by cases h⟩
  | some j =>
    exact ⟨fun h => (h j rfl).elim, fun h => by cases h⟩

theorem deviate_self {n : ℕ} (a : Fin n → OfficeAction) (i : Fin n) (act : OfficeAction) :
    deviate a i act i = act := by
  simp [deviate]

theorem deviate_of_ne {n : ℕ} (a : Fin n → OfficeAction) {i j : Fin n} (hji : j ≠ i)
    (act : OfficeAction) :
    deviate a i act j = a j := by
  simp [deviate, hji]

theorem deviate_eq_self {n : ℕ} (a : Fin n → OfficeAction) (i : Fin n) :
    deviate a i (a i) = a := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [deviate]
  · simp [deviate, hji]

theorem exists_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro h
    have hv : (1 : ℕ) = i.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro h
    have hv : (0 : ℕ) = i.val := congrArg Fin.val h
    omega

theorem complyCount_allDisclose {n : ℕ} :
    complyCount (allDisclose (n := n)) = 0 := by
  have hset : (Finset.univ.filter fun j : Fin n => allDisclose j = .comply) = ∅ := by
    ext j
    simp [allDisclose]
  rw [complyCount, hset, Finset.card_empty]

theorem complyCount_allComply {n : ℕ} :
    complyCount (allComply (n := n)) = n := by
  have hset : (Finset.univ.filter fun j : Fin n => allComply j = .comply) = Finset.univ := by
    ext j
    simp [allComply]
  rw [complyCount, hset, Finset.card_univ, Fintype.card_fin]

theorem complyCount_deviate_allDisclose_comply {n : ℕ} (i : Fin n) :
    complyCount (deviate allDisclose i .comply) = 1 := by
  have hset :
      (Finset.univ.filter fun j : Fin n => deviate allDisclose i .comply j = .comply) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      deviate, allDisclose]
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  rw [complyCount, hset, Finset.card_singleton]

theorem complyCount_deviate_of_comply_to_disclose {n : ℕ}
    (a : Fin n → OfficeAction) (i : Fin n) (hi : a i = .comply) :
    complyCount (deviate a i .disclose) + 1 = complyCount a := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => a j = .comply
  have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hset :
      (Finset.univ.filter fun j : Fin n => deviate a i .disclose j = .comply) = S.erase i := by
    ext j
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    by_cases hji : j = i
    · subst hji
      rw [deviate_self]
      exact ⟨fun h => (by cases h.2), fun h => (h.1 rfl).elim⟩
    · rw [deviate_of_ne a hji]
      exact ⟨fun h => ⟨hji, h⟩, fun h => h.2⟩
  rw [complyCount, complyCount, hset]
  exact Finset.card_erase_add_one hmem

noncomputable section

private theorem nonneg_mul_le_mul {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  (mul_le_mul_of_nonneg_right hab hc).trans (mul_le_mul_of_nonneg_left hcd hb)

/-!
## Part I: Concurrent Non-Exclusive Dual-Axis Discernment and Zero-Remainder Inference
-/

section PartIDualAxisDiscernment

/-- Joint finite probability model over two non-exclusive explanatory axes:
Axis 1 partitions into `k` enumerated modeled hypotheses (`some i`, `i : Fin k`)
together with an unmodeled open-world residual (`none`), while Axis 2 is a binary
explanatory condition (`true` for `A_2`, `false` for `¬ A_2`). -/
structure DualAxisModel (k : ℕ) where
  mass : Option (Fin k) × Bool → ℝ
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_sum : ∑ ω : Option (Fin k) × Bool, mass ω = 1

/-- Probability of any finite event `S` under joint dual-axis model `M`. -/
def DualAxisModel.prob {k : ℕ} (M : DualAxisModel k)
    (S : Finset (Option (Fin k) × Bool)) : ℝ :=
  ∑ ω ∈ S, M.mass ω

/-- Conditional probability `P(E | C) = P(E ∩ C) / P(C)`. -/
def DualAxisModel.condProb {k : ℕ} (M : DualAxisModel k)
    (E C : Finset (Option (Fin k) × Bool)) : ℝ :=
  M.prob (E ∩ C) / M.prob C

theorem DualAxisModel.prob_nonneg {k : ℕ} (M : DualAxisModel k)
    (S : Finset (Option (Fin k) × Bool)) :
    0 ≤ M.prob S :=
  Finset.sum_nonneg fun ω _ => M.mass_nonneg ω

theorem DualAxisModel.prob_eventH {k : ℕ} (M : DualAxisModel k) (i : Fin k) :
    M.prob (eventH i) = M.mass (some i, true) + M.mass (some i, false) := by
  rw [DualAxisModel.prob, eventH_eq_pair, Finset.sum_pair]
  intro h
  exact Bool.noConfusion (Prod.mk.inj h).2

theorem DualAxisModel.prob_eventU1 {k : ℕ} (M : DualAxisModel k) :
    M.prob (eventU1 k) = M.mass (none, true) + M.mass (none, false) := by
  rw [DualAxisModel.prob, eventU1_eq_pair, Finset.sum_pair]
  intro h
  exact Bool.noConfusion (Prod.mk.inj h).2

theorem DualAxisModel.prob_eventA2_inter_eventH {k : ℕ} (M : DualAxisModel k) (i : Fin k) :
    M.prob (eventA2 k ∩ eventH i) = M.mass (some i, true) := by
  rw [DualAxisModel.prob, eventA2_inter_eventH, Finset.sum_singleton]

theorem DualAxisModel.prob_eventU1_inter_eventA2 {k : ℕ} (M : DualAxisModel k) :
    M.prob (eventU1 k ∩ eventA2 k) = M.mass (none, true) := by
  rw [DualAxisModel.prob, eventU1_inter_eventA2, Finset.sum_singleton]

theorem DualAxisModel.prob_eventU1_inter_eventNotA2 {k : ℕ} (M : DualAxisModel k) :
    M.prob (eventU1 k ∩ eventNotA2 k) = M.mass (none, false) := by
  rw [DualAxisModel.prob, eventU1_inter_eventNotA2, Finset.sum_singleton]

theorem DualAxisModel.prob_eventU1_decomp {k : ℕ} (M : DualAxisModel k) :
    M.prob (eventU1 k ∩ eventA2 k) + M.prob (eventU1 k ∩ eventNotA2 k) = M.prob (eventU1 k) := by
  rw [M.prob_eventU1_inter_eventA2, M.prob_eventU1_inter_eventNotA2, M.prob_eventU1]

theorem DualAxisModel.prob_eventA2 {k : ℕ} (M : DualAxisModel k) :
    M.prob (eventA2 k) = M.mass (none, true) + ∑ i : Fin k, M.mass (some i, true) := by
  dsimp only [DualAxisModel.prob, eventA2]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  dsimp only
  have hinner : ∀ x : Option (Fin k),
      (∑ b : Bool, if b = true then M.mass (x, b) else 0) = M.mass (x, true) := by
    intro x
    rw [Fintype.sum_bool]
    simp
  simp_rw [hinner]
  rw [Fintype.sum_option]

/-- Axis 1 partitions the probability mass exhaustively across the unmodeled residual
`U_1` and the `k` enumerated modeled hypotheses `H_1, ..., H_k`. -/
theorem DualAxisModel.prob_axis1_partition {k : ℕ} (M : DualAxisModel k) :
    M.prob (eventU1 k) + ∑ i : Fin k, M.prob (eventH i) = 1 := by
  have h := M.mass_sum
  rw [Fintype.sum_prod_type, Fintype.sum_option] at h
  simp_rw [Fintype.sum_bool] at h
  rw [M.prob_eventU1]
  simp_rw [M.prob_eventH]
  exact h

/-- Whenever joint mass on `(H_i, A_2)` is positive, confirming `H_i` yields a strictly
positive Axis 2 conditional probability `P(A_2 | H_i) ∈ (0, 1]`. -/
theorem condProb_axis2_given_H_pos {k : ℕ} (M : DualAxisModel k) (i : Fin k)
    (hpos : 0 < M.mass (some i, true)) :
    0 < M.prob (eventH i) ∧
    0 < M.condProb (eventA2 k) (eventH i) ∧
    M.condProb (eventA2 k) (eventH i) ≤ 1 := by
  have hH_pos : 0 < M.prob (eventH i) := by
    rw [M.prob_eventH]
    have hnf : 0 ≤ M.mass (some i, false) := M.mass_nonneg (some i, false)
    linarith
  have hnum : M.prob (eventA2 k ∩ eventH i) = M.mass (some i, true) :=
    M.prob_eventA2_inter_eventH i
  refine ⟨hH_pos, ?_, ?_⟩
  · dsimp only [DualAxisModel.condProb]
    rw [hnum]
    exact div_pos hpos hH_pos
  · dsimp only [DualAxisModel.condProb]
    rw [hnum, div_le_one hH_pos, M.prob_eventH]
    have hnf : 0 ≤ M.mass (some i, false) := M.mass_nonneg (some i, false)
    linarith

/-- Construct a joint dual-axis model from an Axis 1 marginal `p₁` and per-state Axis 2
conditional probabilities `q : Option (Fin k) → ℝ` lying in `[0, 1]`. -/
def mkConditionalModel {k : ℕ}
    (p₁ : Option (Fin k) → ℝ)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x)
    (hp₁_sum : ∑ x : Option (Fin k), p₁ x = 1)
    (q : Option (Fin k) → ℝ)
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_le_one : ∀ x, q x ≤ 1) : DualAxisModel k where
  mass ω := p₁ ω.1 * (if ω.2 then q ω.1 else 1 - q ω.1)
  mass_nonneg := by
    rintro ⟨x, b⟩
    cases b with
    | false =>
      have hf : (if (false : Bool) then q x else 1 - q x) = 1 - q x := by simp
      change 0 ≤ p₁ x * (if (false : Bool) then q x else 1 - q x)
      rw [hf]
      exact mul_nonneg (hp₁_nonneg x) (sub_nonneg.mpr (hq_le_one x))
    | true =>
      have ht : (if (true : Bool) then q x else 1 - q x) = q x := by simp
      change 0 ≤ p₁ x * (if (true : Bool) then q x else 1 - q x)
      rw [ht]
      exact mul_nonneg (hp₁_nonneg x) (hq_nonneg x)
  mass_sum := by
    rw [Fintype.sum_prod_type]
    dsimp only
    have hrow : ∀ x : Option (Fin k),
        (∑ b : Bool, p₁ x * (if b then q x else 1 - q x)) = p₁ x := by
      intro x
      rw [Fintype.sum_bool]
      have ht : (if (true : Bool) then q x else 1 - q x) = q x := by simp
      have hf : (if (false : Bool) then q x else 1 - q x) = 1 - q x := by simp
      rw [ht, hf]
      ring
    simp_rw [hrow]
    exact hp₁_sum

theorem prob_eventH_mkConditionalModel {k : ℕ}
    (p₁ : Option (Fin k) → ℝ) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x)
    (hp₁_sum : ∑ x : Option (Fin k), p₁ x = 1)
    (q : Option (Fin k) → ℝ) (hq_nonneg : ∀ x, 0 ≤ q x) (hq_le_one : ∀ x, q x ≤ 1)
    (i : Fin k) :
    (mkConditionalModel p₁ hp₁_nonneg hp₁_sum q hq_nonneg hq_le_one).prob (eventH i) =
      p₁ (some i) := by
  rw [DualAxisModel.prob_eventH]
  dsimp only [mkConditionalModel]
  have ht : (if (true : Bool) then q (some i) else 1 - q (some i)) = q (some i) := by simp
  have hf : (if (false : Bool) then q (some i) else 1 - q (some i)) = 1 - q (some i) := by simp
  rw [ht, hf]
  ring

theorem prob_eventU1_mkConditionalModel {k : ℕ}
    (p₁ : Option (Fin k) → ℝ) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x)
    (hp₁_sum : ∑ x : Option (Fin k), p₁ x = 1)
    (q : Option (Fin k) → ℝ) (hq_nonneg : ∀ x, 0 ≤ q x) (hq_le_one : ∀ x, q x ≤ 1) :
    (mkConditionalModel p₁ hp₁_nonneg hp₁_sum q hq_nonneg hq_le_one).prob (eventU1 k) =
      p₁ none := by
  rw [DualAxisModel.prob_eventU1]
  dsimp only [mkConditionalModel]
  have ht : (if (true : Bool) then q none else 1 - q none) = q none := by simp
  have hf : (if (false : Bool) then q none else 1 - q none) = 1 - q none := by simp
  rw [ht, hf]
  ring

theorem condProb_eventA2_given_eventH_mkConditionalModel {k : ℕ}
    (p₁ : Option (Fin k) → ℝ) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x)
    (hp₁_sum : ∑ x : Option (Fin k), p₁ x = 1)
    (q : Option (Fin k) → ℝ) (hq_nonneg : ∀ x, 0 ≤ q x) (hq_le_one : ∀ x, q x ≤ 1)
    (i : Fin k) (hi : p₁ (some i) ≠ 0) :
    (mkConditionalModel p₁ hp₁_nonneg hp₁_sum q hq_nonneg hq_le_one).condProb
        (eventA2 k) (eventH i) = q (some i) := by
  rw [DualAxisModel.condProb, DualAxisModel.prob_eventA2_inter_eventH,
    prob_eventH_mkConditionalModel]
  dsimp only [mkConditionalModel]
  have ht : (if (true : Bool) then q (some i) else 1 - q (some i)) = q (some i) := by simp
  rw [ht, mul_div_cancel_left₀ _ hi]

theorem prob_eventA2_mkConditionalModel {k : ℕ}
    (p₁ : Option (Fin k) → ℝ) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x)
    (hp₁_sum : ∑ x : Option (Fin k), p₁ x = 1)
    (q : Option (Fin k) → ℝ) (hq_nonneg : ∀ x, 0 ≤ q x) (hq_le_one : ∀ x, q x ≤ 1) :
    (mkConditionalModel p₁ hp₁_nonneg hp₁_sum q hq_nonneg hq_le_one).prob (eventA2 k) =
      ∑ x : Option (Fin k), p₁ x * q x := by
  rw [DualAxisModel.prob_eventA2, Fintype.sum_option]
  dsimp only [mkConditionalModel]
  have ht : ∀ x : Option (Fin k), (if (true : Bool) then q x else 1 - q x) = q x :=
    fun _ => by simp
  rw [ht none]
  congr 1

/-- Uniform Axis 1 marginal assigning positive weight `1 / (k + 1)` to every modeled
hypothesis `H_i` and to the unmodeled open-world residual `U_1`. -/
def uniformAxis1 (k : ℕ) : Option (Fin k) → ℝ :=
  fun _ => 1 / ((k : ℝ) + 1)

theorem uniformAxis1_pos (k : ℕ) (x : Option (Fin k)) : 0 < uniformAxis1 k x := by
  dsimp only [uniformAxis1]
  positivity

theorem uniformAxis1_sum (k : ℕ) : ∑ x : Option (Fin k), uniformAxis1 k x = 1 := by
  dsimp only [uniformAxis1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_one_div_cancel (by positivity : ((k : ℝ) + 1) ≠ 0)

/-- **Theorem 1 (Dual-Axis Non-Exclusivity):**
Confirming any modeled Axis 1 hypothesis `H_i` is jointly consistent with strictly
positive Axis 2 probability `P(A_2 | H_i) > 0`, realizing both exact independence
(`P(A_2 | H_i) = P(A_2)`) and strict positive synergy (`P(A_2 | H_i) > P(A_2)`) with
strictly positive open-world residual `P(U_1) > 0`, thereby refuting mutual-exclusivity
reductionism across explanatory axes. -/
theorem positive_axis1_does_not_zero_axis2 {k : ℕ} (i : Fin k)
    {p₂ : ℝ} (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) :
    (∀ M : DualAxisModel k, 0 < M.mass (some i, true) →
      0 < M.prob (eventH i) ∧ 0 < M.condProb (eventA2 k) (eventH i)) ∧
    (∃ M_ind : DualAxisModel k,
      0 < M_ind.prob (eventH i) ∧
      0 < M_ind.prob (eventU1 k) ∧
      M_ind.prob (eventA2 k) = p₂ ∧
      M_ind.condProb (eventA2 k) (eventH i) = M_ind.prob (eventA2 k) ∧
      0 < M_ind.condProb (eventA2 k) (eventH i)) ∧
    (∃ M_syn : DualAxisModel k,
      0 < M_syn.prob (eventH i) ∧
      0 < M_syn.prob (eventU1 k) ∧
      0 < M_syn.prob (eventA2 k) ∧
      M_syn.prob (eventA2 k) < M_syn.condProb (eventA2 k) (eventH i)) ∧
    ¬ (∀ M : DualAxisModel k, 0 < M.prob (eventH i) →
        M.condProb (eventA2 k) (eventH i) = 0) := by
  have hp₁_nonneg : ∀ x : Option (Fin k), 0 ≤ uniformAxis1 k x :=
    fun x => (uniformAxis1_pos k x).le
  have hp₁_sum : ∑ x : Option (Fin k), uniformAxis1 k x = 1 := uniformAxis1_sum k
  have hp₁_i_pos : 0 < uniformAxis1 k (some i) := uniformAxis1_pos k (some i)
  have hp₁_none_pos : 0 < uniformAxis1 k none := uniformAxis1_pos k none
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp₁_i_lt_one : uniformAxis1 k (some i) < 1 := by
    dsimp only [uniformAxis1]
    rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    linarith
  let M_ind : DualAxisModel k :=
    mkConditionalModel (uniformAxis1 k) hp₁_nonneg hp₁_sum
      (fun _ => p₂) (fun _ => hp₂_pos.le) (fun _ => hp₂_lt.le)
  have hInd_H : M_ind.prob (eventH i) = uniformAxis1 k (some i) :=
    prob_eventH_mkConditionalModel _ _ _ _ _ _ i
  have hInd_U1 : M_ind.prob (eventU1 k) = uniformAxis1 k none :=
    prob_eventU1_mkConditionalModel _ _ _ _ _ _
  have hInd_A2 : M_ind.prob (eventA2 k) = p₂ := by
    rw [prob_eventA2_mkConditionalModel, ← Finset.sum_mul, hp₁_sum, one_mul]
  have hInd_cond : M_ind.condProb (eventA2 k) (eventH i) = p₂ :=
    condProb_eventA2_given_eventH_mkConditionalModel _ _ _ _ _ _ i hp₁_i_pos.ne'
  let q_syn : Option (Fin k) → ℝ := fun x => if x = some i then 3 / 4 else 1 / 4
  have hq_syn_nonneg : ∀ x, 0 ≤ q_syn x := by
    intro x
    dsimp only [q_syn]
    split_ifs <;> norm_num
  have hq_syn_le_one : ∀ x, q_syn x ≤ 1 := by
    intro x
    dsimp only [q_syn]
    split_ifs <;> norm_num
  let M_syn : DualAxisModel k :=
    mkConditionalModel (uniformAxis1 k) hp₁_nonneg hp₁_sum q_syn hq_syn_nonneg hq_syn_le_one
  have hSyn_H : M_syn.prob (eventH i) = uniformAxis1 k (some i) :=
    prob_eventH_mkConditionalModel _ _ _ _ _ _ i
  have hSyn_U1 : M_syn.prob (eventU1 k) = uniformAxis1 k none :=
    prob_eventU1_mkConditionalModel _ _ _ _ _ _
  have hSyn_cond : M_syn.condProb (eventA2 k) (eventH i) = 3 / 4 := by
    rw [condProb_eventA2_given_eventH_mkConditionalModel _ _ _ _ _ _ i hp₁_i_pos.ne']
    simp [q_syn]
  have hSyn_A2 : M_syn.prob (eventA2 k) = 1 / 4 + uniformAxis1 k (some i) * (1 / 2) := by
    rw [prob_eventA2_mkConditionalModel]
    have hsplit : ∀ x : Option (Fin k),
        uniformAxis1 k x * q_syn x =
          uniformAxis1 k x * (1 / 4) +
            if x = some i then uniformAxis1 k x * (1 / 2) else 0 := by
      intro x
      dsimp only [q_syn]
      by_cases hx : x = some i
      · rw [ite_eq_left hx, ite_eq_left hx]
        ring
      · rw [ite_eq_right hx, ite_eq_right hx]
        ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp₁_sum, one_mul,
      Finset.sum_ite_eq_of_mem' Finset.univ (some i) (fun x => uniformAxis1 k x * (1 / 2))
        (Finset.mem_univ _)]
  have hSyn_A2_pos : 0 < M_syn.prob (eventA2 k) := by
    rw [hSyn_A2]
    linarith
  have hSyn_strict : M_syn.prob (eventA2 k) < M_syn.condProb (eventA2 k) (eventH i) := by
    rw [hSyn_A2, hSyn_cond]
    linarith
  refine ⟨fun M hpos => ⟨(condProb_axis2_given_H_pos M i hpos).1,
      (condProb_axis2_given_H_pos M i hpos).2.1⟩,
    ⟨M_ind, by rw [hInd_H]; exact hp₁_i_pos, by rw [hInd_U1]; exact hp₁_none_pos,
      hInd_A2, by rw [hInd_cond, hInd_A2], by rw [hInd_cond]; exact hp₂_pos⟩,
    ⟨M_syn, by rw [hSyn_H]; exact hp₁_i_pos, by rw [hSyn_U1]; exact hp₁_none_pos,
      hSyn_A2_pos, hSyn_strict⟩, ?_⟩
  intro hExcl
  have hzero := hExcl M_ind (by rw [hInd_H]; exact hp₁_i_pos)
  rw [hInd_cond] at hzero
  linarith

/-- Exact closed-form conditional probability of Axis 2 after refuting every enumerated
Axis 1 hypothesis `H_1, ..., H_k`, valid whenever the open-world residual `U_1` has
positive prior mass. -/
theorem posterior_after_refuting_enumerated_eq {k : ℕ} (M : DualAxisModel k)
    (hU : 0 < M.prob (eventU1 k)) :
    M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) =
      M.prob (eventU1 k ∩ eventA2 k) / M.prob (eventU1 k) ∧
    M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) =
      1 - M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) := by
  have h1 :
      M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) =
        M.prob (eventU1 k ∩ eventA2 k) / M.prob (eventU1 k) := by
    dsimp only [DualAxisModel.condProb]
    rw [eventAllEnumeratedRefuted_eq_eventU1, Finset.inter_comm (eventA2 k) (eventU1 k)]
  have hdecomp : M.prob (eventU1 k ∩ eventA2 k) =
      M.prob (eventU1 k) - M.prob (eventU1 k ∩ eventNotA2 k) := by
    have hd := M.prob_eventU1_decomp
    linarith
  have h2 :
      M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) =
        1 - M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) := by
    rw [h1, hdecomp, sub_div, div_self hU.ne']
  exact ⟨h1, h2⟩

/-- **Theorem 2 (Zero-Remainder-Inference Law):**
Refuting every enumerated Axis 1 hypothesis `H_1, ..., H_k` yields the exact closed-form
posterior `P(A_2 | ¬ H_1 ∧ ... ∧ ¬ H_k) = P(U_1 ∧ A_2) / P(U_1) = 1 - P(U_1 ∧ ¬ A_2) / P(U_1)`,
which is strictly bounded below `1` whenever the unmodeled non-Axis-2 residual carries
positive probability `P(U_1 ∧ ¬ A_2) > 0`. This formally refutes elimination-ladder
certainty inference across open-world models. -/
theorem elimination_of_enumerated_hypotheses_bounded_below_one {k : ℕ}
    (M : DualAxisModel k)
    (hRem : 0 < M.prob (eventU1 k ∩ eventNotA2 k)) :
    0 < M.prob (eventU1 k) ∧
    M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) =
      M.prob (eventU1 k ∩ eventA2 k) / M.prob (eventU1 k) ∧
    M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) =
      1 - M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) ∧
    M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) < 1 := by
  have hU : 0 < M.prob (eventU1 k) := by
    have hd := M.prob_eventU1_decomp
    have hnn : 0 ≤ M.prob (eventU1 k ∩ eventA2 k) := M.prob_nonneg _
    linarith
  obtain ⟨h1, h2⟩ := posterior_after_refuting_enumerated_eq M hU
  have hfrac_pos : 0 < M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) :=
    div_pos hRem hU
  refine ⟨hU, h1, h2, ?_⟩
  rw [h2]
  linarith

/-- Sharp boundary characterization of the Zero-Remainder-Inference Law: under positive
residual mass `P(U_1) > 0`, refuting all enumerated Axis 1 hypotheses forces certainty
on Axis 2 if and only if `P(U_1 ∧ ¬ A_2) = 0`, and stays strictly below `1` if and only
if `P(U_1 ∧ ¬ A_2) > 0`. -/
theorem elimination_reaches_one_iff_zero_unmodeled_not_axis2 {k : ℕ}
    (M : DualAxisModel k) (hU : 0 < M.prob (eventU1 k)) :
    (M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) = 1 ↔
      M.prob (eventU1 k ∩ eventNotA2 k) = 0) ∧
    (M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) < 1 ↔
      0 < M.prob (eventU1 k ∩ eventNotA2 k)) := by
  have h2 := (posterior_after_refuting_enumerated_eq M hU).2
  have hnn : 0 ≤ M.prob (eventU1 k ∩ eventNotA2 k) := M.prob_nonneg _
  constructor
  · rw [h2]
    constructor
    · intro hEq
      have hdiv : M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) = 0 := by linarith
      rcases div_eq_zero_iff.mp hdiv with hzero | hUzero
      · exact hzero
      · exact (hU.ne' hUzero).elim
    · intro hzero
      rw [hzero, zero_div, sub_zero]
  · rw [h2]
    constructor
    · intro hlt
      have hdiv_pos : 0 < M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) := by linarith
      by_contra hle
      have hzero : M.prob (eventU1 k ∩ eventNotA2 k) = 0 := le_antisymm (not_lt.mp hle) hnn
      rw [hzero, zero_div] at hdiv_pos
      exact lt_irrefl 0 hdiv_pos
    · intro hpos
      have hdiv_pos : 0 < M.prob (eventU1 k ∩ eventNotA2 k) / M.prob (eventU1 k) :=
        div_pos hpos hU
      linarith

/-- Pure unmodeled Axis 1 countermodel: even when Axis 2 has strictly positive prior
probability (`k ≥ 1`), refuting every enumerated Axis 1 hypothesis can collapse the
Axis 2 posterior all the way to `0` when all residual mass `U_1` lies outside `A_2`. -/
theorem pure_unmodeled_axis1_yields_zero_axis2_after_elimination {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : DualAxisModel k,
      0 < M.prob (eventU1 k) ∧
      0 < M.prob (eventA2 k) ∧
      M.condProb (eventA2 k) (eventAllEnumeratedRefuted k) = 0 := by
  let q_pure : Option (Fin k) → ℝ := fun x => match x with | none => 0 | some _ => 1 / 2
  have hq_nn : ∀ x, 0 ≤ q_pure x := by
    intro x
    cases x <;> norm_num [q_pure]
  have hq_le : ∀ x, q_pure x ≤ 1 := by
    intro x
    cases x <;> norm_num [q_pure]
  let M : DualAxisModel k :=
    mkConditionalModel (uniformAxis1 k) (fun x => (uniformAxis1_pos k x).le)
      (uniformAxis1_sum k) q_pure hq_nn hq_le
  have hU : 0 < M.prob (eventU1 k) := by
    rw [prob_eventU1_mkConditionalModel]
    exact uniformAxis1_pos k none
  have hU_A2 : M.prob (eventU1 k ∩ eventA2 k) = 0 := by
    rw [M.prob_eventU1_inter_eventA2]
    dsimp only [M, mkConditionalModel, q_pure]
    simp
  have hA2_pos : 0 < M.prob (eventA2 k) := by
    rw [M.prob_eventA2]
    have h0 : M.mass (none, true) = 0 := by
      dsimp only [M, mkConditionalModel, q_pure]
      simp
    rw [h0, zero_add]
    have hterm : ∀ i : Fin k, M.mass (some i, true) = uniformAxis1 k (some i) * (1 / 2) := by
      intro i
      dsimp only [M, mkConditionalModel, q_pure]
      simp
    simp_rw [hterm]
    let i₀ : Fin k := ⟨0, by omega⟩
    have hle : uniformAxis1 k (some i₀) * (1 / 2) ≤
        ∑ i : Fin k, uniformAxis1 k (some i) * (1 / 2) :=
      Finset.single_le_sum (f := fun i : Fin k => uniformAxis1 k (some i) * (1 / 2))
        (fun i _ => mul_nonneg (uniformAxis1_pos k (some i)).le (by norm_num))
        (Finset.mem_univ i₀)
    have hpos_i₀ : 0 < uniformAxis1 k (some i₀) * (1 / 2) :=
      mul_pos (uniformAxis1_pos k (some i₀)) (by norm_num)
    exact lt_of_lt_of_le hpos_i₀ hle
  refine ⟨M, hU, hA2_pos, ?_⟩
  rw [(posterior_after_refuting_enumerated_eq M hU).1, hU_A2, zero_div]

end PartIDualAxisDiscernment

/-! ### Concurrent Asymmetric Protection vs. Serial Waiting (Cross-Linked to Evidentiary Standards) -/

section PartIConcurrentTriage

open DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards (Costs Tier)

/-- Expected harm under concurrent least-coercive protection: deploys immediate
low-coercion protection on Axis 1 (incurring false-positive friction `(1 - p) * c.fp`)
concurrently with the other-axis evaluation (shared cost `evalCost`), with zero
waiting-window delay hazard. -/
def expectedHarmConcurrent (c : Costs) (evalCost p : ℝ) : ℝ :=
  c.expectedLoss p .act + evalCost

/-- Expected harm under serial waiting: postpones Axis 1 protection until the other-axis
verdict arrives, incurring acute delay hazard `p * h_delay` during the waiting window,
followed by post-delay protection with activation rate `q ∈ [0, 1]` (loss `c.mixedLoss p q`),
plus the same evaluation cost `evalCost`. -/
def expectedHarmSerial (c : Costs) (evalCost h_delay q p : ℝ) : ℝ :=
  p * h_delay + c.mixedLoss p q + evalCost

/-- Exact closed-form excess-harm identity separating serial waiting from concurrent
protection, factored directly through `Costs.loss_gap`. -/
theorem serial_minus_concurrent_harm (c : Costs) (evalCost h_delay q p : ℝ) :
    expectedHarmSerial c evalCost h_delay q p - expectedHarmConcurrent c evalCost p =
      p * h_delay + (1 - q) * ((p - c.threshold) * (c.fp + c.fn)) := by
  dsimp only [expectedHarmSerial, expectedHarmConcurrent, Costs.mixedLoss]
  calc
    (p * h_delay + (q * c.expectedLoss p .act + (1 - q) * c.expectedLoss p .wait) + evalCost) -
        (c.expectedLoss p .act + evalCost)
        = p * h_delay + (1 - q) * (c.expectedLoss p .wait - c.expectedLoss p .act) := by ring
    _ = p * h_delay + (1 - q) * ((p - c.threshold) * (c.fp + c.fn)) := by
        rw [c.loss_gap p]

/-- General concurrent protection dominance: whenever acute risk meets or exceeds the
asymmetric protection threshold (`c.threshold ≤ p`) and delay hazard is positive
(`0 < h_delay`), concurrent protection strictly dominates serial waiting for every
post-delay activation rate `q ∈ [0, 1]`. -/
theorem concurrent_protection_dominates_serial_waiting_general
    (c : Costs) (evalCost h_delay q p : ℝ)
    (hh : 0 < h_delay) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : c.threshold ≤ p) :
    expectedHarmConcurrent c evalCost p < expectedHarmSerial c evalCost h_delay q p := by
  have hp_pos : 0 < p := lt_of_lt_of_le c.threshold_mem.1 hp
  have hdel_pos : 0 < p * h_delay := mul_pos hp_pos hh
  have hgap_nn : 0 ≤ (1 - q) * ((p - c.threshold) * (c.fp + c.fn)) :=
    mul_nonneg (sub_nonneg.mpr hq.2) (mul_nonneg (sub_nonneg.mpr hp) c.total_pos.le)
  have hid := serial_minus_concurrent_harm c evalCost h_delay q p
  linarith

/-- **Theorem 3 (Concurrent Asymmetric Protection Rule):**
Comparing low-coercion concurrent protection `c_low` against both serial waiting
(with positive delay hazard `0 < h_delay` and arbitrary post-delay activation rate
`q ∈ [0, 1]`) and a higher-coercion intervention `c_high` of equal protective efficacy
(`c_low.fp < c_high.fp`, `c_low.fn = c_high.fn`), whenever acute risk satisfies
`c_low.threshold ≤ p < 1`:
1. Serial waiting incurs exact excess harm
   `p * h_delay + (1 - q) * ((p - c_low.threshold) * (c_low.fp + c_low.fn))`,
   bounded below by `p * h_delay > 0`.
2. Concurrent low-coercion protection strictly dominates serial waiting in expected harm.
3. Low-coercion protection strictly lowers the activation threshold (`c_low.threshold < c_high.threshold`)
   and strictly dominates higher-coercion protection in expected harm. -/
theorem concurrent_least_coercive_protection_dominates_serial_waiting
    (c_low c_high : Costs) (hfp : c_low.fp < c_high.fp) (hfn : c_low.fn = c_high.fn)
    (evalCost h_delay q p : ℝ)
    (hh : 0 < h_delay) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp_thr : c_low.threshold ≤ p) (hp_lt : p < 1) :
    expectedHarmSerial c_low evalCost h_delay q p - expectedHarmConcurrent c_low evalCost p =
      p * h_delay + (1 - q) * ((p - c_low.threshold) * (c_low.fp + c_low.fn)) ∧
    p * h_delay ≤
      expectedHarmSerial c_low evalCost h_delay q p - expectedHarmConcurrent c_low evalCost p ∧
    expectedHarmConcurrent c_low evalCost p <
      expectedHarmSerial c_low evalCost h_delay q p ∧
    c_low.threshold < c_high.threshold ∧
    expectedHarmConcurrent c_low evalCost p <
      expectedHarmConcurrent c_high evalCost p := by
  have hid := serial_minus_concurrent_harm c_low evalCost h_delay q p
  have hgap_nn : 0 ≤ (1 - q) * ((p - c_low.threshold) * (c_low.fp + c_low.fn)) :=
    mul_nonneg (sub_nonneg.mpr hq.2) (mul_nonneg (sub_nonneg.mpr hp_thr) c_low.total_pos.le)
  have hdom := concurrent_protection_dominates_serial_waiting_general
    c_low evalCost h_delay q p hh hq hp_thr
  have hthr_lt : c_low.threshold < c_high.threshold := by
    apply (c_low.threshold_lt_iff c_high).mpr
    rw [hfn]
    exact mul_lt_mul_of_pos_right hfp c_high.fn_pos
  have hlow_lt_high :
      expectedHarmConcurrent c_low evalCost p < expectedHarmConcurrent c_high evalCost p := by
    dsimp only [expectedHarmConcurrent, Costs.expectedLoss]
    have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt
    have hmul : (1 - p) * c_low.fp < (1 - p) * c_high.fp :=
      mul_lt_mul_of_pos_left hfp h1mp
    linarith
  exact ⟨hid, by linarith, hdom, hthr_lt, hlow_lt_high⟩

/-- Cross-link to `DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards`:
for any acute risk posterior in the separation interval
`(ImmediateProtection.cutoff, BeyondReasonableDoubt.cutoff) = (1/11, 10/11)`,
delaying immediate protection while waiting for a beyond-reasonable-doubt verdict
incurs exact excess harm `p * h_delay + (11 * p - 1) > 0`. -/
theorem serial_waiting_bridge_immediate_protection_vs_brd
    {p evalCost h_delay : ℝ}
    (h₁ : Tier.ImmediateProtection.cutoff < p)
    (h₂ : p < Tier.BeyondReasonableDoubt.cutoff)
    (hh : 0 < h_delay) :
    let c := Tier.ImmediateProtection.costs
    expectedHarmSerial c evalCost h_delay 0 p - expectedHarmConcurrent c evalCost p =
      p * h_delay + (c.expectedLoss p (Tier.BeyondReasonableDoubt.decision p) -
        c.expectedLoss p (Tier.ImmediateProtection.decision p)) ∧
    expectedHarmSerial c evalCost h_delay 0 p - expectedHarmConcurrent c evalCost p =
      p * h_delay + (11 * p - 1) ∧
    expectedHarmConcurrent c evalCost p < expectedHarmSerial c evalCost h_delay 0 p := by
  intro c
  obtain ⟨hact, hwait⟩ :=
    (Tier.decisions_separate_iff Tier.ImmediateProtection Tier.BeyondReasonableDoubt p).2
      ⟨h₁.le, h₂⟩
  obtain ⟨hloss_eq, hloss_pos⟩ :=
    DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards.protection_loss_of_delay h₁ h₂
  have hp_pos : 0 < p := lt_of_lt_of_le c.threshold_mem.1 h₁.le
  have hbridge :
      expectedHarmSerial c evalCost h_delay 0 p - expectedHarmConcurrent c evalCost p =
        p * h_delay + (c.expectedLoss p (Tier.BeyondReasonableDoubt.decision p) -
          c.expectedLoss p (Tier.ImmediateProtection.decision p)) := by
    rw [hact, hwait]
    dsimp only [expectedHarmSerial, expectedHarmConcurrent, Costs.mixedLoss]
    ring
  have hclosed :
      expectedHarmSerial c evalCost h_delay 0 p - expectedHarmConcurrent c evalCost p =
        p * h_delay + (11 * p - 1) := by
    rw [hbridge]
    dsimp only [c]
    rw [hloss_eq]
  rw [hloss_eq] at hloss_pos
  have hdel_pos : 0 < p * h_delay := mul_pos hp_pos hh
  exact ⟨hbridge, hclosed, by linarith⟩

/-- Sharp boundary theorem for concurrent protection: strictly below the safety
threshold (`p < c.threshold`), when delay hazard is smaller than the false-positive
margin `(c.threshold - p) * (c.fp + c.fn)`, waiting (`q = 0`) achieves strictly lower
expected harm than premature action. -/
theorem below_threshold_waiting_boundary
    (c : Costs) (evalCost h_delay p : ℝ)
    (hsmall : p * h_delay < (c.threshold - p) * (c.fp + c.fn)) :
    expectedHarmSerial c evalCost h_delay 0 p < expectedHarmConcurrent c evalCost p := by
  have hid := serial_minus_concurrent_harm c evalCost h_delay 0 p
  have hsimp :
      p * h_delay + (1 - 0) * ((p - c.threshold) * (c.fp + c.fn)) =
        p * h_delay - (c.threshold - p) * (c.fp + c.fn) := by
    ring
  linarith

end PartIConcurrentTriage

/-!
## Part II: Corporate Responsibility Without a Corporate Soul
-/

section PartIICorporateEquilibria

/-- Explicit role tuple attached to each individual agent in an institution:
- `knowledge`: originating knowledge of the institutional harm (`≥ 0`)
- `authority`: originating authority held during the harm (`≥ 0`)
- `consent`: originating voluntary consent/participation (`≥ 0`)
- `benefit`: ongoing institutional benefit drawn from office (`≥ 0`)
- `coercion`: coercive duress borne by the agent (`∈ [0, 1]`)
- `resistanceOpportunity`: feasible institutional avenue for safe resistance (`≥ 0`)
- `currentAuthority`: present institutional authority to enact repair/reform (`≥ 0`). -/
structure RoleTuple where
  knowledge : ℝ
  authority : ℝ
  consent : ℝ
  benefit : ℝ
  coercion : ℝ
  resistanceOpportunity : ℝ
  currentAuthority : ℝ
  knowledge_nonneg : 0 ≤ knowledge
  authority_nonneg : 0 ≤ authority
  consent_nonneg : 0 ≤ consent
  benefit_nonneg : 0 ≤ benefit
  coercion_nonneg : 0 ≤ coercion
  coercion_le_one : coercion ≤ 1
  resistanceOpportunity_nonneg : 0 ≤ resistanceOpportunity
  currentAuthority_nonneg : 0 ≤ currentAuthority

/-- An `n`-agent institutional strategic game over `Fin n`, coupling explicit per-agent
role tuples, institutional access and secrecy flags, individual payoffs `u_i(a)`, an
aggregate corporate harm functional `H(a)`, and a public statement channel. -/
structure InstitutionalGame (n : ℕ) where
  role : Fin n → RoleTuple
  access : Bool
  secrecy : Bool
  payoff : Fin n → (Fin n → OfficeAction) → ℝ
  harm : (Fin n → OfficeAction) → ℝ
  publicStatement : String

/-- A profile `a` is a pure Nash equilibrium of `G` iff no individual officeholder `i`
can strictly increase individual payoff by unilaterally changing action `a i`. -/
def IsPureNash {n : ℕ} (G : InstitutionalGame n) (a : Fin n → OfficeAction) : Prop :=
  ∀ (i : Fin n) (act : OfficeAction), G.payoff i (deviate a i act) ≤ G.payoff i a

/-- The set of all pure Nash equilibria of institutional game `G`. -/
def pureNashSet {n : ℕ} (G : InstitutionalGame n) : Set (Fin n → OfficeAction) :=
  { a | IsPureNash G a }

/-- Quadratic superadditive corporate harm functional `H(a) = h_0 * (complyCount a)^2`.
Harm vanishes under unanimous disclosure and grows strictly faster than the sum of
unilateral compliance harms whenever `n ≥ 2`. -/
def captureHarm {n : ℕ} (h₀ : ℝ) (a : Fin n → OfficeAction) : ℝ :=
  h₀ * ((complyCount a : ℝ) ^ 2)

/-- Individual officeholder payoff in the coordination-capture game:
every agent strictly penalizes corporate harm at weight `w i > 0`, incurs institutional
retaliation `r i` when disclosing while at least one peer still complies, and incurs
external compliance sanction `s i` (zero prior to accountability reform) when complying.
No agent receives any private taste or reward for harm itself. -/
def capturePayoff {n : ℕ} (h₀ : ℝ) (w r s : Fin n → ℝ)
    (i : Fin n) (a : Fin n → OfficeAction) : ℝ :=
  -(w i * captureHarm h₀ a)
    - (if a i = .disclose ∧ ∃ j : Fin n, a j = .comply then r i else 0)
    - (if a i = .comply then s i else 0)

/-- Canonical `n`-agent institutional capture game parameterized by role tuples, base
harm scale `h₀`, local harm sensitivities `w`, peer retaliation schedule `r`, external
compliance sanction schedule `s`, access/secrecy flags, and public statement. -/
def captureGame {n : ℕ} (roles : Fin n → RoleTuple) (h₀ : ℝ)
    (w r s : Fin n → ℝ) (access secrecy : Bool) (msg : String) :
    InstitutionalGame n where
  role := roles
  access := access
  secrecy := secrecy
  payoff := capturePayoff h₀ w r s
  harm := captureHarm h₀
  publicStatement := msg

theorem captureHarm_allDisclose {n : ℕ} (h₀ : ℝ) :
    captureHarm h₀ (allDisclose (n := n)) = 0 := by
  dsimp only [captureHarm]
  rw [complyCount_allDisclose]
  simp

theorem captureHarm_allComply {n : ℕ} (h₀ : ℝ) :
    captureHarm h₀ (allComply (n := n)) = h₀ * ((n : ℝ) ^ 2) := by
  dsimp only [captureHarm]
  rw [complyCount_allComply]

theorem captureHarm_deviate_allDisclose_comply {n : ℕ} (h₀ : ℝ) (i : Fin n) :
    captureHarm h₀ (deviate allDisclose i .comply) = h₀ := by
  dsimp only [captureHarm]
  rw [complyCount_deviate_allDisclose_comply]
  simp

theorem captureHarm_step_of_comply {n : ℕ} (h₀ : ℝ)
    (a : Fin n → OfficeAction) (i : Fin n) (hi : a i = .comply) :
    captureHarm h₀ a - captureHarm h₀ (deviate a i .disclose) =
      h₀ * (2 * (complyCount a : ℝ) - 1) := by
  have hm : complyCount (deviate a i .disclose) + 1 = complyCount a :=
    complyCount_deviate_of_comply_to_disclose a i hi
  have hm_real : (complyCount (deviate a i .disclose) : ℝ) + 1 = (complyCount a : ℝ) := by
    exact_mod_cast hm
  have hm_eq : (complyCount (deviate a i .disclose) : ℝ) = (complyCount a : ℝ) - 1 := by
    linarith
  dsimp only [captureHarm]
  rw [hm_eq]
  ring

/-- Strict superadditivity of corporate harm: for every `n ≥ 2` and `h₀ > 0`, the joint
corporate harm of unanimous compliance strictly exceeds the sum of all `n` individual
unilateral compliance harms. -/
theorem captureHarm_strictly_superadditive {n : ℕ} (hn : 2 ≤ n) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (∑ i : Fin n, captureHarm h₀ (deviate allDisclose i .comply)) = (n : ℝ) * h₀ ∧
    (∑ i : Fin n, captureHarm h₀ (deviate allDisclose i .comply)) <
      captureHarm h₀ (allComply (n := n)) := by
  have hsum :
      (∑ i : Fin n, captureHarm h₀ (deviate allDisclose i .comply)) = (n : ℝ) * h₀ := by
    simp_rw [captureHarm_deviate_allDisclose_comply]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_lt_sq : (n : ℝ) < (n : ℝ) ^ 2 := by nlinarith
  have hlt : (n : ℝ) * h₀ < h₀ * ((n : ℝ) ^ 2) := by
    rw [mul_comm (n : ℝ) h₀]
    exact mul_lt_mul_of_pos_left hn_lt_sq hh₀
  refine ⟨hsum, ?_⟩
  rw [hsum, captureHarm_allComply]
  exact hlt

/-- Exact non-additivity of corporate harm: for every `n ≥ 2` and `h₀ > 0`, `captureHarm h₀`
cannot be decomposed as any additive sum `∑ j, f j (a j)` of individual action terms. -/
theorem captureHarm_non_additive {n : ℕ} (hn : 2 ≤ n) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ¬ ∃ f : Fin n → OfficeAction → ℝ,
      ∀ a : Fin n → OfficeAction, captureHarm h₀ a = ∑ j : Fin n, f j (a j) := by
  rintro ⟨f, hf⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let a₀₀ : Fin n → OfficeAction := allDisclose
  let a₁₀ : Fin n → OfficeAction := deviate a₀₀ i₀ .comply
  let a₀₁ : Fin n → OfficeAction := deviate a₀₀ i₁ .comply
  let a₁₁ : Fin n → OfficeAction := deviate a₁₀ i₁ .comply
  have hc₀₀ : complyCount a₀₀ = 0 := complyCount_allDisclose
  have hc₁₀ : complyCount a₁₀ = 1 := complyCount_deviate_allDisclose_comply i₀
  have hc₀₁ : complyCount a₀₁ = 1 := complyCount_deviate_allDisclose_comply i₁
  have hc₁₁ : complyCount a₁₁ = 2 := by
    have hset : (Finset.univ.filter fun j : Fin n => a₁₁ j = .comply) = {i₀, i₁} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, a₁₁, a₁₀, a₀₀, allDisclose, deviate]
      by_cases h1 : j = i₁
      · subst h1
        simp
      · by_cases h0 : j = i₀
        · subst h0
          simp [h1]
        · simp [h1, h0]
    rw [complyCount, hset, Finset.card_pair_eq_two_iff.mpr hne]
  have hadd :
      (∑ j : Fin n, f j (a₁₁ j)) + (∑ j : Fin n, f j (a₀₀ j)) =
        (∑ j : Fin n, f j (a₁₀ j)) + (∑ j : Fin n, f j (a₀₁ j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j = i₁
    · subst h1
      have h11 : a₁₁ i₁ = .comply := by simp [a₁₁, deviate]
      have h10 : a₁₀ i₁ = allDisclose i₁ := by simp [a₁₀, a₀₀, deviate, hne.symm]
      have h01 : a₀₁ i₁ = .comply := by simp [a₀₁, deviate]
      have h00 : a₀₀ i₁ = allDisclose i₁ := rfl
      rw [h11, h10, h01, h00]
      ring
    · by_cases h0 : j = i₀
      · subst h0
        have h11 : a₁₁ i₀ = .comply := by simp [a₁₁, a₁₀, deviate, h1]
        have h10 : a₁₀ i₀ = .comply := by simp [a₁₀, deviate]
        have h01 : a₀₁ i₀ = allDisclose i₀ := by simp [a₀₁, a₀₀, deviate, h1]
        have h00 : a₀₀ i₀ = allDisclose i₀ := rfl
        rw [h11, h10, h01, h00]
      · have h11 : a₁₁ j = allDisclose j := by simp [a₁₁, a₁₀, a₀₀, deviate, h1, h0]
        have h10 : a₁₀ j = allDisclose j := by simp [a₁₀, a₀₀, deviate, h0]
        have h01 : a₀₁ j = allDisclose j := by simp [a₀₁, a₀₀, deviate, h1]
        have h00 : a₀₀ j = allDisclose j := rfl
        rw [h11, h10, h01, h00]
  rw [← hf a₁₁, ← hf a₀₀, ← hf a₁₀, ← hf a₀₁] at hadd
  dsimp only [captureHarm] at hadd
  rw [hc₁₁, hc₀₀, hc₁₀, hc₀₁] at hadd
  have htwo :
      h₀ * ((2 : ℕ) : ℝ) ^ 2 + h₀ * ((0 : ℕ) : ℝ) ^ 2 -
        (h₀ * ((1 : ℕ) : ℝ) ^ 2 + h₀ * ((1 : ℕ) : ℝ) ^ 2) = 2 * h₀ := by
    push_cast
    ring
  linarith

theorem capturePayoff_allDisclose {n : ℕ} (h₀ : ℝ) (w r s : Fin n → ℝ) (i : Fin n) :
    capturePayoff h₀ w r s i allDisclose = 0 := by
  have hnotret : ¬ (allDisclose i = .disclose ∧ ∃ j : Fin n, allDisclose j = .comply) := by
    rintro ⟨_, j, hj⟩
    exact OfficeAction.noConfusion hj
  have hnotc : ¬ (allDisclose i = .comply) := fun h => OfficeAction.noConfusion h
  dsimp only [capturePayoff]
  rw [captureHarm_allDisclose, ite_eq_right hnotret, ite_eq_right hnotc]
  ring

theorem capturePayoff_allComply {n : ℕ} (h₀ : ℝ) (w r s : Fin n → ℝ) (i : Fin n) :
    capturePayoff h₀ w r s i allComply = -(w i * (h₀ * ((n : ℝ) ^ 2))) - s i := by
  have hnotret : ¬ (allComply i = .disclose ∧ ∃ j : Fin n, allComply j = .comply) :=
    fun h => OfficeAction.noConfusion h.1
  have hc : allComply i = .comply := rfl
  dsimp only [capturePayoff]
  rw [captureHarm_allComply, ite_eq_right hnotret, ite_eq_left hc]
  ring

theorem capturePayoff_deviate_allDisclose_comply {n : ℕ}
    (h₀ : ℝ) (w r s : Fin n → ℝ) (i : Fin n) :
    capturePayoff h₀ w r s i (deviate allDisclose i .comply) = -(w i * h₀) - s i := by
  have hnotret :
      ¬ (deviate allDisclose i .comply i = .disclose ∧
        ∃ j : Fin n, deviate allDisclose i .comply j = .comply) := by
    intro h
    have h1 := h.1
    rw [deviate_self] at h1
    exact OfficeAction.noConfusion h1
  have hc : deviate allDisclose i .comply i = .comply := deviate_self _ _ _
  dsimp only [capturePayoff]
  rw [captureHarm_deviate_allDisclose_comply, ite_eq_right hnotret, ite_eq_left hc]
  ring

theorem capturePayoff_deviate_allComply_disclose {n : ℕ} (hn : 2 ≤ n)
    (h₀ : ℝ) (w r s : Fin n → ℝ) (i : Fin n) :
    capturePayoff h₀ w r s i (deviate allComply i .disclose) =
      -(w i * captureHarm h₀ (deviate allComply i .disclose)) - r i := by
  obtain ⟨j, hji⟩ := exists_ne_of_two_le hn i
  have hret :
      deviate allComply i .disclose i = .disclose ∧
      ∃ k : Fin n, deviate allComply i .disclose k = .comply :=
    ⟨deviate_self _ _ _, ⟨j, by rw [deviate_of_ne _ hji]; rfl⟩⟩
  have hnotc : ¬ (deviate allComply i .disclose i = .comply) := by
    rw [deviate_self]
    intro h
    exact OfficeAction.noConfusion h
  dsimp only [capturePayoff]
  rw [ite_eq_left hret, ite_eq_right hnotc]
  ring

/-- Exact necessary and sufficient equilibrium criterion for the harm-generating profile
`allComply` in the `n`-agent coordination-capture game (`2 ≤ n`). -/
theorem captureGame_allComply_isPureNash_iff {n : ℕ} (hn : 2 ≤ n)
    (roles : Fin n → RoleTuple) (h₀ : ℝ) (w r s : Fin n → ℝ)
    (access secrecy : Bool) (msg : String) :
    IsPureNash (captureGame roles h₀ w r s access secrecy msg) allComply ↔
      ∀ i : Fin n, w i * (h₀ * (2 * (n : ℝ) - 1)) + s i ≤ r i := by
  have hstep : ∀ i : Fin n,
      capturePayoff h₀ w r s i allComply -
        capturePayoff h₀ w r s i (deviate allComply i .disclose) =
          r i - (w i * (h₀ * (2 * (n : ℝ) - 1)) + s i) := by
    intro i
    have hdiff := captureHarm_step_of_comply h₀ allComply i rfl
    rw [complyCount_allComply] at hdiff
    rw [capturePayoff_allComply, capturePayoff_deviate_allComply_disclose hn]
    have hH : captureHarm h₀ (deviate allComply i .disclose) =
        h₀ * ((n : ℝ) ^ 2) - h₀ * (2 * (n : ℝ) - 1) := by
      have hAC : captureHarm h₀ (allComply (n := n)) = h₀ * ((n : ℝ) ^ 2) :=
        captureHarm_allComply h₀
      linarith
    rw [hH]
    ring
  constructor
  · intro hNash i
    have hle : capturePayoff h₀ w r s i (deviate allComply i .disclose) ≤
        capturePayoff h₀ w r s i allComply := hNash i .disclose
    have hs := hstep i
    linarith
  · intro hbound i act
    cases act with
    | comply =>
      exact le_of_eq
        (congrArg ((captureGame roles h₀ w r s access secrecy msg).payoff i)
          (deviate_eq_self allComply i))
    | disclose =>
      dsimp only [captureGame]
      have hs := hstep i
      have hb := hbound i
      linarith

/-- **Theorem 4 (Non-Additive Emergent Harm Without a Group Mind):**
For any `n ≥ 2` agents, any role assignment, any base harm scale `h₀ > 0`, any positive
local harm sensitivities `w i > 0`, and any peer retaliation schedule exceeding marginal
harm-reduction stakes (`w i * (h₀ * (2 * n - 1)) ≤ r i`), the coordination-capture game
`G` possesses a pure Nash equilibrium `a* = allComply` generating strictly positive,
strictly superadditive, provably non-additive corporate harm `H(a*) = h₀ * n^2 > 0`,
even though:
1. Every individual agent strictly prefers the zero-harm cooperative profile
   `a_clean = allDisclose` over `a*` (`u_i(a*) < u_i(a_clean)`).
2. Every individual agent strictly penalizes causing harm unilaterally
   (`u_i(deviate a_clean i comply) < u_i(a_clean)`).
3. `a_clean` is itself a pure Nash equilibrium, proving that institutional pathology
   emerges purely from individual incentives and coordination structure without any
   postulated corporate soul or group mind. -/
theorem emergent_harm_nash_despite_universal_local_dispreference
    {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → RoleTuple)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (w r : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hr : ∀ i, w i * (h₀ * (2 * (n : ℝ) - 1)) ≤ r i) :
    let G := captureGame roles h₀ w r (fun _ => 0) true true "initial"
    allComply ∈ pureNashSet G ∧
    0 < G.harm allComply ∧
    G.harm allDisclose = 0 ∧
    allDisclose ∈ pureNashSet G ∧
    (∀ i : Fin n, G.payoff i allComply < G.payoff i allDisclose) ∧
    (∀ i : Fin n, G.payoff i (deviate allDisclose i .comply) < G.payoff i allDisclose) ∧
    (∑ i : Fin n, G.harm (deviate allDisclose i .comply)) < G.harm allComply ∧
    ¬ ∃ f : Fin n → OfficeAction → ℝ,
        ∀ a : Fin n → OfficeAction, G.harm a = ∑ j : Fin n, f j (a j) := by
  intro G
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
  have hHarm_pos : 0 < G.harm allComply := by
    dsimp only [G, captureGame]
    rw [captureHarm_allComply]
    exact mul_pos hh₀ hnsq_pos
  have hNash_comply : allComply ∈ pureNashSet G := by
    show IsPureNash G allComply
    dsimp only [G]
    rw [captureGame_allComply_isPureNash_iff hn]
    intro i
    simpa only [add_zero] using hr i
  have hNash_disclose : allDisclose ∈ pureNashSet G := by
    show IsPureNash G allDisclose
    intro i act
    cases act with
    | disclose =>
      exact le_of_eq (congrArg (G.payoff i) (deviate_eq_self allDisclose i))
    | comply =>
      dsimp only [G, captureGame]
      rw [capturePayoff_deviate_allDisclose_comply, capturePayoff_allDisclose]
      have hpos : 0 < w i * h₀ := mul_pos (hw i) hh₀
      linarith
  have hPrefer_clean : ∀ i : Fin n, G.payoff i allComply < G.payoff i allDisclose := by
    intro i
    dsimp only [G, captureGame]
    rw [capturePayoff_allComply, capturePayoff_allDisclose]
    have hpos : 0 < w i * (h₀ * ((n : ℝ) ^ 2)) := mul_pos (hw i) (mul_pos hh₀ hnsq_pos)
    linarith
  have hPenalize_unilateral :
      ∀ i : Fin n, G.payoff i (deviate allDisclose i .comply) < G.payoff i allDisclose := by
    intro i
    dsimp only [G, captureGame]
    rw [capturePayoff_deviate_allDisclose_comply, capturePayoff_allDisclose]
    have hpos : 0 < w i * h₀ := mul_pos (hw i) hh₀
    linarith
  exact ⟨hNash_comply, hHarm_pos, captureHarm_allDisclose h₀, hNash_disclose,
    hPrefer_clean, hPenalize_unilateral,
    (captureHarm_strictly_superadditive hn hh₀).2,
    captureHarm_non_additive hn hh₀⟩

/-! ### Role-Indexed Culpability vs. Inherited Institutional Repair Duty -/

/-- Role-indexed originating culpability score on
`(knowledge, authority, consent, coercion, resistanceOpportunity)`:
nonnegative, monotonically increasing in knowledge, authority, consent, and resistance
opportunity, and monotonically decreasing (antitone) in coercion `∈ [0, 1]`. -/
def originatingCulpability (r : RoleTuple) : ℝ :=
  r.knowledge * r.authority * r.consent * (1 - r.coercion) * r.resistanceOpportunity

/-- Originating culpability predicate: strictly positive originating culpability score. -/
def IsOriginatingCulpable (r : RoleTuple) : Prop :=
  0 < originatingCulpability r

/-- Role-indexed inherited institutional repair duty over an unrepaired institutional
harm `unrepairedHarm`, determined solely by `(currentAuthority, benefit)` and the
unrepaired harm magnitude. -/
def inheritedRepairDuty (r : RoleTuple) (unrepairedHarm : ℝ) : ℝ :=
  unrepairedHarm * r.currentAuthority * (1 + r.benefit)

/-- Inherited institutional repair duty predicate over an unrepaired institutional harm. -/
def HasInheritedRepairDuty (r : RoleTuple) (unrepairedHarm : ℝ) : Prop :=
  0 < inheritedRepairDuty r unrepairedHarm

theorem originatingCulpability_nonneg (r : RoleTuple) : 0 ≤ originatingCulpability r := by
  dsimp only [originatingCulpability]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg r.knowledge_nonneg r.authority_nonneg) r.consent_nonneg)
      (sub_nonneg.mpr r.coercion_le_one))
    r.resistanceOpportunity_nonneg

theorem isOriginatingCulpable_iff (r : RoleTuple) :
    IsOriginatingCulpable r ↔
      0 < r.knowledge ∧ 0 < r.authority ∧ 0 < r.consent ∧
      r.coercion < 1 ∧ 0 < r.resistanceOpportunity := by
  dsimp only [IsOriginatingCulpable, originatingCulpability]
  constructor
  · intro hpos
    have hk : 0 < r.knowledge := by
      by_contra h
      have h0 : r.knowledge = 0 := le_antisymm (not_lt.mp h) r.knowledge_nonneg
      simp [h0] at hpos
    have ha : 0 < r.authority := by
      by_contra h
      have h0 : r.authority = 0 := le_antisymm (not_lt.mp h) r.authority_nonneg
      simp [h0] at hpos
    have hc : 0 < r.consent := by
      by_contra h
      have h0 : r.consent = 0 := le_antisymm (not_lt.mp h) r.consent_nonneg
      simp [h0] at hpos
    have hd : r.coercion < 1 := by
      by_contra h
      have h1 : r.coercion = 1 := le_antisymm r.coercion_le_one (not_lt.mp h)
      simp [h1] at hpos
    have hr : 0 < r.resistanceOpportunity := by
      by_contra h
      have h0 : r.resistanceOpportunity = 0 :=
        le_antisymm (not_lt.mp h) r.resistanceOpportunity_nonneg
      simp [h0] at hpos
    exact ⟨hk, ha, hc, hd, hr⟩
  · rintro ⟨hk, ha, hc, hd, hr⟩
    exact mul_pos (mul_pos (mul_pos (mul_pos hk ha) hc) (sub_pos.mpr hd)) hr

/-- Coordinate-wise monotonicity of originating culpability: monotone in
`(knowledge, authority, consent, resistanceOpportunity)` and antitone in `coercion`. -/
theorem originatingCulpability_mono {r₁ r₂ : RoleTuple}
    (hk : r₁.knowledge ≤ r₂.knowledge)
    (ha : r₁.authority ≤ r₂.authority)
    (hc : r₁.consent ≤ r₂.consent)
    (hd : r₂.coercion ≤ r₁.coercion)
    (hr : r₁.resistanceOpportunity ≤ r₂.resistanceOpportunity) :
    originatingCulpability r₁ ≤ originatingCulpability r₂ := by
  dsimp only [originatingCulpability]
  have h1mc₁ : 0 ≤ 1 - r₁.coercion := sub_nonneg.mpr r₁.coercion_le_one
  have h1mc_le : 1 - r₁.coercion ≤ 1 - r₂.coercion := by linarith
  have h1 : r₁.knowledge * r₁.authority ≤ r₂.knowledge * r₂.authority :=
    nonneg_mul_le_mul hk ha r₁.authority_nonneg r₂.knowledge_nonneg
  have h2 : r₁.knowledge * r₁.authority * r₁.consent ≤
      r₂.knowledge * r₂.authority * r₂.consent :=
    nonneg_mul_le_mul h1 hc r₁.consent_nonneg
      (mul_nonneg r₂.knowledge_nonneg r₂.authority_nonneg)
  have h3 : r₁.knowledge * r₁.authority * r₁.consent * (1 - r₁.coercion) ≤
      r₂.knowledge * r₂.authority * r₂.consent * (1 - r₂.coercion) :=
    nonneg_mul_le_mul h2 h1mc_le h1mc₁
      (mul_nonneg (mul_nonneg r₂.knowledge_nonneg r₂.authority_nonneg) r₂.consent_nonneg)
  exact nonneg_mul_le_mul h3 hr r₁.resistanceOpportunity_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg r₂.knowledge_nonneg r₂.authority_nonneg) r₂.consent_nonneg)
      (sub_nonneg.mpr r₂.coercion_le_one))

theorem inheritedRepairDuty_nonneg (r : RoleTuple) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ inheritedRepairDuty r H := by
  dsimp only [inheritedRepairDuty]
  exact mul_nonneg (mul_nonneg hH r.currentAuthority_nonneg) (by linarith [r.benefit_nonneg])

theorem inheritedRepairDuty_mono {r₁ r₂ : RoleTuple} {H₁ H₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂)
    (ha : r₁.currentAuthority ≤ r₂.currentAuthority)
    (hb : r₁.benefit ≤ r₂.benefit) :
    inheritedRepairDuty r₁ H₁ ≤ inheritedRepairDuty r₂ H₂ := by
  dsimp only [inheritedRepairDuty]
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH
  have h1 : H₁ * r₁.currentAuthority ≤ H₂ * r₂.currentAuthority :=
    nonneg_mul_le_mul hH ha r₁.currentAuthority_nonneg hH₂
  exact nonneg_mul_le_mul h1 (by linarith) (by linarith [r₁.benefit_nonneg])
    (mul_nonneg hH₂ r₂.currentAuthority_nonneg)

theorem hasInheritedRepairDuty_iff (r : RoleTuple) {H : ℝ} (hH : 0 < H) :
    HasInheritedRepairDuty r H ↔ 0 < r.currentAuthority := by
  dsimp only [HasInheritedRepairDuty, inheritedRepairDuty]
  have hben : 0 < 1 + r.benefit := by linarith [r.benefit_nonneg]
  constructor
  · intro hpos
    by_contra hle
    have h0 : r.currentAuthority = 0 := le_antisymm (not_lt.mp hle) r.currentAuthority_nonneg
    simp [h0] at hpos
  · intro ha
    exact mul_pos (mul_pos hH ha) hben

/-- **Theorem 5 (Role-Indexed Culpability vs. Inherited Repair Duty Separation):**
Over any strictly positive unrepaired institutional harm `unrepairedHarm > 0`:
1. A successor officer with `succ.consent = 0` and `succ.knowledge = 0`
   carries zero originating guilt (`originatingCulpability succ = 0`,
   `¬ IsOriginatingCulpable succ`) yet strictly positive inherited institutional repair
   duty (`0 < inheritedRepairDuty succ unrepairedHarm`) whenever holding
   `succ.currentAuthority > 0`.
2. Any subordinate whose knowledge, consent, and resistance opportunity are weakly bounded
   by an executive with positive `(knowledge, consent, resistanceOpportunity)` and who holds
   strictly lower authority under strictly higher coercion has strictly lower originating
   culpability (`originatingCulpability sub < originatingCulpability exec`), refuting
   uniform collective-guilt flattening across institutional roles. -/
theorem role_indexed_culpability_separates_from_repair_duty
    {unrepairedHarm : ℝ} (hH : 0 < unrepairedHarm)
    (succ : RoleTuple) (hsucc_c : succ.consent = 0) (hsucc_k : succ.knowledge = 0)
    (hsucc_a : 0 < succ.currentAuthority)
    (sub exec : RoleTuple)
    (hk : sub.knowledge ≤ exec.knowledge)
    (ha : sub.authority < exec.authority)
    (hc : sub.consent ≤ exec.consent)
    (hd : exec.coercion < sub.coercion)
    (hr : sub.resistanceOpportunity ≤ exec.resistanceOpportunity)
    (hek : 0 < exec.knowledge) (hec : 0 < exec.consent)
    (her : 0 < exec.resistanceOpportunity) :
    originatingCulpability succ = 0 ∧
    ¬ IsOriginatingCulpable succ ∧
    0 < inheritedRepairDuty succ unrepairedHarm ∧
    HasInheritedRepairDuty succ unrepairedHarm ∧
    originatingCulpability sub < originatingCulpability exec ∧
    ¬ (∀ r₁ r₂ : RoleTuple, originatingCulpability r₁ = originatingCulpability r₂) := by
  have hsucc_zero : originatingCulpability succ = 0 := by
    dsimp only [originatingCulpability]
    rw [hsucc_k, hsucc_c]
    ring
  have hsucc_not_culp : ¬ IsOriginatingCulpable succ := by
    dsimp only [IsOriginatingCulpable]
    rw [hsucc_zero]
    exact lt_irrefl 0
  have hsucc_duty : HasInheritedRepairDuty succ unrepairedHarm :=
    (hasInheritedRepairDuty_iff succ hH).mpr hsucc_a
  have hed : exec.coercion < 1 := lt_of_lt_of_le hd sub.coercion_le_one
  have h1mc_exec : 0 < 1 - exec.coercion := sub_pos.mpr hed
  have h1mc_sub : 0 ≤ 1 - sub.coercion := sub_nonneg.mpr sub.coercion_le_one
  have h1mc_le : 1 - sub.coercion ≤ 1 - exec.coercion := by linarith
  let A₁ : ℝ := sub.knowledge * sub.consent * sub.resistanceOpportunity
  let A₂ : ℝ := exec.knowledge * exec.consent * exec.resistanceOpportunity
  let B₁ : ℝ := sub.authority * (1 - sub.coercion)
  let B₂ : ℝ := exec.authority * (1 - exec.coercion)
  have hsub_eq : originatingCulpability sub = A₁ * B₁ := by
    dsimp only [originatingCulpability, A₁, B₁]
    ring
  have hexec_eq : originatingCulpability exec = A₂ * B₂ := by
    dsimp only [originatingCulpability, A₂, B₂]
    ring
  have hA₂_pos : 0 < A₂ := mul_pos (mul_pos hek hec) her
  have hA_le : A₁ ≤ A₂ :=
    nonneg_mul_le_mul
      (nonneg_mul_le_mul hk hc sub.consent_nonneg exec.knowledge_nonneg)
      hr sub.resistanceOpportunity_nonneg
      (mul_nonneg exec.knowledge_nonneg exec.consent_nonneg)
  have hB₁_nonneg : 0 ≤ B₁ := mul_nonneg sub.authority_nonneg h1mc_sub
  have hB_lt : B₁ < B₂ :=
    calc
      B₁ = sub.authority * (1 - sub.coercion) := rfl
      _ ≤ sub.authority * (1 - exec.coercion) :=
        mul_le_mul_of_nonneg_left h1mc_le sub.authority_nonneg
      _ < exec.authority * (1 - exec.coercion) :=
        mul_lt_mul_of_pos_right ha h1mc_exec
  have hsub_lt_exec : originatingCulpability sub < originatingCulpability exec := by
    rw [hsub_eq, hexec_eq]
    calc
      A₁ * B₁ ≤ A₂ * B₁ := mul_le_mul_of_nonneg_right hA_le hB₁_nonneg
      _ < A₂ * B₂ := mul_lt_mul_of_pos_left hB_lt hA₂_pos
  have hno_flat : ¬ (∀ r₁ r₂ : RoleTuple, originatingCulpability r₁ = originatingCulpability r₂) := by
    intro hflat
    exact hsub_lt_exec.ne (hflat sub exec)
  exact ⟨hsucc_zero, hsucc_not_culp, hsucc_duty, hsucc_duty, hsub_lt_exec, hno_flat⟩

/-- Explicit four-role witness realizing complete orthogonality between originating
culpability and inherited repair duty alongside strict authority/coercion stratification:
- `succ`: zero originating culpability (`0`), strictly positive repair duty (`> 0`)
- `deposed`: strictly positive originating culpability (`> 0`), zero current repair duty (`0`)
- `sub` vs `exec`: coerced low-authority subordinate strictly below uncoerced executive. -/
theorem four_role_separation_witness {unrepairedHarm : ℝ} (hH : 0 < unrepairedHarm) :
    ∃ succ deposed sub exec : RoleTuple,
      originatingCulpability succ = 0 ∧
      0 < inheritedRepairDuty succ unrepairedHarm ∧
      0 < originatingCulpability deposed ∧
      inheritedRepairDuty deposed unrepairedHarm = 0 ∧
      0 < originatingCulpability sub ∧
      originatingCulpability sub < originatingCulpability exec := by
  let succ : RoleTuple :=
    ⟨0, 0, 0, 1, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  let deposed : RoleTuple :=
    ⟨1, 1, 1, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  let sub : RoleTuple :=
    ⟨1, 1 / 4, 1, 0, 3 / 4, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  let exec : RoleTuple :=
    ⟨1, 1, 1, 1, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨succ, deposed, sub, exec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [originatingCulpability, succ]; norm_num
  · dsimp only [inheritedRepairDuty, succ]
    exact mul_pos (mul_pos hH zero_lt_one) (by norm_num)
  · dsimp only [originatingCulpability, deposed]; norm_num
  · dsimp only [inheritedRepairDuty, deposed]; ring
  · dsimp only [originatingCulpability, sub]; norm_num
  · dsimp only [originatingCulpability, sub, exec]; norm_num

/-! ### Cheap-Talk Apology Equilibrium Invariance vs. Structural Accountability Reform -/

/-- Cheap-talk institutional apology operator: emits a public statement `msg` while
leaving role/authority tuples, access, secrecy, payoff matrix, and institutional harm
functional identically unchanged. -/
def apologize {n : ℕ} (msg : String) (G : InstitutionalGame n) : InstitutionalGame n :=
  { G with publicStatement := msg }

/-- Iterated sequence of cheap-talk public apology statements. -/
def applyApologies {n : ℕ} (msgs : List String) (G : InstitutionalGame n) : InstitutionalGame n :=
  msgs.foldl (fun g m => apologize m g) G

/-- Structural institutional reform operator: removes implicated access and secrecy,
updates the public record, and replaces the accountability payoff matrix. -/
def structuralReform {n : ℕ} (G : InstitutionalGame n)
    (reformedPayoff : Fin n → (Fin n → OfficeAction) → ℝ)
    (msg : String) : InstitutionalGame n :=
  { G with
    access := false
    secrecy := false
    payoff := reformedPayoff
    publicStatement := msg }

theorem apologize_preserves_structure {n : ℕ} (msg : String) (G : InstitutionalGame n) :
    (apologize msg G).role = G.role ∧
    (apologize msg G).access = G.access ∧
    (apologize msg G).secrecy = G.secrecy ∧
    (apologize msg G).payoff = G.payoff ∧
    (apologize msg G).harm = G.harm ∧
    (apologize msg G).publicStatement = msg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem apologize_pureNashSet {n : ℕ} (msg : String) (G : InstitutionalGame n) :
    pureNashSet (apologize msg G) = pureNashSet G :=
  rfl

theorem applyApologies_preserves_structure {n : ℕ} (msgs : List String)
    (G : InstitutionalGame n) :
    (applyApologies msgs G).role = G.role ∧
    (applyApologies msgs G).access = G.access ∧
    (applyApologies msgs G).secrecy = G.secrecy ∧
    (applyApologies msgs G).payoff = G.payoff ∧
    (applyApologies msgs G).harm = G.harm := by
  induction msgs generalizing G with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons m ms ih =>
    change (applyApologies ms (apologize m G)).role = G.role ∧
      (applyApologies ms (apologize m G)).access = G.access ∧
      (applyApologies ms (apologize m G)).secrecy = G.secrecy ∧
      (applyApologies ms (apologize m G)).payoff = G.payoff ∧
      (applyApologies ms (apologize m G)).harm = G.harm
    exact ih (apologize m G)

theorem applyApologies_pureNashSet {n : ℕ} (msgs : List String) (G : InstitutionalGame n) :
    pureNashSet (applyApologies msgs G) = pureNashSet G := by
  induction msgs generalizing G with
  | nil => rfl
  | cons m ms ih =>
    change pureNashSet (applyApologies ms (apologize m G)) = pureNashSet G
    rw [ih, apologize_pureNashSet]

/-- **Theorem 6A (Cheap-Talk Apology Equilibrium Invariance):**
Emitting any public apology `msg` (or any finite sequence of apologies `msgs`) while
leaving role authority, access, secrecy, and payoffs unchanged leaves the pure Nash
equilibrium set identically equal to that of `G`, and therefore preserves every
harm-generating equilibrium `a*` together with its exact corporate harm `H(a*)`. -/
theorem cheap_talk_apology_preserves_harm_nash_set {n : ℕ}
    (G : InstitutionalGame n) (msg : String) (msgs : List String)
    (a_star : Fin n → OfficeAction)
    (hNash : a_star ∈ pureNashSet G) (hHarm : 0 < G.harm a_star) :
    pureNashSet (apologize msg G) = pureNashSet G ∧
    pureNashSet (applyApologies msgs G) = pureNashSet G ∧
    a_star ∈ pureNashSet (apologize msg G) ∧
    0 < (apologize msg G).harm a_star ∧
    a_star ∈ pureNashSet (applyApologies msgs G) ∧
    0 < (applyApologies msgs G).harm a_star := by
  have hstruct := applyApologies_preserves_structure msgs G
  have hset := applyApologies_pureNashSet msgs G
  refine ⟨rfl, hset, hNash, hHarm, ?_, ?_⟩
  · rw [hset]
    exact hNash
  · rw [hstruct.2.2.2.2]
    exact hHarm

/-- Under whistleblower-protection structural reform eliminating peer retaliation
(`r' = 0`) with nonnegative compliance sanctions (`0 ≤ s' i`), the zero-harm profile
`allDisclose` becomes the unique pure Nash equilibrium. -/
theorem whistleblower_protection_uniquely_implements_clean {n : ℕ}
    (roles : Fin n → RoleTuple) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (w s' : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hs' : ∀ i, 0 ≤ s' i)
    (msg : String) :
    let G_clean := captureGame roles h₀ w (fun _ => 0) s' false false msg
    pureNashSet G_clean = {allDisclose} := by
  intro G_clean
  ext a
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hNash
    funext i
    by_contra hnotd
    have hcomp : a i = .comply := by
      cases h : a i with
      | comply => rfl
      | disclose => exact (hnotd h).elim
    let a' := deviate a i .disclose
    have hle : G_clean.payoff i a' ≤ G_clean.payoff i a := hNash i .disclose
    have hret_zero : ∀ b : Fin n → OfficeAction,
        (if b i = .disclose ∧ ∃ j : Fin n, b j = .comply then (0 : ℝ) else 0) = 0 := by
      intro b
      split_ifs <;> rfl
    have hpa : G_clean.payoff i a = -(w i * captureHarm h₀ a) - s' i := by
      dsimp only [G_clean, captureGame, capturePayoff]
      rw [hret_zero a, ite_eq_left hcomp]
      ring
    have hpa' : G_clean.payoff i a' = -(w i * captureHarm h₀ a') := by
      have hnotc : ¬ (a' i = .comply) := by
        dsimp only [a']
        rw [deviate_self]
        intro h
        exact OfficeAction.noConfusion h
      dsimp only [G_clean, captureGame, capturePayoff]
      rw [hret_zero a', ite_eq_right hnotc]
      ring
    have hstep := captureHarm_step_of_comply h₀ a i hcomp
    have hc_ge_one : 1 ≤ complyCount a := by
      have hm := complyCount_deviate_of_comply_to_disclose a i hcomp
      omega
    have hc_real : (1 : ℝ) ≤ (complyCount a : ℝ) := by exact_mod_cast hc_ge_one
    have h2c_pos : (0 : ℝ) < 2 * (complyCount a : ℝ) - 1 := by linarith
    have hgain_pos : 0 < w i * (h₀ * (2 * (complyCount a : ℝ) - 1)) :=
      mul_pos (hw i) (mul_pos hh₀ h2c_pos)
    have hstrict : G_clean.payoff i a < G_clean.payoff i a' := by
      rw [hpa, hpa']
      have hs_i : 0 ≤ s' i := hs' i
      have hsub : w i * captureHarm h₀ a - w i * captureHarm h₀ a' =
          w i * (h₀ * (2 * (complyCount a : ℝ) - 1)) := by
        calc
          w i * captureHarm h₀ a - w i * captureHarm h₀ a'
              = w i * (captureHarm h₀ a - captureHarm h₀ a') := by ring
          _ = w i * (h₀ * (2 * (complyCount a : ℝ) - 1)) := by rw [hstep]
      linarith
    exact (not_le_of_gt hstrict) hle
  · intro ha
    subst ha
    show IsPureNash G_clean allDisclose
    intro i act
    cases act with
    | disclose =>
      exact le_of_eq (congrArg (G_clean.payoff i) (deviate_eq_self allDisclose i))
    | comply =>
      dsimp only [G_clean, captureGame]
      rw [capturePayoff_deviate_allDisclose_comply, capturePayoff_allDisclose]
      have hpos : 0 < w i * h₀ := mul_pos (hw i) hh₀
      have hs_i : 0 ≤ s' i := hs' i
      linarith

/-- **Theorem 6B (Apology Invariance vs. Structural Accountability Reform):**
In the `n`-agent institutional capture game `G` (`2 ≤ n`, `h₀ > 0`, `w i > 0`,
`w i * (h₀ * (2 * n - 1)) ≤ r i`):
1. Any sequence of cheap-talk apologies `msgs` preserves the exact Nash equilibrium set,
   keeps `allComply` as a harm-generating Nash equilibrium with `H(allComply) > 0`, and
   leaves implicated access and secrecy intact.
2. Any structural accountability reform `G_ref` altering payoffs so that at least one
   agent satisfies `r' i < w i * (h₀ * (2 * n - 1)) + s' i` removes implicated access
   and secrecy and strictly eliminates `allComply` from the Nash equilibrium set.
3. Full whistleblower-protection reform (`r' = 0`, `0 ≤ s' i`) collapses the entire pure
   Nash equilibrium set to the unique zero-harm equilibrium `{allDisclose}`. -/
theorem apology_invariance_vs_structural_reform_elimination
    {n : ℕ} (hn : 2 ≤ n) (roles : Fin n → RoleTuple)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (w r r' s' : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hr : ∀ i, w i * (h₀ * (2 * (n : ℝ) - 1)) ≤ r i)
    (hreform : ∃ i : Fin n, r' i < w i * (h₀ * (2 * (n : ℝ) - 1)) + s' i)
    (hs'_nonneg : ∀ i, 0 ≤ s' i)
    (msgs : List String) (reformMsg : String) :
    let G := captureGame roles h₀ w r (fun _ => 0) true true "initial"
    let G_ap := applyApologies msgs G
    let G_ref := structuralReform G (capturePayoff h₀ w r' s') reformMsg
    let G_wb := structuralReform G (capturePayoff h₀ w (fun _ => 0) s') reformMsg
    pureNashSet G_ap = pureNashSet G ∧
    allComply ∈ pureNashSet G_ap ∧
    0 < G_ap.harm allComply ∧
    G_ap.access = true ∧
    G_ap.secrecy = true ∧
    allComply ∉ pureNashSet G_ref ∧
    G_ref.access = false ∧
    G_ref.secrecy = false ∧
    pureNashSet G_wb = {allDisclose} ∧
    G_wb.harm allDisclose = 0 := by
  intro G G_ap G_ref G_wb
  have hbase := emergent_harm_nash_despite_universal_local_dispreference hn roles hh₀ w r hw hr
  have hstruct := applyApologies_preserves_structure msgs G
  have hset := applyApologies_pureNashSet msgs G
  have hAp_nash : allComply ∈ pureNashSet G_ap := by
    rw [hset]
    exact hbase.1
  have hAp_harm : 0 < G_ap.harm allComply := by
    rw [hstruct.2.2.2.2]
    exact hbase.2.1
  have hRef_elim : allComply ∉ pureNashSet G_ref := by
    intro hNash
    have hEq : G_ref = captureGame roles h₀ w r' s' false false reformMsg := rfl
    rw [hEq] at hNash
    have hall := (captureGame_allComply_isPureNash_iff hn roles h₀ w r' s' false false reformMsg).mp
      hNash
    obtain ⟨i, hi⟩ := hreform
    exact (not_le_of_gt hi) (hall i)
  have hWb_eq : G_wb = captureGame roles h₀ w (fun _ => 0) s' false false reformMsg := rfl
  have hWb_uniq : pureNashSet G_wb = {allDisclose} := by
    rw [hWb_eq]
    exact whistleblower_protection_uniquely_implements_clean roles hh₀ w s' hw hs'_nonneg reformMsg
  exact ⟨hset, hAp_nash, hAp_harm, hstruct.2.1, hstruct.2.2.1, hRef_elim, rfl, rfl,
    hWb_uniq, captureHarm_allDisclose h₀⟩

/-! ### Cross-Link to Charter Safeguards and Captured Board Equilibria -/

section BridgeInstitutionalCapture

open DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
  (Board Charter independentCharter firstNotice pursueIfOpen
   independent_charter_and_minimal_failures)

/-- Cross-link to `DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture`:
a uniformly caring board under an implicated-office charter sustains a silent
equilibrium even though every director strictly values averting harm, whereas
structural charter reform to `independentCharter` breaks capture across every
office move. -/
theorem bridge_caring_board_capture_vs_independent_charter :
    (∃ (b : Board Bool) (p : Charter),
      b.seats = {false, true} ∧
      (∀ i ∈ b.seats, 0 < b.harmAverted i ∧ b.harmAverted i < b.R_protect) ∧
      b.Equilibrium p firstNotice 2 1 2 ∅ pursueIfOpen ∧
      p.reprisal firstNotice (.seal firstNotice) = true ∧
      p.civilSent firstNotice (.seal firstNotice) = false) ∧
    independentCharter.BreaksCapture :=
  ⟨DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture.caring_board_witness,
   independent_charter_and_minimal_failures.1⟩

end BridgeInstitutionalCapture

end PartIICorporateEquilibria

end

open DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
  (breaksCapture_iff_four_safeguards) in
/-- Concurrent protection reduces expected harm at the intervention threshold. Apologies
preserve harmful equilibria, and the charter characterization identifies the safeguards needed
to break capture across every office move. -/
theorem concurrent_protection_apology_invariance_and_charter_safeguards :
    (type_of% concurrent_least_coercive_protection_dominates_serial_waiting) ∧
    (type_of% (@cheap_talk_apology_preserves_harm_nash_set)) ∧
    (type_of% bridge_caring_board_capture_vs_independent_charter) ∧
    (type_of% breaksCapture_iff_four_safeguards) :=
  ⟨concurrent_least_coercive_protection_dominates_serial_waiting,
   @cheap_talk_apology_preserves_harm_nash_set,
   bridge_caring_board_capture_vs_independent_charter,
   breaksCapture_iff_four_safeguards⟩

end DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria
