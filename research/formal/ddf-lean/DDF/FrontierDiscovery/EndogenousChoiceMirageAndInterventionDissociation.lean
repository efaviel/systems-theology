import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Foundations.ModalAndOntology
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Endogenous Choice Selection-Bias Mirage, Pharmacological Intervention Dissociation, Monocausal Mystery-Shield Lock-In, and Experiential-Twin Separation

Standalone formalization of four unified epistemological and evaluative theorems
showing how passive observation, rigid monocausal priors, and purely experiential
valuations systematically underdetermine underlying causal, evidentiary, and
relational structure, and how exogenous randomization, active structural
intervention, calibrated multi-cause inference, and veridical relational goods
restore strict separation:

1. **Endogenous Choice Selection-Bias Mirage vs. Blind-Choice Unbiasedness
   (`chen_risen_tie_conditioned_spread_strictly_positive_under_static_prefs`,
   `blind_choice_zero_spread_iff_static_prefs`)**:
   On an exact finite discrete probability space over `ℚ` with strictly static
   latent item valuations `(θ_A, θ_B)` (unchanged between Time 1 and Time 2),
   independent zero-mean Time-1 rating noise `(ε1_A, ε1_B)`, independent
   zero-mean choice utility noise `(η_A, η_B)`, fair tie-breaking coin `u`, and
   independent zero-mean Time-2 rating noise `(ε2_A, ε2_B)`:
   - Conditioning on an initial rating tie `R1_A = R1_B` and endogenous choice
     `chosen = argmax(θ + η)` on the symmetric model with scale `δ > 0` produces
     a strictly positive expected post-choice rating spread
     `E[R2_chosen - R2_rejected | R1_A = R1_B] = δ / 2 > 0` even though `Δ_θ = 0`
     (preferences never shift) and `E[θ_A - θ_B | R1_A = R1_B] = 0`.
   - Under an exogenous blind fair-coin assignment independent of `(θ, ε1, ε2)`
     on any finite base distribution with positive tie probability and any
     zero-mean Time-2 noise, `E_blind[R2_chosen - R2_rejected | R1_A = R1_B] = Δ_θ`
     identically, hence vanishes if and only if preferences are static (`Δ_θ = 0`).

2. **Two-Pathway Pharmacological Intervention Dissociation
   (`equal_relief_underdetermines_mechanism_and_referent_truth`,
   `antagonist_intervention_separates_observationally_identical_relief`)**:
   In a two-pathway Structural Causal Model (`TwoPathwaySCM`) with belief and
   conditioning input `B = (pathwayTag, trueReferent)`, latent mediators
   `M_op(B)` (endogenous opioid / expectation pathway) and `M_nonop(B)`
   (non-opioid conditioning pathway), macroscopic relief `Y = M_op + M_nonop`,
   and Pearl's structural intervention operator `doBlockOpioid` setting
   `M_op := 0` (`do(naloxone)`):
   - Distinct causal mechanisms with opposite referent truth values produce
     identically equal positive observational relief `Y(B₁) = Y(B₂) = r > 0`,
     rendering both mechanism and referent truth unidentifiable from `Y` alone.
   - Applying `doBlockOpioid` collapses opioid-pathway relief to `0` while
     leaving non-opioid relief intact at `r > 0`, achieving exact universal
     pathway identification while demonstrating that even full interventional
     and mediator identification still leaves external `trueReferent`
     underdetermined whenever mediators are referent-blind.

3. **Calibrated Multi-Cause Exculpation vs. Monocausal Mystery-Shield Lock-In
   (`calibrated_multi_cause_posterior_vanishes_under_exculpation`,
   `monocausal_mystery_shield_locks_posterior_at_one_forever`)**:
   When observed suffering `S` occurs iff guilt `G` or external calamity `C`
   occurs, followed by `k` independent public exculpatory audits `¬E_1, ..., ¬E_k`
   with observable-guilt miss rate `r ∈ (0, 1)` and innocent pass probability `1`:
   - A calibrated multi-cause Bayesian reasoner (`P(G) ∈ (0, 1)`, `P(C) > 0`)
     strictly lowers `P(G | S, ¬E_1..k)` at every exculpatory audit and drives
     it below any `ε > 0` for large enough `k`, achieving discriminative
     separation arbitrarily close to `1` against a detected guilty sufferer.
   - A rigid monocausal mystery-shield reasoner (`P_rigid(C) = 0`, introducing
     unfalsifiable auxiliary `G_hidden` with `P(¬E_i | G_hidden) = 1` for all `i`)
     locks `P_rigid(G_hidden | S, ¬E_1..k) = 1` for every `k : ℕ`, completely
     invariant to arbitrarily many exculpatory audits and exhibiting zero
     discriminative variation between innocent and guilty sufferers. Moreover,
     in a two-tier rigid model entertaining both public guilt `G_pub` and hidden
     guilt `G_hidden` with `P_rigid(C) = 0`, total guilt remains locked at `1`
     forever while each exculpatory audit strictly increases posterior belief in
     fabricated hidden guilt toward `1`.

4. **Negative-Pleasure Experiential Ceiling vs. Veridical Relational Goods
   (`every_experiential_functional_equates_veridical_and_deceptive_twins`,
   `veridical_relational_good_separates_twins_and_exceeds_zero`)**:
   For any world space `Ω`, experiential readout `Exp : Ω → E`, and purely
   experiential valuation `V_exp = f ∘ Exp`:
   - Any two experiential twins `ω_true, ω_fake` (`Exp ω_true = Exp ω_fake`)
     receive identical valuation under every purely experiential functional and
     remain bounded above by `0` under any non-positive hedonic ceiling (which
     encompasses both want-relief cessation of lack and distraction absorption).
   - Augmenting valuation with an objective veridical relational good
     `V_rel(ω) = f(Exp ω) + G_veridical(ω)` requiring genuine veridical
     correspondence and mutual agency yields `V_rel ω_true > 0 ≥ V_rel ω_fake`
     whenever `G_veridical ω_true > |f(Exp ω_true)|` and `G_veridical ω_fake = 0`,
     simultaneously refuting experiential reductionism and the non-positive
     hedonic ceiling.

## Explicit Modeling Boundaries

- **Exact finite rational arithmetic**: All probabilities, expectations,
  structural mediator outputs, Bayesian posteriors, and valuations are
  formalized over `ℚ`. Continuous Gaussian choice noise, continuous-dose
  pharmacokinetics, and non-stationary drift lie outside this discrete rational
  formalization.
- **Additive two-pathway mediation**: `TwoPathwaySCM` models macroscopic relief
  as an additive sum `Y = M_op + M_nonop` with exact receptor blockade
  `M_op := 0`. Partial antagonist affinity or nonlinear cross-pathway synergy
  would modify the quantitative contrast without removing observational
  underdetermination.
- **Exchangeable independent audits**: Section 3 models `k` conditionally
  independent public exculpatory audits with uniform detection-miss rate
  `r ∈ (0, 1)` and zero false-positive detection on innocent sufferers. Correlated
  audits or noisy false-positive rates alter convergence rates while leaving the
  rigid monocausal zero-calamity lock-in invariant.
- **Additive relational enrichment**: Section 4 represents enriched valuation as
  `f(Exp ω) + G_veridical(ω)` so that the experiential-twin separation and
  ceiling break depend explicitly on `G_veridical ω_true > |f(Exp ω_true)|` and
  `G_veridical ω_fake = 0`.
-/

namespace DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation

open Finset
open scoped BigOperators

/-! ## Section 1: Endogenous Choice Selection-Bias Mirage and Blind-Choice Unbiasedness -/

section FiniteProbability

/-- A finite discrete probability distribution on a finite type `α` with exact
nonnegative rational weights summing to `1`. -/
structure FiniteDist (α : Type*) [Fintype α] where
  prob : α → ℚ
  nonneg : ∀ a : α, 0 ≤ prob a
  sum_one : ∑ a : α, prob a = 1

/-- Exact rational expectation `E_μ[X]` under a finite distribution `μ`. -/
def expectation {α : Type*} [Fintype α] (μ : FiniteDist α) (X : α → ℚ) : ℚ :=
  ∑ a : α, μ.prob a * X a

/-- Exact probability `P_μ(E)` of a decidable event `E` under `μ`. -/
def eventProb {α : Type*} [Fintype α] (μ : FiniteDist α)
    (E : α → Prop) [DecidablePred E] : ℚ :=
  ∑ a : α, if E a then μ.prob a else 0

/-- Exact conditional expectation `E_μ[X | E]` under `μ` (returning `0` by
standard rational division convention when `eventProb μ E = 0`). -/
def condExpectation {α : Type*} [Fintype α] (μ : FiniteDist α)
    (E : α → Prop) [DecidablePred E] (X : α → ℚ) : ℚ :=
  (∑ a : α, if E a then μ.prob a * X a else 0) / eventProb μ E

/-- View a rational `FiniteDist α` as a canonical
`DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℚ α`. -/
def FiniteDist.toFiniteLaw {α : Type*} [Fintype α] (μ : FiniteDist α) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℚ α where
  prob := μ.prob
  nonneg := μ.nonneg
  sum_one := μ.sum_one

/-- Independent product distribution on `α × β`. -/
def prodDist {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteDist α) (ν : FiniteDist β) : FiniteDist (α × β) where
  prob := fun p => μ.prob p.1 * ν.prob p.2
  nonneg := fun p => mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_one :=
    (DDF.Foundations.FiniteProbabilityAndTilting.prodLaw μ.toFiniteLaw ν.toFiniteLaw).sum_one

/-- Fair uniform binary distribution on `Bool` (`1/2` on `true`, `1/2` on `false`). -/
def fairBoolDist : FiniteDist Bool where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by
    rw [Fintype.sum_bool]
    norm_num

/-- Marginal expectation of a left-factor random variable under an independent product law. -/
theorem expectation_prod_left {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteDist α) (ν : FiniteDist β) (X : α → ℚ) :
    expectation (prodDist μ ν) (fun p => X p.1) = expectation μ X :=
  DDF.Foundations.FiniteProbabilityAndTilting.expectation_prod_left
    μ.toFiniteLaw ν.toFiniteLaw X

/-- Marginal expectation of a right-factor random variable under an independent product law. -/
theorem expectation_prod_right {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteDist α) (ν : FiniteDist β) (Y : β → ℚ) :
    expectation (prodDist μ ν) (fun p => Y p.2) = expectation ν Y :=
  DDF.Foundations.FiniteProbabilityAndTilting.expectation_prod_right
    μ.toFiniteLaw ν.toFiniteLaw Y

/-- An event depending solely on the left factor has identical probability under
the product law `prodDist μ ν` and under `μ`. -/
theorem eventProb_prod_left {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteDist α) (ν : FiniteDist β)
    (E : α → Prop) [DecidablePred E] :
    eventProb (prodDist μ ν) (fun p => E p.1) = eventProb μ E :=
  DDF.Foundations.FiniteProbabilityAndTilting.eventProb_prod_left
    μ.toFiniteLaw ν.toFiniteLaw E

private theorem eventIndicator_expectation {α : Type*} [Fintype α]
    (μ : FiniteDist α) (E : α → Prop) [DecidablePred E] :
    DDF.Foundations.FiniteProbabilityAndTilting.expectation μ.toFiniteLaw
      (fun a => if E a then (1 : ℚ) else 0) = eventProb μ E := by
  unfold DDF.Foundations.FiniteProbabilityAndTilting.expectation eventProb
  dsimp only [FiniteDist.toFiniteLaw]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a
  · simp only [ite_eq_left h, mul_one]
  · simp only [ite_eq_right h, mul_zero]

private theorem condExpectation_eq_weightedExpectation {α : Type*} [Fintype α]
    (μ : FiniteDist α) (E : α → Prop) [DecidablePred E] (X : α → ℚ) :
    condExpectation μ E X =
      DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation μ.toFiniteLaw
        (fun a => if E a then (1 : ℚ) else 0) X := by
  unfold condExpectation DDF.Foundations.FiniteProbabilityAndTilting.weightedExpectation
  rw [eventIndicator_expectation]
  congr 1
  unfold DDF.Foundations.FiniteProbabilityAndTilting.expectation
  dsimp only [FiniteDist.toFiniteLaw]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a
  · simp only [ite_eq_left h, one_mul]
  · simp only [ite_eq_right h, zero_mul, mul_zero]

/-- Robertson-Price selection identity for conditional expectations: conditioning on a
positive-probability event `E` shifts the mean of `X` by `Cov(1_E, X) / P(E)`, wired onto
`DDF.Foundations.FiniteProbabilityAndTilting.robertson_price_selection_identity`. -/
theorem condExpectation_selection_bias_eq_cov_div_prob {α : Type*} [Fintype α]
    (μ : FiniteDist α) (E : α → Prop) [DecidablePred E] (X : α → ℚ)
    (hE : eventProb μ E ≠ 0) :
    condExpectation μ E X - expectation μ X =
      DDF.Foundations.FiniteProbabilityAndTilting.covariance μ.toFiniteLaw
        (fun a => if E a then (1 : ℚ) else 0) X / eventProb μ E := by
  have hw :
      DDF.Foundations.FiniteProbabilityAndTilting.expectation μ.toFiniteLaw
        (fun a => if E a then (1 : ℚ) else 0) ≠ 0 := by
    rw [eventIndicator_expectation]
    exact hE
  rw [condExpectation_eq_weightedExpectation]
  have hsel := DDF.Foundations.FiniteProbabilityAndTilting.robertson_price_selection_identity
    μ.toFiniteLaw (fun a => if E a then (1 : ℚ) else 0) X hw
  rw [eventIndicator_expectation] at hsel
  exact hsel

/-- Conditional expectation of a constant `c` on any positive-probability event equals `c`. -/
theorem condExpectation_const {α : Type*} [Fintype α]
    (μ : FiniteDist α) (E : α → Prop) [DecidablePred E]
    (hE : eventProb μ E ≠ 0) (c : ℚ) :
    condExpectation μ E (fun _ => c) = c := by
  have h := condExpectation_selection_bias_eq_cov_div_prob μ E (fun _ => c) hE
  rw [DDF.Foundations.FiniteProbabilityAndTilting.covariance_const_right, zero_div] at h
  have hconst : expectation μ (fun _ => c) = c :=
    DDF.Foundations.FiniteProbabilityAndTilting.expectation_const μ.toFiniteLaw c
  rw [hconst] at h
  exact sub_eq_zero.mp h

/-- Fubini marginalization for conditional expectations on an independent product law
when the conditioning event depends solely on the left factor `α`. -/
theorem condExpectation_prod_marginal {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteDist α) (ν : FiniteDist β)
    (E : α → Prop) [DecidablePred E]
    (Z : α → β → ℚ) :
    condExpectation (prodDist μ ν) (fun p => E p.1) (fun p => Z p.1 p.2) =
      condExpectation μ E (fun a => ∑ b : β, ν.prob b * Z a b) := by
  unfold condExpectation
  rw [eventProb_prod_left]
  congr 1
  unfold prodDist
  rw [Fintype.sum_prod_type]
  dsimp only
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a
  · simp only [ite_eq_left h]
    have hmul :
        ∑ b : β, μ.prob a * ν.prob b * Z a b =
          ∑ b : β, μ.prob a * (ν.prob b * Z a b) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hmul, ← Finset.mul_sum]
  · simp only [ite_eq_right h, Finset.sum_const_zero]

/-- Independent zero-mean additive noise `Y` on the right factor drops out
identically from conditional expectations conditioned on a left-factor event `E`. -/
theorem condExpectation_prod_add_zero_mean {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteDist α) (ν : FiniteDist β)
    (E : α → Prop) [DecidablePred E]
    (X : α → ℚ) (Y : α → β → ℚ)
    (hY : ∀ a : α, ∑ b : β, ν.prob b * Y a b = 0) :
    condExpectation (prodDist μ ν) (fun p => E p.1) (fun p => X p.1 + Y p.1 p.2) =
      condExpectation μ E X := by
  rw [condExpectation_prod_marginal μ ν E (fun a b => X a + Y a b)]
  congr 1
  funext a
  have hsplit :
      ∑ b : β, ν.prob b * (X a + Y a b) =
        ∑ b : β, (X a * ν.prob b + ν.prob b * Y a b) := by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ν.sum_one, hY a]
  ring

end FiniteProbability

section ChenRisenFreeChoiceModel

/-- The two items evaluated in the free-choice and blind-choice paradigms. -/
inductive ChoiceItem where
  | A
  | B
  deriving DecidableEq, Repr

/-- Signed spread `x_chosen - x_rejected` for a pair of item quantities `(xA, xB)`. -/
def chosenMinusRejected (chosen : ChoiceItem) (xA xB : ℚ) : ℚ :=
  match chosen with
  | .A => xA - xB
  | .B => xB - xA

/-- Time-1 noisy rating of item A: `R1_A = θ_A + ε1_A`. -/
def rating1A (θA ε1A : ℚ) : ℚ := θA + ε1A

/-- Time-1 noisy rating of item B: `R1_B = θ_B + ε1_B`. -/
def rating1B (θB ε1B : ℚ) : ℚ := θB + ε1B

/-- Noisy choice utility of item A: `C_A = θ_A + η_A`. -/
def choiceUtilA (θA ηA : ℚ) : ℚ := θA + ηA

/-- Noisy choice utility of item B: `C_B = θ_B + η_B`. -/
def choiceUtilB (θB ηB : ℚ) : ℚ := θB + ηB

/-- Endogenous choice rule `argmax(C_A, C_B)` with fair tie-breaker coin `tieCoin`
when `C_A = C_B`. -/
def chooseEndog (cA cB : ℚ) (tieCoin : Bool) : ChoiceItem :=
  if cB < cA then .A
  else if cA < cB then .B
  else match tieCoin with
    | true => .A
    | false => .B

/-- Exogenous blind choice assignment driven solely by a random coin `b : Bool`. -/
def blindChoice : Bool → ChoiceItem
  | true => .A
  | false => .B

/-- Post-choice true valuation of item A under baseline `θA`, realized choice `chosen`,
and true post-choice preference shift `Δ_θ` (`Δ_θ = 0` represents strictly static
preferences where true valuations never change between Time 1 and Time 2). -/
def trueVal2A (θA Δ_θ : ℚ) (chosen : ChoiceItem) : ℚ :=
  match chosen with
  | .A => θA + Δ_θ
  | .B => θA

/-- Post-choice true valuation of item B under baseline `θB`, realized choice `chosen`,
and true post-choice preference shift `Δ_θ`. -/
def trueVal2B (θB Δ_θ : ℚ) (chosen : ChoiceItem) : ℚ :=
  match chosen with
  | .A => θB
  | .B => θB + Δ_θ

/-- Time-2 noisy rating of item A: `R2_A = trueVal2A θA Δ_θ chosen + ε2A`. -/
def rating2A (θA Δ_θ ε2A : ℚ) (chosen : ChoiceItem) : ℚ :=
  trueVal2A θA Δ_θ chosen + ε2A

/-- Time-2 noisy rating of item B: `R2_B = trueVal2B θB Δ_θ chosen + ε2B`. -/
def rating2B (θB Δ_θ ε2B : ℚ) (chosen : ChoiceItem) : ℚ :=
  trueVal2B θB Δ_θ chosen + ε2B

/-- Under strictly static preferences (`Δ_θ = 0`), Time-2 true valuations equal
Time-1 true valuations identically for every choice. -/
theorem static_prefs_trueVal2_eq (θA θB : ℚ) (chosen : ChoiceItem) :
    trueVal2A θA 0 chosen = θA ∧ trueVal2B θB 0 chosen = θB := by
  cases chosen <;> dsimp only [trueVal2A, trueVal2B] <;> exact ⟨by ring, by ring⟩

/-- Exact algebraic decomposition of the post-choice rating spread `R2_chosen - R2_rejected`
into true static preference gap, genuine shift `Δ_θ`, and Time-2 rating noise difference. -/
theorem chosenMinusRejected_rating2 (chosen : ChoiceItem) (θA θB Δ_θ ε2A ε2B : ℚ) :
    chosenMinusRejected chosen (rating2A θA Δ_θ ε2A chosen) (rating2B θB Δ_θ ε2B chosen) =
      (chosenMinusRejected chosen θA θB + Δ_θ) + chosenMinusRejected chosen ε2A ε2B := by
  cases chosen <;> dsimp only [chosenMinusRejected, rating2A, rating2B, trueVal2A, trueVal2B] <;> ring

private theorem sum_chosenMinusRejected_zero_mean {Post : Type*} [Fintype Post]
    (μ_post : FiniteDist Post) (ε2A ε2B : Post → ℚ)
    (hA : expectation μ_post ε2A = 0) (hB : expectation μ_post ε2B = 0)
    (c : ChoiceItem) :
    ∑ z : Post, μ_post.prob z * chosenMinusRejected c (ε2A z) (ε2B z) = 0 := by
  cases c with
  | A =>
    change DDF.Foundations.FiniteProbabilityAndTilting.expectation μ_post.toFiniteLaw
      (fun z => ε2A z - ε2B z) = 0
    rw [DDF.Foundations.FiniteProbabilityAndTilting.expectation_sub μ_post.toFiniteLaw ε2A ε2B]
    change expectation μ_post ε2A - expectation μ_post ε2B = 0
    rw [hA, hB, sub_self]
  | B =>
    change DDF.Foundations.FiniteProbabilityAndTilting.expectation μ_post.toFiniteLaw
      (fun z => ε2B z - ε2A z) = 0
    rw [DDF.Foundations.FiniteProbabilityAndTilting.expectation_sub μ_post.toFiniteLaw ε2B ε2A]
    change expectation μ_post ε2B - expectation μ_post ε2A = 0
    rw [hB, hA, sub_self]

/-- Exact initial rating tie event `R1_A = R1_B` on an arbitrary base state space. -/
abbrev initialTie {Base : Type*} (θA θB ε1A ε1B : Base → ℚ) (s : Base) : Prop :=
  rating1A (θA s) (ε1A s) = rating1B (θB s) (ε1B s)

/-- Joint product distribution for the exogenous blind-choice control combining
base valuations and Time-1 noise `μ_base`, an independent fair assignment coin
`fairBoolDist`, and independent Time-2 rating noise `μ_post`. -/
def blindControlDist {Base Post : Type*} [Fintype Base] [Fintype Post]
    (μ_base : FiniteDist Base) (μ_post : FiniteDist Post) :
    FiniteDist ((Base × Bool) × Post) :=
  prodDist (prodDist μ_base fairBoolDist) μ_post

/-- Post-choice spread `R2_chosen - R2_rejected` under exogenous blind assignment. -/
def blindPostSpread {Base Post : Type*}
    (θA θB : Base → ℚ) (ε2A ε2B : Post → ℚ) (Δ_θ : ℚ)
    (ω : (Base × Bool) × Post) : ℚ :=
  let c := blindChoice ω.1.2
  chosenMinusRejected c
    (rating2A (θA ω.1.1) Δ_θ (ε2A ω.2) c)
    (rating2B (θB ω.1.1) Δ_θ (ε2B ω.2) c)

/-- **Theorem 1b (Exogenous Blind-Choice Unbiasedness).**
For ANY finite distribution `μ_base` on `(θ_A, θ_B, ε1_A, ε1_B)` with positive
initial-tie probability `P(R1_A = R1_B) > 0`, ANY independent zero-mean Time-2
rating noise `μ_post` (`E[ε2_A] = E[ε2_B] = 0`), and ANY genuine post-choice
preference shift `Δ_θ : ℚ`, exogenous fair blind assignment yields:
1. `E_blind[R2_chosen - R2_rejected | R1_A = R1_B] = Δ_θ` identically,
2. `E_blind[R2_chosen - R2_rejected | R1_A = R1_B] = 0 ↔ Δ_θ = 0` (zero spread
   if and only if preferences are strictly static), and
3. `0 < E_blind[R2_chosen - R2_rejected | R1_A = R1_B] ↔ 0 < Δ_θ`. -/
theorem blind_choice_zero_spread_iff_static_prefs
    {Base Post : Type*} [Fintype Base] [Fintype Post]
    (μ_base : FiniteDist Base) (μ_post : FiniteDist Post)
    (θA θB ε1A ε1B : Base → ℚ) (ε2A ε2B : Post → ℚ)
    (htie : 0 < eventProb μ_base (initialTie θA θB ε1A ε1B))
    (hε2A : expectation μ_post ε2A = 0)
    (hε2B : expectation μ_post ε2B = 0)
    (Δ_θ : ℚ) :
    let μ := blindControlDist μ_base μ_post
    let tieEvent := fun ω : (Base × Bool) × Post => initialTie θA θB ε1A ε1B ω.1.1
    let spread := blindPostSpread θA θB ε2A ε2B Δ_θ
    eventProb μ tieEvent = eventProb μ_base (initialTie θA θB ε1A ε1B) ∧
    condExpectation μ tieEvent spread = Δ_θ ∧
    (condExpectation μ tieEvent spread = 0 ↔ Δ_θ = 0) ∧
    (0 < condExpectation μ tieEvent spread ↔ 0 < Δ_θ) := by
  dsimp only
  have hprob :
      eventProb (blindControlDist μ_base μ_post)
        (fun ω : (Base × Bool) × Post => initialTie θA θB ε1A ε1B ω.1.1) =
        eventProb μ_base (initialTie θA θB ε1A ε1B) := by
    unfold blindControlDist
    rw [eventProb_prod_left (prodDist μ_base fairBoolDist) μ_post
      (fun p : Base × Bool => initialTie θA θB ε1A ε1B p.1)]
    exact eventProb_prod_left μ_base fairBoolDist (initialTie θA θB ε1A ε1B)
  have hnoise_zero :
      ∀ p : Base × Bool,
        ∑ z : Post, μ_post.prob z * chosenMinusRejected (blindChoice p.2) (ε2A z) (ε2B z) = 0 :=
    fun p => sum_chosenMinusRejected_zero_mean μ_post ε2A ε2B hε2A hε2B (blindChoice p.2)
  have hspread_eq :
      blindPostSpread θA θB ε2A ε2B Δ_θ =
        fun ω : (Base × Bool) × Post =>
          (chosenMinusRejected (blindChoice ω.1.2) (θA ω.1.1) (θB ω.1.1) + Δ_θ) +
            chosenMinusRejected (blindChoice ω.1.2) (ε2A ω.2) (ε2B ω.2) := by
    funext ω
    unfold blindPostSpread
    exact chosenMinusRejected_rating2 (blindChoice ω.1.2) (θA ω.1.1) (θB ω.1.1) Δ_θ
      (ε2A ω.2) (ε2B ω.2)
  have hexp :
      condExpectation (blindControlDist μ_base μ_post)
        (fun ω : (Base × Bool) × Post => initialTie θA θB ε1A ε1B ω.1.1)
        (blindPostSpread θA θB ε2A ε2B Δ_θ) = Δ_θ := by
    rw [hspread_eq]
    unfold blindControlDist
    rw [condExpectation_prod_add_zero_mean (prodDist μ_base fairBoolDist) μ_post
      (fun p : Base × Bool => initialTie θA θB ε1A ε1B p.1)
      (fun p : Base × Bool => chosenMinusRejected (blindChoice p.2) (θA p.1) (θB p.1) + Δ_θ)
      (fun p z => chosenMinusRejected (blindChoice p.2) (ε2A z) (ε2B z))
      hnoise_zero]
    rw [condExpectation_prod_marginal μ_base fairBoolDist
      (initialTie θA θB ε1A ε1B)
      (fun s b => chosenMinusRejected (blindChoice b) (θA s) (θB s) + Δ_θ)]
    have hinner :
        (fun s : Base =>
          ∑ b : Bool, fairBoolDist.prob b *
            (chosenMinusRejected (blindChoice b) (θA s) (θB s) + Δ_θ)) =
          fun _ => Δ_θ := by
      funext s
      rw [Fintype.sum_bool]
      dsimp only [fairBoolDist, blindChoice, chosenMinusRejected]
      ring
    rw [hinner]
    exact condExpectation_const μ_base (initialTie θA θB ε1A ε1B) htie.ne' Δ_θ
  refine ⟨hprob, hexp, ?_, ?_⟩
  · rw [hexp]
  · rw [hexp]

/-! ### Explicit Symmetric Finite Distribution for the Chen-Risen Selection-Bias Mirage -/

/-- Two-point true valuation map `Bool → {0, 2 * δ}`. -/
def valOfBool (δ : ℚ) : Bool → ℚ
  | true => 2 * δ
  | false => 0

/-- Two-point symmetric zero-mean noise map `Bool → {-δ, +δ}`. -/
def noiseOfBool (δ : ℚ) : Bool → ℚ
  | true => δ
  | false => -δ

/-- Uniform independent pair distribution on `Bool × Bool` (`1/4` each). -/
def fairPairDist : FiniteDist (Bool × Bool) :=
  prodDist fairBoolDist fairBoolDist

/-- Uniform independent triple distribution on `Bool × (Bool × Bool)` (`1/8` each). -/
def fairTripleDist : FiniteDist (Bool × (Bool × Bool)) :=
  prodDist fairBoolDist fairPairDist

/-- Base state `(θ_A, θ_B)` paired with Time-1 rating noise `(ε1_A, ε1_B)`. -/
abbrev CRPreBase := (Bool × Bool) × (Bool × Bool)

/-- Choice noise `(η_A, η_B)` paired with fair tie-breaker coin `u`. -/
abbrev CRChoiceBlock := Bool × (Bool × Bool)

/-- Time-2 rating noise `(ε2_A, ε2_B)`. -/
abbrev CRPostBlock := Bool × Bool

/-- Complete finite sample space for the Chen-Risen free-choice model. -/
abbrev CRState := (CRPreBase × CRChoiceBlock) × CRPostBlock

/-- Independent uniform distribution on `CRPreBase`. -/
def crPreBaseDist : FiniteDist CRPreBase :=
  prodDist fairPairDist fairPairDist

/-- Independent uniform distribution on `CRChoiceBlock`. -/
def crChoiceDist : FiniteDist CRChoiceBlock :=
  fairTripleDist

/-- Independent uniform distribution on `CRPostBlock`. -/
def crPostDist : FiniteDist CRPostBlock :=
  fairPairDist

/-- Full independent product distribution on `CRState`. -/
def chenRisenDist : FiniteDist CRState :=
  prodDist (prodDist crPreBaseDist crChoiceDist) crPostDist

/-- Latent static true valuation `θ_A` on `CRPreBase`. -/
def crThetaA (δ : ℚ) (s : CRPreBase) : ℚ := valOfBool δ s.1.1

/-- Latent static true valuation `θ_B` on `CRPreBase`. -/
def crThetaB (δ : ℚ) (s : CRPreBase) : ℚ := valOfBool δ s.1.2

/-- Time-1 rating noise `ε1_A` on `CRPreBase`. -/
def crEps1A (δ : ℚ) (s : CRPreBase) : ℚ := noiseOfBool δ s.2.1

/-- Time-1 rating noise `ε1_B` on `CRPreBase`. -/
def crEps1B (δ : ℚ) (s : CRPreBase) : ℚ := noiseOfBool δ s.2.2

/-- Choice utility noise `η_A` on `CRChoiceBlock`. -/
def crEtaA (δ : ℚ) (c : CRChoiceBlock) : ℚ := noiseOfBool δ c.1

/-- Choice utility noise `η_B` on `CRChoiceBlock`. -/
def crEtaB (δ : ℚ) (c : CRChoiceBlock) : ℚ := noiseOfBool δ c.2.1

/-- Time-2 rating noise `ε2_A` on `CRPostBlock`. -/
def crEps2A (δ : ℚ) (z : CRPostBlock) : ℚ := noiseOfBool δ z.1

/-- Time-2 rating noise `ε2_B` on `CRPostBlock`. -/
def crEps2B (δ : ℚ) (z : CRPostBlock) : ℚ := noiseOfBool δ z.2

/-- Initial rating tie event `R1_A = R1_B` on `CRPreBase`. -/
abbrev crTie (δ : ℚ) (s : CRPreBase) : Prop :=
  initialTie (crThetaA δ) (crThetaB δ) (crEps1A δ) (crEps1B δ) s

/-- Endogenous choice `argmax(θ_A + η_A, θ_B + η_B)` with fair tie-breaker coin. -/
def crEndogChoice (δ : ℚ) (bθ : Bool × Bool) (c : CRChoiceBlock) : ChoiceItem :=
  chooseEndog
    (choiceUtilA (valOfBool δ bθ.1) (noiseOfBool δ c.1))
    (choiceUtilB (valOfBool δ bθ.2) (noiseOfBool δ c.2.1))
    c.2.2

/-- Post-choice spread `R2_chosen - R2_rejected` under endogenous choice and
true preference shift `Δ_θ` (`Δ_θ = 0` for strictly static preferences). -/
def crEndogPostSpread (δ Δ_θ : ℚ) (ω : CRState) : ℚ :=
  let c := crEndogChoice δ ω.1.1.1 ω.1.2
  chosenMinusRejected c
    (rating2A (crThetaA δ ω.1.1) Δ_θ (crEps2A δ ω.2) c)
    (rating2B (crThetaB δ ω.1.1) Δ_θ (crEps2B δ ω.2) c)

private theorem expectation_fairBool_noise (δ : ℚ) :
    expectation fairBoolDist (noiseOfBool δ) = 0 := by
  unfold expectation fairBoolDist
  rw [Fintype.sum_bool]
  dsimp only [noiseOfBool]
  ring

private theorem crEps2_zero_mean (δ : ℚ) :
    expectation crPostDist (crEps2A δ) = 0 ∧ expectation crPostDist (crEps2B δ) = 0 := by
  constructor
  · unfold crPostDist fairPairDist crEps2A
    rw [expectation_prod_left fairBoolDist fairBoolDist (noiseOfBool δ)]
    exact expectation_fairBool_noise δ
  · unfold crPostDist fairPairDist crEps2B
    rw [expectation_prod_right fairBoolDist fairBoolDist (noiseOfBool δ)]
    exact expectation_fairBool_noise δ

private theorem chenRisen_all_six_noises_zero_mean (δ : ℚ) :
    expectation chenRisenDist (fun ω => crEps1A δ ω.1.1) = 0 ∧
    expectation chenRisenDist (fun ω => crEps1B δ ω.1.1) = 0 ∧
    expectation chenRisenDist (fun ω => crEtaA δ ω.1.2) = 0 ∧
    expectation chenRisenDist (fun ω => crEtaB δ ω.1.2) = 0 ∧
    expectation chenRisenDist (fun ω => crEps2A δ ω.2) = 0 ∧
    expectation chenRisenDist (fun ω => crEps2B δ ω.2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold chenRisenDist
    rw [expectation_prod_left (prodDist crPreBaseDist crChoiceDist) crPostDist
      (fun p : CRPreBase × CRChoiceBlock => crEps1A δ p.1)]
    rw [expectation_prod_left crPreBaseDist crChoiceDist (crEps1A δ)]
    unfold crPreBaseDist crEps1A
    rw [expectation_prod_right fairPairDist fairPairDist (fun bε : Bool × Bool => noiseOfBool δ bε.1)]
    unfold fairPairDist
    rw [expectation_prod_left fairBoolDist fairBoolDist (noiseOfBool δ)]
    exact expectation_fairBool_noise δ
  · unfold chenRisenDist
    rw [expectation_prod_left (prodDist crPreBaseDist crChoiceDist) crPostDist
      (fun p : CRPreBase × CRChoiceBlock => crEps1B δ p.1)]
    rw [expectation_prod_left crPreBaseDist crChoiceDist (crEps1B δ)]
    unfold crPreBaseDist crEps1B
    rw [expectation_prod_right fairPairDist fairPairDist (fun bε : Bool × Bool => noiseOfBool δ bε.2)]
    unfold fairPairDist
    rw [expectation_prod_right fairBoolDist fairBoolDist (noiseOfBool δ)]
    exact expectation_fairBool_noise δ
  · unfold chenRisenDist
    rw [expectation_prod_left (prodDist crPreBaseDist crChoiceDist) crPostDist
      (fun p : CRPreBase × CRChoiceBlock => crEtaA δ p.2)]
    rw [expectation_prod_right crPreBaseDist crChoiceDist (crEtaA δ)]
    unfold crChoiceDist fairTripleDist crEtaA
    rw [expectation_prod_left fairBoolDist fairPairDist (noiseOfBool δ)]
    exact expectation_fairBool_noise δ
  · unfold chenRisenDist
    rw [expectation_prod_left (prodDist crPreBaseDist crChoiceDist) crPostDist
      (fun p : CRPreBase × CRChoiceBlock => crEtaB δ p.2)]
    rw [expectation_prod_right crPreBaseDist crChoiceDist (crEtaB δ)]
    unfold crChoiceDist fairTripleDist crEtaB
    rw [expectation_prod_right fairBoolDist fairPairDist (fun p : Bool × Bool => noiseOfBool δ p.1)]
    unfold fairPairDist
    rw [expectation_prod_left fairBoolDist fairBoolDist (noiseOfBool δ)]
    exact expectation_fairBool_noise δ
  · unfold chenRisenDist
    rw [expectation_prod_right (prodDist crPreBaseDist crChoiceDist) crPostDist (crEps2A δ)]
    exact (crEps2_zero_mean δ).1
  · unfold chenRisenDist
    rw [expectation_prod_right (prodDist crPreBaseDist crChoiceDist) crPostDist (crEps2B δ)]
    exact (crEps2_zero_mean δ).2

private theorem tieWeightGivenTheta {δ : ℚ} (hδ : 0 < δ) (bθ : Bool × Bool) :
    (∑ bε : Bool × Bool,
      if crTie δ (bθ, bε) then fairPairDist.prob bε else 0) =
      match bθ with
      | (true, true) => 1 / 2
      | (false, false) => 1 / 2
      | (true, false) => 1 / 4
      | (false, true) => 1 / 4 := by
  rcases bθ with ⟨a, b⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases a with
  | false =>
    cases b with
    | false =>
      dsimp only [crTie, initialTie, rating1A, rating1B, crThetaA, crThetaB,
        crEps1A, crEps1B, valOfBool, noiseOfBool, fairPairDist, prodDist, fairBoolDist]
      simp only [eq_true (rfl : (0 : ℚ) + δ = 0 + δ),
        eq_false (fun h : (0 : ℚ) + δ = 0 + -δ => by linarith),
        eq_false (fun h : (0 : ℚ) + -δ = 0 + δ => by linarith),
        eq_true (rfl : (0 : ℚ) + -δ = 0 + -δ),
        ite_true, ite_false]
      norm_num
    | true =>
      dsimp only [crTie, initialTie, rating1A, rating1B, crThetaA, crThetaB,
        crEps1A, crEps1B, valOfBool, noiseOfBool, fairPairDist, prodDist, fairBoolDist]
      simp only [eq_false (fun h : (0 : ℚ) + δ = 2 * δ + δ => by linarith),
        eq_true (by ring : (0 : ℚ) + δ = 2 * δ + -δ),
        eq_false (fun h : (0 : ℚ) + -δ = 2 * δ + δ => by linarith),
        eq_false (fun h : (0 : ℚ) + -δ = 2 * δ + -δ => by linarith),
        ite_true, ite_false]
      norm_num
  | true =>
    cases b with
    | false =>
      dsimp only [crTie, initialTie, rating1A, rating1B, crThetaA, crThetaB,
        crEps1A, crEps1B, valOfBool, noiseOfBool, fairPairDist, prodDist, fairBoolDist]
      simp only [eq_false (fun h : 2 * δ + δ = (0 : ℚ) + δ => by linarith),
        eq_false (fun h : 2 * δ + δ = (0 : ℚ) + -δ => by linarith),
        eq_true (by ring : 2 * δ + -δ = (0 : ℚ) + δ),
        eq_false (fun h : 2 * δ + -δ = (0 : ℚ) + -δ => by linarith),
        ite_true, ite_false]
      norm_num
    | true =>
      dsimp only [crTie, initialTie, rating1A, rating1B, crThetaA, crThetaB,
        crEps1A, crEps1B, valOfBool, noiseOfBool, fairPairDist, prodDist, fairBoolDist]
      simp only [eq_true (rfl : 2 * δ + δ = 2 * δ + δ),
        eq_false (fun h : 2 * δ + δ = 2 * δ + -δ => by linarith),
        eq_false (fun h : 2 * δ + -δ = 2 * δ + δ => by linarith),
        eq_true (rfl : 2 * δ + -δ = 2 * δ + -δ),
        ite_true, ite_false]
      norm_num

private theorem tieNumeratorOfTheta {δ : ℚ} (hδ : 0 < δ) (g : Bool × Bool → ℚ) :
    (∑ s : CRPreBase, if crTie δ s then crPreBaseDist.prob s * g s.1 else 0) =
      (1 / 8) * g (true, true) + (1 / 16) * g (true, false) +
        (1 / 16) * g (false, true) + (1 / 8) * g (false, false) := by
  unfold crPreBaseDist prodDist
  rw [Fintype.sum_prod_type]
  dsimp only
  have hstep :
      ∀ bθ : Bool × Bool,
        (∑ bε : Bool × Bool,
          if crTie δ (bθ, bε) then
            fairPairDist.prob bθ * fairPairDist.prob bε * g bθ
          else 0) =
          fairPairDist.prob bθ * g bθ *
            (∑ bε : Bool × Bool, if crTie δ (bθ, bε) then fairPairDist.prob bε else 0) := by
    intro bθ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro bε _
    by_cases h : crTie δ (bθ, bε)
    · simp only [ite_eq_left h]
      ring
    · simp only [ite_eq_right h, mul_zero]
  simp_rw [hstep, tieWeightGivenTheta hδ]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fairPairDist, prodDist, fairBoolDist]
  ring

private theorem crTie_eventProb_preBase {δ : ℚ} (hδ : 0 < δ) :
    eventProb crPreBaseDist (crTie δ) = 3 / 8 := by
  have h1 :
      eventProb crPreBaseDist (crTie δ) =
        ∑ s : CRPreBase, if crTie δ s then crPreBaseDist.prob s * 1 else 0 := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : crTie δ s
    · simp only [ite_eq_left h, mul_one]
    · simp only [ite_eq_right h]
  rw [h1, tieNumeratorOfTheta hδ (fun _ => 1)]
  norm_num

private theorem crEndogChoice_true_false {δ : ℚ} (hδ : 0 < δ) :
    (∀ u, crEndogChoice δ (true, false) (true, true, u) = .A) ∧
    (∀ u, crEndogChoice δ (true, false) (true, false, u) = .A) ∧
    (∀ u, crEndogChoice δ (true, false) (false, false, u) = .A) ∧
    crEndogChoice δ (true, false) (false, true, true) = .A ∧
    crEndogChoice δ (true, false) (false, true, false) = .B := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    exact ite_eq_left (by linarith : (0 : ℚ) + δ < 2 * δ + δ)
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    exact ite_eq_left (by linarith : (0 : ℚ) + -δ < 2 * δ + δ)
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    exact ite_eq_left (by linarith : (0 : ℚ) + -δ < 2 * δ + -δ)
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : (0 : ℚ) + δ < 2 * δ + -δ => by linarith),
      eq_false (fun h : 2 * δ + -δ < (0 : ℚ) + δ => by linarith), ite_false]
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : (0 : ℚ) + δ < 2 * δ + -δ => by linarith),
      eq_false (fun h : 2 * δ + -δ < (0 : ℚ) + δ => by linarith), ite_false]

private theorem crEndogChoice_false_true {δ : ℚ} (hδ : 0 < δ) :
    (∀ u, crEndogChoice δ (false, true) (true, true, u) = .B) ∧
    (∀ u, crEndogChoice δ (false, true) (false, true, u) = .B) ∧
    (∀ u, crEndogChoice δ (false, true) (false, false, u) = .B) ∧
    crEndogChoice δ (false, true) (true, false, true) = .A ∧
    crEndogChoice δ (false, true) (true, false, false) = .B := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : 2 * δ + δ < (0 : ℚ) + δ => by linarith),
      eq_true (by linarith : (0 : ℚ) + δ < 2 * δ + δ), ite_false, ite_true]
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : 2 * δ + δ < (0 : ℚ) + -δ => by linarith),
      eq_true (by linarith : (0 : ℚ) + -δ < 2 * δ + δ), ite_false, ite_true]
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : 2 * δ + -δ < (0 : ℚ) + -δ => by linarith),
      eq_true (by linarith : (0 : ℚ) + -δ < 2 * δ + -δ), ite_false, ite_true]
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : 2 * δ + -δ < (0 : ℚ) + δ => by linarith),
      eq_false (fun h : (0 : ℚ) + δ < 2 * δ + -δ => by linarith), ite_false]
  · dsimp only [crEndogChoice, chooseEndog, choiceUtilA, choiceUtilB, valOfBool, noiseOfBool]
    simp only [eq_false (fun h : 2 * δ + -δ < (0 : ℚ) + δ => by linarith),
      eq_false (fun h : (0 : ℚ) + δ < 2 * δ + -δ => by linarith), ite_false]

private def expectedTrueSpreadGivenTheta (δ : ℚ) (bθ : Bool × Bool) : ℚ :=
  ∑ c : CRChoiceBlock,
    crChoiceDist.prob c *
      chosenMinusRejected (crEndogChoice δ bθ c) (valOfBool δ bθ.1) (valOfBool δ bθ.2)

private theorem expectedTrueSpreadGivenTheta_diag (δ : ℚ) (b : Bool) :
    expectedTrueSpreadGivenTheta δ (b, b) = 0 := by
  unfold expectedTrueSpreadGivenTheta
  have hzero :
      ∀ c : CRChoiceBlock,
        crChoiceDist.prob c *
          chosenMinusRejected (crEndogChoice δ (b, b) c) (valOfBool δ b) (valOfBool δ b) = 0 := by
    intro c
    cases crEndogChoice δ (b, b) c <;> dsimp only [chosenMinusRejected] <;> ring
  simp_rw [hzero]
  exact Finset.sum_const_zero

private theorem expectedTrueSpreadGivenTheta_true_false {δ : ℚ} (hδ : 0 < δ) :
    expectedTrueSpreadGivenTheta δ (true, false) = 3 * δ / 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := crEndogChoice_true_false hδ
  unfold expectedTrueSpreadGivenTheta
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [h1, h2, h3, h4, h5,
    crChoiceDist, fairTripleDist, fairPairDist, prodDist, fairBoolDist,
    valOfBool, chosenMinusRejected]
  ring

private theorem expectedTrueSpreadGivenTheta_false_true {δ : ℚ} (hδ : 0 < δ) :
    expectedTrueSpreadGivenTheta δ (false, true) = 3 * δ / 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := crEndogChoice_false_true hδ
  unfold expectedTrueSpreadGivenTheta
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [h1, h2, h3, h4, h5,
    crChoiceDist, fairTripleDist, fairPairDist, prodDist, fairBoolDist,
    valOfBool, chosenMinusRejected]
  ring

/-- **Theorem 1a (Chen-Risen Endogenous Choice Selection-Bias Mirage Under Strictly Static Preferences).**
On the explicit symmetric finite discrete distribution `chenRisenDist` with
scale `δ > 0` (`θ_A, θ_B ∈ {0, 2δ}` and six independent zero-mean noises
`ε1_A, ε1_B, η_A, η_B, ε2_A, ε2_B ∈ {-δ, +δ}` plus fair tie-breaking coin `u`),
with **strictly static** preferences (`Δ_θ = 0`, so true valuations `(θ_A, θ_B)`
never change between Time 1 and Time 2):
1. All six noise random variables have exact expectation `0`.
2. Time-2 true valuations coincide identically with Time-1 true valuations on every outcome.
3. Initial rating ties `R1_A = R1_B` occur with exact probability `3 / 8 > 0`.
4. Conditional on an initial rating tie, the pre-choice true preference gap
   `E[θ_A - θ_B | R1_A = R1_B]` is identically `0`.
5. Yet conditioning on `R1_A = R1_B` and endogenous choice `chosen = argmax(C_A, C_B)`
   produces a **strictly positive** expected post-choice rating spread
   `E[R2_chosen - R2_rejected | R1_A = R1_B] = δ / 2 > 0`.
6. On the exact same static-preference distribution `(crPreBaseDist, crPostDist)`,
   exogenous blind choice yields exact spread `0`, demonstrating that blind-choice
   controls are mathematically required to separate genuine preference change from
   order-statistic selection bias. -/
theorem chen_risen_tie_conditioned_spread_strictly_positive_under_static_prefs
    {δ : ℚ} (hδ : 0 < δ) :
    let tieEvent := fun ω : CRState => crTie δ ω.1.1
    let endogSpread := crEndogPostSpread δ 0
    (expectation chenRisenDist (fun ω => crEps1A δ ω.1.1) = 0 ∧
     expectation chenRisenDist (fun ω => crEps1B δ ω.1.1) = 0 ∧
     expectation chenRisenDist (fun ω => crEtaA δ ω.1.2) = 0 ∧
     expectation chenRisenDist (fun ω => crEtaB δ ω.1.2) = 0 ∧
     expectation chenRisenDist (fun ω => crEps2A δ ω.2) = 0 ∧
     expectation chenRisenDist (fun ω => crEps2B δ ω.2) = 0) ∧
    (∀ ω : CRState,
      let c := crEndogChoice δ ω.1.1.1 ω.1.2
      trueVal2A (crThetaA δ ω.1.1) 0 c = crThetaA δ ω.1.1 ∧
      trueVal2B (crThetaB δ ω.1.1) 0 c = crThetaB δ ω.1.1) ∧
    eventProb chenRisenDist tieEvent = 3 / 8 ∧
    condExpectation crPreBaseDist (crTie δ) (fun s => crThetaA δ s - crThetaB δ s) = 0 ∧
    condExpectation chenRisenDist tieEvent endogSpread = δ / 2 ∧
    0 < condExpectation chenRisenDist tieEvent endogSpread ∧
    condExpectation (blindControlDist crPreBaseDist crPostDist)
      (fun ω => crTie δ ω.1.1)
      (blindPostSpread (crThetaA δ) (crThetaB δ) (crEps2A δ) (crEps2B δ) 0) = 0 := by
  dsimp only
  have htie_pre : eventProb crPreBaseDist (crTie δ) = 3 / 8 := crTie_eventProb_preBase hδ
  have htie_full : eventProb chenRisenDist (fun ω : CRState => crTie δ ω.1.1) = 3 / 8 := by
    unfold chenRisenDist
    rw [eventProb_prod_left (prodDist crPreBaseDist crChoiceDist) crPostDist
      (fun p : CRPreBase × CRChoiceBlock => crTie δ p.1)]
    rw [eventProb_prod_left crPreBaseDist crChoiceDist (crTie δ)]
    exact htie_pre
  have hpre_zero :
      condExpectation crPreBaseDist (crTie δ) (fun s => crThetaA δ s - crThetaB δ s) = 0 := by
    unfold condExpectation
    rw [htie_pre]
    have hnum :
        (∑ s : CRPreBase, if crTie δ s then crPreBaseDist.prob s * (crThetaA δ s - crThetaB δ s) else 0) = 0 := by
      have hstep :
          (∑ s : CRPreBase, if crTie δ s then crPreBaseDist.prob s * (crThetaA δ s - crThetaB δ s) else 0) =
            (1 / 8) * (valOfBool δ true - valOfBool δ true) +
              (1 / 16) * (valOfBool δ true - valOfBool δ false) +
              (1 / 16) * (valOfBool δ false - valOfBool δ true) +
              (1 / 8) * (valOfBool δ false - valOfBool δ false) :=
        tieNumeratorOfTheta hδ (fun bθ => valOfBool δ bθ.1 - valOfBool δ bθ.2)
      rw [hstep]
      dsimp only [valOfBool]
      ring
    rw [hnum, zero_div]
  have hnoise_zero :
      ∀ p : CRPreBase × CRChoiceBlock,
        ∑ z : CRPostBlock,
          crPostDist.prob z *
            chosenMinusRejected (crEndogChoice δ p.1.1 p.2) (crEps2A δ z) (crEps2B δ z) = 0 :=
    fun p => sum_chosenMinusRejected_zero_mean crPostDist (crEps2A δ) (crEps2B δ)
      (crEps2_zero_mean δ).1 (crEps2_zero_mean δ).2 (crEndogChoice δ p.1.1 p.2)
  have hspread_decomp :
      crEndogPostSpread δ 0 =
        fun ω : CRState =>
          chosenMinusRejected (crEndogChoice δ ω.1.1.1 ω.1.2)
            (crThetaA δ ω.1.1) (crThetaB δ ω.1.1) +
          chosenMinusRejected (crEndogChoice δ ω.1.1.1 ω.1.2)
            (crEps2A δ ω.2) (crEps2B δ ω.2) := by
    funext ω
    unfold crEndogPostSpread
    rw [chosenMinusRejected_rating2, add_zero]
  have hendog_val :
      condExpectation chenRisenDist (fun ω : CRState => crTie δ ω.1.1)
        (crEndogPostSpread δ 0) = δ / 2 := by
    rw [hspread_decomp]
    unfold chenRisenDist
    rw [condExpectation_prod_add_zero_mean (prodDist crPreBaseDist crChoiceDist) crPostDist
      (fun p : CRPreBase × CRChoiceBlock => crTie δ p.1)
      (fun p : CRPreBase × CRChoiceBlock =>
        chosenMinusRejected (crEndogChoice δ p.1.1 p.2) (crThetaA δ p.1) (crThetaB δ p.1))
      (fun p z => chosenMinusRejected (crEndogChoice δ p.1.1 p.2) (crEps2A δ z) (crEps2B δ z))
      hnoise_zero]
    rw [condExpectation_prod_marginal crPreBaseDist crChoiceDist (crTie δ)
      (fun s c => chosenMinusRejected (crEndogChoice δ s.1 c) (crThetaA δ s) (crThetaB δ s))]
    unfold condExpectation
    rw [htie_pre]
    have hnum :
        (∑ s : CRPreBase,
          if crTie δ s then
            crPreBaseDist.prob s * expectedTrueSpreadGivenTheta δ s.1
          else 0) = 3 * δ / 16 := by
      rw [tieNumeratorOfTheta hδ (expectedTrueSpreadGivenTheta δ),
        expectedTrueSpreadGivenTheta_diag δ true,
        expectedTrueSpreadGivenTheta_diag δ false,
        expectedTrueSpreadGivenTheta_true_false hδ,
        expectedTrueSpreadGivenTheta_false_true hδ]
      ring
    have hmatch :
        (∑ s : CRPreBase,
          if crTie δ s then
            crPreBaseDist.prob s *
              ∑ c : CRChoiceBlock,
                crChoiceDist.prob c *
                  chosenMinusRejected (crEndogChoice δ s.1 c) (crThetaA δ s) (crThetaB δ s)
          else 0) = 3 * δ / 16 := by
      unfold expectedTrueSpreadGivenTheta at hnum
      unfold crThetaA crThetaB
      exact hnum
    rw [hmatch, div_eq_iff (by norm_num : (3 / 8 : ℚ) ≠ 0)]
    ring
  have hblind_zero :
      condExpectation (blindControlDist crPreBaseDist crPostDist)
        (fun ω => crTie δ ω.1.1)
        (blindPostSpread (crThetaA δ) (crThetaB δ) (crEps2A δ) (crEps2B δ) 0) = 0 := by
    have htie_pos : 0 < eventProb crPreBaseDist (crTie δ) := by
      rw [htie_pre]
      norm_num
    exact (blind_choice_zero_spread_iff_static_prefs crPreBaseDist crPostDist
      (crThetaA δ) (crThetaB δ) (crEps1A δ) (crEps1B δ) (crEps2A δ) (crEps2B δ)
      htie_pos (crEps2_zero_mean δ).1 (crEps2_zero_mean δ).2 0).2.1
  refine ⟨chenRisen_all_six_noises_zero_mean δ,
    fun ω => static_prefs_trueVal2_eq (crThetaA δ ω.1.1) (crThetaB δ ω.1.1)
      (crEndogChoice δ ω.1.1.1 ω.1.2),
    htie_full, hpre_zero, hendog_val, ?_, hblind_zero⟩
  rw [hendog_val]
  linarith

end ChenRisenFreeChoiceModel

/-! ## Section 2: Amanzio-Benedetti Pharmacological Intervention Dissociation (`do(naloxone)`) -/

section PharmacologicalInterventionDissociation

/-- Causal analgesia pathway tag separating endogenous opioid expectation from
non-opioid pharmacological conditioning. -/
inductive AnalgesiaPathway where
  | opioidExpectation
  | nonOpioidConditioning
  deriving DecidableEq, Repr

/-- Belief and conditioning input carrying both the active causal pathway tag
and the objective truth value of the therapeutic referent (`trueReferent`). -/
structure BeliefConditioningInput where
  pathwayTag : AnalgesiaPathway
  trueReferent : Bool
  deriving DecidableEq, Repr

/-- Two-pathway Structural Causal Model (`TwoPathwaySCM`) with latent mediators
`M_op` (endogenous opioid / expectation pathway) and `M_nonop` (non-opioid
conditioning pathway) determining macroscopic relief `Y = M_op + M_nonop`. -/
structure TwoPathwaySCM where
  M_op : BeliefConditioningInput → ℚ
  M_nonop : BeliefConditioningInput → ℚ

/-- Macroscopic observational relief readout `Y(B) = M_op(B) + M_nonop(B)`. -/
def TwoPathwaySCM.relief (scm : TwoPathwaySCM) (B : BeliefConditioningInput) : ℚ :=
  scm.M_op B + scm.M_nonop B

/-- Exact Pearl structural intervention `do(M_op := 0)` modeling pharmacological
opioid-receptor blockade (`do(naloxone)`): overrides the opioid mediator to `0`
while leaving the non-opioid conditioning mediator invariant. -/
def doBlockOpioid (scm : TwoPathwaySCM) : TwoPathwaySCM where
  M_op := fun _ => 0
  M_nonop := scm.M_nonop

/-- Under `doBlockOpioid` (`do(naloxone)`), macroscopic relief isolates the
non-opioid mediator `M_nonop` exactly. -/
theorem doBlockOpioid_relief (scm : TwoPathwaySCM) (B : BeliefConditioningInput) :
    (doBlockOpioid scm).relief B = scm.M_nonop B := by
  dsimp only [TwoPathwaySCM.relief, doBlockOpioid]
  ring

/-- The interventional contrast `Y(B) - Y_{do(naloxone)}(B)` recovers the latent
endogenous opioid mediator `M_op(B)` exactly. -/
theorem opioid_contrast_recovers_M_op (scm : TwoPathwaySCM) (B : BeliefConditioningInput) :
    scm.relief B - (doBlockOpioid scm).relief B = scm.M_op B := by
  dsimp only [TwoPathwaySCM.relief, doBlockOpioid]
  ring

/-- Pearl's structural blockade operator `doBlockOpioid` is idempotent. -/
theorem doBlockOpioid_idempotent (scm : TwoPathwaySCM) :
    doBlockOpioid (doBlockOpioid scm) = doBlockOpioid scm :=
  rfl

/-- Canonical Amanzio-Benedetti two-pathway SCM with relief amplitude `r`:
endogenous opioid expectation delivers `M_op = r, M_nonop = 0`, whereas
non-opioid pharmacological conditioning delivers `M_op = 0, M_nonop = r`,
independently of external referent truth `B.trueReferent`. -/
def amanzioBenedettiSCM (r : ℚ) : TwoPathwaySCM where
  M_op := fun B =>
    match B.pathwayTag with
    | .opioidExpectation => r
    | .nonOpioidConditioning => 0
  M_nonop := fun B =>
    match B.pathwayTag with
    | .opioidExpectation => 0
    | .nonOpioidConditioning => r

/-- Active interventional pathway classifier reading post-blockade relief
`Y_{do(naloxone)}(B)`. -/
def interventionalPathwayClassifier (scm : TwoPathwaySCM) (B : BeliefConditioningInput) :
    AnalgesiaPathway :=
  if (doBlockOpioid scm).relief B = 0 then .opioidExpectation else .nonOpioidConditioning

/-- General underdetermination boundary: in any `TwoPathwaySCM` whose mediators
depend only on physiological pathway state and not directly on external
`trueReferent`, no classifier reading observational relief, post-intervention
relief, or even the full latent mediator vector `(M_op, M_nonop)` can determine
`B.trueReferent`. -/
theorem referent_blind_scm_cannot_identify_trueReferent
    (scm : TwoPathwaySCM)
    (hOp : ∀ tag, scm.M_op ⟨tag, true⟩ = scm.M_op ⟨tag, false⟩)
    (hNonop : ∀ tag, scm.M_nonop ⟨tag, true⟩ = scm.M_nonop ⟨tag, false⟩) :
    (¬ ∃ h : ℚ × ℚ → Bool,
      ∀ B : BeliefConditioningInput, h (scm.relief B, (doBlockOpioid scm).relief B) = B.trueReferent) ∧
    (¬ ∃ hM : ℚ × ℚ → Bool,
      ∀ B : BeliefConditioningInput, hM (scm.M_op B, scm.M_nonop B) = B.trueReferent) := by
  let B_t : BeliefConditioningInput := ⟨.opioidExpectation, true⟩
  let B_f : BeliefConditioningInput := ⟨.opioidExpectation, false⟩
  have hM_eq : (scm.M_op B_t, scm.M_nonop B_t) = (scm.M_op B_f, scm.M_nonop B_f) :=
    Prod.ext (hOp .opioidExpectation) (hNonop .opioidExpectation)
  have hY_eq : scm.relief B_t = scm.relief B_f := by
    unfold TwoPathwaySCM.relief
    dsimp only [B_t, B_f]
    rw [hOp .opioidExpectation, hNonop .opioidExpectation]
  have hDo_eq : (doBlockOpioid scm).relief B_t = (doBlockOpioid scm).relief B_f := by
    rw [doBlockOpioid_relief, doBlockOpioid_relief]
    dsimp only [B_t, B_f]
    exact hNonop .opioidExpectation
  exact ⟨
    DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := fun B => (scm.relief B, (doBlockOpioid scm).relief B))
      (target := BeliefConditioningInput.trueReferent) (x := B_t) (y := B_f)
      (Prod.ext hY_eq hDo_eq) (fun h => by cases h),
    DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := fun B => (scm.M_op B, scm.M_nonop B))
      (target := BeliefConditioningInput.trueReferent) (x := B_t) (y := B_f)
      hM_eq (fun h => by cases h)⟩

/-- **Theorem 2a (Observational Equivalence of Distinct Mechanisms and Opposite Truth Values).**
For any positive relief amplitude `r > 0` in `scm := amanzioBenedettiSCM r`:
1. There exist inputs `B₁, B₂` with opposite causal pathways
   (`B₁.pathwayTag = .opioidExpectation`, `B₂.pathwayTag = .nonOpioidConditioning`)
   AND opposite referent truth (`B₁.trueReferent = true`, `B₂.trueReferent = false`)
   yielding identically equal strictly positive observational relief
   `Y(B₁) = Y(B₂) = r > 0`.
2. Consequently, no observational classifier `f : ℚ → AnalgesiaPathway` can
   identify causal mechanism from relief alone, and no observational classifier
   `g : ℚ → Bool` can identify external referent truth from relief alone. -/
theorem equal_relief_underdetermines_mechanism_and_referent_truth
    {r : ℚ} (hr : 0 < r) :
    let scm := amanzioBenedettiSCM r
    (∃ B₁ B₂ : BeliefConditioningInput,
      B₁.pathwayTag = .opioidExpectation ∧
      B₂.pathwayTag = .nonOpioidConditioning ∧
      B₁.pathwayTag ≠ B₂.pathwayTag ∧
      B₁.trueReferent = true ∧
      B₂.trueReferent = false ∧
      scm.relief B₁ = r ∧
      scm.relief B₂ = r ∧
      scm.relief B₁ = scm.relief B₂ ∧
      0 < scm.relief B₁) ∧
    (¬ ∃ f : ℚ → AnalgesiaPathway, ∀ B : BeliefConditioningInput, f (scm.relief B) = B.pathwayTag) ∧
    (¬ ∃ g : ℚ → Bool, ∀ B : BeliefConditioningInput, g (scm.relief B) = B.trueReferent) := by
  dsimp only
  let scm := amanzioBenedettiSCM r
  let B₁ : BeliefConditioningInput := ⟨.opioidExpectation, true⟩
  let B₂ : BeliefConditioningInput := ⟨.nonOpioidConditioning, false⟩
  have hY1 : scm.relief B₁ = r := by
    dsimp only [scm, B₁, TwoPathwaySCM.relief, amanzioBenedettiSCM]
    ring
  have hY2 : scm.relief B₂ = r := by
    dsimp only [scm, B₂, TwoPathwaySCM.relief, amanzioBenedettiSCM]
    ring
  have hYeq : scm.relief B₁ = scm.relief B₂ := hY1.trans hY2.symm
  have hY1_pos : 0 < scm.relief B₁ := by
    rw [hY1]
    exact hr
  exact ⟨⟨B₁, B₂, rfl, rfl, (fun h => by cases h), rfl, rfl, hY1, hY2, hYeq, hY1_pos⟩,
    DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := scm.relief) (target := BeliefConditioningInput.pathwayTag) (x := B₁) (y := B₂)
      hYeq (fun h => by cases h),
    DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := scm.relief) (target := BeliefConditioningInput.trueReferent) (x := B₁) (y := B₂)
      hYeq (fun h => by cases h)⟩

/-- **Theorem 2b (Active Antagonist Intervention Strictly Separates Pathways While Leaving Referent Truth Underdetermined).**
For any positive relief amplitude `r > 0` in `scm := amanzioBenedettiSCM r`:
1. On the observationally identical pair `B₁ = ⟨.opioidExpectation, true⟩` and
   `B₂ = ⟨.nonOpioidConditioning, false⟩` (`Y(B₁) = Y(B₂) = r > 0`), applying
   `doBlockOpioid` (`do(naloxone)`) collapses opioid-pathway relief completely
   (`Y_do(B₁) = 0`) while leaving non-opioid relief fully intact (`Y_do(B₂) = r > 0`).
2. Active intervention strictly dominates passive observation for mechanism
   identification: `interventionalPathwayClassifier scm` identifies `B.pathwayTag`
   with exact accuracy for every input `B`, whereas no observational classifier
   reading `Y(B)` alone can do so.
3. Even after complete mechanism identification (observing both `(Y, Y_do)` and
   the full latent mediator pair `(M_op, M_nonop)`), external referent truth
   `B.trueReferent` remains strictly underdetermined. -/
theorem antagonist_intervention_separates_observationally_identical_relief
    {r : ℚ} (hr : 0 < r) :
    let scm := amanzioBenedettiSCM r
    let B₁ : BeliefConditioningInput := ⟨.opioidExpectation, true⟩
    let B₂ : BeliefConditioningInput := ⟨.nonOpioidConditioning, false⟩
    scm.relief B₁ = scm.relief B₂ ∧
    0 < scm.relief B₁ ∧
    (doBlockOpioid scm).relief B₁ = 0 ∧
    (doBlockOpioid scm).relief B₂ = r ∧
    0 < (doBlockOpioid scm).relief B₂ ∧
    (doBlockOpioid scm).relief B₁ < (doBlockOpioid scm).relief B₂ ∧
    (∀ B : BeliefConditioningInput, interventionalPathwayClassifier scm B = B.pathwayTag) ∧
    (¬ ∃ f : ℚ → AnalgesiaPathway, ∀ B : BeliefConditioningInput, f (scm.relief B) = B.pathwayTag) ∧
    (¬ ∃ h : ℚ × ℚ → Bool,
      ∀ B : BeliefConditioningInput, h (scm.relief B, (doBlockOpioid scm).relief B) = B.trueReferent) ∧
    (¬ ∃ hM : ℚ × ℚ → Bool,
      ∀ B : BeliefConditioningInput, hM (scm.M_op B, scm.M_nonop B) = B.trueReferent) := by
  dsimp only
  let scm := amanzioBenedettiSCM r
  let B₁ : BeliefConditioningInput := ⟨.opioidExpectation, true⟩
  let B₂ : BeliefConditioningInput := ⟨.nonOpioidConditioning, false⟩
  have hY1 : scm.relief B₁ = r := by
    dsimp only [scm, B₁, TwoPathwaySCM.relief, amanzioBenedettiSCM]
    ring
  have hY2 : scm.relief B₂ = r := by
    dsimp only [scm, B₂, TwoPathwaySCM.relief, amanzioBenedettiSCM]
    ring
  have hDo1 : (doBlockOpioid scm).relief B₁ = 0 := by
    rw [doBlockOpioid_relief]
    rfl
  have hDo2 : (doBlockOpioid scm).relief B₂ = r := by
    rw [doBlockOpioid_relief]
    rfl
  have hClass : ∀ B : BeliefConditioningInput, interventionalPathwayClassifier scm B = B.pathwayTag := by
    intro ⟨tag, _⟩
    cases tag with
    | opioidExpectation =>
      dsimp only [interventionalPathwayClassifier, doBlockOpioid, TwoPathwaySCM.relief,
        scm, amanzioBenedettiSCM]
      exact ite_eq_left (by ring : (0 : ℚ) + 0 = 0)
    | nonOpioidConditioning =>
      dsimp only [interventionalPathwayClassifier, doBlockOpioid, TwoPathwaySCM.relief,
        scm, amanzioBenedettiSCM]
      exact ite_eq_right (fun h : (0 : ℚ) + r = 0 => by linarith)
  have hObsNo := (equal_relief_underdetermines_mechanism_and_referent_truth hr).2.1
  have hRefBlind := referent_blind_scm_cannot_identify_trueReferent scm
    (fun tag => by cases tag <;> rfl)
    (fun tag => by cases tag <;> rfl)
  have hY1_pos : 0 < scm.relief B₁ := by
    rw [hY1]
    exact hr
  have hDo2_pos : 0 < (doBlockOpioid scm).relief B₂ := by
    rw [hDo2]
    exact hr
  have hDo_lt : (doBlockOpioid scm).relief B₁ < (doBlockOpioid scm).relief B₂ := by
    rw [hDo1, hDo2]
    exact hr
  refine ⟨hY1.trans hY2.symm, hY1_pos, hDo1, hDo2, hDo2_pos, hDo_lt,
    hClass, hObsNo, hRefBlind.1, hRefBlind.2⟩

end PharmacologicalInterventionDissociation

/-! ## Section 3: Monocausal Retribution-Inversion and Asymmetric Mystery-Shield Engine -/

section MonocausalMysteryShieldEngine

/-- True latent moral status of a sufferer used to audit discriminative variation. -/
inductive SuffererStatus where
  | innocentCalamity
  | guilty
  deriving DecidableEq, Repr

/-- Calibrated joint probability `P(G, S, ¬E_1..k) = p_G * r ^ k` of observable
guilt, suffering, and `k` independent exculpatory public audit passes with
per-audit detection-miss rate `r`. -/
def calibratedGuiltyJoint (p_G r : ℚ) (k : ℕ) : ℚ :=
  p_G * r ^ k

/-- Calibrated joint probability `P(¬G, S, ¬E_1..k) = (1 - p_G) * p_C` of
innocence, external calamity/injustice `C` causing suffering `S`, and `k`
exculpatory audit passes (`P(¬E_i | ¬G) = 1`). -/
def calibratedInnocentJoint (p_G p_C : ℚ) : ℚ :=
  (1 - p_G) * p_C

/-- Calibrated multi-cause Bayesian posterior `P(G | S, ¬E_1..k)` after
suffering `S` and `k` independent exculpatory public audits. -/
def calibratedPosterior (p_G p_C r : ℚ) (k : ℕ) : ℚ :=
  calibratedGuiltyJoint p_G r k /
    (calibratedGuiltyJoint p_G r k + calibratedInnocentJoint p_G p_C)

/-- Calibrated multi-cause Bayesian posterior `P(G | S, E_1)` upon observing a
public guilt detection (`P(E_1 | G) = 1 - r`, `P(E_1 | ¬G) = 0`). -/
def calibratedDetectionPosterior (p_G r : ℚ) : ℚ :=
  (p_G * (1 - r)) / (p_G * (1 - r) + 0)

/-- Rigid monocausal mystery-shield posterior `P_rigid(G_hidden | S, ¬E_1..k)`:
sets external calamity probability `P_rigid(C) = 0` and assigns
`P(¬E_i | G_hidden) = 1` for every observable exculpatory audit `E_i`,
independently of the sufferer's true status. -/
def mysteryShieldPosterior (p_hid : ℚ) (k : ℕ) (_status : SuffererStatus) : ℚ :=
  (p_hid * (1 : ℚ) ^ k) / (p_hid * (1 : ℚ) ^ k + (1 - p_hid) * 0)

/-- Two-tier rigid monocausal total-guilt posterior
`P_rigid(G_pub ∨ G_hidden | S, ¬E_1..k)` when both public guilt `G_pub` and
unfalsifiable hidden guilt `G_hidden` are entertained while `P_rigid(C) = 0`. -/
def rigidTotalGuiltPosterior (p_pub p_hid r : ℚ) (k : ℕ) : ℚ :=
  (p_pub * r ^ k + p_hid * (1 : ℚ) ^ k) /
    (p_pub * r ^ k + p_hid * (1 : ℚ) ^ k + (1 - p_pub - p_hid) * 0)

/-- Two-tier rigid monocausal hidden-guilt posterior
`P_rigid(G_hidden | S, ¬E_1..k)` under `P_rigid(C) = 0`: tracks how
exculpatory public audits migrate probability mass from falsifiable `G_pub` into
fabricated hidden guilt `G_hidden`. -/
def rigidHiddenGuiltPosterior (p_pub p_hid r : ℚ) (k : ℕ) : ℚ :=
  (p_hid * (1 : ℚ) ^ k) /
    (p_pub * r ^ k + p_hid * (1 : ℚ) ^ k + (1 - p_pub - p_hid) * 0)

/-- Two-tier rigid monocausal total-guilt posterior upon `k` exculpatory passes
and `m` public guilt detections (`m ≥ 1`, where `P(E_i | G_pub) = 1 - r`,
`P(E_i | G_hidden) = 0` eliminates the `G_hidden` branch, and `P_rigid(C) = 0`;
the rational formula also evaluates to `1` at `m = 0`). -/
def rigidDetectionTotalPosterior (p_pub r : ℚ) (k m : ℕ) : ℚ :=
  (p_pub * r ^ k * (1 - r) ^ m) / (p_pub * r ^ k * (1 - r) ^ m + 0)

/-- Exact boundary check for a perfectly sensitive public audit (`r = 0`): a
single exculpatory audit drives the calibrated posterior to `0` immediately. -/
theorem calibratedPosterior_perfect_audit_zero
    {p_G p_C : ℚ} {k : ℕ} (hk : 1 ≤ k) :
    calibratedPosterior p_G p_C 0 k = 0 := by
  unfold calibratedPosterior calibratedGuiltyJoint
  have hpow : (0 : ℚ) ^ k = 0 := zero_pow (by omega : k ≠ 0)
  rw [hpow, mul_zero, zero_div]

/-- **Theorem 3a (Calibrated Multi-Cause Bayesian Exculpatory Convergence).**
For any interior guilt prior `0 < p_G < 1`, positive external calamity prior
`0 < p_C`, and imperfect public audit detection-miss rate `0 < r < 1`:
1. At every audit count `k`, `0 < P(G | S, ¬E_1..k) < 1`.
2. Every additional exculpatory audit strictly lowers the guilt posterior:
   `P(G | S, ¬E_1..(k+1)) < P(G | S, ¬E_1..k)`.
3. For every tolerance `ε > 0`, there exists `K : ℕ` such that for all `k ≥ K`,
   `P(G | S, ¬E_1..k) < ε` (guilt posterior vanishes asymptotically).
4. Discriminative separation between a detected guilty sufferer and an innocent
   sufferer passing `k` exculpatory audits rises strictly above `1 - ε` for all
   sufficiently large `k`. -/
theorem calibrated_multi_cause_posterior_vanishes_under_exculpation
    {p_G p_C r : ℚ}
    (hpG0 : 0 < p_G) (hpG1 : p_G < 1)
    (hpC0 : 0 < p_C)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ k : ℕ, 0 < calibratedPosterior p_G p_C r k ∧ calibratedPosterior p_G p_C r k < 1) ∧
    (∀ k : ℕ, calibratedPosterior p_G p_C r (k + 1) < calibratedPosterior p_G p_C r k) ∧
    (∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → calibratedPosterior p_G p_C r k < ε) ∧
    (∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      1 - ε < calibratedDetectionPosterior p_G r - calibratedPosterior p_G p_C r k) := by
  have hB : 0 < (1 - p_G) * p_C := mul_pos (sub_pos.mpr hpG1) hpC0
  have hbounds :
      ∀ k : ℕ, 0 < calibratedPosterior p_G p_C r k ∧ calibratedPosterior p_G p_C r k < 1 := by
    intro k
    have hnum : 0 < p_G * r ^ k := mul_pos hpG0 (pow_pos hr0 k)
    have hden : 0 < p_G * r ^ k + (1 - p_G) * p_C := add_pos hnum hB
    unfold calibratedPosterior calibratedGuiltyJoint calibratedInnocentJoint
    refine ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩
  have hstrict :
      ∀ k : ℕ, calibratedPosterior p_G p_C r (k + 1) < calibratedPosterior p_G p_C r k := by
    intro k
    have hden1 : 0 < p_G * r ^ (k + 1) + (1 - p_G) * p_C :=
      add_pos (mul_pos hpG0 (pow_pos hr0 (k + 1))) hB
    have hden0 : 0 < p_G * r ^ k + (1 - p_G) * p_C :=
      add_pos (mul_pos hpG0 (pow_pos hr0 k)) hB
    unfold calibratedPosterior calibratedGuiltyJoint calibratedInnocentJoint
    rw [div_lt_div_iff₀ hden1 hden0]
    have hdiff :
        p_G * r ^ k * (p_G * r ^ (k + 1) + (1 - p_G) * p_C) -
          p_G * r ^ (k + 1) * (p_G * r ^ k + (1 - p_G) * p_C) =
          p_G * ((1 - p_G) * p_C) * r ^ k * (1 - r) := by
      rw [pow_succ r k]
      ring
    have hpos : 0 < p_G * ((1 - p_G) * p_C) * r ^ k * (1 - r) :=
      mul_pos (mul_pos (mul_pos hpG0 hB) (pow_pos hr0 k)) (sub_pos.mpr hr1)
    linarith
  have hvanish :
      ∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → calibratedPosterior p_G p_C r k < ε := by
    intro ε hε
    let M : ℚ := p_G / ((1 - p_G) * p_C)
    have hM : 0 < M := div_pos hpG0 hB
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hM) hr1
    refine ⟨K, fun k hk => ?_⟩
    have hpow_le : r ^ k ≤ r ^ K := pow_le_pow_of_le_one hr0.le hr1.le hk
    have hpow_lt : r ^ k < ε / M := lt_of_le_of_lt hpow_le hK
    have hmul_lt : r ^ k * M < ε := (lt_div_iff₀ hM).mp hpow_lt
    have hnum : 0 < p_G * r ^ k := mul_pos hpG0 (pow_pos hr0 k)
    have hden : 0 < p_G * r ^ k + (1 - p_G) * p_C := add_pos hnum hB
    have hle :
        calibratedPosterior p_G p_C r k ≤ (p_G * r ^ k) / ((1 - p_G) * p_C) := by
      unfold calibratedPosterior calibratedGuiltyJoint calibratedInnocentJoint
      rw [div_le_div_iff₀ hden hB]
      have hdiff :
          p_G * r ^ k * (p_G * r ^ k + (1 - p_G) * p_C) -
            p_G * r ^ k * ((1 - p_G) * p_C) =
            (p_G * r ^ k) * (p_G * r ^ k) := by
        ring
      have hnn : 0 ≤ (p_G * r ^ k) * (p_G * r ^ k) := mul_nonneg hnum.le hnum.le
      linarith
    have heqM : (p_G * r ^ k) / ((1 - p_G) * p_C) = r ^ k * M := by
      dsimp only [M]
      rw [mul_comm p_G (r ^ k), mul_div_assoc]
    rw [heqM] at hle
    exact lt_of_le_of_lt hle hmul_lt
  refine ⟨hbounds, hstrict, hvanish, ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := hvanish ε hε
  have hdet : calibratedDetectionPosterior p_G r = 1 := by
    unfold calibratedDetectionPosterior
    rw [add_zero, div_self (mul_pos hpG0 (sub_pos.mpr hr1)).ne']
  refine ⟨K, fun k hk => ?_⟩
  have hlt := hK k hk
  rw [hdet]
  linarith

/-- **Theorem 3b (Asymmetric Mystery-Shield Permanent Lock-In and Premise-Fabrication Engine).**
Under a rigid monocausal prior (`P_rigid(C) = 0`) coupled with an unfalsifiable
hidden-guilt shield `G_hidden` (`p_hid > 0`, `P(¬E_i | G_hidden) = 1` for every
observable audit `E_i`):
1. For EVERY `k : ℕ` and BOTH innocent and guilty latent sufferer statuses,
   the exculpatory-audit posterior `mysteryShieldPosterior p_hid k status = 1`
   identically.
2. The posterior is strictly invariant across all audit counts `k₁, k₂ : ℕ`.
3. Discriminative variation across latent sufferer statuses after `k` exculpatory
   audits is identically `0` at every audit count `k : ℕ`.
4. Even when the rigid reasoner also assigns positive prior `p_pub > 0` to
   falsifiable public guilt `G_pub` (with audit miss rate `0 < r < 1`):
   - total guilt `P_rigid(G_pub ∨ G_hidden | S, ¬E_1..k) = 1` remains locked at
     `1` for every `k : ℕ` (and equals `1` on every positive detection record
     `m ≥ 1`, with the rational formula remaining `1` for all `m : ℕ`, yielding
     zero discriminative variation `0` between detected and exculpated records),
   - every exculpatory audit **strictly increases** posterior belief in fabricated
     hidden guilt (`rigidHiddenGuiltPosterior k < rigidHiddenGuiltPosterior (k + 1)`), and
   - posterior belief in hidden guilt converges to `1` (`1 - ε < rigidHiddenGuiltPosterior k`
     for all sufficiently large `k`). -/
theorem monocausal_mystery_shield_locks_posterior_at_one_forever
    {p_hid : ℚ} (hp_hid : 0 < p_hid) :
    (∀ (k : ℕ) (s : SuffererStatus), mysteryShieldPosterior p_hid k s = 1) ∧
    (∀ (k₁ k₂ : ℕ) (s : SuffererStatus),
      mysteryShieldPosterior p_hid k₁ s = mysteryShieldPosterior p_hid k₂ s) ∧
    (∀ k : ℕ,
      |mysteryShieldPosterior p_hid k .guilty -
        mysteryShieldPosterior p_hid k .innocentCalamity| = 0) ∧
    (∀ {p_pub r : ℚ}, 0 < p_pub → 0 < r → r < 1 →
      (∀ k : ℕ, rigidTotalGuiltPosterior p_pub p_hid r k = 1) ∧
      (∀ (k m : ℕ),
        |rigidDetectionTotalPosterior p_pub r k m -
          rigidTotalGuiltPosterior p_pub p_hid r k| = 0) ∧
      (∀ k : ℕ,
        rigidHiddenGuiltPosterior p_pub p_hid r k <
          rigidHiddenGuiltPosterior p_pub p_hid r (k + 1)) ∧
      (∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        1 - ε < rigidHiddenGuiltPosterior p_pub p_hid r k)) := by
  have hlock : ∀ (k : ℕ) (s : SuffererStatus), mysteryShieldPosterior p_hid k s = 1 := by
    intro k _s
    unfold mysteryShieldPosterior
    simp only [one_pow, mul_one, mul_zero, add_zero]
    exact div_self hp_hid.ne'
  refine ⟨hlock, ?_, ?_, ?_⟩
  · intro k₁ k₂ s
    rw [hlock k₁ s, hlock k₂ s]
  · intro k
    rw [hlock k .guilty, hlock k .innocentCalamity, sub_self, abs_zero]
  · intro p_pub r hp_pub hr0 hr1
    have htot : ∀ k : ℕ, rigidTotalGuiltPosterior p_pub p_hid r k = 1 := by
      intro k
      unfold rigidTotalGuiltPosterior
      have hden : 0 < p_pub * r ^ k + p_hid := add_pos (mul_pos hp_pub (pow_pos hr0 k)) hp_hid
      simp only [one_pow, mul_one, mul_zero, add_zero]
      exact div_self hden.ne'
    have hzero_var : ∀ (k m : ℕ),
        |rigidDetectionTotalPosterior p_pub r k m -
          rigidTotalGuiltPosterior p_pub p_hid r k| = 0 := by
      intro k m
      have hdet : rigidDetectionTotalPosterior p_pub r k m = 1 := by
        unfold rigidDetectionTotalPosterior
        have hpos : 0 < p_pub * r ^ k * (1 - r) ^ m :=
          mul_pos (mul_pos hp_pub (pow_pos hr0 k)) (pow_pos (sub_pos.mpr hr1) m)
        rw [add_zero, div_self hpos.ne']
      rw [hdet, htot k, sub_self, abs_zero]
    have hhid_inc : ∀ k : ℕ,
        rigidHiddenGuiltPosterior p_pub p_hid r k <
          rigidHiddenGuiltPosterior p_pub p_hid r (k + 1) := by
      intro k
      unfold rigidHiddenGuiltPosterior
      simp only [one_pow, mul_one, mul_zero, add_zero]
      have hden1 : 0 < p_pub * r ^ (k + 1) + p_hid :=
        add_pos (mul_pos hp_pub (pow_pos hr0 (k + 1))) hp_hid
      have hpow_lt : r ^ (k + 1) < r ^ k := by
        rw [pow_succ r k]
        have hmul : r ^ k * r < r ^ k * 1 := mul_lt_mul_of_pos_left hr1 (pow_pos hr0 k)
        simpa only [mul_one] using hmul
      have hden_lt : p_pub * r ^ (k + 1) + p_hid < p_pub * r ^ k + p_hid := by
        have hm := mul_lt_mul_of_pos_left hpow_lt hp_pub
        linarith
      exact div_lt_div_of_pos_left hp_hid hden1 hden_lt
    have hhid_conv : ∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        1 - ε < rigidHiddenGuiltPosterior p_pub p_hid r k := by
      intro ε hε
      let M : ℚ := p_pub / p_hid
      have hM : 0 < M := div_pos hp_pub hp_hid
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hM) hr1
      refine ⟨K, fun k hk => ?_⟩
      have hpow_le : r ^ k ≤ r ^ K := pow_le_pow_of_le_one hr0.le hr1.le hk
      have hpow_lt : r ^ k < ε / M := lt_of_le_of_lt hpow_le hK
      have hmul_lt : r ^ k * M < ε := (lt_div_iff₀ hM).mp hpow_lt
      have hnum : 0 < p_pub * r ^ k := mul_pos hp_pub (pow_pos hr0 k)
      have hden : 0 < p_pub * r ^ k + p_hid := add_pos hnum hp_hid
      have hgap_eq :
          1 - rigidHiddenGuiltPosterior p_pub p_hid r k =
            (p_pub * r ^ k) / (p_pub * r ^ k + p_hid) := by
        unfold rigidHiddenGuiltPosterior
        simp only [one_pow, mul_one, mul_zero, add_zero]
        symm
        rw [div_eq_iff hden.ne', sub_mul, one_mul, div_mul_cancel₀ p_hid hden.ne']
        ring
      have hgap_le : (p_pub * r ^ k) / (p_pub * r ^ k + p_hid) ≤ r ^ k * M := by
        have heqM : (p_pub * r ^ k) / p_hid = r ^ k * M := by
          dsimp only [M]
          rw [mul_comm p_pub (r ^ k), mul_div_assoc]
        rw [← heqM, div_le_div_iff₀ hden hp_hid]
        have hdiff :
            p_pub * r ^ k * (p_pub * r ^ k + p_hid) - p_pub * r ^ k * p_hid =
              (p_pub * r ^ k) * (p_pub * r ^ k) := by
          ring
        have hnn : 0 ≤ (p_pub * r ^ k) * (p_pub * r ^ k) := mul_nonneg hnum.le hnum.le
        linarith
      have hgap_lt : 1 - rigidHiddenGuiltPosterior p_pub p_hid r k < ε := by
        rw [hgap_eq]
        exact lt_of_le_of_lt hgap_le hmul_lt
      linarith
    exact ⟨htot, hzero_var, hhid_inc, hhid_conv⟩

end MonocausalMysteryShieldEngine

/-! ## Section 4: Schopenhauer-Fox Negative-Pleasure Absorption vs. Veridical Relational Goods -/

section ExperientialTwinSeparation

/-- Two world states `ω₁, ω₂` are experiential twins under experiential readout
`Exp : Ω → E` when they produce identical subjective experience. -/
def ExperientialTwins {Ω E : Type*} (Exp : Ω → E) (ω₁ ω₂ : Ω) : Prop :=
  Exp ω₁ = Exp ω₂

/-- A valuation functional `V : Ω → ℚ` is purely experiential with respect to
`Exp : Ω → E` if it factors through `Exp`. -/
def PurelyExperiential {Ω E : Type*} (Exp : Ω → E) (V : Ω → ℚ) : Prop :=
  ∃ f : E → ℚ, ∀ ω : Ω, V ω = f (Exp ω)

/-- Schopenhauer-Fox non-positive hedonic ceiling: every subjective experiential
state has valuation bounded above by `0`. -/
def NonPositiveHedonicCeiling {E : Type*} (f : E → ℚ) : Prop :=
  ∀ e : E, f e ≤ 0

/-- Want-relief negative-pleasure hedonic readout `-(deficit e)` for a
nonnegative desire-lack deficit `deficit e ≥ 0`. -/
def wantReliefHedonic {E : Type*} (deficit : E → ℚ) (e : E) : ℚ :=
  -(deficit e)

/-- Distraction-absorption hedonic readout `-((1 - absorption e) * backgroundPain e)`
for nonnegative background pain and absorption fraction in `[0, 1]`. -/
def absorptionHedonic {E : Type*} (backgroundPain absorption : E → ℚ) (e : E) : ℚ :=
  -((1 - absorption e) * backgroundPain e)

/-- Enriched relational valuation combining experiential readout `f (Exp ω)`
with an objective veridical relational good `G_veridical ω`. -/
def enrichedRelationalValuation {Ω E : Type*} (Exp : Ω → E) (f : E → ℚ)
    (G_veridical : Ω → ℚ) (ω : Ω) : ℚ :=
  f (Exp ω) + G_veridical ω

/-- Objective grounding requirement for a veridical relational good:
`G_veridical` is nonnegative everywhere and can be strictly positive only when
both objective veridical correspondence and genuine mutual agency obtain. -/
def IsVeridicalRelationalGood {Ω : Type*}
    (veridicalCorrespondence mutualAgency : Ω → Prop)
    (G_veridical : Ω → ℚ) : Prop :=
  (∀ ω : Ω, 0 ≤ G_veridical ω) ∧
  (∀ ω : Ω, 0 < G_veridical ω → veridicalCorrespondence ω ∧ mutualAgency ω)

/-- Want-relief satisfaction obeys the non-positive hedonic ceiling identically. -/
theorem wantReliefHedonic_nonPositiveCeiling {E : Type*} {deficit : E → ℚ}
    (hdef : ∀ e : E, 0 ≤ deficit e) :
    NonPositiveHedonicCeiling (wantReliefHedonic deficit) := by
  intro e
  unfold wantReliefHedonic
  exact neg_nonpos.mpr (hdef e)

/-- Distraction absorption obeys the non-positive hedonic ceiling identically,
attaining at most `0` even under complete absorption (`absorption e = 1`). -/
theorem absorptionHedonic_nonPositiveCeiling {E : Type*}
    {backgroundPain absorption : E → ℚ}
    (hpain : ∀ e : E, 0 ≤ backgroundPain e)
    (habs : ∀ e : E, absorption e ≤ 1) :
    NonPositiveHedonicCeiling (absorptionHedonic backgroundPain absorption) := by
  intro e
  unfold absorptionHedonic
  have hnn : 0 ≤ (1 - absorption e) * backgroundPain e :=
    mul_nonneg (sub_nonneg.mpr (habs e)) (hpain e)
  exact neg_nonpos.mpr hnn

/-- **Theorem 4a (Experiential-Twin Blindness Under Every Purely Experiential Valuation).**
For ANY world space `Ω`, experiential readout `Exp : Ω → E`, and any two
experiential twins `ω_true, ω_fake` (`Exp ω_true = Exp ω_fake`):
1. Every composed readout `f ∘ Exp` assigns identically equal value to `ω_true`
   and `ω_fake`.
2. Every purely experiential functional `V` (`PurelyExperiential Exp V`) equates
   `V ω_true = V ω_fake`, and no decision predicate `P : ℚ → Prop` on `V` can
   distinguish `ω_true` from `ω_fake`.
3. Under any Schopenhauer-Fox non-positive hedonic ceiling (`∀ e, f e ≤ 0`,
   covering both want-relief and distraction absorption), both twins remain
   identically equated and bounded above by `0`. -/
theorem every_experiential_functional_equates_veridical_and_deceptive_twins
    {Ω E : Type*} (Exp : Ω → E) (ω_true ω_fake : Ω)
    (htwins : ExperientialTwins Exp ω_true ω_fake) :
    (∀ f : E → ℚ, (f ∘ Exp) ω_true = (f ∘ Exp) ω_fake) ∧
    (∀ V : Ω → ℚ, PurelyExperiential Exp V → V ω_true = V ω_fake) ∧
    (∀ (V : Ω → ℚ) (P : ℚ → Prop), PurelyExperiential Exp V →
      (P (V ω_true) ↔ P (V ω_fake))) ∧
    (∀ f : E → ℚ, NonPositiveHedonicCeiling f →
      (f ∘ Exp) ω_true = (f ∘ Exp) ω_fake ∧
      (f ∘ Exp) ω_true ≤ 0 ∧
      (f ∘ Exp) ω_fake ≤ 0) := by
  unfold ExperientialTwins at htwins
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    simp only [Function.comp_apply, htwins]
  · rintro V ⟨f, hf⟩
    exact (DDF.Foundations.ModalAndOntology.factors_through_fun_iff Exp V).mp
      ⟨f, fun ω => (hf ω).symm⟩ ω_true ω_fake htwins
  · rintro V P ⟨f, hf⟩
    exact (DDF.Foundations.ModalAndOntology.factors_through_pred_iff Exp (fun ω => P (V ω))).mp
      ⟨fun e => P (f e), fun ω => by rw [hf ω]⟩ ω_true ω_fake htwins
  · intro f hceil
    refine ⟨?_, hceil (Exp ω_true), hceil (Exp ω_fake)⟩
    simp only [Function.comp_apply, htwins]

/-- **Theorem 4b (Veridical Relational Good Separates Experiential Twins and Exceeds Zero).**
Given `Exp : Ω → E`, any hedonic baseline `f : E → ℚ` obeying the non-positive
ceiling (`∀ e, f e ≤ 0`), an objective relational good `G_veridical : Ω → ℚ`,
and experiential twins `ω_true, ω_fake` (`Exp ω_true = Exp ω_fake`):
whenever `|f (Exp ω_true)| < G_veridical ω_true` and `G_veridical ω_fake = 0`,
the enriched relational valuation `V_rel ω = f (Exp ω) + G_veridical ω`:
1. Keeps the deceptive twin non-positive (`V_rel ω_fake ≤ 0`),
2. Strictly exceeds `0` on the veridical twin (`0 < V_rel ω_true`),
3. Strictly separates the experiential twins (`V_rel ω_fake < V_rel ω_true`) by
   exact margin `G_veridical ω_true`,
4. Cannot be represented by any purely experiential functional (`¬ PurelyExperiential Exp V_rel`), and
5. Simultaneously refutes the universal non-positive hedonic ceiling (`¬ ∀ ω, V_rel ω ≤ 0`). -/
theorem veridical_relational_good_separates_twins_and_exceeds_zero
    {Ω E : Type*} (Exp : Ω → E) (f : E → ℚ) (G_veridical : Ω → ℚ)
    (hceil : NonPositiveHedonicCeiling f)
    (ω_true ω_fake : Ω)
    (htwins : ExperientialTwins Exp ω_true ω_fake)
    (hpos : |f (Exp ω_true)| < G_veridical ω_true)
    (hfake : G_veridical ω_fake = 0) :
    let V_rel := enrichedRelationalValuation Exp f G_veridical
    V_rel ω_fake ≤ 0 ∧
    0 < V_rel ω_true ∧
    V_rel ω_fake < V_rel ω_true ∧
    V_rel ω_true - V_rel ω_fake = G_veridical ω_true ∧
    ¬ PurelyExperiential Exp V_rel ∧
    ¬ (∀ ω : Ω, V_rel ω ≤ 0) := by
  unfold ExperientialTwins at htwins
  dsimp only
  have hf_le : f (Exp ω_true) ≤ 0 := hceil (Exp ω_true)
  have habs : |f (Exp ω_true)| = -f (Exp ω_true) := abs_of_nonpos hf_le
  have htrue_pos : 0 < enrichedRelationalValuation Exp f G_veridical ω_true := by
    unfold enrichedRelationalValuation
    linarith
  have hfake_le : enrichedRelationalValuation Exp f G_veridical ω_fake ≤ 0 := by
    unfold enrichedRelationalValuation
    rw [hfake, add_zero]
    exact hceil (Exp ω_fake)
  have hsep :
      enrichedRelationalValuation Exp f G_veridical ω_fake <
        enrichedRelationalValuation Exp f G_veridical ω_true :=
    lt_of_le_of_lt hfake_le htrue_pos
  have hgap :
      enrichedRelationalValuation Exp f G_veridical ω_true -
        enrichedRelationalValuation Exp f G_veridical ω_fake =
        G_veridical ω_true := by
    unfold enrichedRelationalValuation
    rw [htwins, hfake]
    ring
  refine ⟨hfake_le, htrue_pos, hsep, hgap, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := Exp) (target := enrichedRelationalValuation Exp f G_veridical)
      (x := ω_true) (y := ω_fake)
      htwins hsep.ne' ⟨g, fun ω => (hg ω).symm⟩
  · intro hall
    have hle := hall ω_true
    linarith

/-- Concrete relational world state separating subjective experience `exp` from
objective veridical correspondence and genuine mutual agency. -/
structure RelationalWorld (E : Type*) where
  exp : E
  veridicalCorrespondence : Bool
  mutualAgency : Bool
  deriving DecidableEq, Repr

/-- Objective veridical relational good awarding `g` strictly when BOTH veridical
correspondence and genuine mutual agency obtain. -/
def veridicalBonus {E : Type*} (g : ℚ) (ω : RelationalWorld E) : ℚ :=
  if ω.veridicalCorrespondence = true ∧ ω.mutualAgency = true then g else 0

/-- `veridicalBonus g` (for `0 ≤ g`) satisfies the objective relational-good
grounding requirement (`IsVeridicalRelationalGood`). -/
theorem veridicalBonus_isVeridicalRelationalGood {E : Type*} {g : ℚ} (hg : 0 ≤ g) :
    IsVeridicalRelationalGood
      (fun ω : RelationalWorld E => ω.veridicalCorrespondence = true)
      (fun ω : RelationalWorld E => ω.mutualAgency = true)
      (veridicalBonus g) := by
  constructor
  · intro ω
    unfold veridicalBonus
    by_cases h : ω.veridicalCorrespondence = true ∧ ω.mutualAgency = true
    · rw [ite_eq_left h]
      exact hg
    · rw [ite_eq_right h]
  · intro ω hpos
    unfold veridicalBonus at hpos
    by_cases h : ω.veridicalCorrespondence = true ∧ ω.mutualAgency = true
    · exact h
    · rw [ite_eq_right h] at hpos
      linarith

/-- Constructive three-twin witness (faithful mutual friendship vs. convincing
deception vs. one-sided non-mutual correspondence) showing that every purely
experiential functional equates all three twins, while `V_rel` stays at or below
`0` on the deceptive and one-sided twins and strictly exceeds `0` exclusively
when both veridical correspondence and mutual agency hold. -/
theorem faithful_friendship_vs_deception_witness
    {E : Type*} (e₀ : E) (f : E → ℚ) (hceil : NonPositiveHedonicCeiling f)
    {g : ℚ} (hg : |f e₀| < g) :
    let ω_true : RelationalWorld E := ⟨e₀, true, true⟩
    let ω_fake : RelationalWorld E := ⟨e₀, false, false⟩
    let ω_oneSided : RelationalWorld E := ⟨e₀, true, false⟩
    let V_rel := enrichedRelationalValuation RelationalWorld.exp f (veridicalBonus g)
    ExperientialTwins RelationalWorld.exp ω_true ω_fake ∧
    ExperientialTwins RelationalWorld.exp ω_true ω_oneSided ∧
    IsVeridicalRelationalGood
      (fun ω : RelationalWorld E => ω.veridicalCorrespondence = true)
      (fun ω : RelationalWorld E => ω.mutualAgency = true)
      (veridicalBonus g) ∧
    (∀ V : RelationalWorld E → ℚ, PurelyExperiential RelationalWorld.exp V →
      V ω_true = V ω_fake ∧ V ω_true = V ω_oneSided) ∧
    V_rel ω_fake ≤ 0 ∧
    V_rel ω_oneSided ≤ 0 ∧
    0 < V_rel ω_true ∧
    V_rel ω_fake < V_rel ω_true ∧
    V_rel ω_oneSided < V_rel ω_true ∧
    ¬ PurelyExperiential RelationalWorld.exp V_rel := by
  dsimp only
  let ω_true : RelationalWorld E := ⟨e₀, true, true⟩
  let ω_fake : RelationalWorld E := ⟨e₀, false, false⟩
  let ω_oneSided : RelationalWorld E := ⟨e₀, true, false⟩
  have hg_nonneg : 0 ≤ g := le_trans (abs_nonneg (f e₀)) hg.le
  have hgt_true : |f (RelationalWorld.exp ω_true)| < veridicalBonus g ω_true := by
    dsimp only [ω_true, veridicalBonus]
    rw [ite_eq_left (⟨rfl, rfl⟩ : true = true ∧ true = true)]
    exact hg
  have hzero_fake : veridicalBonus g ω_fake = 0 := by
    dsimp only [ω_fake, veridicalBonus]
    exact ite_eq_right (fun h => by cases h.1)
  have hzero_one : veridicalBonus g ω_oneSided = 0 := by
    dsimp only [ω_oneSided, veridicalBonus]
    exact ite_eq_right (fun h => by cases h.2)
  obtain ⟨hfake_le, htrue_pos, hfake_lt, _, hnot_exp, _⟩ :=
    veridical_relational_good_separates_twins_and_exceeds_zero
      RelationalWorld.exp f (veridicalBonus g) hceil ω_true ω_fake rfl hgt_true hzero_fake
  obtain ⟨hone_le, _, hone_lt, _, _, _⟩ :=
    veridical_relational_good_separates_twins_and_exceeds_zero
      RelationalWorld.exp f (veridicalBonus g) hceil ω_true ω_oneSided rfl hgt_true hzero_one
  refine ⟨rfl, rfl, veridicalBonus_isVeridicalRelationalGood hg_nonneg, ?_,
    hfake_le, hone_le, htrue_pos, hfake_lt, hone_lt, hnot_exp⟩
  intro V hV
  exact ⟨(every_experiential_functional_equates_veridical_and_deceptive_twins
      RelationalWorld.exp ω_true ω_fake rfl).2.1 V hV,
    (every_experiential_functional_equates_veridical_and_deceptive_twins
      RelationalWorld.exp ω_true ω_oneSided rfl).2.1 V hV⟩

end ExperientialTwinSeparation

/-! ## Section 5: Unified Epistemological and Evaluative Underdetermination Synthesis -/

section UnifiedSynthesis

/-- **Unified Synthesis Theorem.**
Combines all four formal results into a single simultaneous structural witness:
1. Under strictly static preferences (`Δ_θ = 0`, scale `δ > 0`), endogenous
   tie-conditioned choice generates a strictly positive spread mirage `δ / 2 > 0`,
   whereas exogenous blind choice recovers exact spread `0`.
2. In the two-pathway analgesia SCM (`r_analgesia > 0`), opposite mechanisms and
   opposite referent truth values produce equal positive observational relief,
   while `doBlockOpioid` (`do(naloxone)`) strictly separates pathways yet still
   leaves external `trueReferent` underdetermined.
3. Under repeated exculpatory public audits (`r_audit ∈ (0, 1)`), a calibrated
   multi-cause reasoner (`p_G ∈ (0, 1)`, `p_C > 0`) drives guilt posterior below
   any `ε > 0`, whereas a rigid monocausal mystery-shield reasoner (`p_hid > 0`)
   locks posterior guilt permanently at `1` with zero discriminative variation.
4. On any experiential twins sharing subjective state `e₀`, every purely
   experiential functional equates them (remaining at or below `0` under a
   non-positive hedonic ceiling), while a veridical relational good (`g > |f e₀|`)
   strictly separates faithful mutual relation from convincing deception and
   exceeds `0`. -/
theorem epistemic_and_evaluative_underdetermination_synthesis
    {δ r_analgesia p_G p_C r_audit p_hid g : ℚ}
    {E : Type*} (e₀ : E) (f : E → ℚ)
    (hδ : 0 < δ)
    (hr_an : 0 < r_analgesia)
    (hpG0 : 0 < p_G) (hpG1 : p_G < 1)
    (hpC0 : 0 < p_C)
    (hr0 : 0 < r_audit) (hr1 : r_audit < 1)
    (hp_hid : 0 < p_hid)
    (hceil : NonPositiveHedonicCeiling f)
    (hg : |f e₀| < g) :
    (0 < condExpectation chenRisenDist (fun ω => crTie δ ω.1.1) (crEndogPostSpread δ 0) ∧
     condExpectation (blindControlDist crPreBaseDist crPostDist)
       (fun ω => crTie δ ω.1.1)
       (blindPostSpread (crThetaA δ) (crThetaB δ) (crEps2A δ) (crEps2B δ) 0) = 0) ∧
    ((amanzioBenedettiSCM r_analgesia).relief ⟨.opioidExpectation, true⟩ =
       (amanzioBenedettiSCM r_analgesia).relief ⟨.nonOpioidConditioning, false⟩ ∧
     (doBlockOpioid (amanzioBenedettiSCM r_analgesia)).relief ⟨.opioidExpectation, true⟩ = 0 ∧
     0 < (doBlockOpioid (amanzioBenedettiSCM r_analgesia)).relief ⟨.nonOpioidConditioning, false⟩ ∧
     ¬ ∃ h : ℚ × ℚ → Bool, ∀ B : BeliefConditioningInput,
       h ((amanzioBenedettiSCM r_analgesia).relief B,
          (doBlockOpioid (amanzioBenedettiSCM r_analgesia)).relief B) = B.trueReferent) ∧
    ((∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → calibratedPosterior p_G p_C r_audit k < ε) ∧
     (∀ (k : ℕ) (s : SuffererStatus), mysteryShieldPosterior p_hid k s = 1) ∧
     (∀ k : ℕ,
       |mysteryShieldPosterior p_hid k .guilty -
         mysteryShieldPosterior p_hid k .innocentCalamity| = 0)) ∧
    ((∀ V : RelationalWorld E → ℚ, PurelyExperiential RelationalWorld.exp V →
       V ⟨e₀, true, true⟩ = V ⟨e₀, false, false⟩) ∧
     enrichedRelationalValuation RelationalWorld.exp f (veridicalBonus g) ⟨e₀, false, false⟩ ≤ 0 ∧
     0 < enrichedRelationalValuation RelationalWorld.exp f (veridicalBonus g) ⟨e₀, true, true⟩) := by
  obtain ⟨_, _, _, _, _, h1_pos, h1_blind⟩ :=
    chen_risen_tie_conditioned_spread_strictly_positive_under_static_prefs hδ
  obtain ⟨h2_eq, _, h2_do1, _, h2_do2_pos, _, _, _, h2_noRef, _⟩ :=
    antagonist_intervention_separates_observationally_identical_relief hr_an
  obtain ⟨_, _, h3a_vanish, _⟩ :=
    calibrated_multi_cause_posterior_vanishes_under_exculpation hpG0 hpG1 hpC0 hr0 hr1
  obtain ⟨h3b_lock, _, h3b_zeroVar, _⟩ :=
    monocausal_mystery_shield_locks_posterior_at_one_forever hp_hid
  obtain ⟨_, _, _, h4_eq, h4_fake_le, _, h4_true_pos, _, _, _⟩ :=
    faithful_friendship_vs_deception_witness e₀ f hceil hg
  exact ⟨⟨h1_pos, h1_blind⟩,
    ⟨h2_eq, h2_do1, h2_do2_pos, h2_noRef⟩,
    ⟨h3a_vanish, h3b_lock, h3b_zeroVar⟩,
    ⟨fun V hV => (h4_eq V hV).1, h4_fake_le, h4_true_pos⟩⟩

end UnifiedSynthesis

end DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation
