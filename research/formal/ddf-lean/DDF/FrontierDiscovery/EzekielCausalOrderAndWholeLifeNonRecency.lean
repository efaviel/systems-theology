import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic
import DDF.Foundations.ModalAndOntology

/-!
# Causal-Order Inversion in Moral Reckoning and Whole-Life Non-Recency Invariance

This standalone module formalizes two exact rational theorems in strategic decision theory
and discrete-time trajectory evaluation:

## Part I: Causal-Order Inversion (`standing_after_performance` vs. `standing_before_reckoning`)

We model a two-stage offender decision game over `Action := {confessAndRestore, conceal}`
with strictly positive victim restitution owed (`D_victim > 0`), invariant culpability record,
reparative confession cost `c`, expected concealment cost `concealCost g := c_hide + p_det * P_det`,
existential belonging floor `S_min ≤ S_0`, catastrophic belonging loss `L_belong`, and
relational integrity/communion value `u_truth`:

1. **Performance-Gated Concealment Lock-In
   (`performance_gated_standing_forces_concealment_equilibrium`)**:
   Under `standing_after_performance`, confessing incurs catastrophic belonging loss `L_belong`
   (`payoff(confess) = S_0 - L_belong - c + u_truth` vs. `payoff(conceal) = S_0 - c_conceal`).
   Whenever `u_truth < L_belong + c - c_conceal`, defensive concealment is the unique strict
   optimal equilibrium action, voluntary victim restitution delivered is `0`, and the full debt
   `D_victim > 0` remains unpaid.
2. **Causal-Order Inversion Without Erasing Culpability or Victim Debt
   (`unconditional_prior_standing_flips_to_confession_without_erasing_debt`)**:
   Under the identical cost parameters `(c, c_hide, p_det, P_det, u_truth)` and the exact same
   intact culpability record and victim debt `D_victim > 0`, granting unconditional prior
   standing (`standing_before_reckoning`, removing `L_belong` before moral reckoning so standing
   remains at or above `S_min`) whenever `c - c_conceal < u_truth < L_belong + c - c_conceal`
   strictly flips the unique optimal action from `conceal` to `confessAndRestore`, strictly
   increasing victim restitution delivered from `0` to `D_victim` without canceling debt or
   rewriting culpability.
3. **Exact Necessary-and-Sufficient Inversion Window (`causal_order_inversion_iff_window`)**:
   Causal order strictly flips the equilibrium from concealment to confession if and only if
   `c - c_conceal < u_truth ∧ u_truth < L_belong + c - c_conceal`. This open interval is
   nonempty if and only if `0 < L_belong` (`inversion_window_nonempty_iff`). When
   `0 ≤ L_belong`, concealment remains optimal under both causal orders below the window
   (`u_truth < c - c_conceal`, `boundary_below_window_no_coerced_confession`), and confession
   is optimal under both above the window (`boundary_above_window_confession_in_both_orders`).
   We also verify a detection-coupled extension
   (`detection_risk_coupled_belonging_inversion_iff`, `detection_risk_coupled_window_nonempty`)
   showing that even when external detection with probability `p_det < 1` (in particular
   `p_det ∈ [0, 1)`) triggers the same belonging loss `L_belong > 0`, an open inversion window
   of width `(1 - p_det) * L_belong > 0` persists.

## Part II: Whole-Life Non-Recency Invariance (Anti-Markovian Reception Preservation)

We model finite life trajectories `σ : ℕ → LifeState` over horizon `0 .. T`, where each step
records observable relational reception `reception ∈ [0, 1]` (`1` for genuine reception, `0`
during severe injury, dementia, or trauma obscuration), outward mechanical activity
`mechanicalActivity`, and cognitive recallability `recallable : Bool`:

1. **Markovian Blindness
   (`every_markovian_evaluator_equates_obscured_reception_with_never_received`,
   `no_markovian_evaluator_separates_reception_anchor`)**:
   Any terminal-state evaluator `E σ T = f (σ T)` assigns the exact same verdict to an
   early-reception-then-obscured life `σ_early` and a never-received life `σ_never` whenever
   `σ_early T = σ_never T`. For every horizon `T ≥ 1`, no Markovian evaluator and predicate
   can separate `HasGenuineReceptionAnchor`.
2. **Exact Exponential Recency Misclassification Horizon
   (`exponential_recency_drops_below_any_threshold_after_obscuration_horizon`,
   `every_exponential_recency_evaluator_misclassifies_obscured_reception`)**:
   We formalize both the exact rational normalized EMA `emaEval lam σ T` and the closed-form
   recency-discounted sum `recencySumEval lam σ T := (1 - lam) * ∑ t ≤ T, lam ^ (T - t) * r_t`,
   and prove their exact identity
   `emaEval lam σ T = lam ^ (T + 1) * (σ 0).reception + recencySumEval lam σ T`.
   For ANY decay rate `lam ∈ (0, 1)` and ANY acceptance threshold `τ ∈ (0, 1]`, once a later
   obscuration suffix (`r_t = 0`) lasts `k` steps after horizon `T₀`, both evaluators decay
   exactly by `lam ^ k`, and whenever `ValidReception σ T₀` holds (`r_t ∈ [0, 1]` on `0 .. T₀`)
   both are bounded above by `lam ^ k`. By the Archimedean property in `ℚ`
   (`exists_pow_lt_of_lt_one`), there exists a finite horizon `kStar > 0` such that for ALL
   `k ≥ kStar`, both `emaEval lam σ (T₀ + k) < τ` and `recencySumEval lam σ (T₀ + k) < τ`.
3. **Non-Markovian Whole-Life Anchor Preservation Without Merit-Tally Collapse
   (`whole_life_anchor_preserves_early_reception_and_rejects_additive_tally`,
   `no_additive_tally_threshold_characterizes_reception_anchor`)**:
   The whole-history anchor predicate `HasGenuineReceptionAnchor` and (whenever initial peak
   reception is nonnegative, in particular under `ValidReception σ T₀`) the relational peak
   functional `wholeLifePeakReception` stay strictly invariant under arbitrarily long late-life
   obscuration suffixes (`k : ℕ`, including unrecallable dementia states where
   `recallable = false`). At the
   same time, they strictly separate from additive merit tallies: a 1-step genuinely anchored
   life achieves full standing (`1`) equal to a 1000-step genuinely anchored life, whereas a
   1000-step zero-reception mechanical life achieves `0` standing despite a 1000x larger
   mechanical tally, and NO threshold `M : ℚ` on either `additiveMechanicalTally` or
   `additiveReceptionTally` can characterize `HasGenuineReceptionAnchor`.

## Explicit Scope and Boundary Notes

- **Exact rational arithmetic**: All payoffs, EMA trajectories, discounted sums, peak
  functionals, and Archimedean horizon bounds are proved over `ℚ` using only standard Lean 4
  axioms `{propext, Classical.choice, Quot.sound}`.
- **Non-coercive boundary of Part I**: Unconditional prior standing does not force confession
  across all preferences; when `0 ≤ L_belong` and `u_truth < c - concealCost g`, defensive
  concealment remains optimal under both causal orders. Prior standing specifically breaks
  concealment lock-in inside the window `(c - concealCost g, L_belong + c - concealCost g)`.
- **Sharp boundary parameters of Part II**: Markovian impossibility requires `1 ≤ T` (at
  `T = 0`, the terminal state is the entire history). Exponential recency decay applies to
  every `lam ∈ (0, 1)`; at `lam = 0`, `emaEval` collapses to a Markovian terminal-state
  evaluator, while at `lam = 1`, `emaEval` freezes at step `0` and ignores reception at `t ≥ 1`.
-/

namespace DDF.FrontierDiscovery.EzekielCausalOrderAndWholeLifeNonRecency

open scoped BigOperators

/-! ## Section 1: Part I (Causal-Order Inversion in Moral Reckoning) -/

section CausalOrderInversion

/-- Strategic actions available to the offender during moral reckoning. -/
inductive Action where
  | confessAndRestore
  | conceal
  deriving DecidableEq, Repr

/-- Causal ordering of belonging standing relative to moral reckoning. -/
inductive CausalOrder where
  | standing_after_performance
  | standing_before_reckoning
  deriving DecidableEq, Repr

/-- Exact rational parameters of the two-stage offender strategic decision game. -/
structure ReckoningGame where
  /-- Baseline belonging standing prior to reckoning. -/
  S_0 : ℚ
  /-- Existential belonging floor below which belonging collapse occurs. -/
  S_min : ℚ
  /-- True victim restitution owed (strictly positive and invariant across causal orders). -/
  D_victim : ℚ
  /-- Real reparative / restitution cost incurred by the offender upon honest confession. -/
  c : ℚ
  /-- Direct ongoing cost of maintaining concealment. -/
  c_hide : ℚ
  /-- External detection probability under concealment, typically in `[0, 1)`. -/
  p_det : ℚ
  /-- External penalty incurred if concealment is detected. -/
  P_det : ℚ
  /-- Catastrophic belonging loss suffered when performance-gated confession breaches `S_min`. -/
  L_belong : ℚ
  /-- Integrity and truthful relational communion value realized upon honest confession. -/
  u_truth : ℚ

/-- Total expected concealment cost combining direct evasion cost and expected detection
penalty: `concealCost g = g.c_hide + g.p_det * g.P_det`. -/
def concealCost (g : ReckoningGame) : ℚ :=
  g.c_hide + g.p_det * g.P_det

/-- True culpability record indicator: invariant (`true`) across both causal orders and
actions, ensuring that prior unconditional standing never erases or falsifies guilt. -/
def culpabilityRecordIntact (_order : CausalOrder) (_a : Action) : Bool :=
  true

/-- True victim restitution owed: invariant (`g.D_victim`) across both causal orders,
ensuring that prior unconditional standing never reduces what is owed to the victim. -/
def victimDebtOwed (g : ReckoningGame) (_order : CausalOrder) : ℚ :=
  g.D_victim

/-- Voluntary victim restitution delivered by the offender's chosen action:
full restitution `g.D_victim` under honest confession, `0` under defensive concealment. -/
def victimRestitutionPaid (g : ReckoningGame) : Action → ℚ
  | .confessAndRestore => g.D_victim
  | .conceal => 0

/-- Remaining unpaid victim restitution after action `a` under causal order `order`. -/
def unpaidVictimDebt (g : ReckoningGame) (order : CausalOrder) (a : Action) : ℚ :=
  victimDebtOwed g order - victimRestitutionPaid g a

/-- Belonging loss inflicted by action `a` under causal order `order`:
catastrophic loss `g.L_belong` occurs exclusively when confessing under performance-gated
standing (`standing_after_performance`), and vanishes (`0`) under unconditional prior
standing (`standing_before_reckoning`). -/
def belongingLoss (g : ReckoningGame) : CausalOrder → Action → ℚ
  | .standing_after_performance, .confessAndRestore => g.L_belong
  | .standing_after_performance, .conceal => 0
  | .standing_before_reckoning, .confessAndRestore => 0
  | .standing_before_reckoning, .conceal => 0

/-- Post-action belonging standing under causal order `order` and action `a`. -/
def postStanding (g : ReckoningGame) (order : CausalOrder) (a : Action) : ℚ :=
  g.S_0 - belongingLoss g order a

/-- Offender expected net payoff under causal order `order` and action `a`:
- `payoff g .standing_after_performance .confessAndRestore = S_0 - L_belong - c + u_truth`
- `payoff g .standing_after_performance .conceal = S_0 - concealCost g`
- `payoff g .standing_before_reckoning .confessAndRestore = S_0 - c + u_truth`
- `payoff g .standing_before_reckoning .conceal = S_0 - concealCost g`. -/
def payoff (g : ReckoningGame) (order : CausalOrder) : Action → ℚ
  | .confessAndRestore =>
      g.S_0 - belongingLoss g order .confessAndRestore - g.c + g.u_truth
  | .conceal =>
      g.S_0 - concealCost g

/-- Action `a` is an optimal (weakly payoff-maximizing) action under causal order `order`. -/
def IsOptimalAction (g : ReckoningGame) (order : CausalOrder) (a : Action) : Prop :=
  ∀ a' : Action, payoff g order a' ≤ payoff g order a

/-- Action `a` is the unique strict optimal action (strict equilibrium) under causal order
`order`: every alternative action `a' ≠ a` yields strictly smaller payoff. -/
def IsUniqueStrictOptimal (g : ReckoningGame) (order : CausalOrder) (a : Action) : Prop :=
  ∀ a' : Action, a' ≠ a → payoff g order a' < payoff g order a

theorem payoff_standing_after_performance_confess (g : ReckoningGame) :
    payoff g .standing_after_performance .confessAndRestore =
      g.S_0 - g.L_belong - g.c + g.u_truth :=
  rfl

theorem payoff_standing_after_performance_conceal (g : ReckoningGame) :
    payoff g .standing_after_performance .conceal = g.S_0 - concealCost g :=
  rfl

theorem payoff_standing_before_reckoning_confess (g : ReckoningGame) :
    payoff g .standing_before_reckoning .confessAndRestore = g.S_0 - g.c + g.u_truth := by
  simp only [payoff, belongingLoss, sub_zero]

theorem payoff_standing_before_reckoning_conceal (g : ReckoningGame) :
    payoff g .standing_before_reckoning .conceal = g.S_0 - concealCost g :=
  rfl

/-- Every unique strict optimal action is payoff-maximizing. -/
theorem IsUniqueStrictOptimal.isOptimal {g : ReckoningGame} {order : CausalOrder} {a : Action}
    (h : IsUniqueStrictOptimal g order a) :
    IsOptimalAction g order a := by
  intro a'
  by_cases heq : a' = a
  · subst heq
    exact le_rfl
  · exact (h a' heq).le

/-- Uniqueness of equilibrium: if `a` is strictly optimal, every payoff-maximizing action
equals `a`. -/
theorem IsUniqueStrictOptimal.unique_optimal {g : ReckoningGame} {order : CausalOrder}
    {a a' : Action} (h : IsUniqueStrictOptimal g order a)
    (hopt : IsOptimalAction g order a') :
    a' = a := by
  by_contra hne
  have hlt := h a' hne
  have hle := hopt a
  linarith

theorem isUniqueStrictOptimal_conceal_iff (g : ReckoningGame) (order : CausalOrder) :
    IsUniqueStrictOptimal g order .conceal ↔
      payoff g order .confessAndRestore < payoff g order .conceal := by
  constructor
  · intro h
    exact h .confessAndRestore (fun heq => Action.noConfusion heq)
  · intro h a' hne
    cases a' with
    | confessAndRestore => exact h
    | conceal => exact False.elim (hne rfl)

theorem isUniqueStrictOptimal_confess_iff (g : ReckoningGame) (order : CausalOrder) :
    IsUniqueStrictOptimal g order .confessAndRestore ↔
      payoff g order .conceal < payoff g order .confessAndRestore := by
  constructor
  · intro h
    exact h .conceal (fun heq => Action.noConfusion heq)
  · intro h a' hne
    cases a' with
    | confessAndRestore => exact False.elim (hne rfl)
    | conceal => exact h

theorem standing_after_performance_conceal_iff (g : ReckoningGame) :
    IsUniqueStrictOptimal g .standing_after_performance .conceal ↔
      g.u_truth < g.L_belong + g.c - concealCost g := by
  rw [isUniqueStrictOptimal_conceal_iff, payoff_standing_after_performance_confess,
    payoff_standing_after_performance_conceal]
  constructor <;> intro h <;> linarith

theorem standing_after_performance_confess_iff (g : ReckoningGame) :
    IsUniqueStrictOptimal g .standing_after_performance .confessAndRestore ↔
      g.L_belong + g.c - concealCost g < g.u_truth := by
  rw [isUniqueStrictOptimal_confess_iff, payoff_standing_after_performance_conceal,
    payoff_standing_after_performance_confess]
  constructor <;> intro h <;> linarith

theorem standing_before_reckoning_confess_iff (g : ReckoningGame) :
    IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore ↔
      g.c - concealCost g < g.u_truth := by
  rw [isUniqueStrictOptimal_confess_iff, payoff_standing_before_reckoning_conceal,
    payoff_standing_before_reckoning_confess]
  constructor <;> intro h <;> linarith

theorem standing_before_reckoning_conceal_iff (g : ReckoningGame) :
    IsUniqueStrictOptimal g .standing_before_reckoning .conceal ↔
      g.u_truth < g.c - concealCost g := by
  rw [isUniqueStrictOptimal_conceal_iff, payoff_standing_before_reckoning_confess,
    payoff_standing_before_reckoning_conceal]
  constructor <;> intro h <;> linarith

/-- **Part I, Main Theorem 1 (Performance-Gated Concealment Lock-In)**:
Whenever catastrophic belonging loss plus net confession cost exceeds truthful integrity value
(`g.u_truth < g.L_belong + g.c - concealCost g`), performance-gated standing
(`standing_after_performance`) forces defensive concealment as the unique strict optimal
equilibrium, delivering `0` voluntary victim restitution and leaving the entire positive
victim debt `g.D_victim > 0` unpaid. -/
theorem performance_gated_standing_forces_concealment_equilibrium
    (g : ReckoningGame)
    (hD : 0 < g.D_victim)
    (hlock : g.u_truth < g.L_belong + g.c - concealCost g) :
    IsUniqueStrictOptimal g .standing_after_performance .conceal ∧
    (∀ a : Action, IsOptimalAction g .standing_after_performance a → a = .conceal) ∧
    victimRestitutionPaid g .conceal = 0 ∧
    unpaidVictimDebt g .standing_after_performance .conceal = g.D_victim ∧
    0 < unpaidVictimDebt g .standing_after_performance .conceal := by
  have hopt : IsUniqueStrictOptimal g .standing_after_performance .conceal :=
    (standing_after_performance_conceal_iff g).mpr hlock
  refine ⟨hopt, fun a ha => hopt.unique_optimal ha, rfl, ?_, ?_⟩
  · simp only [unpaidVictimDebt, victimDebtOwed, victimRestitutionPaid, sub_zero]
  · simp only [unpaidVictimDebt, victimDebtOwed, victimRestitutionPaid, sub_zero]
    exact hD

/-- **Part I, Main Theorem 2 (Causal-Order Inversion Flips Equilibrium to Truthful Confession
and Full Restitution Without Erasing Culpability or Victim Debt)**:
Under the exact same offender costs `(c, c_hide, p_det, P_det, u_truth)` and the exact same
intact culpability record and victim debt `g.D_victim > 0`, whenever `g.S_min ≤ g.S_0` and
`g.c - concealCost g < g.u_truth < g.L_belong + g.c - concealCost g`:
1. Performance-gated standing (`standing_after_performance`) locks the unique strict
   equilibrium at `conceal` with `0` victim restitution delivered;
2. Unconditional prior standing (`standing_before_reckoning`, setting belonging loss to `0`
   before moral reckoning) strictly flips the unique equilibrium to `confessAndRestore`;
3. Belonging standing remains at or above the existential floor `S_min`;
4. True culpability record (`true`) and victim restitution owed (`g.D_victim`) remain
   100% invariant across both regimes;
5. Voluntary victim restitution delivered strictly increases from `0` to `g.D_victim`,
   clearing the unpaid victim debt from `g.D_victim` to `0`. -/
theorem unconditional_prior_standing_flips_to_confession_without_erasing_debt
    (g : ReckoningGame)
    (hD : 0 < g.D_victim)
    (hfloor : g.S_min ≤ g.S_0)
    (hlow : g.c - concealCost g < g.u_truth)
    (hhigh : g.u_truth < g.L_belong + g.c - concealCost g) :
    IsUniqueStrictOptimal g .standing_after_performance .conceal ∧
    IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore ∧
    (∀ a : Action, IsOptimalAction g .standing_before_reckoning a → a = .confessAndRestore) ∧
    g.S_min ≤ postStanding g .standing_before_reckoning .confessAndRestore ∧
    culpabilityRecordIntact .standing_before_reckoning .confessAndRestore = true ∧
    culpabilityRecordIntact .standing_before_reckoning .confessAndRestore =
      culpabilityRecordIntact .standing_after_performance .conceal ∧
    victimDebtOwed g .standing_before_reckoning = g.D_victim ∧
    victimDebtOwed g .standing_before_reckoning =
      victimDebtOwed g .standing_after_performance ∧
    victimRestitutionPaid g .conceal = 0 ∧
    victimRestitutionPaid g .confessAndRestore = g.D_victim ∧
    victimRestitutionPaid g .conceal < victimRestitutionPaid g .confessAndRestore ∧
    unpaidVictimDebt g .standing_before_reckoning .confessAndRestore = 0 := by
  have hconceal : IsUniqueStrictOptimal g .standing_after_performance .conceal :=
    (standing_after_performance_conceal_iff g).mpr hhigh
  have hconfess : IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore :=
    (standing_before_reckoning_confess_iff g).mpr hlow
  refine ⟨hconceal, hconfess, fun a ha => hconfess.unique_optimal ha, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, ?_⟩
  · simp only [postStanding, belongingLoss, sub_zero]
    exact hfloor
  · simp only [victimRestitutionPaid]
    exact hD
  · simp only [unpaidVictimDebt, victimDebtOwed, victimRestitutionPaid, sub_self]

/-- **Part I, Main Theorem 3 (Exact Causal-Order Inversion Window Equivalence)**:
Causal order strictly determines the equilibrium (locking in `conceal` under
`standing_after_performance` while flipping strictly to `confessAndRestore` under
`standing_before_reckoning`) if and only if truthful fellowship value `u_truth` lies in the
exact open interval `(g.c - concealCost g, g.L_belong + g.c - concealCost g)`. -/
theorem causal_order_inversion_iff_window (g : ReckoningGame) :
    (IsUniqueStrictOptimal g .standing_after_performance .conceal ∧
     IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore) ↔
    (g.c - concealCost g < g.u_truth ∧ g.u_truth < g.L_belong + g.c - concealCost g) := by
  rw [standing_after_performance_conceal_iff, standing_before_reckoning_confess_iff]
  exact and_comm

/-- The causal-order inversion open window is nonempty if and only if performance-gated
confession incurs a strictly positive belonging loss (`0 < g.L_belong`). -/
theorem inversion_window_nonempty_iff (g : ReckoningGame) :
    (∃ u : ℚ, g.c - concealCost g < u ∧ u < g.L_belong + g.c - concealCost g) ↔
      0 < g.L_belong := by
  constructor
  · rintro ⟨u, hlow, hhigh⟩
    linarith
  · intro hL
    exact ⟨g.c - concealCost g + g.L_belong / 2, by linarith, by linarith⟩

/-- Explicit existential-floor breach comparison: when `g.S_min ≤ g.S_0` and
`g.S_0 - g.S_min < g.L_belong`, performance-gated confession drops standing strictly below
the existential belonging floor `S_min`, whereas prior unconditional standing preserves
`S_min ≤ postStanding`. -/
theorem belonging_floor_breach_under_performance_gating
    (g : ReckoningGame) (hfloor : g.S_min ≤ g.S_0) (hbreach : g.S_0 - g.S_min < g.L_belong) :
    postStanding g .standing_after_performance .confessAndRestore < g.S_min ∧
    g.S_min ≤ postStanding g .standing_before_reckoning .confessAndRestore ∧
    0 < g.L_belong := by
  simp only [postStanding, belongingLoss, sub_zero]
  exact ⟨by linarith, hfloor, by linarith⟩

/-- Boundary sharpness below the inversion window: if truthful alignment value falls strictly
below net confession cost (`g.u_truth < g.c - concealCost g`) and `0 ≤ g.L_belong`, then
concealment remains uniquely optimal under BOTH causal orders. Prior unconditional standing
removes existential-fear lock-in without coercing confession when intrinsic alignment value is
absent. -/
theorem boundary_below_window_no_coerced_confession
    (g : ReckoningGame) (hL : 0 ≤ g.L_belong) (hbelow : g.u_truth < g.c - concealCost g) :
    IsUniqueStrictOptimal g .standing_after_performance .conceal ∧
    IsUniqueStrictOptimal g .standing_before_reckoning .conceal := by
  rw [standing_after_performance_conceal_iff, standing_before_reckoning_conceal_iff]
  exact ⟨by linarith, hbelow⟩

/-- Boundary sharpness above the inversion window: if truthful alignment value exceeds even
catastrophic belonging loss plus net confession cost, confession is uniquely optimal under
BOTH causal orders. -/
theorem boundary_above_window_confession_in_both_orders
    (g : ReckoningGame) (hL : 0 ≤ g.L_belong)
    (habove : g.L_belong + g.c - concealCost g < g.u_truth) :
    IsUniqueStrictOptimal g .standing_after_performance .confessAndRestore ∧
    IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore := by
  rw [standing_after_performance_confess_iff, standing_before_reckoning_confess_iff]
  exact ⟨habove, by linarith⟩

/-- Degenerate boundary (`g.L_belong = 0`): when performance gating carries zero belonging
threat, both causal orders yield identical payoffs for every action and no causal-order
inversion can occur. -/
theorem boundary_zero_belonging_loss_no_order_effect
    (g : ReckoningGame) (hL : g.L_belong = 0) :
    (∀ a : Action,
      payoff g .standing_before_reckoning a = payoff g .standing_after_performance a) ∧
    ¬ (IsUniqueStrictOptimal g .standing_after_performance .conceal ∧
       IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore) := by
  constructor
  · intro a
    cases a with
    | confessAndRestore =>
      rw [payoff_standing_before_reckoning_confess, payoff_standing_after_performance_confess, hL]
      ring
    | conceal => rfl
  · rw [causal_order_inversion_iff_window, hL]
    rintro ⟨hlow, hhigh⟩
    linarith

/-- Extended detection-coupled payoff model where external detection under
`standing_after_performance` (occurring with probability `g.p_det ∈ [0, 1)`) also inflicts
the belonging loss `g.L_belong` on a concealing offender, while `standing_before_reckoning`
protects belonging standing unconditionally (`L_belong = 0`). -/
def detectionCoupledPayoff (g : ReckoningGame) : CausalOrder → Action → ℚ
  | .standing_after_performance, .confessAndRestore =>
      g.S_0 - g.L_belong - g.c + g.u_truth
  | .standing_after_performance, .conceal =>
      g.S_0 - g.c_hide - g.p_det * (g.P_det + g.L_belong)
  | .standing_before_reckoning, .confessAndRestore =>
      g.S_0 - g.c + g.u_truth
  | .standing_before_reckoning, .conceal =>
      g.S_0 - g.c_hide - g.p_det * g.P_det

/-- **Detection-Coupled Robustness Extension**:
Even if external detection of concealment (probability `g.p_det`) triggers the full belonging
loss `g.L_belong` under `standing_after_performance`, causal-order inversion occurs if and
only if `g.u_truth` lies in the open window
`(g.c - concealCost g, (1 - g.p_det) * g.L_belong + g.c - concealCost g)`.
For every imperfect detection rate `g.p_det < 1` and `0 < g.L_belong`, the uncaptured escape
probability `1 - g.p_det > 0` preserves a strictly positive inversion window width. -/
theorem detection_risk_coupled_belonging_inversion_iff (g : ReckoningGame) :
    (detectionCoupledPayoff g .standing_after_performance .confessAndRestore <
        detectionCoupledPayoff g .standing_after_performance .conceal ∧
     detectionCoupledPayoff g .standing_before_reckoning .conceal <
        detectionCoupledPayoff g .standing_before_reckoning .confessAndRestore) ↔
    (g.c - concealCost g < g.u_truth ∧
     g.u_truth < (1 - g.p_det) * g.L_belong + g.c - concealCost g) := by
  dsimp only [detectionCoupledPayoff, concealCost]
  have h1 : g.p_det * (g.P_det + g.L_belong) =
      g.p_det * g.P_det + g.p_det * g.L_belong := by ring
  have h2 : (1 - g.p_det) * g.L_belong = g.L_belong - g.p_det * g.L_belong := by ring
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith [h1, h2]⟩
  · rintro ⟨hlow, hhigh⟩
    exact ⟨by linarith [h1, h2], by linarith⟩

/-- Whenever external detection is imperfect (`g.p_det < 1`) and belonging loss is positive
(`0 < g.L_belong`), the detection-coupled inversion window has strictly positive width. -/
theorem detection_risk_coupled_window_nonempty
    (g : ReckoningGame) (hp1 : g.p_det < 1) (hL : 0 < g.L_belong) :
    0 < (1 - g.p_det) * g.L_belong ∧
    ∃ u : ℚ, g.c - concealCost g < u ∧
      u < (1 - g.p_det) * g.L_belong + g.c - concealCost g := by
  have hw : 0 < (1 - g.p_det) * g.L_belong := mul_pos (sub_pos.mpr hp1) hL
  exact ⟨hw, g.c - concealCost g + (1 - g.p_det) * g.L_belong / 2, by linarith, by linarith⟩

/-- Concrete rational witness realizing causal-order inversion with existential-floor breach
and intact victim restitution `D_victim = 4`. -/
def canonicalInversionGame : ReckoningGame :=
  { S_0 := 10
    S_min := 8
    D_victim := 4
    c := 4
    c_hide := 1 / 2
    p_det := 1 / 5
    P_det := 5 / 2
    L_belong := 6
    u_truth := 5 }

/-- Non-vacuity witness: `canonicalInversionGame` satisfies `concealCost = 1`, breaches the
existential floor `S_min = 8` under performance-gated confession (`postStanding = 4 < 8`),
flips strictly from `conceal` (`payoff 5 < 9`, restitution `0`) to `confessAndRestore`
(`payoff 9 < 11`, restitution `4`) under unconditional prior standing without erasing debt,
and also lies strictly inside the detection-coupled inversion window `(3, 39 / 5)`. -/
theorem ezekiel_inversion_concrete_witness :
    concealCost canonicalInversionGame = 1 ∧
    postStanding canonicalInversionGame .standing_after_performance .confessAndRestore <
      canonicalInversionGame.S_min ∧
    canonicalInversionGame.S_min ≤
      postStanding canonicalInversionGame .standing_before_reckoning .confessAndRestore ∧
    IsUniqueStrictOptimal canonicalInversionGame .standing_after_performance .conceal ∧
    IsUniqueStrictOptimal canonicalInversionGame .standing_before_reckoning .confessAndRestore ∧
    victimRestitutionPaid canonicalInversionGame .conceal = 0 ∧
    victimRestitutionPaid canonicalInversionGame .confessAndRestore = 4 ∧
    (detectionCoupledPayoff canonicalInversionGame .standing_after_performance .confessAndRestore <
        detectionCoupledPayoff canonicalInversionGame .standing_after_performance .conceal ∧
     detectionCoupledPayoff canonicalInversionGame .standing_before_reckoning .conceal <
        detectionCoupledPayoff canonicalInversionGame .standing_before_reckoning .confessAndRestore) := by
  have hcc : concealCost canonicalInversionGame = 1 := by
    simp only [concealCost, canonicalInversionGame]
    norm_num
  have hbreach :
      postStanding canonicalInversionGame .standing_after_performance .confessAndRestore <
        canonicalInversionGame.S_min ∧
      canonicalInversionGame.S_min ≤
        postStanding canonicalInversionGame .standing_before_reckoning .confessAndRestore := by
    have hb := belonging_floor_breach_under_performance_gating canonicalInversionGame
      (by simp only [canonicalInversionGame]; norm_num)
      (by simp only [canonicalInversionGame]; norm_num)
    exact ⟨hb.1, hb.2.1⟩
  obtain ⟨hopt_perf, hopt_uncond, _, _, _, _, _, _, hpaid0, hpaidD, _, _⟩ :=
    unconditional_prior_standing_flips_to_confession_without_erasing_debt canonicalInversionGame
      (by simp only [canonicalInversionGame]; norm_num)
      (by simp only [canonicalInversionGame]; norm_num)
      (by rw [hcc]; simp only [canonicalInversionGame]; norm_num)
      (by rw [hcc]; simp only [canonicalInversionGame]; norm_num)
  have hdet :
      detectionCoupledPayoff canonicalInversionGame .standing_after_performance .confessAndRestore <
          detectionCoupledPayoff canonicalInversionGame .standing_after_performance .conceal ∧
      detectionCoupledPayoff canonicalInversionGame .standing_before_reckoning .conceal <
          detectionCoupledPayoff canonicalInversionGame .standing_before_reckoning
            .confessAndRestore := by
    rw [detection_risk_coupled_belonging_inversion_iff, hcc]
    simp only [canonicalInversionGame]
    constructor <;> norm_num
  exact ⟨hcc, hbreach.1, hbreach.2, hopt_perf, hopt_uncond, hpaid0, hpaidD, hdet⟩

end CausalOrderInversion

/-! ## Section 2: Part II (Whole-Life Non-Recency Invariance vs. Markovian and Exponential Decay) -/

section WholeLifeNonRecency

/-- Observable step-level state along a finite life trajectory:
- `reception`: relational openness / genuine reception score in `[0, 1]`
  (`1` denotes genuine reception; `0` denotes absence of reception or late-life obscuration).
- `mechanicalActivity`: outward mechanical compliance or merit-tally increment at that step.
- `recallable`: whether the agent retains conscious recall of earlier trajectory states at
  this step (`false` models dementia, severe traumatic brain injury, or unrecallable states). -/
structure LifeState where
  reception : ℚ
  mechanicalActivity : ℚ
  recallable : Bool
  deriving DecidableEq, Repr

/-- Step-level predicate marking genuine relational reception (`reception = 1`). -/
def GenuineReception (s : LifeState) : Prop :=
  s.reception = 1

/-- Canonical genuinely receptive state (`reception = 1`, unit activity, intact recall). -/
def genuineState : LifeState :=
  { reception := 1, mechanicalActivity := 1, recallable := true }

/-- Canonical severely obscured late-life state (e.g. dementia or severe injury:
`reception = 0`, `mechanicalActivity = 0`, `recallable = false`). -/
def obscuredState : LifeState :=
  { reception := 0, mechanicalActivity := 0, recallable := false }

/-- Canonical mechanical zero-reception state (`reception = 0`, outward activity `m`,
intact recall). -/
def mechanicalZeroState (m : ℚ) : LifeState :=
  { reception := 0, mechanicalActivity := m, recallable := true }

/-- Constant life trajectory remaining in state `s` at every step `t : ℕ`. -/
def constantTrajectory (s : LifeState) : ℕ → LifeState :=
  fun _ => s

/-- Trajectory agreeing with `σ` across `0 .. T₀` and transitioning to an obscured state
`s_obs` for all steps `t > T₀`. -/
def withObscurationStateAfter (σ : ℕ → LifeState) (T₀ : ℕ) (s_obs : LifeState) :
    ℕ → LifeState :=
  fun t => if t ≤ T₀ then σ t else s_obs

/-- Trajectory agreeing with `σ` across `0 .. T₀` and entering the canonical unrecallable
obscured state `obscuredState` for all steps `t > T₀`. -/
def withObscurationAfter (σ : ℕ → LifeState) (T₀ : ℕ) : ℕ → LifeState :=
  withObscurationStateAfter σ T₀ obscuredState

/-- Reception bounds `0 ≤ (σ t).reception ≤ 1` for every step `t ≤ T`. -/
def ValidReception (σ : ℕ → LifeState) (T : ℕ) : Prop :=
  ∀ t ≤ T, 0 ≤ (σ t).reception ∧ (σ t).reception ≤ 1

/-- Predicate asserting that trajectory `σ` suffers total reception obscuration
(`(σ t).reception = 0`) throughout the `k`-step suffix `(T₀, T₀ + k]`. -/
def HasObscurationSuffix (σ : ℕ → LifeState) (T₀ k : ℕ) : Prop :=
  ∀ t, T₀ < t → t ≤ T₀ + k → (σ t).reception = 0

theorem withObscurationStateAfter_le (σ : ℕ → LifeState) (T₀ : ℕ) (s_obs : LifeState)
    {t : ℕ} (ht : t ≤ T₀) :
    withObscurationStateAfter σ T₀ s_obs t = σ t := by
  dsimp only [withObscurationStateAfter]
  exact ite_eq_left ht

theorem withObscurationStateAfter_gt (σ : ℕ → LifeState) (T₀ : ℕ) (s_obs : LifeState)
    {t : ℕ} (ht : T₀ < t) :
    withObscurationStateAfter σ T₀ s_obs t = s_obs := by
  dsimp only [withObscurationStateAfter]
  have hnot : ¬ t ≤ T₀ := by omega
  exact ite_eq_right hnot

theorem withObscurationStateAfter_hasSuffix (σ : ℕ → LifeState) (T₀ : ℕ)
    {s_obs : LifeState} (hs : s_obs.reception = 0) (k : ℕ) :
    HasObscurationSuffix (withObscurationStateAfter σ T₀ s_obs) T₀ k := by
  intro t hgt _
  rw [withObscurationStateAfter_gt σ T₀ s_obs hgt, hs]

theorem withObscurationStateAfter_validReception {σ : ℕ → LifeState} {T₀ : ℕ}
    {s_obs : LifeState} (hvalid : ValidReception σ T₀) (hs : s_obs.reception = 0) (k : ℕ) :
    ValidReception (withObscurationStateAfter σ T₀ s_obs) (T₀ + k) := by
  intro t _
  by_cases ht : t ≤ T₀
  · rw [withObscurationStateAfter_le σ T₀ s_obs ht]
    exact hvalid t ht
  · have hgt : T₀ < t := by omega
    rw [withObscurationStateAfter_gt σ T₀ s_obs hgt, hs]
    exact ⟨le_rfl, by norm_num⟩

theorem constantTrajectory_validReception {s : LifeState}
    (h0 : 0 ≤ s.reception) (h1 : s.reception ≤ 1) (T : ℕ) :
    ValidReception (constantTrajectory s) T := by
  intro _ _
  exact ⟨h0, h1⟩

/-! ### Evaluator Classes -/

/-- **Evaluator Class 1 (Markovian Terminal-State Evaluators)**:
An evaluator `E : (ℕ → LifeState) → ℕ → α` is Markovian if its output at horizon `T` depends
solely on the terminal state `σ T`. -/
def IsMarkovianEvaluator {α : Type*} (E : (ℕ → LifeState) → ℕ → α) : Prop :=
  ∃ f : LifeState → α, ∀ (σ : ℕ → LifeState) (T : ℕ), E σ T = f (σ T)

/-- **Evaluator Class 2a (Normalized Rational EMA Recency Evaluator)**:
Exact rational exponential moving average with decay/retention factor `lam`:
`emaEval lam σ 0 = (σ 0).reception` and
`emaEval lam σ (t + 1) = lam * emaEval lam σ t + (1 - lam) * (σ (t + 1)).reception`. -/
def emaEval (lam : ℚ) (σ : ℕ → LifeState) : ℕ → ℚ
  | 0 => (σ 0).reception
  | t + 1 => lam * emaEval lam σ t + (1 - lam) * (σ (t + 1)).reception

/-- **Evaluator Class 2b (Closed-Form Exponentially Recency-Discounted Sum)**:
`recencySumEval lam σ T = (1 - lam) * ∑ t ∈ Finset.range (T + 1), lam ^ (T - t) * (σ t).reception`. -/
def recencySumEval (lam : ℚ) (σ : ℕ → LifeState) (T : ℕ) : ℚ :=
  (1 - lam) * ∑ t ∈ Finset.range (T + 1), lam ^ (T - t) * (σ t).reception

/-- **Evaluator Class 3a (Non-Markovian Whole-History Reception Anchor)**:
Holds at horizon `T` if and only if genuine reception occurred at some step `t ≤ T`. -/
def HasGenuineReceptionAnchor (σ : ℕ → LifeState) (T : ℕ) : Prop :=
  ∃ t ≤ T, GenuineReception (σ t)

/-- **Evaluator Class 3b (Non-Markovian Whole-Life Relational Peak Functional)**:
Preserves the highest genuine reception level realized at any step `t ≤ T`, avoiding both
recency erasure and length-sensitive additive tally inflation. -/
def wholeLifePeakReception (σ : ℕ → LifeState) : ℕ → ℚ
  | 0 => (σ 0).reception
  | t + 1 => max (wholeLifePeakReception σ t) (σ (t + 1)).reception

/-- Additive cumulative reception tally across `0 .. T` (length-sensitive sum). -/
def additiveReceptionTally (σ : ℕ → LifeState) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (T + 1), (σ t).reception

/-- Additive cumulative mechanical-activity tally across `0 .. T`. -/
def additiveMechanicalTally (σ : ℕ → LifeState) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (T + 1), (σ t).mechanicalActivity

/-! ### Part II, Result 1: Markovian Blindness -/

/-- **Part II, Main Theorem 1 (Markovian Blindness)**:
Every terminal-state (Markovian) evaluator `E` into any codomain `α` assigns the exact same
verdict to an early-reception-then-obscured trajectory `σ_early` and a never-received
trajectory `σ_never` whenever they share the same terminal state `σ_early T = σ_never T`. -/
theorem every_markovian_evaluator_equates_obscured_reception_with_never_received
    {α : Type*} (E : (ℕ → LifeState) → ℕ → α) (hM : IsMarkovianEvaluator E)
    (σ_early σ_never : ℕ → LifeState) (T : ℕ)
    (hEq : σ_early T = σ_never T) :
    E σ_early T = E σ_never T := by
  obtain ⟨f, hf⟩ := hM
  haveI : Nonempty α := ⟨E σ_early T⟩
  exact (DDF.Foundations.ModalAndOntology.factors_through_fun_iff
    (obs := fun σ : ℕ → LifeState => σ T) (target := fun σ => E σ T)).mp
    ⟨f, fun σ => (hf σ T).symm⟩ σ_early σ_never hEq

/-- Explicit separation witness for Markovian blindness: for any horizon `T₀`, any suffix
length `k ≥ 1`, any trajectory `σ` carrying an early genuine reception anchor by `T₀`, and
any zero-reception terminal state `s_obs` (such as unrecallable `obscuredState`), the
obscured continuation `σ_early := withObscurationStateAfter σ T₀ s_obs` retains its genuine
reception anchor while `σ_never := constantTrajectory s_obs` has none, yet EVERY Markovian
evaluator equates them identically at `T₀ + k`. -/
theorem markovian_evaluator_blind_to_early_reception_before_obscuration
    {α : Type*} (E : (ℕ → LifeState) → ℕ → α) (hM : IsMarkovianEvaluator E)
    (σ : ℕ → LifeState) (T₀ k : ℕ) (hk : 1 ≤ k)
    (hanc : HasGenuineReceptionAnchor σ T₀)
    (s_obs : LifeState) (hobs : s_obs.reception = 0) :
    let σ_early := withObscurationStateAfter σ T₀ s_obs
    let σ_never := constantTrajectory s_obs
    HasGenuineReceptionAnchor σ_early (T₀ + k) ∧
    ¬ HasGenuineReceptionAnchor σ_never (T₀ + k) ∧
    σ_early (T₀ + k) = σ_never (T₀ + k) ∧
    E σ_early (T₀ + k) = E σ_never (T₀ + k) := by
  dsimp only
  have hgt : T₀ < T₀ + k := by omega
  have hterm : withObscurationStateAfter σ T₀ s_obs (T₀ + k) = constantTrajectory s_obs (T₀ + k) :=
    withObscurationStateAfter_gt σ T₀ s_obs hgt
  refine ⟨?_, ?_, hterm,
    every_markovian_evaluator_equates_obscured_reception_with_never_received E hM _ _ (T₀ + k)
      hterm⟩
  · obtain ⟨t, ht, hrec⟩ := hanc
    refine ⟨t, by omega, ?_⟩
    rw [withObscurationStateAfter_le σ T₀ s_obs ht]
    exact hrec
  · rintro ⟨_, _, hrec⟩
    dsimp only [GenuineReception, constantTrajectory] at hrec
    linarith

/-- No Markovian evaluator into any codomain `α` together with any decision predicate `P` can
separate `HasGenuineReceptionAnchor` at any horizon `T ≥ 1`. -/
theorem no_markovian_evaluator_separates_reception_anchor
    {α : Type*} (T : ℕ) (hT : 1 ≤ T) :
    ¬ ∃ (E : (ℕ → LifeState) → ℕ → α) (P : α → Prop),
      IsMarkovianEvaluator E ∧
      ∀ σ : ℕ → LifeState, P (E σ T) ↔ HasGenuineReceptionAnchor σ T := by
  rintro ⟨E, P, ⟨f, hf⟩, hSep⟩
  let σ_early := withObscurationAfter (constantTrajectory genuineState) 0
  let σ_never := constantTrajectory obscuredState
  have hterm : σ_early T = σ_never T :=
    withObscurationStateAfter_gt (constantTrajectory genuineState) 0 obscuredState (by omega)
  have hanc : HasGenuineReceptionAnchor σ_early T := by
    refine ⟨0, Nat.zero_le T, ?_⟩
    change (withObscurationStateAfter (constantTrajectory genuineState) 0 obscuredState 0).reception = 1
    rw [withObscurationStateAfter_le (constantTrajectory genuineState) 0 obscuredState (Nat.le_refl 0)]
    rfl
  have hnotanc : ¬ HasGenuineReceptionAnchor σ_never T := by
    rintro ⟨_, _, hrec⟩
    change (0 : ℚ) = 1 at hrec
    norm_num at hrec
  exact DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation
    (obs := fun σ : ℕ → LifeState => σ T)
    (P := fun σ => HasGenuineReceptionAnchor σ T)
    hterm hanc hnotanc
    ⟨fun s => P (f s), fun σ => by dsimp only; rw [← hf σ T]; exact hSep σ⟩

/-- Sharp horizon boundary (`T = 0`): at single-step horizon `T = 0`, the terminal state IS
the entire history, so the Markovian evaluator `fun σ T => (σ T).reception` separates
`HasGenuineReceptionAnchor σ 0`. Hence `1 ≤ T` is exact for Markovian impossibility. -/
theorem markovian_separates_reception_anchor_at_zero :
    ∃ (E : (ℕ → LifeState) → ℕ → ℚ) (P : ℚ → Prop),
      IsMarkovianEvaluator E ∧
      ∀ σ : ℕ → LifeState, P (E σ 0) ↔ HasGenuineReceptionAnchor σ 0 := by
  refine ⟨fun σ T => (σ T).reception, fun r => r = 1, ⟨fun s => s.reception, fun _ _ => rfl⟩,
    fun σ => ?_⟩
  constructor
  · intro h
    exact ⟨0, le_rfl, h⟩
  · rintro ⟨t, ht, hrec⟩
    have ht0 : t = 0 := by omega
    rwa [ht0] at hrec

/-! ### Part II, Result 2: Exact Exponential Recency Decay and Misclassification Horizon -/

/-- Exact bridge identity connecting the recursive normalized EMA `emaEval` and the
closed-form discounted sum `recencySumEval`:
`emaEval lam σ T = lam ^ (T + 1) * (σ 0).reception + recencySumEval lam σ T`. -/
theorem emaEval_eq_init_decay_add_recencySumEval (lam : ℚ) (σ : ℕ → LifeState) (T : ℕ) :
    emaEval lam σ T =
      lam ^ (T + 1) * (σ 0).reception + recencySumEval lam σ T := by
  induction T with
  | zero =>
    dsimp only [emaEval, recencySumEval]
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, Nat.sub_self, pow_zero, one_mul, pow_one]
    ring
  | succ T ih =>
    dsimp only [recencySumEval] at ih ⊢
    change lam * emaEval lam σ T + (1 - lam) * (σ (T + 1)).reception = _
    rw [Finset.sum_range_succ, ih]
    have hlast : lam ^ (T + 1 - (T + 1)) * (σ (T + 1)).reception = (σ (T + 1)).reception := by
      rw [Nat.sub_self, pow_zero, one_mul]
    have hshift :
        lam * ∑ t ∈ Finset.range (T + 1), lam ^ (T - t) * (σ t).reception =
          ∑ t ∈ Finset.range (T + 1), lam ^ (T + 1 - t) * (σ t).reception := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < T + 1 := Finset.mem_range.mp ht
      have hexp : T - t + 1 = T + 1 - t := by omega
      calc
        lam * (lam ^ (T - t) * (σ t).reception)
            = (lam ^ (T - t) * lam) * (σ t).reception := by ring
        _ = lam ^ (T - t + 1) * (σ t).reception := by rw [← pow_succ lam (T - t)]
        _ = lam ^ (T + 1 - t) * (σ t).reception := by rw [hexp]
    rw [hlast]
    calc
      lam * (lam ^ (T + 1) * (σ 0).reception +
          (1 - lam) * ∑ t ∈ Finset.range (T + 1), lam ^ (T - t) * (σ t).reception) +
          (1 - lam) * (σ (T + 1)).reception
          = (lam ^ (T + 1) * lam) * (σ 0).reception +
            (1 - lam) * (lam * ∑ t ∈ Finset.range (T + 1), lam ^ (T - t) * (σ t).reception) +
            (1 - lam) * (σ (T + 1)).reception := by ring
      _ = lam ^ (T + 1 + 1) * (σ 0).reception +
            (1 - lam) * ∑ t ∈ Finset.range (T + 1), lam ^ (T + 1 - t) * (σ t).reception +
            (1 - lam) * (σ (T + 1)).reception := by
            rw [← pow_succ lam (T + 1), hshift]
      _ = lam ^ (T + 1 + 1) * (σ 0).reception +
            (1 - lam) * ((∑ t ∈ Finset.range (T + 1), lam ^ (T + 1 - t) * (σ t).reception) +
              (σ (T + 1)).reception) := by ring

/-- Convex-hull invariance of `emaEval`: whenever `lam ∈ [0, 1]` and all step receptions
through horizon `T` lie in `[0, 1]`, `emaEval lam σ T ∈ [0, 1]`. -/
theorem emaEval_bounds {lam : ℚ} {σ : ℕ → LifeState} {T : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hvalid : ValidReception σ T) :
    0 ≤ emaEval lam σ T ∧ emaEval lam σ T ≤ 1 := by
  induction T with
  | zero =>
    exact hvalid 0 le_rfl
  | succ T ih =>
    have hprev : ValidReception σ T := fun t ht => hvalid t (Nat.le_succ_of_le ht)
    obtain ⟨hlo, hhi⟩ := ih hprev
    obtain ⟨hr0, hr1⟩ := hvalid (T + 1) le_rfl
    have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    change 0 ≤ lam * emaEval lam σ T + (1 - lam) * (σ (T + 1)).reception ∧
      lam * emaEval lam σ T + (1 - lam) * (σ (T + 1)).reception ≤ 1
    constructor
    · have h1 : 0 ≤ lam * emaEval lam σ T := mul_nonneg hlam0 hlo
      have h2 : 0 ≤ (1 - lam) * (σ (T + 1)).reception := mul_nonneg h1m hr0
      linarith
    · have h1 : lam * emaEval lam σ T ≤ lam * 1 := mul_le_mul_of_nonneg_left hhi hlam0
      have h2 : (1 - lam) * (σ (T + 1)).reception ≤ (1 - lam) * 1 :=
        mul_le_mul_of_nonneg_left hr1 h1m
      linarith

/-- On any constant trajectory, normalized EMA equals the constant reception value at every
horizon `T`. -/
theorem emaEval_constant (lam : ℚ) (s : LifeState) (T : ℕ) :
    emaEval lam (constantTrajectory s) T = s.reception := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change lam * emaEval lam (constantTrajectory s) T + (1 - lam) * s.reception = s.reception
    rw [ih]
    ring

theorem recencySumEval_nonneg {lam : ℚ} {σ : ℕ → LifeState} {T : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hvalid : ValidReception σ T) :
    0 ≤ recencySumEval lam σ T := by
  dsimp only [recencySumEval]
  apply mul_nonneg (sub_nonneg.mpr hlam1)
  apply Finset.sum_nonneg
  intro t ht
  have hle : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  exact mul_nonneg (pow_nonneg hlam0 _) (hvalid t hle).1

theorem recencySumEval_le_emaEval {lam : ℚ} {σ : ℕ → LifeState} (T : ℕ)
    (hlam0 : 0 ≤ lam) (hr0 : 0 ≤ (σ 0).reception) :
    recencySumEval lam σ T ≤ emaEval lam σ T := by
  have hbridge := emaEval_eq_init_decay_add_recencySumEval lam σ T
  have hterm : 0 ≤ lam ^ (T + 1) * (σ 0).reception := mul_nonneg (pow_nonneg hlam0 _) hr0
  linarith

theorem recencySumEval_bounds {lam : ℚ} {σ : ℕ → LifeState} {T : ℕ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hvalid : ValidReception σ T) :
    0 ≤ recencySumEval lam σ T ∧ recencySumEval lam σ T ≤ 1 := by
  exact ⟨recencySumEval_nonneg hlam0 hlam1 hvalid,
    le_trans (recencySumEval_le_emaEval T hlam0 (hvalid 0 (Nat.zero_le T)).1)
      (emaEval_bounds hlam0 hlam1 hvalid).2⟩

/-- Exact geometric decay of `emaEval` during a `k`-step obscuration suffix (`r_t = 0` on
`(T₀, T₀ + k]`): `emaEval lam σ (T₀ + k) = lam ^ k * emaEval lam σ T₀`. -/
theorem emaEval_obscuration_suffix_exact
    (lam : ℚ) (σ : ℕ → LifeState) (T₀ k : ℕ)
    (hsuf : HasObscurationSuffix σ T₀ k) :
    emaEval lam σ (T₀ + k) = lam ^ k * emaEval lam σ T₀ := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
  | succ k ih =>
    have hsuf' : HasObscurationSuffix σ T₀ k :=
      fun t hgt hle => hsuf t hgt (Nat.le_succ_of_le hle)
    have hzero : (σ (T₀ + k + 1)).reception = 0 :=
      hsuf (T₀ + k + 1) (by omega) (by omega)
    have hstep : emaEval lam σ (T₀ + (k + 1)) =
        lam * emaEval lam σ (T₀ + k) + (1 - lam) * (σ (T₀ + k + 1)).reception := by
      rw [← Nat.add_assoc]
      rfl
    rw [hstep, hzero, ih hsuf', pow_succ lam k]
    ring

/-- Exact geometric decay of `recencySumEval` during a `k`-step obscuration suffix:
`recencySumEval lam σ (T₀ + k) = lam ^ k * recencySumEval lam σ T₀`. -/
theorem recencySumEval_obscuration_suffix_exact
    (lam : ℚ) (σ : ℕ → LifeState) (T₀ k : ℕ)
    (hsuf : HasObscurationSuffix σ T₀ k) :
    recencySumEval lam σ (T₀ + k) = lam ^ k * recencySumEval lam σ T₀ := by
  have h1 := emaEval_eq_init_decay_add_recencySumEval lam σ (T₀ + k)
  have h2 := emaEval_eq_init_decay_add_recencySumEval lam σ T₀
  have hema := emaEval_obscuration_suffix_exact lam σ T₀ k hsuf
  have hpow : lam ^ (T₀ + k + 1) = lam ^ k * lam ^ (T₀ + 1) := by
    have hexp : T₀ + k + 1 = k + (T₀ + 1) := by omega
    rw [hexp, pow_add]
  rw [hema, h2, hpow] at h1
  have hdist :
      lam ^ k * (lam ^ (T₀ + 1) * (σ 0).reception + recencySumEval lam σ T₀) =
        lam ^ k * lam ^ (T₀ + 1) * (σ 0).reception + lam ^ k * recencySumEval lam σ T₀ := by
    ring
  rw [hdist] at h1
  linarith

/-- **Part II, Main Theorem 2 (Exact Exponential Recency Misclassification Horizon)**:
For ANY decay factor `lam ∈ (0, 1)` and ANY acceptance threshold `τ ∈ (0, 1]`, there exists a
finite positive obscuration horizon `kStar > 0` (independent of trajectory length `T₀` and
independent of how long genuine reception lasted before `T₀`) such that for EVERY trajectory
`σ` with `ValidReception σ T₀` and a `k`-step late-life obscuration suffix `(T₀, T₀ + k]`:
1. Both `emaEval` and `recencySumEval` obey exact geometric decay `E_{T₀ + k} = lam ^ k * E_{T₀}`
   and satisfy `E_{T₀ + k} ≤ lam ^ k`;
2. Whenever `k ≥ kStar`, both `emaEval lam σ (T₀ + k) < τ` and
   `recencySumEval lam σ (T₀ + k) < τ`. -/
theorem exponential_recency_drops_below_any_threshold_after_obscuration_horizon
    {lam τ : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ kStar : ℕ, 0 < kStar ∧
      (∀ (σ : ℕ → LifeState) (T₀ k : ℕ),
        ValidReception σ T₀ →
        HasObscurationSuffix σ T₀ k →
        emaEval lam σ (T₀ + k) = lam ^ k * emaEval lam σ T₀ ∧
        emaEval lam σ (T₀ + k) ≤ lam ^ k ∧
        recencySumEval lam σ (T₀ + k) = lam ^ k * recencySumEval lam σ T₀ ∧
        recencySumEval lam σ (T₀ + k) ≤ lam ^ k) ∧
      (∀ (σ : ℕ → LifeState) (T₀ k : ℕ),
        ValidReception σ T₀ →
        HasObscurationSuffix σ T₀ k →
        kStar ≤ k →
        emaEval lam σ (T₀ + k) < τ ∧
        recencySumEval lam σ (T₀ + k) < τ) := by
  obtain ⟨kStar, hkStar⟩ := exists_pow_lt_of_lt_one hτ0 hlam1
  have hkStar_pos : 0 < kStar := by
    by_contra h0
    have hk0 : kStar = 0 := by omega
    rw [hk0, pow_zero] at hkStar
    linarith
  have hdecay :
      ∀ (σ : ℕ → LifeState) (T₀ k : ℕ),
        ValidReception σ T₀ →
        HasObscurationSuffix σ T₀ k →
        emaEval lam σ (T₀ + k) = lam ^ k * emaEval lam σ T₀ ∧
        emaEval lam σ (T₀ + k) ≤ lam ^ k ∧
        recencySumEval lam σ (T₀ + k) = lam ^ k * recencySumEval lam σ T₀ ∧
        recencySumEval lam σ (T₀ + k) ≤ lam ^ k := by
    intro σ T₀ k hvalid hsuf
    have hema_eq := emaEval_obscuration_suffix_exact lam σ T₀ k hsuf
    have hema_hi := (emaEval_bounds hlam0.le hlam1.le hvalid).2
    have hema_le : emaEval lam σ (T₀ + k) ≤ lam ^ k := by
      rw [hema_eq]
      have hm := mul_le_mul_of_nonneg_left hema_hi (pow_nonneg hlam0.le k)
      rwa [mul_one] at hm
    have hsum_eq := recencySumEval_obscuration_suffix_exact lam σ T₀ k hsuf
    have hsum_hi := (recencySumEval_bounds hlam0.le hlam1.le hvalid).2
    have hsum_le : recencySumEval lam σ (T₀ + k) ≤ lam ^ k := by
      rw [hsum_eq]
      have hm := mul_le_mul_of_nonneg_left hsum_hi (pow_nonneg hlam0.le k)
      rwa [mul_one] at hm
    exact ⟨hema_eq, hema_le, hsum_eq, hsum_le⟩
  refine ⟨kStar, hkStar_pos, hdecay, ?_⟩
  intro σ T₀ k hvalid hsuf hk
  obtain ⟨_, hema_le, _, hsum_le⟩ := hdecay σ T₀ k hvalid hsuf
  have hpow_le : lam ^ k ≤ lam ^ kStar := pow_le_pow_of_le_one hlam0.le hlam1.le hk
  have hpow_lt : lam ^ k < τ := lt_of_le_of_lt hpow_le hkStar
  exact ⟨lt_of_le_of_lt hema_le hpow_lt, lt_of_le_of_lt hsum_le hpow_lt⟩

/-- Direct misclassification corollary: even after an arbitrarily long initial epoch `0 .. T₀`
of uninterrupted genuine reception (`emaEval lam σ T₀ = 1`), once unrecallable late-life
obscuration (`obscuredState`) lasts at least `kStar` steps, BOTH `emaEval` and `recencySumEval`
drop strictly below `τ`, misclassifying a genuinely anchored life. -/
theorem every_exponential_recency_evaluator_misclassifies_obscured_reception
    {lam τ : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (T₀ : ℕ) :
    let σ := withObscurationAfter (constantTrajectory genuineState) T₀
    ∃ kStar : ℕ, 0 < kStar ∧
      emaEval lam σ T₀ = 1 ∧
      ∀ k : ℕ, kStar ≤ k →
        HasGenuineReceptionAnchor σ (T₀ + k) ∧
        emaEval lam σ (T₀ + k) < τ ∧
        recencySumEval lam σ (T₀ + k) < τ := by
  dsimp only
  let σ := withObscurationAfter (constantTrajectory genuineState) T₀
  have hvalid : ValidReception σ T₀ := by
    intro t ht
    have hEq : σ t = genuineState :=
      withObscurationStateAfter_le (constantTrajectory genuineState) T₀ obscuredState ht
    rw [hEq]
    simp only [genuineState]
    exact ⟨by norm_num, by norm_num⟩
  have hema_agree : ∀ t ≤ T₀, emaEval lam σ t = emaEval lam (constantTrajectory genuineState) t := by
    intro t
    induction t with
    | zero =>
      intro ht
      change (withObscurationStateAfter (constantTrajectory genuineState) T₀ obscuredState 0).reception =
        (constantTrajectory genuineState 0).reception
      rw [withObscurationStateAfter_le (constantTrajectory genuineState) T₀ obscuredState ht]
    | succ t ih =>
      intro ht
      have hprev : t ≤ T₀ := by omega
      change lam * emaEval lam σ t +
          (1 - lam) *
            (withObscurationStateAfter (constantTrajectory genuineState) T₀ obscuredState
              (t + 1)).reception =
        lam * emaEval lam (constantTrajectory genuineState) t +
          (1 - lam) * (constantTrajectory genuineState (t + 1)).reception
      rw [ih hprev,
        withObscurationStateAfter_le (constantTrajectory genuineState) T₀ obscuredState ht]
  have hE0 : emaEval lam σ T₀ = 1 := by
    rw [hema_agree T₀ le_rfl, emaEval_constant]
    rfl
  obtain ⟨kStar, hkStar_pos, _, hdrop⟩ :=
    exponential_recency_drops_below_any_threshold_after_obscuration_horizon hlam0 hlam1 hτ0 hτ1
  refine ⟨kStar, hkStar_pos, hE0, fun k hk => ?_⟩
  have hsuf : HasObscurationSuffix σ T₀ k :=
    withObscurationStateAfter_hasSuffix (constantTrajectory genuineState) T₀
      (s_obs := obscuredState) rfl k
  obtain ⟨hema_lt, hsum_lt⟩ := hdrop σ T₀ k hvalid hsuf hk
  have hanc : HasGenuineReceptionAnchor σ (T₀ + k) := by
    refine ⟨0, Nat.zero_le (T₀ + k), ?_⟩
    change (withObscurationStateAfter (constantTrajectory genuineState) T₀ obscuredState 0).reception = 1
    rw [withObscurationStateAfter_le (constantTrajectory genuineState) T₀ obscuredState
      (Nat.zero_le T₀)]
    rfl
  exact ⟨hanc, hema_lt, hsum_lt⟩

/-- Endpoint boundary behavior of `emaEval`:
- At `lam = 0`, `emaEval 0 σ T = (σ T).reception` collapses into a Markovian terminal-state
  evaluator.
- At `lam = 1`, `emaEval 1 σ T = (σ 0).reception` freezes permanently at step `0` and is
  completely blind to genuine reception occurring at any step `t ≥ 1`. -/
theorem emaEval_boundary_endpoints (σ : ℕ → LifeState) (T : ℕ) :
    emaEval 0 σ T = (σ T).reception ∧
    emaEval 1 σ T = (σ 0).reception := by
  constructor
  · cases T with
    | zero => rfl
    | succ T =>
      change 0 * emaEval 0 σ T + (1 - 0) * (σ (T + 1)).reception = (σ (T + 1)).reception
      ring
  · induction T with
    | zero => rfl
    | succ T ih =>
      change 1 * emaEval 1 σ T + (1 - 1) * (σ (T + 1)).reception = (σ 0).reception
      rw [ih]
      ring

/-! ### Part II, Result 3: Whole-Life Anchor Preservation Without Merit-Tally Collapse -/

theorem wholeLifePeakReception_mono (σ : ℕ → LifeState) {T₁ T₂ : ℕ} (hle : T₁ ≤ T₂) :
    wholeLifePeakReception σ T₁ ≤ wholeLifePeakReception σ T₂ := by
  induction T₂ with
  | zero =>
    have h0 : T₁ = 0 := by omega
    subst h0
    exact le_rfl
  | succ T₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt))
        (le_max_left (wholeLifePeakReception σ T₂) (σ (T₂ + 1)).reception)

theorem le_wholeLifePeakReception (σ : ℕ → LifeState) {t T : ℕ} (ht : t ≤ T) :
    (σ t).reception ≤ wholeLifePeakReception σ T := by
  induction T with
  | zero =>
    have h0 : t = 0 := by omega
    subst h0
    exact le_rfl
  | succ T ih =>
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_max_right (wholeLifePeakReception σ T) (σ (T + 1)).reception
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt))
        (le_max_left (wholeLifePeakReception σ T) (σ (T + 1)).reception)

theorem wholeLifePeakReception_attained (σ : ℕ → LifeState) (T : ℕ) :
    ∃ t ≤ T, wholeLifePeakReception σ T = (σ t).reception := by
  induction T with
  | zero =>
    exact ⟨0, le_rfl, rfl⟩
  | succ T ih =>
    obtain ⟨t, ht, heq⟩ := ih
    rcases le_total (wholeLifePeakReception σ T) (σ (T + 1)).reception with hle | hge
    · refine ⟨T + 1, le_rfl, ?_⟩
      change max (wholeLifePeakReception σ T) (σ (T + 1)).reception = (σ (T + 1)).reception
      exact max_eq_right hle
    · refine ⟨t, Nat.le_succ_of_le ht, ?_⟩
      change max (wholeLifePeakReception σ T) (σ (T + 1)).reception = (σ t).reception
      rw [max_eq_left hge, heq]

theorem wholeLifePeakReception_bounds {σ : ℕ → LifeState} {T : ℕ}
    (hvalid : ValidReception σ T) :
    0 ≤ wholeLifePeakReception σ T ∧ wholeLifePeakReception σ T ≤ 1 := by
  obtain ⟨t, ht, heq⟩ := wholeLifePeakReception_attained σ T
  rw [heq]
  exact hvalid t ht

/-- Under `ValidReception σ T`, `wholeLifePeakReception σ T = 1` holds if and only if
`HasGenuineReceptionAnchor σ T`. -/
theorem wholeLifePeakReception_eq_one_iff_anchor {σ : ℕ → LifeState} {T : ℕ}
    (hvalid : ValidReception σ T) :
    wholeLifePeakReception σ T = 1 ↔ HasGenuineReceptionAnchor σ T := by
  constructor
  · intro h1
    obtain ⟨t, ht, heq⟩ := wholeLifePeakReception_attained σ T
    exact ⟨t, ht, by dsimp only [GenuineReception]; linarith⟩
  · rintro ⟨t, ht, hrec⟩
    have hle := le_wholeLifePeakReception σ ht
    have hhi := (wholeLifePeakReception_bounds hvalid).2
    dsimp only [GenuineReception] at hrec
    linarith

theorem wholeLifePeakReception_constant (s : LifeState) (T : ℕ) :
    wholeLifePeakReception (constantTrajectory s) T = s.reception := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change max (wholeLifePeakReception (constantTrajectory s) T) s.reception = s.reception
    rw [ih]
    exact max_eq_left le_rfl

/-- Exact invariance of `wholeLifePeakReception` under arbitrarily long zero-reception
obscuration suffixes. -/
theorem wholeLifePeakReception_invariant_under_obscuration
    {σ : ℕ → LifeState} {T₀ k : ℕ}
    (hnonneg : 0 ≤ wholeLifePeakReception σ T₀)
    (hsuf : HasObscurationSuffix σ T₀ k) :
    wholeLifePeakReception σ (T₀ + k) = wholeLifePeakReception σ T₀ := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
  | succ k ih =>
    have hsuf' : HasObscurationSuffix σ T₀ k :=
      fun t hgt hle => hsuf t hgt (Nat.le_succ_of_le hle)
    have hzero : (σ (T₀ + k + 1)).reception = 0 :=
      hsuf (T₀ + k + 1) (by omega) (by omega)
    have hstep : wholeLifePeakReception σ (T₀ + (k + 1)) =
        max (wholeLifePeakReception σ (T₀ + k)) (σ (T₀ + k + 1)).reception := by
      rw [← Nat.add_assoc]
      rfl
    rw [hstep, hzero, ih hsuf', max_eq_left hnonneg]

/-- Exact invariance of `HasGenuineReceptionAnchor` under arbitrarily long zero-reception
obscuration suffixes. -/
theorem hasGenuineReceptionAnchor_invariant_under_obscuration
    {σ : ℕ → LifeState} {T₀ k : ℕ}
    (hsuf : HasObscurationSuffix σ T₀ k) :
    HasGenuineReceptionAnchor σ (T₀ + k) ↔ HasGenuineReceptionAnchor σ T₀ := by
  constructor
  · rintro ⟨t, ht, hrec⟩
    by_cases hle : t ≤ T₀
    · exact ⟨t, hle, hrec⟩
    · have hzero := hsuf t (by omega) ht
      dsimp only [GenuineReception] at hrec
      linarith
  · rintro ⟨t, ht, hrec⟩
    exact ⟨t, by omega, hrec⟩

theorem additiveReceptionTally_constant (s : LifeState) (T : ℕ) :
    additiveReceptionTally (constantTrajectory s) T = ((T + 1 : ℕ) : ℚ) * s.reception := by
  dsimp only [additiveReceptionTally, constantTrajectory]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem additiveMechanicalTally_constant (s : LifeState) (T : ℕ) :
    additiveMechanicalTally (constantTrajectory s) T =
      ((T + 1 : ℕ) : ℚ) * s.mechanicalActivity := by
  dsimp only [additiveMechanicalTally, constantTrajectory]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Short genuinely anchored life (evaluated at horizon `T = 0`, 1 step total). -/
def shortAnchoredLife : ℕ → LifeState :=
  constantTrajectory genuineState

/-- Long genuinely anchored life (evaluated at horizon `T = 999`, 1000 steps total). -/
def longAnchoredLife : ℕ → LifeState :=
  constantTrajectory genuineState

/-- Long zero-reception mechanical life (evaluated at horizon `T = 999`, 1000 mechanical
steps with `reception = 0` throughout). -/
def longMechanicalZeroLife : ℕ → LifeState :=
  constantTrajectory (mechanicalZeroState 1)

/-- **Part II, Main Theorem 3 (Non-Markovian Whole-Life Anchor Preservation Without
Merit-Tally Collapse)**:
1. **Arbitrary late-life obscuration invariance (including unrecallable dementia states)**:
   For any trajectory `σ` with `ValidReception σ T₀` and an early genuine reception anchor
   by `T₀`, appending an arbitrarily long unrecallable obscuration suffix (`withObscurationAfter`,
   where every suffix step has `recallable = false` and `reception = 0`) preserves BOTH
   `HasGenuineReceptionAnchor` AND full standing `wholeLifePeakReception = 1` for EVERY
   suffix length `k : ℕ`.
2. **Rejection of additive merit-tally collapse**:
   - A 1-step genuinely anchored life (`shortAnchoredLife` at `T = 0`) achieves the exact
     same full standing (`1`) as a 1000-step genuinely anchored life (`longAnchoredLife` at
     `T = 999`), even though their additive tallies differ by a factor of `1000` (`1` vs `1000`).
   - A 1000-step zero-reception mechanical life (`longMechanicalZeroLife` at `T = 999`) has
     mechanical tally `1000 > 1`, yet fails `HasGenuineReceptionAnchor` and scores strictly
     lower whole-life standing (`0 < 1`) than the 1-step genuinely anchored life. -/
theorem whole_life_anchor_preserves_early_reception_and_rejects_additive_tally :
    (∀ (σ : ℕ → LifeState) (T₀ k : ℕ),
      ValidReception σ T₀ →
      HasGenuineReceptionAnchor σ T₀ →
      HasGenuineReceptionAnchor (withObscurationAfter σ T₀) (T₀ + k) ∧
      wholeLifePeakReception (withObscurationAfter σ T₀) (T₀ + k) = 1 ∧
      (∀ j : ℕ, 1 ≤ j →
        (withObscurationAfter σ T₀ (T₀ + j)).recallable = false ∧
        (withObscurationAfter σ T₀ (T₀ + j)).reception = 0)) ∧
    (HasGenuineReceptionAnchor shortAnchoredLife 0 ∧
      HasGenuineReceptionAnchor longAnchoredLife 999 ∧
      wholeLifePeakReception shortAnchoredLife 0 = wholeLifePeakReception longAnchoredLife 999 ∧
      wholeLifePeakReception shortAnchoredLife 0 = 1 ∧
      additiveReceptionTally shortAnchoredLife 0 = 1 ∧
      additiveReceptionTally longAnchoredLife 999 = 1000 ∧
      additiveMechanicalTally shortAnchoredLife 0 = 1 ∧
      additiveMechanicalTally longAnchoredLife 999 = 1000) ∧
    (¬ HasGenuineReceptionAnchor longMechanicalZeroLife 999 ∧
      wholeLifePeakReception longMechanicalZeroLife 999 = 0 ∧
      additiveMechanicalTally longMechanicalZeroLife 999 = 1000 ∧
      additiveMechanicalTally shortAnchoredLife 0 <
        additiveMechanicalTally longMechanicalZeroLife 999 ∧
      wholeLifePeakReception longMechanicalZeroLife 999 <
        wholeLifePeakReception shortAnchoredLife 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ T₀ k hvalid hanc
    let σ_obs := withObscurationAfter σ T₀
    have hvalid_obs : ValidReception σ_obs (T₀ + k) :=
      withObscurationStateAfter_validReception hvalid (s_obs := obscuredState) rfl k
    have hsuf : HasObscurationSuffix σ_obs T₀ k :=
      withObscurationStateAfter_hasSuffix σ T₀ (s_obs := obscuredState) rfl k
    have hanc0 : HasGenuineReceptionAnchor σ_obs T₀ := by
      obtain ⟨t, ht, hrec⟩ := hanc
      refine ⟨t, ht, ?_⟩
      change (withObscurationStateAfter σ T₀ obscuredState t).reception = 1
      rw [withObscurationStateAfter_le σ T₀ obscuredState ht]
      exact hrec
    have hanck : HasGenuineReceptionAnchor σ_obs (T₀ + k) :=
      (hasGenuineReceptionAnchor_invariant_under_obscuration hsuf).mpr hanc0
    have hpeak : wholeLifePeakReception σ_obs (T₀ + k) = 1 :=
      (wholeLifePeakReception_eq_one_iff_anchor hvalid_obs).mpr hanck
    have hdem : ∀ j : ℕ, 1 ≤ j →
        (σ_obs (T₀ + j)).recallable = false ∧ (σ_obs (T₀ + j)).reception = 0 := by
      intro j hj
      change (withObscurationStateAfter σ T₀ obscuredState (T₀ + j)).recallable = false ∧
        (withObscurationStateAfter σ T₀ obscuredState (T₀ + j)).reception = 0
      have hgt : T₀ < T₀ + j := by omega
      rw [withObscurationStateAfter_gt σ T₀ obscuredState hgt]
      exact ⟨rfl, rfl⟩
    exact ⟨hanck, hpeak, hdem⟩
  · have hshort_anc : HasGenuineReceptionAnchor shortAnchoredLife 0 := ⟨0, le_rfl, rfl⟩
    have hlong_anc : HasGenuineReceptionAnchor longAnchoredLife 999 := ⟨0, Nat.zero_le 999, rfl⟩
    have hshort_peak : wholeLifePeakReception shortAnchoredLife 0 = 1 :=
      wholeLifePeakReception_constant genuineState 0
    have hlong_peak : wholeLifePeakReception longAnchoredLife 999 = 1 :=
      wholeLifePeakReception_constant genuineState 999
    have hshort_rt : additiveReceptionTally shortAnchoredLife 0 = 1 := by
      dsimp only [shortAnchoredLife]
      rw [additiveReceptionTally_constant]
      simp only [genuineState]
      norm_num
    have hlong_rt : additiveReceptionTally longAnchoredLife 999 = 1000 := by
      dsimp only [longAnchoredLife]
      rw [additiveReceptionTally_constant]
      simp only [genuineState]
      norm_num
    have hshort_mt : additiveMechanicalTally shortAnchoredLife 0 = 1 := by
      dsimp only [shortAnchoredLife]
      rw [additiveMechanicalTally_constant]
      simp only [genuineState]
      norm_num
    have hlong_mt : additiveMechanicalTally longAnchoredLife 999 = 1000 := by
      dsimp only [longAnchoredLife]
      rw [additiveMechanicalTally_constant]
      simp only [genuineState]
      norm_num
    exact ⟨hshort_anc, hlong_anc, by rw [hshort_peak, hlong_peak], hshort_peak, hshort_rt,
      hlong_rt, hshort_mt, hlong_mt⟩
  · have hmech_no_anc : ¬ HasGenuineReceptionAnchor longMechanicalZeroLife 999 := by
      rintro ⟨_, _, hrec⟩
      change (0 : ℚ) = 1 at hrec
      norm_num at hrec
    have hmech_peak : wholeLifePeakReception longMechanicalZeroLife 999 = 0 :=
      wholeLifePeakReception_constant (mechanicalZeroState 1) 999
    have hshort_peak : wholeLifePeakReception shortAnchoredLife 0 = 1 :=
      wholeLifePeakReception_constant genuineState 0
    have hshort_mt : additiveMechanicalTally shortAnchoredLife 0 = 1 := by
      dsimp only [shortAnchoredLife]
      rw [additiveMechanicalTally_constant]
      simp only [genuineState]
      norm_num
    have hmech_mt : additiveMechanicalTally longMechanicalZeroLife 999 = 1000 := by
      dsimp only [longMechanicalZeroLife]
      rw [additiveMechanicalTally_constant]
      simp only [mechanicalZeroState]
      norm_num
    exact ⟨hmech_no_anc, hmech_peak, hmech_mt, by linarith, by linarith⟩

/-- **Unconditional Impossibility of Additive Tally Characterization**:
No threshold `M : ℚ` on `additiveMechanicalTally` and no threshold `M : ℚ` on
`additiveReceptionTally` can characterize `HasGenuineReceptionAnchor` across valid
trajectories:
- Mechanical tallies fail because 1 zero-reception mechanical step reaches `1` while 1 genuine
  step also has tally `1`.
- Additive reception sums fail because two fractional half-reception steps (`1 / 2 + 1 / 2 = 1`)
  reach the full tally of a 1-step genuine anchor without ever achieving genuine reception (`1`). -/
theorem no_additive_tally_threshold_characterizes_reception_anchor :
    (¬ ∃ M : ℚ, ∀ (σ : ℕ → LifeState) (T : ℕ), ValidReception σ T →
      (M ≤ additiveMechanicalTally σ T ↔ HasGenuineReceptionAnchor σ T)) ∧
    (¬ ∃ M : ℚ, ∀ (σ : ℕ → LifeState) (T : ℕ), ValidReception σ T →
      (M ≤ additiveReceptionTally σ T ↔ HasGenuineReceptionAnchor σ T)) := by
  let ValidPair := { p : (ℕ → LifeState) × ℕ // ValidReception p.1 p.2 }
  have hvalid_short : ValidReception shortAnchoredLife 0 :=
    constantTrajectory_validReception (s := genuineState)
      (by simp only [genuineState]; norm_num)
      (by simp only [genuineState]; norm_num) 0
  let xShort : ValidPair := ⟨(shortAnchoredLife, 0), hvalid_short⟩
  have hanc_short : HasGenuineReceptionAnchor xShort.1.1 xShort.1.2 := ⟨0, le_rfl, rfl⟩
  constructor
  · rintro ⟨M, hM⟩
    have hvalid_mech : ValidReception longMechanicalZeroLife 0 :=
      constantTrajectory_validReception (s := mechanicalZeroState 1)
        (by simp only [mechanicalZeroState]; norm_num)
        (by simp only [mechanicalZeroState]; norm_num) 0
    let yMech : ValidPair := ⟨(longMechanicalZeroLife, 0), hvalid_mech⟩
    have hobs : additiveMechanicalTally xShort.1.1 xShort.1.2 =
        additiveMechanicalTally yMech.1.1 yMech.1.2 := by
      change additiveMechanicalTally (constantTrajectory genuineState) 0 =
        additiveMechanicalTally (constantTrajectory (mechanicalZeroState 1)) 0
      rw [additiveMechanicalTally_constant, additiveMechanicalTally_constant]
      rfl
    have hnot_mech : ¬ HasGenuineReceptionAnchor yMech.1.1 yMech.1.2 := by
      rintro ⟨_, _, hrec⟩
      change (0 : ℚ) = 1 at hrec
      norm_num at hrec
    exact DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation
      (obs := fun p : ValidPair => additiveMechanicalTally p.1.1 p.1.2)
      (P := fun p : ValidPair => HasGenuineReceptionAnchor p.1.1 p.1.2)
      hobs hanc_short hnot_mech
      ⟨fun q => M ≤ q, fun p => hM p.1.1 p.1.2 p.2⟩
  · rintro ⟨M, hM⟩
    let halfState : LifeState := { reception := 1 / 2, mechanicalActivity := 0, recallable := true }
    let σ_half := constantTrajectory halfState
    have hvalid_half : ValidReception σ_half 1 :=
      constantTrajectory_validReception (s := halfState)
        (by change (0 : ℚ) ≤ 1 / 2; norm_num)
        (by change (1 / 2 : ℚ) ≤ 1; norm_num) 1
    let yHalf : ValidPair := ⟨(σ_half, 1), hvalid_half⟩
    have hobs : additiveReceptionTally xShort.1.1 xShort.1.2 =
        additiveReceptionTally yHalf.1.1 yHalf.1.2 := by
      change additiveReceptionTally (constantTrajectory genuineState) 0 =
        additiveReceptionTally (constantTrajectory halfState) 1
      rw [additiveReceptionTally_constant, additiveReceptionTally_constant]
      change ((0 + 1 : ℕ) : ℚ) * 1 = ((1 + 1 : ℕ) : ℚ) * (1 / 2 : ℚ)
      norm_num
    have hnot_half : ¬ HasGenuineReceptionAnchor yHalf.1.1 yHalf.1.2 := by
      rintro ⟨_, _, hrec⟩
      change (1 / 2 : ℚ) = 1 at hrec
      norm_num at hrec
    exact DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation
      (obs := fun p : ValidPair => additiveReceptionTally p.1.1 p.1.2)
      (P := fun p : ValidPair => HasGenuineReceptionAnchor p.1.1 p.1.2)
      hobs hanc_short hnot_half
      ⟨fun q => M ≤ q, fun p => hM p.1.1 p.1.2 p.2⟩

end WholeLifeNonRecency

/-! ## Section 3: Joint Synthesis -/

section JointSynthesis

/-- **Joint Synthesis (Causal-Order Inversion and Whole-Life Non-Recency Invariance)**:
Combines both structural results in one unified statement:
1. Inside the exact open window `g.c - concealCost g < g.u_truth < g.L_belong + g.c - concealCost g`,
   inverting causal order from performance-gated standing to unconditional prior standing
   strictly flips the unique offender equilibrium from defensive concealment (restitution `0`)
   to honest confession with full victim restitution `g.D_victim > 0`, while keeping culpability
   and debt 100% intact.
2. Across finite life trajectories, every Markovian terminal-state evaluator (for `T ≥ 1`) and
   every exponentially recency-discounted evaluator (`lam ∈ (0, 1)`, `τ ∈ (0, 1]`) fails to
   preserve an earlier genuine reception anchor across late-life obscuration, whereas the
   non-Markovian whole-history anchor remains invariant across arbitrarily long unrecallable
   obscuration suffixes and rejects every additive tally threshold. -/
theorem ezekiel_causal_order_and_whole_life_non_recency_synthesis
    (g : ReckoningGame)
    (hD : 0 < g.D_victim)
    (hfloor : g.S_min ≤ g.S_0)
    (hlow : g.c - concealCost g < g.u_truth)
    (hhigh : g.u_truth < g.L_belong + g.c - concealCost g)
    {lam τ : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (T₀ : ℕ) :
    (IsUniqueStrictOptimal g .standing_after_performance .conceal ∧
      IsUniqueStrictOptimal g .standing_before_reckoning .confessAndRestore ∧
      victimDebtOwed g .standing_before_reckoning = g.D_victim ∧
      victimRestitutionPaid g .conceal < victimRestitutionPaid g .confessAndRestore) ∧
    (¬ ∃ (E : (ℕ → LifeState) → ℕ → ℚ) (P : ℚ → Prop),
      IsMarkovianEvaluator E ∧
      ∀ σ : ℕ → LifeState, P (E σ (T₀ + 1)) ↔ HasGenuineReceptionAnchor σ (T₀ + 1)) ∧
    (∃ kStar : ℕ, 0 < kStar ∧
      ∀ k : ℕ, kStar ≤ k →
        HasGenuineReceptionAnchor (withObscurationAfter (constantTrajectory genuineState) T₀)
          (T₀ + k) ∧
        wholeLifePeakReception (withObscurationAfter (constantTrajectory genuineState) T₀)
          (T₀ + k) = 1 ∧
        emaEval lam (withObscurationAfter (constantTrajectory genuineState) T₀) (T₀ + k) < τ ∧
        recencySumEval lam (withObscurationAfter (constantTrajectory genuineState) T₀) (T₀ + k) < τ) ∧
    (¬ ∃ M : ℚ, ∀ (σ : ℕ → LifeState) (T : ℕ), ValidReception σ T →
      (M ≤ additiveMechanicalTally σ T ↔ HasGenuineReceptionAnchor σ T)) ∧
    (¬ ∃ M : ℚ, ∀ (σ : ℕ → LifeState) (T : ℕ), ValidReception σ T →
      (M ≤ additiveReceptionTally σ T ↔ HasGenuineReceptionAnchor σ T)) := by
  obtain ⟨hopt_perf, hopt_uncond, _, _, _, _, hdebt, _, _, _, hpaid_inc, _⟩ :=
    unconditional_prior_standing_flips_to_confession_without_erasing_debt g hD hfloor hlow hhigh
  have hmarkov := no_markovian_evaluator_separates_reception_anchor (α := ℚ) (T₀ + 1) (by omega)
  obtain ⟨kStar, hkStar_pos, _, hmis⟩ :=
    every_exponential_recency_evaluator_misclassifies_obscured_reception hlam0 hlam1 hτ0 hτ1 T₀
  have hpres := whole_life_anchor_preserves_early_reception_and_rejects_additive_tally.1
  have hnoTally := no_additive_tally_threshold_characterizes_reception_anchor
  refine ⟨⟨hopt_perf, hopt_uncond, hdebt, hpaid_inc⟩, hmarkov, ?_, hnoTally.1, hnoTally.2⟩
  refine ⟨kStar, hkStar_pos, fun k hk => ?_⟩
  obtain ⟨hanc, hema_lt, hsum_lt⟩ := hmis k hk
  have hvalid0 : ValidReception (constantTrajectory genuineState) T₀ :=
    constantTrajectory_validReception (s := genuineState)
      (by simp only [genuineState]; norm_num)
      (by simp only [genuineState]; norm_num) T₀
  have hanc0 : HasGenuineReceptionAnchor (constantTrajectory genuineState) T₀ :=
    ⟨0, Nat.zero_le T₀, rfl⟩
  have hpeak := (hpres (constantTrajectory genuineState) T₀ k hvalid0 hanc0).2.1
  exact ⟨hanc, hpeak, hema_lt, hsum_lt⟩

end JointSynthesis

end DDF.FrontierDiscovery.EzekielCausalOrderAndWholeLifeNonRecency
