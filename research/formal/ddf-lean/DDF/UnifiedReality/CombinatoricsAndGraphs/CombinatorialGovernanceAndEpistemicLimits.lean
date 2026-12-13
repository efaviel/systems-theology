/- Discipline: Systems Theology | Elijah Faviel -/
import Mathlib.Tactic
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Kemeny
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Exact
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Collisions
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldAsymptotic
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldRate
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealRigidity
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.FiveCardReversal
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.QuarterLimit
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Survivors
import DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice
import DDF.UnifiedReality.JusticeAndInstitutions.TheodicyArenaAndSixEngineIndependence

/-!
# Combinatorial Governance Capture, Causal Epistemic Curtains, and Quadratic Coalition Oversight

A downstream cross-layer synthesis module in **systems theology** within the Divine Design Framework (DDF).

## For Mathematical & Formal-Methods Researchers

This module couples three unconditional discrete-mathematics developments directly into the
execution-level governance, epistemic-readout, and anti-capture architecture of DDF, verified
strictly in Lean 4's kernel (`[propext, Classical.choice, Quot.sound]`, zero proof placeholders,
zero untrusted compiler evaluation, zero custom axioms):

1. **Part I (No Safe Incremental Capture Plateau):**
   Combines all-orders strict single-bit Kemeny ascent (`all_orders_strict_ascent`,
   `all_orders_terminal_iff_global`, `all_orders_greedy_path`, and
   `every_maximal_greedy_path_is_global`) on `01`-prefixed connected threshold hierarchies with
   the execution-level operational-to-moral bridge (`graphRoutedSystem`,
   `graphRoutedSystem_engine5_iff_kemeny_le_deadline`, `ExecutionLevelRealization`, and
   `asymptotic_kemeny_capture_breaks_arbitrary_deadline_slack`).
   - At every order `n >= 4`, every non-pineapple `01`-prefixed connected threshold code admits a
     strictly Kemeny-increasing single-bit flip, and every maximal greedy single-bit trajectory
     `c ->* d` terminates at a global Kemeny maximizer `d` (`GlobalBest n d`, attaining at least
     `graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))`).
   - For every fixed finite institutional deadline slack `M : ℕ` above the flat star hub `S_n`
     (`cap n := Nat.ceil (graphK S_n) + M`, where `graphK S_n = n - 3 / 2` and the optimal
     pineapple adds an unbounded `Theta(sqrt(n))` excess over `S_n`), at the exported explicit
     threshold `N := (2 * M + 7) ^ 2 + 1` (`4 <= N`), for ALL `n >= N`, the flat star hub `S_n`
     meets `cap n` and constructively realizes `fixedArena covenantPolicy`, whereas starting from
     ANY `01`-prefixed hierarchy `c` of order `n`, a maximal greedy centralization path `c ->* d`
     exists and EVERY maximal greedy path terminates at a connected threshold hierarchy `d` whose
     `graphRoutedSystem` FAILS `EndToEndCompletedRedress`, FAILS `EngineReq 5` (firing
     `AdverseOutcome 5`), admits a non-vacuous execution-level witness with
     `FreeTruthfulEndorsement`, and forces
     `¬ CompleteRedress A ∧ ¬ ValueBridge A ∧ ¬ CovenantLoveCreator A` across EVERY
     execution-level-coupled moral arena `A`.
   - Scope note: `graphK` is the expected stationary-weighted random-target hitting time
     (Kemeny's constant), modeled as deterministic service latency `Nat.ceil (graphK G)` in
     `graphRoutedSystem`; bipartite stars `S_n` are periodic and do not mix in total-variation
     distance.

2. **Part II (Two-Sided Causal Transparency vs. Arbitrary-Fraction Observational Curtain):**
   Unites local crossing rigidity (`DeckLocal.Ideal.iso_of_single_two_chain_card`,
   `DeckLocal.Ideal.collision_two_chain_floor`), small-order bounded two-moment reconstruction and
   exact four-deck onset (`DeckFour.two_moments_reconstruct`, `DeckFour.exact_four_deck`), strict
   improvements refuting equality with the `2 * k + 2` upper bound at `k = 7, 8, 9`
   (`DeckGraphs.strict_seven`, `strict_eight`, `strict_nine`), quantitative logarithmic excess
   decay (`DeckPaths.Fold.causal_deck_minimum_log_rates`), and asymptotic unit ratio
   (`DeckPaths.Fold.causal_deck_minimum_ratios`) with the universal readout obstruction
   `no_readout_of_fiber_split` on the combined causal observable `causalWindowSignature N k` (all
   five global invariants, every linear Benincasa-Dowker interval action, and every directed
   `<= k`-card isomorphism multiplicity).
   - **Transparency side:** every finite causal history with at most one induced `2 + 2`
     parallel-branch crossing (in particular every `2 + 2`-free interval order) is uniquely
     reconstructed up to isomorphism from `degreeProfile` and `chainHistogram _ 4` alone; every
     genuine five-invariant collision has at least `2` distinct `2 + 2` crossings on both sides;
     and through `n <= 9` events, for **bounded** causal orders (having global minimum and maximum
     events), two scalar moments (`degreeMoment` and `deckMoment`) already force `IsoOrDual`.
   - **Sharp onset and arbitrary-fraction curtain:** `sInf (CollisionSizes 4) = 10` and
     `sInf (ConnectedCollisionSizes 4) = 10`; equality with the `2 * k + 2` upper bound (which
     remains valid for all `k >= 4`) is strictly refuted at `k = 7` (`<= 15 < 16`), `k = 8`
     (`<= 16 < 18`), and `k = 9` (`<= 18 < 20`); and for EVERY real observation fraction `α < 1`
     (including `α = 99 / 100`), there exist a witnessing pair `(k, N)` with `4 <= k`,
     `k + 3 <= N`, and maximum observed local card size `k > α * N` (`α * (N : ℝ) < (k : ℝ)`),
     and two interior-connected, non-isomorphic, non-dual `N`-event bounded causal histories
     `P, Q` sharing the exact same `causalWindowSignature N k`, so NO readout factoring through
     `CausalWindowSignature k` can decide the `IsoOrDual` class of `P` (whereas full-order
     observation `k >= N` does reconstruct `IsoOrDual`).

3. **Part III (Quadratic Worst-Case Oversight Cost of Union-Closed Coalition Anti-Capture):**
   Defines non-vacuous institutional governance vocabulary (`OversightCharterFamily n G := FourUniform G`
   and `EnforcesCoreMajorityAnchor G := ¬ HasDeficientExtension G`) and couples `FCAsym.fcFour_lower`,
   `FCAsym.fcFour_upper`, `FCAsym.fcFour_theta`, `frankl_fc4_10_ge_20_and_recurrence_lifts`,
   `FCPositive.all_survivors_positive`, `FCPositive.survivor_counts`, and
   `FCAsym.fcFour_tendsto_quarter_of_counts`.
   - Proves the unconditional quadratic floor `n ^ 2 + 4 <= 4 * fcFour n + 3 * n`, quadratic upper
     bound `fcFour n <= 18 * n * (n - 1) + 1`, and `Theta(n ^ 2)` growth for the **universal /
     worst-case forcing threshold** `fcFour n` (the minimum charter count guaranteeing that EVERY
     arbitrary 4-uniform charter family on `n` core stakeholders enforces the `>= 50%` anchor
     without relying on structural design).
   - Proves that for EVERY linear charter slope `L : ℕ` and ALL `n >= 4 * L + 4`,
     `L * n < fcFour n`, so linear-size budgets cannot universally force the anchor: there exist
     a failing 4-uniform oversight charter family of exact size `L * n` and a maximal failing
     family of exact size `fcFour n - 1` (each admitting a finite union-closed extension with
     external shadow actors diluting every core stakeholder strictly below `50%`), whereas
     specially constructed 4-uniform families of size `n` can still enforce the anchor for
     `n >= 20`.
   - Certifies in Lean the `n = 10` lower bound `20 <= fcFour 10` (with recurrence lifts at
     `n = 14, 18, 22`) via Mingchang Liu's 19-charter failure witness `blocks10_19`, contrasted
     with all 75 distinct listed 20-charter 4-uniform survivor families in `FCPositive.survivors`
     unconditionally satisfying `EnforcesCoreMajorityAnchor`. Scope note: the exhaustive
     20-charter case-coverage reduction establishing the matching upper bound `fcFour 10 <= 20`
     is replayed externally in the companion archive and is not assumed inside Lean.
   - Exports `four_quorum_quarter_asymptotic_interface` from `FCAsym.fcFour_tendsto_quarter_of_counts`
     in governance vocabulary (noting explicitly that the written heavy-component counting bound
     feeds this conditional `1 / 4` interface, while unconditional in-kernel formalization of that
     counting bound remains open).

4. **Part IV (Transfer Catalog `XFER.CGEL.*`, Master Synthesis, Witness, and Audit Gate):**
   Registers four direct-pruned `ConstraintTransfer` entries spanning all four `TransferKind`
   modes (`.forbids`, `.prices`, `.shapes`, `.leavesOpen`), packages every public theorem into
   the universe-monomorphic master theorem `combinatorial_governance_and_epistemic_limits_master`,
   certifies a non-vacuous `#ddf_witness`, and passes `#ddf_audit_frontier_module`.

## For Systems Theologians & Biblical Scholars (with Scriptural Resonances)

In **systems theology**, formal mathematics is never used to
replace revelation or human agency; rather, it clarifies structural invariants that govern finite
institutions, finite creaturely knowledge, and coalition accountability:

- **No Safe Moderate Capture Plateau (1 Samuel 8:10-18; Deuteronomy 17:14-20):**
  Scripture warns that unchecked royal consolidation does not settle into a benign middle ground,
  and therefore places explicit constitutional limits on the king before incremental accumulation
  begins (Deut. 17:14-20) while forecasting the compounding exactions of an unguarded monarchy
  (1 Sam. 8:10-18). Part I proves the exact structural analogue on connected threshold hierarchies:
  below a global capture maximizer there is no stable local plateau under greedy single-bit
  centralization, so every maximal unguarded greedy trajectory reaches a global capture maximizer
  (an optimal insider-clique pineapple, noting that non-isomorphic maximizers can tie, e.g. at
  order `21`) whose `Theta(sqrt(n))` Kemeny excess over the flat star breaks covenantal redress
  beyond any fixed deadline buffer.
- **Revealed Transparency vs. Partial Creaturely Sight (Deuteronomy 29:29; 1 Corinthians 13:9-12):**
  Scripture distinguishes what is cleanly disclosed and actionable from hidden global structure
  beyond finite observation ("the secret things belong to the LORD our God, but the things that
  are revealed belong to us," Deut. 29:29; "for we know in part... now we see in a mirror dimly,"
  1 Cor. 13:9-12). Part II establishes both sides sharply: structurally simple causal histories with
  at most one parallel `2 + 2` crossing are completely transparent to elementary local summaries,
  yet once parallel crossings proliferate, for any fixed observation fraction `α < 1` (such as
  `99%`), there exist a witnessing pair `(k, N)` with `k + 3 <= N` and maximum observed card size
  `k > α * N` whose distinct global causal histories remain indistinguishable to every readout
  factoring through `CausalWindowSignature k` (whereas full-order observation `k >= N` does
  reconstruct `IsoOrDual`).
- **Multi-Witness Safeguards and Quadratic Worst-Case Accountability Cost (Ecclesiastes 4:12;
  Proverbs 15:22; Deuteronomy 19:15):**
  Biblical wisdom insists on corroborated witnesses and overlapping counsel rather than isolated
  authority (Deut. 19:15; Prov. 15:22; Eccl. 4:12). Part III quantifies the structural price of
  universally resisting union-closed shadow-actor dilution when audits operate in 4-stakeholder
  quorums: any arbitrary linear-sized charter budget (`L * n`) admits failing configurations at
  every scale `n >= 4 * L + 4` (even though specially engineered linear-size families can succeed
  for `n >= 20`), whereas guaranteeing core-majority anchoring universally across ALL arbitrary
  4-uniform charter families without relying on structural design requires quadratic
  (`Theta(n ^ 2)`) quorum count, illustrated concretely at `n = 10` where `blocks10_19` (19
  charters) fails while all 75 kernel-certified 20-charter survivors in `FCPositive.survivors`
  hold firm (with exhaustive 20-charter coverage for `fcFour 10 <= 20` remaining external to Lean).
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.CombinatorialGovernanceAndEpistemicLimits

open Finset Set Filter
open scoped BigOperators Classical Topology

open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
  (CausalSet chainHistogram intervalAbundance)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
  (BoundedCausalSet IsoOrDual SameFiveInvariants antichainHistogram degreeProfile
   subposet3Count Subposet3)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
  (Family FourUniform PoonenNonFC HasDeficientExtension fcFour
   fc_four_forcing_threshold deficient_extension_iff_strict_separator
   poonen_nonFC_iff_strict_separator SameDeck CollisionSizes eventCards cardMatrix
   intervalAction same_deck_preserves_induced_counts)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
  (twoRunCode pineappleCode)
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
  (ValidThresholdCode thresholdGraph graphK)
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
  (optimalPineappleR flipBitAt breen_conjecture_3_13_exact_optimal_pineapple_selector)
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
  (IsConnectedThresholdHierarchy blocks10_19
   complete_quorum_star_and_pineapple_latency_ordering
   pineapple_capture_excess_grows_unbounded_sqrt
   frankl_fc4_10_ge_20_and_recurrence_lifts)
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
  (PrefixCode ImprovingFlip GreedyFlip GlobalBest value)
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
  (all_orders_strict_ascent all_orders_terminal_iff_global all_orders_greedy_path
   greedy_terminal_iff_global every_maximal_greedy_path_is_global)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
  (InteriorConnected ConnectedCollisionSizes
   connected_five_invariant_causal_deck_linear_bounds)
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
  (maskSet maskFamily mem_maskSet mem_maskFamily maskSet_bijective)
open DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy
  (RelationalPolicy CreatorMoralArena fixedArena covenantPolicy
   ValueBridge CovenantLoveCreator FreeTruthfulEndorsement CompleteRescue CompleteRedress seat
   intermittent_respite_recovers_without_selecting_assent
   named_redress_requires_payment_and_independent_clearance
   value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff
   indifferent_deistic_creator_leaves_trapped_agents_lost_forever
   inertAllOffDeistPolicy)
open DDF.UnifiedReality.JusticeAndInstitutions.TheodicyArenaAndSixEngineIndependence
  (OperationalResponseSystem EngineReq AdverseOutcome EndToEndCompletedRedress
   claimantToMoralBearer canonicalResponseSystem closedLoopStep closedLoopState rescueLatency)
open DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice
  (ExecutionLevelRealization starCode graphRoutedSystem
   graphRoutedSystem_engine5_iff_kemeny_le_deadline
   execution_level_realization_exact_biconditional
   asymptotic_kemeny_capture_breaks_arbitrary_deadline_slack)
open DeckFour (degreeMoment deckMoment two_moments_reconstruct exact_four_deck)
open DeckGraphs
  (unrestricted_fifteen connected_fifteen unrestricted_sixteen connected_sixteen
   connected_eighteen strict_seven strict_eight strict_nine)
open DeckPaths.Fold (causal_deck_minimum_ratios causal_deck_minimum_log_rates)
open DeckLocal.Ideal (twoChainCards iso_of_single_two_chain_card collision_two_chain_floor)
open FCAsym
  (fcFour_lower fcFour_upper fcFour_quadratic fcFour_theta fcFour_tendsto_quarter_of_counts)
open FCPositive (survivors survivor_counts all_survivors_positive)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

noncomputable section

/-! ## Part I: No Safe Incremental Capture Plateau -/

section PartIGreedyCentralization

private theorem valid_starCode_local (n : ℕ) (hn : 2 ≤ n) :
    ValidThresholdCode (starCode n) := by
  refine ⟨?_, ?_⟩
  · simp [starCode, twoRunCode]; omega
  · rw [starCode, twoRunCode, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

private theorem isConnectedThresholdHierarchy_of_valid_local (code : List Bool)
    (h : ValidThresholdCode code) :
    IsConnectedThresholdHierarchy (thresholdGraph code) :=
  ⟨code, rfl, h, ⟨SimpleGraph.Iso.refl⟩⟩

private theorem greedyPath_preserves_prefixCode {n : ℕ} {c d : List Bool}
    (hc : PrefixCode n c) (path : Relation.ReflTransGen (GreedyFlip n) c d) :
    PrefixCode n d := by
  induction path with
  | refl => exact hc
  | tail _ step _ => exact step.1.2.1

private theorem globalBest_ge_optimal_pineapple {n : ℕ} (hn : 4 ≤ n) {d : List Bool}
    (hbest : GlobalBest n d) :
    graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤
      graphK (thresholdGraph d) := by
  have hSel := breen_conjecture_3_13_exact_optimal_pineapple_selector n hn
  exact hbest (pineappleCode n (optimalPineappleR n)) hSel.2.2.1 hSel.2.2.2.1

private theorem claimant_seat_aligned_local :
    ∀ i : Fin 2, seat (claimantToMoralBearer i) = i := by
  intro i
  fin_cases i <;> rfl

private theorem freeTruthfulEndorsement_of_noncoercive_local (c : CreatorMoralArena)
    (hFree : c.policy.coerciveOverride = false) :
    FreeTruthfulEndorsement c := by
  have hBase : FreeTruthfulEndorsement (fixedArena inertAllOffDeistPolicy) :=
    (indifferent_deistic_creator_leaves_trapped_agents_lost_forever
      (fixedArena inertAllOffDeistPolicy) rfl).2.1
  unfold FreeTruthfulEndorsement
    DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy.reception
    DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy.tv
    DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy.decision
    DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy.appraisal
    at hBase ⊢
  simpa [fixedArena, inertAllOffDeistPolicy, hFree] using hBase

private theorem completeRescue_of_exogenousRescue_local (c : CreatorMoralArena)
    (hOn : c.policy.exogenousRescue = true) :
    CompleteRescue c :=
  (intermittent_respite_recovers_without_selecting_assent c hOn).1

private theorem completeRedress_of_covenant_local (c : CreatorMoralArena)
    (hRedr : c.policy.bearerRedress = true) (hPool : c.policy.nonRivalrousPooling = true) :
    CompleteRedress c := fun b =>
  ⟨4, ((named_redress_requires_payment_and_independent_clearance c).1 hRedr hPool b).1 4 le_rfl⟩

private theorem not_completeRedress_of_bearer_false (c : CreatorMoralArena)
    (hFree : c.policy.coerciveOverride = false)
    (hResc : c.policy.exogenousRescue = true)
    (hNoRedr : c.policy.bearerRedress = false) :
    ¬ CompleteRedress c := by
  intro hRedr
  have hCov : c.policy = covenantPolicy :=
    (value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff c).1.mp
      ⟨freeTruthfulEndorsement_of_noncoercive_local c hFree,
       completeRescue_of_exogenousRescue_local c hResc, hRedr⟩
  have hTrue : c.policy.bearerRedress = true := congrArg RelationalPolicy.bearerRedress hCov
  exact Bool.false_ne_true (hNoRedr.symm.trans hTrue)

private theorem graphRoutedSystem_safe_absorbing_local {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hH : IsConnectedThresholdHierarchy G) (cap : ℕ) :
    closedLoopStep (graphRoutedSystem G hH cap) 2 = 2 := by
  change closedLoopStep canonicalResponseSystem 2 = 2
  decide

private theorem graphRoutedSystem_rescueLatency_some_local {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hH : IsConnectedThresholdHierarchy G) (cap : ℕ) :
    (rescueLatency (graphRoutedSystem G hH cap)).isSome = true := by
  have hc1 : closedLoopState (graphRoutedSystem G hH cap) 1 1 = 2 := by
    change closedLoopState canonicalResponseSystem 1 1 = 2
    decide
  unfold rescueLatency
  rw [ite_eq_left hc1]
  rfl

private theorem graphRoutedSystem_realizes_covenant_local {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hH : IsConnectedThresholdHierarchy G) (cap : ℕ)
    (hLe : Nat.ceil (graphK G) ≤ cap) :
    ExecutionLevelRealization (graphRoutedSystem G hH cap) (fixedArena covenantPolicy) := by
  have hInfo := graphRoutedSystem_engine5_iff_kemeny_le_deadline G hH cap
  have hAdm := hInfo.2.2.2.1
  have hNondeg := hInfo.2.2.2.2.1
  have hEnd := hInfo.2.2.2.2.2.2.2.1.mpr hLe
  have hAll := hInfo.2.2.2.2.2.2.2.2.2.mpr hLe
  refine ⟨⟨hAdm, hNondeg⟩, graphRoutedSystem_safe_absorbing_local G hH cap,
    claimant_seat_aligned_local, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => hAll 1, fun _ => completeRescue_of_exogenousRescue_local _ rfl⟩
  · exact ⟨fun _ => ⟨hEnd, hAll 3⟩, fun _ => completeRedress_of_covenant_local _ rfl rfl⟩
  · simp [fixedArena, covenantPolicy, graphRoutedSystem_rescueLatency_some_local G hH cap]
  · exact ⟨fun _ => ⟨hEnd, hAll 3⟩, fun _ => rfl⟩

private theorem graphRoutedSystem_realizes_failed_local {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hH : IsConnectedThresholdHierarchy G) (cap : ℕ)
    (hGt : cap < Nat.ceil (graphK G)) :
    ExecutionLevelRealization (graphRoutedSystem G hH cap)
      (fixedArena ⟨false, true, false, false⟩) ∧
    FreeTruthfulEndorsement (fixedArena ⟨false, true, false, false⟩) := by
  have hInfo := graphRoutedSystem_engine5_iff_kemeny_le_deadline G hH cap
  have hAdm := hInfo.2.2.2.1
  have hNondeg := hInfo.2.2.2.2.1
  have h04 := hInfo.2.2.2.2.2.1
  have hNoEnd : ¬ EndToEndCompletedRedress (graphRoutedSystem G hH cap) :=
    fun hEnd => Nat.not_lt_of_ge (hInfo.2.2.2.2.2.2.2.1.mp hEnd) hGt
  have hNoRedr : ¬ CompleteRedress (fixedArena ⟨false, true, false, false⟩) :=
    not_completeRedress_of_bearer_false _ rfl rfl rfl
  refine ⟨⟨⟨hAdm, hNondeg⟩, graphRoutedSystem_safe_absorbing_local G hH cap,
      claimant_seat_aligned_local, ?_, ?_, ?_, ?_⟩,
    freeTruthfulEndorsement_of_noncoercive_local _ rfl⟩
  · exact ⟨fun _ => h04 1, fun _ => completeRescue_of_exogenousRescue_local _ rfl⟩
  · exact ⟨fun h => (hNoRedr h).elim, fun h => (hNoEnd h.1).elim⟩
  · simp [fixedArena, graphRoutedSystem_rescueLatency_some_local G hH cap]
  · exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (hNoEnd h.1).elim⟩

private theorem moral_failure_of_no_endToEnd {S : OperationalResponseSystem}
    (hNoEnd : ¬ EndToEndCompletedRedress S) (A : CreatorMoralArena)
    (hReal : ExecutionLevelRealization S A) :
    ¬ CompleteRedress A ∧ ¬ ValueBridge A ∧ ¬ CovenantLoveCreator A := by
  have hNoRedr : ¬ CompleteRedress A := fun hR => hNoEnd (hReal.redress_iff.mp hR).1
  have hNoVB : ¬ ValueBridge A := fun hVB => hNoRedr hVB.2.2
  have hNoCov : ¬ CovenantLoveCreator A := fun hCov =>
    hNoVB ((value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff A).1.mpr hCov)
  exact ⟨hNoRedr, hNoVB, hNoCov⟩

/-- **Baseline Slack-Destruction Scale Coupled to Every Greedy Centralization Trajectory:**
Takes the witness scale `n >= 4` supplied directly by
`asymptotic_kemeny_capture_breaks_arbitrary_deadline_slack M` (where the flat star hub `S_n`
meets `cap = Nat.ceil (graphK S_n) + M` and realizes `fixedArena covenantPolicy`, while the
optimal pineapple `PA(n, q*(n))` fails Engine 6) and proves that at this exact scale, starting
from ANY `01`-prefixed connected threshold hierarchy `c` of order `n`, a maximal greedy single-bit
centralization path exists and EVERY maximal greedy path `c ->* d` reaches a global maximizer `d`
whose `graphRoutedSystem` fails `EndToEndCompletedRedress`, fails `EngineReq 5`, triggers
`AdverseOutcome 5`, and forces `¬ CompleteRedress A ∧ ¬ ValueBridge A ∧ ¬ CovenantLoveCreator A`
across every execution-level-coupled moral arena `A`.

Scriptural resonance (1 Samuel 8:10-18; Deuteronomy 17:14-20): unguarded incremental
centralization has no stable moderate equilibrium below full capture. -/
theorem baseline_slack_scale_destroyed_by_every_greedy_trajectory (M : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧
      let Sn := thresholdGraph (starCode n)
      let cap := Nat.ceil (graphK Sn) + M
      (∃ hHSn : IsConnectedThresholdHierarchy Sn,
        Nat.ceil (graphK Sn) ≤ cap ∧
        ExecutionLevelRealization (graphRoutedSystem Sn hHSn cap) (fixedArena covenantPolicy) ∧
        (∀ A : CreatorMoralArena,
          ExecutionLevelRealization (graphRoutedSystem Sn hHSn cap) A →
          FreeTruthfulEndorsement A →
          CompleteRedress A ∧ ValueBridge A ∧ CovenantLoveCreator A)) ∧
      (∀ c : List Bool, PrefixCode n c →
        (∃ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d ∧ ¬ ∃ e, GreedyFlip n d e) ∧
        ∀ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d →
          (¬ ∃ e, GreedyFlip n d e) →
          GlobalBest n d ∧
          ∃ hHd : IsConnectedThresholdHierarchy (thresholdGraph d),
            cap < Nat.ceil (graphK (thresholdGraph d)) ∧
            ¬ EndToEndCompletedRedress (graphRoutedSystem (thresholdGraph d) hHd cap) ∧
            ¬ EngineReq 5 (graphRoutedSystem (thresholdGraph d) hHd cap) ∧
            AdverseOutcome 5 (graphRoutedSystem (thresholdGraph d) hHd cap) ∧
            (∃ A : CreatorMoralArena,
              ExecutionLevelRealization (graphRoutedSystem (thresholdGraph d) hHd cap) A ∧
              FreeTruthfulEndorsement A) ∧
            ∀ A : CreatorMoralArena,
              ExecutionLevelRealization (graphRoutedSystem (thresholdGraph d) hHd cap) A →
              ¬ CompleteRedress A ∧ ¬ ValueBridge A ∧ ¬ CovenantLoveCreator A) := by
  obtain ⟨n, hn4, hStar, hPin⟩ := asymptotic_kemeny_capture_breaks_arbitrary_deadline_slack M
  obtain ⟨_, hCapLtPin, _, _, _, _⟩ := hPin
  refine ⟨n, hn4, hStar, fun c hc => ?_⟩
  refine ⟨?_, fun d hpath hterm => ?_⟩
  · obtain ⟨d₀, hpath₀, hd₀, hbest₀⟩ := all_orders_greedy_path n hn4 c hc
    exact ⟨d₀, hpath₀, (greedy_terminal_iff_global n hn4 d₀ hd₀).mpr hbest₀⟩
  · have hd : PrefixCode n d := greedyPath_preserves_prefixCode hc hpath
    have hbest : GlobalBest n d :=
      every_maximal_greedy_path_is_global n hn4 c d hc hpath hterm
    have hGePin : graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤
        graphK (thresholdGraph d) := globalBest_ge_optimal_pineapple hn4 hbest
    have hCeilLe : Nat.ceil (graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))) ≤
        Nat.ceil (graphK (thresholdGraph d)) := Nat.ceil_mono hGePin
    have hCapLtD : Nat.ceil (graphK (thresholdGraph (starCode n))) + M <
        Nat.ceil (graphK (thresholdGraph d)) := lt_of_lt_of_le hCapLtPin hCeilLe
    have hHd : IsConnectedThresholdHierarchy (thresholdGraph d) :=
      isConnectedThresholdHierarchy_of_valid_local d hd.2.1
    have hInfo := graphRoutedSystem_engine5_iff_kemeny_le_deadline
      (thresholdGraph d) hHd (Nat.ceil (graphK (thresholdGraph (starCode n))) + M)
    have hNo5 : ¬ EngineReq 5 (graphRoutedSystem (thresholdGraph d) hHd
        (Nat.ceil (graphK (thresholdGraph (starCode n))) + M)) :=
      fun h5 => Nat.not_lt_of_ge (hInfo.2.2.2.2.2.2.1.mp h5) hCapLtD
    have hNoEnd : ¬ EndToEndCompletedRedress (graphRoutedSystem (thresholdGraph d) hHd
        (Nat.ceil (graphK (thresholdGraph (starCode n))) + M)) :=
      fun hE => Nat.not_lt_of_ge (hInfo.2.2.2.2.2.2.2.1.mp hE) hCapLtD
    exact ⟨hbest, hHd, hCapLtD, hNoEnd, hNo5,
      hInfo.2.2.2.2.2.2.2.2.1.mpr hCapLtD,
      ⟨fixedArena ⟨false, true, false, false⟩,
        graphRoutedSystem_realizes_failed_local (thresholdGraph d) hHd _ hCapLtD⟩,
      fun A hReal => moral_failure_of_no_endToEnd hNoEnd A hReal⟩

/-- **Part I Crown-Jewel Theorem: No Safe Incremental Capture Plateau (`XFER.CGEL.GREEDY_CAPTURE`):**
Couples all-orders strict single-bit Kemeny ascent (`all_orders_strict_ascent`,
`all_orders_terminal_iff_global`, `all_orders_greedy_path`, and
`every_maximal_greedy_path_is_global`) directly into `graphRoutedSystem` and
`ExecutionLevelRealization`:
1. **No intermediate local plateau:** For every order `n >= 4` and every `01`-prefixed connected
   threshold hierarchy `c` (`PrefixCode n c`), if `c` is not a proper pineapple, there is a
   strictly capture-increasing single-bit flip preserving order, validity, and the `01` prefix;
   `c` is terminal under single-bit improving flips iff `GlobalBest n c`; a maximal greedy
   single-bit centralization trajectory `c ->* d` always exists; and EVERY maximal greedy path
   terminates at a global maximizer `d` (`GlobalBest n d`, with
   `graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) <= graphK (thresholdGraph d)`).
2. **All-scale breakdown of covenantal redress above any fixed deadline slack:** For EVERY fixed
   institutional deadline slack `M : ℕ` above the flat star hub `S_n` (whose own Kemeny latency is
   `graphK S_n = n - 3 / 2`, while the optimal pineapple adds an unbounded `Theta(sqrt(n))`
   excess), at the directly exported scale `N := (2 * M + 7) ^ 2 + 1` (`4 <= N`), for ALL
   `n >= N`, setting `cap := Nat.ceil (graphK S_n) + M`:
   - The flat transparent star hub `S_n` meets `cap`, passes all six operational engines and
     `EndToEndCompletedRedress`, constructively realizes `fixedArena covenantPolicy`, and forces
     `CompleteRedress A ∧ ValueBridge A ∧ CovenantLoveCreator A` across every
     execution-level-coupled arena `A` with `FreeTruthfulEndorsement A`.
   - Starting from ANY `01`-prefixed institutional hierarchy `c` of order `n`, a maximal greedy
     single-bit centralization trajectory exists, and EVERY maximal greedy trajectory `c ->* d`
     ends at a terminal connected threshold hierarchy `d` (`IsConnectedThresholdHierarchy`) whose
     `graphRoutedSystem` strictly exceeds `cap`, FAILS `EndToEndCompletedRedress`, FAILS
     `EngineReq 5`, triggers `AdverseOutcome 5`, admits a non-vacuous execution-level witness
     with `FreeTruthfulEndorsement`, and FAILS `CompleteRedress A`, `ValueBridge A`, and
     `CovenantLoveCreator A` across EVERY execution-level-coupled moral arena `A`.

Scriptural resonance (1 Samuel 8:10-18; Deuteronomy 17:14-20): unguarded incremental
centralization has no stable moderate equilibrium; structural bounds must constrain consolidation
before greedy steps run to global capture. -/
theorem greedy_centralization_breaks_covenant_redress :
    (∀ n : ℕ, 4 ≤ n → ∀ c : List Bool, PrefixCode n c →
      ((∀ r : ℕ, 2 ≤ r → r + 1 < n → c ≠ pineappleCode n r) →
        ∃ i : ℕ, 2 ≤ i ∧ i + 1 < n ∧ (flipBitAt c i).length = n ∧
          ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
          graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i))) ∧
      ((¬ ∃ d, ImprovingFlip n c d) ↔ GlobalBest n c) ∧
      (∃ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d ∧ ¬ ∃ e, GreedyFlip n d e) ∧
      (∀ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d →
        (¬ ∃ e, GreedyFlip n d e) →
        PrefixCode n d ∧ GlobalBest n d ∧
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤
          graphK (thresholdGraph d))) ∧
    (∀ M : ℕ,
      let N : ℕ := (2 * M + 7) ^ 2 + 1
      4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let Sn := thresholdGraph (starCode n)
      let cap := Nat.ceil (graphK Sn) + M
      (∃ hHSn : IsConnectedThresholdHierarchy Sn,
        Nat.ceil (graphK Sn) ≤ cap ∧
        EndToEndCompletedRedress (graphRoutedSystem Sn hHSn cap) ∧
        EngineReq 5 (graphRoutedSystem Sn hHSn cap) ∧
        ExecutionLevelRealization (graphRoutedSystem Sn hHSn cap) (fixedArena covenantPolicy) ∧
        (∀ A : CreatorMoralArena,
          ExecutionLevelRealization (graphRoutedSystem Sn hHSn cap) A →
          FreeTruthfulEndorsement A →
          CompleteRedress A ∧ ValueBridge A ∧ CovenantLoveCreator A)) ∧
      (∀ c : List Bool, PrefixCode n c →
        (∃ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d ∧ ¬ ∃ e, GreedyFlip n d e) ∧
        ∀ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d →
          (¬ ∃ e, GreedyFlip n d e) →
          GlobalBest n d ∧
          graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤
            graphK (thresholdGraph d) ∧
          ∃ hHd : IsConnectedThresholdHierarchy (thresholdGraph d),
            cap < Nat.ceil (graphK (thresholdGraph d)) ∧
            ¬ EndToEndCompletedRedress (graphRoutedSystem (thresholdGraph d) hHd cap) ∧
            ¬ EngineReq 5 (graphRoutedSystem (thresholdGraph d) hHd cap) ∧
            AdverseOutcome 5 (graphRoutedSystem (thresholdGraph d) hHd cap) ∧
            (∃ A : CreatorMoralArena,
              ExecutionLevelRealization (graphRoutedSystem (thresholdGraph d) hHd cap) A ∧
              FreeTruthfulEndorsement A) ∧
            ∀ A : CreatorMoralArena,
              ExecutionLevelRealization (graphRoutedSystem (thresholdGraph d) hHd cap) A →
              ¬ CompleteRedress A ∧ ¬ ValueBridge A ∧ ¬ CovenantLoveCreator A)) := by
  constructor
  · intro n hn c hc
    refine ⟨?_, all_orders_terminal_iff_global n hn c hc, ?_, ?_⟩
    · intro hnp
      obtain ⟨hl, hv, h01⟩ := hc
      have hnp' : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r := by
        simpa only [hl] using hnp
      obtain ⟨i, hi2, hiLt, hflLen, hflVal, hfl01, hlt⟩ :=
        all_orders_strict_ascent c (by omega) hv h01 hnp'
      exact ⟨i, hi2, by omega, hflLen.trans hl, hflVal, hfl01, hlt⟩
    · obtain ⟨d₀, hpath₀, hd₀, hbest₀⟩ := all_orders_greedy_path n hn c hc
      exact ⟨d₀, hpath₀, (greedy_terminal_iff_global n hn d₀ hd₀).mpr hbest₀⟩
    · intro d hpath hterm
      have hd : PrefixCode n d := greedyPath_preserves_prefixCode hc hpath
      have hbest : GlobalBest n d :=
        every_maximal_greedy_path_is_global n hn c d hc hpath hterm
      exact ⟨hd, hbest, globalBest_ge_optimal_pineapple hn hbest⟩
  · intro M
    dsimp only
    let K : ℕ := 2 * M + 7
    have hKsq : K * K = (2 * M + 7) ^ 2 := by dsimp [K]; ring
    have h4N : 4 ≤ (2 * M + 7) ^ 2 + 1 := by rw [sq]; nlinarith
    refine ⟨h4N, fun n hn => ?_⟩
    have hn4 : 4 ≤ n := le_trans h4N hn
    set Sn := thresholdGraph (starCode n)
    set cap := Nat.ceil (graphK Sn) + M
    have hHSn : IsConnectedThresholdHierarchy Sn :=
      isConnectedThresholdHierarchy_of_valid_local (starCode n) (valid_starCode_local n (by omega))
    have hSLe : Nat.ceil (graphK Sn) ≤ cap := Nat.le_add_right _ M
    have hSInfo := graphRoutedSystem_engine5_iff_kemeny_le_deadline Sn hHSn cap
    have hSEnd : EndToEndCompletedRedress (graphRoutedSystem Sn hHSn cap) :=
      hSInfo.2.2.2.2.2.2.2.1.mpr hSLe
    have hSAll : ∀ i : Fin 6, EngineReq i (graphRoutedSystem Sn hHSn cap) :=
      hSInfo.2.2.2.2.2.2.2.2.2.mpr hSLe
    have hStarSide :
        ∃ hHSn : IsConnectedThresholdHierarchy Sn,
          Nat.ceil (graphK Sn) ≤ cap ∧
          EndToEndCompletedRedress (graphRoutedSystem Sn hHSn cap) ∧
          EngineReq 5 (graphRoutedSystem Sn hHSn cap) ∧
          ExecutionLevelRealization (graphRoutedSystem Sn hHSn cap) (fixedArena covenantPolicy) ∧
          (∀ A : CreatorMoralArena,
            ExecutionLevelRealization (graphRoutedSystem Sn hHSn cap) A →
            FreeTruthfulEndorsement A →
            CompleteRedress A ∧ ValueBridge A ∧ CovenantLoveCreator A) := by
      refine ⟨hHSn, hSLe, hSEnd, hSAll 5,
        graphRoutedSystem_realizes_covenant_local Sn hHSn cap hSLe, fun A hReal hEnd => ?_⟩
      obtain ⟨hVB, hCov, _, _⟩ := execution_level_realization_exact_biconditional _ A hReal hEnd
      exact ⟨hReal.redress_iff.mpr ⟨hSEnd, hSAll 3⟩, hVB.mpr hSAll, hCov.mpr hSAll⟩
    have hKSnEq : graphK Sn = (n : ℚ) - 3 / 2 :=
      complete_quorum_star_and_pineapple_latency_ordering.2.1 n (by omega)
    have hKSnNonneg : (0 : ℚ) ≤ graphK Sn := by
      have hnQ : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn4
      linarith
    have hCeilLt : (Nat.ceil (graphK Sn) : ℚ) < graphK Sn + 1 := Nat.ceil_lt_add_one hKSnNonneg
    have hSqrtGe : K ≤ Nat.sqrt (2 * (n - 1)) := by
      apply Nat.le_sqrt.mpr
      omega
    have hBand := (pineapple_capture_excess_grows_unbounded_sqrt.1 n hn4).1
    have hSqrtQ : (K : ℚ) ≤ (Nat.sqrt (2 * (n - 1)) : ℚ) := by exact_mod_cast hSqrtGe
    have hKQ : (K : ℚ) = 2 * (M : ℚ) + 7 := by dsimp [K]; push_cast; ring
    have hCapLtPinQ : (cap : ℚ) <
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) := by
      have hCast : (cap : ℚ) = (Nat.ceil (graphK Sn) : ℚ) + (M : ℚ) := by simp [cap]
      change (cap : ℚ) < graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))
      have hBand' : (Nat.sqrt (2 * (n - 1)) : ℚ) / 2 - 9 / 4 <
          graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) - graphK Sn := hBand
      linarith
    refine ⟨hStarSide, fun c hc => ?_⟩
    refine ⟨?_, fun d hpath hterm => ?_⟩
    · obtain ⟨d₀, hpath₀, hd₀, hbest₀⟩ := all_orders_greedy_path n hn4 c hc
      exact ⟨d₀, hpath₀, (greedy_terminal_iff_global n hn4 d₀ hd₀).mpr hbest₀⟩
    · have hd : PrefixCode n d := greedyPath_preserves_prefixCode hc hpath
      have hbest : GlobalBest n d :=
        every_maximal_greedy_path_is_global n hn4 c d hc hpath hterm
      have hGePin : graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤
          graphK (thresholdGraph d) := globalBest_ge_optimal_pineapple hn4 hbest
      have hCapLtD : cap < Nat.ceil (graphK (thresholdGraph d)) :=
        Nat.lt_ceil.mpr (lt_of_lt_of_le hCapLtPinQ hGePin)
      have hHd : IsConnectedThresholdHierarchy (thresholdGraph d) :=
        isConnectedThresholdHierarchy_of_valid_local d hd.2.1
      have hInfo := graphRoutedSystem_engine5_iff_kemeny_le_deadline (thresholdGraph d) hHd cap
      have hNo5 : ¬ EngineReq 5 (graphRoutedSystem (thresholdGraph d) hHd cap) :=
        fun h5 => Nat.not_lt_of_ge (hInfo.2.2.2.2.2.2.1.mp h5) hCapLtD
      have hNoEnd : ¬ EndToEndCompletedRedress (graphRoutedSystem (thresholdGraph d) hHd cap) :=
        fun hE => Nat.not_lt_of_ge (hInfo.2.2.2.2.2.2.2.1.mp hE) hCapLtD
      exact ⟨hbest, hGePin, hHd, hCapLtD, hNoEnd, hNo5,
        hInfo.2.2.2.2.2.2.2.2.1.mpr hCapLtD,
        ⟨fixedArena ⟨false, true, false, false⟩,
          graphRoutedSystem_realizes_failed_local (thresholdGraph d) hHd cap hCapLtD⟩,
        fun A hReal => moral_failure_of_no_endToEnd hNoEnd A hReal⟩

end PartIGreedyCentralization

/-! ## Part II: Two-Sided Causal Transparency vs. Arbitrary-Fraction Observational Curtain -/

section PartIICausalEpistemicCurtain

/-- Exact number of `j`-element event subsets of `Fin n` whose induced directed order under `r`
is order-isomorphic to the pattern relation `H : Fin j → Fin j → Prop`. -/
def inducedCardIsoCount {n j : ℕ} (r : Fin n → Fin n → Prop)
    (H : Fin j → Fin j → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard j).filter fun (u : Finset (Fin n)) =>
    Nonempty ((fun a b : ↥u => r a.1 b.1) ≃r H)).card

/-- Combined observable signature of a finite bounded causal history accessible through all
five global invariants (`chainHistogram`, `intervalAbundance`, `antichainHistogram`,
`degreeProfile`, `subposet3Count`), every linear Benincasa-Dowker `intervalAction`, and every
directed induced `<= k`-card isomorphism multiplicity. -/
abbrev CausalWindowSignature (k : ℕ) : Type :=
  (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) × Multiset (ℕ × ℕ) × (Subposet3 → ℕ) ×
  (ℝ → (ℕ → ℝ) → ℝ) × (∀ i : Fin (k + 1), (Fin i.val → Fin i.val → Prop) → ℕ)

/-- Evaluates the combined global-invariant, Benincasa-Dowker action, and `<= k`-deck observable
signature on any `N`-event bounded causal history `A`. -/
def causalWindowSignature (N k : ℕ) (A : BoundedCausalSet (Fin N)) :
    CausalWindowSignature k :=
  (chainHistogram A.before,
   intervalAbundance A.before,
   antichainHistogram A.before,
   degreeProfile A.before,
   subposet3Count A.before,
   intervalAction A,
   fun _i H => inducedCardIsoCount A.before H)

private def matrixMatchesIso {j : ℕ} (H : Fin j → Fin j → Prop) (M : List (List Bool)) : Bool :=
  decide (M.length = j ∧ ∃ σ : Equiv.Perm (Fin j), ∀ a b : Fin j,
    ((M.getD a.val []).getD b.val false = true) ↔ H (σ a) (σ b))

private theorem cardMatrix_entry_iff {n : ℕ} (q : Fin n → Fin n → Prop) [DecidableRel q]
    (l : List (Fin n)) {a b : ℕ} (ha : a < l.length) (hb : b < l.length) :
    (((cardMatrix q l).getD a []).getD b false = true) ↔ q (l[a]'ha) (l[b]'hb) := by
  unfold cardMatrix
  have ha' : a < (l.map fun i => l.map fun j => decide (q i j)).length := by simp [ha]
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map]
  have hb' : b < (l.map fun j => decide (q (l[a]'ha) j)).length := by simp [hb]
  rw [List.getD_eq_getElem _ _ hb', List.getElem_map, decide_eq_true_eq]

private theorem matrixMatchesIso_cardMatrix_iff {n j : ℕ} (H : Fin j → Fin j → Prop)
    (q : Fin n → Fin n → Prop) [DecidableRel q] {l : List (Fin n)}
    (hnd : l.Nodup) (hlen : l.length = j) :
    matrixMatchesIso H (cardMatrix q l) = true ↔
      Nonempty ((fun a b : ↥(l.toFinset) => q a.1 b.1) ≃r H) := by
  unfold matrixMatchesIso
  simp only [decide_eq_true_eq, cardMatrix, List.length_map, hlen, true_and]
  have hinj : Function.Injective (fun a : Fin j =>
      (⟨l[a.val]'(hlen.symm ▸ a.isLt),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩ : ↥(l.toFinset))) := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val hab))
  have hsurj : Function.Surjective (fun a : Fin j =>
      (⟨l[a.val]'(hlen.symm ▸ a.isLt),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩ : ↥(l.toFinset))) := by
    rintro ⟨x, hx⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    exact ⟨⟨idx, hlen ▸ hidx⟩, rfl⟩
  let eIdx : Fin j ≃ ↥(l.toFinset) := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have heVal : ∀ a : Fin j, (eIdx a).1 = l[a.val]'(hlen.symm ▸ a.isLt) := fun _ => rfl
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨{ toEquiv := eIdx.symm.trans σ, map_rel_iff' := ?_ }⟩
    intro x y
    obtain ⟨a, rfl⟩ := eIdx.surjective x
    obtain ⟨b, rfl⟩ := eIdx.surjective y
    have h1 := hσ a b
    change (((cardMatrix q l).getD a.val []).getD b.val false = true) ↔ H (σ a) (σ b) at h1
    rw [cardMatrix_entry_iff q l (hlen.symm ▸ a.isLt) (hlen.symm ▸ b.isLt)] at h1
    simpa [heVal] using h1.symm
  · rintro ⟨iso⟩
    refine ⟨eIdx.trans iso.toEquiv, fun a b => ?_⟩
    change (((cardMatrix q l).getD a.val []).getD b.val false = true) ↔ _
    rw [cardMatrix_entry_iff q l (hlen.symm ▸ a.isLt) (hlen.symm ▸ b.isLt)]
    simpa [heVal] using (iso.map_rel_iff (a := eIdx a) (b := eIdx b)).symm

private theorem pairwise_lt_sublist_local {α : Type*} [LinearOrder α] :
    ∀ {L l : List α}, L.Pairwise (· < ·) → l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ L) → l.Sublist L
  | _, [], _, _, _ => List.nil_sublist _
  | [], _ :: _, _, _, hsub => False.elim (List.not_mem_nil (hsub _ List.mem_cons_self))
  | a :: as, b :: bs, hL, hl, hsub => by
    have hL' := List.pairwise_cons.mp hL
    have hl' := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp (hsub b List.mem_cons_self) with rfl | hbas
    · refine List.Sublist.cons_cons b (pairwise_lt_sublist_local hL'.2 hl'.2 ?_)
      intro x hx
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem b hx)) with rfl | hxas
      · exact False.elim (lt_irrefl x (hl'.1 x hx))
      · exact hxas
    · refine List.Sublist.cons a (pairwise_lt_sublist_local hL'.2 hl ?_)
      intro x hx
      have hab : a < b := hL'.1 b hbas
      rcases List.mem_cons.mp (hsub x hx) with hxa | hxas
      · subst hxa
        rcases List.mem_cons.mp hx with rfl | hxbs
        · exact False.elim (lt_irrefl x hab)
        · exact False.elim (lt_asymm hab (hl'.1 x hxbs))
      · exact hxas

private theorem mem_eventCards_iff_local {n j : ℕ} (l : List (Fin n)) :
    l ∈ eventCards n j ↔ l.Pairwise (· < ·) ∧ l.length = j := by
  unfold eventCards
  rw [List.mem_sublistsLen]
  constructor
  · rintro ⟨hsub, hlen⟩
    exact ⟨(List.pairwise_lt_finRange n).sublist hsub, hlen⟩
  · rintro ⟨hpw, hlen⟩
    exact ⟨pairwise_lt_sublist_local (List.pairwise_lt_finRange n) hpw
      (fun _ _ => List.mem_finRange _), hlen⟩

private theorem eventCards_countP_eq_powersetCard_local {n j : ℕ}
    (P : Finset (Fin n) → Bool) :
    (eventCards n j).countP (fun l => P l.toFinset) =
      (((Finset.univ : Finset (Fin n)).powersetCard j).filter fun u => P u = true).card := by
  have hnd : (eventCards n j).Nodup := List.nodup_sublistsLen j (List.nodup_finRange n)
  rw [List.countP_eq_length_filter]
  have hndF : ((eventCards n j).filter fun l => P l.toFinset).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hndF]
  have himg : ((eventCards n j).filter fun l => P l.toFinset).toFinset.image List.toFinset =
      ((Finset.univ : Finset (Fin n)).powersetCard j).filter fun u => P u = true := by
    ext u
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨l, ⟨hl, hPl⟩, rfl⟩
      obtain ⟨hpw, hlen⟩ := (mem_eventCards_iff_local l).mp hl
      exact ⟨by rw [List.toFinset_card_of_nodup (hpw.imp ne_of_lt), hlen], hPl⟩
    · rintro ⟨hcard, hPu⟩
      refine ⟨u.sort (· ≤ ·), ⟨?_, by simpa [Finset.sort_toFinset] using hPu⟩,
        Finset.sort_toFinset u (· ≤ ·)⟩
      rw [mem_eventCards_iff_local]
      refine ⟨((u.pairwise_sort (· ≤ ·)).and (u.sort_nodup (· ≤ ·))).imp
        (fun h => lt_of_le_of_ne h.1 h.2), by rw [Finset.length_sort, hcard]⟩
  have hinj : Set.InjOn List.toFinset
      ((((eventCards n j).filter fun l => P l.toFinset).toFinset) : Set (List (Fin n))) := by
    intro l₁ hl₁ l₂ hl₂ heq
    have hp₁ := ((mem_eventCards_iff_local l₁).mp (List.mem_filter.mp (List.mem_toFinset.mp hl₁)).1).1
    have hp₂ := ((mem_eventCards_iff_local l₂).mp (List.mem_filter.mp (List.mem_toFinset.mp hl₂)).1).1
    have hperm : l₁.Perm l₂ :=
      (List.perm_ext_iff_of_nodup (hp₁.imp ne_of_lt) (hp₂.imp ne_of_lt)).mpr fun x => by
        rw [← List.mem_toFinset, ← List.mem_toFinset, heq]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hp₁.imp le_of_lt) (hp₂.imp le_of_lt)
  rw [← himg, Finset.card_image_of_injOn hinj]

private theorem sameDeck_preserves_inducedCardIsoCount {n j : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (hdeck : SameDeck r s j) (H : Fin j → Fin j → Prop) :
    inducedCardIsoCount r H = inducedCardIsoCount s H := by
  obtain ⟨f, g, hf, hg, hperm⟩ := hdeck
  have hcp : (eventCards n j).countP (fun l => matrixMatchesIso H (cardMatrix r (f l))) =
      (eventCards n j).countP (fun l => matrixMatchesIso H (cardMatrix s (g l))) := by
    have h := hperm.countP_eq (matrixMatchesIso H)
    simpa only [List.countP_map, Function.comp_def] using h
  have hside : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (φ : List (Fin n) → List (Fin n)),
      (∀ l, (φ l).Perm l) →
      (eventCards n j).countP (fun l => matrixMatchesIso H (cardMatrix q (φ l))) =
        inducedCardIsoCount q H := by
    intro q _ φ hφ
    let P : Finset (Fin n) → Bool :=
      fun u => decide (Nonempty ((fun a b : ↥u => q a.1 b.1) ≃r H))
    have hcongr : (eventCards n j).countP (fun l => matrixMatchesIso H (cardMatrix q (φ l))) =
        (eventCards n j).countP (fun l => P l.toFinset) := by
      apply List.countP_congr
      intro l hl
      obtain ⟨hpw, hlen⟩ := (mem_eventCards_iff_local l).mp hl
      have hndL : l.Nodup := hpw.imp ne_of_lt
      have hndφ : (φ l).Nodup := (hφ l).nodup_iff.mpr hndL
      have hlenφ : (φ l).length = j := (hφ l).length_eq.trans hlen
      have hset : (φ l).toFinset = l.toFinset := by
        ext x
        simp [(hφ l).mem_iff]
      rw [matrixMatchesIso_cardMatrix_iff H q hndφ hlenφ, hset]
      simp [P]
    rw [hcongr, eventCards_countP_eq_powersetCard_local P]
    unfold inducedCardIsoCount
    congr 1
  rw [← hside r f hf, ← hside s g hg]
  exact hcp

private theorem causalWindowSignature_eq_of_collision {N k : ℕ}
    (P Q : BoundedCausalSet (Fin N)) [da : DecidableRel P.before] [db : DecidableRel Q.before]
    (h5 : SameFiveInvariants P Q)
    (hdecks : ∀ i : Fin (k + 1), SameDeck P.before Q.before i) :
    causalWindowSignature N k P = causalWindowSignature N k Q := by
  have hda : Classical.decRel P.before = da := Subsingleton.elim _ _
  have hdb : Classical.decRel Q.before = db := Subsingleton.elim _ _
  unfold causalWindowSignature
  have hch : @chainHistogram (Fin N) _ _ P.before (Classical.decRel P.before) =
      @chainHistogram (Fin N) _ _ Q.before (Classical.decRel Q.before) := by
    rw [hda, hdb]; exact funext h5.1
  have hiv : @intervalAbundance (Fin N) _ P.before (Classical.decRel P.before) =
      @intervalAbundance (Fin N) _ Q.before (Classical.decRel Q.before) := by
    rw [hda, hdb]; exact funext h5.2.1
  have han : @antichainHistogram (Fin N) _ _ P.before (Classical.decRel P.before) =
      @antichainHistogram (Fin N) _ _ Q.before (Classical.decRel Q.before) := by
    rw [hda, hdb]; exact funext h5.2.2.1
  have hdg : @degreeProfile (Fin N) _ P.before (Classical.decRel P.before) =
      @degreeProfile (Fin N) _ Q.before (Classical.decRel Q.before) := by
    rw [hda, hdb]; exact h5.2.2.2.1
  have htr : @subposet3Count (Fin N) _ _ P.before (Classical.decRel P.before) =
      @subposet3Count (Fin N) _ _ Q.before (Classical.decRel Q.before) := by
    rw [hda, hdb]; exact funext h5.2.2.2.2
  have hact : @intervalAction N P (Classical.decRel P.before) =
      @intervalAction N Q (Classical.decRel Q.before) := by
    rw [hda, hdb]
    funext v c
    unfold intervalAction
    apply congrArg (v * (N : ℝ) + ·)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun x : ℕ => c m * (x : ℝ)) (h5.2.1 m)
  refine Prod.ext hch (Prod.ext hiv (Prod.ext han (Prod.ext hdg (Prod.ext htr (Prod.ext hact ?_)))))
  funext i H
  exact sameDeck_preserves_inducedCardIsoCount P.before Q.before (hdecks i) H

private theorem isoOrDual_symm_local {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (h : IsoOrDual r s) : IsoOrDual s r := by
  rcases h with h1 | h2
  · exact Or.inl (h1.elim fun e => ⟨e.symm⟩)
  · exact Or.inr (h2.elim fun e => ⟨⟨e.toEquiv.symm, fun {a b} => by
      have h1 := e.map_rel_iff (a := e.symm b) (b := e.symm a)
      change r (e.symm b) (e.symm a) ↔ s a b
      have h2 : s a b ↔ r (e.symm b) (e.symm a) := by
        simpa [DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.flipRel] using h1
      exact h2.symm⟩⟩)

/-- **Part II Crown-Jewel Theorem: Two-Sided Causal Transparency vs. Arbitrary-Fraction
Observational Curtain (`XFER.CGEL.CAUSAL_CURTAIN`):**
Establishes the sharp two-sided epistemic boundary on finite causal histories:
1. **Transparency side:**
   - Every finite causal history `P : CausalSet α` (`α, β : Type`) with at most one induced
     `2 + 2` parallel-branch crossing (`(twoChainCards P.before).card <= 1`, including every
     `2 + 2`-free interval-order history) is uniquely reconstructed up to isomorphism from just
     its `degreeProfile` and 4-chain count (`chainHistogram _ 4`) alone.
   - Every genuine five-invariant causal collision (`SameFiveInvariants P Q ∧ ¬ IsoOrDual`) MUST
     contain at least `2` distinct `2 + 2` parallel-branch crossings on BOTH sides.
   - Through `n <= 9` events, for **bounded** causal orders (having global minimum and maximum
     events), two scalar moments (`degreeMoment` and `deckMoment`) already force `IsoOrDual`.
2. **Sharp onset, refutation of equality with `2 * k + 2`, and logarithmic excess rate:**
   - Exact four-deck collision minimum: `sInf (CollisionSizes 4) = 10` and
     `sInf (ConnectedCollisionSizes 4) = 10`.
   - Strict improvements refuting **equality** with the `2 * k + 2` upper bound (which remains
     valid for all `k >= 4`) at `k = 7` (`<= 15 < 16`), `k = 8` (`<= 16 < 18`), and `k = 9`
     (`<= 18 < 20`).
   - Quantitative logarithmic excess decay: for every `m : ℕ`, eventually
     `m * Nat.log 2 k * (sInf (ConnectedCollisionSizes k) - k) <= (m + 1) * k`.
3. **Existential arbitrary-fraction observational curtain:**
   - For EVERY real observation fraction `α < 1` (including `α = 99 / 100`), there exist a
     witnessing pair `(k, N)` with `4 <= k`, `k + 3 <= N`, and maximum observed local card size
     `k > α * N` (`α * (N : ℝ) < (k : ℝ)`), and two interior-connected, non-isomorphic, non-dual
     bounded causal histories `P, Q : BoundedCausalSet (Fin N)` agreeing on ALL FIVE global
     invariants AND EVERY directed `<= k`-deck (`SameDeck`), yielding identical
     `causalWindowSignature N k` and forbidding ANY readout factoring through
     `CausalWindowSignature k` from deciding the `IsoOrDual` class of `P` (via
     `no_readout_of_fiber_split`), whereas full-order observation `k >= N` does reconstruct
     `IsoOrDual`.

Scriptural resonance (Deuteronomy 29:29; 1 Corinthians 13:9-12): revealed local invariants
completely determine simple causal histories, yet for any fixed fraction `α < 1` of the whole,
there exist witnessing pairs `(k, N)` with `k + 3 <= N` and maximum observed card size `k > α * N`
whose distinct global causal orders remain indistinguishable to every readout factoring through
`CausalWindowSignature k` (whereas full-order observation `k >= N` does reconstruct `IsoOrDual`). -/
theorem causal_transparency_and_arbitrary_fraction_curtain :
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (P : CausalSet α) (Q : CausalSet β) [DecidableRel P.before] [DecidableRel Q.before],
      degreeProfile P.before = degreeProfile Q.before →
      chainHistogram P.before 4 = chainHistogram Q.before 4 →
      (twoChainCards P.before).card ≤ 1 →
      Nonempty (P.before ≃r Q.before)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (P : BoundedCausalSet α) (Q : BoundedCausalSet β)
      [DecidableRel P.before] [DecidableRel Q.before],
      SameFiveInvariants P Q → ¬ IsoOrDual P.before Q.before →
      2 ≤ (twoChainCards P.before).card ∧ 2 ≤ (twoChainCards Q.before).card) ∧
    (∀ {n : ℕ}, n ≤ 9 →
      ∀ (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before],
        degreeMoment A.before = degreeMoment B.before →
        deckMoment A.before = deckMoment B.before →
        IsoOrDual A.before B.before) ∧
    (sInf (CollisionSizes 4) = 10 ∧ sInf (ConnectedCollisionSizes 4) = 10) ∧
    (sInf (CollisionSizes 7) ≤ 15 ∧ sInf (ConnectedCollisionSizes 7) ≤ 15 ∧
      sInf (CollisionSizes 7) < 2 * 7 + 2 ∧ sInf (ConnectedCollisionSizes 7) < 2 * 7 + 2) ∧
    (sInf (CollisionSizes 8) ≤ 16 ∧ sInf (ConnectedCollisionSizes 8) ≤ 16 ∧
      sInf (CollisionSizes 8) < 2 * 8 + 2 ∧ sInf (ConnectedCollisionSizes 8) < 2 * 8 + 2) ∧
    (sInf (ConnectedCollisionSizes 9) ≤ 18 ∧ sInf (ConnectedCollisionSizes 9) < 2 * 9 + 2) ∧
    (∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K,
      m * Nat.log 2 k * (sInf (CollisionSizes k) - k) ≤ (m + 1) * k ∧
      m * Nat.log 2 k * (sInf (ConnectedCollisionSizes k) - k) ≤ (m + 1) * k) ∧
    (∀ α : ℝ, α < 1 →
      ∃ k N : ℕ, 4 ≤ k ∧ k + 3 ≤ N ∧ α * (N : ℝ) < (k : ℝ) ∧
        ∃ (P Q : BoundedCausalSet (Fin N)) (_ : DecidableRel P.before) (_ : DecidableRel Q.before),
          InteriorConnected P ∧ InteriorConnected Q ∧
          SameFiveInvariants P Q ∧
          (∀ i : Fin (k + 1), SameDeck P.before Q.before i) ∧
          ¬ IsoOrDual P.before Q.before ∧
          causalWindowSignature N k P = causalWindowSignature N k Q ∧
          ¬ ∃ test : CausalWindowSignature k → Prop,
            ∀ H : BoundedCausalSet (Fin N),
              test (causalWindowSignature N k H) ↔ IsoOrDual H.before P.before) := by
  refine ⟨fun P Q _ _ hdeg hch hsmall => iso_of_single_two_chain_card P Q hdeg hch hsmall,
    fun P Q _ _ h5 hne => collision_two_chain_floor P Q h5 hne,
    fun hn A B _ _ hd hq => two_moments_reconstruct hn A B hd hq,
    exact_four_deck,
    ⟨Nat.sInf_le unrestricted_fifteen, Nat.sInf_le connected_fifteen, strict_seven.1, strict_seven.2⟩,
    ⟨Nat.sInf_le unrestricted_sixteen, Nat.sInf_le connected_sixteen, strict_eight.1, strict_eight.2⟩,
    ⟨Nat.sInf_le connected_eighteen, strict_nine.2⟩,
    causal_deck_minimum_log_rates,
    fun α hα => ?_⟩
  have hExistsPair : ∃ k N : ℕ, 4 ≤ k ∧ k + 3 ≤ N ∧ α * (N : ℝ) < (k : ℝ) ∧
      N ∈ ConnectedCollisionSizes k := by
    by_cases hpos : 0 < α
    · have hgt1 : (1 : ℝ) < 1 / α := by
        rw [lt_div_iff₀ hpos]
        linarith
      have hEv := causal_deck_minimum_ratios.2.eventually (gt_mem_nhds hgt1)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hEv
      let k : ℕ := max 4 K
      have hk4 : 4 ≤ k := le_max_left 4 K
      have hkK : K ≤ k := le_max_right 4 K
      have hRatio : ((sInf (ConnectedCollisionSizes k) : ℕ) : ℝ) / (k : ℝ) < 1 / α := hK k hkK
      have hne : (ConnectedCollisionSizes k).Nonempty :=
        ⟨2 * k + 2, connected_five_invariant_causal_deck_linear_bounds.2.2.1 k hk4⟩
      have hMem : sInf (ConnectedCollisionSizes k) ∈ ConnectedCollisionSizes k := Nat.sInf_mem hne
      have hFloor : k + 3 ≤ sInf (ConnectedCollisionSizes k) :=
        (le_max_right 8 (k + 3)).trans
          ((connected_five_invariant_causal_deck_linear_bounds.1 k).1.trans
            (connected_five_invariant_causal_deck_linear_bounds.1 k).2.1)
      have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hFrac : α * ((sInf (ConnectedCollisionSizes k) : ℕ) : ℝ) < (k : ℝ) := by
        rw [div_lt_div_iff₀ hkPos hpos] at hRatio
        linarith
      exact ⟨k, sInf (ConnectedCollisionSizes k), hk4, hFloor, hFrac, hMem⟩
    · have hαLe : α ≤ 0 := not_lt.mp hpos
      have hne : (ConnectedCollisionSizes 4).Nonempty :=
        ⟨2 * 4 + 2, connected_five_invariant_causal_deck_linear_bounds.2.2.1 4 le_rfl⟩
      have hMem : sInf (ConnectedCollisionSizes 4) ∈ ConnectedCollisionSizes 4 := Nat.sInf_mem hne
      have hFloor : 4 + 3 ≤ sInf (ConnectedCollisionSizes 4) :=
        (le_max_right 8 (4 + 3)).trans
          ((connected_five_invariant_causal_deck_linear_bounds.1 4).1.trans
            (connected_five_invariant_causal_deck_linear_bounds.1 4).2.1)
      have hNnonneg : (0 : ℝ) ≤ ((sInf (ConnectedCollisionSizes 4) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hProdLe : α * ((sInf (ConnectedCollisionSizes 4) : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hαLe hNnonneg
      exact ⟨4, sInf (ConnectedCollisionSizes 4), le_rfl, hFloor, by push_cast; linarith, hMem⟩
  obtain ⟨k, N, hk4, hFloor, hFrac, P, Q, da, db, h5, hdecks, hne, hConnP, hConnQ⟩ := hExistsPair
  have hSigEq : causalWindowSignature N k P = causalWindowSignature N k Q :=
    causalWindowSignature_eq_of_collision P Q h5 hdecks
  have hReflP : IsoOrDual P.before P.before := Or.inl ⟨RelIso.refl P.before⟩
  have hNotQP : ¬ IsoOrDual Q.before P.before := fun h => hne (isoOrDual_symm_local h)
  have hNoReadout :
      ¬ ∃ test : CausalWindowSignature k → Prop,
        ∀ H : BoundedCausalSet (Fin N),
          test (causalWindowSignature N k H) ↔ IsoOrDual H.before P.before :=
    no_readout_of_fiber_split (observe := causalWindowSignature N k)
      (P := fun H => IsoOrDual H.before P.before) (x := P) (y := Q) hSigEq hReflP hNotQP
  exact ⟨k, N, hk4, hFloor, hFrac, P, Q, da, db, hConnP, hConnQ, h5, hdecks, hne, hSigEq, hNoReadout⟩

end PartIICausalEpistemicCurtain

/-! ## Part III: Quadratic Oversight Cost of Union-Closed Coalition Anti-Capture -/

section PartIIIQuadraticOversightFloor

/-- A 4-uniform oversight charter family over `n` core stakeholders: every authorized charter
quorum `g ∈ G` consists of exactly `4` core stakeholders. -/
def OversightCharterFamily (n : ℕ) (G : Family (Fin n)) : Prop :=
  FourUniform G

/-- Core majority anti-capture anchor: NO finite union-closed governance extension containing `G`
(even with arbitrary external shadow actors `T`) can dilute every core stakeholder in `Fin n`
strictly below 50% participation across authorized coalition resolutions. -/
def EnforcesCoreMajorityAnchor {n : ℕ} (G : Family (Fin n)) : Prop :=
  ¬ HasDeficientExtension G

private def popcount10 (a : ℕ) : ℕ :=
  (List.range 10).countP (fun i => a.testBit i)

private def listNodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupNat xs

private theorem listNodupNat_sound : ∀ {xs : List ℕ}, listNodupNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, listNodupNat_sound h.2⟩

private def isFourUniform20Masks10 (A : List ℕ) : Bool :=
  (A.length == 20) && listNodupNat A && A.all (fun a => decide (a < 1024) && (popcount10 a == 4))

private theorem survivors_all_fourUniform20 :
    survivors.all isFourUniform20Masks10 = true := by
  decide +kernel

private theorem card_maskSet_ten_eq_popcount10 (a : ℕ) :
    (maskSet 10 a).card = popcount10 a := by
  have hfilt : maskSet 10 a = Finset.univ.filter (fun i : Fin 10 => a.testBit i.val = true) := by
    ext i
    simp [mem_maskSet]
  rw [hfilt]
  have hfin : (Finset.univ.filter (fun i : Fin 10 => a.testBit i.val = true)).card =
      (List.finRange 10).countP (fun i : Fin 10 => a.testBit i.val) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
    congr 1
    ext i
    simp
  rw [hfin]
  have hmap : (List.finRange 10).map Fin.val = List.range 10 := by decide +kernel
  rw [popcount10, ← hmap, List.countP_map]
  rfl

private theorem survivor_fourUniform_and_card20 {A : List ℕ} (hA : A ∈ survivors) :
    OversightCharterFamily 10 (maskFamily 10 A) ∧ (maskFamily 10 A).card = 20 := by
  have hchk := List.all_eq_true.mp survivors_all_fourUniform20 A hA
  unfold isFourUniform20Masks10 at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hlen, hndB⟩, hbits⟩ := hchk
  have hnd : A.Nodup := listNodupNat_sound hndB
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨a, haA, rfl⟩ := mem_maskFamily.mp hs
    rw [card_maskSet_ten_eq_popcount10, (hbits a haA).2]
  · unfold maskFamily
    have hinj : Set.InjOn (maskSet 10) (A.toFinset : Set ℕ) := by
      intro a ha b hb hab
      have haLt : a < 2 ^ 10 := by
        have := (hbits a (List.mem_toFinset.mp ha)).1; omega
      have hbLt : b < 2 ^ 10 := by
        have := (hbits b (List.mem_toFinset.mp hb)).1; omega
      have hFin : (⟨a, haLt⟩ : Fin (2 ^ 10)) = ⟨b, hbLt⟩ :=
        (maskSet_bijective 10).1 hab
      exact congrArg Fin.val hFin
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd, hlen]

private theorem hasDeficientExtension_of_subset {n : ℕ} {G' G : Family (Fin n)}
    (hsub : G' ⊆ G) (hdef : HasDeficientExtension G) :
    HasDeficientExtension G' := by
  obtain ⟨T, ft, dt, A, hgens, hclosed, hlt⟩ := hdef
  exact ⟨T, ft, dt, A, fun g hg => hgens g (hsub hg), hclosed, hlt⟩

/-- **Part III Crown-Jewel Theorem: Quadratic Worst-Case Oversight Cost of Union-Closed Coalition
Anti-Capture (`XFER.CGEL.QUADRATIC_QUORUM`):**
Establishes the sharp quadratic scaling barrier for the **universal / worst-case forcing
threshold** `fcFour n` over 4-stakeholder oversight charter families against union-closed
shadow-actor dilution (guaranteeing that EVERY arbitrary 4-uniform charter family of at least
`fcFour n` quorums enforces `EnforcesCoreMajorityAnchor` without relying on special structural
design; specially constructed linear-size families of size `n` can still enforce the anchor for
`n >= 20`):
1. **Unconditional quadratic bounds and `Theta(n ^ 2)` scaling:**
   For every `n : ℕ`, `n ^ 2 + 4 <= 4 * fcFour n + 3 * n` and `fcFour n <= 18 * n * (n - 1) + 1`,
   with `(fun n : ℕ => (fcFour n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2)`.
2. **Every linear charter budget admits failing configurations at scale:**
   For EVERY linear charter slope `L : ℕ`, setting `N = 4 * L + 4`, for ALL `n >= N`:
   - `L * n < fcFour n`;
   - There exists a 4-uniform oversight charter family `G : Family (Fin n)` of EXACT size
     `G.card = L * n` failing `EnforcesCoreMajorityAnchor G` (admitting a finite union-closed
     shadow-actor extension diluting every core stakeholder strictly below `50%`);
   - There exists a maximal failing 4-uniform oversight charter family `Gmax : Family (Fin n)` of
     EXACT size `Gmax.card = fcFour n - 1` (`L * n <= Gmax.card`) failing
     `EnforcesCoreMajorityAnchor Gmax`.
3. **Ten-stakeholder lower bound and 75 certified survivor anchors:**
   - At `n = 10`, `20 <= fcFour 10` (with recurrence lifts `41 <= fcFour 14`, `70 <= fcFour 18`,
     `107 <= fcFour 22`), and Mingchang Liu's 19-charter witness `blocks10_19` satisfies
     `OversightCharterFamily 10 blocks10_19 ∧ blocks10_19.card = 19 ∧ ¬ EnforcesCoreMajorityAnchor blocks10_19`.
   - Conversely, `FCPositive.survivors` contains `75` distinct listed 20-charter 4-uniform
     families on `Fin 10`, and EVERY `A ∈ FCPositive.survivors` unconditionally satisfies
     `OversightCharterFamily 10 (maskFamily 10 A) ∧ (maskFamily 10 A).card = 20 ∧ EnforcesCoreMajorityAnchor (maskFamily 10 A)`.
   - Scope note: exhaustive 20-charter case coverage reducing `fcFour 10 <= 20` to these 75
     survivors is replayed externally in the companion archive and is not assumed inside Lean.

Scriptural resonance (Ecclesiastes 4:12; Proverbs 15:22; Deuteronomy 19:15): without specialized
design, arbitrary linear-sized 4-witness charter schedules admit failing configurations at every
scale `n >= 4 * L + 4`; universally guaranteeing core-majority anchoring across all arbitrary
4-uniform charter families requires quadratic (`Theta(n ^ 2)`) quorum count. -/
theorem union_closed_four_quorum_quadratic_oversight_floor :
    (∀ n : ℕ, n ^ 2 + 4 ≤ 4 * fcFour n + 3 * n ∧ fcFour n ≤ 18 * n * (n - 1) + 1) ∧
    ((fun n : ℕ => (fcFour n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ∧
    (∀ L : ℕ, ∃ N : ℕ, N = 4 * L + 4 ∧ ∀ n : ℕ, N ≤ n →
      L * n < fcFour n ∧
      (∃ G : Family (Fin n), OversightCharterFamily n G ∧ G.card = L * n ∧
        ¬ EnforcesCoreMajorityAnchor G) ∧
      (∃ Gmax : Family (Fin n), OversightCharterFamily n Gmax ∧
        Gmax.card = fcFour n - 1 ∧ L * n ≤ Gmax.card ∧
        ¬ EnforcesCoreMajorityAnchor Gmax)) ∧
    (20 ≤ fcFour 10 ∧ 41 ≤ fcFour 14 ∧ 70 ≤ fcFour 18 ∧ 107 ≤ fcFour 22 ∧
      OversightCharterFamily 10 blocks10_19 ∧ blocks10_19.card = 19 ∧
      ¬ EnforcesCoreMajorityAnchor blocks10_19) ∧
    (survivors.length = 75 ∧ survivors.Nodup ∧
      ∀ A ∈ survivors,
        OversightCharterFamily 10 (maskFamily 10 A) ∧
        (maskFamily 10 A).card = 20 ∧
        EnforcesCoreMajorityAnchor (maskFamily 10 A)) := by
  have h10 := frankl_fc4_10_ge_20_and_recurrence_lifts
  refine ⟨fun n => ⟨fcFour_lower n, fcFour_upper n⟩,
    fcFour_theta,
    fun L => ⟨4 * L + 4, rfl, fun n hn => ?_⟩,
    ⟨h10.2.2.2.2.2.2.2.1, h10.2.2.2.2.2.2.2.2.1, h10.2.2.2.2.2.2.2.2.2.1,
      h10.2.2.2.2.2.2.2.2.2.2, h10.2.1, h10.1, not_not.mpr h10.2.2.2.2.2.2.1⟩,
    ⟨survivor_counts.1, survivor_counts.2, fun A hA =>
      let ⟨hu, hc⟩ := survivor_fourUniform_and_card20 hA
      ⟨hu, hc, all_survivors_positive A hA⟩⟩⟩
  have hLow := fcFour_lower n
  have hSq : (4 * L + 4) * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hLnLt : L * n < fcFour n := by
    have h4 : 4 * (L * n) + 3 * n < n ^ 2 + 4 := by
      rw [sq]
      nlinarith
    omega
  have hFcPos : 1 ≤ fcFour n := by omega
  have hNotLeMax : ¬ fcFour n ≤ fcFour n - 1 := by omega
  have hExMax : ∃ Gmax : Family (Fin n), FourUniform Gmax ∧
      fcFour n - 1 ≤ Gmax.card ∧ HasDeficientExtension Gmax := by
    have h := (fc_four_forcing_threshold n (fcFour n - 1)).not.mp hNotLeMax
    push Not at h
    exact h
  obtain ⟨Gmax, hUmax, hGeMax, hDefMax⟩ := hExMax
  have hLtFc : Gmax.card < fcFour n := by
    by_contra hge
    exact (fc_four_forcing_threshold n (fcFour n)).mp le_rfl Gmax hUmax (not_lt.mp hge) hDefMax
  have hEqMax : Gmax.card = fcFour n - 1 := by omega
  have hLnLeMax : L * n ≤ Gmax.card := by omega
  obtain ⟨G, hSub, hCardG⟩ := Finset.exists_subset_card_eq hLnLeMax
  have hUG : OversightCharterFamily n G := fun g hg => hUmax g (hSub hg)
  have hDefG : HasDeficientExtension G := hasDeficientExtension_of_subset hSub hDefMax
  exact ⟨hLnLt, ⟨G, hUG, hCardG, not_not.mpr hDefG⟩,
    ⟨Gmax, hUmax, hEqMax, hLnLeMax, not_not.mpr hDefMax⟩⟩

/-- **Sharp `1 / 4` Asymptotic Governance Counting Interface (`XFER.CGEL.QUARTER_INTERFACE`):**
Exports `FCAsym.fcFour_tendsto_quarter_of_counts` cleanly in institutional governance vocabulary
(`OversightCharterFamily`, `EnforcesCoreMajorityAnchor`), alongside the unconditional normalized
bounds `(1 / 4) - (3 / 4) * n⁻¹ <= fcFour n / n ^ 2 <= 18` for all `n >= 1`.

Scope note (epistemic honesty): the written heavy-component counting bound feeding the premise
`4 * G.card <= n ^ 2 + C * n * (r + 1)` is external to the current Lean kernel proof; this
theorem certifies the exact conditional reduction to `fcFour n / n ^ 2 -> 1 / 4` and leaves
in-kernel formalization of that heavy-component counting bound explicitly open. -/
theorem four_quorum_quarter_asymptotic_interface :
    (∀ C : ℕ,
      (∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 4 * n * 7 ^ r ≤ 8 ^ r →
        ∀ G : Family (Fin n), OversightCharterFamily n G → ¬ EnforcesCoreMajorityAnchor G →
          4 * G.card ≤ n ^ 2 + C * n * (r + 1)) →
      Tendsto (fun n : ℕ => (fcFour n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 ((1 : ℝ) / 4))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (1 : ℝ) / 4 - (3 / 4) * (n : ℝ)⁻¹ ≤ (fcFour n : ℝ) / (n : ℝ) ^ 2 ∧
      (fcFour n : ℝ) / (n : ℝ) ^ 2 ≤ 18) := by
  constructor
  · intro C hUpper
    apply fcFour_tendsto_quarter_of_counts C
    filter_upwards [hUpper] with n hBound r hr G hU hPoonen
    have hDef : HasDeficientExtension G :=
      (deficient_extension_iff_strict_separator G).mpr
        ((poonen_nonFC_iff_strict_separator G).mp hPoonen)
    exact hBound r hr G hU (not_not.mpr hDef)
  · intro n hn
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hSqPos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnPos
    constructor
    · have hLow : (n : ℝ) ^ 2 + 4 ≤ 4 * (fcFour n : ℝ) + 3 * (n : ℝ) := by
        exact_mod_cast fcFour_lower n
      rw [le_div_iff₀ hSqPos]
      have hEq : ((1 : ℝ) / 4 - (3 / 4) * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 =
          ((n : ℝ) ^ 2 - 3 * (n : ℝ)) / 4 := by
        field_simp
      linarith
    · have hUp : fcFour n ≤ 18 * n * (n - 1) + 1 := fcFour_upper n
      have hMul : 18 * n * (n - 1) + 18 * n = 18 * n ^ 2 := by
        rw [← mul_add_one, Nat.sub_add_cancel hn]
        ring
      have hLe : fcFour n ≤ 18 * n ^ 2 := by omega
      have hLeR : (fcFour n : ℝ) ≤ 18 * (n : ℝ) ^ 2 := by exact_mod_cast hLe
      rw [div_le_iff₀ hSqPos]
      linarith

end PartIIIQuadraticOversightFloor

end

/-! ## Part IV: Pruned Transfer Atlas (`XFER.CGEL.*`), Master Theorem, Witness, and Kernel Audit -/

/-- Direct-pruned cross-layer transfer catalog (`XFER.CGEL.*`) spanning all four
`TransferKind` modes (`.forbids`, `.prices`, `.shapes`, `.leavesOpen`) across Parts I, II, and
III, with each entry matched 1-for-1 to its unique local target theorem. The `CanonicalNode`
endpoint labels (`sourceNode`, `targetNode`) serve as architectural/interpretive metadata, while
the mechanical compile-time audit certifies the pruned `.thmInfo` theorem-to-theorem proof
dependency from `sourceLawName` to `targetConsequenceName`. -/
def combinatorialGovernanceTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.mkPrefixed "XFER.CGEL." "GREEDY_CAPTURE"
      .r2_causalRole .r8_moralObligation
      ``every_maximal_greedy_path_is_global
      ``greedy_centralization_breaks_covenant_redress .forbids
      ["any stable moderate capture plateau on 01-prefixed connected threshold hierarchies of order n >= 4, or any fixed deadline slack M above S_n surviving maximal greedy single-bit centralization at all scales n >= (2 * M + 7)^2 + 1"]
      "All-orders strict single-bit ascent and maximal greedy convergence to GlobalBest drive every maximal greedy path from a 01-prefixed threshold hierarchy to a global Kemeny maximizer (noting that non-isomorphic maximizers can tie, e.g. at order 21), whose Theta(sqrt(n)) excess over the flat star S_n (which itself has graphK = n - 3 / 2) breaks EndToEndCompletedRedress, EngineReq 5, CompleteRedress, ValueBridge, and CovenantLoveCreator across all execution-level-coupled arenas above any fixed slack M at all scales n >= (2 * M + 7)^2 + 1 while S_n constructively realizes covenantPolicy."
      "Non-threshold governance graphs, truncated non-maximal paths, non-greedy multi-bit constitutional resets, and stochastic queueing dynamics beyond deterministic Nat.ceil(graphK G) expected random-target hitting-time budgeting."
      "All 01-prefixed connected threshold hierarchies of order n >= 4, all finite deadline slacks M : Nat, and all ExecutionLevelRealization-coupled CreatorMoralArena models."
  , ConstraintTransfer.mkPrefixed "XFER.CGEL." "CAUSAL_CURTAIN"
      .informationalQuantumSubstrate .r1_disposition
      ``no_readout_of_fiber_split
      ``causal_transparency_and_arbitrary_fraction_curtain .shapes
      ["any universal readout factoring through CausalWindowSignature k that decides IsoOrDual across all witnessing pairs (k, N) with k + 3 <= N and maximum observed card size k > alpha * N for a fixed fraction alpha < 1"]
      "Coupling no_readout_of_fiber_split with DeckPaths.Fold.causal_deck_minimum_ratios, DeckPaths.Fold.causal_deck_minimum_log_rates, DeckLocal.Ideal crossing rigidity, DeckFour.exact_four_deck, and DeckGraphs refutations of equality with 2k + 2 shapes the two-sided causal epistemic boundary: histories with at most one induced 2 + 2 crossing are uniquely reconstructed from degreeProfile and chainHistogram 4 alone (and all collisions require >= 2 crossings per side, with bounded n <= 9 two-moment reconstruction, exact N_4 = 10, and equality with 2k + 2 refuted at k = 7, 8, 9), while for every alpha < 1 there exist a witnessing pair (k, N) with k >= 4, k + 3 <= N, and maximum observed card size k > alpha * N admitting non-isomorphic, non-dual connected histories sharing the exact same CausalWindowSignature k (whereas full-order observation k >= N does reconstruct IsoOrDual)."
      "Exact sharp values of sInf (ConnectedCollisionSizes k) for general k >= 5 and observables outside the witnessing partial-window signature CausalWindowSignature k (full-order k >= N decks do belong to CausalWindowSignature k and reconstruct IsoOrDual)."
      "All finite CausalSet and BoundedCausalSet models on Fin N, all real observation fractions alpha < 1, and all readouts factoring through CausalWindowSignature k on partial windows k + 3 <= N."
  , ConstraintTransfer.mkPrefixed "XFER.CGEL." "QUADRATIC_QUORUM"
      .informationalQuantumSubstrate .r2_causalRole
      ``fc_four_forcing_threshold
      ``union_closed_four_quorum_quadratic_oversight_floor .prices
      ["any linear charter budget L * n universally forcing EnforcesCoreMajorityAnchor across all arbitrary 4-uniform charter families at scales n >= 4 * L + 4, or any 19-charter threshold forcing core majority anchoring at n = 10"]
      "Coupling fc_four_forcing_threshold with FCAsym.fcFour_lower, FCAsym.fcFour_upper, FCAsym.fcFour_theta, frankl_fc4_10_ge_20_and_recurrence_lifts, and FCPositive.all_survivors_positive prices worst-case universal forcing across all 4-uniform charter families at Theta(n^2) charters (n^2 + 4 <= 4 * fcFour n + 3 * n and fcFour n <= 18 * n * (n - 1) + 1), proving existential failing charter families of exact sizes L * n and fcFour n - 1 for all n >= 4 * L + 4 (while specially designed linear-size families of size n can still succeed for n >= 20), and certifying in Lean the n = 10 lower bound (blocks10_19, 20 <= fcFour 10, plus recurrence lifts) together with all 75 listed 20-charter survivor anchors in FCPositive.survivors."
      "In-kernel Lean formalization of the exhaustive 20-charter case-coverage step for fcFour 10 <= 20 (external to Lean), specially structured sub-quadratic charter designs, exact sharp values of fcFour n for larger n, and uniform charter arities other than 4."
      "All 4-uniform Family (Fin n) oversight charter families, all linear slopes L : Nat, and all finite union-closed governance extensions with arbitrary shadow actors."
  , ConstraintTransfer.mkPrefixed "XFER.CGEL." "QUARTER_INTERFACE"
      .informationalQuantumSubstrate .r1_disposition
      ``deficient_extension_iff_strict_separator
      ``four_quorum_quarter_asymptotic_interface .leavesOpen
      ["normalized four-quorum forcing density fcFour n / n^2 falling below 1 / 4 - 3 / (4 * n) or exceeding 18 for any n >= 1"]
      "Translates PoonenNonFC into ¬ EnforcesCoreMajorityAnchor via deficient_extension_iff_strict_separator and poonen_nonFC_iff_strict_separator to export FCAsym.fcFour_tendsto_quarter_of_counts (fcFour n / n^2 -> 1 / 4) in governance vocabulary alongside the unconditional bounds 1 / 4 - 3 / (4 * n) <= fcFour n / n^2 <= 18."
      "Unconditional in-kernel Lean formalization of the written heavy-component counting bound 4 * G.card <= n^2 + C * n * (r + 1) (with a single uniform constant C : Nat) that feeds this sharp 1 / 4 asymptotic interface."
      "All sufficiently large n >= 1 (with a single uniform counting constant C : Nat applying eventually in n for every admissible r satisfying the logarithmic matching-radius criterion 4 * n * 7^r <= 8^r), and all 4-uniform non-anchoring oversight charter families G : Family (Fin n)."
  ]

/-- Universe-monomorphic (`levelParams = []`) grand results bundle uniting every public theorem
across Parts I, II, and III together with transfer-catalog certification. -/
def CombinatorialGovernanceAndEpistemicLimitsResults : Prop :=
  type_of% baseline_slack_scale_destroyed_by_every_greedy_trajectory ∧
  type_of% greedy_centralization_breaks_covenant_redress ∧
  type_of% causal_transparency_and_arbitrary_fraction_curtain ∧
  type_of% union_closed_four_quorum_quadratic_oversight_floor ∧
  type_of% four_quorum_quarter_asymptotic_interface ∧
  ConstraintTransfer.CatalogOk "XFER.CGEL." 4 combinatorialGovernanceTransfers

/-- **Master Synthesis Theorem (`combinatorial_governance_and_epistemic_limits_master`):**
Universe-monomorphic synthesis uniting:
1. All-orders plateau-free single-bit Kemeny centralization and all-scale breakdown of
   `EndToEndCompletedRedress`, `EngineReq 5`, `CompleteRedress`, `ValueBridge`, and
   `CovenantLoveCreator` across every fixed deadline slack `M` (coupled both at the baseline
   witness scale and uniformly for all `n >= (2 * M + 7)^2 + 1`, driven by the `Theta(sqrt(n))`
   excess over `S_n`);
2. The two-sided causal transparency vs. existential arbitrary-fraction observational curtain
   (`<= 1` crossing rigidity, `>= 2` crossing collision floor, bounded `n <= 9` two-moment
   reconstruction, exact `N_4 = 10`, strict refutations of equality with `2 * k + 2` at
   `k = 7, 8, 9`, logarithmic excess rates, and `no_readout_of_fiber_split` on
   `CausalWindowSignature k` for witnessing pairs `(k, N)` with `k + 3 <= N` and `k > α * N` for
   every real `α < 1`);
3. Quadratic `Theta(n ^ 2)` worst-case universal forcing cost of union-closed 4-quorum coalition
   anti-capture (showing every linear charter budget `L * n` admits failing configurations for
   `n >= 4 * L + 4`, certifying `20 <= fcFour 10` via `blocks10_19` alongside all 75 listed
   20-charter survivor anchors in `FCPositive.survivors`, with exhaustive 20-charter coverage for
   `fcFour 10 <= 20` external to Lean, and exporting the sharp `1 / 4` asymptotic counting
   interface);
4. The certified 4-entry direct-pruned transfer catalog `XFER.CGEL.*` covering all four
   `TransferKind` modes. -/
theorem combinatorial_governance_and_epistemic_limits_master :
    CombinatorialGovernanceAndEpistemicLimitsResults :=
  ⟨baseline_slack_scale_destroyed_by_every_greedy_trajectory,
   greedy_centralization_breaks_covenant_redress,
   causal_transparency_and_arbitrary_fraction_curtain,
   union_closed_four_quorum_quadratic_oversight_floor,
   four_quorum_quarter_asymptotic_interface,
   ConstraintTransfer.catalogOk_of_bool (by decide +kernel)⟩

-- Non-vacuous witness exercising Parts I, II, III, and IV simultaneously from the master theorem.
#ddf_witness combinatorial_governance_and_epistemic_limits_master :
    (∀ n ≥ (2 * 5 + 7) ^ 2 + 1, ∀ c : List Bool, PrefixCode n c →
      ∀ d : List Bool, Relation.ReflTransGen (GreedyFlip n) c d → (¬ ∃ e, GreedyFlip n d e) →
      ∃ hHd : IsConnectedThresholdHierarchy (thresholdGraph d),
        ¬ EndToEndCompletedRedress
            (graphRoutedSystem (thresholdGraph d) hHd
              (Nat.ceil (graphK (thresholdGraph (starCode n))) + 5)) ∧
        ¬ EngineReq 5
            (graphRoutedSystem (thresholdGraph d) hHd
              (Nat.ceil (graphK (thresholdGraph (starCode n))) + 5))) ∧
    sInf (CollisionSizes 4) = 10 ∧
    sInf (ConnectedCollisionSizes 4) = 10 ∧
    sInf (ConnectedCollisionSizes 7) < 16 ∧
    sInf (ConnectedCollisionSizes 8) < 18 ∧
    (∃ k N : ℕ, 4 ≤ k ∧ k + 3 ≤ N ∧ (99 / 100 : ℝ) * (N : ℝ) < (k : ℝ) ∧
      ∃ (P Q : BoundedCausalSet (Fin N)),
        InteriorConnected P ∧ InteriorConnected Q ∧
        ¬ IsoOrDual P.before Q.before ∧
        causalWindowSignature N k P = causalWindowSignature N k Q) ∧
    (∃ G : Family (Fin 44), OversightCharterFamily 44 G ∧ G.card = 440 ∧
      ¬ EnforcesCoreMajorityAnchor G) ∧
    20 ≤ fcFour 10 ∧
    ¬ EnforcesCoreMajorityAnchor blocks10_19 ∧
    survivors.length = 75 ∧
    (∀ A ∈ survivors, EnforcesCoreMajorityAnchor (maskFamily 10 A)) ∧
    ConstraintTransfer.CatalogOk "XFER.CGEL." 4 combinatorialGovernanceTransfers := by
  obtain ⟨_, hPartI, hPartII, hPartIII, _, hCat⟩ :=
    combinatorial_governance_and_epistemic_limits_master
  obtain ⟨_, hAllN⟩ := hPartI.2 5
  obtain ⟨_, _, _, hExact4, hStrict7, hStrict8, _, _, hCurtain⟩ := hPartII
  obtain ⟨k, N99, hk4, hFloor99, hFrac99, P, Q, _, _, hConnP, hConnQ, _, _, hNe, hSigEq, _⟩ :=
    hCurtain (99 / 100) (by norm_num)
  obtain ⟨_, _, hLinear, hTenFail, hTenSurv⟩ := hPartIII
  obtain ⟨N10, hN10Eq, hForN10⟩ := hLinear 10
  have h44 : N10 ≤ 44 := by omega
  obtain ⟨_, ⟨G44, hU44, hCard44, hFail44⟩, _⟩ := hForN10 44 h44
  refine ⟨fun n hn c hc d hpath hterm => ?_,
    hExact4.1, hExact4.2, hStrict7.2.2.2, hStrict8.2.2.2,
    ⟨k, N99, hk4, hFloor99, hFrac99, P, Q, hConnP, hConnQ, hNe, hSigEq⟩,
    ⟨G44, hU44, by simpa using hCard44, hFail44⟩,
    hTenFail.1, hTenFail.2.2.2.2.2.2, hTenSurv.1,
    fun A hA => (hTenSurv.2.2 A hA).2.2, hCat⟩
  obtain ⟨_, _, hHd, _, hNoEnd, hNo5, _, _, _⟩ := ((hAllN n hn).2 c hc).2 d hpath hterm
  exact ⟨hHd, hNoEnd, hNo5⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.CombinatorialGovernanceAndEpistemicLimits

open DDF.UnifiedReality.CombinatoricsAndGraphs.CombinatorialGovernanceAndEpistemicLimits in
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny in
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks in
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch in
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity in
open DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice in
open DDF.Foundations.ModalAndOntology in
open DDF.Meta.KernelHygieneAndVacuityAudit in
set_option maxHeartbeats 4000000 in
#ddf_audit_frontier_module {
  label := "CombinatorialGovernanceAndEpistemicLimits"
  master := some ``combinatorial_governance_and_epistemic_limits_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  masterCoverExempt := []
  nonVacuousExempt := []
  bridgeIdPrefix := "XFER.CGEL."
  transfers := AuditTransfer.ofList combinatorialGovernanceTransfers
  expectedTransferCount := some 4
  requireAllFourKinds := true
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  extraCouplings := [
    (``asymptotic_kemeny_capture_breaks_arbitrary_deadline_slack, ``baseline_slack_scale_destroyed_by_every_greedy_trajectory),
    (``every_maximal_greedy_path_is_global, ``baseline_slack_scale_destroyed_by_every_greedy_trajectory),
    (``all_orders_strict_ascent, ``greedy_centralization_breaks_covenant_redress),
    (``all_orders_terminal_iff_global, ``greedy_centralization_breaks_covenant_redress),
    (``all_orders_greedy_path, ``greedy_centralization_breaks_covenant_redress),
    (``graphRoutedSystem_engine5_iff_kemeny_le_deadline, ``greedy_centralization_breaks_covenant_redress),
    (``pineapple_capture_excess_grows_unbounded_sqrt, ``greedy_centralization_breaks_covenant_redress),
    (``complete_quorum_star_and_pineapple_latency_ordering, ``greedy_centralization_breaks_covenant_redress),
    (``execution_level_realization_exact_biconditional, ``greedy_centralization_breaks_covenant_redress),
    (``connected_five_invariant_causal_deck_linear_bounds, ``causal_transparency_and_arbitrary_fraction_curtain),
    (``frankl_fc4_10_ge_20_and_recurrence_lifts, ``union_closed_four_quorum_quadratic_oversight_floor),
    (``poonen_nonFC_iff_strict_separator, ``four_quorum_quarter_asymptotic_interface)
  ]
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
}
