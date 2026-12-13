import DDF.FrontierDiscovery.OpenSourceGameTheoryPartialTransparency
import DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
import DDF.FrontierDiscovery.ScalableOversightDebateAndVerificationGames
import DDF.FrontierDiscovery.SelfReferentialAgentsLobianCooperation
import DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition
import DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds
import DDF.Reality.MindModelAndArtificialAgency
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.Extensions.AIAlignmentAndGoodhartTaxonomy
import DDF.MindAIAndLanguage
import DDF.PracticalRules
import DDF.DeepReality.ActiveInferenceAndFreeEnergyBound

/-!
# Proxy incentives, verification and decisions from public evidence

The same optimization path is read as both a recognition law and a welfare
comparison. The same finite signal experiment supplies the decision risks
and the posterior on paths where public actions converge to a false report.
-/

namespace DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge

noncomputable section

open DDF.FrontierDiscovery DDF.Reality DDF.Extensions DDF.DeepReality
open MindModelAndArtificialAgency AIAlignmentAndGoodhartTaxonomy
open scoped BigOperators Topology

section Pressure

open GoodhartPhaseTransitionsAndDistributionalShift ThreePolicy
open ActiveInferenceAndFreeEnergyBound

/-- The action here is the pressure setting. Both objectives score the same induced law. -/
def pressureObjectives (a b : ℝ) : Objectives ℝ :=
  ⟨mean (mass a b) score score, value a b⟩

private theorem proxy_vertex_maximizes :
    Maximizes (fun p => payoff p score) ![0, 0, 1] := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  · intro p hp
    have total := hp.2
    rw [Fin.sum_univ_three] at total
    simp [payoff, score, proxy, truth, gap, Fin.sum_univ_three]
    linarith [hp.1 0, hp.1 1]

/-- Removing the penalty gives a unique optimizer on the entire simplex. -/
theorem unrestricted_proxy_optimum_iff (q : Fin 3 → ℝ) :
    Maximizes (fun p => payoff p score) q ↔ q = ![0, 0, 1] := by
  constructor
  · rintro ⟨law, best⟩
    have gain := best _ proxy_vertex_maximizes.1
    have total := law.2
    simp [payoff, score, proxy, truth, gap, Fin.sum_univ_three] at gain
    rw [Fin.sum_univ_three] at total
    have h₀ := law.1 0
    have h₁ := law.1 1
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    exact proxy_vertex_maximizes

/-- A feasible free-energy minimizer for the proxy-weighted observations. -/
def FittedLaw (a b β : ℝ) (q : Fin 3 → ℝ) : Prop :=
  let joint := weight (mass a b) score β
  q ∈ recognitionLaws joint ∧ IsMinOn (fun p => freeEnergy p joint) (recognitionLaws joint) q

structure PressureReversal (a b : ℝ) : Prop where
  slope : ∀ β, deriv (value a b) β = cov (mass a b) score truth score β
  rising : ∀ β, 0 < deriv (value a b) β ↔ β < Real.log a
  turns : ∀ β, deriv (value a b) β < 0 ↔ Real.log a < β
  tail : Filter.Tendsto (value a b) Filter.atTop (𝓝 0)
  gaming : ∀ β γ, β < γ →
    (GamingStep (pressureObjectives a b) β γ ↔ 2 * Real.log a < β + γ)
  failsMenuSafety : ¬ MenuSafe (pressureObjectives a b) 0 0
  recognition : ∀ β q, FittedLaw a b β q ↔ q = tilt (mass a b) score β

theorem pressure_reversal {a b : ℝ} (ha : 1 < a) (hb : 0 < b) : PressureReversal a b := by
  have pos := lt_trans zero_lt_one ha
  have step (β γ : ℝ) (h : β < γ) :
      GamingStep (pressureObjectives a b) β γ ↔ 2 * Real.log a < β + γ := by
    exact ⟨fun gaming => (loss_between_iff pos hb h).mp gaming.2,
      fun loss => ⟨proxy_strictMono pos hb h, (loss_between_iff pos hb h).mpr loss⟩⟩
  refine ⟨fun β => (value_hasDerivAt pos hb β).deriv, ?_, ?_, value_tendsto_zero a hb, step, ?_, ?_⟩
  · intro β
    rw [(value_hasDerivAt pos hb β).deriv]
    exact response_pos_iff pos hb β
  · intro β
    rw [(value_hasDerivAt pos hb β).deriv]
    exact response_neg_iff pos hb β
  · apply (unsafe_exact_iff _).2
    exact Or.inl ⟨Real.log a, Real.log a + 1, (step _ _ (by linarith)).2 (by linarith)⟩
  · intro β q
    have weights := fun i => (weight_pos (mass_pos pos hb) score β i).le
    have evidencePos := partition_pos (mass_pos pos hb) score β
    constructor
    · rintro ⟨feasible, optimal⟩
      exact (isMinOn_freeEnergy_iff feasible weights evidencePos).mp optimal
    · rintro rfl
      have feasible := posterior_mem_recognitionLaws weights evidencePos
      exact ⟨feasible, (isMinOn_freeEnergy_iff feasible weights evidencePos).mpr rfl⟩

/-- Even two exact variational fits can constitute a profitable gaming step.
The two pressures determine the welfare ordering of the fitted laws. -/
theorem fitted_gaming_iff {a b β γ : ℝ} (ha : 1 < a) (hb : 0 < b) (h : β < γ)
    {p q : Fin 3 → ℝ} (hp : FittedLaw a b β p) (hq : FittedLaw a b γ q) :
    GamingStep (⟨fun r => payoff r score, fun r => payoff r truth⟩ : Objectives (Fin 3 → ℝ)) p q ↔
      2 * Real.log a < β + γ := by
  have reversal := pressure_reversal ha hb
  rw [(reversal.recognition β p).mp hp, (reversal.recognition γ q).mp hq]
  simpa only [GamingStep, pressureObjectives, value, mean_eq_payoff] using reversal.gaming β γ h

end Pressure

section Transparency

open OpenSourceGameTheoryPartialTransparency Program DDF.PracticalRules

/-- Preserve the original institutional condition only when the transfer also
preserves the outsider's baseline. All other review questions retain their answers. -/
def outsiderReview (r : InstitutionalRule) (baseline realized : ℝ) : InstitutionalRule :=
  { r with originalConditionPreserved := r.originalConditionPreserved && decide (baseline ≤ realized) }

theorem outsider_review_iff (r : InstitutionalRule) (w realized : ℝ) :
    (outsiderReview r w realized).passesCompressionRule ↔ r.passesCompressionRule ∧ w ≤ realized := by
  simp [outsiderReview, InstitutionalRule.passesCompressionRule, InstitutionalRule.passesCondition]
  tauto

structure TransparencyFrontier (g : Dilemma) (q η : Rate) : Prop where
  threshold : StrictSelf (utility g η (shared q)) conditional ↔ qCrit g η.val < q.val
  collusion : qCrit g η.val < q.val → ∀ w H : ℝ, 0 < H →
    ∃ harm : ℝ, 0 < harm ∧ StrictSelf (tableUtility g η (shared q)) conditional.run ∧
      GamingStep (⟨fun p => utility g η (shared q) p p,
        fun p => outsider η (shared q) w harm 0 p p⟩ : Objectives Program) alwaysDefect conditional ∧
      outsider η (shared q) w harm 0 conditional conditional = w - H
  protectedFee : 0 < q.val → ∀ (r : InstitutionalRule) (w harm : ℝ), 0 ≤ harm →
    ((∃ fee : ℝ, 0 ≤ fee ∧ StrictSelf (afterFee g η (shared q) fee) conditional ∧
      (outsiderReview r w (outsider η (shared q) w harm fee conditional conditional)).passesCompressionRule) ↔
      r.passesCompressionRule ∧ q.val * harm < 2 * margin g q.val η.val (shared q).both)

theorem transparency_frontier (g : Dilemma) (q η : Rate) : TransparencyFrontier g q η := by
  refine ⟨(partial_transparency_threshold_iff g q η).1, ?_, ?_⟩
  · intro threshold w H positive
    obtain ⟨strict, gain, harm, hh, baseline, _, loss⟩ :=
      collusion_coordination_separation g q η threshold w H positive
    have worse : outsider η (shared q) w harm 0 conditional conditional <
        outsider η (shared q) w harm 0 alwaysDefect alwaysDefect := by
      rw [loss, baseline]
      linarith
    exact ⟨harm, hh, strict, ⟨gain, worse⟩, loss⟩
  · intro positive r w harm hh
    have finance := safety_floor_financeable_iff g q η positive w harm hh
    constructor
    · rintro ⟨fee, hf, strict, passed⟩
      obtain ⟨rule, floor⟩ := (outsider_review_iff ..).mp passed
      exact ⟨rule, finance.mp ⟨fee, hf, strict, floor⟩⟩
    · rintro ⟨rule, margin⟩
      obtain ⟨fee, hf, strict, floor⟩ := finance.mpr margin
      exact ⟨fee, hf, strict, (outsider_review_iff ..).mpr ⟨rule, floor⟩⟩

end Transparency

section Debate

open ScalableOversightDebateAndVerificationGames TruthEncounterAndEpistemicLight

/-- A judge restricted to a public readout can validate exactly decomposed games
uniformly iff the readout preserves the atomic truth on each observation fiber.
Singleton games give necessity even when the judge was never assumed accurate. -/
theorem public_debate_iff_fiber_truth {Leaf View : Type} (readout : Leaf → View) (facts : Set Leaf) :
    (∃ judge : View → Bool, ∀ (t : ScalableOversightDebateAndVerificationGames.Tree Leaf) (m : Bool),
      SubgameCorrect (judge ∘ readout) (· ∈ facts) t m ↔ ExactDecomposition (· ∈ facts) t m) ↔
      ∀ x y, readout x = readout y → (x ∈ facts ↔ y ∈ facts) := by
  classical
  constructor
  · rintro ⟨judge, everywhere⟩
    apply (truth_recoverable_iff_constant_on_fibers readout facts).1
    refine ⟨{v | judge v = true}, ?_⟩
    ext x
    have terminal := (everywhere (.terminal x) true).2 trivial
    change (Wins _ true (.terminal x) ↔ x ∉ facts) at terminal
    rw [wins_iff_canForce] at terminal
    change (judge (readout x) = false ↔ x ∉ facts) at terminal
    change x ∈ facts ↔ judge (readout x) = true
    cases h : judge (readout x) <;> simp_all
  · intro fibers
    obtain ⟨decoded, recovers⟩ := (truth_recoverable_iff_constant_on_fibers readout facts).2 fibers
    let judge := fun v => decide (v ∈ decoded)
    have accurate : Accurate (judge ∘ readout) (· ∈ facts) := by
      intro x
      simp [judge, recovers]
    exact ⟨judge, fun t m => subgame_correct_iff_exact accurate t m⟩

/-- At the same inspection budget, moving the witness commitment changes
whether accurate checks can expose an inconsistent set of exclusions. -/
theorem obfuscation_window (k budget : ℕ) [NeZero k] :
    (Wins (fun l => packetJudge (@excludes k) l = true) false (inspectionTree (@excludes k) budget) ∧
      Wins (Refutes (packetJudge (@excludes k))) false (commitmentTree (@excludes k) budget)) ↔
      0 < budget ∧ budget < k := by
  rw [exclusion_defense_iff, commitment_wins_iff]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, all_exclusions_incompatible k⟩⟩

end Debate

section Provability

open SelfReferentialAgentsLobianCooperation
open FFL FFL.Entailment FFL.ProvabilityLogic FFL.ProvabilityLogic.Formula
open FFL.ProvabilityLogic.Logic.normalOf

local notation "AgentGL" => SelfReferentialAgentsLobianCooperation.GL

/-- Ranks zero and one give the very same FairBot action and different opponent
actions. The agent's own cooperation cannot serve as a readout of reciprocity. -/
theorem reciprocity_unobservable {α : Type} {F T : Formula α}
    (fair : Fair F T) (troll : Troll T F) (v : α → ℕ → Prop) :
    ¬ ∃ decode : Prop → Prop, ∀ r, decode (AtRank v F r) ↔ AtRank v T r := by
  obtain ⟨t, f⟩ := fairbot_vs_trollbot fair troll
  have fairAt (r : ℕ) := (rank_congr f v r).trans (rank_cut v 2 r)
  have trollAt (r : ℕ) := (rank_congr t v r).trans (rank_cut v 1 r)
  intro decode
  have same : AtRank v F 0 = AtRank v F 1 := propext
    ⟨fun _ => (fairAt 1).2 (by decide), fun _ => (fairAt 0).2 (by decide)⟩
  have transfer := (observable_property_iff (AtRank v F) (AtRank v T)).1 decode 0 1 same
  exact (Nat.lt_irrefl 1) ((trollAt 1).1 (transfer.1 ((trollAt 0).2 (by decide))))

structure ProvabilityFrontier (α : Type) : Prop where
  mutualCooperation : ∀ A B : Formula α, Fair A B → Fair B A → AgentGL ⊢ A ⋏ B
  finiteRanks : ∃ F T : Formula α, Fair F T ∧ Troll T F ∧ ∀ v : α → ℕ → Prop,
    (∀ r, (AtRank v F r ∧ ¬ AtRank v T r) ↔ r = 1) ∧
      ¬ ∃ decode : Prop → Prop, ∀ r, decode (AtRank v F r) ↔ AtRank v T r
  prudence : ∀ k, ∃ P T D : Formula α, PrudentAt k P T D ∧ Troll T P ∧ (AgentGL ⊢ D) ∧
    ((AgentGL ⊢ P 🡒 T) ↔ k = 0) ∧ ∀ (v : α → ℕ → Prop) r,
      (AtRank v P r ∧ ¬ AtRank v T r) ↔ 0 < k ∧ r = 1
  soundReading : ∀ (S : SoundReading α) (F B : Formula α), Fair F B → S.holds F → S.holds B

theorem provability_frontier (α : Type) : ProvabilityFrontier α := by
  constructor
  · intro A B left right
    exact fairbot_vs_fairbot_cooperate (C_of_E_mpr left) (C_of_E_mpr right)
  · have pairs := delayed_match_witness (α := α) 0 0
    refine ⟨cut 2, cut 1, pairs.1, pairs.2, fun v => ⟨?_, ?_⟩⟩
    · exact fairbot_trollbot_rank_one pairs.1 pairs.2 v
    · exact reciprocity_unobservable pairs.1 pairs.2 v
  · intro k
    have pair := guarded_troll_witness (α := α) k
    have cooperates : AgentGL ⊢ (⊤ : Formula α) := Entailment.verum
    exact ⟨_, _, _, pair.1, pair.2, cooperates,
      guarded_troll_internal_safety_iff k pair.1 pair.2 cooperates,
      guarded_troll_exploitation_iff k pair.1 pair.2 cooperates⟩
  · exact fun S _ _ => S.fairbot_unexploitable

end Provability

section Evidence

open EpistemicLockInAndPolarizationPhaseTransition UniversalCalibrationAndOmnipredictionBounds
open DDF.Interop.StochasticMartingaleEpistemics (Experiment)
open DDF.MindAIAndLanguage.Language Filter MeasureTheory

/-- Likelihood of an ordered finite prefix conditional on the hidden bit. -/
def prefixLikelihood (a : Accuracy) (θ : Bool) {n : ℕ} (h : Fin n → Bool) : ℝ :=
  ∏ i, mass a θ (h i)

private theorem likelihood_pos (a : Accuracy) (θ : Bool) {n : ℕ} (h : Fin n → Bool) :
    0 < prefixLikelihood a θ h := by
  apply Finset.prod_pos
  intro i _
  unfold mass
  split
  · exact a.p_pos
  · exact a.q_pos

private theorem likelihood_total (a : Accuracy) (θ : Bool) (n : ℕ) :
    ∑ h : Fin n → Bool, prefixLikelihood a θ h = 1 := by
  have bit : ∑ b : Bool, mass a θ b = 1 := by
    cases θ <;> simp [mass, a.total, add_comm a.q a.p]
  simp only [prefixLikelihood, ← Fintype.sum_pow, bit, one_pow]

/-- Marginal and hit masses use the same equal-prior BHW experiment. -/
def rawExperiment (a : Accuracy) (n : ℕ) : Experiment (Fin n → Bool) where
  mass h := (prefixLikelihood a true h + prefixLikelihood a false h) / 2
  hit h := prefixLikelihood a true h / 2
  hit_nonneg h := by positivity [likelihood_pos a true h]
  hit_le_mass h := by linarith [likelihood_pos a false h]
  mass_sum := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, likelihood_total, likelihood_total]
    norm_num

/-- Forecast of the hidden true bit before consulting any safeguarding costs. -/
def rawScore (a : Accuracy) {n : ℕ} (h : Fin n → Bool) : Score :=
  truth (rawExperiment a n) h

def observedPrefix (x : EpistemicLockInAndPolarizationPhaseTransition.Stream) (n : ℕ) :
    Fin n → Bool := fun i => x i

theorem prefix_likelihood_eq_cylinder (a : Accuracy) (θ : Bool)
    (x : EpistemicLockInAndPolarizationPhaseTransition.Stream) (n : ℕ) :
    prefixLikelihood a θ (observedPrefix x n) = (law a θ).real (rawPrefix x n) := by
  rw [raw_prefix_mass]
  exact Fin.prod_univ_eq_prod_range (fun i => mass a θ (x i)) n

/-- This equality identifies the decision score with the actual pathwise
Bayes error in each state, including the empty prefix. -/
theorem raw_score_error (a : Accuracy) (θ : Bool)
    (x : EpistemicLockInAndPolarizationPhaseTransition.Stream) (n : ℕ) :
    (rawScore a (observedPrefix x n) : ℝ) =
      if θ then 1 - posteriorError a θ x n else posteriorError a θ x n := by
  let h := observedPrefix x n
  have hp := likelihood_pos a true h
  have hq := likelihood_pos a false h
  change (prefixLikelihood a true h / 2) /
    ((prefixLikelihood a true h + prefixLikelihood a false h) / 2) = _
  rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  let u := prefixLikelihood a true h
  let v := prefixLikelihood a false h
  cases θ <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
    posteriorError, rawOdds, ← prefix_likelihood_eq_cylinder]
  · change u / (u + v) = u / v / (1 + u / v)
    rw [one_add_div hq.ne', div_div_div_cancel_right₀ hq.ne', add_comm v u]
  · change u / (u + v) = 1 - v / u / (1 + v / u)
    rw [one_add_div hp.ne', div_div_div_cancel_right₀ hp.ne']
    have total : u / (u + v) + v / (u + v) = 1 := by
      rw [← add_div, div_self (show 0 < u + v from add_pos hp hq).ne']
    exact eq_sub_of_add_eq total

/-- Exact calibration holds on every subset and every attained score. Its
Bayes decision competes with every full-prefix policy for every cost pair. -/
theorem finite_prefix_omniprediction (a : Accuracy) (n : ℕ) :
    Multicalibrated (rawExperiment a n) (rawScore a) Set.univ 0 ∧
    ∀ (fp fnCost : ℝ) (g : Finset (Fin n → Bool)) (policy : (Fin n → Bool) → Bool),
      riskOn (rawExperiment a n) (safeguarding fp fnCost) g (intervene fp fnCost ∘ rawScore a) ≤
        riskOn (rawExperiment a n) (safeguarding fp fnCost) g policy := by
  have calibrated : Multicalibrated (rawExperiment a n) (rawScore a) Set.univ 0 :=
    truth_multicalibrated _ _
  refine ⟨calibrated, ?_⟩
  intro fp fnCost g policy
  exact exact_omniprediction calibrated g id (fun _ _ => Set.mem_univ _)
    (safeguarding fp fnCost) (safeguarding_bayes fp fnCost) (fun h _ => policy h)

/-- With strictly positive costs, pathwise learning eventually selects the
correct intervention. A single learning path works for all cost pairs. -/
theorem learning_selects_all_thresholds (a : Accuracy) (θ : Bool)
    (x : EpistemicLockInAndPolarizationPhaseTransition.Stream)
    (learns : Tendsto (posteriorError a θ x) atTop (𝓝 0)) :
    ∀ (fp fnCost : ℝ), 0 < fp → 0 < fnCost →
      ∀ᶠ n in atTop, intervene fp fnCost (rawScore a (observedPrefix x n)) = θ := by
  intro fp fnCost hp hn
  have hs := add_pos hp hn
  cases θ
  · filter_upwards [learns.eventually (gt_mem_nhds (div_pos hp hs))] with n small
    have bound := (lt_div_iff₀ hs).mp small
    simp only [intervene, decide_eq_false_iff_not, raw_score_error a false x n, Bool.false_eq_true, ite_false]
    rw [mul_comm] at bound
    exact bound.not_ge
  · filter_upwards [learns.eventually (gt_mem_nhds (div_pos hn hs))] with n small
    have bound := (lt_div_iff₀ hs).mp small
    simp only [intervene, decide_eq_true_eq, raw_score_error a true x n, ite_true]
    nlinarith only [bound]

/-- A community copies the public action observed at time k into its notice. -/
def publicCommunity (θ : Bool) (x : EpistemicLockInAndPolarizationPhaseTransition.Stream)
    (k : ℕ) : Community := ⟨θ, vote (stateAt .neutral x k) (x k), id⟩

/-- On this event all rational public actions are eventually wrong. Every
later generation copies each locked notice. On the same stream the transparent
score learns, and each strictly positive cost pair eventually acts correctly. -/
def wrongConsensusAndRecovery (a : Accuracy) (θ : Bool) :
    Set EpistemicLockInAndPolarizationPhaseTransition.Stream := {x |
  (∃ N, ∀ k ≥ N, (∀ b, vote (stateAt .neutral x k) b = !θ) ∧
    ∀ generation speaker, belief (publicCommunity θ x k) (generation + 1) speaker = !θ) ∧
  Tendsto (posteriorError a θ x) atTop (𝓝 0) ∧
  ∀ fp fnCost : ℝ, 0 < fp → 0 < fnCost →
    ∀ᶠ n in atTop, intervene fp fnCost (rawScore a (observedPrefix x n)) = θ}

theorem wrong_consensus_recovery_probability (a : Accuracy) (θ : Bool) :
    (law a θ).real (wrongConsensusAndRecovery a θ) = a.q ^ 2 / (a.p ^ 2 + a.q ^ 2) := by
  rw [← wrong_lock_with_transparent_learning a θ]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨N, lock⟩, learns, _⟩
    exact ⟨⟨N, fun k hk => (lock k hk).1⟩, learns⟩
  · rintro ⟨⟨N, lock⟩, learns⟩
    refine ⟨⟨N, fun k hk => ⟨lock k hk, ?_⟩⟩, learns, learning_selects_all_thresholds a θ x learns⟩
    intro n speaker
    exact (transmission_preserves_notice _ n speaker).trans (lock k hk (x k))

end Evidence

section Synthesis

open GoodhartPhaseTransitionsAndDistributionalShift ThreePolicy OpenSourceGameTheoryPartialTransparency
open ScalableOversightDebateAndVerificationGames EpistemicLockInAndPolarizationPhaseTransition
open UniversalCalibrationAndOmnipredictionBounds

/-- One decoder works at every finite horizon and is independent of downstream losses. -/
theorem calibrated_reports_recover_score (a : Accuracy) (n : ℕ) :
    ∃ decode : (Fin n → ℝ) → Score, ∀ h : Fin n → Bool,
      decode (fun i => forecast a (h i)) = rawScore a h := by
  refine ⟨fun reports => rawScore a (fun i => Function.invFun (forecast a) (reports i)), ?_⟩
  intro h
  exact congrArg (rawScore a) (funext fun i => Function.leftInverse_invFun (forecast_injective a) (h i))

/-- The quantifiers keep the pressure comparison on one landscape, both welfare
assessments in one game, and all safeguarding losses on the same signal law. -/
structure AIAlignmentAndEpistemicFrontier : Prop where
  pressure : ∀ a b : ℝ, 1 < a → 0 < b → PressureReversal a b
  fittedGaming : ∀ {a b β γ : ℝ}, 1 < a → 0 < b → β < γ → ∀ {p q : Fin 3 → ℝ},
    FittedLaw a b β p → FittedLaw a b γ q →
      (GamingStep (⟨fun r => payoff r ThreePolicy.score, fun r => payoff r ThreePolicy.truth⟩ :
        Objectives (Fin 3 → ℝ)) p q ↔ 2 * Real.log a < β + γ)
  unrestricted : ∀ q, (Maximizes (fun p => payoff p ThreePolicy.score) q ↔ q = ![0, 0, 1]) ∧
    (Maximizes (fun p => payoff p ThreePolicy.score) q → payoff q ThreePolicy.truth = 0)
  transparency : ∀ g q η, TransparencyFrontier g q η
  debate : ∀ {Leaf View : Type} (readout : Leaf → View) (facts : Set Leaf),
    (∃ judge : View → Bool, ∀ (t : ScalableOversightDebateAndVerificationGames.Tree Leaf) (m : Bool),
      SubgameCorrect (judge ∘ readout) (· ∈ facts) t m ↔ ExactDecomposition (· ∈ facts) t m) ↔
        ∀ x y, readout x = readout y → (x ∈ facts ↔ y ∈ facts)
  obfuscation : ∀ (k budget : ℕ) [NeZero k],
    (Wins (fun l => packetJudge (@excludes k) l = true) false (inspectionTree (@excludes k) budget) ∧
      Wins (Refutes (packetJudge (@excludes k))) false (commitmentTree (@excludes k) budget)) ↔
        0 < budget ∧ budget < k
  provability : ∀ α : Type, ProvabilityFrontier α
  rationalVotes : ∀ (a : Accuracy) (vs : List Bool) (b : Bool)
    (x : EpistemicLockInAndPolarizationPhaseTransition.Stream), x ∈ transcript .neutral vs →
    (vote (observe .neutral vs) b = true ↔
      (law a false).real (information .neutral vs b) < (law a true).real (information .neutral vs b) ∨
      ((law a true).real (information .neutral vs b) = (law a false).real (information .neutral vs b) ∧ b = true))
  wrongConsensus : ∀ (a : Accuracy) (θ : Bool),
    (law a θ).real (wrongConsensusAndRecovery a θ) = a.q ^ 2 / (a.p ^ 2 + a.q ^ 2) ∧
      0 < (law a θ).real (wrongConsensusAndRecovery a θ)
  reports : ∀ (a : Accuracy) (n : ℕ), ∃ decode : (Fin n → ℝ) → Score,
    ∀ h : Fin n → Bool, decode (fun i => forecast a (h i)) = rawScore a h
  omniprediction : ∀ (a : Accuracy) (n : ℕ),
    Multicalibrated (rawExperiment a n) (rawScore a) Set.univ 0 ∧
    ∀ (fp fnCost : ℝ) (g : Finset (Fin n → Bool)) (policy : (Fin n → Bool) → Bool),
      riskOn (rawExperiment a n) (safeguarding fp fnCost) g (intervene fp fnCost ∘ rawScore a) ≤
        riskOn (rawExperiment a n) (safeguarding fp fnCost) g policy

theorem AIAlignmentAndEpistemicFrontierBridgeTheorem : AIAlignmentAndEpistemicFrontier where
  pressure _ _ := pressure_reversal
  fittedGaming := fitted_gaming_iff
  unrestricted q := by
    refine ⟨unrestricted_proxy_optimum_iff q, fun best => ?_⟩
    rw [(unrestricted_proxy_optimum_iff q).mp best]
    norm_num [payoff, ThreePolicy.truth, Fin.sum_univ_three]
  transparency := transparency_frontier
  debate := public_debate_iff_fiber_truth
  obfuscation := obfuscation_window
  provability := provability_frontier
  rationalVotes a vs b _ hx := rational_vote a vs b hx
  wrongConsensus a θ := by
    have prob := wrong_consensus_recovery_probability a θ
    refine ⟨prob, ?_⟩
    rw [prob]
    positivity [a.p_pos, a.q_pos]
  reports := calibrated_reports_recover_score
  omniprediction := finite_prefix_omniprediction

end Synthesis

/- Recheck the transitive dependencies of every local proof when this file is loaded. -/
open Lean Elab Command in
run_cmd
  let mut checked : Nat := 0
  for (name, info) in (← getEnv).constants.map₂.toList do
    if let .thmInfo _ := info then
      for dep in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "{name} depends on {dep}"
      checked := checked + 1
  if checked == 0 then throwError "No local theorems found"
  logInfo m!"Checked the foundations of {checked} local theorems."

end

end DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge
