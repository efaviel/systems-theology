import Duper
import DDF.MindAndLanguage
import DDF.CorruptionAndFormation
import Lean.Util.CollectAxioms

/-!
# Mind, language, corruption, and repair

The tests use the same observations in competing models, or the same resources
in two descriptions of an intervention. Each equivalence records the conditions
under which an observation identifies its cause or a repair clears its target.
-/

namespace DDF.FormalTests.DuperMindAndCorruptionSuite

open DDF.MindAndLanguage DDF.CorruptionAndFormation
open scoped BigOperators NNReal Topology

section Interpretation
open SemanticsReferenceAndTruth LanguageAcquisitionAndCompositionality

/-- Interpret a tree of sentences by conjoining its leaves. Evaluating the
whole sentence after transport agrees with composing the original truth values. -/
theorem transported_truth_of_conjunction_tree {V W : Type*} (M : Model V)
    (e : V ≃ W) (t : LanguageAcquisitionAndCompositionality.Tree Sentence) :
    Truth (M.transport e) (sem (⟨id, Formula.conj⟩ : Algebra Sentence Sentence) t) ↔
      sem (⟨Truth M, And⟩ : Algebra Sentence Prop) t := by
  let syntaxAlg : Algebra Sentence Sentence := ⟨id, Formula.conj⟩
  let truthAlg : Algebra Sentence Prop := ⟨Truth M, And⟩
  have fusion := sem_fusion syntaxAlg truthAlg (Truth M) (fun _ => rfl) (fun _ _ => rfl)
  have evalTree : Truth M (sem syntaxAlg t) = sem truthAlg t := congrFun fusion t
  change Truth (M.transport e) (sem syntaxAlg t) ↔ sem truthAlg t
  duper [truth_transport M e (sem syntaxAlg t), evalTree] {preprocessing := no_preprocessing}

/-- Two completions fitting a finite corpus label each novel compound differently.
Their fair-mixture loss strictly orders forecasts by distance from one half. -/
theorem novel_risk_orders_forecasts {V : Type*} [DecidableEq V] (s : Corpus V Bool)
    (hc : Consistent s) (v : V) (k : ℕ) (p q : ℝ) :
    let risk := fun x => ∑ b : Bool, DDF.Foundations.InformationAndCoding.fairBit b *
      DDF.Foundations.InformationAndCoding.brierOutcomeLoss x (completion s hc b (novel s v k))
    risk p < risk q ↔ |p - 1 / 2| < |q - 1 / 2| := by
  dsimp only
  have order : (1 / 4 : ℝ) + (p - 1 / 2) ^ 2 < 1 / 4 + (q - 1 / 2) ^ 2 ↔
      |p - 1 / 2| < |q - 1 / 2| := by rw [add_lt_add_iff_left, sq_lt_sq]
  duper [novel_prediction_risk s hc v k p, novel_prediction_risk s hc v k q, order]
    {preprocessing := no_preprocessing}

end Interpretation

section Testimony
open PragmaticsSpeechActsAndCovenant PragmaticsSpeechActsAndCovenant.Signaling
open DeceptionPropagandaAndSelfDeception PredictiveMindAndAttention

/-- Couple the covenant reversal rate to a listener who weights confirming
and correcting evidence by complementary shares. The two strict incentives
have exactly the same threshold for every positive signal strength. -/
theorem covenant_incentive_iff_selective_drift {P A X : Type*} (c : Occasion P A X)
    (L : Multiset (Duty P A)) (a b : A) (offer : c.Felicitous (.covenant a b))
    (p : Rate) {d : ℝ} (signal : 0 < d) :
    (∀ r, BestReply p r → issueChance c L a b r false < issueChance c L a b r true) ↔
      Real.sigmoid 0 < expectedNext 0 d (1 - p) p := by
  have halves : (p : ℝ) < 1 / 2 ↔ (p : ℝ) < 1 - p := by constructor <;> intro h <;> linarith
  duper [bad_faith_covenant c L a b offer p, selective_drift_iff signal (1 - p) p, halves]
    {preprocessing := no_preprocessing}

/-- Pooling an independent report with an anchor moves the estimate toward
the report. It stays nearer the anchor precisely when the anchor is more precise. -/
theorem pooled_report_distance (anchor report : Estimate) (apart : anchor.mean ≠ report.mean) :
    min anchor.mean report.mean < (anchor.pool report).mean ∧
      (anchor.pool report).mean < max anchor.mean report.mean ∧
      (|(anchor.pool report).mean - anchor.mean| < |(anchor.pool report).mean - report.mean| ↔
        report.precision < anchor.precision) := by
  have location : (anchor.pool report).mean =
      center anchor.precision report.precision anchor.mean report.mean := rfl
  duper [anchor.pool_strictly_between report apart, location,
    closer_to_truth_iff anchor.positive.le report.positive apart] {preprocessing := no_preprocessing}

end Testimony

section AttentionAndPractice
open DDF.Reality.HumanBecomingAndDevelopment (PracticeWindow FormationState)
open PredictiveMindAndAttention EmbodiedHabitAndWillFormation

/-- Once a practice window has feedback, readiness, safety, and time, its
virtuous barrier falls exactly when threat and one unit of exploration can
both be funded by a single attention allocation. -/
theorem barrier_falls_iff_exploration_funded (w : PracticeWindow) (s : FormationState)
    (room : s.enactedHabit < 1) (feedback : w.correctedAttempts.Nonempty)
    (ready : 0 < s.epistemicReadiness) (safe : w.coercion < s.attachmentSecurity)
    (time : 0 < w.practiceTime) :
    barrier (signedHabit (w.advance s)) .virtuous < barrier (signedHabit s) .virtuous ↔
      ∃ a : Allocation Channel (attentionReserve w s : ℝ),
        (threatReserve w s : ℝ) ≤ a.grant .threat ∧ 1 ≤ a.grant .exploration := by
  have resource : w.Opportunity s ↔ w.bandwidthPlan s 1 := by
    rw [w.bandwidthPlan_iff]
    simp only [PracticeWindow.Opportunity, feedback, ready, safe, time, true_and, and_true,
      PracticeWindow.availableBandwidth]
    omega
  have funding := bandwidthPlan_iff_allocation w s 1
  simp only [Nat.cast_one] at funding
  calc
    _ ↔ w.bandwidthPlan s 1 := by
      have falls := developmental_barrier_falls_iff w s room
      generalize w.Opportunity s = opportunity at falls resource
      duper [falls, resource] {preprocessing := no_preprocessing}
    _ ↔ _ := funding

end AttentionAndPractice

section Reports
open ConsciousnessQualiaAndIntentionality
open DDF.Reality.MindModelAndArtificialAgency (PublicRepertoire)

/-- A hidden phase bit defeats every public test of faithful introspection.
The same classifier would have to accept and reject a single repertoire. -/
theorem no_repertoire_classifier_of_fidelity :
    ¬ ∃ test : PublicRepertoire (List ℕ × Bool) (List ℕ × ℕ) → Prop,
      ∀ (S : Type) (m : Machine ℕ S Bool ℕ), test m.repertoire ↔ m.FaithfulMonitor := by
  rintro ⟨test, correct⟩
  obtain ⟨probes, faithful, hidden⟩ := monitoring_fidelity_underdetermined
  have same := (repertoire_eq_iff_probes_agree (counter id) counterWithPhase).2 probes
  duper [congrArg test same, correct ℕ (counter id), correct (ℕ × Bool) counterWithPhase,
    faithful, hidden] {preprocessing := no_preprocessing}

/-- In the two-listener example the approval optimum is incompatible with
either truth maximization or repair maximization in the responsive audience. -/
theorem approval_optimum_excludes_both_user_optima (p : unitInterval)
    (best : IsMaxOn (expected exampleConflict.approval) Set.univ p) :
    ¬ IsMaxOn (expected exampleConflict.truthScore) Set.univ p ∧
      ¬ IsMaxOn (expected (exampleConflict.repairScore (twoListeners exampleConflict.uptake 1)))
        Set.univ p := by
  obtain ⟨optimum, _, truthGap, repairGap, _⟩ := two_listener_counterfactual
  have endpoint := (optimum p).1 best
  subst p
  have beaten (f : unitInterval → ℝ) {gap : ℝ} (positive : 0 < gap)
      (difference : f 0 - f 1 = gap) : ¬ IsMaxOn f Set.univ 1 := by
    intro h
    have bound := isMaxOn_iff.mp h 0 (Set.mem_univ _)
    linarith
  duper [beaten _ (by norm_num : (0 : ℝ) < 3 / 4) truthGap,
    beaten _ (by norm_num : (0 : ℝ) < 1 / 2) repairGap] {preprocessing := no_preprocessing}

end Reports

section Memory
open MemoryNarrativeAndSelfContinuity MemoryNarrativeAndSelfContinuity.RecallWitness
open DDF.Reality.TimeCausationAndPersistence (Bearer RenewalStage bearerOf)

/-- Even identifying the bearer and the entire accessible episode set at two
visits cannot determine whether the person's narrative is coherent. -/
theorem narrative_coherence_not_readable (stock : Bool) :
    let stage := (course stock).stage
    ¬ ∃ readout : Bearer RenewalStage → Finset ℕ → Prop, ∀ t,
      readout (bearerOf (stage t)) (view (stage t)).accessible ↔
        Coherent id (view (stage t)).autobiography := by
  intro stage
  rintro ⟨readout, correct⟩
  obtain ⟨_, _, episodes, inOrder, reversed⟩ := recall_and_narrative_separate stock
  have same := ((course stock).bearer_eq_initial 2).trans ((course stock).bearer_eq_initial 3).symm
  have collision := congrArg₂ readout same episodes
  duper [collision, correct 2, correct 3, inOrder, reversed] {preprocessing := no_preprocessing}

end Memory

section Development
open HumanDevelopmentalStages
open DDF.Reality.HumanBecomingAndDevelopment (PersonalStanding)

/-- Under pointwise ordered care, equal adaptive scores at review identify
every prior care input, even if several capacities have yet to appear. -/
theorem equal_scores_iff_equal_care_prefix (w : Sensitivity) (a b : Care) (t : ℕ)
    (ordered : ∀ s < t, a s ≤ b s) :
    adaptiveScore (dose w a t) = adaptiveScore (dose w b t) ↔ ∀ s < t, a s = b s := by
  constructor
  · intro equal s before
    by_contra different
    have gap := dose_lt_of_care_advantage w ordered ⟨s, before, lt_of_le_of_ne (ordered s before) different⟩
    have separated : adaptiveScore (dose w a t) ≠ adaptiveScore (dose w b t) :=
      (adaptiveScore_strict (dose_nonneg w a t) (dose_nonneg w b t) gap).ne
    duper [separated, equal] {preprocessing := no_preprocessing}
  · intro sameInputs
    apply congrArg adaptiveScore
    unfold dose
    exact Finset.sum_congr rfl fun s hs => by rw [sameInputs s (Finset.mem_range.mp hs)]

/-- Deprived visits realize every chronological phase with the same standing
and attained repertoire. Even their joint observation cannot identify phase. -/
theorem phase_not_readable_from_standing_and_repertoire :
    ¬ ∃ readout : PersonalStanding Unit → Set Capacity → Phase, ∀ t,
      readout (standingAt commonStanding exampleCalendar exampleWindow deprived t)
        (repertoire (dose exampleWindow deprived t)) = exampleCalendar.phaseAt t := by
  rintro ⟨readout, correct⟩
  have collapse (p : Phase) : readout (1, {()}) ∅ = p := by
    obtain ⟨t, phase, empty, standing⟩ := standing_without_attainment p
    duper [correct t, phase, empty, standing] {preprocessing := no_preprocessing}
  duper [collapse Phase.Infancy, collapse Phase.LateLife,
    show Phase.Infancy ≠ Phase.LateLife by decide] {preprocessing := no_preprocessing}

end Development

section DamagedService
open PrivationAndCorruptionMechanics SufferingWoundAndNonFungibleRedress
open DDF.Reality.GoodPrivationAndSuffering (damage)

/-- If the ledger covers the old shortfall exactly, a diversion creates debt
of exactly the amount diverted. Crediting another occasion preserves every unit. -/
theorem diversion_debt_survives_other_credit {ι : Type*} [DecidableEq ι]
    (s : System ι) (d : Diversion ι) (receipts : Occasion Unit ι → ℝ≥0)
    (grant : Grant Unit ι) (day : ℕ) :
    let k : Occasion Unit ι := ⟨day, (), d.target⟩
    let life : Life Unit ι := fun _ => (Corrupt d s).profile
    (receipts k : ℝ) = damage s.profile () d.target → k ≠ grant.purpose →
      owed life (grant.credit receipts) k = (d.draw s : ℝ) ∧
        (0 < owed life (grant.credit receipts) k ↔ Corrupt d s ≠ s) := by
  intro k life covered elsewhere
  have localLoss : wound life k = damage s.profile () d.target + (d.draw s : ℝ) :=
    damage_increment d s
  have balance := owed_eq_shortfall life receipts k
  rw [localLoss, covered, add_sub_cancel_left, max_eq_right (d.draw s).coe_nonneg] at balance
  have change := effective_iff_draw_pos d s
  have positive : (0 : ℝ) < (d.draw s : ℝ) ↔ 0 < d.draw s := Iff.rfl
  duper [(credit_at_another_occasion life receipts grant elsewhere).1, balance, change, positive]
    {preprocessing := no_preprocessing}

end DamagedService

section FourAxes
open SinAsRelationalAndEpistemicRupture
open DDF.Foundations.AgencyChoiceAndIncentives (FloorOn floorOn_univ)

/-- For a balanced rupture, full support and sufficient money are jointly
necessary and sufficient. The balance itself is an affordable repair witness. -/
theorem restricted_budget_repairs_iff {gain x : Ecology} (linked : ∀ i, 0 < gain i)
    (stable : loopGain gain < 1) (r : Rupture) {amount : ℝ} (positive : 0 < amount)
    (balance : Balanced gain (pulse r.origin amount) x) (axes : Finset Axis) (budget : ℝ) :
    (∃ effort : Ecology, (∀ i ∉ axes, effort i = 0) ∧ FloorOn Finset.univ 0 effort ∧
      (∑ i, effort i) ≤ budget ∧ Whole (residual x effort)) ↔
        axes = Finset.univ ∧ (∑ i, x i) ≤ budget := by
  obtain ⟨y, ⟨hy, pos⟩, _⟩ := rupture_has_unique_positive_balance linked stable r positive
  have canonical := (balanced_iff_response stable.ne).1 balance
  have eq : x = y := canonical.trans ((balanced_iff_response stable.ne).1 hy).symm
  have floor : FloorOn Finset.univ 0 x := floorOn_univ.mpr fun i => eq ▸ (pos i).le
  have support := rupture_requires_all_four linked stable r positive axes
  rw [← canonical] at support
  constructor
  · rintro ⟨effort, outside, nonneg, cost, clear⟩
    have full := support.1 ⟨effort, outside, clear⟩
    exact ⟨full, (sufficient_budget_iff x floor budget).1 ⟨effort, nonneg, cost, clear⟩⟩
  · rintro ⟨rfl, affordable⟩
    refine ⟨x, by simp, floor, affordable, ?_⟩
    duper [(repair_criteria x x).1, show ∀ i, x i ≤ x i from fun _ => le_rfl]
      {preprocessing := no_preprocessing}

/-- Fifteen units of direct coercion induce thirty units of total burden.
With that budget there is exactly one allocation that clears all four axes. -/
theorem coercive_repair_unique_at_thirty :
    ∃! effort : Ecology, (∑ i, effort i) ≤ 30 ∧ Whole (residual coerciveBurden effort) := by
  obtain ⟨_, trust, integrity, fidelity, stewardship⟩ := coercive_balance_values
  have allAxes : (Finset.univ : Finset Axis) =
      {.sourceTrust, .innerIntegrity, .interpersonalFidelity, .stewardship} := by decide
  have total : (∑ i, coerciveBurden i) = 30 := by
    rw [allAxes]
    norm_num [trust, integrity, fidelity, stewardship]
  refine ⟨coerciveBurden, ⟨total.le, (repair_criteria ..).1.mpr fun _ => le_rfl⟩, ?_⟩
  rintro effort ⟨budget, clears⟩
  have covers := (repair_criteria ..).1.mp clears
  have overspend (i : Axis) (excess : coerciveBurden i < effort i) : 30 < ∑ j, effort j := by
    rw [← total]
    exact Finset.sum_lt_sum (fun j _ => covers j) ⟨i, Finset.mem_univ _, excess⟩
  funext i
  symm
  have alternatives := (covers i).eq_or_lt
  have cost := overspend i
  have cap : ¬ (30 < ∑ j, effort j) := not_lt_of_ge budget
  generalize (coerciveBurden i = effort i) = exactPayment at alternatives ⊢
  generalize (coerciveBurden i < effort i) = excess at alternatives cost
  generalize (30 < ∑ j, effort j) = overBudget at cost cap
  duper [alternatives, cost, cap] {preprocessing := no_preprocessing}

end FourAxes

section Transmission
open GenerationalTraumaAndTransmission AddictionCompulsionAndAgencyErosion

/-- Any one finite downstream reading detects whether a provider fully funded
the reset. Positive retention keeps a shortfall detectable at every horizon. -/
theorem downstream_reset_iff_funded (p : Environment) (s : Support) (x : ℝ) (g k : ℕ) :
    p.intervene x g s.buffer (g + 1 + k) = p.risk p.baseline k ↔
      p.retention * p.risk x g ≤ s.reported ∧ p.retention * p.risk x g ≤ s.pledged ∧
        p.retention * p.risk x g ≤ s.available := by
  have identifies := (p.risk_strictMono k).injective.eq_iff
    (a := p.buffered (p.risk x g) s.buffer) (b := p.baseline)
  duper [p.intervene_tail x s.buffer g k, identifies, p.support_restores_iff (p.risk x g) s]
    {preprocessing := no_preprocessing}

/-- A recorded wrong counts as a culpable refusal only for its own author and
only with a feasible exit. The exact delay threshold combines both accounts. -/
theorem attributable_refusal_iff {E C : Type*} (record : Conduct E) (plan : E → ExitPlan)
    (k : Dynamics) (s : State C) (g : ℕ) (e : E) :
    (refusalHistory record.history plan k s).CulpableFor g e ↔
      record.actor e = g ∧ record.VoluntaryWrong e ∧
        s.craving + (plan e).1 * k.gain + (plan e).2 < s.reserve := by
  duper [culpable_refusal_iff record.history plan k s g e, record.culpableFor_iff g e,
    plan_iff k s (plan e)] {preprocessing := no_preprocessing}

end Transmission

section InstitutionalCapture
open InstitutionalSinAndStructuralCapture

/-- With no reputational price, a sealed board is in equilibrium exactly when
the reporter would pursue a release and no seated director can open the case
with a unilateral change of vote. A pivotal director would strictly gain. -/
theorem zero_price_sealed_equilibrium_iff {V : Type*} [DecidableEq V] (b : Board V)
    (p : Charter) (n : Notice) (gate : p.documents = .implicatedOffice)
    {credit effort loss : ℝ} (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss)
    (free : b.R_protect = 0) (votes : Finset V) (sealedVote : b.opens votes = false)
    (r : Response) :
    b.Equilibrium p n credit effort loss votes r ↔
      r = pursueIfOpen ∧ ∀ i ∈ b.seats, b.opens (voteChange votes i) = false := by
  have reply := response_iff_pursueIfOpen p n gate cost gain penalty r
  have noGain (i : V) (hi : i ∈ b.seats) :
      b.utility p n (voteChange votes i) pursueIfOpen i ≤ b.utility p n votes pursueIfOpen i ↔
        b.opens (voteChange votes i) = false := by
    rw [utility_of_contingent_pursuit, utility_of_contingent_pursuit, sealedVote, free]
    cases b.opens (voteChange votes i) <;> simp [(b.cares i hi).not_ge]
  constructor
  · rintro ⟨response, stable⟩
    obtain rfl := reply.1 response
    exact ⟨rfl, fun i hi => (noGain i hi).1 (stable i hi)⟩
  · rintro ⟨rfl, closed⟩
    refine ⟨reply.2 rfl, fun i hi => ?_⟩
    duper [noGain i hi, closed i hi] {preprocessing := no_preprocessing}

end InstitutionalCapture

section Recovery
open AddictionCompulsionAndAgencyErosion

/-- Every feasible finite history extends to a feasible history reaching zero
craving and unaided resistance, with the original person's standing intact. -/
theorem recovery_after_any_prefix {C : Type*} (k : Dynamics) (s : State C) (visits : List Visit)
    (feasible : Feasible k s visits) :
    ∃ suffix : List Visit, Feasible k s (visits ++ suffix) ∧
      (outcome k s (visits ++ suffix)).craving = 0 ∧
      Enabled (outcome k s (visits ++ suffix)) Care.unaided (.resist 0) ∧
      (outcome k s (visits ++ suffix)).standing = s.standing := by
  obtain ⟨u, n, can, recovered, exitOpen, _⟩ := recovery_from_any_state k (outcome k s visits)
  let suffix := (u, Choice.respite) :: recovery u n
  refine ⟨suffix, ?_, ?_⟩
  · duper [feasible_append k s visits suffix, feasible, can] {preprocessing := no_preprocessing}
  · rw [outcome_append]
    exact ⟨recovered, exitOpen, (outcome_standing ..).trans (outcome_standing k s visits)⟩

end Recovery

section Redress
open SufferingWoundAndNonFungibleRedress

/-- Starting with a positive claim, a single grant clears it exactly when the
grant names that occasion and covers the unpaid amount, including exact payment. -/
theorem grant_clears_iff_target_and_amount {P G : Type*} [DecidableEq P] [DecidableEq G]
    (life : Life P G) (receipts : Occasion P G → ℝ≥0) (k : Occasion P G) (grant : Grant P G)
    (outstanding : 0 < owed life receipts k) :
    owed life (grant.credit receipts) k = 0 ↔
      grant.purpose = k ∧ owed life receipts k ≤ grant.amount := by
  by_cases target : k = grant.purpose
  · subst k
    simpa only [true_and, eq_self] using (personal_payment life receipts grant).2
  · have preserved := (credit_at_another_occasion life receipts grant target).1
    duper [preserved, ne_of_gt outstanding, Ne.symm target] {preprocessing := no_preprocessing}

end Redress

section Redemption
open RedemptionHealingAndConsummation RedemptionHealingAndConsummation.Example

/-- Filtering the five-step agenda embeds all 32 Boolean profiles into reachable
states. Reading back any coordinate recovers the corresponding scheduling bit. -/
theorem fivefold_outcome_injective : Function.Injective outcome := by
  intro f g same
  funext w
  have observed := congrArg (fun s : State incident => w.Holds initial s) same
  have bit : f w = true ↔ g w = true := by
    duper [exact_profile f w, exact_profile g w, observed] {preprocessing := no_preprocessing}
  cases hf : f w <;> cases hg : g w <;> simp_all

/-- A reachable history keeps every work of redemption in force throughout
a tail on which the residual burden is positive and below any prescribed tolerance. -/
theorem fivefold_with_arbitrarily_small_positive_burden :
    ∃ path : ℕ → State incident, path 0 = initial ∧
      (∀ n, path (n + 1) = intervention.step (path n) (agenda[n]?.getD .repentance)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (∀ w : Work, w.Holds initial (path n)) ∧ 0 < (path n).formation.burden ∧
          ((path n).formation.burden : ℝ) < ε := by
  obtain ⟨path, start, step, _, _, works, positive, limit⟩ := fivefold_redemption_jointly_consistent
  refine ⟨path, start, step, ?_⟩
  intro ε tolerance
  obtain ⟨N, small⟩ := Filter.eventually_atTop.1 (limit.eventually_lt_const tolerance)
  refine ⟨N + 5, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have late : N ≤ k := by omega
  refine ⟨works k, ?_⟩
  have below : ((path (k + 5)).formation.burden : ℝ) < ε := small k late
  duper [positive k, below] {preprocessing := no_preprocessing}

end Redemption

/-! Audit every named test and its transitive dependencies during elaboration. -/
run_cmd
  let suite := `DDF.FormalTests.DuperMindAndCorruptionSuite
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, decl) in (← Lean.getEnv).constants.map₂.toList do
    if name.getPrefix == suite && decl.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do throwError "{name} depends on {extra}"
      count := count + 1
  unless count == 20 do throwError "Expected 20 suite theorems, found {count}"
  Lean.logInfo m!"Checked {count} suite theorems and their transitive dependencies."

end DDF.FormalTests.DuperMindAndCorruptionSuite
