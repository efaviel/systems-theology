/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
import DDF.Theology.GraceFreedomAndNonCoercivePersuasion
import DDF.LawAndEthics.ContractConsentCoercionAndDuress
import DDF.Rivals.UniversalReconciliationSteelman
import DDF.Rivals.AugustinianReformedECT
import DDF.Rivals.ConditionalImmortalitySteelman
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import Lean.Util.CollectAxioms

/-!
# Non-Coercive Exogenous Respite Corridor, Finite-Gravity Trap Bounds, Lament-Gated Horror Defeat, and Lost-Victim Eschatological Prices

Cross-layer structural synthesis coupling self-sealing formation traps, enabling grace,
consent and duress law, universal reconciliation will models, finite-gravity punitive
accounting, conditional immortality terminal standards, and evidential horror defeat:

1. **Non-Coercive Exogenous Respite Corridor and Exact Minimum Respite Duration
   (`respite_restores_authorship`, `signal_only_cannot_unlock`,
   `respite_must_be_unconditional`, `restorative_judgment_requires_gate_class_encounter`,
   `minimum_finite_respite_duration_iff`,
   `formation_finite_respite_then_withdrawal_sustains_health`):**
   Bounded signal-class updates cannot unlock a trapped executive budget or discharge
   `RestorativeJudgment`'s `purifies` premise inside a self-sealing `CorruptBasin`,
   while conditioning respite on assent triggers `Duress` and voids `ValidConsent`, and
   incapacity excludes prior consent. Unconditional gate-class respite (`respited k`)
   restores `Lucid` authorship and makes the free-refusal hinge decisive without coercing
   the answer stream. On an explicit discrete-step trap-and-recovery openness basin with
   threshold `theta` and exogenous lift `lift > 0`, the exact minimum finite respite
   duration `T_min = Nat.ceil ((theta - x0) / lift)` sharply separates self-sustaining
   post-withdrawal openness (converging to `1`) from fallback into the trap (converging
   to `0`) when stopping even one step early, complemented by finite-duration withdrawal
   persistence on the full eight-coordinate formation pipeline.
2. **Finite-Gravity ECT Requires an Exogenous Exit
   (`ect_on_finite_gravity_requires_exogenous_exit`,
   `trapped_collection_capped_by_opening`, `finite_gravity_trapped_ect_dichotomy`):**
   Under `NoOvercollection` and non-culpability inside any `SelfReinforcingTrap`,
   finite-gravity eternal conscious punishment is impossible without an exogenous exit,
   and cumulative punitive collection remains capped at the finite opening charge.
3. **Lament-Gated Validly Endorsed Horror Defeat
   (`AppraisalTerms`, `ValidlyEndorsedDefeat`, `punished_lament_voids_endorsed_defeat`,
   `raw_endorsed_defeat_admits_punished_lament_and_duress`,
   `noncoerced_validly_endorsed_defeat_realizable`,
   `validly_endorsed_defeat_after_reprisal_iff`):**
   Closes the coercion gap in raw `HorrorEpisode.EndorsedDefeat` by gating endorsement
   with `Agreement.Free` where lament (`.repudiates`) is an explicit offered exit.
   Punishing lament voids valid defeat while non-coerced endorsement remains realizable.
4. **Lost-Victim Horror Prices and Lucidity-Aware Conditionalist Terminal Standards
   (`ect_forbids_internal_defeat_of_the_lost`, `conditional_prices_defeat_deadline`,
   `conditional_defeat_deadline_sharp`, `aggregate_surplus_without_internal_defeat`,
   `universalism_leaves_internal_defeat_open`, `LucidTerminalStandard`,
   `trapped_refusal_separates_lucid_from_blind_terminal_standards`):**
   Formalizes the Marilyn McCord Adams lost-victim horror comparison strictly as
   structural prices rather than worldview verdicts: ECT forbids internal defeat for any
   sufferer under it given the restoration bridge, Conditionalism imposes the tight
   deadline `e.reviewAt < (f e.sufferer).desert + 2`, and Universalism leaves internal
   defeat open even under arbitrarily large aggregate surplus. Extends conditionalist
   terminal standards with an explicit lucidity coordinate closing the blind-refusal gap.

## For Mathematical & Formal-Methods Researchers
This module proves sharp dynamical, measure-bounded, and game-theoretic corridor
theorems over self-sealing formation traps (`RespiteBasinParams`,
`autonomousOpennessStep`, `gateRespiteStep`), punitive ledgers (`NoOvercollection`,
`SelfReinforcingTrap`), and horror-appraisal contracts (`AppraisalTerms`,
`ValidlyEndorsedDefeat`). On the discrete openness basin,
`minimum_finite_respite_duration_iff` proves that `T_min = Nat.ceil ((theta - x0) / lift)`
is the exact sharp threshold between post-withdrawal convergence to `1` and
relapse to `0` if respite stops even one step early; `signal_only_cannot_unlock`
and `respite_must_be_unconditional` establish that signal-only intervention fails
while conditioning respite on assent triggers `Duress` and voids `ValidConsent`.
In eschatological accounting, `ect_on_finite_gravity_requires_exogenous_exit`
caps cumulative punitive collection at the finite opening charge inside any
self-reinforcing trap, `punished_lament_voids_endorsed_defeat` closes the
coercion loophole in raw horror-defeat criteria by requiring unpenalized lament
as an offered exit, and the Adams horror-price theorems (`ect_forbids_internal_defeat_of_the_lost`,
`conditional_defeat_deadline_sharp`, `universalism_leaves_internal_defeat_open`)
classify the structural costs of each eschatological posture without collapsing
open hinges.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
formalizes three load-bearing pastoral and eschatological insights. First,
people trapped in trauma, addiction, or self-sealing spiritual despair cannot be
lectured out by mere information (`signal_only_cannot_unlock`) and cannot be
manipulated by conditional aid (`respite_must_be_unconditional`); only sustained,
unconditional exogenous respite restores lucid authorship. Second, lament is not
an optional emotional ornament: any theology of suffering that punishes honest
protest voids valid endorsement of horror defeat (`punished_lament_voids_endorsed_defeat`).
Third, comparing eternal conscious torment, conditional immortality, and universal
reconciliation in terms of explicit structural prices preserves intellectual
honesty about Marilyn McCord Adams's challenge of horrendous evils while guarding
lucidity in terminal moral judgment.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Isaiah 42:3** (*"a bruised reed he will not break, and a faintly burning wick
  he will not quench"*): Resonates with `respite_restores_authorship` and
  `minimum_finite_respite_duration_iff`, where unconditional, sufficiently
  sustained exogenous respite gently lifts a depleted agent past the relapse
  threshold without extinguishing fragile agency.
- **Psalm 13 & Psalm 88** (*"How long, O LORD? Will you forget me forever?"*):
  Resonates directly with `ValidlyEndorsedDefeat` and
  `punished_lament_voids_endorsed_defeat`, in which unpenalized, candid lament
  must remain a protected exit for any claimed defeat of suffering to be genuine
  rather than coerced silence.
- **Matthew 11:28-30** (*"Come to me, all who labor and are heavy laden, and I
  will give you rest"*): Resonates with `respite_must_be_unconditional`, showing
  that liberating rest restores lucid freedom precisely because it is offered
  without coercive strings attached.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor

open scoped Classical NNReal Topology
open Filter
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

noncomputable section

/-! ## 1. Non-Coercive Exogenous Respite Corridor and Minimum Finite Respite Duration -/

section RespiteCorridorAndDuration

open DDF.Rivals.UniversalReconciliationSteelman
open DDF.Theology.GraceFreedomAndNonCoercivePersuasion
open DDF.LawAndEthics.ContractConsentCoercionAndDuress
open DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
open DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor

/-- A permanently obstructed will whose illumination never clears its substitute aim,
sharing any chosen creaturely answer stream `respond`. -/
def stalled (respond : ℕ → Answer) : FiniteRationalWill where
  obstruction _ := 1
  illumination _ := True
  appearsUltimate _ e := e = .substitute
  rationalAim _ := .substitute
  answer := respond

/-- A will carrying the exact same answer stream `respond` after unconditional gate-class
respite clears its obstruction at epoch `k`. -/
def respited (k : ℕ) (respond : ℕ → Answer) : FiniteRationalWill where
  obstruction t := if t < k then 1 else 0
  illumination t := t + 1 = k ∨ k ≤ t
  appearsUltimate t e := e = if t < k then .substitute else .good
  rationalAim t := if t < k then .substitute else .good
  answer := respond

private theorem respited_attraction (k : ℕ) (respond : ℕ → Answer) :
    TeleologicalAttraction (respited k respond) :=
  fun _ => rfl

private theorem respited_grace (k : ℕ) (respond : ℕ → Answer) :
    UnendingTruthfulGrace (respited k respond) := by
  refine ⟨fun s => ⟨max s k, le_max_left s k, Or.inr (le_max_right s k)⟩, ?_⟩
  intro t hClear e
  have hNotLt : ¬ t < k := by
    intro hlt
    simp [respited, hlt] at hClear
  simp [respited, hNotLt]

private theorem respited_judgment (k : ℕ) (respond : ℕ → Answer) :
    RestorativeJudgment (respited k respond) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_cases hb : b < k
    · have ha : a < k := lt_of_le_of_lt hab hb
      simp [respited, ha, hb]
    · simp [respited, hb]
  · intro t hIll hPos
    have hlt : t < k := by
      by_contra hGe
      simp [respited, hGe] at hPos
    have hEq : t + 1 = k := by
      rcases hIll with hEq | hGe
      · exact hEq
      · omega
    have hNotLt : ¬ t + 1 < k := by omega
    simp [respited, hlt, hNotLt]

/-- **Respite Restores Authorship Without Coercing the Answer Stream:**
1. In the permanently stalled will, `NoClearEyedFinalChoiceOfEvil` holds only vacuously,
   `RestorativeJudgment` fails, and no reception policy yields `FreelyReconciled`.
2. Replacing obstruction with unconditional gate-class clearance at epoch `k` preserves
   the creature's answer stream identically, realizes `TeleologicalAttraction`,
   `UnendingTruthfulGrace`, and `RestorativeJudgment`, makes every epoch `t ≥ k` `Lucid`,
   renders `FreelyReconciled` equivalent to eventual consent, and renders the volitional
   hinge `NoClearEyedFinalChoiceOfEvil` equivalent to cofinal consent.
3. Receiving any withheld answer on `respited k respond` still violates `NonCoercion`. -/
theorem respite_restores_authorship (k : ℕ) (respond : ℕ → Answer) :
    (NoClearEyedFinalChoiceOfEvil (stalled respond) ∧
      ¬ RestorativeJudgment (stalled respond) ∧
      ∀ p : Reception, ¬ FreelyReconciled (stalled respond) p) ∧
    ((respited k respond).answer = (stalled respond).answer ∧
      TeleologicalAttraction (respited k respond) ∧
      UnendingTruthfulGrace (respited k respond) ∧
      RestorativeJudgment (respited k respond) ∧
      (∀ t ≥ k, Lucid (respited k respond) t) ∧
      (FreelyReconciled (respited k respond) byConsent ↔
        ∃ s, ∀ t ≥ s, respond t = .consent) ∧
      (NoClearEyedFinalChoiceOfEvil (respited k respond) ↔
        ∀ s, ∃ t ≥ s, respond t = .consent)) ∧
    (∀ (p : Reception) t, respond t = .withhold →
      p t ((respited k respond).answer t) → ¬ NonCoercion p) := by
  have hLucid : ∀ t ≥ k, Lucid (respited k respond) t := by
    intro t ht
    have hNotLt : ¬ t < k := Nat.not_lt.mpr ht
    exact ⟨by simp [respited, hNotLt], by simp [RecognizesGood, respited, hNotLt]⟩
  refine ⟨⟨?_, ?_, ?_⟩,
    ⟨rfl, respited_attraction k respond, respited_grace k respond,
      respited_judgment k respond, hLucid, ?_, ?_⟩,
    ?_⟩
  · intro s hAll _
    have hZero : (stalled respond).obstruction s = 0 := (hAll s le_rfl).1
    exact Nat.one_ne_zero hZero
  · intro hRJ
    have hDrop := hRJ.purifies 0 trivial Nat.zero_lt_one
    exact Nat.lt_irrefl 1 hDrop
  · rintro p ⟨s, hTail⟩
    exact End.noConfusion (hTail s le_rfl).2.1.2
  · constructor
    · rintro ⟨s, hTail⟩
      exact ⟨s, fun t ht => (hTail t ht).1.1⟩
    · rintro ⟨s, hYes⟩
      refine ⟨max s k, fun t ht => ?_⟩
      have hS : s ≤ t := le_trans (le_max_left s k) ht
      have hK : k ≤ t := le_trans (le_max_right s k) ht
      exact (freeCommunionAt_iff_recognized_consent
        reception_by_consent.1 reception_by_consent.2 t).2
        ⟨hYes t hS, (hLucid t hK).2⟩
  · constructor
    · intro hHinge s
      let d := max s k
      have hNotAll : ¬ ∀ t ≥ d, (respited k respond).answer t = .withhold :=
        hHinge d (fun t ht => hLucid t (le_trans (le_max_right s k) ht))
      obtain ⟨t, ht⟩ := not_forall.mp hNotAll
      obtain ⟨hdt, hNe⟩ := Classical.not_imp.mp ht
      have hYes : respond t = .consent := by
        cases hAns : respond t with
        | consent => rfl
        | withhold => exact (hNe hAns).elim
      exact ⟨t, le_trans (le_max_left s k) hdt, hYes⟩
    · intro hCofinal s _ hRefuses
      obtain ⟨t, hst, hYes⟩ := hCofinal s
      have hWith : respond t = .withhold := hRefuses t hst
      rw [hYes] at hWith
      exact Answer.noConfusion hWith
  · intro p t hWith hRec hNC
    have hForced : p t .withhold := by
      simpa [respited, hWith] using hRec
    exact hNC t hForced

/-- **Signal-Only Information Updates Cannot Unlock a Bondage-Locked Action:**
Pure informational updates (`inform`) leave executive `bondage` unchanged, so any action
whose bondage plus intrinsic effort reaches or exceeds `reserve` stays excluded from
`authentic` under every `InformationUpdate`. -/
theorem signal_only_cannot_unlock {Action Fact : Type*}
    (q : DDF.Theology.GraceFreedomAndNonCoercivePersuasion.Decision Action Fact)
    (s : Situation Action Fact)
    (i : InformationUpdate Fact) {a : Action}
    (locked : (q.reserve : ℝ) ≤ s.bondage a + (q.effort a : ℝ)) :
    a ∉ authentic q (inform s i) := by
  intro hMem
  have hBudget := (Finset.mem_filter.mp hMem).2.1
  dsimp only [inform] at hBudget
  linarith

/-- **Respite Must Be Unconditional in Both Directions:**
1. Conditioning a proposer-controlled respite resource on assent triggers `Duress` and
   voids `ValidConsent` for every outward response.
2. Requiring prior consent from a person who lacks decision capacity likewise voids
   `ValidConsent` for every outward response. -/
theorem respite_must_be_unconditional {Fact Exit Resource : Type*}
    (d : DDF.LawAndEthics.ContractConsentCoercionAndDuress.Decision Fact Exit Resource)
    (respite : Resource) :
    (respite ∈ d.controls → respite ∈ d.conditioned →
      Duress d ∧ ∀ r, ¬ ValidConsent (d.record r)) ∧
    (¬ d.person.canDecide d.purpose → ∀ r, ¬ ValidConsent (d.record r)) := by
  refine ⟨fun hCtrl hCond => ⟨Or.inr (Or.inr ⟨respite, hCtrl, hCond⟩), fun r hVal =>
    Set.disjoint_left.mp hVal.noExploitation hCtrl hCond⟩,
    fun hNoCap => incapacity_excludes_all_responses d (Or.inr hNoCap)⟩

/-- Helper lemma: recurring illumination plus `RestorativeJudgment` forces obstruction to
reach zero in finite time. -/
private theorem restorative_judgment_reaches_zero {w : FiniteRationalWill}
    (hReturns : ∀ s, ∃ t ≥ s, w.illumination t) (hRJ : RestorativeJudgment w) :
    ∃ u, w.obstruction u = 0 := by
  have hAttained : ∃ k, ∃ t, w.obstruction t = k := ⟨_, 0, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hAttained
  have hLower (t : ℕ) : Nat.find hAttained ≤ w.obstruction t := Nat.find_min' hAttained ⟨t, rfl⟩
  obtain ⟨u, hsu, hVisit⟩ := hReturns s
  have hCap := hRJ.retained hsu
  refine ⟨u, ?_⟩
  by_contra hNe
  have hDrop := hRJ.purifies u hVisit (Nat.pos_of_ne_zero hNe)
  have hBound := hLower (u + 1)
  omega

/-- **`RestorativeJudgment`'s Purification Premise Requires Gate-Class Encounters:**
Inside a self-sealing `CorruptBasin` under bounded benign signals:
1. No will whose clearance (`obstruction t = 0`) tracks exit from `CorruptBasin` can
   jointly satisfy recurring illumination and `RestorativeJudgment` under any bounded
   benign signal schedule.
2. Conversely, whenever a schedule `sched` enables recurring illumination and
   `RestorativeJudgment` for a will whose clearance tracks basin exit, `sched` must apply
   at least one exogenous (non-bounded-benign) gate-class step.
3. Applying the exogenous gate-class step `StepInput.safeIntervention 1 1 1` after any
   bounded benign prefix exits `CorruptBasin` immediately while preserving constitutive
   nature, and realizes `RestorativeJudgment` on `respited 1 respond`. -/
theorem restorative_judgment_requires_gate_class_encounter {ν : Type*}
    (p : FormationParams) {R_crit H_crit m_crit B : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit)
    (hH_high : 1 - H_crit = m_crit) (h_filter : R_crit * B ≤ m_crit)
    (hR_lt : R_crit < 1)
    {s₀ : FormationTuple ν} (hs₀ : CorruptBasin R_crit H_crit m_crit s₀) :
    (∀ (c : ℕ → ℝ), (∀ t, 0 ≤ c t ∧ c t ≤ B) →
      ∀ (w : FiniteRationalWill),
        (∀ t, w.obstruction t = 0 →
          ¬ CorruptBasin R_crit H_crit m_crit (trajectory p (fun n => StepInput.benign (c n)) s₀ t)) →
        (∀ s, ∃ t ≥ s, w.illumination t) →
        ¬ RestorativeJudgment w) ∧
    (∀ (sched : ℕ → StepInput) (w : FiniteRationalWill),
      (∀ t, w.obstruction t = 0 →
        ¬ CorruptBasin R_crit H_crit m_crit (trajectory p sched s₀ t)) →
      (∀ s, ∃ t ≥ s, w.illumination t) →
      RestorativeJudgment w →
      ∃ t, ¬ ∃ c_ext, 0 ≤ c_ext ∧ c_ext ≤ B ∧ sched t = StepInput.benign c_ext) ∧
    (∀ (c : ℕ → ℝ), (∀ t, 0 ≤ c t ∧ c t ≤ B) → ∀ (t : ℕ) (respond : ℕ → Answer),
      let before := trajectory p (fun n => StepInput.benign (c n)) s₀ t
      let after := pipelineStep p (StepInput.safeIntervention 1 1 1) before
      CorruptBasin R_crit H_crit m_crit before ∧
        ¬ CorruptBasin R_crit H_crit m_crit after ∧
        after.openness = 1 ∧ after.nature = s₀.nature ∧
        RestorativeJudgment (respited 1 respond)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc w hClear hRet hRJ
    obtain ⟨u, hu⟩ := restorative_judgment_reaches_zero hRet hRJ
    have hTrap := (self_sealing_corrupt_basin_invariant_under_bounded_signals
      p hm_le_tau hH_high h_filter hs₀ c hc).1 u
    exact hClear u hu hTrap
  · intro sched w hClear hRet hRJ
    obtain ⟨u, hu⟩ := restorative_judgment_reaches_zero hRet hRJ
    have hEsc := hClear u hu
    obtain ⟨t, _, hExog⟩ :=
      (corruptBasin_escape_requires_exogenous_step p hm_le_tau hH_high h_filter hs₀).1 sched u hEsc
    exact ⟨t, hExog⟩
  · intro c hc t respond
    obtain ⟨hBef, hAft, hOpen, hNat⟩ :=
      safe_standing_after_bounded_pressure p hm_le_tau hH_high h_filter hR_lt hs₀ c hc t
    exact ⟨hBef, hAft, hOpen, hNat, respited_judgment 1 respond⟩

/-- Parameter bundle for a 1D discrete-step trap-and-recovery openness basin:
below `theta`, autonomous dynamics contract toward `0` by factor `gamma ∈ [0, 1)`;
at or above `theta`, autonomous dynamics recover toward `1` at rate `eta ∈ (0, 1]`;
gate-class respite supplies positive additive lift `lift > 0` capped at `1`. -/
structure RespiteBasinParams where
  theta : ℝ
  gamma : ℝ
  eta : ℝ
  lift : ℝ
  hTheta_pos : 0 < theta
  hTheta_le_one : theta ≤ 1
  hGamma_nonneg : 0 ≤ gamma
  hGamma_lt_one : gamma < 1
  hEta_pos : 0 < eta
  hEta_le_one : eta ≤ 1
  hLift_pos : 0 < lift

/-- Autonomous openness step when gate intervention is OFF: traps states below `theta`
toward `0` and sustains recovery toward `1` for states at or above `theta`. -/
def autonomousOpennessStep (P : RespiteBasinParams) (x : ℝ) : ℝ :=
  if x < P.theta then P.gamma * x else x + P.eta * (1 - x)

/-- Exogenous gate-class respite step supplying lift `P.lift > 0` capped at full openness `1`. -/
def gateRespiteStep (P : RespiteBasinParams) (x : ℝ) : ℝ :=
  min 1 (x + P.lift)

/-- Discrete-step trajectory applying exogenous gate respite for the first `T` steps
(`t < T`) and turning intervention completely OFF (`autonomousOpennessStep`) thereafter. -/
def respiteTrajectory (P : RespiteBasinParams) (x₀ : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
    if t < T then gateRespiteStep P (respiteTrajectory P x₀ T t)
    else autonomousOpennessStep P (respiteTrajectory P x₀ T t)

/-- Exact closed-form minimum finite respite duration `⌈(theta - x₀) / lift⌉`. -/
def minRespiteDuration (P : RespiteBasinParams) (x₀ : ℝ) : ℕ :=
  Nat.ceil ((P.theta - x₀) / P.lift)

private lemma min_one_add_lift {a g : ℝ} (hg : 0 ≤ g) :
    min 1 (min 1 a + g) = min 1 (a + g) := by
  by_cases ha : a ≤ 1
  · rw [min_eq_right ha]
  · have ha' : 1 < a := lt_of_not_ge ha
    rw [min_eq_left ha'.le, min_eq_left (by linarith), min_eq_left (by linarith)]

private theorem gateRespiteStep_iterate (P : RespiteBasinParams) {x₀ : ℝ} (hx₁ : x₀ ≤ 1) (t : ℕ) :
    (gateRespiteStep P)^[t] x₀ = min 1 (x₀ + (t : ℝ) * P.lift) := by
  induction t with
  | zero =>
    simp [min_eq_right hx₁]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, gateRespiteStep, min_one_add_lift P.hLift_pos.le]
    push_cast
    ring_nf

private theorem respiteTrajectory_during_respite (P : RespiteBasinParams) {x₀ : ℝ}
    (hx₁ : x₀ ≤ 1) (T : ℕ) :
    ∀ t ≤ T, respiteTrajectory P x₀ T t = min 1 (x₀ + (t : ℝ) * P.lift) := by
  intro t ht
  induction t with
  | zero =>
    simp [respiteTrajectory, min_eq_right hx₁]
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    rw [respiteTrajectory, ite_eq_left hlt, ih (Nat.le_of_lt hlt), gateRespiteStep,
      min_one_add_lift P.hLift_pos.le]
    push_cast
    ring_nf

private theorem respiteTrajectory_post_open (P : RespiteBasinParams) {x₀ : ℝ}
    {T : ℕ} (hOpen : P.theta ≤ respiteTrajectory P x₀ T T)
    (hLeOne : respiteTrajectory P x₀ T T ≤ 1) (k : ℕ) :
    P.theta ≤ respiteTrajectory P x₀ T (T + k) ∧
      respiteTrajectory P x₀ T (T + k) ≤ 1 ∧
      1 - respiteTrajectory P x₀ T (T + k) =
        (1 - P.eta) ^ k * (1 - respiteTrajectory P x₀ T T) := by
  induction k with
  | zero =>
    simp [hOpen, hLeOne]
  | succ k ih =>
    obtain ⟨hGe, hLe, hDef⟩ := ih
    have hStep : respiteTrajectory P x₀ T (T + (k + 1)) =
        respiteTrajectory P x₀ T (T + k) + P.eta * (1 - respiteTrajectory P x₀ T (T + k)) := by
      rw [show T + (k + 1) = (T + k) + 1 by omega, respiteTrajectory,
        ite_eq_right (by omega : ¬ T + k < T), autonomousOpennessStep,
        ite_eq_right (not_lt.mpr hGe)]
    have hNonnegDef : 0 ≤ 1 - respiteTrajectory P x₀ T (T + k) := sub_nonneg.mpr hLe
    have hDefNext : 1 - respiteTrajectory P x₀ T (T + (k + 1)) =
        (1 - P.eta) ^ (k + 1) * (1 - respiteTrajectory P x₀ T T) := by
      rw [hStep]
      have hMul : 1 - (respiteTrajectory P x₀ T (T + k) +
          P.eta * (1 - respiteTrajectory P x₀ T (T + k))) =
          (1 - P.eta) * (1 - respiteTrajectory P x₀ T (T + k)) := by ring
      rw [hMul, hDef, pow_succ']
      ring
    refine ⟨?_, ?_, hDefNext⟩
    · rw [hStep]
      have hInc : 0 ≤ P.eta * (1 - respiteTrajectory P x₀ T (T + k)) :=
        mul_nonneg P.hEta_pos.le hNonnegDef
      linarith
    · have hPowNN : 0 ≤ (1 - P.eta) ^ (k + 1) := pow_nonneg (sub_nonneg.mpr P.hEta_le_one) _
      have hBaseNN : 0 ≤ 1 - respiteTrajectory P x₀ T T := sub_nonneg.mpr hLeOne
      have hNN : 0 ≤ 1 - respiteTrajectory P x₀ T (T + (k + 1)) := by
        rw [hDefNext]
        exact mul_nonneg hPowNN hBaseNN
      linarith

private theorem respiteTrajectory_post_trapped (P : RespiteBasinParams) {x₀ : ℝ}
    {T : ℕ} (hNN : 0 ≤ respiteTrajectory P x₀ T T)
    (hLt : respiteTrajectory P x₀ T T < P.theta) (k : ℕ) :
    0 ≤ respiteTrajectory P x₀ T (T + k) ∧
      respiteTrajectory P x₀ T (T + k) < P.theta ∧
      respiteTrajectory P x₀ T (T + k) =
        P.gamma ^ k * respiteTrajectory P x₀ T T := by
  induction k with
  | zero =>
    simp [hNN, hLt]
  | succ k ih =>
    obtain ⟨hGe0, hBelow, hEq⟩ := ih
    have hStep : respiteTrajectory P x₀ T (T + (k + 1)) =
        P.gamma * respiteTrajectory P x₀ T (T + k) := by
      rw [show T + (k + 1) = (T + k) + 1 by omega, respiteTrajectory,
        ite_eq_right (by omega : ¬ T + k < T), autonomousOpennessStep, ite_eq_left hBelow]
    refine ⟨?_, ?_, ?_⟩
    · rw [hStep]
      exact mul_nonneg P.hGamma_nonneg hGe0
    · rw [hStep]
      have hLe : P.gamma * respiteTrajectory P x₀ T (T + k) ≤
          1 * respiteTrajectory P x₀ T (T + k) :=
        mul_le_mul_of_nonneg_right P.hGamma_lt_one.le hGe0
      linarith
    · rw [hStep, hEq, pow_succ']
      ring

private theorem respiteTrajectory_tendsto_one_of_open (P : RespiteBasinParams) {x₀ : ℝ}
    {T : ℕ} (hOpen : P.theta ≤ respiteTrajectory P x₀ T T)
    (hLeOne : respiteTrajectory P x₀ T T ≤ 1) :
    Tendsto (respiteTrajectory P x₀ T) atTop (𝓝 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat T]
  have hEq : (fun k => respiteTrajectory P x₀ T (k + T)) =
      fun k => 1 - (1 - P.eta) ^ k * (1 - respiteTrajectory P x₀ T T) := by
    funext k
    have hDef := (respiteTrajectory_post_open P hOpen hLeOne k).2.2
    rw [Nat.add_comm k T]
    linarith
  rw [hEq]
  have hPow : Tendsto (fun k : ℕ => (1 - P.eta) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr P.hEta_le_one)
      (by linarith [P.hEta_pos])
  have hProd : Tendsto (fun k : ℕ => (1 - P.eta) ^ k * (1 - respiteTrajectory P x₀ T T))
      atTop (𝓝 (0 * (1 - respiteTrajectory P x₀ T T))) :=
    hPow.mul_const _
  simpa using tendsto_const_nhds.sub hProd

private theorem respiteTrajectory_tendsto_zero_of_trapped (P : RespiteBasinParams) {x₀ : ℝ}
    {T : ℕ} (hNN : 0 ≤ respiteTrajectory P x₀ T T)
    (hLt : respiteTrajectory P x₀ T T < P.theta) :
    Tendsto (respiteTrajectory P x₀ T) atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat T]
  have hEq : (fun k => respiteTrajectory P x₀ T (k + T)) =
      fun k => P.gamma ^ k * respiteTrajectory P x₀ T T := by
    funext k
    rw [Nat.add_comm k T]
    exact (respiteTrajectory_post_trapped P hNN hLt k).2.2
  rw [hEq]
  have hPow : Tendsto (fun k : ℕ => P.gamma ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one P.hGamma_nonneg P.hGamma_lt_one
  simpa using hPow.mul_const (respiteTrajectory P x₀ T T)

/-- Every `RespiteBasinParams` induces a `SelfReinforcingTrap ℝ` on `[0, P.theta)`,
with exogenous exit achieved by iterating `gateRespiteStep` `minRespiteDuration P x` times. -/
def respiteBasinTrap (P : RespiteBasinParams) : SelfReinforcingTrap ℝ where
  InTrap x := 0 ≤ x ∧ x < P.theta
  pressureStep := autonomousOpennessStep P
  exogenousStep x := (gateRespiteStep P)^[minRespiteDuration P x] x
  pressure_closed x hx := by
    rw [autonomousOpennessStep, ite_eq_left hx.2]
    refine ⟨mul_nonneg P.hGamma_nonneg hx.1, ?_⟩
    have hLe : P.gamma * x ≤ 1 * x := mul_le_mul_of_nonneg_right P.hGamma_lt_one.le hx.1
    linarith [hx.2]
  exogenous_exit x hx := by
    have hx₁ : x ≤ 1 := le_trans hx.2.le P.hTheta_le_one
    rw [gateRespiteStep_iterate P hx₁]
    intro hIn
    have hCeil : (P.theta - x) / P.lift ≤ (minRespiteDuration P x : ℝ) :=
      Nat.le_ceil _
    have hMul : P.theta - x ≤ (minRespiteDuration P x : ℝ) * P.lift :=
      (div_le_iff₀ P.hLift_pos).mp hCeil
    have hGe : P.theta ≤ min 1 (x + (minRespiteDuration P x : ℝ) * P.lift) :=
      le_min P.hTheta_le_one (by linarith)
    exact not_lt.mpr hGe hIn.2

/-- **Exact Minimum Finite Respite Duration (`iff` Phase-Boundary Closure):**
For any trap-and-recovery openness basin `P` and any initially trapped state
`0 ≤ x₀ < P.theta`, let `T_min := minRespiteDuration P x₀ = Nat.ceil ((P.theta - x₀) / P.lift)`.
Then `1 ≤ T_min`, and for every candidate respite duration `T : ℕ`:
1. Turning intervention OFF after `T` steps leaves openness self-sustainingly at or
   above `P.theta` forever iff `T_min ≤ T`.
2. The post-withdrawal trajectory converges to full openness `1` iff `T_min ≤ T`.
3. Turning intervention OFF after `T` steps falls back strictly below `P.theta` forever
   iff `T < T_min`.
4. The post-withdrawal trajectory collapses to `0` iff `T < T_min`.
5. Stopping even one step early (`T = T_min - 1`) falls back into the trap and collapses
   to `0`, while holding to `T = T_min` remains self-sustainingly open and converges to `1`. -/
theorem minimum_finite_respite_duration_iff (P : RespiteBasinParams) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (hTrapped : x₀ < P.theta) (T : ℕ) :
    let T_min := minRespiteDuration P x₀
    1 ≤ T_min ∧
    ((∀ k, P.theta ≤ respiteTrajectory P x₀ T (T + k)) ↔ T_min ≤ T) ∧
    (Tendsto (respiteTrajectory P x₀ T) atTop (𝓝 1) ↔ T_min ≤ T) ∧
    ((∀ k, respiteTrajectory P x₀ T (T + k) < P.theta) ↔ T < T_min) ∧
    (Tendsto (respiteTrajectory P x₀ T) atTop (𝓝 0) ↔ T < T_min) ∧
    ((∀ k, P.theta ≤ respiteTrajectory P x₀ T_min (T_min + k)) ∧
      Tendsto (respiteTrajectory P x₀ T_min) atTop (𝓝 1) ∧
      (∀ k, respiteTrajectory P x₀ (T_min - 1) ((T_min - 1) + k) < P.theta) ∧
      Tendsto (respiteTrajectory P x₀ (T_min - 1)) atTop (𝓝 0)) := by
  intro T_min
  have hx₁ : x₀ ≤ 1 := le_trans hTrapped.le P.hTheta_le_one
  have hPosRatio : 0 < (P.theta - x₀) / P.lift :=
    div_pos (sub_pos.mpr hTrapped) P.hLift_pos
  have hOneLe : 1 ≤ T_min := Nat.ceil_pos.mpr hPosRatio
  have hAt : ∀ S : ℕ, respiteTrajectory P x₀ S S = min 1 (x₀ + (S : ℝ) * P.lift) :=
    fun S => respiteTrajectory_during_respite P hx₁ S S le_rfl
  have hNN : ∀ S : ℕ, 0 ≤ respiteTrajectory P x₀ S S := by
    intro S
    rw [hAt S]
    exact le_min zero_le_one (add_nonneg hx₀ (mul_nonneg (Nat.cast_nonneg S) P.hLift_pos.le))
  have hLeOne : ∀ S : ℕ, respiteTrajectory P x₀ S S ≤ 1 := by
    intro S
    rw [hAt S]
    exact min_le_left _ _
  have hThreshIff : ∀ S : ℕ, P.theta ≤ respiteTrajectory P x₀ S S ↔ T_min ≤ S := by
    intro S
    rw [hAt S, le_min_iff, and_iff_right P.hTheta_le_one]
    change P.theta ≤ x₀ + (S : ℝ) * P.lift ↔ Nat.ceil ((P.theta - x₀) / P.lift) ≤ S
    rw [Nat.ceil_le, div_le_iff₀ P.hLift_pos]
    constructor <;> intro h <;> linarith
  have hOpenIff : ∀ S : ℕ, (∀ k, P.theta ≤ respiteTrajectory P x₀ S (S + k)) ↔ T_min ≤ S := by
    intro S
    constructor
    · intro hAll
      exact (hThreshIff S).mp (by simpa using hAll 0)
    · intro hGe k
      exact (respiteTrajectory_post_open P ((hThreshIff S).mpr hGe) (hLeOne S) k).1
  have hTrapIff : ∀ S : ℕ, (∀ k, respiteTrajectory P x₀ S (S + k) < P.theta) ↔ S < T_min := by
    intro S
    constructor
    · intro hAll
      by_contra hNotLt
      have hGe : T_min ≤ S := Nat.le_of_not_lt hNotLt
      exact not_lt.mpr ((hOpenIff S).mpr hGe 0) (hAll 0)
    · intro hLt k
      have hBelow : respiteTrajectory P x₀ S S < P.theta :=
        lt_of_not_ge (fun hGe => (Nat.not_le_of_gt hLt) ((hThreshIff S).mp hGe))
      exact (respiteTrajectory_post_trapped P (hNN S) hBelow k).2.1
  have hLimOneIff : ∀ S : ℕ, Tendsto (respiteTrajectory P x₀ S) atTop (𝓝 1) ↔ T_min ≤ S := by
    intro S
    constructor
    · intro hLim1
      by_contra hNotGe
      have hLt : S < T_min := Nat.lt_of_not_ge hNotGe
      have hBelow : respiteTrajectory P x₀ S S < P.theta := by
        simpa using (hTrapIff S).mpr hLt 0
      have hLim0 := respiteTrajectory_tendsto_zero_of_trapped P (hNN S) hBelow
      exact zero_ne_one (tendsto_nhds_unique hLim0 hLim1)
    · intro hGe
      exact respiteTrajectory_tendsto_one_of_open P ((hThreshIff S).mpr hGe) (hLeOne S)
  have hLimZeroIff : ∀ S : ℕ, Tendsto (respiteTrajectory P x₀ S) atTop (𝓝 0) ↔ S < T_min := by
    intro S
    constructor
    · intro hLim0
      by_contra hNotLt
      have hGe : T_min ≤ S := Nat.le_of_not_lt hNotLt
      have hLim1 := respiteTrajectory_tendsto_one_of_open P ((hThreshIff S).mpr hGe) (hLeOne S)
      exact zero_ne_one (tendsto_nhds_unique hLim0 hLim1)
    · intro hLt
      have hBelow : respiteTrajectory P x₀ S S < P.theta := by
        simpa using (hTrapIff S).mpr hLt 0
      exact respiteTrajectory_tendsto_zero_of_trapped P (hNN S) hBelow
  have hEarly : T_min - 1 < T_min := by omega
  exact ⟨hOneLe, hOpenIff T, hLimOneIff T, hTrapIff T, hLimZeroIff T,
    (hOpenIff T_min).mpr le_rfl, (hLimOneIff T_min).mpr le_rfl,
    (hTrapIff (T_min - 1)).mpr hEarly, (hLimZeroIff (T_min - 1)).mpr hEarly⟩

/-- Finite-duration safe-standing schedule on the 10-stage formation pipeline:
applies `StepInput.safeIntervention 1 1 1` for `t < T` and withdraws to `StepInput.benign 1`
for all `t ≥ T`. -/
def finiteFormationRespiteSchedule (T : ℕ) : ℕ → StepInput :=
  fun t => if t < T then StepInput.safeIntervention 1 1 1 else StepInput.benign 1

private theorem formation_trajectory_prefix_eq {ν : Type*} (p : FormationParams)
    (sched₁ sched₂ : ℕ → StepInput) (s₀ : FormationTuple ν) {K : ℕ}
    (hAgree : ∀ t < K, sched₁ t = sched₂ t) :
    ∀ t ≤ K, trajectory p sched₁ s₀ t = trajectory p sched₂ s₀ t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < K := Nat.lt_of_succ_le ht
    change pipelineStep p (sched₁ t) (trajectory p sched₁ s₀ t) =
      pipelineStep p (sched₂ t) (trajectory p sched₂ s₀ t)
    rw [hAgree t hlt, ih (Nat.le_of_lt hlt)]

private theorem formation_trajectory_add {ν : Type*} (p : FormationParams)
    (sched : ℕ → StepInput) (s₀ : FormationTuple ν) (T k : ℕ) :
    trajectory p sched s₀ (T + k) =
      trajectory p (fun j => sched (T + j)) (trajectory p sched s₀ T) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show T + (k + 1) = (T + k) + 1 by omega]
    change pipelineStep p (sched (T + k)) (trajectory p sched s₀ (T + k)) =
      pipelineStep p (sched (T + k))
        (trajectory p (fun j => sched (T + j)) (trajectory p sched s₀ T) k)
    rw [ih]

/-- **Finite-Duration Withdrawal Persistence on the Full Eight-Coordinate Formation Pipeline:**
For any `FormationParams`, healthy threshold `p.tauCrit < r_hi < 1`, and admissible state `s₀`,
there is a finite respite duration `K ≥ 1` such that for every `T ≥ K`, withdrawing the gate
intervention completely at step `T` (`finiteFormationRespiteSchedule T`) still preserves
`HealthyBasin r_hi`, full openness `openness = 1`, `p.tauCrit < alignmentIndex`, and invariant
nature forever after withdrawal, whereas `T = 0` from `corruptEquilibrium N` stays sealed at
`openness = 0` forever. -/
theorem formation_finite_respite_then_withdrawal_sustains_health {ν : Type*}
    (p : FormationParams) {r_hi : ℝ} (hr_gt : p.tauCrit < r_hi) (hr_lt : r_hi < 1)
    {s₀ : FormationTuple ν} (hs₀ : DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.Admissible s₀) :
    (∃ K : ℕ, 1 ≤ K ∧ ∀ T ≥ K, ∀ k : ℕ,
      let st := trajectory p (finiteFormationRespiteSchedule T) s₀ (T + k)
      HealthyBasin r_hi st ∧ st.openness = 1 ∧ p.tauCrit < alignmentIndex st ∧
        st.nature = s₀.nature) ∧
    (∀ (N : ν) (k : ℕ),
      trajectory p (finiteFormationRespiteSchedule 0) (corruptEquilibrium N) k =
        corruptEquilibrium N ∧
      (trajectory p (finiteFormationRespiteSchedule 0) (corruptEquilibrium N) k).openness = 0) := by
  obtain ⟨K, hK1, hKHealthy⟩ :=
    safeIntervention_enters_healthyBasin_in_finite_time p hr_lt hs₀
  refine ⟨⟨K, hK1, fun T hTK k => ?_⟩, ?_⟩
  · have hPrefix : trajectory p (finiteFormationRespiteSchedule T) s₀ T =
        trajectory p (fun _ => StepInput.safeIntervention 1 1 1) s₀ T :=
      formation_trajectory_prefix_eq p (finiteFormationRespiteSchedule T)
        (fun _ => StepInput.safeIntervention 1 1 1) s₀
        (fun t ht => ite_eq_left ht) T le_rfl
    have hHealthyT : HealthyBasin r_hi (trajectory p (finiteFormationRespiteSchedule T) s₀ T) := by
      rw [hPrefix]
      exact hKHealthy T hTK
    have hTailSched : (fun j => finiteFormationRespiteSchedule T (T + j)) =
        fun _ => StepInput.benign 1 := by
      funext j
      simp [finiteFormationRespiteSchedule]
    have hAt : trajectory p (finiteFormationRespiteSchedule T) s₀ (T + k) =
        trajectory p (fun _ => StepInput.benign 1)
          (trajectory p (finiteFormationRespiteSchedule T) s₀ T) k := by
      rw [formation_trajectory_add, hTailSched]
    have hPersist :=
      healthy_basin_invariant_after_intervention_withdrawal p hr_gt hr_lt.le hHealthyT
    have hNat := nature_strictly_invariant_across_all_trajectories p
      (finiteFormationRespiteSchedule T) s₀ (T + k)
    refine ⟨?_, ?_, ?_, hNat⟩
    · rw [hAt]; exact hPersist.1 k
    · rw [hAt]; exact (hPersist.2 k).1
    · rw [hAt]; exact (hPersist.2 k).2
  · intro N k
    have hZero : finiteFormationRespiteSchedule 0 = fun _ => StepInput.benign 1 := by
      funext t
      simp [finiteFormationRespiteSchedule]
    rw [hZero]
    have hFix := corruptEquilibrium_absorbing_for_all_benign_signals p N (fun _ => 1) k
    exact ⟨hFix, by rw [hFix]; rfl⟩

end RespiteCorridorAndDuration

/-! ## 2. Finite-Gravity ECT Requires an Exogenous Exit -/

section FiniteGravityTrapBounds

open DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
  (SelfReinforcingTrap delayed_exit)
open DDF.Rivals.AugustinianReformedECT

/-- **Finite-Gravity ECT Requires an Exogenous Exit:**
Under `NoOvercollection`, a finite opening charge (`a.original ≠ ⊤`), and non-culpability
inside a `SelfReinforcingTrap` (trapped epochs record `.refrain`), eternal conscious
punishment (`ECT l`) is impossible without an exogenous exit from the trap. -/
theorem ect_on_finite_gravity_requires_exogenous_exit {S : Type*}
    (T : SelfReinforcingTrap S) {s : S} (hs : T.InTrap s)
    {a : Account} {l : Life} (limit : NoOvercollection a l) (finite : a.original ≠ ⊤)
    (nonculpable : ∀ t, T.InTrap (T.pressureStep^[t] s) → a.choice t = .refrain) :
    ¬ ECT l := by
  intro ect
  rcases ect_requires_infinite_gravity_or_persistent_rebellion limit ect with hInf | hPers
  · exact finite hInf
  · obtain ⟨t, _, k, hReb⟩ := hPers 0
    have hRef : a.choice t = .refrain := nonculpable t (delayed_exit T hs t).1
    rw [hRef] at hReb
    exact Choice.noConfusion hReb

/-- **Trapped Punitive Collection Is Capped by the Opening Charge:**
Under `NoOvercollection` and non-culpability inside a `SelfReinforcingTrap`, an account
with finite opening charge `opening` accumulates zero renewed desert and satisfies
`LifetimePunitiveCeiling l opening`. -/
theorem trapped_collection_capped_by_opening {S : Type*}
    (T : SelfReinforcingTrap S) {s : S} (hs : T.InTrap s)
    {a : Account} {l : Life} {opening : ℕ}
    (limit : NoOvercollection a l) (finite : a.original = opening)
    (nonculpable : ∀ t, T.InTrap (T.pressureStep^[t] s) → a.choice t = .refrain) :
    LifetimePunitiveCeiling l opening := by
  have hZeroRenew : ∀ t, a.renewed t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change a.renewed t + (a.choice t).charge = 0
      rw [ih, nonculpable t (delayed_exit T hs t).1]
      rfl
  intro n
  have hBound := finite_balance_never_overdrawn limit finite n
  simpa [hZeroRenew n] using hBound

/-- **Finite-Gravity Trapped ECT Cost Dichotomy:**
For a never-released trapped non-culpable agent under `NoOvercollection`, sustaining `ECT l`
forces `a.original = ⊤`, which breaks `FiniteCapacityProportionality a cap` and
`LifetimePunitiveCeiling l cap` for every finite `cap : ℕ`. -/
theorem finite_gravity_trapped_ect_dichotomy {S : Type*}
    (T : SelfReinforcingTrap S) {s : S} (hs : T.InTrap s)
    {a : Account} {l : Life} (limit : NoOvercollection a l)
    (nonculpable : ∀ t, T.InTrap (T.pressureStep^[t] s) → a.choice t = .refrain)
    (ect : ECT l) :
    a.original = ⊤ ∧
      (∀ cap : ℕ, ¬ FiniteCapacityProportionality a cap) ∧
      (∀ cap : ℕ, ¬ LifetimePunitiveCeiling l cap) := by
  have hTop : a.original = ⊤ := by
    by_contra hFin
    exact ect_on_finite_gravity_requires_exogenous_exit T hs limit hFin nonculpable ect
  exact ⟨hTop, infinite_offense_exceeds_capacity hTop, ect_exceeds_lifetime_ceiling ect⟩

end FiniteGravityTrapBounds

/-! ## 3. Lament-Gated Validly Endorsed Horror Defeat -/

section ValidlyEndorsedDefeatSection

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
open DDF.LawAndEthics.ContractConsentCoercionAndDuress
  (Decision CapacityProfile Proposal Response ValidConsent Duress)

/-- Agreement terms governing a sufferer's injury appraisal, with explicit lament
(`.repudiates`) included among the offered exits. -/
structure AppraisalTerms (Fact : Type*) where
  terms : Agreement Fact HorrorEpisode.InjuryAppraisal
  laments : HorrorEpisode.InjuryAppraisal.repudiates ∈ terms.exits

/-- **Lament-Gated Validly Endorsed Defeat:**
Strengthens raw `HorrorEpisode.EndorsedDefeat` by requiring that the appraisal take place
under `Agreement.Free` with unpunished lament (`.repudiates`) preserved as an offered exit. -/
def ValidlyEndorsedDefeat {Act Person Receipt Good Fact : Type*}
    (e : HorrorEpisode Act Person Receipt Good)
    (appraisal : Person → ℕ → Act → Good → HorrorEpisode.InjuryAppraisal)
    (a : AppraisalTerms Fact) : Prop :=
  e.EndorsedDefeat appraisal ∧ a.terms.Free

/-- **Punished Lament Voids Endorsed Defeat:**
Whenever lament (`.repudiates`) carries a reprisal in `a.terms.reprisals`, no testimony
can constitute `ValidlyEndorsedDefeat`. -/
theorem punished_lament_voids_endorsed_defeat {Act Person Receipt Good Fact : Type*}
    (e : HorrorEpisode Act Person Receipt Good)
    (appraisal : Person → ℕ → Act → Good → HorrorEpisode.InjuryAppraisal)
    (a : AppraisalTerms Fact)
    (reprisal : HorrorEpisode.InjuryAppraisal.repudiates ∈ a.terms.reprisals) :
    ¬ ValidlyEndorsedDefeat e appraisal a :=
  fun h => Agreement.not_free_of_reprisal a.laments reprisal h.2

/-- Exact reprisal boundary on `ValidlyEndorsedDefeat`: starting from a valid endorsed
defeat, adding a reprisal set `R` preserves `ValidlyEndorsedDefeat` iff `R` stays disjoint
from all offered appraisal exits (in particular excluding `.repudiates`). -/
theorem validly_endorsed_defeat_after_reprisal_iff {Act Person Receipt Good Fact : Type*}
    (e : HorrorEpisode Act Person Receipt Good)
    (appraisal : Person → ℕ → Act → Good → HorrorEpisode.InjuryAppraisal)
    (a : AppraisalTerms Fact)
    (hValid : ValidlyEndorsedDefeat e appraisal a)
    (R : Set HorrorEpisode.InjuryAppraisal) :
    let a' : AppraisalTerms Fact :=
      ⟨{ a.terms with reprisals := a.terms.reprisals ∪ R }, a.laments⟩
    ValidlyEndorsedDefeat e appraisal a' ↔ Disjoint a.terms.exits R := by
  dsimp only [ValidlyEndorsedDefeat]
  rw [and_iff_right hValid.1]
  exact Agreement.free_add_reprisals_iff hValid.2 R

/-- Free appraisal terms where full material truth is disclosed and lament (`.repudiates`)
is an available, unpunished exit. -/
def freeLamentTerms : AppraisalTerms Unit where
  terms :=
    { facts := Set.univ
      material := Set.univ
      disclosed := Set.univ
      understood := True
      assented := True
      exits := {HorrorEpisode.InjuryAppraisal.repudiates}
      usable := Set.univ
      reprisals := ∅ }
  laments := Set.mem_singleton _

/-- Coerced appraisal terms attaching a reprisal directly to lament (`.repudiates`). -/
def punishedLamentTerms : AppraisalTerms Unit where
  terms := { freeLamentTerms.terms with reprisals := {HorrorEpisode.InjuryAppraisal.repudiates} }
  laments := Set.mem_singleton _

/-- Corresponding consent-law decision whose `.terms` record matches a given reprisal set
over `HorrorEpisode.InjuryAppraisal`. -/
def appraisalDecision (reprisals : Set HorrorEpisode.InjuryAppraisal) :
    Decision Unit HorrorEpisode.InjuryAppraisal Unit where
  proposal :=
    { offerId := 0
      purpose := .ordinary
      facts := Set.univ
      material := Set.univ
      exploitativeTerms := False }
  person :=
    { majority := 18
      minimumAge := fun _ => 18
      age := 25
      canDecide := fun _ => True }
  response := ⟨true, false, false, false⟩
  disclosed := Set.univ
  understood := True
  exits := {HorrorEpisode.InjuryAppraisal.repudiates}
  usable := Set.univ
  reprisals := reprisals
  threatened := False
  controls := Set.univ
  conditioned := ∅

private theorem freeLamentTerms_free : freeLamentTerms.terms.Free where
  assent := trivial
  informed := trivial
  truthful := Set.Subset.rfl
  complete := fun _ h => h.1
  exit := ⟨.repudiates, Set.mem_singleton _, trivial⟩
  noReprisal := Set.disjoint_empty _

/-- **Gap Witness:** Raw `HorrorEpisode.EndorsedDefeat` can pass on the Adams separation
episode even when lament is punished under `Duress`, whereas `ValidlyEndorsedDefeat`
rejects that coerced endorsement. -/
theorem raw_endorsed_defeat_admits_punished_lament_and_duress :
    let e := delayedEpisode false true 1
    let testimony := fun (reply : HorrorEpisode.InjuryAppraisal) (_ : Unit) (t : ℕ)
      (act : Bool) (_ : Unit) => if t = e.reviewAt ∧ act = e.act then reply else .silent
    let d := appraisalDecision {HorrorEpisode.InjuryAppraisal.repudiates}
    e.EndorsedDefeat (testimony .endorses) ∧
      ¬ ValidlyEndorsedDefeat e (testimony .endorses) punishedLamentTerms ∧
      Duress d ∧
      ∀ r, ¬ ValidConsent (d.record r) := by
  intro e testimony d
  have hAdams := adams_endorsement_separation
  dsimp only at hAdams
  have hRep : HorrorEpisode.InjuryAppraisal.repudiates ∈ punishedLamentTerms.terms.reprisals :=
    Set.mem_singleton _
  refine ⟨hAdams.2.2.1,
    punished_lament_voids_endorsed_defeat e (testimony .endorses) punishedLamentTerms hRep,
    Or.inr (Or.inl ⟨.repudiates, Set.mem_singleton _, Set.mem_singleton _⟩),
    fun r hVal => ?_⟩
  exact Agreement.not_free_of_reprisal (a := (d.record r).terms)
    (Set.mem_singleton _) (Set.mem_singleton _) hVal.free

/-- **Realizability Witness:** On the exact same Adams separation episode, non-coerced
`ValidlyEndorsedDefeat` with unpunished lament is jointly realizable alongside
`ValidConsent` (and still separated from `.repudiates` and `.silent`). -/
theorem noncoerced_validly_endorsed_defeat_realizable :
    let e := delayedEpisode false true 1
    let testimony := fun (reply : HorrorEpisode.InjuryAppraisal) (_ : Unit) (t : ℕ)
      (act : Bool) (_ : Unit) => if t = e.reviewAt ∧ act = e.act then reply else .silent
    let d := appraisalDecision ∅
    ValidlyEndorsedDefeat e (testimony .endorses) freeLamentTerms ∧
      ¬ ValidlyEndorsedDefeat e (testimony .repudiates) freeLamentTerms ∧
      ¬ ValidlyEndorsedDefeat e (testimony .silent) freeLamentTerms ∧
      ValidConsent d := by
  intro e testimony d
  have hAdams := adams_endorsement_separation
  dsimp only at hAdams
  have hFree : d.terms.Free := by
    refine ⟨⟨Or.inl rfl, rfl, rfl⟩, trivial, Set.Subset.rfl, fun _ h => h.1,
      ⟨.repudiates, Set.mem_singleton _, trivial⟩, Set.disjoint_empty _⟩
  have hVal : ValidConsent d :=
    ⟨⟨by decide, trivial⟩, hFree, fun h => h.elim (by decide) id, id, Set.disjoint_empty _⟩
  exact ⟨⟨hAdams.2.2.1, freeLamentTerms_free⟩,
    fun h => hAdams.2.2.2.1 h.1,
    fun h => hAdams.2.2.2.2 h.1,
    hVal⟩

end ValidlyEndorsedDefeatSection

/-! ## 4. Lost-Victim Horror Prices and Lucidity-Aware Conditionalist Terminal Standards -/

section LostVictimHorrorPricesAndLucidTerminalStandard

open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
open DDF.Rivals.AugustinianReformedECT (Embodiment ECT)
open DDF.Rivals.ConditionalImmortalitySteelman
open DDF.Rivals.UniversalReconciliationSteelman
  (FreelyReconciled pilgrimage byConsent universal_without_uniform_deadline)

/-- **ECT Structural Price on Lost Victims:**
Given `Embodiment l` and a restoration bridge from joyful encounter at review to
`l.restored`, any sufferer under `ECT l` cannot achieve `e.InternalDefeat` (equivalently,
universal internal defeat forbids `ECT l` for that sufferer under the bridge). -/
theorem ect_forbids_internal_defeat_of_the_lost {Act Person Receipt Good : Type*}
    (e : HorrorEpisode Act Person Receipt Good)
    {l : DDF.Rivals.AugustinianReformedECT.Life}
    (life : Embodiment l) (ect : ECT l)
    (bridge : ∀ t, (e.path t).JoyfulEncounter → l.restored t) :
    ¬ e.InternalDefeat := by
  intro defeat
  have hRest : l.restored e.reviewAt := bridge e.reviewAt defeat.2.2.1
  exact Bool.noConfusion ((life.released e.reviewAt hRest).symm.trans (ect e.reviewAt).2.2)

/-- **Conditionalist Structural Price on Lost Victims (Exact Redress Deadline):**
For any decisively refusing sufferer under `conditional`, if joyful encounter requires
`Alive`, then `e.InternalDefeat` enforces the strict deadline
`e.reviewAt < (f e.sufferer).desert + 2`. -/
theorem conditional_prices_defeat_deadline {Act P Receipt Good : Type*}
    (f : Facts P) (w : History P)
    (e : HorrorEpisode Act P Receipt Good)
    (hr : (w e.sufferer).decisive = .refuse)
    (bridge : ∀ t, (e.path t).JoyfulEncounter → Alive (stage f conditional w e.sufferer t))
    (defeat : e.InternalDefeat) :
    e.reviewAt < (f e.sufferer).desert + 2 := by
  have hAlive : Alive (stage f conditional w e.sufferer e.reviewAt) :=
    bridge e.reviewAt defeat.2.2.1
  have hSust : Sustained f conditionalGrant w e.sufferer e.reviewAt :=
    (conditional_gift_iff_alive f w e.sufferer e.reviewAt).2 hAlive
  simpa [Sustained, cutoff, conditionalGrant, hr] using hSust

/-- **Tightness of the Conditionalist Defeat Deadline:**
At `e.reviewAt = 3` (the `delayedEpisode false true 1` witness), a refusing sufferer with
`desert = 2` (`cutoff = 4`) satisfies `e.InternalDefeat` together with the `Alive` bridge,
whereas a refusing sufferer with `desert = 1` (`cutoff = 3`) violates the deadline and
cannot satisfy `e.InternalDefeat` under the bridge. -/
theorem conditional_defeat_deadline_sharp :
    let e := delayedEpisode false true 1
    let f2 : Facts Unit := fun _ => ⟨2, fun _ => 0⟩
    let f1 : Facts Unit := fun _ => ⟨1, fun _ => 0⟩
    let wRef : History Unit := fun _ => ⟨.refuse, .refuse⟩
    (e.reviewAt = 3 ∧
      e.InternalDefeat ∧
      e.reviewAt < (f2 e.sufferer).desert + 2 ∧
      Alive (stage f2 conditional wRef e.sufferer e.reviewAt)) ∧
    (¬ e.reviewAt < (f1 e.sufferer).desert + 2 ∧
      ¬ Alive (stage f1 conditional wRef e.sufferer e.reviewAt)) := by
  intro e f2 f1 wRef
  have hDefeat : e.InternalDefeat := (delayed_internal_iff false true 1).mpr ⟨le_rfl, rfl⟩
  have hAlive2 : Alive (stage f2 conditional wRef () 3) := by
    rw [← conditional_gift_iff_alive]
    left
    change 3 < 2 + 2
    omega
  have hDead1 : ¬ Alive (stage f1 conditional wRef () 3) := by
    rw [← conditional_gift_iff_alive]
    simp [Sustained, cutoff, conditionalGrant, f1, wRef]
  exact ⟨⟨rfl, hDefeat, by decide, hAlive2⟩, ⟨by decide, hDead1⟩⟩

/-- **Aggregate Utility Surplus Never Entails Internal Victim Defeat:**
Re-asserts the bystander-surplus separation coupled with an inhabited universalist
reconciliation path: even alongside `FreelyReconciled (pilgrimage 1 0) byConsent`,
arbitrarily large `populationBalance > surplus`, `JoyfulEncounter`, and nonempty
`personalGoods`, `e.InternalDefeat` can still fail. -/
theorem aggregate_surplus_without_internal_defeat (surplus : ℝ) :
    FreelyReconciled (pilgrimage 1 0) byConsent ∧
      ∃ e : HorrorEpisode Bool Bool Unit Unit,
        DDF.Reality.GoodPrivationAndSuffering.HorrificInjury e.course e.sufferer e.threshold ∧
        surplus < DDF.Reality.GoodPrivationAndSuffering.populationBalance e.course Finset.univ ∧
        (e.path e.reviewAt).JoyfulEncounter ∧
        e.personalGoods.Nonempty ∧
        ¬ e.InternalDefeat :=
  ⟨universal_without_uniform_deadline.1 0,
    DDF.Hinges.EvidentialHorrorAndHiddennessHinge.aggregate_surplus_without_internal_defeat surplus⟩

/-- **Universalism Leaves Internal Horror Defeat Open (`LeavesOpen`):**
Universal reconciliation neither obstructs nor entails internal horror defeat:
1. It coexists with a full resolved, validly endorsed internal defeat witness.
2. It equally coexists with arbitrarily large aggregate welfare surplus where the actual
   sufferer lacks `InternalDefeat`. -/
theorem universalism_leaves_internal_defeat_open (surplus : ℝ) :
    (FreelyReconciled (pilgrimage 1 0) byConsent ∧
      ∃ (e : HorrorEpisode Bool Unit Unit Unit)
        (appraisal : Unit → ℕ → Bool → Unit → HorrorEpisode.InjuryAppraisal),
        e.InternalDefeat ∧ ValidlyEndorsedDefeat e appraisal freeLamentTerms) ∧
    (FreelyReconciled (pilgrimage 1 0) byConsent ∧
      ∃ e : HorrorEpisode Bool Bool Unit Unit,
        DDF.Reality.GoodPrivationAndSuffering.HorrificInjury e.course e.sufferer e.threshold ∧
        surplus < DDF.Reality.GoodPrivationAndSuffering.populationBalance e.course Finset.univ ∧
        (e.path e.reviewAt).JoyfulEncounter ∧
        e.personalGoods.Nonempty ∧
        ¬ e.InternalDefeat) := by
  have hUniv : FreelyReconciled (pilgrimage 1 0) byConsent := universal_without_uniform_deadline.1 0
  let e := delayedEpisode false true 1
  let testimony := fun (_ : Unit) (t : ℕ) (act : Bool) (_ : Unit) =>
    if t = e.reviewAt ∧ act = e.act then HorrorEpisode.InjuryAppraisal.endorses else .silent
  have hVal : ValidlyEndorsedDefeat e testimony freeLamentTerms :=
    noncoerced_validly_endorsed_defeat_realizable.1
  exact ⟨⟨hUniv, e, testimony, hVal.1.1, hVal⟩, aggregate_surplus_without_internal_defeat surplus⟩

/-- **Lucidity-Extended Conditionalist Terminal Standard:**
Closes the modeling gap in `ConditionalImmortalitySteelman.TerminalStandard` by adding an
explicit boolean coordinate recording whether the bearer's decisive reply was lucid
(untrapped) rather than issued from inside a stalled trap. -/
abbrev LucidTerminalStandard (P : Type*) :=
  DDF.Rivals.ConditionalImmortalitySteelman.Account P → Reply → Bool → TerminalJudgment

/-- Lifts any legacy lucidity-blind `TerminalStandard` into `LucidTerminalStandard` by
ignoring the lucidity coordinate. -/
def liftBlindStandard {P : Type*} (s : TerminalStandard P) : LucidTerminalStandard P :=
  fun a r _ => s a r

/-- A lucidity-gated terminal standard requiring decisive refusal, positive recorded
desert, and lucid (untrapped) agency at the decisive choice. -/
def lucidCulpableRefusal {P : Type*} : LucidTerminalStandard P :=
  fun a r lucid => if r = .refuse ∧ 0 < a.desert ∧ lucid = true then .destruction else .spare

/-- Evaluates whether every actual cessation in `w` is warranted under `standard` given the
per-bearer lucidity record `lucid : P → Bool`. -/
def LucidTerminalPenaltyWarranted {P : Type*} (f : Facts P) (k : Rule) (w : History P)
    (lucid : P → Bool) (standard : LucidTerminalStandard P) : Prop :=
  ∀ p t, CeasesAfter f k w p t → standard (f p) (w p).decisive (lucid p) = .destruction

theorem lucid_terminal_penalty_warranted_iff {P : Type*} (f : Facts P) (w : History P)
    (lucid : P → Bool) (standard : LucidTerminalStandard P) :
    LucidTerminalPenaltyWarranted f conditional w lucid standard ↔
      ∀ p, (w p).decisive = .refuse → standard (f p) .refuse (lucid p) = .destruction := by
  constructor
  · intro hWarr p hr
    have h := hWarr p _ ((first_cessation_iff f w p ((f p).desert + 1)).2 ⟨rfl, hr⟩)
    rwa [hr] at h
  · intro hWarr p t hCease
    have hr := ((first_cessation_iff f w p t).1 hCease).2
    rw [hr]
    exact hWarr p hr

/-- **Trapped Refusal Separates Lucidity-Aware From Lucidity-Blind Terminal Standards:**
On `twoCases` and `divided` (where the refusing bearer `true` has `desert = 3 > 0`),
comparing a non-lucid stalled refuser (`stalledLucid := fun _ => false`, matching
`stalled (fun _ => .withhold)` which is never `Lucid`) against a respite-cleared refuser
(`clearedLucid := fun _ => true`, matching `respited k (fun _ => .withhold)` which is
`Lucid` from `k` onward):
1. Every lifted legacy `TerminalStandard` is completely invariant across `stalledLucid`
   and `clearedLucid`.
2. Both legacy standards `refusalSuffices` and `culpableRefusal` warrant terminal
   destruction even for a trapped non-lucid refuser.
3. `lucidCulpableRefusal` forbids terminal destruction under `stalledLucid` yet warrants
   it under `clearedLucid`, tying terminal warrant directly to post-respite lucidity. -/
theorem trapped_refusal_separates_lucid_from_blind_terminal_standards (k : ℕ) :
    let stalledLucid : Bool → Bool := fun _ => false
    let clearedLucid : Bool → Bool := fun _ => true
    (∀ t, ¬ DDF.Rivals.UniversalReconciliationSteelman.Lucid
      (stalled (fun _ => .withhold)) t) ∧
    (∀ t ≥ k, DDF.Rivals.UniversalReconciliationSteelman.Lucid
      (respited k (fun _ => .withhold)) t) ∧
    (∀ s : TerminalStandard Bool,
      LucidTerminalPenaltyWarranted twoCases conditional divided stalledLucid (liftBlindStandard s) ↔
        LucidTerminalPenaltyWarranted twoCases conditional divided clearedLucid (liftBlindStandard s)) ∧
    LucidTerminalPenaltyWarranted twoCases conditional divided stalledLucid
      (liftBlindStandard refusalSuffices) ∧
    LucidTerminalPenaltyWarranted twoCases conditional divided stalledLucid
      (liftBlindStandard culpableRefusal) ∧
    ¬ LucidTerminalPenaltyWarranted twoCases conditional divided stalledLucid
      lucidCulpableRefusal ∧
    LucidTerminalPenaltyWarranted twoCases conditional divided clearedLucid
      lucidCulpableRefusal := by
  intro stalledLucid clearedLucid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hL
    exact Nat.one_ne_zero hL.1
  · exact (respite_restores_authorship k (fun _ => .withhold)).2.1.2.2.2.2.1
  · intro s
    simp [LucidTerminalPenaltyWarranted, liftBlindStandard]
  · rw [lucid_terminal_penalty_warranted_iff]
    intro p hr
    cases p <;> simp [divided, liftBlindStandard, refusalSuffices] at hr ⊢
  · rw [lucid_terminal_penalty_warranted_iff]
    intro p hr
    cases p <;> simp [divided, liftBlindStandard, culpableRefusal, twoCases] at hr ⊢
  · rw [lucid_terminal_penalty_warranted_iff]
    intro hAll
    have hBad := hAll true rfl
    simp [lucidCulpableRefusal, stalledLucid, twoCases] at hBad
  · rw [lucid_terminal_penalty_warranted_iff]
    intro p hr
    cases p <;> simp [divided, lucidCulpableRefusal, clearedLucid, twoCases] at hr ⊢

end LostVictimHorrorPricesAndLucidTerminalStandard

/-! ## 5. Typed Constraint-Transfer Catalog and Master Theorem -/

private def w6RespTransfer (id : String) (source target : CanonicalNode)
    (law result : Lean.Name) (kind : TransferKind) (excluded : List String)
    (effect alternatives regime : String) : ConstraintTransfer where
  bridgeId := "XFER.W6RESP." ++ id
  sourceNode := source
  targetNode := target
  sourceLawName := law.toString
  targetConsequenceName := result.toString
  kind := kind
  eliminates := excluded
  pricesOrShapes := effect
  leavesOpen := alternatives
  regime := regime

/-- Six theorem-bound constraint transfers prefixed `"XFER.W6RESP."` covering all four
`TransferKind` constructors across the non-coercive respite corridor, minimum finite
respite duration, finite-gravity trap ECT ceiling, lament-gated horror defeat,
conditionalist defeat deadline with lucidity-aware terminal standards, and universalist
internal-defeat openness. -/
def wave6RespiteLamentTransfers : List ConstraintTransfer :=
  [ w6RespTransfer "CORRIDOR" .r5_developmentalEndpoint .r9_ultimateTelos
      ``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.self_sealing_corrupt_basin_invariant_under_bounded_signals
      ``restorative_judgment_requires_gate_class_encounter .forbids
      ["Liberating a trapped will by signal-only updates, requiring consent prior to capacity, or conditioning respite on assent."]
      "Exogenous unconditional gate-class respite restores lucid authorship and discharges restorative purification while keeping the creature's answer stream uncoerced."
      "Free post-respite acceptance, delay, or refusal on the cleared volitional hinge."
      "Self-sealing formation basins, executive reserve budgets, consent duress law, and rational will models."
  , w6RespTransfer "DURATION" .r4_regulatoryTarget .r7_consciousWelfare
      ``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.healthy_basin_invariant_after_intervention_withdrawal
      ``formation_finite_respite_then_withdrawal_sustains_health .prices
      ["Sustaining post-withdrawal openness after stopping gate respite even one step before ceil((theta - x0) / lift)."]
      "The exact finite duration ceil((theta - x0) / lift) sharply separates post-withdrawal convergence to full openness from geometric collapse back into the trap."
      "Faster lift schedules and multi-coordinate recovery rates across the full formation pipeline."
      "Discrete-step bistable openness basins with exogenous gate lift and autonomous withdrawal dynamics."
  , w6RespTransfer "FINITEGRAV" .r4_regulatoryTarget .r8_moralObligation
      ``DDF.Rivals.AugustinianReformedECT.ect_requires_infinite_gravity_or_persistent_rebellion
      ``ect_on_finite_gravity_requires_exogenous_exit .forbids
      ["Finite-gravity eternal conscious punishment for a never-released trapped non-culpable agent under NoOvercollection."]
      "Without an exogenous exit, trapped non-culpable epochs accrue zero renewed desert and cap lifetime punitive collection at the opening charge, forcing any ECT account onto infinite original gravity."
      "Finite-term punishment bounded by opening desert or exogenous exit enabling post-trap agency."
      "Self-reinforcing traps coupled to NoOvercollection punitive accounting."
  , w6RespTransfer "LAMENT" .r7_consciousWelfare .r8_moralObligation
      ``DDF.Foundations.AgencyChoiceAndIncentives.Agreement.not_free_of_reprisal
      ``punished_lament_voids_endorsed_defeat .shapes
      ["Certifying coerced or reprisal-gated endorsement testimony as valid horror defeat."]
      "Gating Adams endorsement by Agreement.Free with lament as an offered exit voids defeat whenever lament carries reprisals while admitting non-coerced valid endorsement."
      "Unpunished lament, silence, or free post-redress endorsement by the sufferer."
      "Bearer-indexed horror episodes paired with free-agreement appraisal terms."
  , w6RespTransfer "DEADLINE" .r8_moralObligation .r9_ultimateTelos
      ``DDF.Rivals.ConditionalImmortalitySteelman.conditional_gift_iff_alive
      ``conditional_prices_defeat_deadline .prices
      ["Post-cutoff internal horror defeat for a ceasing conditionalist refuser, post-sentence internal defeat under ECT with the restoration bridge, or lucidity-blind destruction of a trapped refuser."]
      "ECT forbids internal defeat of any sufferer under it given the restoration bridge, Conditionalism imposes the tight deadline reviewAt < desert + 2, and LucidTerminalStandard gates destruction by lucidity."
      "Pre-cutoff conditionalist repair, rejecting universal internal defeat, or post-respite lucid refusal."
      "Lost-victim horror episodes evaluated across ECT and conditional immortality models."
  , w6RespTransfer "UNIVERSALOPEN" .r7_consciousWelfare .r9_ultimateTelos
      ``DDF.Hinges.EvidentialHorrorAndHiddennessHinge.aggregate_surplus_without_internal_defeat
      ``universalism_leaves_internal_defeat_open .leavesOpen
      ["Inferring internal victim horror defeat from universal reconciliation or arbitrarily large aggregate welfare surplus alone."]
      "Universal reconciliation leaves internal defeat and sufferer endorsement structurally open, admitting both validly endorsed defeat and arbitrarily large bystander surplus without internal defeat."
      "Concrete personal goods answering each wound and free sufferer endorsement."
      "Universalist pilgrimage histories paired with bearer-indexed horror episodes."
  ]

theorem wave6RespiteLamentTransfers_verified :
    (wave6RespiteLamentTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave6RespiteLamentTransfers.length = 6 ∧
    (∀ t ∈ wave6RespiteLamentTransfers, ∃ suffix : String, t.bridgeId = "XFER.W6RESP." ++ suffix) ∧
    ∀ k : TransferKind, (wave6RespiteLamentTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro t ht
    simp only [wave6RespiteLamentTransfers, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro k
    cases k <;> decide

/-- Master theorem uniting the non-coercive exogenous respite corridor, gate-class
purification necessity, exact minimum finite respite duration and eight-coordinate
withdrawal persistence, finite-gravity ECT trap bounds, lament-gated validly endorsed
horror defeat with gap and realizability witnesses, lost-victim eschatological horror
prices, lucidity-aware conditionalist terminal standards, and verified transfers. -/
theorem wave6_respite_lament_and_horror_corridor_master :
    (type_of% respite_restores_authorship) ∧
    (type_of% @signal_only_cannot_unlock.{0, 0}) ∧
    (type_of% @respite_must_be_unconditional.{0, 0, 0}) ∧
    (type_of% @restorative_judgment_requires_gate_class_encounter.{0}) ∧
    (type_of% minimum_finite_respite_duration_iff) ∧
    (type_of% @formation_finite_respite_then_withdrawal_sustains_health.{0}) ∧
    (type_of% @ect_on_finite_gravity_requires_exogenous_exit.{0}) ∧
    (type_of% @trapped_collection_capped_by_opening.{0}) ∧
    (type_of% @finite_gravity_trapped_ect_dichotomy.{0}) ∧
    (type_of% @punished_lament_voids_endorsed_defeat.{0, 0, 0, 0, 0}) ∧
    (type_of% @validly_endorsed_defeat_after_reprisal_iff.{0, 0, 0, 0, 0}) ∧
    (type_of% raw_endorsed_defeat_admits_punished_lament_and_duress) ∧
    (type_of% noncoerced_validly_endorsed_defeat_realizable) ∧
    (type_of% @ect_forbids_internal_defeat_of_the_lost.{0, 0, 0, 0}) ∧
    (type_of% @conditional_prices_defeat_deadline.{0, 0, 0, 0}) ∧
    (type_of% conditional_defeat_deadline_sharp) ∧
    (type_of% aggregate_surplus_without_internal_defeat) ∧
    (type_of% universalism_leaves_internal_defeat_open) ∧
    (type_of% trapped_refusal_separates_lucid_from_blind_terminal_standards) ∧
    (type_of% wave6RespiteLamentTransfers_verified) :=
  ⟨respite_restores_authorship,
   @signal_only_cannot_unlock.{0, 0},
   @respite_must_be_unconditional.{0, 0, 0},
   @restorative_judgment_requires_gate_class_encounter.{0},
   minimum_finite_respite_duration_iff,
   @formation_finite_respite_then_withdrawal_sustains_health.{0},
   @ect_on_finite_gravity_requires_exogenous_exit.{0},
   @trapped_collection_capped_by_opening.{0},
   @finite_gravity_trapped_ect_dichotomy.{0},
   @punished_lament_voids_endorsed_defeat.{0, 0, 0, 0, 0},
   @validly_endorsed_defeat_after_reprisal_iff.{0, 0, 0, 0, 0},
   raw_endorsed_defeat_admits_punished_lament_and_duress,
   noncoerced_validly_endorsed_defeat_realizable,
   @ect_forbids_internal_defeat_of_the_lost.{0, 0, 0, 0},
   @conditional_prices_defeat_deadline.{0, 0, 0, 0},
   conditional_defeat_deadline_sharp,
   aggregate_surplus_without_internal_defeat,
   universalism_leaves_internal_defeat_open,
   trapped_refusal_separates_lucid_from_blind_terminal_standards,
   wave6RespiteLamentTransfers_verified⟩

end

end DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checkedMaster := false
  for (name, info) in (← getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      if name == ``DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor.wave6_respite_lament_and_horror_corridor_master then
        checkedMaster := true
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
  unless checkedMaster do
    throwError "The master theorem was missing from the dependency check"
