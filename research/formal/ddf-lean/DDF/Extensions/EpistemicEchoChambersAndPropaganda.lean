import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Network access, filtered odds, and false consensus

A directed incidence network specifies which sources each listener can observe.
First we ask whether these observations identify a proposition and compute the
posterior of a listener who knows a deterministic reporting mechanism.
Selection probabilities determine how sampling among publications changes a
Bayes factor. We then track a listener who multiplies the likelihood ratios
they ascribe to incoming reports. The two calculations can disagree when a
broadcaster endorses the same proposition in both worlds.

Limits below are pathwise. A round counts each visible source once. A repeated
endorsement in a later round receives fresh weight under the listener's model.
-/

namespace DDF.Extensions.EpistemicEchoChambersAndPropaganda

open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Reality.TruthEncounterAndEpistemicLight (ObjectiveTruth truth_recoverable_iff_constant_on_fibers)
open Filter
open scoped Topology

noncomputable section

variable {World Source Message Agent : Type*}

/-- Incoming edges at each listener. A source may be visible to several listeners. -/
abbrev Network (Agent Source : Type*) := Agent → Finset Source

/-- A transcript retains source identity at every visible edge. -/
def transcript (seen : Finset Source) (send : World → Source → Message) (w : World) :
    {s // s ∈ seen} → Message := fun s => send w s.val

/-- A single decision rule on the visible reports gets the truth right in every world. -/
def Identifies (seen : Finset Source) (send : World → Source → Message) (target : Set World) :=
  ∃ decoded : Set ({s // s ∈ seen} → Message), target = transcript seen send ⁻¹' decoded

/-- Each pair of worlds on opposite sides must disagree at some incoming source.
The separating source can depend on the pair. -/
theorem identifies_iff_separates (seen : Finset Source) (send : World → Source → Message)
    (target : Set World) :
    Identifies seen send target ↔
      ∀ x ∈ target, ∀ y ∉ target, ∃ s ∈ seen, send x s ≠ send y s := by
  classical
  rw [Identifies, truth_recoverable_iff_constant_on_fibers]
  constructor
  · intro fibers x hx y hy
    by_contra! same
    exact hy ((fibers x y (funext fun s => same s s.property)).mp hx)
  · intro separates x y same
    have transfer (u v : World) (h : transcript seen send u = transcript seen send v)
        (hu : u ∈ target) : v ∈ target := by
      by_contra hv
      obtain ⟨s, hs, different⟩ := separates u hu v hv
      exact different (congrFun h ⟨s, hs⟩)
    exact ⟨transfer x y same, transfer y x same.symm⟩

/-- A coalition may assemble the separating reports across different listeners. -/
theorem coalition_identifies_iff [DecidableEq Source] (net : Network Agent Source)
    (group : Finset Agent) (send : World → Source → Message) (target : Set World) :
    Identifies (group.biUnion net) send target ↔
      ∀ x ∈ target, ∀ y ∉ target,
        ∃ i ∈ group, ∃ s ∈ net i, send x s ≠ send y s := by
  rw [identifies_iff_separates]
  constructor
  · intro h x hx y hy
    obtain ⟨s, hs, ne⟩ := h x hx y hy
    obtain ⟨i, hi, his⟩ := Finset.mem_biUnion.mp hs
    exact ⟨i, hi, s, his, ne⟩
  · intro h x hx y hy
    obtain ⟨i, hi, s, hs, ne⟩ := h x hx y hy
    exact ⟨s, Finset.mem_biUnion.mpr ⟨i, hi, hs⟩, ne⟩

/-- Two listeners can jointly decide whether two bits agree even though each
listener's transcript alone is compatible with both truth values. -/
theorem pooling_can_create_identification :
    let net : Network Bool Bool := fun i => {i}
    let send := fun (w : Bool × Bool) (s : Bool) => if s then w.1 else w.2
    let target : Set (Bool × Bool) := {w | w.1 = w.2}
    (∀ i, ¬ Identifies (net i) send target) ∧
      Identifies (Finset.univ.biUnion net) send target := by
  dsimp only
  simp_rw [identifies_iff_separates]
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ, true_and]
  decide

/-- Odds expressed as the probability of the affirmative hypothesis. -/
def confidence (o : ℝ) : ℝ := o / (1 + o)

theorem confidence_interior {o : ℝ} (ho : 0 < o) :
    0 < confidence o ∧ confidence o < 1 := by
  exact ⟨div_pos ho (by linarith), (div_lt_one (by linarith : 0 < 1 + o)).2 (by linarith)⟩

/-- Unnormalized joint masses for two worlds with prior weights `p : 1`.
Each likelihood is the indicator that the world's transcript matches the observation. -/
def informedConfidence {View : Type*} [DecidableEq View] (p : ℝ) (view : Bool → View)
    (actual : Bool) : ℝ :=
  let yes := if view true = view actual then p else 0
  let no := if view false = view actual then (1 : ℝ) else 0
  yes / (yes + no)

/-- For an interior prior, the posterior either retains the prior probability or
assigns probability one to the world singled out by the transcript. -/
theorem informedConfidence_eq {View : Type*} [DecidableEq View] {p : ℝ} (hp : 0 < p)
    (view : Bool → View) (w : Bool) :
    informedConfidence p view w =
      if view true = view false then confidence p else if w then 1 else 0 := by
  by_cases same : view true = view false
  · cases w <;> simp [informedConfidence, same, confidence, add_comm]
  · cases w <;> simp [informedConfidence, same, Ne.symm same, hp.ne']

/-! ## Learning from a report sampled among publications -/

/-- Publication probabilities conditional on an affirmative or negative raw report. -/
structure PublicationRule where
  keepYes : unitInterval
  keepNo : unitInterval

/-- Total probability of publication when the raw affirmative probability is `q`. -/
def PublicationRule.rate (r : PublicationRule) (q : unitInterval) : ℝ :=
  q.val * r.keepYes.val + (1 - q.val) * r.keepNo.val

/-- Conditional affirmative likelihood given that a publication was sampled.
The update criterion below requires positive publication probabilities. -/
def PublicationRule.yesGivenPublication (r : PublicationRule) (q : unitInterval) : ℝ :=
  q.val * r.keepYes.val / r.rate q

/-- Conditioning on publication changes the evidence comparison to a cross product
of the four retained masses. The two hypotheses can have different selection rules. -/
theorem selective_endorsement_favors_iff (p : PositiveOdds) (h k : unitInterval)
    (left right : PublicationRule) (hl : 0 < left.rate h) (hr : 0 < right.rate k)
    (rival : 0 < k.val * right.keepYes.val) :
    p.val < PosteriorOdds p.val [left.yesGivenPublication h / right.yesGivenPublication k] ↔
      k.val * right.keepYes.val * ((1 - h.val) * left.keepNo.val) <
      h.val * left.keepYes.val * ((1 - k.val) * right.keepNo.val) := by
  have step := posteriorOdds_lt_append_singleton_iff (xs := [])
    (b := left.yesGivenPublication h / right.yesGivenPublication k) p.property (by simp)
  rw [List.nil_append, show PosteriorOdds p.val [] = p.val by simp [PosteriorOdds]] at step
  have observed : 0 < right.yesGivenPublication k := div_pos rival hr
  rw [step, one_lt_div observed, PublicationRule.yesGivenPublication,
    PublicationRule.yesGivenPublication, div_lt_div_iff₀ hr hl]
  unfold PublicationRule.rate
  constructor <;> intro inequality <;> linarith only [inequality]

/-- A common filter preserves the direction of diagnostic affirmative evidence
exactly while it retains some negative reports. -/
theorem common_filter_preserves_direction_iff (p : PositiveOdds) (h k : unitInterval)
    (r : PublicationRule) (hh : 0 < h.val) (hk : 0 < k.val) (hy : 0 < r.keepYes.val) :
    p.val < PosteriorOdds p.val [r.yesGivenPublication h / r.yesGivenPublication k] ↔
      k.val < h.val ∧ 0 < r.keepNo.val := by
  have supported (q : unitInterval) (hq : 0 < q.val) : 0 < r.rate q :=
    add_pos_of_pos_of_nonneg (mul_pos hq hy) (mul_nonneg (sub_nonneg.mpr q.property.2) r.keepNo.property.1)
  rw [selective_endorsement_favors_iff p h k r r (supported h hh) (supported k hk) (mul_pos hk hy),
    ← sub_pos]
  have difference :
      h.val * r.keepYes.val * ((1 - k.val) * r.keepNo.val) -
      k.val * r.keepYes.val * ((1 - h.val) * r.keepNo.val) =
      r.keepYes.val * ((h.val - k.val) * r.keepNo.val) := by ring
  rw [difference, mul_pos_iff_of_pos_left hy, mul_pos_iff, sub_pos]
  exact or_iff_left (fun pair => (not_lt_of_ge r.keepNo.property.1) pair.2)

/-- A state-dependent filter reverses the update with strictly interior raw
probabilities and strictly interior publication probabilities in every cell. -/
theorem selective_publication_can_reverse :
    let h : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    let k : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let left : PublicationRule :=
      ⟨⟨1 / 32, by constructor <;> norm_num⟩, ⟨1 / 2, by constructor <;> norm_num⟩⟩
    let right : PublicationRule :=
      ⟨⟨1 / 2, by constructor <;> norm_num⟩, ⟨1 / 2, by constructor <;> norm_num⟩⟩
    PosteriorOdds 1 [h.val / k.val] = 3 ∧
      PosteriorOdds 1 [left.yesGivenPublication h / right.yesGivenPublication k] = 12 / 19 := by
  norm_num [PosteriorOdds, PublicationRule.yesGivenPublication, PublicationRule.rate]

/-! ## Updating on a directed network -/

/-- Net evidence at round `t` is a finite register of ascribed likelihood ratios.
The weights can depend on the previous history through the time index. -/
def networkOdds (p : ℝ) (edges : ℕ → Network Agent Source)
    (weight : ℕ → Source → PositiveOdds) (i : Agent) : ℕ → ℝ
  | 0 => p
  | n + 1 => oddsOn (networkOdds p edges weight i n) (edges n i) (fun s => (weight n s).val)

theorem networkOdds_pos {p : ℝ} (hp : 0 < p) (edges : ℕ → Network Agent Source)
    (weight : ℕ → Source → PositiveOdds) (i : Agent) (n : ℕ) :
    0 < networkOdds p edges weight i n := by
  induction n with
  | zero => exact hp
  | succ n ih => exact mul_pos ih (Finset.prod_pos fun s _ => (weight n s).property)

/-- Each visible edge contributes its log likelihood ratio exactly once per round. -/
theorem log_networkOdds {p : ℝ} (hp : 0 < p) (edges : ℕ → Network Agent Source)
    (weight : ℕ → Source → PositiveOdds) (i : Agent) (n : ℕ) :
    Real.log (networkOdds p edges weight i n) = Real.log p +
      ∑ t ∈ Finset.range n, ∑ s ∈ edges t i, LLR (weight t s) := by
  induction n with
  | zero => simp [networkOdds]
  | succ n ih =>
    rw [networkOdds, oddsOn, Real.log_mul (networkOdds_pos hp edges weight i n).ne'
      (Finset.prod_pos fun s _ => (weight n s).property).ne', Real.log_prod
      (fun s _ => (weight n s).property.ne'), ih, Finset.sum_range_succ, add_assoc]
    rfl

/-- Chronological list of observed events, using one enumeration of each round. -/
def visibleHistory (edges : ℕ → Network Agent Source) (i : Agent) : ℕ → List (ℕ × Source)
  | 0 => []
  | n + 1 => visibleHistory edges i n ++ (edges n i).toList.map (fun s => (n, s))

theorem networkOdds_eq_posteriorOdds (p : ℝ) (edges : ℕ → Network Agent Source)
    (weight : ℕ → Source → PositiveOdds) (i : Agent) (n : ℕ) :
    networkOdds p edges weight i n =
      PosteriorOdds p ((visibleHistory edges i n).map fun e => (weight e.1 e.2).val) := by
  classical
  induction n with
  | zero => simp [networkOdds, visibleHistory, PosteriorOdds]
  | succ n ih =>
    rw [visibleHistory, List.map_append, posteriorOdds_append, ← ih, networkOdds]
    simpa only [List.map_map, Function.comp_def] using
      (oddsOn_eq_posteriorOdds _ (fun s => (weight n s).val)
        (edges n i).nodup_toList (edges n i).toList_toFinset)

open MeasureTheory ProbabilityTheory in
/-- If the assigned factors are the prefix-conditional Bayes factors of the
actual visible events under one joint law, network odds are conditional odds.
Dependence among sources is allowed. -/
theorem networkOdds_eq_conditional_odds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {H K : Set Ω} (edges : ℕ → Network Agent Source)
    (weight : ℕ → Source → PositiveOdds) (event : ℕ × Source → Set Ω) (i : Agent) (n : ℕ)
    (support : SupportedHistory μ H K ((visibleHistory edges i n).map event))
    (calibrated : (visibleHistory edges i n).map (fun e => (weight e.1 e.2).val) =
      (sequentialBayesFactors μ _ support).map Subtype.val) :
    networkOdds ((μ H).toReal / (μ K).toReal) edges weight i n =
      (μ[H | jointEvidence ((visibleHistory edges i n).map event)]).toReal /
      (μ[K | jointEvidence ((visibleHistory edges i n).map event)]).toReal := by
  rw [networkOdds_eq_posteriorOdds, calibrated, sequentialBayesFactors_eq_conditional_odds]

open MeasureTheory ProbabilityTheory in
/-- A single observation doubles the odds in an explicit six-outcome experiment.
All its reposts together still have odds two. A listener treating each copy as
fresh evidence instead assigns odds two to the power of the number of copies. -/
theorem reposts_of_one_event :
    let H : Finset (Fin 6) := {0, 1, 2}
    let K : Finset (Fin 6) := {3, 4, 5}
    let E : Finset (Fin 6) := {0, 1, 3}
    let μ : Measure (Fin 6) := Measure.count
    let listener := networkOdds 1 (fun _ (_ : Unit) => {()})
      (fun _ (_ : Unit) => ⟨2, by norm_num⟩) ()
    (μ H).toReal / (μ K).toReal = 1 ∧
      (∀ n, let seen := jointEvidence (List.replicate (n + 1) (E : Set (Fin 6)))
            (μ[H | seen]).toReal / (μ[K | seen]).toReal = 2) ∧
      ∀ n, listener n = 2 ^ n := by
  intro H K E μ listener
  have cardH : H.card = 3 := by decide
  have cardK : K.card = 3 := by decide
  have cardE : E.card = 3 := by decide
  have cardEH : (E ∩ H).card = 2 := by decide
  have cardEK : (E ∩ K).card = 1 := by decide
  refine ⟨by norm_num [μ, Measure.count_apply_finset, cardH, cardK], ?_, ?_⟩
  · intro n
    have seen : jointEvidence (List.replicate (n + 1) (E : Set (Fin 6))) = ↑E := by
      induction n with
      | zero => simp [jointEvidence]
      | succ n ih =>
        rw [List.replicate_succ]
        change (E : Set (Fin 6)) ∩ jointEvidence (List.replicate (n + 1) ↑E) = ↑E
        rw [ih, Set.inter_self]
    dsimp only
    rw [seen, cond_apply' H.measurableSet, cond_apply' K.measurableSet,
      ← Finset.coe_inter, ← Finset.coe_inter]
    simp only [μ, Measure.count_apply_finset, cardE, cardEH, cardEK]
    norm_num
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change listener n * (∏ _s ∈ ({()} : Finset Unit), (2 : ℝ)) = _
      simp [ih, pow_succ]

/-- For positive odds, probability tends to zero precisely as log odds tend to
negative infinity. This also handles oscillatory sequences. -/
theorem confidence_tendsto_zero_iff {o : ℕ → ℝ} (ho : ∀ n, 0 < o n) :
    Tendsto (fun n => confidence (o n)) atTop (𝓝 0) ↔
      Tendsto (fun n => Real.log (o n)) atTop atBot := by
  constructor
  · intro h
    have gap := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
    have odds := h.div gap (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have recover (n) : confidence (o n) / (1 - confidence (o n)) = o n := by
      unfold confidence
      field_simp [show 1 + o n ≠ 0 by linarith [ho n]]
      ring_nf
    have hz : Tendsto o atTop (𝓝 0) := by simpa only [Pi.div_def, recover, zero_div] using odds
    exact Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall ho⟩)
  · intro h
    have hz : Tendsto o atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.exp_log (ho _)] using Real.tendsto_exp_atBot.comp h
    simpa [Pi.div_def, confidence] using hz.div (hz.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- The corresponding upper endpoint criterion follows by exchanging the two hypotheses. -/
theorem confidence_tendsto_one_iff {o : ℕ → ℝ} (ho : ∀ n, 0 < o n) :
    Tendsto (fun n => confidence (o n)) atTop (𝓝 1) ↔
      Tendsto (fun n => Real.log (o n)) atTop atTop := by
  have complement (n) : confidence (o n)⁻¹ = 1 - confidence (o n) := by
    unfold confidence
    rw [div_eq_iff (add_pos zero_lt_one (inv_pos.mpr (ho n))).ne']
    field_simp [(ho n).ne', show 1 + o n ≠ 0 by linarith [ho n]]
    ring_nf
  have swap := confidence_tendsto_zero_iff (o := fun n => (o n)⁻¹) (fun n => inv_pos.mpr (ho n))
  simp only [complement, Real.log_inv, tendsto_neg_atBot_iff] at swap
  constructor
  · intro h
    exact swap.mp (by simpa using h.const_sub 1)
  · intro h
    simpa using (swap.mpr h).const_sub 1

/-! ## A persistent endorser and a world-sensitive auditor -/

inductive Outlet where
  | broadcaster | auditor
  deriving DecidableEq

/-- The broadcaster always endorses. The auditor reports the state of the world. -/
def report (w : Bool) : Outlet → Bool
  | .broadcaster => true
  | .auditor => w

/-- The broadcaster is public. The directed edge from the auditor can vary by round and listener. -/
def outlets (auditOpen : Bool) : Finset Outlet :=
  if auditOpen then {.broadcaster, .auditor} else {.broadcaster}

/-- In this experiment, a visible audit edge is necessary and sufficient for exact decoding. -/
theorem identifies_iff_auditor (seen : Finset Outlet) :
    Identifies seen report {true} ↔ Outlet.auditor ∈ seen := by
  rw [identifies_iff_separates]
  constructor
  · intro separates
    obtain ⟨s, hs, ne⟩ := separates true rfl false (by decide)
    cases s with
    | broadcaster => exact (ne rfl).elim
    | auditor => exact hs
  · intro seenAudit x hx y hy
    obtain rfl : x = true := hx
    cases y
    · exact ⟨.auditor, seenAudit, by decide⟩
    · exact (hy rfl).elim

/-- A listener using the actual channel law ignores its constant endorsement.
One observed audit then settles the binary proposition exactly. -/
theorem informed_audience (p : PositiveOdds) (gate w : Bool) :
    informedConfidence p.val (transcript (outlets gate) report) w =
      if gate then (if w then 1 else 0) else confidence p.val := by
  rw [informedConfidence_eq p.property]
  cases gate with
  | false =>
    have same : transcript (outlets false) report true = transcript (outlets false) report false := by
      funext s
      obtain ⟨s, hs⟩ := s
      have hs' : s = .broadcaster := by simpa [outlets] using hs
      subst s
      rfl
    simp [same]
  | true =>
    have diff : transcript (outlets true) report true ≠ transcript (outlets true) report false :=
      fun h => Bool.noConfusion (congrFun h ⟨.auditor, by decide⟩)
    simp [diff]

/-- Subjective strength of an affirmative message. A negative message receives
the reciprocal factor, as in a symmetric binary test. -/
def reportWeight (broadcast audit : PositiveOdds) (w : Bool) (s : Outlet) : PositiveOdds :=
  let strength := match s with
    | .broadcaster => broadcast
    | .auditor => audit
  if report w s then strength else ⟨strength.val⁻¹, inv_pos.mpr strength.property⟩

/-- Every positive rating and its reciprocal arise together from one binary test
with strictly positive probabilities for both answers under both hypotheses. -/
theorem symmetric_rating_realizable (r : PositiveOdds) :
    ∃ yes no : Likelihood, yes.val < 1 ∧ no.val < 1 ∧
      yes.val / no.val = r.val ∧ (1 - yes.val) / (1 - no.val) = r.val⁻¹ := by
  obtain ⟨yes, no, hy, hn, total, ratio⟩ := positive_ratio_realizable r
  change yes.val / no.val = r.val at ratio
  refine ⟨yes, no, hy, hn, ratio, ?_⟩
  rw [show 1 - yes.val = no.val by linarith, show 1 - no.val = yes.val by linarith,
    ← ratio, inv_div]

/-- The resulting time series of odds at one listener. -/
def audienceOdds (p : ℝ) (broadcast audit : PositiveOdds) (gate : ℕ → Bool) (w : Bool) : ℕ → ℝ :=
  networkOdds p (fun t (_ : Unit) => outlets (gate t)) (fun _ => reportWeight broadcast audit w) ()

/-- Number of audit reports actually received before the stated horizon. -/
def auditCount (gate : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => auditCount gate n + if gate n then 1 else 0

/-- A single-round multiplier exhibits the interaction of access, state, and weight. -/
theorem audienceOdds_step (p : ℝ) (b a : PositiveOdds) (gate : ℕ → Bool) (w : Bool) (n : ℕ) :
    audienceOdds p b a gate w (n + 1) = audienceOdds p b a gate w n *
      (b.val * (if gate n then (if w then a.val else a.val⁻¹) else 1)) := by
  change audienceOdds p b a gate w n * (∏ s ∈ outlets (gate n), (reportWeight b a w s).val) = _
  congr 1
  cases gate n <;> cases w <;> simp [outlets, reportWeight, report]

/-- Exact finite odds for arbitrary, including nonperiodic, exposure schedules. -/
theorem audienceOdds_exact (p : ℝ) (b a : PositiveOdds) (gate : ℕ → Bool) (w : Bool) (n : ℕ) :
    audienceOdds p b a gate w n =
      p * b.val ^ n * (if w then a.val else a.val⁻¹) ^ auditCount gate n := by
  induction n with
  | zero => simp [audienceOdds, networkOdds, auditCount]
  | succ n ih =>
    rw [audienceOdds_step, ih, auditCount, pow_succ, pow_add]
    cases gate n <;> simp <;> ac_rfl

/-- Cumulative log evidence against the broadcaster in the false world. -/
def correctionMargin (b a : PositiveOdds) (gate : ℕ → Bool) (n : ℕ) : ℝ :=
  (auditCount gate n : ℝ) * Real.log a.val - (n : ℝ) * Real.log b.val

theorem log_false_odds (p b a : PositiveOdds) (gate : ℕ → Bool) (n : ℕ) :
    Real.log (audienceOdds p.val b a gate false n) = Real.log p.val - correctionMargin b a gate n := by
  rw [audienceOdds_exact]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Real.log_mul (mul_pos p.property (pow_pos b.property _)).ne'
    (pow_pos (inv_pos.mpr a.property) _).ne', Real.log_mul p.property.ne' (pow_pos b.property _).ne',
    Real.log_pow, Real.log_pow, Real.log_inv]
  unfold correctionMargin
  ring_nf

/-- The exact amount of corrective evidence needed to push the false proposition
below even odds, including the cost of overcoming the initial prior. -/
theorem false_confidence_below_half_iff (p b a : PositiveOdds) (gate : ℕ → Bool) (n : ℕ) :
    confidence (audienceOdds p.val b a gate false n) < 1 / 2 ↔
      Real.log p.val < correctionMargin b a gate n := by
  have hp := networkOdds_pos p.property (fun t (_ : Unit) => outlets (gate t))
    (fun _ => reportWeight b a false) () n
  change 0 < audienceOdds p.val b a gate false n at hp
  rw [confidence, div_lt_div_iff₀ (by linarith : 0 < 1 + audienceOdds p.val b a gate false n)
    (by norm_num : (0 : ℝ) < 2)]
  have compare := Real.log_lt_log_iff hp (by norm_num : (0 : ℝ) < 1)
  rw [Real.log_one, log_false_odds] at compare
  constructor
  · intro h
    have := compare.mpr (by linarith)
    linarith
  · intro h
    have := compare.mp (by linarith)
    linarith

/-- Arbitrary timings recover truth in the false world exactly when the cumulative
corrective log evidence exceeds every finite bound eventually. -/
theorem dissent_restores_truth_iff (p b a : PositiveOdds) (gate : ℕ → Bool) :
    Tendsto (fun n => confidence (audienceOdds p.val b a gate false n)) atTop (𝓝 0) ↔
      Tendsto (correctionMargin b a gate) atTop atTop := by
  rw [confidence_tendsto_zero_iff (o := audienceOdds p.val b a gate false)
    (fun n => networkOdds_pos p.property _ _ () n)]
  simp only [log_false_odds]
  constructor
  · intro h
    have neg := tendsto_atBot_add_const_left atTop (-Real.log p.val) h
    apply tendsto_neg_atBot_iff.mp
    simpa only [sub_eq_add_neg, neg_add_cancel_left] using neg
  · intro h
    exact tendsto_atBot_add_const_left atTop _ (tendsto_neg_atBot_iff.mpr h)

/-- Divergence of the same margin in the opposite direction yields false certainty. -/
theorem propaganda_prevails_iff (p b a : PositiveOdds) (gate : ℕ → Bool) :
    Tendsto (fun n => confidence (audienceOdds p.val b a gate false n)) atTop (𝓝 1) ↔
      Tendsto (correctionMargin b a gate) atTop atBot := by
  rw [confidence_tendsto_one_iff (o := audienceOdds p.val b a gate false)
    (fun n => networkOdds_pos p.property _ _ () n)]
  simp only [log_false_odds]
  constructor
  · intro h
    have neg := tendsto_atTop_add_const_left atTop (-Real.log p.val) h
    apply tendsto_neg_atTop_iff.mp
    simpa only [sub_eq_add_neg, neg_add_cancel_left] using neg
  · intro h
    exact tendsto_atTop_add_const_left atTop _ (tendsto_neg_atTop_iff.mpr h)

/-- A limiting audit frequency decides the outcome on either side of the
critical rate. At equality the unscaled margin still matters. -/
theorem audit_frequency_threshold (p b a : PositiveOdds) (gate : ℕ → Bool) {ρ : ℝ}
    (frequency : Tendsto (fun n => (auditCount gate n : ℝ) / n) atTop (𝓝 ρ)) :
    (Real.log b.val < ρ * Real.log a.val →
      Tendsto (fun n => confidence (audienceOdds p.val b a gate false n)) atTop (𝓝 0)) ∧
    (ρ * Real.log a.val < Real.log b.val →
      Tendsto (fun n => confidence (audienceOdds p.val b a gate false n)) atTop (𝓝 1)) := by
  let drift := fun n : ℕ => (auditCount gate n : ℝ) / n * Real.log a.val - Real.log b.val
  have hd : Tendsto drift atTop (𝓝 (ρ * Real.log a.val - Real.log b.val)) :=
    (frequency.mul_const _).sub_const _
  have scale : (fun n : ℕ => (n : ℝ) * drift n) =ᶠ[atTop] correctionMargin b a gate := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [drift, correctionMargin]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  constructor
  · intro h
    exact (dissent_restores_truth_iff ..).2
      ((tendsto_natCast_atTop_atTop.atTop_mul_pos (sub_pos.mpr h) hd).congr' scale)
  · intro h
    exact (propaganda_prevails_iff ..).2
      ((tendsto_natCast_atTop_atTop.atTop_mul_neg (sub_neg.mpr h) hd).congr' scale)

/-- Under permanent access or permanent exclusion the full trajectory is geometric. -/
theorem fixed_access_odds (p : ℝ) (b a : PositiveOdds) (gate w : Bool) (n : ℕ) :
    audienceOdds p b a (fun _ => gate) w n =
      p * (b.val * (if gate then (if w then a.val else a.val⁻¹) else 1)) ^ n := by
  induction n with
  | zero => simp [audienceOdds, networkOdds]
  | succ n ih => rw [audienceOdds_step, ih, pow_succ, mul_assoc]

/-- Complete classification for a fixed feed, including exact tie behavior. -/
theorem fixed_access_trichotomy (p b a : PositiveOdds) (gate w : Bool) :
    let r := b.val * (if gate then (if w then a.val else a.val⁻¹) else 1)
    let q := fun n => confidence (audienceOdds p.val b a (fun _ => gate) w n)
    (Tendsto q atTop (𝓝 0) ↔ r < 1) ∧
    ((∀ n, q n = confidence p.val) ↔ r = 1) ∧
    (Tendsto q atTop (𝓝 1) ↔ 1 < r) := by
  intro r q
  have hr : 0 < r := by
    dsimp [r]
    cases gate <;> cases w <;> simp [b.property, a.property]
  have pos (n) := networkOdds_pos p.property (fun _ (_ : Unit) => outlets gate)
    (fun _ => reportWeight b a w) () n
  change ∀ n, 0 < audienceOdds p.val b a (fun _ => gate) w n at pos
  have formula (n) : audienceOdds p.val b a (fun _ => gate) w n = p.val * r ^ n :=
    fixed_access_odds ..
  have low (h : r < 1) : Tendsto q atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => p.val * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h).const_mul p.val
    simpa [q, confidence, formula, Pi.div_def] using
      hz.div (hz.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have flat (h : r = 1) (n) : q n = confidence p.val := by
    simp [q, formula, h]
  have high (h : 1 < r) : Tendsto q atTop (𝓝 1) := by
    apply (confidence_tendsto_one_iff pos).2
    simpa [Function.comp_def, formula] using
      Real.tendsto_log_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt h).const_mul_atTop p.property)
  have flatLimit (h : ∀ n, q n = confidence p.val) : Tendsto q atTop (𝓝 (confidence p.val)) :=
    tendsto_const_nhds.congr fun n => (h n).symm
  obtain ⟨above, below⟩ := confidence_interior p.property
  refine ⟨⟨?_, low⟩, ⟨?_, flat⟩, ⟨?_, high⟩⟩
  · intro hz
    rcases lt_trichotomy r 1 with h | h | h
    · exact h
    · exact (above.ne (tendsto_nhds_unique hz (flatLimit (flat h)))).elim
    · exact (zero_ne_one (tendsto_nhds_unique hz (high h))).elim
  · intro fixed
    rcases lt_trichotomy r 1 with h | h | h
    · exact (above.ne (tendsto_nhds_unique (low h) (flatLimit fixed))).elim
    · exact h
    · exact (below.ne (tendsto_nhds_unique (flatLimit fixed) (high h))).elim
  · intro ho
    rcases lt_trichotomy r 1 with h | h | h
    · exact (zero_ne_one (tendsto_nhds_unique (low h) ho)).elim
    · exact (below.ne (tendsto_nhds_unique (flatLimit (flat h)) ho)).elim
    · exact h

/-- With the audit visible, learning the correct answer in both worlds requires
two distinct inequalities on the assigned strengths. -/
theorem open_access_learns_both_iff (p b a : PositiveOdds) :
    (∀ w : Bool, Tendsto (fun n => confidence (audienceOdds p.val b a (fun _ => true) w n)) atTop
      (𝓝 (if w then 1 else 0))) ↔ b.val < a.val ∧ 1 < b.val * a.val := by
  have against := (fixed_access_trichotomy p b a true false).1
  have forTruth := (fixed_access_trichotomy p b a true true).2.2
  simp only [Bool.false_eq_true, ↓reduceIte, ← div_eq_mul_inv, div_lt_one a.property] at against
  constructor
  · intro both
    exact ⟨against.mp (both false), forTruth.mp (both true)⟩
  · rintro ⟨ha, hb⟩ w
    cases w
    · exact against.mpr ha
    · exact forTruth.mpr hb

/-- In a finite closed audience every interior prior eventually assigns the
false proposition confidence above a common threshold, simultaneously. -/
theorem finite_echo_false_consensus [Finite Agent] (prior : Agent → PositiveOdds)
    (b a : PositiveOdds) (hb : 1 < b.val) {level : ℝ} (hl : level < 1) :
    ¬ ObjectiveTruth false ({true} : Set Bool) ∧
      ∀ᶠ n in atTop, ∀ i, level <
        confidence (audienceOdds (prior i).val b a (fun _ => false) false n) := by
  refine ⟨Bool.noConfusion, eventually_all.mpr fun i => ?_⟩
  apply ((fixed_access_trichotomy (prior i) b a false false).2.2.mpr (by simpa using hb)).eventually
    (lt_mem_nhds hl)

/-- A two-listener population polarizes when only one listener receives the
audit, despite identical initial odds and identical source ratings. -/
theorem one_open_edge_splits_audience :
    let p : PositiveOdds := ⟨1, by norm_num⟩
    let b : PositiveOdds := ⟨2, by norm_num⟩
    let a : PositiveOdds := ⟨4, by norm_num⟩
    ¬ ObjectiveTruth false ({true} : Set Bool) ∧
      ∀ i w : Bool, Tendsto (fun n => confidence (audienceOdds p.val b a (fun _ => i) w n))
        atTop (𝓝 (if i then (if w then 1 else 0) else 1)) := by
  intro p b a
  refine ⟨Bool.noConfusion, ?_⟩
  intro i w
  cases i
  · exact (fixed_access_trichotomy p b a false w).2.2.mpr (by norm_num [b])
  · exact (open_access_learns_both_iff p b a).2 (by norm_num [a, b]) w

/-- The finite-audience conclusion is sharp without a uniform lower bound on priors.
Each listener reaches false certainty, but at every round someone is still below half. -/
theorem infinite_echo_has_no_common_horizon :
    let prior := fun i : ℕ => ((2 : ℝ)⁻¹) ^ i
    let b : PositiveOdds := ⟨2, by norm_num⟩
    let q := fun i n => confidence (audienceOdds (prior i) b b (fun _ => false) false n)
    (∀ i, Tendsto (q i) atTop (𝓝 1)) ∧ ∀ n, ∃ i, q i n = 1 / 3 := by
  intro prior b q
  constructor
  · intro i
    exact (fixed_access_trichotomy ⟨prior i, by dsimp [prior]; positivity⟩ b b false false).2.2.mpr
      (by norm_num [b])
  · intro n
    refine ⟨n + 1, ?_⟩
    simp [q, fixed_access_odds, b, prior, pow_succ, confidence, inv_pow]
    field_simp
    ring

/-- A zero prior stays zero even when every round contains a truthful affirmative audit. -/
theorem dogmatic_prior_blocks_learning (b a : PositiveOdds) (n : ℕ) :
    ObjectiveTruth true ({true} : Set Bool) ∧ Identifies (outlets true) report {true} ∧
      confidence (audienceOdds 0 b a (fun _ => true) true n) = 0 := by
  exact ⟨rfl, (identifies_iff_auditor _).2 (by decide), by simp [fixed_access_odds, confidence]⟩

/-- The audit arrives on the second round of each successive pair. -/
def alternatingGate (t : ℕ) : Bool := decide (t % 2 = 1)

/-- Exact odds at both phases of the alternating feed. Two endorsements must
be offset by each arriving audit. -/
theorem alternating_cycle (p : ℝ) (b a : PositiveOdds) (k : ℕ) :
    audienceOdds p b a alternatingGate false (2 * k) = p * (b.val ^ 2 / a.val) ^ k ∧
    audienceOdds p b a alternatingGate false (2 * k + 1) = p * (b.val ^ 2 / a.val) ^ k * b.val := by
  have closed (j : ℕ) : alternatingGate (2 * j) = false := by simp [alternatingGate]
  have opened (j : ℕ) : alternatingGate (2 * j + 1) = true := by simp [alternatingGate, Nat.add_mod]
  have even (j : ℕ) : audienceOdds p b a alternatingGate false (2 * j) =
      p * (b.val ^ 2 / a.val) ^ j := by
    induction j with
    | zero => simp [audienceOdds, networkOdds]
    | succ j ih =>
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, audienceOdds_step, opened,
        audienceOdds_step, closed, ih, pow_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, div_eq_mul_inv]
      ring
  exact ⟨even k, by rw [audienceOdds_step, closed, even]; simp⟩

/-- Every audit strictly reduces the odds, and arrives every other round.
Nevertheless the full sequence tends to false certainty. -/
theorem recurrent_effective_dissent_can_lose :
    let b : PositiveOdds := ⟨2, by norm_num⟩
    let a : PositiveOdds := ⟨3, by norm_num⟩
    let o := audienceOdds 1 b a alternatingGate false
    (∀ k, alternatingGate (2 * k + 1) = true ∧ o (2 * k + 2) < o (2 * k + 1)) ∧
      Tendsto (fun n => confidence (o n)) atTop (𝓝 1) := by
  intro b a o
  have pos (n) : 0 < o n := networkOdds_pos zero_lt_one _ _ () n
  constructor
  · intro k
    have hg : alternatingGate (2 * k + 1) = true := by simp [alternatingGate, Nat.add_mod]
    refine ⟨hg, ?_⟩
    change audienceOdds 1 b a alternatingGate false ((2 * k + 1) + 1) < _
    rw [audienceOdds_step, hg]
    exact mul_lt_of_lt_one_right (pos _) (by norm_num [a, b])
  · apply (confidence_tendsto_one_iff pos).2
    apply Real.tendsto_log_atTop.comp
    have half : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
      tendsto_atTop.2 fun k => (eventually_ge_atTop (2 * k)).mono fun n hn => by omega
    have lower (n : ℕ) : (4 / 3 : ℝ) ^ (n / 2) ≤ o n := by
      obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · subst n
        change _ ≤ audienceOdds 1 b a alternatingGate false _
        rw [(alternating_cycle ..).1]
        norm_num [a, b]
      · subst n
        rw [show (2 * k + 1) / 2 = k by omega]
        change _ ≤ audienceOdds 1 b a alternatingGate false _
        rw [(alternating_cycle ..).2]
        norm_num [a, b]
    exact tendsto_atTop_mono lower
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).comp half)

/-- At the critical two-round balance the reports drive a permanent cycle
between two interior probabilities even though the auditor is decisive for
a listener who knows the actual reporting mechanism. -/
theorem critical_exposure_oscillates :
    let b : PositiveOdds := ⟨2, by norm_num⟩
    let a : PositiveOdds := ⟨4, by norm_num⟩
    let q := fun n => confidence (audienceOdds 1 b a alternatingGate false n)
    (∀ k, q (2 * k) = 1 / 2 ∧ q (2 * k + 1) = 2 / 3) ∧
      ¬ ∃ limit, Tendsto q atTop (𝓝 limit) := by
  intro b a q
  have phases (k) : q (2 * k) = 1 / 2 ∧ q (2 * k + 1) = 2 / 3 := by
    obtain ⟨even, odd⟩ := alternating_cycle 1 b a k
    norm_num [q, even, odd, a, b, confidence]
  refine ⟨phases, ?_⟩
  rintro ⟨limit, h⟩
  have evenTop : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  have oddTop : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have evenLimit : Tendsto (fun k => q (2 * k)) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr fun k => (phases k).1.symm
  have oddLimit : Tendsto (fun k => q (2 * k + 1)) atTop (𝓝 (2 / 3)) :=
    tendsto_const_nhds.congr fun k => (phases k).2.symm
  linarith [tendsto_nhds_unique (h.comp evenTop) evenLimit,
    tendsto_nhds_unique (h.comp oddTop) oddLimit]

end

end DDF.Extensions.EpistemicEchoChambersAndPropaganda
