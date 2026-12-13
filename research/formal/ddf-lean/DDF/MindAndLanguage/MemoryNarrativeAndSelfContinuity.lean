import DDF.Reality.TimeCausationAndPersistence
import DDF.Reality.HumanBecomingAndDevelopment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Memory, narrative and continuity of the self

An episode may be accessible in recall, appear in a spoken account, or belong to the
history of a bearer. These are three different judgments. Here narrative coherence
means that the events selected for an account are told in strict chronological order.
This criterion can be tested independently of recall and of who lived the events.

Care standing includes basic worth and claims to care. Losing access to a tracked
episode can create a need for assistance while basic worth stays fixed. The care
comparison uses schedule-specific symptom readings at matched visits. Directive
priority depends on the issuer, issuance date, validity and scope.
-/

namespace DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity

open DDF.Reality.TimeCausationAndPersistence DDF.Reality.HumanBecomingAndDevelopment
open DDF.Foundations.ModalAndOntology

section Continuity

variable {S E C : Type*} [m : PersistenceModel S ℕ]

/-- A bodily transition belongs to a single bearer. The stage clock identifies the visit. -/
structure EmbodiedCourse (S : Type*) [m : PersistenceModel S ℕ] where
  bodilyStep : S → S → Prop
  stage : ℕ → S
  dated : ∀ t, m.date (stage t) = t
  follows : ∀ t, bodilyStep (stage t) (stage (t + 1))
  preserves : ∀ {s t}, bodilyStep s t → SameBearer s t

theorem EmbodiedCourse.bearer_eq_initial (h : EmbodiedCourse S) (t : ℕ) :
    bearerOf (h.stage t) = bearerOf (h.stage 0) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (Quotient.sound (h.preserves (h.follows t))).symm.trans ih

/-- The initial bearer and the date together determine a stage on this course. -/
theorem EmbodiedCourse.stage_eq_iff (h : EmbodiedCourse S) (s : S) (t : ℕ) :
    s = h.stage t ↔ m.date s = t ∧ bearerOf s = bearerOf (h.stage 0) := by
  constructor
  · rintro rfl
    exact ⟨h.dated t, h.bearer_eq_initial t⟩
  · rintro ⟨date, bearer⟩
    have eqDate := date.trans (h.dated t).symm
    exact m.separates eqDate.le eqDate.ge
      (Quotient.exact (bearer.trans (h.bearer_eq_initial t).symm))

/-- Accessible episodes and the ordered first-person account at a visit. -/
structure EpisodeView (E : Type*) where
  accessible : Finset E
  autobiography : List E

def EpisodeView.recall (v : EpisodeView E) : ℕ := v.accessible.card

def Coherent (date : E → ℕ) (story : List E) : Prop :=
  story.Pairwise (fun a b => date a < date b)

/-- An account of particular occurrences also admits a provenance check. Each
occurrence must belong to the speaker's history by the date of the account. -/
def FaithfulAt (speaker : S) (story : List S) : Prop :=
  Coherent m.date story ∧ ∀ e ∈ story, AttributableAt e speaker

/-- An additional episode must follow the already narrated events and belong to
the same person's past. Either test can fail independently of the earlier account. -/
theorem faithful_extension_iff (speaker e : S) (story : List S) :
    FaithfulAt speaker (story ++ [e]) ↔ FaithfulAt speaker story ∧
      AttributableAt e speaker ∧ ∀ x ∈ story, m.date x < m.date e := by
  simp only [FaithfulAt, Coherent, List.pairwise_append, List.pairwise_singleton,
    List.mem_singleton, forall_eq, true_and, List.mem_append, or_imp, forall_and]
  tauto

/-- If the account includes the source visit itself, the same faithful account
can be told at another visit exactly when that visit is later or simultaneous
and belongs to the same bearer. The source occurrence witnesses necessity. -/
theorem faithful_reassessment_iff {source later : S} {story : List S}
    (attested : FaithfulAt source story) (included : source ∈ story) :
    FaithfulAt later story ↔ AttributableAt source later := by
  constructor
  · exact fun revised => revised.2 source included
  · intro continuation
    have keep := (historical_attribution_inclusion_iff source later).mpr continuation
    exact ⟨attested.1, fun e he => keep e (attested.2 e he)⟩

/-- A recorded assessment descends to the bearer exactly when it agrees on that
bearer's stages. This is the substantive grounding condition on an assessment. -/
theorem standing_factors_iff (assessment : S → PersonalStanding C) :
    (∃ rights : Bearer S → PersonalStanding C, ∀ s, assessment s = rights (bearerOf s)) ↔
      ∀ s t, SameBearer s t → assessment s = assessment t := by
  constructor
  · rintro ⟨rights, recorded⟩ s t same
    exact (recorded s).trans ((congrArg rights (Quotient.sound same)).trans (recorded t).symm)
  · intro invariant
    exact ⟨Quotient.lift assessment (fun s t same => invariant s t same), fun _ => rfl⟩

/-- A bearer-grounded measurement transports along the course. Applying this to
basic worth requires no invariance of the person's need for assistance. -/
theorem EmbodiedCourse.grounded_eq_initial {A : Type*} (h : EmbodiedCourse S)
    (measure : S → A) (grounded : ∀ s t, SameBearer s t → measure s = measure t) (t : ℕ) :
    measure (h.stage t) = measure (h.stage 0) :=
  grounded _ _ (Quotient.exact (h.bearer_eq_initial t))

/-- With no newly accessible episodes at a successor visit, each later accessible
episode was accessible at every earlier visit. -/
theorem accessible_antitone (h : EmbodiedCourse S) (view : S → EpisodeView E)
    (loss : ∀ t, (view (h.stage (t + 1))).accessible ⊆ (view (h.stage t)).accessible) :
    Antitone (fun t => (view (h.stage t)).accessible) :=
  antitone_nat_of_succ_le loss

/-- Under successive inclusion a strict score drop detects the loss of a
particular episode. Replacing one accessible episode by another is excluded. -/
theorem recall_lt_iff_episode_lost (h : EmbodiedCourse S) (view : S → EpisodeView E)
    (loss : ∀ t, (view (h.stage (t + 1))).accessible ⊆ (view (h.stage t)).accessible)
    {u v : ℕ} (order : u ≤ v) :
    (view (h.stage v)).recall < (view (h.stage u)).recall ↔
      ∃ e ∈ (view (h.stage u)).accessible, e ∉ (view (h.stage v)).accessible := by
  have sub := accessible_antitone h view loss order
  exact ⟨Finset.exists_mem_notMem_of_card_lt_card,
    fun missing => Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr missing)⟩

/-- Each tracked episode currently out of reach carries a claim to prompting
assistance. The worth coordinate is supplied independently. -/
def EpisodeView.standingWithAssistance (v : EpisodeView E) (worth : ℝ) (tracked : Finset E) :
    PersonalStanding E :=
  (worth, {e | e ∈ tracked ∧ e ∉ v.accessible})

/-- The additional claims between two visits are exactly the particular episodes
lost in that interval. The worth measurement need only respect bearer identity. -/
theorem standing_with_episode_loss (h : EmbodiedCourse S) (view : S → EpisodeView E)
    (worth : S → ℝ) (grounded : ∀ s t, SameBearer s t → worth s = worth t)
    (loss : ∀ t, (view (h.stage (t + 1))).accessible ⊆ (view (h.stage t)).accessible)
    {u v : ℕ} (order : u ≤ v) :
    let seen := fun t => view (h.stage t)
    let chart := fun t => (seen t).standingWithAssistance (worth (h.stage t)) (seen 0).accessible
    (chart v).1 = (chart u).1 ∧
      (chart v).2 = (chart u).2 ∪ {e | e ∈ (seen u).accessible ∧ e ∉ (seen v).accessible} := by
  have nested := accessible_antitone h view loss
  refine ⟨(h.grounded_eq_initial worth grounded v).trans (h.grounded_eq_initial worth grounded u).symm, ?_⟩
  ext e
  change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
  by_cases earlier : e ∈ (view (h.stage u)).accessible
  · simp [earlier, nested (Nat.zero_le u) earlier]
  · have later : e ∉ (view (h.stage v)).accessible := fun he => earlier (nested order he)
    simp [earlier, later]

/-- Score-only interface for charts whose entire standing assessment is grounded.
The score order and chart transport use independent hypotheses. -/
theorem memory_loss_preserves_standing (h : EmbodiedCourse S) (view : S → EpisodeView E)
    (assessment : S → PersonalStanding C)
    (grounded : ∀ s t, SameBearer s t → assessment s = assessment t)
    (decline : ∀ t, (view (h.stage (t + 1))).recall ≤ (view (h.stage t)).recall) :
    Antitone (fun t => (view (h.stage t)).recall) ∧ ∀ t,
      bearerOf (h.stage t) = bearerOf (h.stage 0) ∧ assessment (h.stage t) = assessment (h.stage 0) := by
  exact ⟨antitone_nat_of_succ_le decline,
    fun t => ⟨h.bearer_eq_initial t, h.grounded_eq_initial assessment grounded t⟩⟩

end Continuity

namespace RecallWitness

/-- A bodily course in the existing ranked graph of renewing material stocks. -/
def course (stock : Bool) : EmbodiedCourse RenewalStage where
  bodilyStep := RenewalStage.history.step
  stage := fun t => ⟨stock, t⟩
  dated := fun _ => rfl
  follows := fun _ => rfl
  preserves := fun edge => Relation.EqvGen.rel _ _ edge

/-- The two episodes successively become inaccessible. The account is reordered at
the fourth visit. Event labels describe episode content and can recur across lives. -/
def view (s : RenewalStage) : EpisodeView ℕ where
  accessible := Finset.range (2 - s.tick)
  autobiography := if s.tick ≤ 2 then [0, 1] else [1, 0]

/-- Uniform basic entitlement used by the fixed-standing chart. -/
def fullCare (_ : Bearer RenewalStage) : PersonalStanding Unit := (1, Set.univ)

theorem accessible_nested (stock : Bool) :
    Antitone (fun t => (view ((course stock).stage t)).accessible) := by
  apply accessible_antitone
  intro t
  apply Finset.range_mono
  change 2 - (t + 1) ≤ 2 - t
  omega

theorem complete_loss_with_full_care (stock : Bool) :
    let stage := (course stock).stage
    (view (stage 0)).recall = 2 ∧ (view (stage 1)).recall = 1 ∧
      (∀ t ≥ 2, (view (stage t)).recall = 0) ∧
      Antitone (fun t => (view (stage t)).recall) ∧ ∀ t,
        bearerOf (stage t) = bearerOf (stage 0) ∧
        FullAt 1 (Set.univ : Set Unit) (fullCare (bearerOf (stage t))) := by
  have score (t : ℕ) : (view ((course stock).stage t)).recall = 2 - t := Finset.card_range _
  refine ⟨score 0, score 1, fun t ht => (score t).trans (Nat.sub_eq_zero_of_le ht),
    fun _ _ order => Finset.card_le_card (accessible_nested stock order),
    fun t => ⟨(course stock).bearer_eq_initial t, ?_⟩⟩
  rw [(course stock).bearer_eq_initial t]
  exact ⟨rfl, Set.Subset.rfl⟩

/-- On this course the second episode needs prompting first, then the first
episode does too. Both claims persist after complete loss, at the initial worth. -/
theorem prompting_after_loss (stock : Bool) :
    let seen := fun t => view ((course stock).stage t)
    let chart := fun t => (seen t).standingWithAssistance 1 (seen 0).accessible
    (chart 0).2 = ∅ ∧ (chart 1).2 = {1} ∧
      ∀ t ≥ 2, (chart t).1 = (chart 0).1 ∧ (chart t).2 = {0, 1} := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext e
    simp [EpisodeView.standingWithAssistance]
  · ext e
    simp [EpisodeView.standingWithAssistance, view, course]
    omega
  · intro t ht
    have result := standing_with_episode_loss (course stock) view (fun _ => 1)
      (fun _ _ _ => rfl) (fun n => accessible_nested stock (Nat.le_succ n)) (Nat.zero_le t)
    refine ⟨result.1, result.2.trans ?_⟩
    ext e
    simp [EpisodeView.standingWithAssistance, view, course, Nat.sub_eq_zero_of_le ht]
    omega

/-- The same words survive complete loss of access. Later, with the very same
accessible set, their chronological coherence changes on the same bodily course. -/
theorem recall_and_narrative_separate (stock : Bool) :
    let atVisit := fun t => view ((course stock).stage t)
    (atVisit 0).accessible ≠ (atVisit 2).accessible ∧
    (atVisit 0).autobiography = (atVisit 2).autobiography ∧
    (atVisit 2).accessible = (atVisit 3).accessible ∧
    Coherent id (atVisit 2).autobiography ∧ ¬ Coherent id (atVisit 3).autobiography := by
  change Finset.range 2 ≠ Finset.range 0 ∧ _
  refine ⟨by decide, rfl, rfl, ?_, ?_⟩
  · change Coherent (id : ℕ → ℕ) [0, 1]
    simp [Coherent]
  · change ¬ Coherent (id : ℕ → ℕ) [1, 0]
    simp [Coherent]

/-- Even the full accessible set together with the ordered account cannot recover
the numerical bearer on the range of actual observations. -/
theorem no_bearer_readout : ¬ ∃ f : Set.range view → Bearer RenewalStage,
    ∀ s, f (Set.rangeFactorization view s) = bearerOf s := by
  apply no_readout_of_collision (x := (⟨false, 0⟩ : RenewalStage)) (y := ⟨true, 0⟩) rfl
  intro same
  exact Bool.noConfusion ((RenewalStage.lineage_iff_stock _ _).mp (Quotient.exact same))

/-- Withholding basic care at zero recall gives an explicit rival assessment. Its
two different worth values on one bearer obstruct every proposed bearer readout. -/
def recallGated (s : RenewalStage) : PersonalStanding Unit :=
  if (view s).recall = 0 then (0, ∅) else fullCare (bearerOf s)

theorem recall_gate_fails_grounding : ¬ ∃ rights : Bearer RenewalStage → PersonalStanding Unit,
    ∀ s, recallGated s = rights (bearerOf s) := by
  intro factor
  have same := Quotient.exact ((course false).bearer_eq_initial 2)
  have agree := (standing_factors_iff recallGated).mp factor _ _ same
  have collapse : (0 : ℝ) = 1 := congrArg Prod.fst agree
  exact zero_ne_one collapse

end RecallWitness

section Outcomes

/-- Each index is a visit. The symptom reading adds the observed change under the
whole schedule to the baseline at that visit. Fixed-baseline windows use zero change. -/
structure CareWindow (V : Type*) where
  visits : Finset V
  symptoms : V → ℝ
  acuteLoad : V → ℝ
  reserve : V → ℝ
  symptomChange : (V → ℝ) → V → ℝ := fun _ _ => 0

structure CareOutcomes where
  symptomTotal : ℝ
  signedLoadBalance : ℝ
  remainingBurden : ℝ
  crisisCount : ℕ

/-- Historical projection for callers comparing signed load balances. -/
abbrev CareOutcomes.residualLoad (o : CareOutcomes) : ℝ := o.signedLoadBalance

namespace CareWindow

variable {V : Type*} (w : CareWindow V)

noncomputable def observedSymptoms (support : V → ℝ) (v : V) : ℝ :=
  w.symptoms v + w.symptomChange support v

/-- Excess support at one visit cannot cancel the unmet load at another. -/
noncomputable def unmetLoad (support : V → ℝ) (v : V) : ℝ :=
  max 0 (w.acuteLoad v - support v)

noncomputable def crises (support : V → ℝ) : Finset V := by
  classical
  exact w.visits.filter fun v => w.reserve v < w.acuteLoad v - support v

noncomputable def outcomes (support : V → ℝ) : CareOutcomes where
  symptomTotal := ∑ v ∈ w.visits, w.observedSymptoms support v
  signedLoadBalance := ∑ v ∈ w.visits, (w.acuteLoad v - support v)
  remainingBurden := ∑ v ∈ w.visits, w.unmetLoad support v
  crisisCount := (w.crises support).card

theorem remainingBurden_nonneg (support : V → ℝ) : 0 ≤ (w.outcomes support).remainingBurden :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- With nonnegative reserve the signed threshold detects exactly the visits
where unmet load exceeds reserve, including when support exceeds acute load. -/
theorem mem_crises_iff_unmetLoad (support : V → ℝ) {v : V} (reserve : 0 ≤ w.reserve v) :
    v ∈ w.crises support ↔ v ∈ w.visits ∧ w.reserve v < w.unmetLoad support v := by
  classical
  simp [crises, unmetLoad, lt_max_iff, not_lt_of_ge reserve]

variable {first second : V → ℝ}

theorem crises_subset (more : ∀ v ∈ w.visits, first v ≤ second v) :
    w.crises second ⊆ w.crises first := by
  intro v hv
  obtain ⟨visit, crisis⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨visit, crisis.trans_le (sub_le_sub_left (more v visit) _)⟩

/-- Strict improvement requires at least one threshold crossing. Reaching the
threshold exactly counts as relief because the crisis threshold is strict. -/
theorem fewer_crises_iff (more : ∀ v ∈ w.visits, first v ≤ second v) :
    (w.outcomes second).crisisCount < (w.outcomes first).crisisCount ↔
      ∃ v ∈ w.visits, w.reserve v < w.acuteLoad v - first v ∧
        w.acuteLoad v - second v ≤ w.reserve v := by
  have sub := w.crises_subset more
  constructor
  · intro fewer
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq =>
      (Nat.ne_of_lt fewer) (congrArg Finset.card eq)⟩
    obtain ⟨v, before, after⟩ := Finset.exists_of_ssubset strict
    obtain ⟨visit, high⟩ := Finset.mem_filter.mp before
    exact ⟨v, visit, high, le_of_not_gt (fun high' => after (Finset.mem_filter.mpr ⟨visit, high'⟩))⟩
  · rintro ⟨v, visit, high, low⟩
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ?_)
    exact ⟨v, Finset.mem_filter.mpr ⟨visit, high⟩,
      fun after => (not_lt_of_ge low) (Finset.mem_filter.mp after).2⟩

/-- On visits with nonnegative reserve, crossing the threshold in unmet load
characterizes a strict fall in the crisis count. A surplus is counted as zero. -/
theorem fewer_crises_iff_unmetLoad (more : ∀ v ∈ w.visits, first v ≤ second v)
    (reserve : ∀ v ∈ w.visits, 0 ≤ w.reserve v) :
    (w.outcomes second).crisisCount < (w.outcomes first).crisisCount ↔
      ∃ v ∈ w.visits, w.reserve v < w.unmetLoad first v ∧ w.unmetLoad second v ≤ w.reserve v := by
  rw [w.fewer_crises_iff more]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  simp [unmetLoad, lt_max_iff, max_le_iff, not_lt_of_ge (reserve v hv), reserve v hv]

/-- Matched symptom readings give equal totals. A relieved crisis at a visit
with nonnegative reserve strictly reduces the total unmet load. -/
theorem flat_symptoms_with_crisis_reduction (more : ∀ v ∈ w.visits, first v ≤ second v)
    (flat : ∀ v ∈ w.visits, w.observedSymptoms second v = w.observedSymptoms first v)
    (cross : ∃ v ∈ w.visits, 0 ≤ w.reserve v ∧ w.reserve v < w.acuteLoad v - first v ∧
      w.acuteLoad v - second v ≤ w.reserve v) :
    (w.outcomes second).symptomTotal = (w.outcomes first).symptomTotal ∧
    (w.outcomes second).remainingBurden < (w.outcomes first).remainingBurden ∧
    (w.outcomes second).crisisCount < (w.outcomes first).crisisCount := by
  obtain ⟨v, hv, reserve, high, low⟩ := cross
  refine ⟨Finset.sum_congr rfl flat, ?_, (w.fewer_crises_iff more).mpr ⟨v, hv, high, low⟩⟩
  apply Finset.sum_lt_sum (fun i hi => max_le_max_left 0 (sub_le_sub_left (more i hi) _))
  exact ⟨v, hv, ((max_le reserve low).trans_lt high).trans_le (le_max_right _ _)⟩

end CareWindow

namespace CareWitness

noncomputable def window : CareWindow (Fin 2) where
  visits := Finset.univ
  symptoms := fun _ => 4
  acuteLoad := fun _ => 5
  reserve := fun _ => 3
  symptomChange := fun support v => if 2 < support v then -1 else 0

/-- Support of one unit lowers total load without changing the count. Two units at
one visit prevent its crisis at the exact threshold while the other crisis persists. -/
theorem two_visit_comparison :
    let baseline := window.outcomes (fun _ => 0)
    let modest := window.outcomes (fun _ => 1)
    let targeted := window.outcomes (fun v => if v = 0 then 2 else 1)
    modest.remainingBurden < baseline.remainingBurden ∧ modest.crisisCount = baseline.crisisCount ∧
      baseline.crisisCount = 2 ∧ targeted.crisisCount = 1 ∧
      targeted.symptomTotal = baseline.symptomTotal := by
  classical
  have modest : window.crises (fun _ => 1) = Finset.univ := by
    ext v
    norm_num [CareWindow.crises, window]
  have baseline : window.crises (fun _ => 0) = Finset.univ := by
    ext v
    norm_num [CareWindow.crises, window]
  have targeted : window.crises (fun v => if v = 0 then 2 else 1) = {1} := by
    ext v
    fin_cases v <;> norm_num [CareWindow.crises, window]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [CareWindow.outcomes, CareWindow.unmetLoad, window, Fin.sum_univ_two]
  · exact congrArg Finset.card (modest.trans baseline.symm)
  · change (window.crises _).card = 2
    simp [baseline]
  · change (window.crises _).card = 1
    simp [targeted]
  · norm_num [CareWindow.outcomes, CareWindow.observedSymptoms, window, Fin.sum_univ_two]

/-- Six units at both visits exhaust unmet load. The surplus appears only in the
signed balance, and the symptom readings now differ from baseline. -/
theorem surplus_support_comparison :
    let supported := window.outcomes (fun _ => 6)
    supported.signedLoadBalance = -2 ∧ supported.remainingBurden = 0 ∧
      supported.symptomTotal < (window.outcomes (fun _ => 0)).symptomTotal := by
  norm_num [CareWindow.outcomes, CareWindow.observedSymptoms, CareWindow.unmetLoad,
    window, Fin.sum_univ_two]

end CareWitness

end Outcomes

section Decisions

inductive Choice where
  | accept | refuse
  deriving DecidableEq, Repr

/-- Silence on an intervention leaves the corresponding choice open. -/
abbrev Position (I : Type*) := I → Option Choice

variable {I P : Type*}

/-- A supported response must agree across an observation window of at least two
visits. Silence or a change of answer supplies no sustained choice for that item. -/
def sustained {n : ℕ} (visits : Fin (n + 2) → Position I) : Position I := fun i =>
  if ∀ t, visits t i = visits 0 i then visits 0 i else none

theorem sustained_iff {n : ℕ} (visits : Fin (n + 2) → Position I) (i : I) (a : Choice) :
    sustained visits i = some a ↔ ∀ t, visits t i = some a := by
  constructor
  · intro certified
    unfold sustained at certified
    split at certified
    · next same => exact fun t => (same t).trans certified
    · contradiction
  · intro reported
    unfold sustained
    split
    · exact reported 0
    · next inconsistent => exact (inconsistent (fun t => (reported t).trans (reported 0).symm)).elim

def ConflictAt (prior present : Position I) (i : I) : Prop :=
  ∃ a b, prior i = some a ∧ present i = some b ∧ a ≠ b

def Honors (plan : I → Choice) (position : Position I) : Prop :=
  ∀ i a, position i = some a → plan i = a

private def prefer : Option Choice → Option Choice → Option Choice
  | some a, _ => some a
  | none, fallback => fallback

/-- For wishes attributed to one person, the earlier expressed choice has priority. -/
def precedentAutonomy (prior present : Position I) : Position I := fun i => prefer (prior i) (present i)

/-- Here present welfare gives priority to a sustained current response. A silent
current record leaves room for the earlier expressed choice. -/
def presentWelfare (prior present : Position I) : Position I := fun i => prefer (present i) (prior i)

theorem policies_differ_iff (prior present : Position I) (i : I) :
    precedentAutonomy prior present i ≠ presentWelfare prior present i ↔ ConflictAt prior present i := by
  cases h : prior i <;> cases k : present i <;>
    simp [precedentAutonomy, presentWelfare, prefer, ConflictAt, h, k]

/-- A total plan extends both partial positions exactly when there is no disputed
intervention. The freely supplied default is used only where both are silent. -/
theorem joint_plan_iff (prior present : Position I) (defaultChoice : Choice) :
    (∃ plan, Honors plan prior ∧ Honors plan present) ↔ ¬ ∃ i, ConflictAt prior present i := by
  constructor
  · rintro ⟨plan, hp, hn⟩ ⟨i, a, b, old, now, differ⟩
    exact differ ((hp i a old).symm.trans (hn i b now))
  · intro compatible
    refine ⟨fun i => (precedentAutonomy prior present i).getD defaultChoice, ?_, ?_⟩
    · intro i a reported
      simp [precedentAutonomy, prefer, reported]
    · intro i b now
      cases old : prior i with
      | none => simp [precedentAutonomy, prefer, old, now]
      | some a =>
        have agree : a = b := by
          by_contra differ
          exact compatible ⟨i, a, b, old, now, differ⟩
        simp [precedentAutonomy, prefer, old, agree]

def onItem [DecidableEq I] (item : I) (answer : Choice) : Position I := fun i =>
  if i = item then some answer else none

/-- Opposite answers to different questions can always coexist in one plan. -/
theorem single_item_conflict_iff [DecidableEq I] (x y : I) (a b : Choice) :
    (∃ i, ConflictAt (onItem x a) (onItem y b) i) ↔ x = y ∧ a ≠ b := by
  constructor
  · rintro ⟨i, u, v, hu, hv, differ⟩
    by_cases hx : i = x <;> simp [onItem, hx] at hu
    by_cases hy : i = y <;> simp [onItem, hy] at hv
    exact ⟨hx.symm.trans hy, hu ▸ hv ▸ differ⟩
  · rintro ⟨rfl, differ⟩
    exact ⟨x, a, b, by simp [onItem], by simp [onItem], differ⟩

structure Directive (P I : Type*) where
  issuer : P
  issued : ℕ
  wishes : Position I
  valid : Bool
  applicable : I → Bool

def Directive.Authoritative (d : Directive P I) (person : P) (now : ℕ) (i : I) : Prop :=
  d.issuer = person ∧ d.issued ≤ now ∧ d.valid = true ∧ d.applicable i = true

/-- A valid, applicable directive for its issuer can take priority starting at
issuance. At earlier decisions the current record controls every intervention. -/
noncomputable def dualRule (d : Directive P I) (person : P) (now : ℕ) (present : Position I) :
    Position I := by
  classical
  exact fun i => if d.Authoritative person now i then precedentAutonomy d.wishes present i else present i

theorem dualRule_before_issue (d : Directive P I) (person : P) {now : ℕ}
    (future : now < d.issued) (present : Position I) : dualRule d person now present = present := by
  funext i
  simp [dualRule, Directive.Authoritative, Nat.not_le_of_lt future]

/-- An earlier authenticated directive remains attributable throughout a bodily
course. Its validity and its scope at the treatment decision still require evidence. -/
theorem authority_on_course {S : Type*} [PersistenceModel S ℕ] (h : EmbodiedCourse S)
    (d : Directive (Bearer S) I) (now : ℕ) (i : I) (author : d.issuer = bearerOf (h.stage d.issued)) :
    d.Authoritative (bearerOf (h.stage now)) now i ↔
      d.issued ≤ now ∧ d.valid = true ∧ d.applicable i = true := by
  have same := author.trans ((h.bearer_eq_initial d.issued).trans (h.bearer_eq_initial now).symm)
  simp [Directive.Authoritative, same]

/-- On an actual sustained conflict the priority policies select opposite choices.
The dual test has exact necessary and sufficient conditions for each outcome. -/
theorem rules_on_sustained_conflict {n : ℕ} (d : Directive P I) (person : P) (decision : ℕ)
    (visits : Fin (n + 2) → Position I) (i : I) {a b : Choice}
    (old : d.wishes i = some a) (now : ∀ t, visits t i = some b) (opposed : a ≠ b) :
    let current := sustained visits
    precedentAutonomy d.wishes current i = some a ∧ presentWelfare d.wishes current i = some b ∧
      (dualRule d person decision current i = some a ↔ d.Authoritative person decision i) ∧
      (dualRule d person decision current i = some b ↔ ¬ d.Authoritative person decision i) := by
  have certified := (sustained_iff visits i b).mpr now
  by_cases gate : d.Authoritative person decision i <;>
    simp [dualRule, gate, precedentAutonomy, presentWelfare, prefer, old, certified, opposed, Ne.symm opposed]

/-- An out-of-scope or invalid directive cannot fill a gap in the current evidence. -/
theorem dual_silent_iff (d : Directive P I) (p : P) (now : ℕ) (current : Position I) (i : I) :
    dualRule d p now current i = none ↔
      current i = none ∧ (d.Authoritative p now i → d.wishes i = none) := by
  by_cases gate : d.Authoritative p now i <;> cases old : d.wishes i <;>
    simp [dualRule, gate, old, precedentAutonomy, prefer]

end Decisions

namespace PreferenceWitness

inductive Intervention where
  | invasive | comfort
  deriving DecidableEq

open Intervention Choice

def priorRefusal : Position Intervention := onItem invasive refuse

theorem comfort_and_refusal_have_joint_plan :
    ∃ plan, Honors plan priorRefusal ∧
      Honors plan (sustained (n := 0) (fun _ => onItem comfort accept)) := by
  apply (joint_plan_iff _ _ refuse).mpr
  have stable : sustained (n := 0) (fun _ => onItem comfort accept) = onItem comfort accept := by
    funext i
    simp [sustained]
  rw [stable]
  exact fun conflict => Intervention.noConfusion ((single_item_conflict_iff _ _ _ _).mp conflict).1

/-- One changed response and unanimous acceptance of the same procedure give
different results even when their first observation is identical. -/
theorem transient_and_sustained_conflict :
    let transient := fun t : Fin 2 => onItem invasive (if t = 0 then accept else refuse)
    let stable := fun _ : Fin 2 => onItem invasive accept
    transient 0 = stable 0 ∧ sustained transient invasive = none ∧
      ConflictAt priorRefusal (sustained stable) invasive ∧
      ¬ ∃ plan, Honors plan priorRefusal ∧ Honors plan (sustained stable) := by
  dsimp only
  have conflict : ConflictAt priorRefusal (sustained (n := 0) (fun _ => onItem invasive accept)) invasive :=
    ⟨refuse, accept, rfl, (sustained_iff ..).mpr (fun _ => rfl), by decide⟩
  exact ⟨rfl, by decide, conflict, fun plan => (joint_plan_iff _ _ refuse).mp plan ⟨invasive, conflict⟩⟩

/-- For the issuer, refusal wins this dispute exactly when the instrument has
already been issued and both independent assessments pass. -/
theorem independent_directive_tests (valid applies : Bool) (issued now : ℕ) :
    let d : Directive Unit Intervention := ⟨(), issued, priorRefusal, valid, fun _ => applies⟩
    let current := sustained (n := 0) (fun _ => onItem invasive accept)
    dualRule d () now current invasive =
      some (if issued ≤ now ∧ valid = true ∧ applies = true then refuse else accept) := by
  have stable : sustained (n := 0) (fun _ => onItem invasive accept) invasive = some accept :=
    (sustained_iff ..).mpr fun _ => rfl
  by_cases available : issued ≤ now ∧ valid = true ∧ applies = true <;>
    simp [dualRule, Directive.Authoritative, precedentAutonomy, priorRefusal, onItem, prefer,
      stable, available]

/-- The same bearer accepts at both visits. A valid refusal issued at visit ten
first takes priority at that visit. -/
theorem refusal_at_issuance (stock : Bool) :
    let h := RecallWitness.course stock
    let d : Directive (Bearer RenewalStage) Intervention :=
      ⟨bearerOf (h.stage 10), 10, priorRefusal, true, fun _ => true⟩
    let current := onItem invasive accept
    dualRule d (bearerOf (h.stage 0)) 0 current invasive = some accept ∧
      dualRule d (bearerOf (h.stage 10)) 10 current invasive = some refuse := by
  intro h d current
  constructor
  · rw [dualRule_before_issue d _ (by decide : 0 < 10)]
    rfl
  · have gate := (authority_on_course h d 10 invasive rfl).2 ⟨le_rfl, rfl, rfl⟩
    simpa only [dualRule, ite_eq_left gate] using
      (show precedentAutonomy d.wishes current invasive = some refuse from rfl)

end PreferenceWitness

end DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity
