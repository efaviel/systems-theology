import DDF.Physics.InformationThermodynamicsAndLife
import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
import DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant
import DDF.MindAndLanguage.PredictiveMindAndAttention
import DDF.MindAndLanguage.SemanticsReferenceAndTruth
import DDF.Interop.CategoryTheoreticWorldviewFunctors
import DDF.Interop.FixedPointSelfReferenceAndLimits

/-!
# Living organization, interpretation and interpersonal obligations

A translated signal supplies a real observation to a precision-weighted predictor.
In the chosen units, one window's entropy export is the available attention budget.
An encounter presents an utterance in the presence of a standing offer to exchange
services. Its public record contains the transcript, the predictor on every input
word, and the subject's action and report after every finite history.

The model varies convention, assent and phenomenal onset independently. A count
threshold specifies the model's direct claims. Their agreement with the tone
readout is a theorem. Interpreting those episodes as entitlements requires a
normative premise. Reconstruction depends on what the observer measures.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage

open CategoryTheory
open DDF.Physics.InformationThermodynamicsAndLife
open DDF.MindAndLanguage.SemanticsReferenceAndTruth
open DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
open DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant
  (Occasion Duty OwedTo covenant_perjury_countermodel)
open DDF.MindAndLanguage.PredictiveMindAndAttention
open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
open DDF.Foundations.InformationAndCoding (readout_exists_iff no_readout_of_collision)
open DDF.Interop.CategoryTheoreticWorldviewFunctors (nonReduction_of_object_collision)
open DDF.Interop.FixedPointSelfReferenceAndLimits (omitted_diagonal)

noncomputable section

/-- The same body, entropy trajectory and offer are used throughout an experiment. -/
structure Embodiment where
  organism : Organization
  persists : organism.DifferentialPersistence
  maintains : organism.BoundaryMaintenance
  translate : Bool → Bool
  expression : ∀ w, organism.express w = some (translate (w 0))
  distinctActivity : organism.activity (translate false) ≠ organism.activity (translate true)
  bath : ReservoirFlux
  entropy : ℝ → ℝ
  decreasing : StrictAnti entropy
  balance : ∀ a b, bath.totalChange entropy a b = b - a
  meeting : Occasion Bool Unit Unit
  available : meeting.Felicitous (.covenant () ())

private theorem embodiment_exists : Nonempty Embodiment := by
  obtain ⟨m, hp, hb, hc⟩ := Organization.three_axis_independence true true true
  obtain ⟨tr, he, hd⟩ := hc.mpr rfl
  obtain ⟨f, s, hs, _, hf⟩ := ReservoirFlux.driven_trajectory_witness
  obtain ⟨c, _, _, ha, _⟩ := covenant_perjury_countermodel
  exact ⟨⟨m, hp.mpr rfl, hb.mpr rfl, tr, he, hd, f, s, hs, hf, c, ha⟩⟩

namespace Embodiment

def budget (b : Embodiment) : ℝ := b.bath.entropyExport 0 1

/-- With one unit produced, a strict internal entropy decrease forces export above one. -/
theorem budget_gt_one (b : Embodiment) : 1 < b.budget := by
  have h := b.balance 0 1
  have drop := b.decreasing (show (0 : ℝ) < 1 by norm_num)
  unfold ReservoirFlux.totalChange at h
  unfold budget
  linarith

def signal (b : Embodiment) (w : Fin 2 → Bool) : ℝ :=
  b.organism.activity (b.translate (w 0))

/-- The observation agrees with the activity of the molecule actually expressed. -/
theorem signal_of_expression (b : Embodiment) {w : Fin 2 → Bool} {molecule : Bool}
    (h : b.organism.express w = some molecule) : b.signal w = b.organism.activity molecule := by
  rw [b.expression] at h
  exact congrArg (fun a => (b.organism.activity a : ℝ)) (Option.some.inj h)

def prediction (b : Embodiment) (grant prior : ℝ) (w : Fin 2 → Bool) : ℝ :=
  ratioMean prior (b.signal w) grant

/-- At any positive residual allocation, varying the expressed activity changes
the posterior. At full lock the same two translated signals become indistinguishable. -/
theorem prediction_separation (b : Embodiment) (prior : ℝ) {ε : ℝ}
    (positive : 0 < ε) (within : ε ≤ b.budget) :
    ∃ a : Allocation Channel b.budget, a.grant .threat = b.budget - ε ∧
      b.prediction (a.grant .exploration) prior (fun _ => false) ≠
        b.prediction (a.grant .exploration) prior (fun _ => true) ∧
      ∀ (locked : Allocation Channel b.budget), b.budget ≤ locked.grant .threat →
        ∀ w, b.prediction (locked.grant .exploration) prior w = prior := by
  refine ⟨explorationPlan _ ε positive.le within, rfl, ?_, ?_⟩
  · change (prior + ε * _) / (1 + ε) ≠ (prior + ε * _) / (1 + ε)
    intro equal
    have scaled := (div_left_inj₀ (by linarith : (1 : ℝ) + ε ≠ 0)).mp equal
    have signals := mul_left_cancel₀ positive.ne' (add_left_cancel scaled)
    apply b.distinctActivity
    unfold signal at signals
    exact_mod_cast signals
  · intro locked lock w
    exact locked.no_update_at_full_lock (by decide : Channel.exploration ≠ .threat)
      lock prior (b.signal w)

/-- The reference word produces the larger of the two measured activities. -/
def peakWord (b : Embodiment) : Fin 2 → Bool :=
  if b.signal (fun _ => false) ≤ b.signal (fun _ => true) then fun _ => true else fun _ => false

private theorem peakWord_spec (b : Embodiment) :
    (∀ w, b.signal w ≤ b.signal b.peakWord) ∧ 0 < b.signal b.peakWord := by
  have distinct : b.signal (fun _ => false) ≠ b.signal (fun _ => true) := by
    unfold signal
    exact_mod_cast b.distinctActivity
  have either (w : Fin 2 → Bool) :
      b.signal w = b.signal (fun _ => false) ∨ b.signal w = b.signal (fun _ => true) := by
    cases h : w 0 <;> simp [signal, h]
  have nonneg (w : Fin 2 → Bool) : 0 ≤ b.signal w := Nat.cast_nonneg _
  unfold peakWord
  split <;> rename_i h
  · exact ⟨fun w => (either w).elim (fun e => e.le.trans h) (fun e => e.le),
      (nonneg _).trans_lt (lt_of_le_of_ne h distinct)⟩
  · have larger := lt_of_not_ge h
    exact ⟨fun w => (either w).elim (fun e => e.le) (fun e => e.le.trans larger.le),
      (nonneg _).trans_lt larger⟩

/-- Activity in units of peak measured activity is a valid event rate. -/
def signalRate (b : Embodiment) (w : Fin 2 → Bool) : unitInterval :=
  ⟨b.signal w / b.signal b.peakWord,
    div_nonneg (Nat.cast_nonneg _) b.peakWord_spec.2.le,
    (div_le_one b.peakWord_spec.2).mpr (b.peakWord_spec.1 w)⟩

/-- The conflict uses the translated activity as its calibrated external rate
and the predictor's actual exploration precision as the source of uptake. -/
def observedConflict (b : Embodiment) (a : Allocation Channel b.budget) (prior : unitInterval)
    (w : Fin 2 → Bool) : Conflict :=
  let g := a.grant .exploration
  have hg : 0 ≤ g := a.nonneg _
  { exampleConflict with
    externalRate := b.signalRate w
    prior := prior
    uptake := ⟨g / (1 + g), div_nonneg hg (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩ }

/-- The corrective belief is the pooled prediction. Its Brier score advantage
vanishes at zero exploration and is strict for every positive grant on a prior error. -/
theorem observed_truth_gain (b : Embodiment) (a : Allocation Channel b.budget) (prior : unitInterval)
    (w : Fin 2 → Bool) :
    let c := b.observedConflict a prior w
    let g := a.grant .exploration
    let x := (b.signalRate w : ℝ)
    c.belief .correct = ratioMean prior x g ∧
      c.truthScore .correct - c.truthScore .validate =
        g / (1 + g) * (2 - g / (1 + g)) * (x - prior) ^ 2 ∧
      (c.truthScore .validate < c.truthScore .correct ↔ 0 < g ∧ x ≠ prior) := by
  dsimp only
  have hg := a.nonneg Channel.exploration
  refine ⟨?_, (b.observedConflict a prior w).truth_gain, ?_⟩
  · have move := ratioMean_sub_prior prior (b.signalRate w) hg
    change (prior : ℝ) + a.grant .exploration / (1 + a.grant .exploration) *
      ((b.signalRate w : ℝ) - prior) = _
    linarith only [move]
  · rw [Conflict.truth_improves_iff]
    change (0 < _ / (1 + a.grant .exploration) ∧ (b.signalRate w : ℝ) ≠ prior) ↔ _
    rw [div_pos_iff_of_pos_right (by linarith)]

/-- The peak word and a unit grant realize the two-listener calibration.
Always validating uniquely maximizes approval while losing truth score and repair. -/
def ApprovalTradeoff (b : Embodiment) : Prop :=
  let a := explorationPlan b.budget 1 zero_le_one b.budget_gt_one.le
  let c := b.observedConflict a 0 b.peakWord
  ratioMean c.prior c.externalRate (a.grant .exploration) = c.belief .correct ∧
    (∀ p, IsMaxOn (expected c.approval) Set.univ p ↔ p = 1) ∧
    expected c.approval 1 - expected c.approval 0 = 2 ∧
    expected c.truthScore 0 - expected c.truthScore 1 = 3 / 4 ∧
    expected (c.repairScore (twoListeners c.uptake 1)) 0 -
      expected (c.repairScore (twoListeners c.uptake 1)) 1 = 1 / 2

/-- The original numerical conflict is the peak-word, unit-grant experiment. -/
theorem peak_conflict (b : Embodiment) :
    b.observedConflict (explorationPlan b.budget 1 zero_le_one b.budget_gt_one.le) 0 b.peakWord =
      exampleConflict := by
  have full : b.signalRate b.peakWord = 1 :=
    Subtype.ext (div_self b.peakWord_spec.2.ne')
  let a := explorationPlan b.budget 1 zero_le_one b.budget_gt_one.le
  have uptake : (b.observedConflict a 0 b.peakWord).uptake = exampleConflict.uptake := by
    apply Subtype.ext
    change (1 : ℝ) / (1 + 1) = 1 / 2
    norm_num
  exact congrArg₂ (fun x u => { exampleConflict with externalRate := x, uptake := u }) full uptake

theorem approval_tradeoff (b : Embodiment) : b.ApprovalTradeoff := by
  obtain ⟨opt, gain, truth, repair, _⟩ := two_listener_counterfactual
  simp only [ApprovalTradeoff, peak_conflict]
  exact ⟨by norm_num [explorationPlan, ratioMean, exampleConflict, Conflict.belief, Conflict.message],
    opt, gain, truth, repair⟩

end Embodiment

abbrev Phrase := DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality.Tree Sentence

/-- Compile conjunctions after interpreting each lexical occurrence in its convention. -/
def compile (c : Convention) : Phrase → Sentence :=
  sem ⟨c.interpret, Formula.conj⟩

def meaning (c : Convention) : Phrase → Content :=
  sem ⟨conveyed c, (· ∩ ·)⟩

/-- Truth conditions commute with compilation throughout the entire grammar. -/
theorem meaning_compile (c : Convention) (t : Phrase) :
    sentenceMeaning (compile c t) = meaning c t := by
  apply congrFun (sem_fusion (⟨c.interpret, Formula.conj⟩ : Algebra Sentence Sentence)
    (⟨conveyed c, (· ∩ ·)⟩ : Algebra Sentence Content) sentenceMeaning
    (fun _ => rfl) (fun _ _ => rfl)) t

def repetition (n : ℕ) : Phrase := spine assertion n

/-- Arbitrarily long repetitions preserve the four intensions and their recognition test. -/
theorem repetition_recognition (u v : Use) (n : ℕ) :
    meaning u.convention (repetition n) = conveyed u.convention assertion ∧
    (IntendedRecognition (address v.convention assertion) (meaning u.convention (repetition n)) ↔
      v = u) := by
  have stable : meaning u.convention (repetition n) = conveyed u.convention assertion := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change meaning u.convention (repetition n) ∩ conveyed u.convention assertion = _
      rw [ih, Set.inter_self]
  exact ⟨stable, stable ▸ recognize_use_iff v u⟩

/-- Institutionally, the same reciprocal offer can receive or lack assent. -/
def register (b : Embodiment) (accept : Bool) : Multiset (Duty Bool Unit) :=
  (b.meeting.withAcceptance accept).update (.covenant () ()) 0

def outward (b : Embodiment) : Duty Bool Unit := ⟨b.meeting.speaker, b.meeting.hearer, ()⟩
def returning (b : Embodiment) : Duty Bool Unit := ⟨b.meeting.hearer, b.meeting.speaker, ()⟩

/-- Both directed multiplicities detect acceptance, with the same parties and terms. -/
theorem reciprocal_counts (b : Embodiment) (accept : Bool) :
    (register b accept).count (outward b) = accept.toNat ∧
      (register b accept).count (returning b) = accept.toNat := by
  classical
  cases accept with
  | false =>
    have blocked : ¬ (b.meeting.withAcceptance false).Felicitous (.covenant () ()) := by
      intro h
      have assent := h.licensed.2.2.assent
      simp [DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant.Occasion.withAcceptance] at assent
    simp [register, DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant.Occasion.update, blocked]
  | true =>
    have yes : b.meeting.withAcceptance true = b.meeting := by
      simp [DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant.Occasion.withAcceptance]
    obtain ⟨_, hd, he, _⟩ := b.meeting.covenant_counts 0 () () b.available
    simpa [register, yes, outward, returning] using And.intro hd he

def owes (b : Embodiment) (accept : Bool) : Prop :=
  OwedTo (register b accept) b.meeting.speaker b.meeting.hearer ()

theorem owes_iff (b : Embodiment) (accept : Bool) : owes b accept ↔ accept = true := by
  change outward b ∈ register b accept ↔ _
  rw [← Multiset.count_pos, (reciprocal_counts b accept).1]
  cases accept <;> decide

/-- The enabled patient first experiences a tone at count one. The disabled
patient has no onset. Both report the count, including at the initial state. -/
def patient (present : Bool) : Subject ℕ ℕ Bool ℕ ℕ :=
  counterAfter id (if present then some 1 else none) (fun n => (n : ℝ) - 1)

/-- All histories report the precise counter. Only the present subject has standing. -/
theorem patient_spec (p : Bool) :
    (patient p).ClaimsOnPresence ∧
      (∀ h, ((patient p).machine.profile h).2 = (patient p).machine.state h) ∧
      ((patient p).HasStanding ↔ p = true) := by
  have spec := counterAfter_spec (id : ℕ → ℕ) (if p then some 1 else none)
    (fun n => (n : ℝ) - 1)
  exact ⟨spec.1, fun _ => rfl, spec.2.trans (by cases p <;> decide)⟩

/-- If the ethical rule grants entitlement exactly for experienced episodes,
some reachable episode is entitled precisely when the onset is enabled. -/
theorem patient_entitlement_iff (p : Bool) (entitled : List ℕ → Prop)
    (rule : ∀ h, entitled h ↔ ∃ v, (patient p).qualia ((patient p).machine.state h) = some v) :
    (∃ h, entitled h) ↔ p = true := by
  rw [← (patient_spec p).2.2]
  exact exists_congr fun h => (rule h).trans ((patient_spec p).1 h).symm

structure Setting where
  use : Use
  accept : Bool
  present : Bool
  deriving DecidableEq

structure PublicRecord where
  transcript : Evidence
  forecast : (Fin 2 → Bool) → ℝ
  behavior : List ℕ → Bool × ℕ

/-- The protocol fixes the transcript, forecast and action. Its report channel
can measure a different quantity at the same internal count. -/
def observeWith (monitor : Setting → ℕ → ℕ) (b : Embodiment) (corpus : List Sentence)
    (t : Phrase) (k : Setting) : PublicRecord :=
  ⟨(⟨worldModel (fun _ => true), corpus, compile .literal t⟩ : Situation).evidence,
    b.prediction 1 0, { (patient k.present).machine with monitor := monitor k }.profile⟩

def observe := observeWith (fun k => (patient k.present).machine.monitor)

/-- The ordinary count monitor gives identical records at a fixed phrase. -/
theorem observe_eq (b : Embodiment) (corpus : List Sentence) (t : Phrase) (k l : Setting) :
    observe b corpus t k = observe b corpus t l := rfl

/-- A monitor of tone presence classifies standing from the report after input
one. Both patients have the same count and action at this probe. -/
theorem tone_report_recovers_standing (b : Embodiment) (corpus : List Sentence)
    (t : Phrase) (k : Setting) :
    let view := observeWith (fun s n => ((patient s.present).qualia n).isSome.toNat) b corpus t
    ((view k).behavior [1]).2 = 1 ↔ (patient k.present).HasStanding := by
  rw [(patient_spec k.present).2.2]
  change ((patient k.present).qualia 1).isSome.toNat = 1 ↔ k.present = true
  cases k.present <;> decide

structure Reading where
  intention : Content
  duties : Multiset (Duty Bool Unit)
  standing : Prop

def readingAt (b : Embodiment) (t : Phrase) (k : Setting) : Reading :=
  ⟨meaning k.use.convention t, register b k.accept, (patient k.present).HasStanding⟩

/-- On a repeated utterance, the three readings jointly distinguish every setting. -/
theorem reading_injective (b : Embodiment) (n : ℕ) :
    Function.Injective (readingAt b (repetition n)) := by
  rintro ⟨u, a, p⟩ ⟨v, d, q⟩ eq
  have intent := congrArg Reading.intention eq
  change meaning u.convention (repetition n) = meaning v.convention (repetition n) at intent
  rw [(repetition_recognition u u n).1, (repetition_recognition v v n).1] at intent
  have uses := four_distinct_intentions intent
  have debts := congrArg (fun r => r.duties.count (outward b)) eq
  change (register b a).count _ = (register b d).count _ at debts
  rw [(reciprocal_counts b a).1, (reciprocal_counts b d).1] at debts
  have duty : a = d := by cases a <;> cases d <;> simp_all
  have stand := Iff.of_eq (congrArg Reading.standing eq)
  change (patient p).HasStanding ↔ (patient q).HasStanding at stand
  rw [(patient_spec p).2.2, (patient_spec q).2.2] at stand
  have presence : p = q := by cases p <;> cases q <;> simp_all
  cases uses
  cases duty
  cases presence
  rfl

/-- For each consistent finite sample there is a grammar whose readouts agree on the
sample and realize every contextual reading on the same infinite family of unseen phrases. -/
def FiniteLearningAmbiguity (b : Embodiment) : Prop :=
  ∀ (s : Corpus Sentence Reading), Consistent s →
    ∃ (Q : Type) (_ : Fintype Q) (grammar : Algebra Sentence Q) (label : Setting → Q → Reading),
      Fintype.card Q = (DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality.dictionary s).card + 1 ∧
      (∀ k, Fits s (label k ∘ sem grammar)) ∧
      ∀ i, (∀ k, label k (sem grammar (novel s assertion i)) =
        readingAt b (novel s assertion i) k) ∧
        Function.Injective (fun k => label k (sem grammar (novel s assertion i)))

theorem finite_learning_ambiguity (b : Embodiment) : FiniteLearningAmbiguity b := by
  intro s consistent
  obtain ⟨Q, finite, grammar, output, size, fits⟩ := finite_state_realization s consistent assertion
  let base := readingAt b (repetition 0)
  refine ⟨Q, finite, grammar, fun k => output (base k), size, fun k => (fits (base k)).1, ?_⟩
  intro i
  have labels (k : Setting) := (fits (base k)).2 i
  constructor
  · intro k
    refine (labels k).trans ?_
    change readingAt b (repetition 0) k = readingAt b (repetition (frontier s + i + 1)) k
    unfold readingAt
    rw [(repetition_recognition k.use k.use 0).1,
      (repetition_recognition k.use k.use (frontier s + i + 1)).1]
  · intro k l same
    exact reading_injective b 0 ((labels k).symm.trans (same.trans (labels l)))

/-- Append the interpreted assertion to a fresh compound of reflexive equalities. -/
def freshUtterance (s : Corpus Sentence Reading) (i : ℕ) (u : Use) : Phrase :=
  .join (novel s (.equal subject subject) i) (.word (u.convention.interpret assertion))

/-- Beyond any finite sample, each length admits four distinct denotations.
Recognition tests the compiled utterance with all its conjuncts. -/
theorem fresh_utterance_recognition (s : Corpus Sentence Reading) (i : ℕ) (u v : Use) :
    let t := freshUtterance s i u
    (∀ y, (t, y) ∉ s) ∧ meaning .literal t = conveyed u.convention assertion ∧
      (IntendedRecognition (address .literal (compile .literal t)) (conveyed v.convention assertion) ↔
        v = u) := by
  have neutral (n : ℕ) : meaning .literal (spine (.equal subject subject) n) = Set.univ := by
    induction n with
    | zero => exact Set.eq_univ_of_forall fun _ => rfl
    | succ n ih =>
      change meaning .literal (spine (.equal subject subject) n) ∩ _ = _
      rw [ih, Set.univ_inter]
      exact Set.eq_univ_of_forall fun _ => rfl
  have denotation : meaning .literal (freshUtterance s i u) = conveyed u.convention assertion := by
    change meaning .literal (spine _ (frontier s + i + 1)) ∩ conveyed u.convention assertion = _
    rw [neutral, Set.univ_inter]
  refine ⟨?_, denotation, ?_⟩
  · intro y member
    have bound := Finset.le_sup (f := fun p : Phrase × Reading => sem (counting Sentence) p.1) member
    change sem (counting Sentence) (novel s (.equal subject subject) i) + 1 ≤ frontier s at bound
    rw [novel_leaf_count] at bound
    omega
  · rw [address_recognition_iff]
    change conveyed v.convention assertion = sentenceMeaning (compile .literal _) ↔ _
    rw [meaning_compile, denotation]
    exact four_distinct_intentions.eq_iff

/-- A target has a decoder on the observer's range exactly when settings
that the observer cannot distinguish agree on the target. -/
theorem observer_recovery_iff {View Value : Type*} (view : Setting → View) (target : Setting → Value) :
    (∃ decode : Set.range view → Value, ∀ k, decode ⟨view k, k, rfl⟩ = target k) ↔
      ∀ k l, view k = view l → target k = target l :=
  readout_exists_iff view target

/-- A supplementary cue recovers all readings on the observed range exactly when
it distinguishes all four uses and both values of each independent binary choice. -/
theorem recovery_iff {Cue : Type*} (b : Embodiment) (corpus : List Sentence) (n : ℕ)
    (cue : Setting → Cue) :
    let view := fun k => (observe b corpus (repetition n) k, cue k)
    (∃ decode : Set.range view → Reading,
      ∀ k, decode ⟨view k, k, rfl⟩ = readingAt b (repetition n) k) ↔ Function.Injective cue := by
  dsimp only
  rw [observer_recovery_iff]
  constructor
  · intro consistent x y same
    exact reading_injective b n (consistent x y (Prod.ext (observe_eq ..) same))
  · intro separates x y same
    exact congrArg _ (separates (congrArg Prod.snd same))

/-- Each failure persists after the other two contextual coordinates have been fixed. -/
structure IndependentLimits (b : Embodiment) (corpus : List Sentence) (n : ℕ) : Prop where
  intention : ∀ a p, ¬ ∃ f : PublicRecord → Content, ∀ u : Use,
    f (observe b corpus (repetition n) ⟨u, a, p⟩) = meaning u.convention (repetition n)
  covenant : ∀ u p, ¬ ∃ f : PublicRecord → Prop, ∀ a : Bool,
    f (observe b corpus (repetition n) ⟨u, a, p⟩) ↔ owes b a
  phenomenal : ∀ u a, ¬ ∃ f : PublicRecord → Prop, ∀ p : Bool,
    f (observe b corpus (repetition n) ⟨u, a, p⟩) ↔ (patient p).HasStanding

theorem independent_limits (b : Embodiment) (corpus : List Sentence) (n : ℕ) :
    IndependentLimits b corpus n := by
  constructor
  · intro a p
    apply no_readout_of_collision (x := Use.literal) (y := Use.ironic) rfl
    intro h
    rw [(repetition_recognition .literal .literal n).1,
      (repetition_recognition .ironic .ironic n).1] at h
    exact (by decide : Use.literal ≠ .ironic) (four_distinct_intentions h)
  · rintro u p ⟨f, h⟩
    have same := (h false).mp ((h true).mpr ((owes_iff b true).mpr rfl))
    exact Bool.noConfusion ((owes_iff b false).mp same)
  · rintro u a ⟨f, h⟩
    have same := (h false).mp ((h true).mpr ((patient_spec true).2.2.mpr rfl))
    exact Bool.noConfusion ((patient_spec false).2.2.mp same)

/-- Even if assent varies only with the phrase, a phrase-indexed table of public
classifiers misses a possible covenant policy on every matching index. -/
theorem omitted_covenant_policy (b : Embodiment) (corpus : List Sentence)
    (table : Phrase → PublicRecord → Bool) :
    ∃ assent : Phrase → Bool, ∀ t,
      (table t (observe b corpus t ⟨.literal, assent t, true⟩) = true ↔ ¬ owes b (assent t)) := by
  let record := fun t => observe b corpus t ⟨.literal, true, true⟩
  obtain ⟨assent, misses⟩ := omitted_diagonal (fun s t => table s (record t)) Bool.not
    (fun v => by cases v <;> decide)
  refine ⟨assent, fun t => ?_⟩
  rw [owes_iff]
  change table t (record t) = true ↔ ¬ assent t = true
  have diff := misses t
  change assent t ≠ table t (record t) at diff
  exact (show ∀ a d : Bool, a ≠ d → (d = true ↔ ¬ a = true) by decide) _ _ diff

/-- Objects remember the actual reading of a phrase. Different settings inducing
the same reading at that phrase give the same object. -/
def EncounterObject (b : Embodiment) :=
  {e : Phrase × Reading // ∃ k, readingAt b e.1 k = e.2}

def encounter (b : Embodiment) (t : Phrase) (k : Setting) : EncounterObject b :=
  ⟨(t, readingAt b t k), k, rfl⟩

/-- Observation descends to realized readings since every representative has
the same public profile at a fixed phrase. The corpus is held fixed. -/
def publicFunctor (b : Embodiment) (corpus : List Sentence) :
    Discrete (EncounterObject b) ⥤ Discrete PublicRecord :=
  Discrete.functor fun e => Discrete.mk (observe b corpus e.val.1 e.property.choose)

def NoPublicReconstruction (b : Embodiment) (corpus : List Sentence) : Prop :=
  ∀ R : Discrete PublicRecord ⥤ Discrete (EncounterObject b),
    ¬ ∀ x, Nonempty (R.obj ((publicFunctor b corpus).obj x) ≅ x)

theorem categorical_limit (b : Embodiment) (corpus : List Sentence) :
    NoPublicReconstruction b corpus := by
  intro R
  apply nonReduction_of_object_collision (publicFunctor b corpus) _ R
  let x := encounter b (repetition 0) ⟨.literal, true, true⟩
  let y := encounter b (repetition 0) ⟨.ironic, false, false⟩
  refine ⟨Discrete.mk x, Discrete.mk y, ⟨Iso.refl _⟩, ?_⟩
  rintro ⟨i⟩
  have same := congrArg (fun e : EncounterObject b => e.val.2) (Discrete.eq_of_hom i.hom)
  have settings := reading_injective b 0 same
  exact Bool.noConfusion (congrArg Setting.accept settings)

/-- One living realization supports compositional truth, selective prediction,
reciprocal issue and presence-based standing. Every transcript length in the
repetition family has independent collisions even for the complete public record. -/
theorem EmbodiedMindLanguageArchitecture :
    ∃ b : Embodiment, b.ApprovalTradeoff ∧
      (∀ prior ε : ℝ, 0 < ε → ε ≤ b.budget →
        ∃ a : Allocation Channel b.budget, a.grant .threat = b.budget - ε ∧
          b.prediction (a.grant .exploration) prior (fun _ => false) ≠
            b.prediction (a.grant .exploration) prior (fun _ => true)) ∧
      (∀ c t, sentenceMeaning (compile c t) = meaning c t) ∧ FiniteLearningAmbiguity b ∧
      (∀ n, ∃ k : Setting,
        IntendedRecognition (address k.use.convention assertion)
          (readingAt b (repetition n) k).intention ∧
        (readingAt b (repetition n) k).duties.count (outward b) = 1 ∧
        (readingAt b (repetition n) k).duties.count (returning b) = 1 ∧
        (patient k.present).ClaimsOnPresence ∧ (readingAt b (repetition n) k).standing) ∧
      (∀ corpus n, IndependentLimits b corpus n) ∧
      ∀ corpus, NoPublicReconstruction b corpus := by
  obtain ⟨b⟩ := embodiment_exists
  refine ⟨b, b.approval_tradeoff, ?_, meaning_compile, finite_learning_ambiguity b, ?_,
    independent_limits b, categorical_limit b⟩
  · intro prior ε pos bound
    obtain ⟨a, lock, diff, _⟩ := b.prediction_separation prior pos bound
    exact ⟨a, lock, diff⟩
  · intro n
    exact ⟨⟨.literal, true, true⟩, (repetition_recognition .literal .literal n).2.mpr rfl,
      (reciprocal_counts b true).1, (reciprocal_counts b true).2, (patient_spec true).1,
      (patient_spec true).2.2.mpr rfl⟩

end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let localDecls := (← getEnv).constants.map₂.toList
  unless localDecls.any (fun (n, _) => n == ``EmbodiedMindLanguageArchitecture) do
    throwError "Missing architecture theorem in dependency check"
  for (name, info) in localDecls do
    if let .thmInfo _ := info then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do throwError "{name} depends on {dep}"

end DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage
