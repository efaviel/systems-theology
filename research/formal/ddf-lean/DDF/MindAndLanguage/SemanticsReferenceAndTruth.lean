import DDF.Foundations.InformationAndCoding
import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic

/-!
# Syntax, reference, truth, and speaker meaning

Terms and formulas use de Bruijn indices. The index counts the variables in
scope, so a sentence can be evaluated without assigning any free variables.
A public transcript records words and their transitions. An interpretation
supplies the objects those words designate. A speaker's purpose concerns
what a hearer should recognize in using a sentence on a particular occasion.
-/

namespace DDF.MindAndLanguage.SemanticsReferenceAndTruth

open DDF.Foundations.InformationAndCoding
open DDF.Reality.TruthEncounterAndEpistemicLight (ObjectiveTruth)

inductive Quality where
  | bright | perceptive | ready
  deriving DecidableEq, Repr

instance : Fintype Quality where
  elems := {.bright, .perceptive, .ready}
  complete q := by cases q <;> decide

inductive Expr : ℕ → Type where
  | var {n} (i : Fin n) : Expr n
  | name {n} (label : Bool) : Expr n
  | next {n} (term : Expr n) : Expr n
  deriving DecidableEq, Repr

inductive Formula : ℕ → Type where
  | pred {n} (q : Quality) (t : Expr n) : Formula n
  | equal {n} (s t : Expr n) : Formula n
  | falsum {n} : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | impl {n} (p q : Formula n) : Formula n
  | all {n} (body : Formula (n + 1)) : Formula n
  deriving DecidableEq, Repr

abbrev Sentence := Formula 0

structure Model (Value : Type*) where
  designate : Bool → Value
  successor : Value → Value
  extension : Quality → Set Value

variable {V W : Type*} {n m : ℕ}

def denote (M : Model V) (ρ : Fin n → V) : Expr n → V
  | .var i => ρ i
  | .name b => M.designate b
  | .next t => M.successor (denote M ρ t)

def Satisfies (M : Model V) {n : ℕ} (ρ : Fin n → V) : Formula n → Prop
  | .pred q t => denote M ρ t ∈ M.extension q
  | .equal s t => denote M ρ s = denote M ρ t
  | .falsum => False
  | .conj p q => Satisfies M ρ p ∧ Satisfies M ρ q
  | .impl p q => Satisfies M ρ p → Satisfies M ρ q
  | .all p => ∀ a : V, Satisfies M (Fin.cons a ρ) p

def eval (M : Model V) : Expr 0 → V := denote M Fin.elim0

def Truth (M : Model V) : Sentence → Prop := Satisfies M Fin.elim0

/-- The intension of a sentence across a given family of possible worlds. -/
def content {World : Type*} (models : World → Model V) (p : Sentence) : Set World :=
  {w | Truth (models w) p}

/-! ## Substitution and natural deduction -/

def Expr.subst (σ : Fin n → Expr m) : Expr n → Expr m
  | .var i => σ i
  | .name b => .name b
  | .next t => .next (t.subst σ)

theorem denote_subst (M : Model V) (ρ : Fin m → V) (σ : Fin n → Expr m) (t : Expr n) :
    denote M ρ (t.subst σ) = denote M (fun i => denote M ρ (σ i)) t := by
  induction t with
  | var | name => rfl
  | next t ih => exact congrArg M.successor ih

/-- Under a binder the new variable stays at zero and each old index shifts. -/
def liftSub (σ : Fin n → Expr m) : Fin (n + 1) → Expr (m + 1) :=
  Fin.cons (.var 0) (fun i => (σ i).subst (fun j => .var j.succ))

def Formula.subst {n m : ℕ} (σ : Fin n → Expr m) : Formula n → Formula m
  | .pred q t => .pred q (t.subst σ)
  | .equal s t => .equal (s.subst σ) (t.subst σ)
  | .falsum => .falsum
  | .conj p q => .conj (p.subst σ) (q.subst σ)
  | .impl p q => .impl (p.subst σ) (q.subst σ)
  | .all p => .all (p.subst (liftSub σ))

private theorem denote_liftSub (M : Model V) (ρ : Fin m → V) (σ : Fin n → Expr m) (a : V) :
    (fun i => denote M (Fin.cons a ρ) (liftSub σ i)) =
      Fin.cons a (fun i => denote M ρ (σ i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [liftSub, Fin.cons_succ, denote_subst, denote]

theorem satisfies_subst (M : Model V) (p : Formula n) (σ : Fin n → Expr m) (ρ : Fin m → V) :
    Satisfies M ρ (p.subst σ) ↔ Satisfies M (fun i => denote M ρ (σ i)) p := by
  induction p generalizing m with
  | pred | equal => simp only [Formula.subst, Satisfies, denote_subst]
  | falsum => rfl
  | conj p q ihp ihq => exact and_congr (ihp σ ρ) (ihq σ ρ)
  | impl p q ihp ihq => exact imp_congr (ihp σ ρ) (ihq σ ρ)
  | all p ih =>
    apply forall_congr'
    intro a
    exact (ih (liftSub σ) (Fin.cons a ρ)).trans (by rw [denote_liftSub])

def Formula.weaken (p : Formula n) : Formula (n + 1) :=
  p.subst (fun i => .var i.succ)

def Formula.instantiate (p : Formula (n + 1)) (t : Expr n) : Formula n :=
  p.subst (Fin.cons t Expr.var)

theorem satisfies_instantiate (M : Model V) (ρ : Fin n → V) (p : Formula (n + 1)) (t : Expr n) :
    Satisfies M ρ (p.instantiate t) ↔ Satisfies M (Fin.cons (denote M ρ t) ρ) p := by
  apply (satisfies_subst M p _ ρ).trans
  have h : (fun i => denote M ρ ((Fin.cons t Expr.var : Fin (n + 1) → Expr n) i)) =
      Fin.cons (denote M ρ t) ρ := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [h]

/-- The universal introduction rule shifts every open assumption past the
fresh variable. Equality elimination substitutes equals into any formula. -/
inductive Derives : {n : ℕ} → List (Formula n) → Formula n → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives Γ p
  | pair {Γ p q} : Derives Γ p → Derives Γ q → Derives Γ (.conj p q)
  | left {Γ p q} : Derives Γ (.conj p q) → Derives Γ p
  | right {Γ p q} : Derives Γ (.conj p q) → Derives Γ q
  | introImp {Γ p q} : Derives (p :: Γ) q → Derives Γ (.impl p q)
  | applyImp {Γ p q} : Derives Γ (.impl p q) → Derives Γ p → Derives Γ q
  | absurd {Γ p} : Derives Γ .falsum → Derives Γ p
  | reflexive {Γ t} : Derives Γ (.equal t t)
  | replace {n Γ s t} (p : Formula (n + 1)) :
      Derives Γ (.equal s t) → Derives Γ (p.instantiate s) → Derives Γ (p.instantiate t)
  | generalize {Γ p} : Derives (Γ.map Formula.weaken) p → Derives Γ (.all p)
  | specialize {n Γ p} (t : Expr n) : Derives Γ (.all p) → Derives Γ (p.instantiate t)

theorem derivation_sound {Γ : List (Formula n)} {p : Formula n} (d : Derives Γ p) (M : Model V) :
    ∀ ρ : Fin n → V, (∀ q ∈ Γ, Satisfies M ρ q) → Satisfies M ρ p := by
  induction d with
  | hyp h => exact fun ρ hs => hs _ h
  | pair _ _ ih₁ ih₂ => exact fun ρ hs => ⟨ih₁ ρ hs, ih₂ ρ hs⟩
  | left _ ih => exact fun ρ hs => (ih ρ hs).1
  | right _ ih => exact fun ρ hs => (ih ρ hs).2
  | introImp _ ih =>
    intro ρ hs hp
    apply ih ρ
    intro q hq
    obtain rfl | hq := List.mem_cons.mp hq
    · exact hp
    · exact hs q hq
  | applyImp _ _ ih₁ ih₂ => exact fun ρ hs => ih₁ ρ hs (ih₂ ρ hs)
  | absurd _ ih => exact fun ρ hs => (ih ρ hs).elim
  | reflexive => exact fun _ _ => rfl
  | replace p _ _ ihEq ihBody =>
    intro ρ hs
    apply (satisfies_instantiate M ρ p _).2
    have heq : denote M ρ _ = denote M ρ _ := ihEq ρ hs
    rw [← heq]
    exact (satisfies_instantiate M ρ p _).1 (ihBody ρ hs)
  | generalize _ ih =>
    intro ρ hs a
    apply ih (Fin.cons a ρ)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (satisfies_subst M p _ _).2 (hs p hp)
  | specialize t _ ih => exact fun ρ hs => (satisfies_instantiate M ρ _ t).2 (ih ρ hs _)

/-- A derivation with a bound variable, an arbitrary term, and a discharged assumption. -/
theorem universal_instance (q : Quality) (t : Expr n) :
    Derives [] (.impl (.all (.pred q (.var 0))) (.pred q t)) := by
  apply Derives.introImp
  exact Derives.specialize (p := .pred q (.var 0)) t (.hyp List.mem_cons_self)

/-! ## Relabelling the domain -/

def Model.transport (M : Model V) (e : V ≃ W) : Model W where
  designate b := e (M.designate b)
  successor w := e (M.successor (e.symm w))
  extension q := e.symm ⁻¹' M.extension q

theorem denote_transport (M : Model V) (e : V ≃ W) (ρ : Fin n → V) (t : Expr n) :
    denote (M.transport e) (e ∘ ρ) t = e (denote M ρ t) := by
  induction t with
  | var | name => rfl
  | next t ih =>
    change e (M.successor (e.symm (denote (M.transport e) (e ∘ ρ) t))) = _
    rw [ih, e.symm_apply_apply]
    rfl

theorem satisfies_transport (M : Model V) (e : V ≃ W) (p : Formula n) (ρ : Fin n → V) :
    Satisfies (M.transport e) (e ∘ ρ) p ↔ Satisfies M ρ p := by
  induction p with
  | pred q t =>
    change e.symm (denote (M.transport e) (e ∘ ρ) t) ∈ M.extension q ↔ _
    rw [denote_transport, e.symm_apply_apply]
    rfl
  | equal => simp [Satisfies, denote_transport]
  | falsum => rfl
  | conj p q ihp ihq => exact and_congr (ihp ρ) (ihq ρ)
  | impl p q ihp ihq => exact imp_congr (ihp ρ) (ihq ρ)
  | all p ih =>
    have atPoint (v : V) : Satisfies (M.transport e) (Fin.cons (e v) (e ∘ ρ)) p ↔
        Satisfies M (Fin.cons v ρ) p := by
      have env : Fin.cons (e v) (e ∘ ρ) = e ∘ Fin.cons v ρ := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [env]
      exact ih _
    exact ⟨fun h v => (atPoint v).1 (h (e v)), fun h w => by
      obtain ⟨v, rfl⟩ := e.surjective w
      exact (atPoint v).2 (h v)⟩

theorem truth_transport (M : Model V) (e : V ≃ W) (p : Sentence) :
    Truth (M.transport e) p ↔ Truth M p := by
  have env : (Fin.elim0 : Fin 0 → W) = e ∘ (Fin.elim0 : Fin 0 → V) :=
    funext fun i => i.elim0
  unfold Truth
  rw [env]
  exact satisfies_transport M e p _

/-! ## The public corpus and the interpretation of its names -/

inductive Token where
  | name (b : Bool) | zero | tick | var | next | pred (q : Quality)
  | equal | falsum | conj | impl | all
  deriving DecidableEq, Repr

/-- Indices are written in unary so that the token alphabet remains finite. -/
def Expr.tokens : Expr n → List Token
  | .var i => .var :: (List.replicate i.val .tick ++ [.zero])
  | .name b => [.name b]
  | .next t => .next :: t.tokens

def Formula.tokens {n : ℕ} : Formula n → List Token
  | .pred q t => .pred q :: t.tokens
  | .equal s t => .equal :: (s.tokens ++ t.tokens)
  | .falsum => [.falsum]
  | .conj p q => .conj :: (p.tokens ++ q.tokens)
  | .impl p q => .impl :: (p.tokens ++ q.tokens)
  | .all p => .all :: p.tokens

/-- Adjacent pairs are counted inside utterances. Sentence boundaries contribute no pair. -/
def transitionCounts (words : List (List Token)) : Matrix Token Token ℕ :=
  let edges := words.flatMap fun line => line.zip line.tail
  fun a b => edges.count (a, b)

/-- Pooling two corpora adds their transition matrices, even when the last
token of the first corpus could start a pair with the first token of the second. -/
theorem transitionCounts_append (xs ys : List (List Token)) :
    transitionCounts (xs ++ ys) = transitionCounts xs + transitionCounts ys := by
  ext a b
  change transitionCounts (xs ++ ys) a b = transitionCounts xs a b + transitionCounts ys a b
  simp only [transitionCounts, List.flatMap_append, List.count_append]

structure Evidence where
  corpus : List (List Token)
  utterance : List Token
  transitions : Matrix Token Token ℕ

structure Situation where
  model : Model Bool
  corpus : List Sentence
  utterance : Sentence

def Situation.evidence (s : Situation) : Evidence :=
  let words := s.corpus.map Formula.tokens
  ⟨words, s.utterance.tokens, transitionCounts words⟩

/-- An observer checks a public name against an independently identified object.
The object stays fixed when the interpretation is relabelled. -/
structure GroundingProbe (V : Type*) where
  label : Bool
  anchor : V

def GroundingProbe.read [DecidableEq V] (g : GroundingProbe V) (M : Model V) : Bool :=
  decide (M.designate g.label = g.anchor)

/-- A permutation preserves this instrument in every interpretation exactly
when it fixes the external object. A name designating the anchor tests necessity. -/
theorem GroundingProbe.preserves_read_iff [DecidableEq V] (g : GroundingProbe V) (e : V ≃ V) :
    (∀ M : Model V, g.read (M.transport e) = g.read M) ↔ e g.anchor = g.anchor := by
  constructor
  · intro h
    let M : Model V := ⟨fun _ => g.anchor, id, fun _ => ∅⟩
    have hit := h M
    simpa [GroundingProbe.read, Model.transport, M] using hit
  · intro fixed M
    have same : e (M.designate g.label) = g.anchor ↔ M.designate g.label = g.anchor := by
      conv_lhs => rw [← fixed]
      exact e.injective.eq_iff
    simp only [GroundingProbe.read, Model.transport, same]

def Situation.groundedEvidence (s : Situation) (g : GroundingProbe Bool) : Evidence × Bool :=
  (s.evidence, g.read s.model)

def subject : Expr 0 := .name true

def assertion : Sentence := .pred .bright subject

/-- Two bijective dictionaries. Both keep the physical standard of brightness fixed. -/
def dictionary (direct : Bool) : Model Bool where
  designate b := if direct then b else !b
  successor := Bool.not
  extension _ := {true}

def reading (corpus : List Sentence) (direct : Bool) : Situation :=
  ⟨dictionary direct, corpus, assertion⟩

/-- On a two-object domain the positive and negative readings each identify
the referent. In either dictionary this also decides the brightness assertion. -/
theorem grounded_recovers_subject (s : Situation) :
    (s.groundedEvidence ⟨true, true⟩).2 = eval s.model subject := by
  change decide (s.model.designate true = true) = s.model.designate true
  cases s.model.designate true <;> rfl

theorem grounded_classifies_dictionary_assertion (corpus : List Sentence) (direct : Bool) :
    ((reading corpus direct).groundedEvidence ⟨true, true⟩).2 = true ↔
      Truth (dictionary direct) assertion := by
  rw [grounded_recovers_subject]
  cases direct <;> rfl

/-- Even a transcript with repeated transitions and a falsehood as a separate utterance
can arise under either dictionary. No transition crosses the sentence boundary. -/
theorem sample_counts :
    let table := ((reading [assertion, .falsum, assertion] true).evidence).transitions
    table (.pred .bright) (.name true) = 2 ∧ table (.name true) .falsum = 0 := by
  decide

/-- Holding the predicate fixed separates truth. Transporting that predicate
as well changes the referent while preserving the truth of every sentence. -/
theorem reference_and_truth (corpus : List Sentence) :
    let a := reading corpus true
    let b := reading corpus false
    let swap := Equiv.swap true false
    a.evidence = b.evidence ∧ a.model ≠ b.model ∧
      eval a.model subject ≠ eval b.model subject ∧
      Truth a.model assertion ∧ ¬ Truth b.model assertion ∧
      eval (a.model.transport swap) subject = eval b.model subject ∧
      (∀ p, Truth (a.model.transport swap) p ↔ Truth a.model p) := by
  dsimp only
  exact ⟨rfl, fun h => Bool.noConfusion (congrArg (fun M => eval M subject) h),
    Bool.noConfusion, rfl, Bool.noConfusion, Equiv.swap_apply_left true false,
    truth_transport _ _⟩

/-- Both the atomic sentence and its negation have countermodels. -/
theorem assertion_independent :
    ¬ Derives [] assertion ∧ ¬ Derives [] (.impl assertion .falsum) := by
  obtain ⟨_, _, _, yes, no, _⟩ := reference_and_truth []
  exact ⟨fun d => no (derivation_sound d _ Fin.elim0 (by simp)),
    fun d => derivation_sound d _ Fin.elim0 (by simp) yes⟩

theorem no_transcript_truth_classifier :
    ¬ ∃ classify : Evidence → Prop, ∀ s : Situation,
      classify s.evidence ↔ ObjectiveTruth s.model (content id s.utterance) := by
  rintro ⟨classify, correct⟩
  obtain ⟨obs, _, _, yes, no, _⟩ := reference_and_truth []
  apply no
  apply (correct (reading [] false)).1
  exact obs ▸ (correct (reading [] true)).2 yes

/-- The public transcript together with the *entire* set of true sentences
still cannot select a named object across isomorphic interpretations. -/
theorem no_reference_from_complete_theory (corpus : List Sentence) :
    ¬ ∃ locate : Evidence × Set Sentence → Bool, ∀ M : Model Bool,
      locate (Situation.evidence ⟨M, corpus, assertion⟩, {p | Truth M p}) = eval M subject := by
  let a := (reading corpus true).model
  let b := a.transport (Equiv.swap true false)
  obtain ⟨_, _, diff, _, _, moved, invariant⟩ := reference_and_truth corpus
  have sameTheory : {p | Truth b p} = {p | Truth a p} := Set.ext invariant
  apply no_readout_of_collision
    (observe := fun M : Model Bool => (Situation.evidence ⟨M, corpus, assertion⟩, {p | Truth M p}))
    (target := fun M => eval M subject) (x := b) (y := a)
  · exact Prod.ext rfl sameTheory
  · exact fun h => diff (h.symm.trans moved)

/-- The external probe distinguishes the very pair that agrees on every
sentence and on every token of the corpus. -/
theorem grounding_distinguishes_swap (corpus : List Sentence) :
    let a := reading corpus true
    let b := {a with model := a.model.transport (Equiv.swap true false)}
    a.evidence = b.evidence ∧ (∀ p, Truth b.model p ↔ Truth a.model p) ∧
      a.groundedEvidence ⟨true, true⟩ ≠ b.groundedEvidence ⟨true, true⟩ := by
  intro a b
  obtain ⟨_, _, different, _, _, moved, invariant⟩ := reference_and_truth corpus
  refine ⟨rfl, invariant, ?_⟩
  intro same
  have equal : eval a.model subject = eval b.model subject :=
    (grounded_recovers_subject a).symm.trans ((congrArg Prod.snd same).trans (grounded_recovers_subject b))
  exact different (equal.trans moved)

/-- With an equal prior on the two dictionaries, even a real-valued transcript
forecast incurs an irreducible quarter unit of expected binary squared error. -/
theorem transcript_forecast_loss (corpus : List Sentence) (forecast : Evidence → ℝ) :
    (∀ b, Truth (reading corpus b).model assertion ↔ b = true) ∧
      (∑ b : Bool, fairBit b * brierOutcomeLoss (forecast (reading corpus b).evidence) b) =
        1 / 4 + (forecast (reading corpus true).evidence - 1 / 2) ^ 2 := by
  constructor
  · intro b
    cases b <;> rfl
  · let q := forecast (reading corpus true).evidence
    change (∑ b : Bool, fairBit b * brierOutcomeLoss q b) = 1 / 4 + (q - 1 / 2) ^ 2
    rw [expected_brierOutcomeLoss fairBit_isProbabilityOn]
    dsimp [fairBit, brierLoss]
    ring

/-! ## Speaker meaning and intended recognition -/

/-- The three properties can vary independently at a world. -/
abbrev World := Quality → Bool
abbrev Content := Set World

def worldModel (w : World) : Model Bool where
  designate := id
  successor := Bool.not
  extension q := {b | b = true ∧ w q = true}

def sentenceMeaning (p : Sentence) : Content := content worldModel p

inductive Convention where
  | literal
  | irony
  | metaphor (source target : Quality)
  | code (signal message : Sentence)
  deriving DecidableEq

/-- A metaphor projects a named property onto a target property of the same
referent. A codebook can instead replace an entire stipulated signal. -/
def Convention.interpret : Convention → Sentence → Sentence
  | .literal, p => p
  | .irony, p => .impl p .falsum
  | .metaphor source target, .pred q t => .pred (if q = source then target else q) t
  | .metaphor _ _, p => p
  | .code signal message, p => if p = signal then message else p

def conveyed (c : Convention) (p : Sentence) : Content :=
  sentenceMeaning (c.interpret p)

/-- Both quantifier values and all property assignments can be checked by enumeration. -/
private def decideSatisfaction (w : World) {n : ℕ} (ρ : Fin n → Bool) (p : Formula n) :
    Decidable (Satisfies (worldModel w) ρ p) :=
  match p with
  | .pred q t => inferInstanceAs (Decidable (denote (worldModel w) ρ t = true ∧ w q = true))
  | .equal s t => inferInstanceAs (Decidable (denote (worldModel w) ρ s = denote (worldModel w) ρ t))
  | .falsum => isFalse id
  | .conj p q =>
    letI := decideSatisfaction w ρ p
    letI := decideSatisfaction w ρ q
    inferInstanceAs (Decidable (Satisfies (worldModel w) ρ p ∧ Satisfies (worldModel w) ρ q))
  | .impl p q =>
    letI := decideSatisfaction w ρ p
    letI := decideSatisfaction w ρ q
    inferInstanceAs (Decidable (Satisfies (worldModel w) ρ p → Satisfies (worldModel w) ρ q))
  | .all p =>
    letI (b : Bool) := decideSatisfaction w (Fin.cons b ρ) p
    inferInstanceAs (Decidable (∀ b : Bool, Satisfies (worldModel w) (Fin.cons b ρ) p))

private instance (c d : Convention) (u : Sentence) : Decidable (conveyed c u = conveyed d u) :=
  letI (k : Convention) (w : World) : Decidable (w ∈ conveyed k u) :=
    decideSatisfaction w Fin.elim0 (k.interpret u)
  decidable_of_iff (∀ w, w ∈ conveyed c u ↔ w ∈ conveyed d u) Set.ext_iff.symm

/-- A calibration example records the signal and the paraphrase publicly given for it. -/
structure Demonstration where
  signal : Sentence
  paraphrase : Sentence

structure HearerEvidence where
  candidates : List Convention
  calibration : List Demonstration
  measurement : Option (Quality × Bool)

def HearerEvidence.survivors (h : HearerEvidence) : List Convention :=
  h.candidates.filter fun c =>
    h.calibration.all fun d => decide (c.interpret d.signal = d.paraphrase)

/-- Attribute a content only if a convention fits the demonstrations and
every fitting convention agrees on the current utterance. -/
def attribution (h : HearerEvidence) (u : Sentence) : Option Content :=
  match h.survivors with
  | [] => none
  | c :: cs => if ∀ d ∈ cs, conveyed d u = conveyed c u then some (conveyed c u) else none

theorem attribution_iff (h : HearerEvidence) (u : Sentence) (p : Content) :
    attribution h u = some p ↔
      h.survivors ≠ [] ∧ ∀ c ∈ h.survivors, conveyed c u = p := by
  cases hs : h.survivors with
  | nil => simp [attribution, hs]
  | cons c cs =>
    simp only [attribution, hs, List.forall_mem_cons]
    constructor
    · intro result
      split at result
      next same =>
        have head := Option.some.inj result
        exact ⟨by simp, head, fun d hd => (same d hd).trans head⟩
      next => contradiction
    · rintro ⟨_, head, rest⟩
      split
      next => exact congrArg some head
      next disagree => exact (disagree fun d hd => (rest d hd).trans head.symm).elim

/-- A direct measurement takes priority. Otherwise the hearer uses the
inferred reading of the utterance, if one was heard. -/
def response (h : HearerEvidence) (heard : Option Sentence) : Option Content :=
  match h.measurement with
  | some (q, b) => some {w | w q = b}
  | none => heard.bind (attribution h)

structure Act where
  utterance : Sentence
  intended : Content
  hearer : HearerEvidence

/-- Successful recognition requires correct uptake that would be lost if the
utterance were withheld while the hearer's other evidence stayed fixed. -/
def IntendedRecognition (a : Act) (p : Content) : Prop :=
  a.intended = p ∧ response a.hearer (some a.utterance) = some p ∧
    response a.hearer none ≠ some p

theorem recognition_iff_evidence (a : Act) (p : Content) :
    IntendedRecognition a p ↔ a.intended = p ∧ a.hearer.measurement = none ∧
      a.hearer.survivors ≠ [] ∧ ∀ c ∈ a.hearer.survivors, conveyed c a.utterance = p := by
  cases hm : a.hearer.measurement with
  | none => simp [IntendedRecognition, response, hm, attribution_iff]
  | some m =>
    obtain ⟨q, b⟩ := m
    simp [IntendedRecognition, response, hm]

def addressTo (speaker : Convention) (u : Sentence) (hearer : HearerEvidence) : Act :=
  ⟨u, conveyed speaker u, hearer⟩

/-- A hearer who already knows a single convention and has no separate measurement. -/
def HearerEvidence.known (c : Convention) : HearerEvidence := ⟨[c], [], none⟩

/-- The shared-convention special case of an address. -/
def address (c : Convention) (u : Sentence) : Act := addressTo c u (.known c)

/-- With a single candidate, agreement on this utterance suffices even if
speaker and hearer interpret other utterances differently. -/
theorem uptake_iff_agreement (speaker hearer : Convention) (u : Sentence) :
    IntendedRecognition (addressTo speaker u (.known hearer)) (conveyed speaker u) ↔
      ∀ w, (ObjectiveTruth w (conveyed hearer u) ↔ ObjectiveTruth w (conveyed speaker u)) := by
  rw [recognition_iff_evidence]
  simpa [addressTo, HearerEvidence.known, HearerEvidence.survivors, ObjectiveTruth] using
    (Set.ext_iff : conveyed hearer u = conveyed speaker u ↔ _)

theorem address_recognition_iff (c : Convention) (u : Sentence) (p : Content) :
    IntendedRecognition (address c u) p ↔ p = conveyed c u := by
  rw [recognition_iff_evidence]
  simp [address, addressTo, HearerEvidence.known, HearerEvidence.survivors, eq_comm]

inductive Use where
  | literal | ironic | metaphorical | coded
  deriving DecidableEq, Repr

def Use.convention : Use → Convention
  | .literal => .literal
  | .ironic => .irony
  | .metaphorical => .metaphor .bright .perceptive
  | .coded => .code assertion (.pred .ready subject)

/-- Calibration worlds distinguish all four intensions. Each positive property
can hold alone. Darkness makes the ironic reading true. -/
private def onlyQuality (q : Quality) : World := fun k => decide (q = k)

theorem four_distinct_intentions : Function.Injective (fun u : Use => conveyed u.convention assertion) := by
  intro a b h
  have probe (q : Quality) := Set.ext_iff.mp h (onlyQuality q)
  have bright := probe .bright
  have perceptive := probe .perceptive
  have ready := probe .ready
  clear probe h
  cases a <;> cases b <;>
    simp_all [Use.convention, conveyed, Convention.interpret, assertion, subject,
      sentenceMeaning, content, Truth, Satisfies, denote, worldModel, onlyQuality]

/-- The literal and ironic hypotheses make different predictions about an
earlier readiness signal. The hearer has no measurement of brightness. -/
def calibratedHearer : HearerEvidence :=
  let ready : Sentence := .pred .ready subject
  ⟨[.literal, .irony], [⟨ready, ready⟩], none⟩

/-- Without the earlier demonstration the same hearer cannot settle the new
utterance. Changing the utterance also breaks recognition with the goal held fixed. -/
theorem calibration_changes_recognition :
    let a := addressTo .literal assertion calibratedHearer
    IntendedRecognition a (sentenceMeaning assertion) ∧
      response {calibratedHearer with calibration := []} (some assertion) = none ∧
      ¬ IntendedRecognition {a with utterance := .impl assertion .falsum}
          (sentenceMeaning assertion) := by
  have live : calibratedHearer.survivors = [.literal] := by decide
  have distinct : conveyed .irony assertion ≠ conveyed .literal assertion :=
    fun h => (by decide : Use.ironic ≠ Use.literal) (four_distinct_intentions h)
  dsimp only
  constructor
  · apply (recognition_iff_evidence _ _).2
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change calibratedHearer.survivors ≠ []
      simp [live]
    · intro c hc
      have hc' : c = .literal := by simpa only [addressTo, live, List.mem_singleton] using hc
      subst c
      rfl
  constructor
  · have both : ({calibratedHearer with calibration := []} : HearerEvidence).survivors =
        [.literal, .irony] := by decide
    change attribution {calibratedHearer with calibration := []} assertion = none
    simp [attribution, both, distinct]
  · intro recognized
    have inferred := (recognition_iff_evidence _ _).mp recognized
    have literal : Convention.literal ∈ calibratedHearer.survivors := by simp [live]
    exact distinct (inferred.2.2.2 .literal literal)

/-- The same hearer reaches the same conclusion by two routes. A brightness
measurement preserves that conclusion when the speaker's utterance is withheld. -/
theorem independent_uptake_can_miss_recognition :
    let a := addressTo .literal assertion calibratedHearer
    let measured := {a with hearer := {a.hearer with measurement := some (.bright, true)}}
    let p := sentenceMeaning assertion
    response a.hearer (some a.utterance) = some p ∧
      response measured.hearer (some measured.utterance) = some p ∧
      response a.hearer none = none ∧ response measured.hearer none = some p ∧
      IntendedRecognition a p ∧ ¬ IntendedRecognition measured p := by
  dsimp only
  have recognized := calibration_changes_recognition.1
  have sensed : ({w : World | w .bright = true} : Content) = sentenceMeaning assertion := by
    ext w
    change w .bright = true ↔ true = true ∧ w .bright = true
    simp
  refine ⟨recognized.2.1, sensed ▸ rfl, rfl, sensed ▸ rfl, recognized, ?_⟩
  intro h
  exact h.2.2 (sensed ▸ rfl)

/-- The four distinct intensions determine which content a hearer with the
speaker's established convention will recognize. -/
theorem recognize_use_iff (speaker hearer : Use) :
    IntendedRecognition (address speaker.convention assertion) (conveyed hearer.convention assertion) ↔
      speaker = hearer := by
  rw [address_recognition_iff]
  exact ⟨fun h => (four_distinct_intentions h).symm, fun h => h ▸ rfl⟩

theorem shared_use_success_iff (speaker hearer : Use) :
    IntendedRecognition (addressTo speaker.convention assertion (.known hearer.convention))
        (conveyed speaker.convention assertion) ↔ hearer = speaker := by
  rw [uptake_iff_agreement]
  exact ⟨fun h => four_distinct_intentions (Set.ext h), fun h => h ▸ fun _ => Iff.rfl⟩

/-- For this ambiguous utterance a contextual cue permits a correct decoder
on its observed range exactly when it separates the four uses. -/
theorem context_cue_suffices_iff {Cue : Type*} (cue : Use → Cue) :
    (∃ decode : Set.range cue → Content, ∀ k : Use,
      IntendedRecognition (address k.convention assertion) (decode ⟨cue k, k, rfl⟩)) ↔
      Function.Injective cue := by
  simp only [address_recognition_iff]
  rw [readout_exists_iff]
  exact ⟨fun separate _ _ h => four_distinct_intentions (separate _ _ h),
    fun injective _ _ h => congrArg (fun k : Use => conveyed k.convention assertion) (injective h)⟩

/-- Even a decoder given the literal intension alongside every surface token
cannot identify the content the speaker intends the hearer to recognize. -/
theorem no_isolated_intent_decoder :
    ¬ ∃ decode : List Token × Content → Content, ∀ (c : Convention) (u : Sentence),
      IntendedRecognition (address c u) (decode (u.tokens, sentenceMeaning u)) := by
  rintro ⟨decode, correct⟩
  apply no_readout_of_collision
    (observe := fun _ : Use => (assertion.tokens, sentenceMeaning assertion))
    (target := fun k : Use => conveyed k.convention assertion)
    (x := Use.literal) (y := Use.ironic) rfl
    (fun h => Use.noConfusion (four_distinct_intentions h))
  exact ⟨decode, fun k => (address_recognition_iff _ _ _).1 (correct k.convention assertion)⟩

end DDF.MindAndLanguage.SemanticsReferenceAndTruth
