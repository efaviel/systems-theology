import Cslib.Computability.Automata.DA.Basic
import Cslib.Languages.CombinatoryLogic.Basic
import Mathlib.Computability.DFA
import DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
import DDF.MindAndLanguage.SemanticsReferenceAndTruth

/-!
# Finite observation, formal languages, and combinatory interpretation

A postfix encoding preserves the branching of a syntax tree. On a finite
labeled corpus, a deterministic word automaton needs to retain only prefixes
of observed encodings. Two choices of accepting states on this same machine
realize the two Boolean completions on every tree.

A second construction compiles formulas over two Boolean dictionaries to SKI.
The compiled program takes the dictionary as an argument. Its operational
behavior agrees with satisfaction, including under universal quantification.
-/

namespace DDF.Groundings.CslibFormalLanguagesAndAutomataBridge

open Cslib (FLTS SKI)
open Cslib.Automata (DA Acceptor)
open scoped Cslib.SKI

section Words

open DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality

local notation "SyntaxTree" => DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality.Tree

variable {V : Type*}

/-- A lexical token pushes one leaf. The separate operator token joins the
two most recent constituents, preserving their left-to-right order. -/
def postfixWord : SyntaxTree V → List (Option V)
  | .word v => [some v]
  | .join l r => postfixWord l ++ postfixWord r ++ [none]

/-- Stack underflow is absorbing. The stack itself is unbounded and is used
only to establish the meaning of a word, independently of the finite sample. -/
def stackMachine (V : Type*) : FLTS (Option (List (SyntaxTree V))) (Option V) where
  tr
    | some ts, some v => some (.word v :: ts)
    | some (r :: l :: ts), none => some (.join l r :: ts)
    | _, _ => none

theorem run_postfix (t : SyntaxTree V) (ts : List (SyntaxTree V)) :
    (stackMachine V).mtr (some ts) (postfixWord t) = some (t :: ts) := by
  induction t generalizing ts with
  | word => rfl
  | join l r hl hr =>
    rw [postfixWord, FLTS.mtr_concat_eq, FLTS.mtr_append_eq, hl, hr]
    rfl

theorem postfix_injective : Function.Injective (postfixWord (V := V)) := by
  intro s t h
  have decoded := congrArg ((stackMachine V).mtr (some [])) h
  rw [run_postfix, run_postfix] at decoded
  exact (List.cons.inj (Option.some.inj decoded)).1

section FiniteMemory

variable [DecidableEq V]

/-- Shared memory for all choices of the accepting states, including when the
corpus is empty. The empty corpus has no remembered prefixes. -/
def observedPrefixes (s : Corpus V Bool) : Finset (List (Option V)) :=
  s.biUnion fun p => (postfixWord p.1).inits.toFinset

abbrev PrefixState (s : Corpus V Bool) := Option (↥(observedPrefixes s))

private theorem prefix_closed (s : Corpus V Bool) {u w : List (Option V)}
    (hu : u <+: w) (hw : w ∈ observedPrefixes s) : u ∈ observedPrefixes s := by
  obtain ⟨p, hp, hw⟩ := Finset.mem_biUnion.mp hw
  exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr
    ((List.mem_inits ..).2 (hu.trans ((List.mem_inits ..).1 (List.mem_toFinset.mp hw))))⟩

private theorem observed_word {s : Corpus V Bool} {p : SyntaxTree V × Bool} (hp : p ∈ s) :
    postfixWord p.1 ∈ observedPrefixes s :=
  Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr ((List.mem_inits ..).2 ⟨[], by simp⟩)⟩

def prefixState (s : Corpus V Bool) (w : List (Option V)) : PrefixState s :=
  if h : w ∈ observedPrefixes s then some ⟨w, h⟩ else none

def prefixMachine (s : Corpus V Bool) : DA (PrefixState s) (Option V) where
  start := prefixState s []
  tr q a := q.bind fun p => prefixState s (p.val ++ [a])

/-- Once a prefix has left memory, appending a symbol cannot recover it. -/
theorem prefix_transition (s : Corpus V Bool) (w : List (Option V)) (a : Option V) :
    (prefixMachine s).tr (prefixState s w) a = prefixState s (w ++ [a]) := by
  by_cases hw : w ∈ observedPrefixes s
  · simp [prefixMachine, prefixState, hw]
  · have outside : w ++ [a] ∉ observedPrefixes s := fun h => hw (prefix_closed s ⟨[a], rfl⟩ h)
    simp [prefixMachine, prefixState, hw, outside]

theorem prefix_run (s : Corpus V Bool) (w : List (Option V)) :
    (prefixMachine s).mtr (prefixMachine s).start w = prefixState s w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [FLTS.mtr_concat_eq, ih, prefix_transition]

/-- Read the label when the remembered word decodes to an observed tree.
Every other state receives the specified default. -/
def prefixLabel (s : Corpus V Bool) (hc : Consistent s) (fallback : Bool) :
    PrefixState s → Bool
  | some p =>
    match (stackMachine V).mtr (some []) p.val with
    | some [t] => lookup s hc fallback t
    | _ => fallback
  | none => fallback

def corpusAcceptor (s : Corpus V Bool) (hc : Consistent s) (fallback : Bool) :
    DA.FinAcc (PrefixState s) (Option V) where
  toDA := prefixMachine s
  accept := {q | prefixLabel s hc fallback q = true}

/-- The accepting set realizes the full tree completion, even on encoded
trees which were absent from the corpus but are prefixes of observed words. -/
theorem mem_corpus_language (s : Corpus V Bool) (hc : Consistent s) (fallback : Bool)
    (t : SyntaxTree V) :
    postfixWord t ∈ Acceptor.language (corpusAcceptor s hc fallback) ↔
      completion s hc fallback t = true := by
  rw [Acceptor.mem_language, completion_eq_lookup]
  change prefixLabel s hc fallback ((prefixMachine s).mtr (prefixMachine s).start _) = true ↔ _
  rw [prefix_run]
  by_cases ht : postfixWord t ∈ observedPrefixes s
  · simp [prefixState, ht, prefixLabel, run_postfix]
  · have absent : ¬ ∃ p ∈ s, p.1 = t := by
      rintro ⟨p, hp, rfl⟩
      exact ht (observed_word hp)
    simp [prefixState, ht, prefixLabel, lookup, absent]

/-- The agreement set of the two accepting conditions, restricted to tree
encodings, is exactly the set of observed inputs. -/
theorem agreement_iff_observed (s : Corpus V Bool) (hc : Consistent s) (t : SyntaxTree V) :
    (postfixWord t ∈ Acceptor.language (corpusAcceptor s hc true) ↔
      postfixWord t ∈ Acceptor.language (corpusAcceptor s hc false)) ↔ ∃ y, (t, y) ∈ s := by
  rw [mem_corpus_language, mem_corpus_language]
  constructor
  · intro agree
    by_contra absent
    have missing : ¬ ∃ p ∈ s, p.1 = t := by
      rintro ⟨⟨_, y⟩, hp, rfl⟩
      exact absent ⟨y, hp⟩
    simp [completion_eq_lookup, lookup, missing] at agree
  · rintro ⟨y, hy⟩
    rw [completion_fits s hc true t y hy, completion_fits s hc false t y hy]

/-- A finite-state Cslib acceptor and its Mathlib DFA recognize the same words. -/
theorem regular_of_finAcc {Q α : Type*} [Fintype Q] (a : DA.FinAcc Q α) :
    (Acceptor.language a).IsRegular :=
  Language.isRegular_iff.mpr ⟨Q, inferInstance, ⟨a.tr, a.start, a.accept⟩, rfl⟩

/-- Pull back language membership along the syntax encoding to a Boolean
label on trees. This also applies to languages given only as sets of words. -/
noncomputable def languageLabel (L : Language (Option V)) (t : SyntaxTree V) : Bool := by
  classical
  exact decide (postfixWord t ∈ L)

theorem label_eq_completion (s : Corpus V Bool) (hc : Consistent s) (b : Bool) :
    languageLabel (Acceptor.language (corpusAcceptor s hc b)) = completion s hc b := by
  funext t
  have h := mem_corpus_language s hc b t
  cases he : completion s hc b t <;> simp_all [languageLabel]

omit [DecidableEq V] in
/-- Consistency is equivalent to the existence of regular rival languages.
The two languages classify every observed tree alike, and disagree at every
member of the prescribed sequence of novel compounds. -/
theorem regular_sample_underdetermination (s : Corpus V Bool) (v : V) :
    Consistent s ↔ ∃ P N : Language (Option V), P.IsRegular ∧ N.IsRegular ∧
      Fits s (languageLabel P) ∧ Fits s (languageLabel N) ∧
      ∀ k, postfixWord (novel s v k) ∈ P ∧ postfixWord (novel s v k) ∉ N := by
  classical
  constructor
  · intro hc
    let L (b : Bool) := Acceptor.language (corpusAcceptor s hc b)
    have fits (b : Bool) : Fits s (languageLabel (L b)) := by
      rw [show languageLabel (L b) = _ from label_eq_completion s hc b]
      exact completion_fits s hc b
    refine ⟨L true, L false, regular_of_finAcc _, regular_of_finAcc _,
      fits true, fits false, fun k => ⟨?_, ?_⟩⟩
    · exact (mem_corpus_language ..).2 (completion_novel s hc true v k)
    · intro h
      have yes := (mem_corpus_language ..).1 h
      rw [completion_novel] at yes
      contradiction
  · rintro ⟨P, N, _, _, hp, hn, separates⟩
    have bits (k : ℕ) : languageLabel P (novel s v k) = true ∧
        languageLabel N (novel s v k) = false := by
      simp [languageLabel, (separates k).1, (separates k).2]
    have distinct : true ≠ false := by decide
    apply (finite_sample_underdetermination s v distinct).2
    refine ⟨_, _, hp, hn, ?_, bits⟩
    intro h
    exact distinct ((bits 0).1.symm.trans ((congrFun h _).trans (bits 0).2))

/-- The disagreement contains infinitely many distinct words encoding trees,
irrespective of how either accepting set treats malformed words. -/
theorem infinite_language_disagreement (s : Corpus V Bool) (hc : Consistent s) (v : V) :
    (Acceptor.language (corpusAcceptor s hc true) \
      Acceptor.language (corpusAcceptor s hc false) : Set (List (Option V))).Infinite := by
  have inj := postfix_injective.comp (novel_injective s v)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k, rfl⟩
  constructor
  · exact (mem_corpus_language ..).2 (completion_novel s hc true v k)
  · intro h
    have yes := (mem_corpus_language ..).1 h
    exact Bool.false_ne_true ((completion_novel s hc false v k).symm.trans yes)

end FiniteMemory

/-! ## Productivity under SKI application -/

/-- With identity at each leaf, composition builds raw SKI application trees. -/
def identitySyntax (V : Type*) : Algebra V SKI := ⟨fun _ => SKI.I, SKI.app⟩

theorem identity_syntax_size (t : SyntaxTree V) :
    (sem (identitySyntax V) t).size = sem (counting V) t :=
  congrFun (sem_fusion (identitySyntax V) (counting V) SKI.size
    (fun _ => rfl) (fun _ _ => rfl)) t

theorem identity_syntax_reduces (t : SyntaxTree V) :
    Relation.ReflTransGen SKI.Red (sem (identitySyntax V) t) SKI.I := by
  induction t with
  | word => exact .refl
  | join l r hl hr => exact (SKI.parallel_mRed hl hr).trans (SKI.MRed.I _)

/-- The same reduct has representatives of every positive size, generated
from a single lexical item. -/
theorem productive_identity_fiber (v : V) (n : ℕ) :
    ∃ t : SyntaxTree V, (sem (identitySyntax V) t).size = n + 1 ∧
      Relation.ReflTransGen SKI.Red (sem (identitySyntax V) t) SKI.I :=
  ⟨spine v n, (identity_syntax_size _).trans (count_spine v n), identity_syntax_reduces _⟩

end Words

section Interpretation

open DDF.MindAndLanguage.SemanticsReferenceAndTruth

/-! ## A dictionary argument for a compiled formula

The free SKI variable selects one of two dictionaries on the Boolean domain.
The environment supplies values for the object-language variables. A universal
binder expands into its two instances, so every closed formula gives a unary
SKI program whose source is independent of the dictionary.
-/

def churchBit : Bool → SKI
  | true => SKI.TT
  | false => SKI.FF

private theorem churchBit_correct (b : Bool) : SKI.IsBool b (churchBit b) := by
  cases b
  · exact SKI.FF_correct
  · exact SKI.TT_correct

/-- Negation reverses a represented bit for arbitrary representatives. -/
private theorem neg_bit {b : Bool} {x : SKI} (hx : SKI.IsBool b x) :
    SKI.IsBool (!b) (SKI.Neg ⬝ x) := by
  cases b <;> exact SKI.neg_correct _ _ hx

private theorem eq_bit {b c : Bool} {x y : SKI} (hx : SKI.IsBool b x) (hy : SKI.IsBool c y) :
    SKI.IsBool (b == c) (SKI.Cond ⬝ y ⬝ (SKI.Neg ⬝ y) ⬝ x) := by
  apply SKI.isBool_trans _ _ _ (SKI.cond_correct _ _ _ _ hx)
  cases b <;> cases c
  · exact neg_bit hy
  · exact neg_bit hy
  · exact hy
  · exact hy

def exprProgram (ρ : Fin n → Bool) : Expr n → SKI.Polynomial 1
  | .var i => .term (churchBit (ρ i))
  | .name true => &0
  | .name false => SKI.Neg ⬝' &0
  | .next t => SKI.Neg ⬝' exprProgram ρ t

/-- Substituting any implementation of the dictionary bit computes the
denotation of each expression. This includes terms under binders. -/
theorem exprProgram_correct (ρ : Fin n → Bool) (t : Expr n) (d : Bool)
    (arg : SKI) (harg : SKI.IsBool d arg) :
    SKI.IsBool (denote (dictionary d) ρ t) ((exprProgram ρ t).eval [arg] rfl) := by
  induction t with
  | var i => exact churchBit_correct (ρ i)
  | name b =>
    cases b <;> cases d
    · exact neg_bit harg
    · exact neg_bit harg
    · exact harg
    · exact harg
  | next t ih => exact neg_bit ih

/-- A truth value for every formula in the Boolean domain. All three quality
predicates in these dictionaries have the singleton extension containing true. -/
def formulaBit (d : Bool) {n : ℕ} (ρ : Fin n → Bool) : Formula n → Bool
  | .pred _ t => denote (dictionary d) ρ t
  | .equal l r => denote (dictionary d) ρ l == denote (dictionary d) ρ r
  | .falsum => false
  | .conj p q => formulaBit d ρ p && formulaBit d ρ q
  | .impl p q => !formulaBit d ρ p || formulaBit d ρ q
  | .all p => formulaBit d (Fin.cons false ρ) p && formulaBit d (Fin.cons true ρ) p

theorem formulaBit_iff (d : Bool) (p : Formula n) (ρ : Fin n → Bool) :
    formulaBit d ρ p = true ↔ Satisfies (dictionary d) ρ p := by
  induction p with
  | pred => rfl
  | equal => simp [formulaBit, Satisfies]
  | falsum => simp [formulaBit, Satisfies]
  | conj p q ip iq => simp only [formulaBit, Bool.and_eq_true, Satisfies, ip, iq]
  | impl p q ip iq =>
    change ((!formulaBit d ρ p || formulaBit d ρ q) = true) ↔
      (Satisfies (dictionary d) ρ p → Satisfies (dictionary d) ρ q)
    rw [← ip, ← iq]
    cases formulaBit d ρ p <;> cases formulaBit d ρ q <;> decide
  | all p ih =>
    change (_ && _) = true ↔ ∀ b, Satisfies (dictionary d) (Fin.cons b ρ) p
    rw [Bool.and_eq_true, ih, ih]
    constructor
    · intro both b
      cases b
      · exact both.1
      · exact both.2
    · exact fun h => ⟨h false, h true⟩

def formulaProgram {n : ℕ} (ρ : Fin n → Bool) : Formula n → SKI.Polynomial 1
  | .pred _ t => exprProgram ρ t
  | .equal s t =>
    let rhs := exprProgram ρ t
    SKI.Cond ⬝' rhs ⬝' (SKI.Neg ⬝' rhs) ⬝' exprProgram ρ s
  | .falsum => .term SKI.FF
  | .conj p q => SKI.And ⬝' formulaProgram ρ p ⬝' formulaProgram ρ q
  | .impl p q => SKI.Or ⬝' (SKI.Neg ⬝' formulaProgram ρ p) ⬝' formulaProgram ρ q
  | .all p => SKI.And ⬝' formulaProgram (Fin.cons false ρ) p ⬝' formulaProgram (Fin.cons true ρ) p

theorem formulaProgram_correct (p : Formula n) (ρ : Fin n → Bool) (d : Bool)
    (arg : SKI) (harg : SKI.IsBool d arg) :
    SKI.IsBool (formulaBit d ρ p) ((formulaProgram ρ p).eval [arg] rfl) := by
  induction p with
  | pred q t => exact exprProgram_correct ρ t d arg harg
  | equal s t =>
    exact eq_bit (exprProgram_correct ρ s d arg harg) (exprProgram_correct ρ t d arg harg)
  | falsum => exact SKI.FF_correct
  | conj p q ip iq => exact SKI.and_correct _ _ _ _ (ip ρ) (iq ρ)
  | impl p q ip iq => exact SKI.or_correct _ _ _ _ (neg_bit (ip ρ)) (iq ρ)
  | all p ih => exact SKI.and_correct _ _ _ _ (ih (Fin.cons false ρ)) (ih (Fin.cons true ρ))

/-- Bracket abstraction closes the dictionary variable. Reduction of the
resulting SKI term selects the branch specified by satisfaction. -/
def sentenceProgram (p : Sentence) : SKI := (formulaProgram Fin.elim0 p).toSKI

theorem sentenceProgram_selects (p : Sentence) (d : Bool) (arg : SKI) (harg : SKI.IsBool d arg)
    (yes no : SKI) :
    let call := sentenceProgram p ⬝ arg ⬝ yes ⬝ no
    (Truth (dictionary d) p → Relation.ReflTransGen SKI.Red call yes) ∧
    (¬ Truth (dictionary d) p → Relation.ReflTransGen SKI.Red call no) := by
  let poly := formulaProgram Fin.elim0 p
  have reduces := poly.toSKI_correct [arg] rfl
  have bit : SKI.IsBool (formulaBit d Fin.elim0 p) (sentenceProgram p ⬝ arg) :=
    SKI.isBool_trans _ _ _ reduces (formulaProgram_correct p Fin.elim0 d arg harg)
  have selects := bit yes no
  have truth := formulaBit_iff d p Fin.elim0
  constructor
  · intro hp
    simpa only [ite_eq_left (truth.mpr hp)] using selects
  · intro hp
    have hn : formulaBit d Fin.elim0 p ≠ true := fun h => hp (truth.mp h)
    simpa only [ite_eq_right hn] using selects

/-- Identical public evidence accompanies the same compiled assertion. Supplying
the respective dictionaries to that program selects opposite continuations. -/
theorem same_evidence_opposite_branches (corpus : List Sentence) (yes no : SKI) :
    (reading corpus true).evidence = (reading corpus false).evidence ∧
    Relation.ReflTransGen SKI.Red (sentenceProgram assertion ⬝ SKI.TT ⬝ yes ⬝ no) yes ∧
    Relation.ReflTransGen SKI.Red (sentenceProgram assertion ⬝ SKI.FF ⬝ yes ⬝ no) no := by
  obtain ⟨obs, _, _, ht, hf, _⟩ := reference_and_truth corpus
  exact ⟨obs, (sentenceProgram_selects assertion true _ SKI.TT_correct yes no).1 ht,
    (sentenceProgram_selects assertion false _ SKI.FF_correct yes no).2 hf⟩

/-- Even with arbitrary state space, a deterministic scan of public evidence
followed by a state-dependent SKI truth test cannot classify every situation. -/
theorem no_public_SKI_truth_test {Q α : Type*} (scan : DA Q α) (encode : Evidence → List α) :
    ¬ ∃ test : Q → SKI, ∀ s : Situation,
      SKI.IsBool true (test (scan.mtr scan.start (encode s.evidence))) ↔
        Truth s.model s.utterance := by
  rintro ⟨test, correct⟩
  exact no_transcript_truth_classifier
    ⟨fun e => SKI.IsBool true (test (scan.mtr scan.start (encode e))), correct⟩

end Interpretation

end DDF.Groundings.CslibFormalLanguagesAndAutomataBridge
