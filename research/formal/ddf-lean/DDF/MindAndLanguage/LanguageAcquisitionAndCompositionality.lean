import DDF.Foundations.InformationAndCoding
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Compositionality, productivity, and finite observations

Ordered binary trees carry one lexical constructor and one recursive rule. An
algebra interprets the vocabulary and the rule. A grammar can also have internal
semantic states and a readout into publicly observable outputs.

Counting leaves gives an unbounded interpretation even for a single word. A
finite corpus, by contrast, has a finite dictionary of subtrees. A bottom-up
recognizer for that dictionary gives explicit rival grammars for any consistent
labeling. For grammars specified before observation, a distribution on finite
input sets determines the likelihood of each labeled corpus. Grounded lexical
observations identify all expressions when the sites separate word meanings.
-/

namespace DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality

open DDF.Foundations
open DDF.Reality.TruthEncounterAndEpistemicLight (ObjectiveTruth)

universe u v w

inductive Tree (V : Type u) where
  | word (v : V)
  | join (left right : Tree V)
  deriving DecidableEq

/-- The lexical interpretation and the operation interpreting the single binary rule. -/
structure Algebra (V : Type u) (M : Type v) where
  lex : V → M
  combine : M → M → M

variable {V : Type u} {M : Type v} {N : Type w}

def sem (A : Algebra V M) : Tree V → M
  | .word v => A.lex v
  | .join l r => A.combine (sem A l) (sem A r)

/-- The homomorphism out of the term algebra is unique once its two laws are fixed. -/
theorem sem_unique (A : Algebra V M) (f : Tree V → M)
    (word : ∀ v, f (.word v) = A.lex v)
    (join : ∀ l r, f (.join l r) = A.combine (f l) (f r)) : f = sem A := by
  funext t
  induction t with
  | word v => exact word v
  | join l r ihl ihr => rw [join, ihl, ihr, sem]

/-- A map preserving lexical meanings and composition commutes with interpretation. -/
theorem sem_fusion (A : Algebra V M) (B : Algebra V N) (f : M → N)
    (word : ∀ v, f (A.lex v) = B.lex v)
    (join : ∀ x y, f (A.combine x y) = B.combine (f x) (f y)) :
    f ∘ sem A = sem B :=
  sem_unique B _ word (fun l r => join (sem A l) (sem A r))

/-- An expression with one distinguished place for a constituent. -/
inductive Context (V : Type u) where
  | hole
  | left (c : Context V) (r : Tree V)
  | right (l : Tree V) (c : Context V)

def Context.plug : Context V → Tree V → Tree V
  | .hole, t => t
  | .left c r, t => .join (c.plug t) r
  | .right l c, t => .join l (c.plug t)

/-- Two constituents have equal meanings exactly when they can replace each
other in every one-hole context while preserving the meaning of the whole. -/
theorem contextual_equivalence (A : Algebra V M) (s t : Tree V) :
    sem A s = sem A t ↔ ∀ c : Context V, sem A (c.plug s) = sem A (c.plug t) := by
  constructor
  · intro h c
    induction c with
    | hole => exact h
    | left c r ih => exact congrArg (fun x => A.combine x (sem A r)) ih
    | right l c ih => exact congrArg (A.combine (sem A l)) ih
  · exact fun h => h .hole

def counting (V : Type u) : Algebra V ℕ := ⟨fun _ => 1, Nat.add⟩

def spine (v : V) : ℕ → Tree V
  | 0 => .word v
  | n + 1 => .join (spine v n) (.word v)

theorem count_spine (v : V) (n : ℕ) : sem (counting V) (spine v n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- Tree equality on the spine can be tested by its numerical interpretation. -/
def spineEmbedding (v : V) : ℕ ↪ Tree V where
  toFun := spine v
  inj' := by
    intro i j h
    have eqn := congrArg (sem (counting V)) h
    simpa only [count_spine, Nat.add_right_cancel_iff] using eqn

/-- Any inhabited finite vocabulary permits an infinite range of meanings.
In fact one word supplies the entire embedding. -/
theorem infinite_productivity (v : V) :
    ∃ e : ℕ ↪ Tree V, Function.Injective (sem (counting V) ∘ e) ∧
      (Set.range (sem (counting V))).Infinite := by
  let e := spineEmbedding v
  have hi : Function.Injective (sem (counting V) ∘ e) := by
    intro i j h
    change sem (counting V) (spine v i) = sem (counting V) (spine v j) at h
    simpa only [count_spine, Nat.add_right_cancel_iff] using h
  exact ⟨e, hi, (Set.infinite_range_of_injective hi).mono
    (by rintro _ ⟨i, rfl⟩; exact ⟨e i, rfl⟩)⟩

/-- A singleton vocabulary supports both infinite and constant interpretations. -/
theorem singleton_productive_and_collapsed :
    (Set.range (sem (counting Unit))).Infinite ∧
    ∃ A : Algebra Unit ℕ, Set.range (sem A) = {0} := by
  obtain ⟨_, _, hi⟩ := infinite_productivity ()
  let A : Algebra Unit ℕ := ⟨fun _ => 0, fun _ _ => 0⟩
  have eqn := sem_unique A (fun _ => 0) (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨hi, A, ?_⟩
  rw [← eqn]
  ext n
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨.word (), h.symm⟩⟩

/-- Worlds record an actual total. A word denotes its possible totals, and a
compound denotes the sums of one possible total from each constituent. -/
def totalSemantics (lex : V → Set ℕ) : Algebra V (Set ℕ) :=
  ⟨lex, Set.image2 Nat.add⟩

/-- If a single word specifies one unit, the world with total `i + 1`
distinguishes its `i`th spine from every other spine. -/
theorem spine_truth_at_total (v : V) (i j : ℕ) :
    ObjectiveTruth (i + 1) (sem (totalSemantics (fun _ => {1})) (spine v j)) ↔ i = j := by
  have lift := sem_fusion (counting V) (totalSemantics (fun _ => {1}))
    (fun n : ℕ => ({n} : Set ℕ)) (fun _ => rfl)
    (fun x y => by simp [counting, totalSemantics])
  have meaning : sem (totalSemantics (fun _ => {1})) (spine v j) = {j + 1} := by
    rw [← lift]
    change {sem (counting V) (spine v j)} = {j + 1}
    rw [count_spine]
  simp [ObjectiveTruth, meaning]

/-! ## Finite observations and total extensions -/

abbrev Corpus (V : Type u) (Y : Type v) := Finset (Tree V × Y)

variable {Y : Type v}

def Fits (s : Corpus V Y) (g : Tree V → Y) : Prop :=
  ∀ t y, (t, y) ∈ s → g t = y

def Consistent (s : Corpus V Y) : Prop :=
  ∀ t a b, (t, a) ∈ s → (t, b) ∈ s → a = b

/-- Largest observed leaf count, with value zero for the empty corpus. -/
def frontier (s : Corpus V Y) : ℕ := s.sup (fun p => sem (counting V) p.1)

/-- A guaranteed unseen tail of compounds indexed using the leaf-count bound. -/
def novel (s : Corpus V Y) (v : V) (k : ℕ) : Tree V := spine v (frontier s + k + 1)

theorem novel_leaf_count (s : Corpus V Y) (v : V) (k : ℕ) :
    sem (counting V) (novel s v k) = frontier s + k + 2 :=
  count_spine v _

theorem novel_unseen (s : Corpus V Y) (v : V) (k : ℕ) (y : Y) :
    (novel s v k, y) ∉ s := by
  intro h
  have bound : sem (counting V) (novel s v k) ≤ frontier s :=
    Finset.le_sup (f := fun p : Tree V × Y => sem (counting V) p.1) h
  rw [novel_leaf_count] at bound
  omega

theorem novel_injective (s : Corpus V Y) (v : V) : Function.Injective (novel s v) := by
  intro i j h
  have eqn : frontier s + i + 1 = frontier s + j + 1 := (spineEmbedding v).injective h
  omega

section SpineSearch

variable [DecidableEq V]

/-- The expressions that occur as whole labeled examples in a corpus. -/
def corpusInputs (s : Corpus V Y) : Finset (Tree V) := s.image Prod.fst

theorem mem_corpusInputs {s : Corpus V Y} {t : Tree V} :
    t ∈ corpusInputs s ↔ ∃ y, (t, y) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨_, y⟩, hy, rfl⟩ := Finset.mem_image.mp h
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact Finset.mem_image.mpr ⟨(t, y), hy, rfl⟩

private theorem exists_missing_spine (s : Corpus V Y) (v : V) :
    ∃ n, 0 < n ∧ spine v n ∉ corpusInputs s := by
  refine ⟨frontier s + 1, Nat.zero_lt_succ _, ?_⟩
  intro h
  obtain ⟨y, hy⟩ := mem_corpusInputs.mp h
  exact novel_unseen s v 0 y hy

/-- Least positive spine index absent from the labeled inputs. Index zero is a word. -/
def firstMissingSpine (s : Corpus V Y) (v : V) : ℕ := Nat.find (exists_missing_spine s v)

theorem firstMissingSpine_spec (s : Corpus V Y) (v : V) :
    0 < firstMissingSpine s v ∧ (∀ y, (spine v (firstMissingSpine s v), y) ∉ s) ∧
      ∀ n, 0 < n → n < firstMissingSpine s v → ∃ y, (spine v n, y) ∈ s := by
  obtain ⟨pos, missing⟩ := Nat.find_spec (exists_missing_spine s v)
  refine ⟨pos, fun y hy => missing (mem_corpusInputs.mpr ⟨y, hy⟩), ?_⟩
  intro n hn hlt
  apply mem_corpusInputs.mp
  by_contra absent
  exact Nat.find_min (exists_missing_spine s v) hlt ⟨hn, absent⟩

/-- After one labeled word, the first missing compound has two leaves and the
guaranteed tail starts at three. -/
theorem singleton_word_spine_gap (v : V) (y : Y) :
    let s : Corpus V Y := {(.word v, y)}
    firstMissingSpine s v = 1 ∧ sem (counting V) (novel s v 0) = 3 := by
  dsimp only
  constructor
  · apply (Nat.find_eq_iff _).mpr
    exact ⟨⟨by decide, by simp [corpusInputs, spine]⟩, fun n hn h => by omega⟩
  · rw [novel_leaf_count]
    simp [frontier, sem, counting]

end SpineSearch

section Dictionary

variable [DecidableEq V]

/-- All constituents, including the entire expression. -/
def fragments : Tree V → Finset (Tree V)
  | .word v => {.word v}
  | .join l r => insert (.join l r) (fragments l ∪ fragments r)

private theorem self_mem_fragments (t : Tree V) : t ∈ fragments t := by
  cases t <;> simp [fragments]

private theorem children_mem_fragments (t : Tree V) {l r : Tree V}
    (h : .join l r ∈ fragments t) : l ∈ fragments t ∧ r ∈ fragments t := by
  induction t with
  | word v => simp [fragments] at h
  | join a b iha ihb =>
    simp only [fragments, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with h | ha | hb
    · cases h
      exact ⟨Or.inr (Or.inl (self_mem_fragments _)), Or.inr (Or.inr (self_mem_fragments _))⟩
    · exact ⟨Or.inr (Or.inl (iha ha).1), Or.inr (Or.inl (iha ha).2)⟩
    · exact ⟨Or.inr (Or.inr (ihb hb).1), Or.inr (Or.inr (ihb hb).2)⟩

def dictionary (s : Corpus V Y) : Finset (Tree V) := s.biUnion (fun p => fragments p.1)

private theorem dictionary_closed (s : Corpus V Y) {l r : Tree V}
    (h : .join l r ∈ dictionary s) : l ∈ dictionary s ∧ r ∈ dictionary s := by
  obtain ⟨p, hp, ht⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hl, hr⟩ := children_mem_fragments p.1 ht
  exact ⟨Finset.mem_biUnion.mpr ⟨p, hp, hl⟩, Finset.mem_biUnion.mpr ⟨p, hp, hr⟩⟩

/-- Each recognized constituent has its own state. The extra state records overflow. -/
abbrev State (s : Corpus V Y) := Option (↥(dictionary s))

def remember (s : Corpus V Y) (t : Tree V) : State s :=
  if h : t ∈ dictionary s then some ⟨t, h⟩ else none

def recognizer (s : Corpus V Y) : Algebra V (State s) where
  lex v := remember s (.word v)
  combine
    | some l, some r => remember s (.join l.val r.val)
    | _, _ => none

/-- Bottom-up finite-state evaluation recognizes exactly the dictionary.
Closure under taking children is essential when a child has overflowed. -/
theorem sem_recognizer (s : Corpus V Y) : sem (recognizer s) = remember s := by
  symm
  apply sem_unique
  · intro v
    rfl
  · intro l r
    by_cases hl : l ∈ dictionary s <;> by_cases hr : r ∈ dictionary s
    · simp [recognizer, remember, hl, hr]
    all_goals
      have hj : .join l r ∉ dictionary s := fun h => by
        obtain ⟨hl', hr'⟩ := dictionary_closed s h
        contradiction
      simp [recognizer, remember, hl, hr, hj]

omit [DecidableEq V] in
private theorem unique_entry {s : Corpus V Y} (hc : Consistent s) (t : Tree V)
    (h : ∃ p ∈ s, p.1 = t) : ∃! p, p ∈ s ∧ p.1 = t := by
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := h
  refine ⟨(_, y), ⟨hy, rfl⟩, ?_⟩
  rintro ⟨_, z⟩ ⟨hz, rfl⟩
  exact Prod.ext rfl (hc _ _ _ hz hy)

/-- Read the unique label of an observed input. A caller supplies the output
for an unobserved one. Finite unique choice implements the actual lookup. -/
def lookup (s : Corpus V Y) (hc : Consistent s) (fallback : Y) (t : Tree V) : Y :=
  if h : ∃ p ∈ s, p.1 = t then
    (s.choose (fun p => p.1 = t) (unique_entry hc t h)).2
  else fallback

/-- Read the corpus label when the state and its label are both known. -/
def readout (s : Corpus V Y) (hc : Consistent s) (fallback : Y) (state : State s) : Y :=
  (state.map (fun q => lookup s hc fallback q.val)).getD fallback

/-- Observable behavior of the finite-state grammar with the specified default. -/
def completion (s : Corpus V Y) (hc : Consistent s) (fallback : Y) (t : Tree V) : Y :=
  readout s hc fallback (sem (recognizer s) t)

theorem completion_eq_lookup (s : Corpus V Y) (hc : Consistent s) (fallback : Y) (t : Tree V) :
    completion s hc fallback t = lookup s hc fallback t := by
  rw [completion, sem_recognizer, readout]
  by_cases ht : t ∈ dictionary s
  · simp [remember, ht]
  · have absent : ¬ ∃ p ∈ s, p.1 = t := by
      rintro ⟨p, hp, rfl⟩
      exact ht (Finset.mem_biUnion.mpr ⟨p, hp, self_mem_fragments p.1⟩)
    simp [remember, ht, lookup, absent]

theorem completion_fits (s : Corpus V Y) (hc : Consistent s) (fallback : Y) :
    Fits s (completion s hc fallback) := by
  intro t y hy
  have present : ∃ p ∈ s, p.1 = t := ⟨(t, y), hy, rfl⟩
  rw [completion_eq_lookup, lookup, dite_eq_left present]
  obtain ⟨hp, ht⟩ := s.choose_spec (fun p => p.1 = t) (unique_entry hc t present)
  exact congrArg Prod.snd ((unique_entry hc t present).unique ⟨hp, ht⟩ ⟨hy, rfl⟩)

theorem completion_novel (s : Corpus V Y) (hc : Consistent s) (fallback : Y) (v : V) (k : ℕ) :
    completion s hc fallback (novel s v k) = fallback := by
  rw [completion_eq_lookup, lookup, dite_eq_right]
  rintro ⟨⟨_, y⟩, hy, rfl⟩
  exact novel_unseen s v k y hy

/-- A single finite algebra realizes every proposed default. Its state count
is exactly the number of distinct observed constituents plus one. -/
theorem finite_state_realization (s : Corpus V Y) (hc : Consistent s) (v : V) :
    ∃ (Q : Type u) (_ : Fintype Q) (A : Algebra V Q) (output : Y → Q → Y),
      Fintype.card Q = (dictionary s).card + 1 ∧
      ∀ y, Fits s (output y ∘ sem A) ∧ ∀ k, output y (sem A (novel s v k)) = y := by
  refine ⟨State s, inferInstance, recognizer s, readout s hc, ?_,
    fun y => ⟨completion_fits s hc y, completion_novel s hc y v⟩⟩
  simp [State]

omit [DecidableEq V] in
/-- For any finite sample, consistency is exactly the condition for two
distinct total extensions. They disagree throughout an injective sequence of
unseen compounds and are implemented by the same finite-state algebra. -/
theorem finite_sample_underdetermination (s : Corpus V Y) (v : V) {a b : Y} (hab : a ≠ b) :
    Consistent s ↔ ∃ f g : Tree V → Y, Fits s f ∧ Fits s g ∧ f ≠ g ∧
      ∀ k, f (novel s v k) = a ∧ g (novel s v k) = b := by
  classical
  constructor
  · intro hc
    refine ⟨completion s hc a, completion s hc b, completion_fits _ _ _,
      completion_fits _ _ _, ?_, fun k => ⟨completion_novel .., completion_novel ..⟩⟩
    intro h
    exact hab ((completion_novel s hc a v 0).symm.trans
      ((congrFun h _).trans (completion_novel s hc b v 0)))
  · rintro ⟨f, _, hf, _⟩ t x y hx hy
    exact (hf t x hx).symm.trans (hf t y hy)

end Dictionary

/-! ## Competing semantic operations -/

/-- Saturating addition models a lexicon that counts only up to a fixed capacity. -/
def cappedCounting (V : Type u) (cap : ℕ) : Algebra V ℕ :=
  ⟨fun _ => min cap 1, fun x y => min cap (x + y)⟩

theorem sem_cappedCounting (cap : ℕ) (t : Tree V) :
    sem (cappedCounting V cap) t = min cap (sem (counting V) t) := by
  symm
  apply congrFun (sem_fusion (counting V) (cappedCounting V cap) (min cap)
    (fun _ => rfl) (fun x y => ?_)) t
  change min cap (x + y) = min cap (min cap x + min cap y)
  omega

/-- Even if labels are the semantic states themselves, every finite corpus of
true counts fits a different compositional law with exactly the same lexicon.
Its error is strictly positive at each of the explicitly unseen compounds. -/
theorem counting_has_compositional_rival (s : Corpus V ℕ) (v : V)
    (counts : Fits s (sem (counting V))) :
    ∃ B : Algebra V ℕ, B.lex = (counting V).lex ∧ Fits s (sem B) ∧
      ∀ k, sem B (novel s v k) < sem (counting V) (novel s v k) := by
  let cap := max 1 (frontier s)
  refine ⟨cappedCounting V cap, ?_, ?_, ?_⟩
  · funext v
    exact min_eq_right (le_max_left ..)
  · intro t y hy
    have bound : sem (counting V) t ≤ frontier s :=
      Finset.le_sup (f := fun p : Tree V × ℕ => sem (counting V) p.1) hy
    rw [sem_cappedCounting, min_eq_right (bound.trans (le_max_right ..)), counts t y hy]
  · intro k
    rw [sem_cappedCounting, novel, count_spine]
    dsimp [cap]
    omega

/-- Fixing a visible carrier and forbidding hidden states can remove ambiguity.
For one word, two observations force the entire generated subalgebra to be zero. -/
theorem closed_singleton_identified (A : Algebra Unit ℕ)
    (word : sem A (.word ()) = 0) (pair : sem A (.join (.word ()) (.word ())) = 0) :
    ∀ t, sem A t = 0 := by
  have closed : A.combine 0 0 = 0 := by
    change A.combine (sem A (.word ())) (sem A (.word ())) = 0 at pair
    rwa [word] at pair
  intro t
  induction t with
  | word v => exact word
  | join l r ihl ihr => simpa only [sem, ihl, ihr] using closed

/-! ## Prediction under observational equivalence -/

/-- A learner sees every output on the corpus and knows the test expression.
No such learner can label even one specified novel compound correctly for
every total grammar consistent with those observations. -/
theorem no_exact_predictor (s : Corpus V Y) (hc : Consistent s)
    (v : V) {a b : Y} (hab : a ≠ b) (k : ℕ) :
    ¬ ∃ predict : (↥s → Y) → Y, ∀ g : {g : Tree V → Y // Fits s g},
      predict (fun p => g.val p.val.1) = g.val (novel s v k) := by
  classical
  let rival (y : Y) : {g : Tree V → Y // Fits s g} :=
    ⟨completion s hc y, completion_fits s hc y⟩
  apply InformationAndCoding.no_readout_of_collision
    (observe := fun g : {g : Tree V → Y // Fits s g} => fun p : ↥s => g.val p.val.1)
    (target := fun g => g.val (novel s v k)) (x := rival a) (y := rival b)
  · funext p
    exact ((rival a).property _ _ p.property).trans ((rival b).property _ _ p.property).symm
  · simpa only [rival, completion_novel] using hab

section Acquisition

open scoped Classical ENNReal

/-- Label each input with the output of a deterministic grammar. -/
def labelInputs (g : Tree V → Y) (xs : Finset (Tree V)) : Corpus V Y :=
  xs.map ⟨fun t => (t, g t), fun _ _ h => congrArg Prod.fst h⟩

theorem mem_labelInputs {g : Tree V → Y} {xs : Finset (Tree V)} {t : Tree V} {y : Y} :
    (t, y) ∈ labelInputs g xs ↔ t ∈ xs ∧ g t = y := by
  constructor
  · intro h
    obtain ⟨a, ha, eqn⟩ := Finset.mem_map.mp h
    change (a, g a) = (t, y) at eqn
    cases eqn
    exact ⟨ha, rfl⟩
  · rintro ⟨ht, rfl⟩
    exact Finset.mem_map.mpr ⟨t, ht, rfl⟩

variable [DecidableEq V]

private theorem eq_labelInputs_iff (g : Tree V → Y) (s : Corpus V Y) (xs : Finset (Tree V)) :
    s = labelInputs g xs ↔ corpusInputs s = xs ∧ Fits s g := by
  constructor
  · rintro rfl
    refine ⟨Finset.ext fun t => ?_, fun _ _ h => (mem_labelInputs.mp h).2⟩
    simp [mem_corpusInputs, mem_labelInputs]
  · rintro ⟨rfl, fits⟩
    ext ⟨t, y⟩
    rw [mem_labelInputs, mem_corpusInputs]
    constructor
    · intro h
      exact ⟨⟨y, h⟩, fits t y h⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      rwa [← hy, fits t z hz]

/-- Draw a finite set of expressions, then observe every label supplied by the grammar. -/
noncomputable def corpusLaw (g : Tree V → Y) (draw : PMF (Finset (Tree V))) :
    PMF (Corpus V Y) := draw.map (labelInputs g)

/-- An exact labeled corpus has the probability of its input set if every label
matches. A single mismatched label makes its probability zero. -/
theorem corpus_likelihood (g : Tree V → Y) (draw : PMF (Finset (Tree V))) (s : Corpus V Y) :
    corpusLaw g draw s = if Fits s g then draw (corpusInputs s) else 0 := by
  rw [corpusLaw, PMF.map_apply, tsum_eq_single (corpusInputs s)]
  · simp [eq_labelInputs_iff]
  · intro xs hxs
    simp [eq_labelInputs_iff, Ne.symm hxs]

/-- Draw the hypothesis from its prior and the inputs independently from the design.
The result records both the hypothesis and its labeled sample. -/
noncomputable def acquisitionLaw {H : Type w} (grammar : H → Tree V → Y)
    (prior : PMF H) (draw : PMF (Finset (Tree V))) : PMF (H × Corpus V Y) :=
  prior.bind fun h => (corpusLaw (grammar h) draw).map (Prod.mk h)

theorem acquisition_joint_mass {H : Type w} (grammar : H → Tree V → Y)
    (prior : PMF H) (draw : PMF (Finset (Tree V))) (h : H) (s : Corpus V Y) :
    acquisitionLaw grammar prior draw (h, s) =
      if Fits s (grammar h) then prior h * draw (corpusInputs s) else 0 := by
  rw [acquisitionLaw, PMF.bind_apply, tsum_eq_single h]
  · simp [PMF.map_apply, corpus_likelihood, mul_ite]
  · intro j hj
    simp [PMF.map_apply, Ne.symm hj]

/-- If both fixed grammars fit a possible sample, the ratio of their exact
corpus likelihoods is one, even when that corpus has probability below one. -/
theorem shared_corpus_bayes_factor (g₁ g₂ : Tree V → Y) (draw : PMF (Finset (Tree V)))
    (s : Corpus V Y) (possible : draw (corpusInputs s) ≠ 0)
    (fit₁ : Fits s g₁) (fit₂ : Fits s g₂) :
    corpusLaw g₁ draw s / corpusLaw g₂ draw s = 1 := by
  rw [corpus_likelihood, corpus_likelihood, ite_eq_left fit₁, ite_eq_left fit₂]
  exact ENNReal.div_self possible (draw.apply_ne_top _)

/-- The odds of two hypotheses at the observed corpus equal their prior odds
when both fit. A mismatch gives the first hypothesis zero odds. The denominator
is the joint mass of an actual supported hypothesis and corpus pair. -/
theorem acquisition_odds {H : Type w} (grammar : H → Tree V → Y)
    (prior : PMF H) (draw : PMF (Finset (Tree V))) (h₁ h₂ : H) (s : Corpus V Y)
    (supported : acquisitionLaw grammar prior draw (h₂, s) ≠ 0) :
    acquisitionLaw grammar prior draw (h₁, s) / acquisitionLaw grammar prior draw (h₂, s) =
      if Fits s (grammar h₁) then prior h₁ / prior h₂ else 0 := by
  rw [acquisition_joint_mass] at supported
  split_ifs at supported with fits₂
  · have possible : draw (corpusInputs s) ≠ 0 := fun h => supported (by rw [h, mul_zero])
    rw [acquisition_joint_mass, acquisition_joint_mass, ite_eq_left fits₂]
    split_ifs
    · exact ENNReal.mul_div_mul_right _ _ possible (draw.apply_ne_top _)
    · simp
  · exact (supported rfl).elim

omit [DecidableEq V] in
private theorem fits_insert_iff [DecidableEq (Tree V × Y)]
    (g : Tree V → Y) (s : Corpus V Y) (t : Tree V) (y : Y) :
    Fits (insert (t, y) s) g ↔ g t = y ∧ Fits s g := by
  constructor
  · intro fits
    exact ⟨fits _ _ (Finset.mem_insert_self ..), fun _ _ h => fits _ _ (Finset.mem_insert_of_mem h)⟩
  · rintro ⟨label, fits⟩ a b hab
    rcases Finset.mem_insert.mp hab with h | h
    · cases h
      exact label
    · exact fits a b h

/-- When fixed rivals fit a possible corpus but disagree on a probe, the probe
is unseen. The corpus has unit Bayes factor. If the design can include the probe,
either rival's label gives its extended corpus positive mass and the other's zero. -/
theorem evidence_of_novel_label (grammar : Bool → Tree V → Y) (draw : PMF (Finset (Tree V)))
    (s : Corpus V Y) (t : Tree V) (fits : ∀ b, Fits s (grammar b))
    (disagree : grammar true t ≠ grammar false t) (possible : draw (corpusInputs s) ≠ 0)
    (extended : draw (insert t (corpusInputs s)) ≠ 0) :
    t ∉ corpusInputs s ∧ corpusLaw (grammar true) draw s / corpusLaw (grammar false) draw s = 1 ∧
      ∀ b, let sample := insert (t, grammar b t) s
           0 < corpusLaw (grammar b) draw sample ∧ corpusLaw (grammar (!b)) draw sample = 0 := by
  refine ⟨?_, shared_corpus_bayes_factor _ _ draw s possible (fits true) (fits false), ?_⟩
  · intro seen
    obtain ⟨y, hy⟩ := mem_corpusInputs.mp seen
    exact disagree ((fits true _ _ hy).trans (fits false _ _ hy).symm)
  · intro b
    have diff : grammar (!b) t ≠ grammar b t := by
      cases b
      · exact disagree
      · exact Ne.symm disagree
    dsimp only
    simpa [corpus_likelihood, fits_insert_iff, fits, diff, corpusInputs] using
      (pos_iff_ne_zero.mpr extended)

/-- Always observe the word. A fair bit determines whether to observe its pair as well. -/
noncomputable def wordPairDesign (v : V) : PMF (Finset (Tree V)) :=
  let bit := PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹)
    (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)
  bit.map fun more => if more then {.join (.word v) (.word v), .word v} else {.word v}

/-- Counting and counting capped at one assign probability one half to the
word alone. With the pair included, its label distinguishes the two rules. -/
theorem counting_acquisition_likelihoods (v : V) :
    let w := Tree.word v
    let pair := Tree.join w w
    let short : Corpus V ℕ := {(w, 1)}
    let law := fun A : Algebra V ℕ => corpusLaw (sem A) (wordPairDesign v)
    law (counting V) short = 2⁻¹ ∧ law (cappedCounting V 1) short = 2⁻¹ ∧
      ∀ y : ℕ, law (counting V) (insert (pair, y) short) = (if y = 2 then 2⁻¹ else 0) ∧
        law (cappedCounting V 1) (insert (pair, y) short) = (if y = 1 then 2⁻¹ else 0) := by
  have short_fit (g : Tree V → ℕ) : Fits {(.word v, 1)} g ↔ g (.word v) = 1 := by
    simp [Fits, Prod.mk.injEq]
  have distinct : ({Tree.join (.word v) (.word v), .word v} : Finset (Tree V)) ≠ {.word v} := by
    simp
  dsimp only
  simp only [corpus_likelihood, fits_insert_iff, short_fit]
  simp [corpusInputs, wordPairDesign, PMF.map_apply, tsum_fintype, PMF.ofFintype_apply,
    distinct, Ne.symm distinct, sem, counting, cappedCounting, eq_comm]

end Acquisition

section BinaryPrediction

variable [DecidableEq V] (s : Corpus V Bool) (hc : Consistent s) (v : V) (k : ℕ)

/-- Giving the two completions of the observed corpus equal weights makes their
squared prediction risk minimal at one half, where its value is one quarter. -/
theorem novel_prediction_risk (q : ℝ) :
    (∑ b : Bool, InformationAndCoding.fairBit b *
      InformationAndCoding.brierOutcomeLoss q (completion s hc b (novel s v k))) =
      1 / 4 + (q - 1 / 2) ^ 2 := by
  simp only [completion_novel]
  rw [InformationAndCoding.expected_brierOutcomeLoss InformationAndCoding.fairBit_isProbabilityOn]
  have h := InformationAndCoding.brier_excess (1 / 2) q
  have base : InformationAndCoding.brierLoss (1 / 2) (1 / 2) = 1 / 4 := by
    norm_num [InformationAndCoding.brierLoss]
  rw [base] at h
  change InformationAndCoding.brierLoss (1 / 2) q = _
  linarith

end BinaryPrediction

/-! ## Identification from a composition rule and grounded lexical observations -/

variable {World : Type w}

/-- Shared observation sites separate a family of possible word meanings if
the truth values there distinguish every pair of distinct admissible predicates. -/
def Separates (sites : Set World) (family : Set (Set World)) : Prop :=
  ∀ P ∈ family, ∀ Q ∈ family,
    (∀ w ∈ sites, ObjectiveTruth w P ↔ ObjectiveTruth w Q) → P = Q

/-- With the composition rule fixed, grounded lexical observations identify
every expression exactly when the sites separate the admissible word meanings.
One lexical item suffices to witness failure of separation. -/
theorem grounded_identification_iff (v : V) (op : Set World → Set World → Set World)
    (sites : Set World) (family : Set (Set World)) :
    Separates sites family ↔ ∀ L R : V → Set World,
      (∀ x, L x ∈ family) → (∀ x, R x ∈ family) →
      (∀ x w, w ∈ sites → (ObjectiveTruth w (L x) ↔ ObjectiveTruth w (R x))) →
      sem (⟨L, op⟩ : Algebra V (Set World)) = sem ⟨R, op⟩ := by
  constructor
  · intro separates L R hL hR observations
    have eqn : L = R := funext (fun x => separates _ (hL x) _ (hR x) (observations x))
    rw [eqn]
  · intro identifies P hP Q hQ agree
    have eqn := identifies (fun _ => P) (fun _ => Q) (fun _ => hP) (fun _ => hQ) (fun _ => agree)
    exact congrFun eqn (.word v)

/-- For unrestricted predicates, every omitted world permits two meanings
that agree at every observed site. The empty predicate and the singleton
of the omitted world give an explicit pair. -/
theorem separates_all_predicates_iff (sites : Set World) :
    Separates sites Set.univ ↔ sites = Set.univ := by
  constructor
  · intro separates
    apply Set.eq_univ_of_forall
    intro w
    by_contra missing
    have eqn : (∅ : Set World) = {w} := by
      apply separates _ (Set.mem_univ _) _ (Set.mem_univ _)
      intro x hx
      have diff : x ≠ w := fun e => missing (e ▸ hx)
      simp [ObjectiveTruth, diff]
    exact Set.notMem_empty w (eqn ▸ Set.mem_singleton w)
  · rintro rfl P _ Q _ h
    exact Set.ext (fun w => h w (Set.mem_univ w))

/-- If every word names exactly one world, an exhaustive search may omit
one world. Two omitted worlds yield observationally identical names. -/
theorem separates_singleton_meanings_iff (sites : Set World) :
    Separates sites (Set.range (fun w : World => ({w} : Set World))) ↔ sitesᶜ.Subsingleton := by
  constructor
  · intro separates x hx y hy
    have eqn : ({x} : Set World) = {y} := by
      apply separates _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      intro w hw
      have h₁ : w ≠ x := fun e => hx (e ▸ hw)
      have h₂ : w ≠ y := fun e => hy (e ▸ hw)
      simp [ObjectiveTruth, h₁, h₂]
    exact Set.singleton_injective eqn
  · rintro atMostOne _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ agree
    apply congrArg (fun w : World => ({w} : Set World))
    by_cases hx : x ∈ sites
    · exact (agree x hx).mp rfl
    by_cases hy : y ∈ sites
    · exact ((agree y hy).mpr rfl).symm
    exact atMostOne hx hy

end DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
