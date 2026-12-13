import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import Mathlib.Order.Minimal

/-!
# Q13. The wheels, the man, and the number of subjects

How many bodies can one spiritual being inhabit, and how many beings can
inhabit one body? Could spiritual individuality be independent of the number
of physical locations through which an entity acts? What mathematical
property distinguishes one consciousness operating through a thousand bodies
from a thousand consciousnesses operating through one body in perfect coordination?

## Reading the two encounters

My answer is yes to independence as a possibility. The passages give no
numerical ceiling in either direction. Mark supplies positive testimony to
many unclean spirits in one man. Ezekiel supplies positive testimony to the
spirit of the living creature in the wheels. Whether a single created subject
literally inhabits several organisms at once remains open. To act through
something, to dwell in it, and to be the subject whose body it is are three
different claims.

In Ezekiel 1:15-28, the four wheels have eyes all around. A wheel within a
wheel can travel in any of four directions without first turning. The
strongest evidence of shared direction is the match across changes of mode.
The wheels go, stand still and rise with the creatures. Twice the prophet
gives a reason for this correspondence, the spirit in the wheels (vv. 20-21).
I take that explanation seriously. It allows a reach of agency beyond the
visible outline of a creature. A common life directing the whole and a
company of cherubim participating in one direction remain different readings.
Ezekiel 10:7,9,16-20 both identifies the cherubim and singles out one hand
passing coals. A shared trajectory leaves room for a local act. The voice
above the expanse and the glory of the enthroned LORD in 1:25-28 matter too.
Counting eyes, wheels or even voices cannot settle who experiences the vision
from within, or erase the distinction between the LORD and those attending him.

Mark 5:1-20 runs the problem in reverse. One voice gives a name in the
singular and a reason in the plural. Even if one distrusted the speaker,
the narrator independently calls the departing spirits plural in v. 13.
Jesus permits their request to enter the herd. About two thousand counts
swine. Assigning one spirit to each animal would require a correspondence
the account never gives. Nor does a herd's common fate disclose how many
animals each spirit entered. Most tellingly, the man remains when they go.
The one who now asks to accompany Jesus is sent home to bear witness to
mercy. An account of agency that loses this enduring human subject in the
count has missed the deliverance. This is no diagnostic rule for living people.

For divine indwelling, Romans 8:9-11,16 and 1 Corinthians 12:4-13 offer the
stronger positive case. One Spirit dwells in many and distributes different
gifts, while the recipients retain their own agency. Generalizing that
capacity to every created spirit requires a further premise.

## What the mathematics can count

First give every controller an actual copy of an arbitrary DDF state
machine. Each copy advances on every common input. An active controller
leaves a mark at each location it reaches. The record keeps the locations
and the set of distinct reports, losing repeated identical messages.
With matched initial states and transitions, even adaptive interrogations
see only the total area reached. A single center spanning a thousand
locations and a thousand centers sharing one location do of course have
different spatial records when locations are visible. If a witness can
tell only whether anything happened and which messages occurred, even
that reversal disappears. A subsequent report cannot undo the loss.
This concerns possible realizations of behavior. No premise gives a copy
an inner life or identifies a subject with a controller.

Then change the evidence. Suppose one has the complete *unlabeled* family
of location sets attainable by independently enabling any subset of the
controllers. Each controller has a fixed set of effects, joint effects
combine by union, and every location is read faithfully. No number or
names of controllers enter the data. Look for every attainable pattern
minimal among those containing some one location. Each such pattern must
be the whole footprint of a single controller. On finite sites these
patterns together suffice. They form the unique smallest family of
distinct footprints. The number of these patterns touching a location is
the exact minimum number of controllers there. A nested sequence is
especially informative. If each later site requires every earlier site,
and each can occur without the next, n sites force n different controllers
at the first site and one controller reaching all n. Prefixes attain the bound.

The limitation goes both ways. Even full support cannot see multiplicities
of identical footprints. Conversely, a common command can make separate
controllers appear indivisible if independent variation is missing. Neither
passage supplies the proposed counterfactual menu. A single departure and
a single arrival do not establish which other transfers were possible.
One subject could operate many independently variable faculties. Many
subjects could share a will or a public channel. Inferring personal identity
would need independent evidence connecting a particular controller to the
bearer of experience and responsibility across changes of location.

To test the model, use a simulator with concealed wiring. Retain only the
sets of lit sites under all combinations of switches. Failure of union
closure refutes this model for a complete record. Try coupling the switches
or duplicating one of them and compare the inferred minimum with the wiring.
The next question is which bounds survive a partial record or inhibition.

Primary texts consulted

* https://ebible.org/engwebp/EZK01.htm
* https://bible.usccb.org/bible/ezekiel/10
* https://ebible.org/engwebp/MRK05.htm
* https://bible.usccb.org/bible/romans/8
* https://bible.usccb.org/bible/1corinthians/12
-/

namespace DDF.Explorations.Q13

open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality

variable {C D S I X R V : Type}

/-- Site effects of a set of active controllers. Overlapping marks coalesce. -/
def effect (f : C → Set S) (onSet : Set C) : Set S :=
  {s | ∃ c ∈ onSet, s ∈ f c}

section CommonInput

/-- Different copies have separate state coordinates and the same public input.
The recorder keeps distinct emitted messages without counting repetitions. -/
def parallel (f : C → Set S) (m : Machine I X Bool R) :
    Machine I (C → X) (Set S) (Set R) where
  initial := fun _ => m.initial
  step x i c := m.step (x c) i
  act x := effect f {c | m.act (x c) = true}
  monitor x := Set.range fun c => m.monitor (x c)

/-- A single state can reach a whole area. -/
def broadcast (area : Set S) (m : Machine I X Bool R) :
    Machine I X (Set S) (Set R) where
  initial := m.initial
  step := m.step
  act x := if m.act x then area else ∅
  monitor x := {m.monitor x}

/-- The diagonal state is preserved through every transition, even for
machines whose actions or reports depend on the entire input history. -/
theorem common_input_profile [Nonempty C] (f : C → Set S) (m : Machine I X Bool R) :
    (parallel f m).profile = (broadcast (effect f Set.univ) m).profile := by
  symm
  refine profile_eq_of_projection _ _ (fun x _ => x) rfl (fun _ _ => rfl) ?_
  intro x
  apply Prod.ext
  · change (if m.act x then effect f Set.univ else ∅) = effect f {_c : C | m.act x = true}
    cases m.act x <;> simp [effect]
  · change {m.monitor x} = Set.range (fun _ : C => m.monitor x)
    exact Set.range_const.symm

/-- Even retaining every marked location does not recover the wiring. -/
theorem same_extent_same_probes [Nonempty C] [Nonempty D]
    (f : C → Set S) (g : D → Set S) (m : Machine I X Bool R)
    (area : effect f Set.univ = effect g Set.univ) (tell : Set S × Set R → V) :
    ∀ e, Probe.run (tell ∘ (parallel f m).profile) [] e =
      Probe.run (tell ∘ (parallel g m).profile) [] e := by
  apply (Probe.indistinguishable_iff _ _).2
  rw [common_input_profile, common_input_profile, area]

/-- A witness hears distinct messages and notices activity without locating it. -/
def pooled (f : C → Set S) (m : Machine I X Bool R) (h : List I) : Prop × Set R :=
  let v := (parallel f m).profile h
  (v.1.Nonempty, v.2)

theorem pooled_profile [Nonempty C] (f : C → Set S) (m : Machine I X Bool R)
    (live : (effect f Set.univ).Nonempty) :
    pooled f m = fun h => ((m.profile h).1 = true, {(m.profile h).2}) := by
  funext h
  unfold pooled
  rw [common_input_profile]
  change ((if m.act (m.state h) then effect f Set.univ else ∅).Nonempty,
    {m.monitor (m.state h)}) = (m.act (m.state h) = true, {m.monitor (m.state h)})
  cases m.act (m.state h) <;> simp [live]

/-- A thousand sites and one controller versus one site and a thousand
controllers. The explicit access restriction matters for this comparison. -/
theorem thousand_reversal (m : Machine I X Bool R) (tell : Prop × Set R → V) :
    ∀ e, Probe.run (tell ∘ pooled (fun _ : Unit => (Set.univ : Set (Fin 1000))) m) [] e =
      Probe.run (tell ∘ pooled (fun _ : Fin 1000 => (Set.univ : Set Unit)) m) [] e := by
  apply (Probe.indistinguishable_iff _ _).2
  rw [pooled_profile _ m ⟨0, (), Set.mem_univ _, Set.mem_univ _⟩,
    pooled_profile _ m ⟨(), 0, Set.mem_univ _, Set.mem_univ _⟩]

end CommonInput

section IndependentInputs

/-- Complete support under independent switches. Only effects are retained. -/
def patterns (f : C → Set S) : Set (Set S) := Set.range (effect f)

def UnionClosed (U : Set (Set S)) : Prop :=
  ∀ family : Set (Set S), family ⊆ U → ⋃₀ family ∈ U

/-- A required pattern is minimal for at least one marked site.
Minimality is relative to that site and is checked wholly in the data. -/
def required (U : Set (Set S)) : Set (Set S) :=
  {P | ∃ s : S, Minimal (fun Q : Set S => Q ∈ U ∧ s ∈ Q) P}

theorem pattern_iff (f : C → Set S) (P : Set S) :
    P ∈ patterns f ↔ ∀ s ∈ P, ∃ c, s ∈ f c ∧ f c ⊆ P := by
  constructor
  · rintro ⟨onSet, rfl⟩ s ⟨c, hc, hs⟩
    exact ⟨c, hs, fun _ ht => ⟨c, hc, ht⟩⟩
  · intro cover
    refine ⟨{c | f c ⊆ P}, Set.ext fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc, hs⟩
      exact (show f c ⊆ P from hc) hs
    · intro hs
      obtain ⟨c, hit, sub⟩ := cover s hs
      exact ⟨c, sub, hit⟩

theorem single_pattern (f : C → Set S) (c : C) : f c ∈ patterns f :=
  (pattern_iff f _).2 fun _ h => ⟨c, h, Set.Subset.rfl⟩

/-- Keep the same sites, records, and machines. With a common input these
two wirings agree on every probe. An isolated mark separates them as soon
as controllers can be activated independently. -/
theorem synchrony_and_separation (S : Type) [Nontrivial S] (m : Machine I X Bool R) :
    let one := fun _ : Unit => (Set.univ : Set S)
    let many := fun s : S => ({s} : Set S)
    (∀ e, Probe.run (parallel one m).profile [] e =
      Probe.run (parallel many m).profile [] e) ∧ patterns one ≠ patterns many := by
  intro one many
  constructor
  · have area : effect one Set.univ = effect many Set.univ := by
      ext s
      simp [one, many, effect]
    exact same_extent_same_probes one many m area id
  · intro eq
    obtain ⟨a, b, ne⟩ := exists_pair_ne S
    have ha : {a} ∈ patterns one := eq.symm ▸ single_pattern many a
    obtain ⟨_, _, sub⟩ := (pattern_iff one _).1 ha a (Set.mem_singleton a)
    exact ne (Set.mem_singleton_iff.mp (sub (Set.mem_univ b))).symm

theorem patterns_closed (f : C → Set S) : UnionClosed (patterns f) := by
  intro family sub
  apply (pattern_iff f _).2
  rintro s ⟨P, hP, hs⟩
  obtain ⟨c, hit, incl⟩ := (pattern_iff f P).1 (sub hP) s hs
  exact ⟨c, hit, fun _ h => ⟨P, hP, incl h⟩⟩

/-- The one controller covering the witness site must already cover the
entire minimal pattern. This direction needs no finiteness assumption. -/
theorem forced_footprints (f : C → Set S) : required (patterns f) ⊆ Set.range f := by
  rintro P ⟨s, ⟨hP, hs⟩, least⟩
  obtain ⟨c, hit, sub⟩ := (pattern_iff f P).1 hP s hs
  exact ⟨c, Set.Subset.antisymm sub (least ⟨single_pattern f c, hit⟩ sub)⟩

/-- Exact identification region for all candidate wirings, with no labels
or cardinalities in the observed family U. -/
theorem wiring_iff [Finite S] (U : Set (Set S)) (f : C → Set S) :
    patterns f = U ↔
      UnionClosed U ∧ required U ⊆ Set.range f ∧ Set.range f ⊆ U := by
  constructor
  · rintro rfl
    refine ⟨patterns_closed f, forced_footprints f, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact single_pattern f c
  · rintro ⟨closed, must, allowed⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨onSet, rfl⟩
      have eq : effect f onSet = ⋃₀ (f '' onSet) := by
        ext s
        constructor
        · rintro ⟨c, hc, hs⟩
          exact ⟨f c, ⟨c, hc, rfl⟩, hs⟩
        · rintro ⟨_, ⟨c, hc, rfl⟩, hs⟩
          exact ⟨c, hc, hs⟩
      rw [eq]
      exact closed _ fun _ h => allowed (Set.image_subset_range _ _ h)
    · intro P hP
      apply (pattern_iff f P).2
      intro s hs
      obtain ⟨Q, sub, minimal⟩ := exists_minimal_le_of_wellFoundedLT
        (fun Q : Set S => Q ∈ U ∧ s ∈ Q) P ⟨hP, hs⟩
      obtain ⟨c, rfl⟩ := must (show Q ∈ required U from ⟨s, minimal⟩)
      exact ⟨c, minimal.1.2, sub⟩

/-- Each required footprint can be assigned to a distinct actual controller.
The embedding preserves every site incidence simultaneously. -/
theorem required_embedding (f : C → Set S) :
    ∃ e : required (patterns f) ↪ C, ∀ p, f (e p) = p.val := by
  have h : ∀ p : required (patterns f), ∃ c, f c = p.val :=
    fun p => forced_footprints f p.property
  choose g hg using h
  have inj : Function.Injective g := by
    intro p q he
    exact Subtype.ext ((hg p).symm.trans ((congrArg f he).trans (hg q)))
  exact ⟨⟨g, inj⟩, hg⟩

/-- The same lower bound is attained at all sites by the canonical wiring. -/
theorem canonical_wiring [Finite S] (U : Set (Set S)) (closed : UnionClosed U) :
    patterns (fun p : required U => p.val) = U := by
  apply (wiring_iff _ _).2
  refine ⟨closed, fun P hP => ⟨⟨P, hP⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨_, hp⟩ := p.property
  exact hp.1.1

/-- The sharp local count depends only on the observed family. The first
conjunct realizes it, while the second applies to every finite realization. -/
theorem minimum_at_site [Finite S] (U : Set (Set S)) (closed : UnionClosed U) (s : S) :
    patterns (fun p : required U => p.val) = U ∧
    ∀ {J : Type} [Finite J] (f : J → Set S), patterns f = U →
      Nat.card {p : required U // s ∈ p.val} ≤ Nat.card {j : J // s ∈ f j} := by
  refine ⟨canonical_wiring U closed, ?_⟩
  intro J _ f eq
  subst U
  obtain ⟨e, he⟩ := required_embedding f
  let liftSite : {p : required (patterns f) // s ∈ p.val} → {j : J // s ∈ f j} :=
    fun p => ⟨e p.val, (he p.val).symm ▸ p.property⟩
  apply Nat.card_le_card_of_injective liftSite
  intro p q h
  exact Subtype.ext (e.injective (congrArg Subtype.val h))

/-- Even complete support cannot bound how many copies touch one site.
Every duplicate retains the full effect of the chosen original. -/
theorem unbounded_multiplicity [Finite S] (f : C → Set S) (c : C)
    (s : S) (hit : s ∈ f c) (n : ℕ) :
    ∃ g : C × Fin (n + 1) → Set S, patterns g = patterns f ∧
      ∃ e : Fin (n + 1) ↪ C × Fin (n + 1), ∀ i, s ∈ g (e i) := by
  refine ⟨fun k => f k.1, ?_, ⟨fun i => (c, i), fun _ _ h => congrArg Prod.snd h⟩,
    fun _ => hit⟩
  apply (wiring_iff _ _).2
  refine ⟨patterns_closed f, ?_, ?_⟩
  · intro P hP
    obtain ⟨d, hd⟩ := forced_footprints f hP
    exact ⟨(d, 0), hd⟩
  · rintro _ ⟨d, rfl⟩
    exact single_pattern f d.1

end IndependentInputs

section NestedEffects

/-- Later sites always imply earlier ones. No reverse implication holds.
Every site occurs somewhere, ruling out vacuous implication at the top. -/
def ChainData {n : ℕ} (x : Fin (n + 1) → S) (U : Set (Set S)) : Prop :=
  (∀ i, ∃ P ∈ U, x i ∈ P) ∧
  ∀ i j, (∀ P ∈ U, x i ∈ P → x j ∈ P) ↔ j ≤ i

/-- This forces both directions of multiplicity at once. All chosen
controllers touch site zero, and the last one touches every listed site. -/
theorem chain_forces_overlap {n : ℕ} (x : Fin (n + 1) → S) (f : C → Set S)
    (data : ChainData x (patterns f)) :
    ∃ e : Fin (n + 1) ↪ {c : C // x 0 ∈ f c},
      ∀ i j, x j ∈ f (e i).val ↔ j ≤ i := by
  obtain ⟨seen, order⟩ := data
  have isolating (i : Fin (n + 1)) :
      ∃ P ∈ patterns f, x i ∈ P ∧ ∀ j, x j ∈ P → j ≤ i := by
    by_cases h : i.val + 1 < n + 1
    · let k : Fin (n + 1) := ⟨i.val + 1, h⟩
      have step : i < k := Nat.lt_succ_self _
      have fail := mt (order i k).mp (not_le_of_gt step)
      obtain ⟨P, neg⟩ := not_forall.mp fail
      obtain ⟨hP, neg'⟩ := not_imp.mp neg
      obtain ⟨hi, hk⟩ := not_imp.mp neg'
      refine ⟨P, hP, hi, fun j hj => ?_⟩
      by_contra beyond
      have hkj : k ≤ j := Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge beyond))
      exact hk ((order j k).2 hkj P hP hj)
    · obtain ⟨P, hP, hi⟩ := seen i
      refine ⟨P, hP, hi, fun j _ => ?_⟩
      exact Fin.le_def.mpr (by omega)
  have each (i : Fin (n + 1)) :
      ∃ c : C, ∀ j, x j ∈ f c ↔ j ≤ i := by
    obtain ⟨P, hP, hi, cap⟩ := isolating i
    obtain ⟨c, hit, sub⟩ := (pattern_iff f P).1 hP _ hi
    exact ⟨c, fun j => ⟨fun hj => cap j (sub hj),
      fun le => (order i j).2 le _ (single_pattern f c) hit⟩⟩
  choose g hg using each
  let pick : Fin (n + 1) → {c : C // x 0 ∈ f c} :=
    fun i => ⟨g i, (hg i 0).2 (Fin.zero_le i)⟩
  have inj : Function.Injective pick := by
    intro i j he
    have same : g i = g j := congrArg Subtype.val he
    apply le_antisymm
    · exact (hg j i).1 (same ▸ (hg i i).2 le_rfl)
    · exact (hg i j).1 (same.symm ▸ (hg j j).2 le_rfl)
  exact ⟨⟨pick, inj⟩, hg⟩

/-- Prefixes realize the exact bound with only n + 1 controllers. -/
theorem chain_attained (n : ℕ) :
    ChainData id (patterns (fun i : Fin (n + 1) => {j | j ≤ i})) := by
  let f : Fin (n + 1) → Set (Fin (n + 1)) := fun i => {j | j ≤ i}
  constructor
  · exact fun i => ⟨f i, single_pattern f i, show i ≤ i from le_rfl⟩
  · intro i j
    constructor
    · exact fun h => h (f i) (single_pattern f i) (show i ≤ i from le_rfl)
    · rintro h _ ⟨onSet, rfl⟩ ⟨c, hc, hi⟩
      exact ⟨c, hc, le_trans h hi⟩

end NestedEffects

#print axioms common_input_profile
#print axioms same_extent_same_probes
#print axioms thousand_reversal
#print axioms synchrony_and_separation
#print axioms wiring_iff
#print axioms required_embedding
#print axioms canonical_wiring
#print axioms minimum_at_site
#print axioms unbounded_multiplicity
#print axioms chain_forces_overlap
#print axioms chain_attained

end DDF.Explorations.Q13
