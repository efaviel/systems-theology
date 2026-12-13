import DDF.Metaphysics
import DDF.Theology.ClassicalAttributesCoherence
import DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence
import DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Closeds

/-!
# What can an intelligent sustainer understand from its own exercise?

A plan p is an outward exercise of support. C p lists the occurrences it
leaves possible. Occurrence is independent data. We do not identify the
intrinsic source with this plan, or assume that enablement implies occurrence.
See docs/research/theology/divine-knowledge.md for the support argument.
-/

namespace DDF.Research.ParticularUnderstanding

set_option autoImplicit false

variable {E P : Type}

/-- A reduction q < p withdraws some directed activity. All actual tokens
remain enabled at p. No reduction would still cover all of them. -/
def MinimalFor [PartialOrder P] (C : P → Set E) (p : P) (s : Set E) : Prop :=
  s ⊆ C p ∧ ∀ q, q < p → ¬ s ⊆ C q

/-- At least one history can be served minimally by this exercise. -/
def Live [PartialOrder P] (C : P → Set E) (p : P) : Prop :=
  MinimalFor C p (C p)

/-- The smaller exercise removes this possibility and leaves all the
others that were available at p. The occurrence of e is not a premise. -/
def Cut [PartialOrder P] (C : P → Set E) (p : P) (e : E) (q : P) : Prop :=
  q < p ∧ e ∉ C q ∧ ∀ x ∈ C p, x ≠ e → x ∈ C q

def Independent [PartialOrder P] (C : P → Set E) (p : P) : Prop :=
  ∀ e ∈ C p, ∃ q, Cut C p e q

section Local
variable [PartialOrder P] {C : P → Set E} {p : P} {s t : Set E} {e : E}

theorem MinimalFor.live (h : MinimalFor C p s) : Live C p :=
  ⟨Set.Subset.rfl, fun q lt sub => h.2 q lt (h.1.trans sub)⟩

theorem MinimalFor.included (h : MinimalFor C p s) (cut : ∃ q, Cut C p e q) :
    e ∈ s := by
  obtain ⟨q, lt, _, keep⟩ := cut
  by_contra no
  exact h.2 q lt (fun x hx => keep x (h.1 hx) (fun eq => no (eq ▸ hx)))

/-- Removing one occurrence is a complete test, even on infinite types.
Neither monotonicity, awareness nor a finite set of alternative plans is used. -/
theorem forced_iff (live : Live C p) :
    (∀ s, MinimalFor C p s → e ∈ s) ↔ ∃ q, Cut C p e q := by
  classical
  constructor
  · intro forced
    let rest := {x | x ∈ C p ∧ x ≠ e}
    have no : ¬ MinimalFor C p rest := fun h => (forced rest h).2 rfl
    have smaller : ∃ q, q < p ∧ rest ⊆ C q := by
      by_contra! bad
      exact no ⟨fun _ h => h.1, bad⟩
    obtain ⟨q, lt, keep⟩ := smaller
    refine ⟨q, lt, ?_, fun x hx ne => keep ⟨hx, ne⟩⟩
    intro still
    apply live.2 q lt
    intro x hx
    by_cases eq : x = e
    · exact eq.symm ▸ still
    · exact keep ⟨hx, eq⟩
  · exact fun cut _ h => h.included cut

theorem MinimalFor.exactly (h : MinimalFor C p s) (cuts : Independent C p) :
    s = C p :=
  Set.Subset.antisymm h.1 fun e he => h.included (cuts e he)

/-- Every ambiguity has a witness with only one missing occurrence. -/
theorem ambiguity (live : Live C p) (possible : e ∈ C p)
    (no : ¬ ∃ q, Cut C p e q) :
    MinimalFor C p {x | x ∈ C p ∧ x ≠ e} ∧ {x | x ∈ C p ∧ x ≠ e} ≠ C p := by
  obtain ⟨s, hs, miss⟩ := not_forall.mp (mt (forced_iff live).mp no)
    |>.imp fun _ h => not_imp.mp h
  refine ⟨⟨fun _ h => h.1, fun q lt keep => hs.2 q lt fun x hx =>
    keep ⟨hs.1 hx, fun eq => miss (eq ▸ hx)⟩⟩, ?_⟩
  intro eq
  have bad : e ∈ {x | x ∈ C p ∧ x ≠ e} := eq.symm ▸ possible
  exact bad.2 rfl

/-- The equivalence is uniform over unrestricted possible sets of occurrences.
Its sufficient direction also holds for any further restriction of that class. -/
theorem identifies_iff (live : Live C p) :
    (∀ s t, MinimalFor C p s → MinimalFor C p t → s = t) ↔ Independent C p := by
  constructor
  · intro same e he
    apply (forced_iff live).mp
    intro s hs
    rw [same _ _ hs live]
    exact he
  · exact fun cuts _ _ hs ht => (hs.exactly cuts).trans (ht.exactly cuts).symm

/-- What a mistaken causal account could still get right. -/
theorem two_accounts_iff {B : P → Set E} (real : Live C p) (proposed : Live B p) :
    (∀ s t, MinimalFor C p s → MinimalFor B p t → s = t) ↔
      C p = B p ∧ Independent C p ∧ Independent B p := by
  constructor
  · intro same
    exact ⟨same _ _ real proposed,
      (identifies_iff real).mp (fun _ _ a b =>
        (same _ _ a proposed).trans (same _ _ b proposed).symm),
      (identifies_iff proposed).mp (fun _ _ a b =>
        (same _ _ real a).symm.trans (same _ _ real b))⟩
  · rintro ⟨agree, first, second⟩ _ _ a b
    exact (a.exactly first).trans (agree.trans (b.exactly second).symm)

end Local

/-! ## Deriving causal accuracy from practical competence on single cases -/

section Calibration
variable [SemilatticeInf P] {C B : P → Set E} {p : P} {e : E}

/-- Combining two restrictions keeps precisely the possibilities that
survive both. This rules out certain redundant routes of support. -/
def Intersects (C : P → Set E) : Prop :=
  ∀ p q, C (p ⊓ q) = C p ∩ C q

theorem Intersects.mono (h : Intersects C) : Monotone C := by
  intro p q pq x hx
  have both : x ∈ C (p ⊓ q) := by rwa [inf_eq_left.mpr pq]
  rw [h] at both
  exact both.2

/-- The least successful exercise for a single possible token determines
which other plans can enable it. -/
theorem single_iff (h : Intersects C) (plan : MinimalFor C p {e}) (q : P) :
    e ∈ C q ↔ p ≤ q := by
  have yes := plan.1 (Set.mem_singleton e)
  refine ⟨fun he => ?_, fun le => h.mono le yes⟩
  by_contra bad
  have lt : p ⊓ q < p := lt_of_le_not_ge inf_le_left
    (fun le => bad (le.trans inf_le_right))
  apply plan.2 _ lt
  rw [h]
  exact Set.singleton_subset_iff.mpr ⟨yes, he⟩

/-- The judgment of the causal law can initially be false. If the same
single-target plans are minimal under both accounts, no error in the entire
law survives. The actual set of occurrences is absent from the premises. -/
theorem calibration (real : Intersects C) (proposed : Intersects B)
    (skill : ∀ e : E, ∃ p, MinimalFor C p {e} ∧ MinimalFor B p {e}) :
    C = B := by
  funext q
  ext e
  obtain ⟨p, hp, hb⟩ := skill e
  exact (single_iff real hp q).trans (single_iff proposed hb q).symm

/-- A general ability to withhold support from just one possibility can
be restricted to the exercise actually under consideration. -/
theorem restrict_withdrawal (h : Intersects C)
    (avail : ∀ e ∈ C p, ∃ r, e ∉ C r ∧ ∀ x ∈ C p, x ≠ e → x ∈ C r) :
    Independent C p := by
  intro e he
  obtain ⟨r, no, keep⟩ := avail e he
  have miss : e ∉ C (p ⊓ r) := by rw [h]; exact fun hy => no hy.2
  refine ⟨p ⊓ r, lt_of_le_not_ge inf_le_left (fun le => miss (h.mono le he)), miss, ?_⟩
  rw [h]
  exact fun x hx ne => ⟨hx, keep x hx ne⟩

end Calibration

/-! ## From two-way discrimination to selective withdrawal -/

section Finite
variable [Lattice P] [OrderBot P] {C : P → Set E} {p : P}

def PairwisePower (C : P → Set E) : Prop :=
  ∀ e x : E, x ≠ e → ∃ r, e ∉ C r ∧ x ∈ C r

def Combines (C : P → Set E) : Prop := ∀ p q, C (p ⊔ q) = C p ∪ C q

private theorem combine_finite (join : Combines C) (off : C ⊥ = ∅)
    (power : PairwisePower C) (e : E) (s : Finset E) (absent : e ∉ s) :
    ∃ r, e ∉ C r ∧ ∀ x ∈ s, x ∈ C r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, by simp [off], by simp⟩
  | @insert x s _ ih =>
    have ne : x ≠ e := by rintro rfl; exact absent (Finset.mem_insert_self _ _)
    obtain ⟨r, no, keep⟩ := ih (fun h => absent (Finset.mem_insert_of_mem h))
    obtain ⟨v, no', yes⟩ := power e x ne
    refine ⟨v ⊔ r, ?_, ?_⟩
    · rw [join]
      exact fun h => h.elim no' no
    · rw [join]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | other
      · exact .inl yes
      · exact .inr (keep y other)

/-- Pairwise control of possibilities does not require knowing which
are actual. Only the enabled possibilities at the given plan must be finite. -/
theorem finite_independent (meet : Intersects C) (join : Combines C) (off : C ⊥ = ∅)
    (power : PairwisePower C) (finite : (C p).Finite) : Independent C p := by
  classical
  apply restrict_withdrawal meet
  intro e _
  obtain ⟨r, no, keep⟩ := combine_finite join off power e (finite.toFinset.erase e)
    (Finset.notMem_erase _ _)
  exact ⟨r, no, fun x hx ne => keep x (Finset.mem_erase.mpr ⟨ne, finite.mem_toFinset.mpr hx⟩)⟩

/-- Neither the occurrence judgment nor the account of the mechanism is
assumed accurate. Both are derived. The second conclusion includes what
would remain enabled under every other exercise. -/
theorem understanding {B : P → Set E} {actual judged : Set E}
    (real : Intersects C) (theory : Intersects B)
    (skill : ∀ e : E, ∃ r, MinimalFor C r {e} ∧ MinimalFor B r {e})
    (join : Combines C) (off : C ⊥ = ∅) (power : PairwisePower C)
    (finite : (C p).Finite)
    (success : MinimalFor C p actual) (reason : MinimalFor B p judged) :
    judged = actual ∧ B = C ∧
      ∀ e ∈ actual, ∃ q, Cut C p e q ∧ Cut B p e q := by
  have correct := calibration real theory skill
  subst B
  have cuts := finite_independent real join off power finite
  refine ⟨(reason.exactly cuts).trans (success.exactly cuts).symm, rfl, ?_⟩
  intro e he
  obtain ⟨q, cut⟩ := cuts e (success.1 he)
  exact ⟨q, cut, cut⟩

end Finite

/-! ## The agent's judgment in DDF productive agency -/

section Action
open DDF.Metaphysics
variable {Act Person : Type} [SemilatticeInf P] {C B : P → Set E} {p : P}

theorem minimal_unique (meet : Intersects C) {s : Set E} {q : P}
    (hp : MinimalFor C p s) (hq : MinimalFor C q s) : p = q := by
  have both : s ⊆ C (p ⊓ q) := by rw [meet]; exact fun x hx => ⟨hp.1 hx, hq.1 hx⟩
  have a : p ≤ p ⊓ q := by
    by_contra h
    exact hp.2 _ (lt_of_le_not_ge inf_le_left h) both
  have b : q ≤ p ⊓ q := by
    by_contra h
    exact hq.2 _ (lt_of_le_not_ge inf_le_right h) both
  exact le_antisymm (a.trans inf_le_right) (b.trans inf_le_left)

/-- The existing DDF predicate explicitly requires understanding to be true.
Here the agency's own selection rule, its actual success and an intervention
test imply that equality. Every different judgment would fail the task. -/
theorem productive (A : ProductiveAgency Act Person (Set E) P) (a : Act) (i : Person)
    (real : Intersects C) (theory : Intersects B)
    (skill : ∀ e : E, ∃ r, MinimalFor C r {e} ∧ MinimalFor B r {e})
    (meaning : ∀ r g, A.fitting i r g ↔ MinimalFor B g r)
    (intent : A.intends a i = true) (dispatch : ∀ g, A.dispatch i g = some (i,g))
    (success : MinimalFor C (A.selected a i) (A.need i))
    (cuts : Independent C (A.selected a i)) (rival : ∃ r, r ≠ A.need i) :
    A.knowinglyGives a i (A.selected a i) ∧
      ∀ r, r ≠ A.need i → ¬ A.meetsNeed i (A.deliveredFor a i r) := by
  have correct := calibration real theory skill
  subst B
  have selected (r) : MinimalFor C (A.selectGift a i r) r :=
    (meaning _ _).mp (A.selectionFits a i r)
  have knows : A.understands a i = A.need i :=
    (identifies_iff success.live).mpr cuts _ _ (selected _) success
  have sensitive : ∀ r, r ≠ A.need i → ¬ A.meetsNeed i (A.deliveredFor a i r) := by
    rintro r ne ⟨g, received, fits⟩
    have sent : A.selectGift a i r = g := by
      simp [ProductiveAgency.deliveredFor, intent, dispatch] at received
      exact received
    rw [← sent] at fits
    have same := minimal_unique real ((meaning _ _).mp fits) success
    have forR := selected r
    rw [same] at forR
    exact ne ((identifies_iff success.live).mpr cuts _ _ forR success)
  obtain ⟨r, ne⟩ := rival
  refine ⟨⟨knows, rfl, ?_, r, sensitive r ne⟩, sensitive⟩
  simp [ProductiveAgency.delivered, ProductiveAgency.deliveredFor,
    ProductiveAgency.selected, intent, dispatch]

end Action

/-! ## Truth at a subject, freedom and the limits of a fixed exercise -/

section History
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)

variable [PartialOrder P] {W : Type} {C : P → Set E}
    {plan : W → P} {occurs : W → Set E}

/-- The information frame need only preserve the source's own exercise.
No knowledge of the occurrence set or of arbitrary world facts is supplied. -/
theorem knows_actual (I : KripkeFrame W)
    (self : ∀ u v, I.access u v → plan u = plan v)
    (fit : ∀ w, MinimalFor C (plan w) (occurs w))
    (control : ∀ w, Independent C (plan w)) (u : W) (Q : Set (Set E))
    (trueHere : occurs u ∈ Q) :
    u ∈ I.box {v | occurs v ∈ Q} := by
  intro v edge
  change occurs v ∈ Q
  rw [(fit v).exactly (control v), ← self u v edge, ← (fit u).exactly (control u)]
  exact trueHere

/-- The same exercise cannot give two different minimal histories when
individual withdrawal is possible. Applying this to the prior permission
itself would rule out the proposed freedom. -/
theorem variation_requires_different_exercise
    (fit : ∀ w, MinimalFor C (plan w) (occurs w))
    (control : ∀ w, Independent C (plan w)) {u v : W}
    (varies : occurs u ≠ occurs v) : plan u ≠ plan v := by
  intro same
  apply varies
  rw [(fit u).exactly (control u), (fit v).exactly (control v), same]

/-- Any information frame not distinguishing a pair of otherwise identical
copies still supports every fact about the original history. -/
def copyInfo (W X : Type) : KripkeFrame (W × X) := ⟨fun u v => u.1 = v.1⟩

omit [PartialOrder P] in
theorem knows_base {X : Type} (u : W × X) (Q : Set W) :
    u ∈ (copyInfo W X).box {v | v.1 ∈ Q} ↔ u.1 ∈ Q := by
  constructor
  · exact fun h => h u rfl
  · intro h v edge
    change u.1 = v.1 at edge
    change v.1 ∈ Q
    exact edge ▸ h

omit [PartialOrder P] in
theorem not_every_fact (w : W) (b : Bool) :
    ¬ OmniscientAt (copyInfo W Bool) (w,b) := by
  intro all
  have bad := ((omniscientAt_iff _ _).mp all (w,!b)).mp rfl
  have no := congrArg Prod.snd bad
  cases b <;> contradiction

end History

/-! ## A blind spot inside a competent creator's domain -/

namespace Shared

open DDF.Metaphysics
open DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions
  (AllTen canonicalCosmos canonicalCosmos_allTen)
open DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain
  (TrialDraw root_election_commutes_with_creation responsiveTrial)
open DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence
  (verticalConcurrence)
open DDF.Rivals.ClassicalThomisticSimplicity (DivineSimplicity CreativeLaws)
open DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain
  (root_trial_realizes_source_agency)

/-- Two ways the same individual could act. A true plan enables both.
The particular outcome belongs to the creature's input. -/
def run (p x : Bool) : Option Bool :=
  verticalConcurrence (fun _ : Unit => id) ()
    (if p then .full else .withdrawn) x

def allows (p : Bool) : Set Bool := {x | run p x = some x}

theorem on : allows true = Set.univ := by ext x; exact iff_of_true rfl trivial
theorem off : allows false = ∅ := by ext x; simp [allows, run, verticalConcurrence]

theorem any_nonempty (s : Set Bool) (h : s.Nonempty) :
    MinimalFor allows true s := by
  refine ⟨by rw [on]; exact Set.subset_univ _, ?_⟩
  rintro (_ | _) lt sub
  · rw [off] at sub
    obtain ⟨x,hx⟩ := h
    exact sub hx
  · exact (lt_irrefl _ lt).elim

theorem complete_skill :
    Intersects allows ∧ Combines allows ∧
    (∀ x : Bool, MinimalFor allows true {x}) ∧ ¬ Independent allows true := by
  refine ⟨?_, ?_, fun x => any_nonempty _ ⟨x,rfl⟩, ?_⟩
  · intro p q
    ext x
    change run (p ⊓ q) x = some x ↔ run p x = some x ∧ run q x = some x
    cases p <;> cases q <;> cases x <;> decide
  · intro p q
    ext x
    change run (p ⊔ q) x = some x ↔ run p x = some x ∨ run q x = some x
    cases p <;> cases q <;> cases x <;> decide
  · intro independent
    have eq := (any_nonempty {true} ⟨true,rfl⟩).exactly independent
    have wrong : false ∈ ({true} : Set Bool) := eq.symm ▸ (show false ∈ allows true from rfl)
    contradiction

noncomputable def choose (s : Set Bool) : Bool := by
  classical
  exact if s.Nonempty then true else false

theorem choose_fits (s : Set Bool) : MinimalFor allows (choose s) s := by
  classical
  by_cases h : s.Nonempty
  · simpa [choose,h] using any_nonempty s h
  · have empty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [show choose s = false by simp [choose,h], empty]
    refine ⟨Set.empty_subset _, fun p lt => ?_⟩
    cases p <;> contradiction

/-- The actual response is x. The assessment always takes the first
possibility. The policy can still distinguish need from no need. -/
noncomputable def agency (x : Bool) : ProductiveAgency Unit Unit (Set Bool) Bool where
  priorChoice _ _ := False
  need _ := {x}
  understands _ _ := {false}
  intends _ _ := true
  fitting _ s p := MinimalFor allows p s
  selectGift _ _ := choose
  selectionFits _ _ := choose_fits
  dispatch i g := some (i,g)

theorem chosen (x : Bool) : (agency x).selected () () = true := by
  change choose {false} = true
  simp [choose]

theorem optimal_but_mistaken :
    let A := agency true
    A.intends () () = true ∧ A.meetsNeed () (A.delivered () ()) ∧
    (∃ r, ¬ A.meetsNeed () (A.deliveredFor () () r)) ∧
    A.understands () () ≠ A.need () ∧ ¬ A.knowinglyGives () () true := by
  dsimp only
  have wrong : (agency true).understands () () ≠ (agency true).need () := by
    change ({false} : Set Bool) ≠ {true}
    simp
  refine ⟨rfl, ⟨true, ?_, any_nonempty _ ⟨true,rfl⟩⟩, ⟨∅, ?_⟩, wrong, fun h => wrong h.1⟩
  · exact congrArg (fun g => some ((),g)) (chosen true)
  · rintro ⟨g, eq, fit⟩
    have none : choose ∅ = false := by simp [choose]
    change some ((),choose ∅) = some ((),g) at eq
    have geq : false = g := none.symm.trans (congrArg Prod.snd (Option.some.inj eq))
    subst g
    have impossible : true ∈ allows false := fit.1 rfl
    rw [off] at impossible
    exact impossible

/-- The actor is the actual source of the ladder. Being 2 belongs to the
source's elected roster on every draw. We extend that being's history by
one new free response, keeping the entire original trial intact. -/
noncomputable def realization (d : TrialDraw) (actor : Fin 4) (p x : Bool) : Option Bool := by
  classical
  exact if canonicalCosmos.decisionTrial.agency.terminates d actor 2 then run p x else none

theorem source_acts (d : TrialDraw) (a : Fin 4) :
    canonicalCosmos.decisionTrial.agency.terminates d a 2 ↔ a = canonicalCosmos.source := by
  have elected := root_election_commutes_with_creation responsiveTrial d
  rw [show canonicalCosmos.decisionTrial = responsiveTrial from rfl, elected.2.2.2.2.1, elected.1]
  have present := ((elected.2.2.2.2.2 canonicalCosmos.source).mpr rfl).2
  rw [elected.2.2.1] at present
  exact ⟨And.left, fun h => ⟨h,present⟩⟩

theorem full_ladder_counterexample (d : TrialDraw) :
    AllTen canonicalCosmos ∧
    DivineSimplicity canonicalCosmos.decisionTrial.agency ∧
    CreativeLaws canonicalCosmos.decisionTrial.agency ∧
    (∀ a p x, realization d a p x = some x ↔ a = canonicalCosmos.source ∧ p = true) ∧
    (∀ x, realization d canonicalCosmos.source false x = none) ∧
    (∀ x, MinimalFor allows ((agency x).selected () ()) {x}) ∧
    (∀ Q : Set TrialDraw, (d,true) ∈ (copyInfo TrialDraw Bool).box {v | v.1 ∈ Q} ↔ d ∈ Q) ∧
    (d,true) ∉ (copyInfo TrialDraw Bool).box {v | v.2 = true} ∧
    ¬ (agency true).knowinglyGives () () true := by
  have simple := root_trial_realizes_source_agency canonicalCosmos.decisionTrial
  refine ⟨canonicalCosmos_allTen, simple.1, simple.2, ?_, ?_, ?_,
    knows_base (d,true), fun knows => Bool.noConfusion (knows (d,false) rfl),
    optimal_but_mistaken.2.2.2.2⟩
  · intro a p x
    by_cases same : a = canonicalCosmos.source <;> cases p <;>
      simp [realization, source_acts, run, same, verticalConcurrence]
  · intro x
    simp [realization, source_acts, run, verticalConcurrence]
  · intro x
    rw [chosen]
    exact any_nonempty _ ⟨x,rfl⟩

end Shared

/-! ## Keeping alternatives open for an independent reason -/

namespace Options

variable {Q : Type} [PartialOrder P] {C : P → Set E} {p : Q → P}
    {keep : Q → Set E} {s t : Set E}

/-- The actual acts s are held fixed across the comparisons. At q there is
also a reason to keep every member of keep q possible even when unused. -/
def Serves (C : P → Set E) (p : Q → P) (keep : Q → Set E) (s : Set E) : Prop :=
  ∀ q, MinimalFor C (p q) (s ∪ keep q)

def Hidden (keep : Q → Set E) : Set E := {e | ∀ q, e ∈ keep q}

/-- A particular fact is determined when one exercise has no independent
reason to keep that particular possibility open. -/
theorem compatible_iff (fit : Serves C p keep s) (cuts : ∀ q, Independent C (p q)) :
    Serves C p keep t ↔ ∀ e, e ∉ Hidden keep → (e ∈ t ↔ e ∈ s) := by
  classical
  constructor
  · intro other e visible
    obtain ⟨q, absent⟩ := not_forall.mp visible
    have eq := ((other q).exactly (cuts q)).trans ((fit q).exactly (cuts q)).symm
    have same : e ∈ t ∪ keep q ↔ e ∈ s ∪ keep q := by rw [eq]
    simpa [absent] using same
  · intro same q
    have eq : t ∪ keep q = s ∪ keep q := by
      ext e
      by_cases h : e ∈ keep q
      · simp [h]
      · simp [h, same e (fun all => h (all q))]
    rw [eq]
    exact fit q

/-- Freely assigning a truth value to each permanently reserved possibility
gives every compatible account, without duplication. -/
def variants (fit : Serves C p keep s) (cuts : ∀ q, Independent C (p q)) :
    {t : Set E // Serves C p keep t} ≃ Set (Hidden keep) where
  toFun t := {e | e.val ∈ t.val}
  invFun u := ⟨{e | (e ∈ s ∧ e ∉ Hidden keep) ∨ ∃ h : e ∈ Hidden keep, ⟨e,h⟩ ∈ u}, by
    apply (compatible_iff fit cuts).mpr
    intro e he
    simp [he]⟩
  left_inv t := by
    apply Subtype.ext
    ext e
    change ((e ∈ s ∧ e ∉ Hidden keep) ∨ ∃ _ : e ∈ Hidden keep, e ∈ t.val) ↔ e ∈ t.val
    by_cases mem : e ∈ Hidden keep
    · simp [mem]
    · simp [mem, (compatible_iff fit cuts).mp t.property e mem]
  right_inv u := by
    ext e
    change ((e.val ∈ s ∧ e.val ∉ Hidden keep) ∨
      ∃ h : e.val ∈ Hidden keep, (⟨e.val,h⟩ : Hidden keep) ∈ u) ↔ e ∈ u
    simp [e.property]

theorem count [Finite E] (fit : Serves C p keep s) (cuts : ∀ q, Independent C (p q)) :
    Nat.card {t : Set E // Serves C p keep t} = 2 ^ Nat.card (Hidden keep) := by
  rw [Nat.card_congr (variants fit cuts)]
  let _ := Fintype.ofFinite (Hidden keep)
  simp only [Nat.card_eq_fintype_card, Fintype.card_set]

theorem complete_iff (fit : Serves C p keep s) (cuts : ∀ q, Independent C (p q)) :
    (∀ t, Serves C p keep t → t = s) ↔ ∀ e, ∃ q, e ∉ keep q := by
  classical
  constructor
  · intro all e
    by_contra! always
    have hidden : e ∈ Hidden keep := always
    have yes : Serves C p keep (insert e s) := by
      apply (compatible_iff fit cuts).mpr
      intro x hx
      have ne : x ≠ e := fun eq => hx (eq.symm ▸ hidden)
      simp [ne]
    have no : Serves C p keep (s \ {e}) := by
      apply (compatible_iff fit cuts).mpr
      intro x hx
      have ne : x ≠ e := fun eq => hx (eq.symm ▸ hidden)
      simp [ne]
    have present : e ∈ s := all _ yes ▸ Set.mem_insert e s
    have absent : e ∈ s \ {e} := (all _ no).symm ▸ present
    exact absent.2 rfl
  · intro free t h
    ext e
    obtain ⟨q, absent⟩ := free e
    exact (compatible_iff fit cuts).mp h e (fun reserved => absent (reserved q))

/-- Neither a fully unreserved comparison nor a presupposed correct judgment
is needed. The causal law and the occurrence judgment are both conclusions. -/
theorem reasoned {Plan : Type} [Lattice Plan] [OrderBot Plan]
    {p : Q → Plan} {C B : Plan → Set E}
    (real : Intersects C) (theory : Intersects B)
    (skill : ∀ e : E, ∃ r, MinimalFor C r {e} ∧ MinimalFor B r {e})
    (join : Combines C) (off : C ⊥ = ∅) (power : PairwisePower C)
    (finite : ∀ q, (C (p q)).Finite)
    (actual : Serves C p keep s) (judged : Serves B p keep t)
    (free : ∀ e, ∃ q, e ∉ keep q) :
    t = s ∧ B = C := by
  have correct := calibration real theory skill
  subst B
  exact ⟨(complete_iff actual
    (fun q => finite_independent real join off power (finite q))).mpr free _ judged, rfl⟩

end Options

/-! ## What survives the infinite case? -/

namespace Limits

open TopologicalSpace
variable {X : Type} [TopologicalSpace X]

def enables (p : Closeds X) : Set X := p

theorem exact_closure (p : Closeds X) (s : Set X) :
    MinimalFor enables p s ↔ closure s = enables p := by
  constructor
  · intro h
    have le : Closeds.closure s ≤ p := Closeds.closure_le.mpr h.1
    have eq : Closeds.closure s = p := by
      by_contra ne
      exact h.2 _ (lt_of_le_of_ne le ne) subset_closure
    exact congrArg enables eq
  · intro eq
    have same : Closeds.closure s = p := Closeds.ext eq
    refine ⟨Closeds.closure_le.mp same.le, ?_⟩
    intro q lt covers
    exact lt.not_ge (same ▸ (show Closeds.closure s ≤ q from Closeds.closure_le.mpr covers))

theorem closed_recovery {s t : Set X} {p : Closeds X} (hs : IsClosed s) (ht : IsClosed t)
    (one : MinimalFor enables p s) (two : MinimalFor enables p t) : s = t := by
  simpa only [hs.closure_eq, ht.closure_eq] using
    ((exact_closure p s).mp one).trans ((exact_closure p t).mp two).symm

/-- All the finite theorem's structural premises and single-case skills
hold on the real line. Missing just one point of actuality is undetectable. -/
theorem missing_one (x : ℝ) :
    Intersects (enables (X := ℝ)) ∧ Combines (enables (X := ℝ)) ∧
    enables (⊥ : Closeds ℝ) = ∅ ∧ PairwisePower (enables (X := ℝ)) ∧
    (∀ e : ℝ, ∃ r, MinimalFor enables r {e}) ∧
    MinimalFor enables (⊤ : Closeds ℝ) Set.univ ∧
    MinimalFor enables (⊤ : Closeds ℝ) {x}ᶜ ∧
    ({x}ᶜ : Set ℝ) ≠ Set.univ := by
  refine ⟨Closeds.coe_inf, Closeds.coe_sup, Closeds.coe_bot, ?_, ?_, ?_, ?_, ?_⟩
  · intro e y ne
    exact ⟨⟨{y}, isClosed_singleton⟩, fun eq => ne (Set.mem_singleton_iff.mp eq).symm, rfl⟩
  · exact fun e => ⟨Closeds.closure {e}, (exact_closure _ _).mpr rfl⟩
  · rw [exact_closure, closure_univ]
    exact Closeds.coe_top.symm
  · rw [exact_closure, closure_compl_singleton]
    exact Closeds.coe_top.symm
  · intro eq
    have bad : x ∈ ({x}ᶜ : Set ℝ) := eq.symm ▸ Set.mem_univ x
    exact bad rfl

end Limits

/-! ## Positive and negative controls for the interpretation -/

namespace TwoActs

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt)
open Options

/-- A plan contains controls. Each act uses the oppositely labeled control.
The labels of controls are not themselves names of acts. -/
def wired (p : Set Bool) : Set Bool := {x | (!x) ∈ p}

theorem inverse (s : Set Bool) : wired (wired s) = s := by
  ext x
  change (!(!x)) ∈ s ↔ x ∈ s
  simp

theorem meet : Intersects wired := fun _ _ => rfl
theorem join : Combines wired := fun _ _ => rfl
theorem power : PairwisePower wired := by
  intro e x ne
  refine ⟨{!x}, ?_, rfl⟩
  change ¬ (!e) = (!x)
  simpa using Ne.symm ne

theorem aims (s : Set Bool) : MinimalFor wired (wired s) s := by
  constructor
  · rw [inverse]
  · intro q lt covers
    exact lt.not_ge (by simpa only [inverse] using meet.mono covers)

theorem skill (e : Bool) :
    ∃ r, MinimalFor wired r {e} ∧ MinimalFor wired r {e} :=
  ⟨wired {e}, aims _, aims _⟩

theorem selective (p : Set Bool) : Independent wired p :=
  finite_independent meet join rfl power (Set.toFinite _)

/-- Every choice remains possible if all support is retained to preserve
options. Each nonempty singleton can be the actual response or the agent's
judgment. There is perfect power to separate and perfect causal skill. -/
theorem keep_everything :
    PairwisePower wired ∧ (∀ p, Independent wired p) ∧
    (∀ e, ∃ r, MinimalFor wired r {e} ∧ MinimalFor wired r {e}) ∧
    (∀ s, Serves wired (fun _ : Unit => Set.univ) (fun _ => Set.univ) s) ∧
    ({false} : Set Bool) ≠ {true} := by
  refine ⟨power, selective, skill, fun s _ => ?_, by simp⟩
  rw [Set.union_univ]
  exact aims Set.univ

/-- The same selected exercise can be minimal under a mistaken assignment
of the control labels. All interventions are selective in both accounts. -/
theorem reversed_reference :
    let B : Set Bool → Set Bool := id
    Intersects B ∧ (∀ p, Independent B p) ∧
    MinimalFor wired {false} {true} ∧ MinimalFor B {false} {false} ∧
    ({true} : Set Bool) ≠ {false} ∧
    ¬ (∀ e, ∃ r, MinimalFor wired r {e} ∧ MinimalFor B r {e}) := by
  have pos : wired {true} = {false} := by
    ext x
    cases x <;> simp [wired]
  have ident : Intersects (id : Set Bool → Set Bool) := fun _ _ => rfl
  have priv : PairwisePower (id : Set Bool → Set Bool) :=
    fun _ x ne => ⟨{x}, fun eq => ne (Set.mem_singleton_iff.mp eq).symm,rfl⟩
  refine ⟨ident, fun p => finite_independent ident (fun _ _ => rfl) rfl priv
    (Set.toFinite _), pos ▸ aims {true}, ⟨le_rfl, fun _ lt => lt.not_ge⟩,
    by simp, ?_⟩
  intro both
  have impossible : ({true} : Set Bool) = {false} :=
    (congrFun (calibration meet ident both) {true}).symm.trans pos
  simp at impossible

def reserve (q : Bool) : Set Bool := {q}

def support (s : Set Bool) (q : Bool) : Set Bool := wired (s ∪ reserve q)

theorem each_released (e : Bool) : ∃ q, e ∉ reserve q :=
  ⟨!e, by cases e <;> simp [reserve]⟩

/-- Two comparisons suffice, even though both keep an option open. -/
theorem divided (s t : Set Bool) (judged : Serves wired (support s) reserve t) :
    (∀ q, (reserve q).Nonempty) ∧ t = s := by
  have actual : Serves wired (support s) reserve s := fun _ => aims _
  exact ⟨fun q => ⟨q,rfl⟩, (reasoned meet meet skill join rfl power
    (fun _ => Set.toFinite _) actual judged each_released).1⟩

/-- If changing the options can itself change the creature's act, the
same two exercises are compatible both with silence throughout and with
the exercise of precisely the reserved option in each comparison. -/
theorem unstable :
    (∀ e, ∃ q, e ∉ reserve q) ∧
    (∀ q, MinimalFor wired (support ∅ q) (∅ ∪ reserve q) ∧
      MinimalFor wired (support ∅ q) (reserve q ∪ reserve q) ∧
      reserve q ≠ ∅) := by
  refine ⟨each_released, fun q => ⟨aims _, ?_, Set.singleton_ne_empty _⟩⟩
  simp only [support, Set.empty_union, Set.union_self]
  exact aims _

/-- The source distinguishes its own two exercises. All predicates of the
actual occurrences then follow. A further bit remains unknown. -/
def info : KripkeFrame (Set Bool × Bool) :=
  ⟨fun u v => ∀ q, support u.1 q = support v.1 q⟩

theorem informed_but_not_omniscient (u : Set Bool × Bool) :
    (∀ Q : Set (Set Bool), u ∈ info.box {v | v.1 ∈ Q} ↔ u.1 ∈ Q) ∧
    ¬ OmniscientAt info u := by
  constructor
  · intro Q
    refine ⟨fun h => h u (fun _ => rfl), ?_⟩
    intro truth v access
    have other : Serves wired (support u.1) reserve v.1 := by
      intro q
      rw [access q]
      exact aims _
    change v.1 ∈ Q
    rw [(divided u.1 v.1 other).2]
    exact truth
  · intro all
    have bad := ((DDF.Theology.ClassicalAttributesCoherence.omniscientAt_iff _ _).mp
      all (u.1,!u.2)).mp (fun _ => rfl)
    have ne : (!u.2) ≠ u.2 := by cases u.2 <;> decide
    exact ne (congrArg Prod.snd bad)

end TwoActs

/-! ## Interaction between the two obstructions -/

namespace Limits

open TopologicalSpace
open Options
variable {X Q : Type} [TopologicalSpace X] {p : Q → Closeds X} {keep : Q → Set X}
    {s t : Set X}

/-- With closed supports the ambiguity is exactly agreement of the two
closures away from the intersection of the closures of the reserved sets. -/
theorem reserved_limits (fit : Serves enables p keep s) :
    Serves enables p keep t ↔
      ∀ x, (∃ q, x ∉ closure (keep q)) → (x ∈ closure t ↔ x ∈ closure s) := by
  have eq (q : Q) : closure s ∪ closure (keep q) = enables (p q) :=
    closure_union.symm.trans ((exact_closure _ _).mp (fit q))
  constructor
  · rintro other x ⟨q,no⟩
    have both : closure t ∪ closure (keep q) = closure s ∪ closure (keep q) :=
      closure_union.symm.trans (((exact_closure _ _).mp (other q)).trans (eq q).symm)
    have same : x ∈ closure t ∪ closure (keep q) ↔ x ∈ closure s ∪ closure (keep q) :=
      by rw [both]
    simpa [no] using same
  · intro agree q
    rw [exact_closure, closure_union, ← eq q]
    ext x
    by_cases h : x ∈ closure (keep q)
    · simp [h]
    · simp [h, agree x ⟨q,h⟩]

def half (q : Bool) : Set ℝ := if q then Set.Iio 0 else Set.Ioi 0

/-- Two disjoint reservations leave one point permanently hidden.
Both candidate occurrence sets are closed, so neither obstruction on
its own would have produced this ambiguity. -/
theorem boundary :
    (∀ x, ∃ q, x ∉ half q) ∧ (0 ∉ half false ∧ 0 ∉ half true) ∧
    (∀ s : Set ℝ, Serves enables (fun q => Closeds.closure (half q)) half s ↔
      s ⊆ {0}) := by
  have empty : Serves enables (fun q => Closeds.closure (half q)) half ∅ := by
    intro q
    rw [exact_closure, Set.empty_union]
    rfl
  refine ⟨?_, by simp [half], fun s => ?_⟩
  · intro x
    rcases le_total x 0 with small | big
    · exact ⟨false, not_lt.mpr small⟩
    · exact ⟨true, not_lt.mpr big⟩
  rw [reserved_limits empty, closure_empty]
  constructor
  · intro h x hx
    have mem : x ∈ closure s := subset_closure hx
    rcases lt_trichotomy x 0 with small | zero | big
    · exact False.elim ((h x ⟨false, by simpa [half] using small⟩).mp mem)
    · exact zero
    · exact False.elim ((h x ⟨true, by simpa [half] using big⟩).mp mem)
  · rintro sub x ⟨q, no⟩
    refine iff_of_false (fun hx => no ?_) (Set.notMem_empty _)
    have zero := Set.mem_singleton_iff.mp (closure_minimal sub isClosed_singleton hx)
    rw [zero]
    cases q <;> simp [half]

end Limits

end DDF.Research.ParticularUnderstanding
