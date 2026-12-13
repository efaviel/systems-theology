import DDF.Reality.GroundAndContingency

/-!
# Relational ontology and the limits of social analogy

Essence names and their parts have separate types. The common essence has a
singleton extent in the powerset of `Bool`, ordered by inclusion. Generation
and procession give the three persons their positions in a single origin diagram.
We interpret personal love as reciprocal communion along that diagram, including
communion between the two recipients of origin. This interpretation is part of the model.

A world specifies a possible finite creation. The same internal persons and
relations occur in every world. Primordial love here means that each person has
a particular distinct beloved across all these alternatives. When there is a
possible recipient, giving and refraining have distinct accessible outcomes.
-/

namespace DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy

open DDF.Reality.GroundAndContingency
open DDF.Foundations.ModalAndOntology (KripkeFrame)

section EssenceAndOrigin

inductive Essence where
  | divine
  deriving DecidableEq

instance : Unique Essence where
  default := .divine
  uniq e := by cases e; rfl

abbrev Person := RelationalPole
abbrev P1 : Person := .source
abbrev P2 : Person := .generated
abbrev P3 : Person := .proceeding

def essenceOf (_ : Person) : Essence := .divine

/-- The model assigns the divine essence the extent `{true}` in the parts order. -/
def Essence.extent : Essence → Set Bool
  | .divine => sharedAtomicNature.nature personalOrigins.source

/-- Atomicity is supplied by the singleton extent of the source in this model. -/
theorem divine_extent_isAtom : IsAtom Essence.divine.extent :=
  sharedAtomicNature.undivided

/-- All persons bear one essence. Every part below its extent is bottom or the
whole extent, as expressed by atomicity in the inclusion order. -/
theorem one_indivisible_essence :
    (∃! e : Essence, ∀ p, essenceOf p = e) ∧
    ∀ p, IsAtom (essenceOf p).extent :=
  ⟨⟨.divine, fun _ => rfl, fun e _ => Subsingleton.elim e _⟩, fun _ => divine_extent_isAtom⟩

theorem exactly_three_persons :
    (P1 ≠ P2 ∧ P2 ≠ P3 ∧ P1 ≠ P3) ∧ ∀ p : Person, p = P1 ∨ p = P2 ∨ p = P3 := by
  obtain ⟨first, third, second⟩ := personalOrigins_distinct
  refine ⟨⟨first, second, third⟩, ?_⟩
  rintro (_ | _ | _) <;> simp [P1, P2, P3]

variable {Pole : Type*}

/-- Every nonempty chain of origins is a single edge. A recipient cannot
itself be the source of a further edge in this diagram. -/
theorem origin_path_iff_edge (D : OriginDiagram Pole) (distinct : D.DistinctPoles)
    (p q : Pole) :
    Relation.TransGen (fun a b => ∃ k, D.Edge k a b) p q ↔ ∃ k, D.Edge k p q := by
  constructor
  · intro path
    induction path with
    | single edge => exact edge
    | tail _ edge ih =>
      obtain ⟨k, _, endpoint⟩ := ih
      obtain ⟨_, startpoint, _⟩ := edge
      have loop := startpoint.symm.trans endpoint
      cases k with
      | generation => exact (distinct.1 loop).elim
      | procession => exact (distinct.2.1 loop).elim
  · exact fun edge => Relation.TransGen.single (r := fun a b => ∃ k, D.Edge k a b) edge

/-- A communion edge joins a source and recipient in either direction, or
joins the recipients of the two different modes of origin. -/
def Communion (D : OriginDiagram Pole) (p q : Pole) : Prop :=
  (∃ k, D.Edge k p q) ∨ (∃ k, D.Edge k q p) ∨
  ∃ k l, k ≠ l ∧ p = D.target k ∧ q = D.target l

/-- The typed incidence laws suffice to recover the entire off-diagonal
relation. Exhaustiveness of the origin diagram matters in the reverse direction. -/
theorem communion_iff_ne (D : OriginDiagram Pole) (distinct : D.DistinctPoles)
    (p q : Pole) : Communion D p q ↔ p ≠ q := by
  obtain ⟨generated, proceeding, different⟩ := distinct
  have source_ne (k) : D.source ≠ D.target k := by cases k <;> assumption
  have injective : Function.Injective D.target := by
    intro k l eq
    cases k <;> cases l
    · rfl
    · exact (different eq).elim
    · exact (different eq.symm).elim
    · rfl
  constructor
  · rintro (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, l, hk, rfl, rfl⟩)
    · exact source_ne k
    · exact (source_ne k).symm
    · exact fun eq => hk (injective eq)
  · intro ne
    rcases D.covers p with rfl | ⟨k, rfl⟩ <;> rcases D.covers q with rfl | ⟨l, rfl⟩
    · exact (ne rfl).elim
    · exact Or.inl ⟨l, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, l, fun eq => ne (congrArg D.target eq), rfl, rfl⟩)

def Loves : Person → Person → Prop := Communion personalOrigins

/-- The mutual beloved can be chosen from the origin diagram alone. -/
theorem internal_reciprocity : ReciprocalLove Loves := by
  obtain ⟨inhabited, partners⟩ := mutual_love_of_distinct_poles
  refine ⟨inhabited, fun p => ?_⟩
  obtain ⟨q, different, _, _⟩ := partners p
  exact ⟨q, different, (communion_iff_ne _ personalOrigins_distinct p q).mpr different,
    (communion_iff_ne _ personalOrigins_distinct q p).mpr different.symm⟩

/-- A relation on bearers of a common nature cannot factor through that nature
if it holds for one pair and fails on a diagonal. -/
theorem relation_does_not_factor_through_shared_nature {Bearer Nature : Type*}
    (nature : Bearer → Nature) (shared : ∀ x y, nature x = nature y)
    (R : Bearer → Bearer → Prop) {p q s : Bearer} (related : R p q) (missing : ¬ R s s) :
    ¬ ∃ r : Nature → Nature → Prop, ∀ x y, R x y ↔ r (nature x) (nature y) := by
  rintro ⟨r, factors⟩
  have pair := (factors p q).mp related
  rw [shared p s, shared q s] at pair
  exact missing ((factors s s).mpr pair)

/-- Communion supplies both a related pair and a missing loop. -/
theorem love_does_not_factor_through_essence :
    ¬ ∃ r : Essence → Essence → Prop, ∀ p q, Loves p q ↔ r (essenceOf p) (essenceOf q) := by
  obtain ⟨p, q, _, forward, _⟩ := internal_reciprocity.exists_pair
  apply relation_does_not_factor_through_shared_nature essenceOf (fun _ _ => rfl) Loves forward
    (s := p)
  exact fun loop => (communion_iff_ne _ personalOrigins_distinct p p).mp loop rfl

end EssenceAndOrigin

section SocialAnalogy

/-- A social analogy preserving communion may relabel the poles by any
injection. Preserving the two typed origins is a stronger constraint. -/
theorem preserves_communion_iff_injective {P Q : Type*} (D : OriginDiagram P)
    (E : OriginDiagram Q) (hd : D.DistinctPoles) (he : E.DistinctPoles) (f : P → Q) :
    (∀ p q, Communion D p q → Communion E (f p) (f q)) ↔ Function.Injective f := by
  simp only [communion_iff_ne D hd, communion_iff_ne E he]
  constructor
  · intro preserves p q eq
    by_contra different
    exact preserves p q different eq
  · exact fun injective _ _ different eq => different (injective eq)

/-- Exchanging the two recipients preserves all love edges; typed origin
incidence distinguishes them even when every person loves both others. -/
theorem exchanging_recipients :
    ∃ f : Person ≃ Person, (∀ p q, Loves p q ↔ Loves (f p) (f q)) ∧
      ¬ (∀ k p q, personalOrigins.Edge k p q → personalOrigins.Edge k (f p) (f q)) := by
  let f := Equiv.swap P2 P3
  refine ⟨f, fun p q => ?_, fun preserves => ?_⟩
  · change Communion personalOrigins p q ↔ Communion personalOrigins (f p) (f q)
    simp only [communion_iff_ne _ personalOrigins_distinct, ne_eq, f.injective.eq_iff]
  · have fixed := congrFun (personalOrigins.origin_preserving_map_eq_id f preserves) P2
    have moved : f P2 = P3 := Equiv.swap_apply_left _ _
    exact exactly_three_persons.1.2.1 (fixed.symm.trans moved)

/-- The same persons, origins and communion can be interpreted as a society
with a different atomic nature for every member. Even the full relational
diagram cannot, on its own, certify numerical unity of nature. -/
theorem social_analogy_cannot_detect_shared_nature :
    ¬ ∃ test : OriginDiagram Person → (Person → Person → Prop) → Prop,
      ∀ nature : Person → Set Person, (∀ p, IsAtom (nature p)) →
        (test personalOrigins Loves ↔ ∃ whole, ∀ p, nature p = whole) := by
  rintro ⟨test, detects⟩
  have accepted := (detects (fun _ => {P1}) (fun _ => Set.isAtom_singleton P1)).mpr
    ⟨{P1}, fun _ => rfl⟩
  obtain ⟨whole, shared⟩ := (detects (fun p => {p}) Set.isAtom_singleton).mp accepted
  exact exactly_three_persons.1.1 (Set.singleton_injective ((shared P1).trans (shared P2).symm))

end SocialAnalogy

section OtherDirectedLove

variable {Internal Creature : Type*}

/-- Internal and external persons occupy disjoint summands. An external
affection has an actual recipient only if that creature is present. -/
def lovesAt (internal : Internal → Internal → Prop) (outward : Internal → Creature → Prop)
    (present : Creature → Prop) (p : Internal) : Internal ⊕ Creature → Prop
  | .inl q => internal p q
  | .inr c => present c ∧ outward p c

def HasOtherBeloved (internal : Internal → Internal → Prop) (outward : Internal → Creature → Prop)
    (present : Creature → Prop) (p : Internal) : Prop :=
  ∃ other, Sum.inl p ≠ other ∧ lovesAt internal outward present p other

/-- The two possible sources of a beloved are exhaustive for any affection
relation and any population, including the empty population. -/
theorem hasOtherBeloved_iff (internal : Internal → Internal → Prop)
    (outward : Internal → Creature → Prop) (present : Creature → Prop) (p : Internal) :
    HasOtherBeloved internal outward present p ↔
      (∃ q, p ≠ q ∧ internal p q) ∨ ∃ c, present c ∧ outward p c := by
  constructor
  · rintro ⟨q | c, distinct, loved⟩
    · exact Or.inl ⟨q, fun eq => distinct (congrArg Sum.inl eq), loved⟩
    · exact Or.inr ⟨c, loved⟩
  · rintro (⟨q, ne, loved⟩ | ⟨c, presentC, loved⟩)
    · exact ⟨.inl q, fun eq => ne (Sum.inl.inj eq), loved⟩
    · exact ⟨.inr c, Sum.inl_ne_inr, presentC, loved⟩

/-- Over all possible populations, internal love is exactly what suffices to
have a distinct beloved independently of the existence of any creature. -/
theorem love_independent_of_population_iff (internal : Internal → Internal → Prop)
    (outward : Internal → Creature → Prop) (p : Internal) :
    (∀ present, HasOtherBeloved internal outward present p) ↔ ∃ q, p ≠ q ∧ internal p q := by
  constructor
  · intro always
    rcases (hasOtherBeloved_iff ..).mp (always (fun _ => False)) with pair | ⟨_, absent, _⟩
    · exact pair
    · exact absent.elim
  · exact fun pair present => (hasOtherBeloved_iff internal outward present p).mpr (.inl pair)

/-- On a solitary internal carrier, actual other-directed love entails the
presence of a loved creature. The converse requires affection for that creature. -/
theorem solitary_love_iff [Subsingleton Internal] (internal : Internal → Internal → Prop)
    (outward : Internal → Creature → Prop) (present : Creature → Prop) (p : Internal) :
    HasOtherBeloved internal outward present p ↔ ∃ c, present c ∧ outward p c := by
  rw [hasOtherBeloved_iff]
  exact ⟨fun h => h.elim (fun ⟨q, ne, _⟩ => (ne (Subsingleton.elim p q)).elim) id, Or.inr⟩

end OtherDirectedLove

section FiniteCreation

variable {Creature : Type*}

/-- The gift specifies exactly its recipients. Requiring a nonempty finite
population gives refraining a unique representation. -/
abbrev Population (Creature : Type*) := {s : Finset Creature // s.Nonempty}
abbrev World (Creature : Type*) := Option (Population Creature)

def presentAt (w : World Creature) (c : Creature) : Prop :=
  match w with
  | none => False
  | some population => c ∈ population.val

theorem inhabited_creation_iff (w : World Creature) :
    (∃ c, presentAt w c) ↔ w ≠ none := by
  cases w with
  | none => exact ⟨fun ⟨_, absent⟩ => absent.elim, fun ne => (ne rfl).elim⟩
  | some s => exact ⟨fun _ => Option.some_ne_none s, fun _ => s.property⟩

/-- The free alternatives are refraining and each particular nonempty finite
population. Intention is effective and perfection is intrinsic reciprocity. -/
def agency (Creature : Type*) : CreativeAgency (World Creature) (Population Creature) where
  frame := KripkeFrame.universal _
  perfect := {_w | ReciprocalLove Loves}
  wills := id
  outcome := id

/-- Every specified option can be realized, including when refraining is the
only option. -/
theorem freedom_of_finite_gifts (w : World Creature) :
    CreativeFreedom (agency Creature) w (fun _ => True) ∧
    w ∈ (agency Creature).frame.box (agency Creature).perfect := by
  exact ⟨⟨fun _ _ _ => trivial, fun gift _ => ⟨gift, trivial, rfl⟩, fun _ _ => rfl⟩,
    fun _ _ => internal_reciprocity⟩

/-- The one essence sustains creatures. Origins between persons belong
to the origin diagram and introduce no dependencies between essences. -/
def grounding (actual : World Creature) : GroundingFrame (World Creature) (Essence ⊕ Creature) where
  actual := actual
  existsAt w
    | .inl _ => True
    | .inr c => presentAt w c
  sustains
    | .inl _, .inr _ => True
    | _, _ => False

/-- Every actual creature is contingent and sustained. The sole self-existent
ground can be recovered from the sustenance relation. -/
theorem finite_creation_grounding (actual : World Creature) :
    GroundingAdequacy (grounding actual) ∧
    (∀ x, SelfExistentGround (grounding actual) x ↔ x = .inl Essence.divine) ∧
    ∀ c, Contingent (grounding actual) (.inr c) ↔ presentAt actual c := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (e | c) ⟨_, w, absent⟩
    · exact (absent trivial).elim
    · exact ⟨.inl .divine, trivial⟩
  · rintro (e | c) (f | d) edge w _
    all_goals first | exact trivial | exact edge.elim
  · rintro (e | c)
    · cases e
      exact ⟨fun _ => rfl, fun _ => ⟨fun _ => trivial, fun y => by cases y <;> exact id⟩⟩
    · exact ⟨fun h => (h.1 none).elim, fun eq => nomatch eq⟩
  · exact fun c => ⟨And.left, fun present => ⟨present, none, id⟩⟩

/-- The solitary countermodel allows even universal affection. At every
finite creation, love for another is then equivalent to the choice to give. -/
theorem solitary_finite_creation (w : World Creature) :
    HasOtherBeloved (fun _ _ : Unit => True) (fun _ _ => True) (presentAt w) () ↔
      (agency Creature).outcome w ≠ none := by
  rw [solitary_love_iff]
  change (∃ c, presentAt w c ∧ True) ↔ w ≠ none
  simpa only [and_true] using inhabited_creation_iff w

/-- A fixed pair reciprocates at every population under the given interpretation
of internal love. Both persons bear the same self-existent ground throughout. -/
def EternalBelovedWith (internalAt : World Creature → Person → Person → Prop) (p q : Person) : Prop :=
  p ≠ q ∧ ∀ w : World Creature,
    SelfExistentGround (grounding w) (.inl (essenceOf p)) ∧ essenceOf p = essenceOf q ∧
    lovesAt (internalAt w) (fun _ _ => True) (presentAt w) p (.inl q) ∧
    lovesAt (internalAt w) (fun _ _ => True) (presentAt w) q (.inl p)

/-- With a rigid interpretation, the world quantifier reduces to reciprocity
in the chosen relation. The world of refraining exists for every creature type. -/
theorem eternalBelovedWith_iff_of_rigid (internalAt : World Creature → Person → Person → Prop)
    (R : Person → Person → Prop) (rigid : ∀ w, internalAt w = R) (p q : Person) :
    EternalBelovedWith internalAt p q ↔ p ≠ q ∧ R p q ∧ R q p := by
  constructor
  · rintro ⟨ne, always⟩
    have pair : internalAt none p q ∧ internalAt none q p := (always none).2.2
    exact ⟨ne, rigid none ▸ pair⟩
  · rintro ⟨ne, forward, backward⟩
    refine ⟨ne, fun w => ⟨((finite_creation_grounding w).2.1 _).mpr rfl, rfl, ?_⟩⟩
    change internalAt w p q ∧ internalAt w q p
    rw [rigid w]
    exact ⟨forward, backward⟩

/-- In the finite creation model, every world carries the same communion relation. -/
def EternalBeloved (Creature : Type*) (p q : Person) : Prop :=
  EternalBelovedWith (fun _ : World Creature => Loves) p q

/-- Every distinct pair reciprocates throughout the space of worlds, even
when the type of possible creatures is empty. -/
theorem eternalBeloved_iff_ne (Creature : Type*) (p q : Person) :
    EternalBeloved Creature p q ↔ p ≠ q := by
  rw [EternalBeloved, eternalBelovedWith_iff_of_rigid _ Loves (fun _ => rfl)]
  exact ⟨And.left, fun ne => ⟨ne, (communion_iff_ne _ personalOrigins_distinct p q).mpr ne,
    (communion_iff_ne _ personalOrigins_distinct q p).mpr ne.symm⟩⟩

/-- Primordial love and free creation in the same model. Each person has a
fixed internal beloved. From any world, refraining leaves this love intact,
and giving can sustain exactly the specified finite population. -/
theorem primordial_love (actual : World Creature) (gift : Population Creature) :
    (∀ p, ∃ q, EternalBeloved Creature p q) ∧
    CreativeFreedom (agency Creature) actual (fun _ => True) ∧
    Possibly (agency Creature).access actual (fun w =>
      (agency Creature).outcome w = none ∧ (∀ c, ¬ presentAt w c) ∧
      ∀ p, HasOtherBeloved Loves (fun _ _ => True) (presentAt w) p) ∧
    Possibly (agency Creature).access actual (fun w =>
      (agency Creature).outcome w = some gift ∧
      ∀ c, (presentAt w c ↔ c ∈ gift.val) ∧
        (presentAt w c → Contingent (grounding w) (.inr c) ∧
          DependsOn (grounding w) (.inr c) (.inl Essence.divine))) := by
  have partners := internal_reciprocity.2
  refine ⟨?_, (freedom_of_finite_gifts actual).1, ⟨none, trivial, rfl, fun _ => id, ?_⟩,
    ⟨some gift, trivial, rfl, ?_⟩⟩
  · intro p
    obtain ⟨q, ne, _, _⟩ := partners p
    exact ⟨q, (eternalBeloved_iff_ne Creature p q).mpr ne⟩
  · intro p
    obtain ⟨q, ne, forward, _⟩ := partners p
    exact (hasOtherBeloved_iff ..).mpr (.inl ⟨q, ne, forward⟩)
  · intro c
    exact ⟨Iff.rfl, fun hc => ⟨((finite_creation_grounding (some gift)).2.2 c).mpr hc, trivial⟩⟩

/-- With a possible recipient, every starting world has distinct accessible
alternatives. Refraining leaves everyone absent and giving makes a recipient
present. The same fixed internal beloveds reciprocate throughout. -/
theorem primordial_love_with_alternatives [Nonempty Creature] (actual : World Creature) :
    (∀ p, ∃ q, EternalBeloved Creature p q) ∧
    CreativeFreedom (agency Creature) actual (fun _ => True) ∧
    ∃ (absent given : World Creature) (gift : Population Creature),
      (agency Creature).access actual absent ∧ (agency Creature).access actual given ∧
      absent ≠ given ∧ (agency Creature).outcome absent = none ∧ (∀ c, ¬ presentAt absent c) ∧
      (agency Creature).outcome given = some gift ∧ ∃ c, presentAt given c := by
  obtain ⟨c⟩ := ‹Nonempty Creature›
  let gift : Population Creature := ⟨{c}, Finset.singleton_nonempty c⟩
  obtain ⟨partners, freedom, ⟨absent, ha, refrains, empty, _⟩, ⟨given, hg, gives, recipients⟩⟩ :=
    primordial_love actual gift
  have present := (recipients c).1.mpr (Finset.mem_singleton_self c)
  have distinct : absent ≠ given := by
    rintro rfl
    exact empty c present
  exact ⟨partners, freedom, absent, given, gift, ha, hg, distinct, refrains, empty, gives, c, present⟩

/-- A named creature witnesses both alternatives. In the very same empty and
inhabited worlds, the solitary interpretation changes its verdict on love. -/
theorem one_recipient_witness (c : Creature) :
    ∃ absent given : World Creature,
      (agency Creature).outcome absent = none ∧ (∀ d, presentAt given d ↔ d = c) ∧
      (∀ p, HasOtherBeloved Loves (fun _ _ => True) (presentAt absent) p) ∧
      ¬ HasOtherBeloved (fun _ _ : Unit => True) (fun _ _ => True) (presentAt absent) () ∧
      HasOtherBeloved (fun _ _ : Unit => True) (fun _ _ => True) (presentAt given) () := by
  let gift : Population Creature := ⟨{c}, Finset.singleton_nonempty c⟩
  refine ⟨none, some gift, rfl, fun d => Finset.mem_singleton, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨q, ne, forward, _⟩ := internal_reciprocity.2 p
    exact (hasOtherBeloved_iff ..).mpr (.inl ⟨q, ne, forward⟩)
  · exact fun h => (solitary_finite_creation none).mp h rfl
  · exact (solitary_finite_creation (some gift)).mpr (Option.some_ne_none gift)

end FiniteCreation

end DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy
