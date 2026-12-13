import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import DDF.Reality.TimeCausationAndPersistence
import DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
import DDF.Meta.ModalCollapseMasterTaxonomy
import DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit

/-!
# Metaphysics: Triune Agency and Contingency

- **Purpose:** Formal models of contingent creation, divine simplicity and modal collapse, inseparable Trinitarian operation, recipient identity, created powers, and sign-evidence discrimination.
- **Claims and Loci Covered:** Chapters 3 and 4 (`c03-impersonal-replies`, `c03-simplicity`, `c04-creation`); Appendix B Claims `T0`, `T1`, `T2`, `2`, `2C`, and `3`.
- **Formal Boundaries:** Kripke models and finite witnesses isolate which premises actually force modal collapse or separate personal fidelity from impersonal value selection; metaphysical realism about divine persons remains a theological commitment.
- **Connected Hinges and Frontier Modules:** `DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge` (including `archive_never_identifies_source_pledge`, `selector_alone_maximizes`, `sourceOdds_eq`), `DDF.Meta.ModalCollapseMasterTaxonomy`, and `DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit` (`no_finite_modal_test_for_ground_termination`).
-/

namespace DDF.Metaphysics

open DDF.Foundations.ModalAndOntology
open DDF.Reality.GroundAndContingency
open DDF.Reality.TimeCausationAndPersistence (ContinuityRoute DisruptionStage SameBearer)

/-! ### Modal frames and contingent creation (`c03-simplicity`, Claim 2) -/

/-- Bundle the world type for the chapter's pointwise API. -/
structure ModalFrame where
  World : Type
  frame : KripkeFrame World

abbrev ModalFrame.accessible (F : ModalFrame) := F.frame.access

abbrev Necessary (F : ModalFrame) (P : F.World → Prop) (w : F.World) : Prop := w ∈ F.frame.box {v | P v}

abbrev Possible (F : ModalFrame) (P : F.World → Prop) (w : F.World) : Prop := w ∈ F.frame.dia {v | P v}

namespace ModalFrame

variable (F : ModalFrame)

theorem modal_K (P Q : F.World → Prop) (w : F.World) :
    Necessary F (fun v => P v → Q v) w → Necessary F P w → Necessary F Q w :=
  F.frame.axiomK {v | P v} {v | Q v} (a := w)

theorem modal_T_iff :
    (∀ (P : F.World → Prop) w, Necessary F P w → P w) ↔ ∀ w, F.accessible w w :=
  ⟨fun h => (F.frame.validT_iff_refl.mp fun P w => h (· ∈ P) w).refl,
   fun h P _ hw => F.frame.validT_iff_refl.mpr ⟨h⟩ {v | P v} hw⟩

theorem modal_B_iff :
    (∀ (P : F.World → Prop) w, P w → Necessary F (Possible F P) w) ↔
      ∀ w v, F.accessible w v → F.accessible v w :=
  ⟨fun h => (F.frame.validB_iff_symm.mp fun P w => h (· ∈ P) w).symm,
   fun h P _ hw => F.frame.validB_iff_symm.mpr ⟨h⟩ {v | P v} hw⟩

theorem modal_four_iff :
    (∀ (P : F.World → Prop) w, Necessary F P w → Necessary F (Necessary F P) w) ↔
      ∀ w v u, F.accessible w v → F.accessible v u → F.accessible w u :=
  ⟨fun h => (F.frame.valid4_iff_trans.mp fun P w => h (· ∈ P) w).trans,
   fun h P _ hw => F.frame.valid4_iff_trans.mpr ⟨h⟩ {v | P v} hw⟩

theorem s4_iterated_necessity (refl : ∀ w, F.accessible w w)
    (trans : ∀ w v u, F.accessible w v → F.accessible v u → F.accessible w u)
    (P : F.World → Prop) (w : F.World) :
    Necessary F (Necessary F P) w ↔ Necessary F P w :=
  Set.ext_iff.mp (F.frame.box_box_eq ⟨refl⟩ ⟨trans⟩ {v | P v}) w

theorem modal_five_iff :
    (∀ (P : F.World → Prop) w, Possible F P w → Necessary F (Possible F P) w) ↔
      ∀ w v u, F.accessible w v → F.accessible w u → F.accessible v u :=
  ⟨fun h _ _ _ xy xz => F.frame.valid5_iff_euclidean.mp (fun P w => h (· ∈ P) w) xy xz,
   fun h P _ hw => F.frame.valid5_iff_euclidean.mpr (fun {_ _ _} => h _ _ _) {v | P v} hw⟩

theorem s5_iff_reflexive_euclidean :
    Equivalence F.accessible ↔ (∀ w, F.accessible w w) ∧
      (∀ w v u, F.accessible w v → F.accessible w u → F.accessible v u) := by
  refine F.frame.s5_iff.trans ⟨fun ⟨hr, he⟩ => ⟨hr.refl, @he⟩, ?_⟩
  exact fun ⟨hr, he⟩ => ⟨⟨hr⟩, fun {_ _ _} => he _ _ _⟩

theorem necessary_forall_iff {ι : Type} (P : ι → F.World → Prop) (w : F.World) :
    Necessary F (fun v => ∀ i, P i v) w ↔ ∀ i, Necessary F (P i) w :=
  F.frame.box_forall (fun i => {v | P i v}) w

end ModalFrame
/-- A world-creation model specifying divine perfection, creative willing, and
    creaturely actuality across possible worlds. -/
structure CreationModel extends ModalFrame where
  divinePerfection : World → Prop
  willsThisCreation : World → Prop
  thisCreationActual : World → Prop
  /-- Divine willing is efficacious: whenever God wills this creation, it is actual. -/
  efficacious : ∀ v, willsThisCreation v → thisCreationActual v
  /-- Creation depends on God: this creation is actual only if God wills it. -/
  dependent : ∀ v, thisCreationActual v → willsThisCreation v

/-- Interpret a particular gift in an agency whose intention and outcome agree
    about that gift globally. Other options need not agree. -/
def designatedGift {W Gift : Type} (A : CreativeAgency W Gift) (g : Gift)
    (agreement : ∀ v, A.wills v = some g ↔ A.outcome v = some g) : CreationModel where
  World := W
  frame := A.frame
  divinePerfection v := v ∈ A.perfect
  willsThisCreation v := A.wills v = some g
  thisCreationActual v := A.outcome v = some g
  efficacious v := (agreement v).mp
  dependent v := (agreement v).mpr

/-- For a local modal claim only accessible choices need be effective.
    The fitting-option criterion exposes the substantive premise for necessity. -/
theorem necessary_designated_actual {W Gift : Type} (A : CreativeAgency W Gift) (w : W)
    (g : Gift) (fitting : Option Gift → Prop) (laws : CreativeFreedom A w fitting)
    (perfect : w ∈ A.frame.box A.perfect) (available : ∃ v, A.access w v) :
    (w ∈ A.frame.box {v | A.wills v = some g} ↔ w ∈ A.frame.box {v | A.outcome v = some g}) ∧
    (w ∈ A.frame.box {v | A.outcome v = some g} ↔ {o | fitting o} = {some g}) :=
  ⟨(designated_gift_modalities A w fitting laws g).1,
    necessary_particular_creation_iff A w fitting laws perfect g available⟩

/-- Corollary of efficacy at each accessible world. Under creative freedom,
    necessary perfection and an accessible world, `necessary_designated_actual`
    characterizes necessity of this gift by its being the sole fitting option. -/
theorem necessary_willing_implies_necessary_actuality (M : CreationModel) (w : M.World)
    (h : Necessary M.toModalFrame M.willsThisCreation w) :
    Necessary M.toModalFrame M.thisCreationActual w :=
  M.frame.box_mono (P := {v | M.willsThisCreation v}) (Q := {v | M.thisCreationActual v})
    (fun {v} => M.efficacious v) h

/-- The same efficacy corollary for this particular creation.
    `necessary_creation_without_total_collapse` exhibits a contingent proposition
    alongside necessary willing and actuality of the specified creation. -/
theorem necessary_willing_entails_modal_collapse (M : CreationModel) (w : M.World)
    (h : Necessary M.toModalFrame M.willsThisCreation w) :
    Necessary M.toModalFrame M.thisCreationActual w :=
  necessary_willing_implies_necessary_actuality M w h
/--
  An accessible alternative without this creation suffices to refute necessary
  willing. Two-sided contingency also requires an alternative with creation.
-/
theorem contingent_creation_requires_contingent_willing (M : CreationModel) (w : M.World)
    (hNotNecActual : Possible M.toModalFrame (fun v => ¬ M.thisCreationActual v) w) :
    ¬ Necessary M.toModalFrame M.willsThisCreation w := by
  intro hNecWill
  rcases hNotNecActual with ⟨v, hAcc, hNotAct⟩
  exact hNotAct (M.efficacious v (hNecWill v hAcc))

/-- Alternatives for a language with a single specified creation. -/
inductive TwoWorld where
  | wCreated
  | wUncreated
  deriving DecidableEq, Repr

def TwoWorld.created : TwoWorld → Bool
  | .wCreated => true
  | .wUncreated => false

/-- The named worlds interpret Reality's free choice between a gift and refraining. -/
def freeAgency : CreativeAgency TwoWorld Unit where
  frame := ⟨fun u v => (lovingChoice optionalGift).access u.created v.created⟩
  perfect := {w | w.created ∈ (lovingChoice optionalGift).perfect}
  wills w := (lovingChoice optionalGift).wills w.created
  outcome w := (lovingChoice optionalGift).outcome w.created

def ddfFreeCreationWitness : CreationModel := designatedGift freeAgency () (fun _ => Iff.rfl)

/-- One accessible alternative lacks every created recipient. The same
    interpretation gives the actual recipient a self-existent ground. -/
theorem free_creation_ground_and_noncollapse :
    let M := ddfFreeCreationWitness
    let G := (lovingChoice optionalGift).recipientGrounding true
    SelfExistentGround G (.inl ()) ∧ Contingent G (.inr ()) ∧ DependsOn G (.inr ()) (.inl ()) ∧
    (∀ w, M.thisCreationActual w ↔ G.existsAt w.created (.inr ())) ∧
    Possible M.toModalFrame (fun v => ∀ g, freeAgency.outcome v ≠ some g) .wCreated ∧
    Equivalence M.accessible ∧
    ¬ (∀ P : Set TwoWorld, P ⊆ M.frame.box P) := by
  obtain ⟨_, ground, contingent, edge, _⟩ := free_creation_from_shared_nature
  exact ⟨ground, contingent, edge, fun _ => Iff.rfl,
    ⟨.wUncreated, trivial, fun g => Ne.symm (Option.some_ne_none g)⟩,
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    fun h => TwoWorld.noConfusion (ddfFreeCreationWitness.frame.collapse_iff.mp h
      .wCreated .wUncreated trivial)⟩

theorem ddf_free_creation_consistent_without_modal_collapse :
    Necessary ddfFreeCreationWitness.toModalFrame ddfFreeCreationWitness.divinePerfection .wCreated ∧
    Possible ddfFreeCreationWitness.toModalFrame ddfFreeCreationWitness.thisCreationActual .wCreated ∧
    Possible ddfFreeCreationWitness.toModalFrame (fun v => ¬ ddfFreeCreationWitness.thisCreationActual v) .wCreated ∧
    ¬ Necessary ddfFreeCreationWitness.toModalFrame ddfFreeCreationWitness.thisCreationActual .wCreated := by
  obtain ⟨v, access, noGifts⟩ := free_creation_ground_and_noncollapse.2.2.2.2.1
  have absent := noGifts ()
  exact ⟨fun _ _ => mutual_love_of_distinct_poles, ⟨.wCreated, trivial, rfl⟩,
    ⟨v, access, absent⟩, fun h => absent (h v access)⟩
/-- Both directions of the creation model are needed to transfer both sides
    of contingency between actuality and willing. -/
theorem contingency_of_actuality_iff_contingency_of_willing (M : CreationModel) (w : M.World) :
    (Possible M.toModalFrame M.thisCreationActual w ∧
      Possible M.toModalFrame (fun v => ¬ M.thisCreationActual v) w) ↔
    (Possible M.toModalFrame M.willsThisCreation w ∧
      Possible M.toModalFrame (fun v => ¬ M.willsThisCreation v) w) := by
  constructor
  · intro ⟨⟨v, hv, actual⟩, u, hu, absent⟩
    exact ⟨⟨v, hv, M.dependent v actual⟩, u, hu, fun will => absent (M.efficacious u will)⟩
  · intro ⟨⟨v, hv, will⟩, u, hu, refrain⟩
    exact ⟨⟨v, hv, M.efficacious v will⟩, u, hu, fun actual => refrain (M.dependent u actual)⟩

/-- The witness validates S5 at both worlds, independently of the valuation. -/
theorem free_creation_frame_is_s5 : Equivalence ddfFreeCreationWitness.accessible :=
  free_creation_ground_and_noncollapse.2.2.2.2.2.1

/-- A richer language distinguishes a different gift from giving nothing.
    At each world at most one gift is given, each gift has a possible world,
    and one accessible world lacks every gift simultaneously. -/
theorem different_gift_or_no_creation :
    let F : ModalFrame := ⟨Option Bool, KripkeFrame.universal _⟩
    ∃ gives : Bool → Option Bool → Prop,
      (∀ w g h, gives g w → gives h w → g = h) ∧
      (∀ g, Possible F (gives g) (some true)) ∧
      Possible F (fun w => ∀ g, ¬ gives g w) (some true) ∧ gives true (some true) := by
  refine ⟨fun g w => some g = w, fun _ _ _ hg hh => Option.some.inj (hg.trans hh.symm),
    fun g => ⟨some g, trivial, rfl⟩, ⟨none, trivial, fun _ => Option.some_ne_none _⟩, rfl⟩

/-- Necessary exercise of a fixed act reaches the conditional collapse result
    if its exercise entails *this content* throughout the alternatives. -/
theorem fixed_act_collapses_creation_given_rigid_content {Act : Type} (M : CreationModel)
    (w : M.World) (a : Act) (exercised : Act → M.World → Prop)
    (necessaryExercise : Necessary M.toModalFrame (exercised a) w)
    (rigidContent : Necessary M.toModalFrame (fun v => exercised a v → M.willsThisCreation v) w) :
    Necessary M.toModalFrame M.thisCreationActual w :=
  necessary_willing_entails_modal_collapse M w
    (M.toModalFrame.modal_K _ _ w rigidContent necessaryExercise)

/-- The very same act token is exercised in both worlds. Its contingent
    intentional content pinpoints the missing premise in the stronger inference. -/
theorem fixed_act_allows_contingent_content :
    let M := ddfFreeCreationWitness
    ∃ exercised : Unit → TwoWorld → Prop,
      Necessary M.toModalFrame (exercised ()) .wCreated ∧
      M.willsThisCreation .wCreated ∧
      Possible M.toModalFrame (fun v => exercised () v ∧ ¬ M.willsThisCreation v) .wCreated := by
  exact ⟨fun _ _ => True, fun _ _ => trivial, rfl,
    .wUncreated, trivial, trivial, fun h => nomatch h⟩

/-- Every accessible world receives a gift from the same perfect agency.
    No particular gift is received throughout those worlds. -/
theorem necessary_existence_without_rigid_witness :
    let A := lovingChoice (some : Bool → Option Bool)
    let F : ModalFrame := ⟨Bool, A.frame⟩
    Necessary F (· ∈ A.perfect) true ∧ Necessary F (fun v => ∃ g, A.outcome v = some g) true ∧
      ¬ ∃ g, Necessary F (fun v => A.outcome v = some g) true := by
  obtain ⟨_, perfect, _, noFixed⟩ := necessary_creation_with_alternative_gifts true
  exact ⟨perfect, fun v _ => ⟨v, rfl⟩, fun ⟨g, fixed⟩ => noFixed g fixed⟩

/-- Even necessary willing and actuality of the specified creation leave
    unrelated propositions free to vary. Total propositional collapse is stronger. -/
theorem necessary_creation_without_total_collapse :
    ∃ (M : CreationModel) (w : M.World) (P : M.World → Prop),
      Necessary M.toModalFrame M.willsThisCreation w ∧
      Necessary M.toModalFrame M.thisCreationActual w ∧ P w ∧ ¬ Necessary M.toModalFrame P w := by
  let M : CreationModel := { ddfFreeCreationWitness with
    willsThisCreation := fun _ => True, thisCreationActual := fun _ => True
    efficacious := fun _ _ => trivial, dependent := fun _ _ => trivial }
  refine ⟨M, TwoWorld.wCreated, fun v => v = TwoWorld.wCreated, fun _ _ => trivial,
    fun _ _ => trivial, rfl, ?_⟩
  intro h
  cases h TwoWorld.wUncreated trivial

/-! ### Persons, essence, and inseparable operation (Claims T0, T1, T2, and 3) -/

inductive Hypostasis where
  | father | son | spirit
  deriving DecidableEq

inductive Origin where
  | unbegotten | begottenOfFather | proceedingFromFather
  deriving DecidableEq

/-- Interpret the chapter's names on the shared typed origin diagram. -/
def hypostasisEquivPole : Hypostasis ≃ RelationalPole where
  toFun
    | .father => .source
    | .son => .generated
    | .spirit => .proceeding
  invFun
    | .source => .father
    | .generated => .son
    | .proceeding => .spirit
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

/-- In an arbitrary origin diagram the names can coincide until one imposes
    laws on the incidences. This interpretation asserts no theory of consciousness. -/
def namedPole {Pole : Type*} (D : OriginDiagram Pole) : Hypostasis → Pole
  | .father => D.source
  | .son => D.target .generation
  | .spirit => D.target .procession

theorem named_poles_distinct_iff {Pole : Type*} (D : OriginDiagram Pole) :
    Function.Injective (namedPole D) ↔ D.AsymmetricOrigin ∧ D.ExclusiveOrigins := by
  rw [D.origin_laws_iff_distinct]
  constructor
  · intro inj
    exact ⟨fun h => Hypostasis.noConfusion (inj (a₁ := .father) (a₂ := .son) h),
      fun h => Hypostasis.noConfusion (inj (a₁ := .father) (a₂ := .spirit) h),
      fun h => Hypostasis.noConfusion (inj (a₁ := .son) (a₂ := .spirit) h)⟩
  · rintro ⟨fs, fp, sp⟩ p q eq
    cases p <;> cases q <;> simp_all [namedPole]

/-- Origin labels classify the named interpretation. -/
def origin : Hypostasis → Origin
  | .father => .unbegotten
  | .son => .begottenOfFather
  | .spirit => .proceedingFromFather

theorem origin_individuates : Function.Injective origin := by
  intro p q h
  cases p <;> cases q <;> first | rfl | cases h

/-- Even injective labels and asymmetric arrows can name coincident
    referents when generation and procession share a target. -/
theorem origin_labels_alone_allow_merged_referents :
    Function.Injective origin ∧ mergedOrigins.AsymmetricOrigin ∧
    namedPole mergedOrigins .son = namedPole mergedOrigins .spirit ∧
    ¬ Function.Injective (namedPole mergedOrigins) :=
  ⟨origin_individuates, asymmetric_origins_can_merge.1, rfl,
    fun inj => asymmetric_origins_can_merge.2.1 ((named_poles_distinct_iff _).mp inj).2⟩

theorem persons_pairwise_distinct :
    Hypostasis.father ≠ .son ∧ Hypostasis.son ≠ .spirit ∧ Hypostasis.father ≠ .spirit := by
  obtain ⟨fs, fp, sp⟩ := personalOrigins_distinct
  exact ⟨fun h => fs (congrArg hypostasisEquivPole h),
    fun h => sp (congrArg hypostasisEquivPole h), fun h => fp (congrArg hypostasisEquivPole h)⟩

/-- Transport the common nature and the nature-indexed operations to the
    chapter's names. Nature-sharing on the origin edges is an explicit premise. -/
theorem named_persons_share_one_operation {Pole Part Rank Work Act : Type*}
    [PartialOrder Part] [OrderBot Part] {D : OriginDiagram Pole} (U : RelationalUnity D Part)
    (rank : Part → Rank) (act : Part → Work → Act) :
    Function.Injective (namedPole D) ∧ (∃! e, IsAtom e ∧ ∀ p, U.nature (namedPole D p) = e) ∧
    (∀ p q, rank (U.nature (namedPole D p)) = rank (U.nature (namedPole D q))) ∧
    ∀ p q w, act (U.nature (namedPole D p)) w = act (U.nature (namedPole D q)) w := by
  obtain ⟨_, ⟨e, ⟨atom, shared⟩, _⟩, _, ranks, acts⟩ := relational_unity_noncollapse U rank act
  exact ⟨(named_poles_distinct_iff D).mpr ⟨U.asymmetricOrigin, U.exclusiveOrigins⟩,
    ⟨e, ⟨atom, fun p => shared _⟩, fun x hx => (hx.2 .father).symm.trans (shared _)⟩,
    fun p q => ranks _ _, fun p q => acts _ _⟩

abbrev Ousia := Set Bool

def essenceOf (p : Hypostasis) : Ousia := sharedAtomicNature.nature (hypostasisEquivPole p)

theorem numerically_one_essence : ∃! e : Ousia, ∀ p, essenceOf p = e := by
  obtain ⟨_, ⟨e, ⟨_, h⟩, _⟩, _⟩ := relational_unity_noncollapse sharedAtomicNature id
    (fun n (_ : Unit) => n)
  exact ⟨e, fun p => h (hypostasisEquivPole p), fun x hx => (hx .father).symm.trans (h _)⟩

theorem essential_predication_cannot_be_personal_identity : ¬ Function.Injective essenceOf := by
  obtain ⟨_, same, _⟩ := numerically_one_essence
  exact fun inj => persons_pairwise_distinct.1 (inj ((same .father).trans (same .son).symm))

/-- Corollary of irreflexivity on the one concrete essence.
    `personal_rank_factors_through_nature_iff` characterizes which independently
    proposed rankings of persons can be assigned at the level of nature. -/
theorem no_strict_rank_by_nature (below : Ousia → Ousia → Prop)
    (strict : ∀ e, ¬ below e e) (p q : Hypostasis) : ¬ below (essenceOf p) (essenceOf q) := by
  obtain ⟨e, same, _⟩ := numerically_one_essence
  rw [same p, same q]
  exact strict e

/-- Test an independently proposed ranking of persons. Edge-sharing of the
    undivided nature forces any essential ranking to agree on all three. -/
theorem personal_rank_factors_through_nature_iff {Rank : Type} (rank : Hypostasis → Rank) :
    (∃ essential : Ousia → Rank, rank = essential ∘ essenceOf) ↔ ∀ p q, rank p = rank q := by
  constructor
  · rintro ⟨essential, rfl⟩ p q
    have equal := (essential_factorization_iff sharedAtomicNature
      (essential ∘ sharedAtomicNature.nature)).mp ⟨essential, rfl⟩
    exact equal (hypostasisEquivPole p) (hypostasisEquivPole q)
  · exact fun equal => ⟨fun _ => rank .father, funext (fun p => equal p .father)⟩

inductive OrderOfOperation where
  | fromFather | throughSon | inSpirit
  deriving DecidableEq

def orderOfOperation : Hypostasis → OrderOfOperation
  | .father => .fromFather
  | .son => .throughSon
  | .spirit => .inSpirit

/-- An appropriation associates an independently shared perfection with a person. -/
structure Appropriation (Perfection : Type) (possesses : Hypostasis → Perfection → Prop) where
  perfection : Perfection
  associatedWith : Hypostasis
  shared : ∀ p, possesses p perfection

/-- The personal accounts of agency may be specified independently.
    Inseparable operation requires their factorization through a shared nature. -/
structure Economy (Work Act : Type) where
  operation : RelationalPole → Work → Act
  fromNature : ∃ f : Ousia → Work → Act, operation = f ∘ sharedAtomicNature.nature

def attributedAct {Work Act : Type} (E : Economy Work Act) (p : Hypostasis) (w : Work) :
    Act × OrderOfOperation := (E.operation (hypostasisEquivPole p) w, orderOfOperation p)

/-- Corollary of `Economy.fromNature`. By `essential_factorization_iff` and
    function extensionality, this premise is equivalent to agreement of all
    persons' acts at every work. The Father's act therefore determines the
    unique token in the three ordered attributions. `common_operation_answers_different_requests`
    exhibits variation across requests. `common_operation_with_unique_personal_term`
    realizes distinct created effects and a unique assuming person with one act. -/
theorem ordered_common_operation {Work Act : Type} (E : Economy Work Act) (w : Work) :
    ∃! a : Act, attributedAct E .father w = (a, .fromFather) ∧
      attributedAct E .son w = (a, .throughSon) ∧ attributedAct E .spirit w = (a, .inSpirit) := by
  have same := (essential_factorization_iff sharedAtomicNature E.operation).mp E.fromNature
  refine ⟨E.operation .source w, ⟨rfl, ?_, ?_⟩, fun _ h => (congrArg Prod.fst h.1).symm⟩
  · exact Prod.ext (congrFun (same .generated .source) w) rfl
  · exact Prod.ext (congrFun (same .proceeding .source) w) rfl

/-- Each person performs the same request-sensitive action. Either request
    can be put to any of them, with a different result across requests. -/
theorem common_operation_answers_different_requests :
    ∃ E : Economy Bool (Option Unit),
      (∀ p q w, (attributedAct E p w).1 = (attributedAct E q w).1) ∧
      ∀ p, (attributedAct E p true).1 = some () ∧ (attributedAct E p false).1 = none := by
  let E : Economy Bool (Option Unit) := ⟨giftAction ∘ sharedAtomicNature.nature, giftAction, rfl⟩
  refine ⟨E, fun p q w => congrFun ((essential_factorization_iff sharedAtomicNature E.operation).mp
    E.fromNature (hypostasisEquivPole p) (hypostasisEquivPole q)) w, ?_⟩
  exact fun p => shared_action_varies_with_request (hypostasisEquivPole p) (hypostasisEquivPole p)

inductive ExternalWork where
  | creation | incarnation | restoration
  deriving DecidableEq

inductive CreatedEffect where
  | createdWorld | humanityAssumedBy (person : Hypostasis) | restoredLife
  deriving DecidableEq

def createdEffect : ExternalWork → Unit → CreatedEffect
  | .creation, _ => .createdWorld
  | .incarnation, _ => .humanityAssumedBy .son
  | .restoration, _ => .restoredLife

def assumedHumanity (p : Hypostasis) (w : ExternalWork) : Prop :=
  createdEffect w () = .humanityAssumedBy p

/-- Distinct created effects and a unique assuming person are compatible
    with the very same divine act token even across different works. -/
theorem common_operation_with_unique_personal_term :
    ∃ E : Economy ExternalWork Unit,
      (∀ p w, (attributedAct E p w).1 = (attributedAct E .son .incarnation).1) ∧
      (∃! p, assumedHumanity p .incarnation) ∧
      createdEffect .incarnation (attributedAct E .son .incarnation).1 ≠
        createdEffect .creation (attributedAct E .son .creation).1 := by
  exact ⟨⟨fun _ _ => (), fun _ _ => (), rfl⟩, fun _ _ => rfl,
    ⟨.son, rfl, fun _ h => (CreatedEffect.humanityAssumedBy.inj h).symm⟩, by decide⟩
/-! ### Personal fidelity and qualitative requirements (Ch. 3, line 99) -/

/-- A future outcome specifies which individuals flourish, their qualitative
    profiles, and aggregate systemic value. -/
structure FutureState (Person Qual : Type) where
  flourishes : Person → Prop
  profile : Person → Qual
  aggregateValue : Nat

def personObs {Person Qual : Type} (f : FutureState Person Qual) (p : Person) : Prop × Qual :=
  (f.flourishes p, f.profile p)

def futureView {Person Qual : Type} (f : FutureState Person Qual) :=
  (f.aggregateValue, qualitativeView (personObs f))

structure QualIso {Person Qual : Type} (left right : FutureState Person Qual) where
  bearers : QualitativeIso (personObs left) (personObs right)
  preserves_agg : left.aggregateValue = right.aggregateValue

namespace QualIso

variable {Person Qual : Type} {f g : FutureState Person Qual} (e : QualIso f g)

abbrev map := e.bearers.relabel
abbrev inv := e.map.symm

theorem preserves_flourish (p : Person) : f.flourishes p ↔ g.flourishes (e.map p) :=
  Iff.of_eq (congrArg Prod.fst (e.bearers.preserves p)).symm

theorem preserves_profile (p : Person) : f.profile p = g.profile (e.map p) :=
  (congrArg Prod.snd (e.bearers.preserves p)).symm

end QualIso

theorem futureView_eq_iff_qualIso {Person Qual : Type} {f g : FutureState Person Qual} :
    futureView f = futureView g ↔ Nonempty (QualIso f g) := by
  constructor
  · intro eq
    obtain ⟨e⟩ := qualitativeView_eq_iff.mp (congrArg Prod.snd eq)
    exact ⟨⟨e, congrArg Prod.fst eq⟩⟩
  · rintro ⟨e⟩
    exact Prod.ext e.preserves_agg (qualitativeView_eq_iff.mpr ⟨e.bearers⟩)

def QualInvariant {Person Qual : Type} (R : FutureState Person Qual → Prop) : Prop :=
  ∀ f g, Nonempty (QualIso f g) → (R f ↔ R g)

theorem qualInvariant_iff_observableInvariant {Person Qual : Type} (R : FutureState Person Qual → Prop) :
    QualInvariant R ↔ ObservableInvariant futureView {f | R f} :=
  ⟨fun h e f => h _ _ (futureView_eq_iff_qualIso.mp (e.property f).symm),
   fun h _ _ iso => indifference h (futureView_eq_iff_qualIso.mpr iso)⟩

/-- Two futures satisfy exactly the same qualitative requirements if and
    only if there is an observation-preserving relabeling of their bearers.
    When views differ, membership in the first view's fiber separates them. -/
theorem qualitative_agreement_iff_relabeling {Person Qual : Type} (f g : FutureState Person Qual) :
    (∀ R, QualInvariant R → (R f ↔ R g)) ↔ Nonempty (QualIso f g) := by
  constructor
  · intro agree
    let R (x : FutureState Person Qual) := futureView f = futureView x
    have invariant : QualInvariant R := by
      intro x y iso
      unfold R
      rw [futureView_eq_iff_qualIso.mpr iso]
    exact futureView_eq_iff_qualIso.mp ((agree R invariant).mp rfl)
  · exact fun iso _ invariant => invariant f g iso

theorem qualitative_persistence_iff {Person Qual : Type} (F : KripkeFrame (FutureState Person Qual)) :
    (∀ R : Set (FutureState Person Qual), QualInvariant (· ∈ R) → R ⊆ F.box R) ↔
      F.access ≤ (Setoid.ker futureView).r := by
  simpa only [qualInvariant_iff_observableInvariant, Set.ofPred_mem_eq] using
    F.collapse_invariant_iff futureView
/-- The fixed domain names possible recipients. Only flourishing at the end
    is observable in this reduct of the chapter's histories. -/
inductive TwoPerson where
  | injuredWoman
  | flourishingDuplicate
  deriving DecidableEq, Repr

def fHeal : FutureState TwoPerson Unit where
  flourishes := fun x => x = .injuredWoman
  profile := fun _ => ()
  aggregateValue := 100

def fReplace : FutureState TwoPerson Unit where
  flourishes := fun x => x = .flourishingDuplicate
  profile := fun _ => ()
  aggregateValue := 100

def swapTwoPerson := Equiv.swap TwoPerson.injuredWoman TwoPerson.flourishingDuplicate

theorem swapTwoPerson_involutive (x : TwoPerson) : swapTwoPerson (swapTwoPerson x) = x :=
  Equiv.swap_apply_self _ _ x

def replacementQualIso : QualIso fHeal fReplace where
  bearers := ⟨swapTwoPerson, fun p => by
    cases p <;> simp [personObs, swapTwoPerson, fHeal, fReplace]⟩
  preserves_agg := rfl

/-- Endpoints agree under relabeling. Pairing earlier injury and eventual
    relief on the same bearer yields different observations without names. -/
theorem endpoint_symmetry_does_not_extend_to_injury_histories :
    let trace (survivor p : TwoPerson) :=
      (singleBearer .injuredWoman Condition.injured p, singleBearer survivor Condition.painless p)
    futureView fHeal = futureView fReplace ∧
      qualitativeView (trace .injuredWoman) ≠ qualitativeView (trace .flourishingDuplicate) :=
  ⟨futureView_eq_iff_qualIso.mpr ⟨replacementQualIso⟩,
    recovery_histories_are_distinguishable (a := TwoPerson.injuredWoman)
      (b := .flourishingDuplicate) (by decide)⟩

/-- A history realizing the two endpoint states. The woman is alive before
    either outcome. Only replacement entails her death in this example.
    Survival is supplied separately from the qualitative flourishing profile. -/
theorem healing_and_replacement_admit_distinct_survival_histories :
    ∃ (initiallyAlive : TwoPerson → Prop) (aliveAfter : FutureState TwoPerson Unit → TwoPerson → Prop),
      initiallyAlive .injuredWoman ∧ ¬ initiallyAlive .flourishingDuplicate ∧
      (∀ f p, f.flourishes p → aliveAfter f p) ∧
      aliveAfter fHeal .injuredWoman ∧ ¬ aliveAfter fReplace .injuredWoman ∧
      aliveAfter fReplace .flourishingDuplicate := by
  exact ⟨fun p => p = .injuredWoman, fun f => f.flourishes, rfl, by decide,
    fun _ _ h => h, rfl, fun h => TwoPerson.noConfusion h, rfl⟩

/-- Corollary of qualitative invariance applied to `replacementQualIso`
    (Ch. 3 `c03-impersonal-replies`, l. 99). `qualitative_agreement_iff_relabeling`
    proves the converse for arbitrary futures. `endpoint_symmetry_does_not_extend_to_injury_histories`
    shows that tracking injury and relief on the same bearer distinguishes these histories. -/
theorem qualitative_requirement_indifferent_to_replacement
    (R : FutureState TwoPerson Unit → Prop) (hInv : QualInvariant R) :
    R fHeal ↔ R fReplace :=
  (qualitative_agreement_iff_relabeling fHeal fReplace).mpr ⟨replacementQualIso⟩ R hInv
/-- A nonconstant qualitative requirement can inspect both individual profiles
    and total value. The inverse bijection transports a witness back. -/
theorem qualitative_flourishing_threshold_invariant {Person Qual : Type}
    (good : Qual → Prop) (threshold : Nat) :
    QualInvariant (fun f : FutureState Person Qual =>
      threshold ≤ f.aggregateValue ∧ ∃ p, f.flourishes p ∧ good (f.profile p)) := by
  intro f g ⟨e⟩
  constructor
  · intro ⟨hVal, p, hp, hg⟩
    exact ⟨e.preserves_agg ▸ hVal, e.map p, (e.preserves_flourish p).mp hp,
      e.preserves_profile p ▸ hg⟩
  · intro ⟨hVal, q, hq, hg⟩
    refine ⟨e.preserves_agg.symm ▸ hVal, e.inv q, (e.preserves_flourish _).mpr ?_, ?_⟩
    · simpa only [QualIso.inv, Equiv.apply_symm_apply] using hq
    · simpa only [e.preserves_profile, QualIso.inv, Equiv.apply_symm_apply] using hg
/-- No qualitative predicate can characterize fulfillment for a designated
    recipient in all futures, even on this finite domain. -/
theorem named_recipient_flourishing_is_not_qualitative :
    ¬ ∃ R : FutureState TwoPerson Unit → Prop, QualInvariant R ∧
      ∀ f, R f ↔ f.flourishes .injuredWoman := by
  intro ⟨R, hInv, hSpec⟩
  have healed := (hSpec fHeal).mpr rfl
  have replaced := (hSpec fReplace).mp
    ((qualitative_requirement_indifferent_to_replacement R hInv).mp healed)
  cases replaced

/-- If histories also mark the unique earlier injury, a single bijection
    cannot preserve both the injury and the final flourishing. Even an
    unnamed historical predicate can constrain numerical continuity. -/
theorem no_replacement_iso_preserving_initial_injury :
    ¬ ∃ e : QualIso fHeal fReplace, ∀ p : TwoPerson,
      (p = .injuredWoman ↔ e.map p = .injuredWoman) := by
  intro ⟨e, preservesInjury⟩
  have fixed := (preservesInjury .injuredWoman).mp rfl
  have restored := (e.preserves_flourish .injuredWoman).mp rfl
  rw [fixed] at restored
  cases restored

/-- Futures describe the original bearers. A route tracks their bodies through
    the change. A source may identify the wrong later stage, or identify none. -/
structure SourceProfile (Person Qual : Type) where
  route : ContinuityRoute Person
  identifiesAs : DisruptionStage route → Option (DisruptionStage route)
  willsGoodForSakeOf : Person → Prop
  produces : FutureState Person Qual

def SourceProfile.knowsIndividual {Person Qual : Type} (s : SourceProfile Person Qual)
    (p : Person) : Prop :=
  ∃ q, s.identifiesAs (.before p) = some (.after q) ∧
    SameBearer (DisruptionStage.before (route := s.route) p) (DisruptionStage.after q)

theorem knows_individual_iff_tracks_recipient {Person Qual : Type} (s : SourceProfile Person Qual)
    (p : Person) : s.knowsIndividual p ↔
      s.identifiesAs (.before p) = some (.after (s.route.destination p)) := by
  constructor
  · rintro ⟨q, recognized, same⟩
    rw [(DisruptionStage.sameBearer_before_after_iff _ _ _).mp same]
    exact recognized
  · intro recognized
    exact ⟨_, recognized, (DisruptionStage.sameBearer_before_after_iff _ _ _).mpr rfl⟩

def KeepsPersonalFaithWith {Person Qual : Type}
    (s : SourceProfile Person Qual) (p : Person) : Prop :=
  s.knowsIndividual p ∧ s.willsGoodForSakeOf p ∧ s.produces.flourishes p

theorem replacement_fails_personal_fidelity
    (s : SourceProfile TwoPerson Unit) (hProd : s.produces = fReplace) :
    ¬ KeepsPersonalFaithWith s .injuredWoman := by
  rintro ⟨_, _, flourishes⟩
  rw [hProd] at flourishes
  exact TwoPerson.noConfusion flourishes

/-- Compare two identifications through the same disruption, with identical
    intention and healing. The original body label picks out the other bearer
    afterwards. The route supplies the independent identity test. -/
private def healingSource (identified : Option TwoPerson) : SourceProfile TwoPerson Unit where
  route := .reconstitution 1 swapTwoPerson
  identifiesAs
    | .before .injuredWoman => identified.map DisruptionStage.after
    | _ => none
  willsGoodForSakeOf p := p = .injuredWoman
  produces := fHeal

theorem personal_healing_satisfies_fidelity :
    ∃ s : SourceProfile TwoPerson Unit,
      s.produces = fHeal ∧ KeepsPersonalFaithWith s .injuredWoman := by
  refine ⟨healingSource (some .flourishingDuplicate), rfl,
    (knows_individual_iff_tracks_recipient ..).mpr ?_, rfl, rfl⟩
  simp [healingSource, ContinuityRoute.destination, swapTwoPerson]

theorem misidentification_defeats_fidelity_despite_healing :
    let s := healingSource (some .injuredWoman)
    s.produces.flourishes .injuredWoman ∧ s.willsGoodForSakeOf .injuredWoman ∧
    s.identifiesAs (.before .injuredWoman) = some (.after .injuredWoman) ∧
    ¬ KeepsPersonalFaithWith s .injuredWoman := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have claimed := (knows_individual_iff_tracks_recipient ..).mp h.1
  simp [healingSource, ContinuityRoute.destination, swapTwoPerson] at claimed

theorem impersonal_continuity_is_not_yet_personal_fidelity :
    ∃ s : SourceProfile TwoPerson Unit,
      s.produces = fHeal ∧ s.produces.flourishes .injuredWoman ∧
      (∀ p, ¬ s.knowsIndividual p) ∧ (∀ p, ¬ s.willsGoodForSakeOf p) ∧
      ¬ KeepsPersonalFaithWith s .injuredWoman := by
  let s : SourceProfile TwoPerson Unit := {
    route := .continuousEmbodiment, identifiesAs := fun _ => none
    willsGoodForSakeOf := fun _ => False, produces := fHeal }
  have unknown (p : TwoPerson) : ¬ s.knowsIndividual p := by
    rintro ⟨q, claimed, _⟩
    cases claimed
  exact ⟨s, rfl, rfl, unknown, fun _ => id, fun h => unknown _ h.1⟩

/-! ### Productive knowledge and a regress of prior choices (Ch. 3, lines 109 to 115) -/

/-- The domain consists of intentional exercises. An edge means the first
    exercise chooses the second. Priority here is explanatory. -/
def BasicExercise {Act : Type} (prior : Act → Act → Prop) (a : Act) : Prop :=
  ∀ b, ¬ prior b a

/-- A universal demand for a chooser generates an actual infinite sequence
    from any specified exercise. Choice selects a predecessor at each step. -/
theorem prior_choice_demand_generates_regress {Act : Type} (prior : Act → Act → Prop)
    (priorRequired : ∀ a, ∃ b, prior b a) (start : Act) :
    ∃ chain : Nat → Act, chain 0 = start ∧ ∀ n, prior (chain (n + 1)) (chain n) := by
  let previous := fun a => Classical.choose (priorRequired a)
  let chain (n : Nat) : Act := Nat.rec (motive := fun _ => Act) start (fun _ a => previous a) n
  exact ⟨chain, rfl, fun n => Classical.choose_spec (priorRequired (chain n))⟩

/-- Acyclic explanatory priority makes every positive segment of a predecessor
    chain connect distinct exercises, even without global well-foundedness. -/
theorem prior_choice_demand_generates_distinct_regress {Act : Type} (prior : Act → Act → Prop)
    (demand : ∀ a, ∃ b, prior b a) (acyclic : ∀ a, ¬ Relation.TransGen prior a a) (start : Act) :
    ∃ chain : Nat → Act, chain 0 = start ∧ (∀ n, prior (chain (n+1)) (chain n)) ∧
      Function.Injective chain := by
  obtain ⟨chain, first, step⟩ := prior_choice_demand_generates_regress prior demand start
  have segment {i j : Nat} (lt : i < j) : Relation.TransGen prior (chain j) (chain i) := by
    induction j, lt using Nat.le_induction with
    | base => exact .single (step i)
    | succ j _ ih => exact .head (step j) ih
  have distinct {i j : Nat} (lt : i < j) (eq : chain i = chain j) : False :=
    acyclic _ (eq ▸ segment lt)
  refine ⟨chain, first, step, fun {i j} eq => ?_⟩
  rcases lt_trichotomy i j with lt | same | gt
  · exact (distinct lt eq).elim
  · exact same
  · exact (distinct gt eq.symm).elim

/-- Pairwise asymmetry still permits Reality's three-act cycle. Every
    exercise has a predecessor, but every infinite trace repeats an act. -/
theorem asymmetric_prior_choice_can_repeat :
    (∀ x y, cyclicDependence.sustains x y → ¬ cyclicDependence.sustains y x) ∧
    (∀ x, ∃ y, cyclicDependence.sustains y x) ∧
    ∀ chain : Nat → Fin 3, ¬ Function.Injective chain :=
  ⟨fun x y => finite_asymmetric_cycle_without_ground.2.1 y x,
    fun x => ⟨x + 1, rfl⟩, not_injective_infinite_finite⟩

theorem basic_exercise_underlies_accessible_act {Act : Type} {prior : Act → Act → Prop}
    {a : Act} (grounded : Acc prior a) :
    ∃ b, BasicExercise prior b ∧ Relation.ReflTransGen prior b a :=
  exists_root_of_acc grounded

theorem accessible_exercise_refutes_universal_prior_choice {Act : Type}
    {prior : Act → Act → Prop} {a : Act} (grounded : Acc prior a) :
    ¬ ∀ act, ∃ b, prior b act := by
  obtain ⟨root, basic, _⟩ := basic_exercise_underlies_accessible_act grounded
  intro demand
  obtain ⟨b, hb⟩ := demand root
  exact basic b hb

/-- Accessibility excludes even one infinite branch from this act, including
    in relations that allow more than one predecessor at a step. -/
theorem accessible_exercise_excludes_infinite_regress {Act : Type}
    {prior : Act → Act → Prop} {a : Act} (grounded : Acc prior a) :
    ¬ ∃ chain : Nat → Act, chain 0 = a ∧ ∀ n, prior (chain (n + 1)) (chain n) := by
  induction grounded with
  | intro a _ ih =>
    intro ⟨chain, start, step⟩
    have first : prior (chain 1) a := start ▸ step 0
    exact ih (chain 1) first ⟨fun n => chain (n + 1), rfl, fun n => step (n + 1)⟩

/-- Universal prior choice is consistent on an ungrounded order. -/
theorem prior_choice_without_basic_exercise :
    ∃ prior : Nat → Nat → Prop, (∀ a, ∃ b, prior b a) ∧
      (∀ a, ¬ prior a a) ∧ ¬ ∃ a, BasicExercise prior a := by
  refine ⟨fun b a => a < b, fun a => ⟨a+1, Nat.lt_succ_self a⟩,
    Nat.lt_irrefl, ?_⟩
  exact fun ⟨a, basic⟩ => basic (a+1) (Nat.lt_succ_self a)

/-- An exercise selects a gift using its understanding of the addressee's
    situation. Dispatch can fail or deliver to a different recipient.
    Intention, actual need, and the result of dispatch are independent data. -/
structure ProductiveAgency (Act Person Reason Gift : Type) where
  priorChoice : Act → Act → Prop
  need : Person → Reason
  understands : Act → Person → Reason
  intends : Act → Person → Bool
  fitting : Person → Reason → Gift → Prop
  selectGift : Act → Person → Reason → Gift
  selectionFits : ∀ a p r, fitting p r (selectGift a p r)
  dispatch : Person → Gift → Option (Person × Gift)

def ProductiveAgency.selected {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) (a : Act) (p : Person) : Gift :=
  A.selectGift a p (A.understands a p)

def ProductiveAgency.deliveredFor {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) (a : Act) (p : Person) (reason : Reason) :
    Option (Person × Gift) :=
  if A.intends a p then A.dispatch p (A.selectGift a p reason) else none

def ProductiveAgency.delivered {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) (a : Act) (p : Person) : Option (Person × Gift) :=
  A.deliveredFor a p (A.understands a p)

/-- Evaluate a dispatch by its recipient and the fitness of the delivered gift
    for that person's actual need. The same test applies under every belief. -/
def ProductiveAgency.meetsNeed {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) (p : Person) (delivery : Option (Person × Gift)) :
    Prop := ∃ g, delivery = some (p, g) ∧ A.fitting p (A.need p) g

/-- Correct understanding selects the gift that reaches this person. Holding
    their need and the dispatch rule fixed, some other understood reason must
    leave them without a fitting gift. -/
def ProductiveAgency.knowinglyGives {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) (a : Act) (p : Person) (g : Gift) : Prop :=
  A.understands a p = A.need p ∧ A.selected a p = g ∧ A.delivered a p = some (p, g) ∧
    ∃ r, ¬ A.meetsNeed p (A.deliveredFor a p r)

theorem knowingly_given_gift_fits_recipient {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) {a p g} (h : A.knowinglyGives a p g) :
    A.intends a p = true ∧ A.fitting p (A.need p) g := by
  refine ⟨?_, ?_⟩
  · cases intent : A.intends a p with
    | false => simpa [ProductiveAgency.delivered, ProductiveAgency.deliveredFor, intent] using h.2.2.1
    | true => rfl
  · rw [← h.1, ← h.2.1]
    exact A.selectionFits a p (A.understands a p)

/-- Changing only the understood reason can change whether the recipient's
    actual need is met. A change of tag that preserves fitness leaves this
    outcome unchanged. -/
theorem knowingly_giving_changes_need_fulfillment {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) {a p g} (h : A.knowinglyGives a p g) :
    A.meetsNeed p (A.delivered a p) ∧ ∃ r, ¬ A.meetsNeed p (A.deliveredFor a p r) :=
  ⟨⟨g, h.2.2.1, (knowingly_given_gift_fits_recipient A h).2⟩, h.2.2.2⟩

theorem reason_blind_delivery_fails_productive_knowledge {Act Person Reason Gift : Type}
    (A : ProductiveAgency Act Person Reason Gift) (a : Act) (p : Person) (g : Gift)
    (blind : ∀ r, A.deliveredFor a p r = A.delivered a p) : ¬ A.knowinglyGives a p g := by
  intro h
  obtain ⟨met, r, unmet⟩ := knowingly_giving_changes_need_fulfillment A h
  exact unmet (blind r ▸ met)

/-- In this model the first component meets a recipient's need and the second
    is a discretionary alternative. Both basic exercises can meet the need. -/
private def careAgency (needs : TwoPerson → Bool) :
    ProductiveAgency Bool TwoPerson Bool (Bool × Bool) where
  priorChoice _ _ := False
  need := needs
  understands _ p := needs p
  intends _ _ := true
  fitting _ reason gift := gift.1 = reason
  selectGift exercise _ reason := (reason, exercise)
  selectionFits _ _ _ := rfl
  dispatch p g := some (p, g)

private theorem careAgency_gives (needs : TwoPerson → Bool) (p : TwoPerson) (a : Bool) :
    (careAgency needs).knowinglyGives a p (needs p, a) := by
  refine ⟨rfl, rfl, rfl, !(needs p), ?_⟩
  rintro ⟨gift, delivered, fits⟩
  have eq : (!(needs p), a) = gift := congrArg Prod.snd (Option.some.inj delivered)
  subst gift
  change (!(needs p)) = needs p at fits
  cases h : needs p <;> simp [h] at fits

theorem basic_productive_exercise_allows_alternatives (needs : TwoPerson → Bool) (p : TwoPerson) :
    let A := careAgency needs
    (∀ a, BasicExercise A.priorChoice a) ∧
    (∀ a, A.knowinglyGives a p (needs p, a)) ∧ A.selected true p ≠ A.selected false p := by
  exact ⟨fun _ _ => id, careAgency_gives needs p, fun eq => Bool.noConfusion (congrArg Prod.snd eq)⟩

/-- Hold the exercise, person, intention, selection rule and dispatch fixed.
    Changing the understood reason changes the gift that actually reaches
    this person. Misreading a changed need still produces the old delivery. -/
theorem productive_knowledge_guides_this_gift (a : Bool) (p : TwoPerson) :
    let A := careAgency (fun _ => false)
    let B := { A with need := fun _ => true, understands := fun _ _ => true }
    let mistaken := { B with understands := A.understands }
    A.intends a p = B.intends a p ∧ A.knowinglyGives a p (false, a) ∧
    B.knowinglyGives a p (true, a) ∧ A.selected a p ≠ B.selected a p ∧
    A.delivered a p ≠ B.delivered a p ∧ mistaken.need = B.need ∧
    mistaken.delivered a p = A.delivered a p ∧ ¬ mistaken.knowinglyGives a p (false, a) := by
  exact ⟨rfl, careAgency_gives (fun _ => false) p a, careAgency_gives (fun _ => true) p a,
    fun eq => Bool.noConfusion (congrArg Prod.fst eq), fun eq => Bool.noConfusion
    (congrArg (fun pair : TwoPerson × (Bool × Bool) => pair.2.1) (Option.some.inj eq)),
    rfl, rfl, fun h => Bool.noConfusion h.1⟩

/-! ### Dependence, created powers, and particular providence (Claims 2 and 2C) -/

/-- Times are internal to the history. There is no first material stage in
    the actual history, and one accessible alternative contains none of them. -/
theorem beginningless_dependent_history :
    let M := ddfFreeCreationWitness
    ∃ lives : TwoWorld → Int → Prop,
      (∀ w t, lives w t → M.willsThisCreation w) ∧
      (∀ t, lives .wCreated t ∧ ∃ s, s < t ∧ lives .wCreated s) ∧
      Possible M.toModalFrame (fun w => ∀ t, ¬ lives w t) .wCreated := by
  refine ⟨fun w _ => w = .wCreated, fun _ _ h => h ▸ rfl, ?_, ?_⟩
  · intro t
    exact ⟨rfl, t - 1, by omega, rfl⟩
  · exact ⟨.wUncreated, trivial, fun _ => TwoWorld.noConfusion⟩

/-- Neutral observations of existence: the candidate source is always
    present, while material exists only at the designated world. -/
def materialHistory (w : Bool) : Unit ⊕ Unit → Prop
  | .inl _ => True
  | .inr _ => w = true

/-- Both frames realize the same observations. Their sustaining relations
    disagree even on whether material has any ground at all. The explanatory
    principle therefore distinguishes the two interpretations. -/
theorem contingency_alone_leaves_dependence_open :
    let received := (lovingChoice optionalGift).recipientGrounding true
    let brute := { received with sustains := fun _ _ => False }
    received.actual = brute.actual ∧ received.existsAt = materialHistory ∧
    brute.existsAt = materialHistory ∧ Contingent received (.inr ()) ∧ Contingent brute (.inr ()) ∧
    DependsOn received (.inr ()) (.inl ()) ∧ (∀ y, ¬ DependsOn brute (.inr ()) y) ∧
    GroundingAdequacy received ∧ ¬ GroundingAdequacy brute := by
  obtain ⟨actual, same, hc, hb, edge, noEdge, adequate, inadequate⟩ :=
    recipient_contingency_leaves_dependence_open
  have observed : ((lovingChoice optionalGift).recipientGrounding true).existsAt = materialHistory := by
    funext w entity
    cases entity <;> cases w <;> simp [CreativeAgency.recipientGrounding, lovingChoice,
      optionalGift, materialHistory]
  exact ⟨actual, observed, same.symm.trans observed, hc, hb, edge, noEdge, adequate, inadequate⟩

/-- The explanatory principle supplies the first edge. Accessibility of
    this dependent grounds the path, and identification of its terminal
    source is a further premise. -/
theorem contingent_material_receives_being {W Entity : Type} (F : KripkeFrame W)
    (G : GroundingFrame W Entity) (material giver : Entity)
    (contingent : contingentAt F G G.actual material) (explanation : GroundingAdequacy G)
    (grounded : Acc G.sustains material)
    (identifySource : ∀ g, SelfExistentGround G g → Relation.TransGen G.sustains g material → g = giver) :
    SelfExistentGround G giver ∧ Relation.TransGen G.sustains giver material := by
  obtain ⟨g, source, path⟩ := contingentAt_reaches_ground G F explanation grounded contingent
  exact identifySource g source path ▸ And.intro source path

/-- Internal steps of an endless series can be identical with and without
    a common external ground. Both series satisfy the explanatory principle. -/
theorem internal_regress_leaves_external_ground_open :
    GroundingAdequacy endlessRegress ∧ GroundingAdequacy sustainedRegress ∧
    (∀ g x, endlessRegress.sustains g x ↔ sustainedRegress.sustains (some g) (some x)) ∧
    (¬ ∃ g, ExternalGround endlessRegress (DerivativeSeries endlessRegress) g) ∧
    ExternalGround sustainedRegress (DerivativeSeries sustainedRegress) none :=
  ⟨endless_regress_without_ground.1, sustained_regress_with_ground.1, fun _ _ => Iff.rfl,
    endless_regress_without_ground.2.2.2.2.2, sustained_regress_with_ground.2.2.1⟩

/-- Fullness suffices for the tree in both worlds. A second creature is
    possible yet absent at the designated world itself. -/
theorem fullness_sufficient_for_one_gift_does_not_actualize_all :
    let creatures (w : Bool) : Set Bool := {g | g = true ∨ w = false}
    let A := lovingChoice (fun w => some (creatures w))
    let present (g w : Bool) := ∃ population, A.outcome w = some population ∧ g ∈ population
    true ∈ A.frame.box A.perfect ∧ (∀ w, present true w) ∧
      (∀ g, true ∈ A.frame.dia {w | present g w}) ∧ ¬ present false true := by
  intro creatures A present
  have membership (g w : Bool) : present g w ↔ g ∈ creatures w := by
    refine ⟨?_, fun member => ⟨_, rfl, member⟩⟩
    rintro ⟨population, delivered, member⟩
    exact (Option.some.inj delivered).symm ▸ member
  refine ⟨fun _ _ => mutual_love_of_distinct_poles, fun w => (membership true w).mpr (Or.inl rfl),
    fun g => ⟨false, trivial, (membership g false).mpr (Or.inr rfl)⟩, ?_⟩
  intro h
  rcases (membership false true).mp h with eq | eq <;> cases eq

/-- Lifting efficacy from an individual to every accessible recipient uses a
    uniform sufficiency premise. -/
theorem uniform_sufficiency_actualizes_all {Gift : Type} (M : CreationModel)
    (w : M.World) (actual : Gift → M.World → Prop)
    (necessaryFullness : Necessary M.toModalFrame M.divinePerfection w)
    (uniformSufficiency : ∀ g v, M.divinePerfection v → actual g v) :
    Necessary M.toModalFrame (fun v => ∀ g, actual g v) w :=
  fun v hv g => uniformSufficiency g v (necessaryFullness v hv)

/-- The giver can sustain or withhold life. An outcome predicate records
    whether a specified further good is realized. Varying a created power
    with divine support fixed tests its secondary causal contribution. -/
structure SustainedPower where
  alive : Bool → Prop
  outcome : Bool → Bool → Prop
  dependentLife : ∀ support, alive support ↔ support = true
  effectNeedsLife : ∀ support exercise, outcome support exercise → alive support

/-- The first system requires both causes. The second normally uses the same
    created means and also has a way to restore the good when they fail. -/
theorem total_support_leaves_particular_restoration_open :
    ∃ (ordinary : SustainedPower) (restore : Bool → Bool → Bool → Prop),
      ordinary.outcome true true ∧ ¬ ordinary.outcome true false ∧
      (∀ support, ¬ ordinary.outcome support false) ∧
      (∀ support exercise, restore false support exercise ↔ ordinary.outcome support exercise) ∧
      (∀ intervene support exercise, restore intervene support exercise → ordinary.alive support) ∧
      restore true true false := by
  let ordinary : SustainedPower := {
    alive := fun support => support = true
    outcome := fun support exercise => support = true ∧ exercise = true
    dependentLife := fun _ => Iff.rfl
    effectNeedsLife := fun _ _ h => h.1 }
  let restore := fun (intervene support exercise : Bool) =>
    support = true ∧ (exercise = true ∨ intervene = true)
  refine ⟨ordinary, restore, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.2,
    fun _ h => Bool.noConfusion h.2, ?_, fun _ _ _ h => h.1, rfl, Or.inr rfl⟩
  intro support exercise
  change (_ ∧ (_ ∨ false = true)) ↔ (_ ∧ _)
  simp

/-- Both accounts give the same outcomes for every ordinary exercise.
    With support present and exercise failed, one admits a restorative
    intervention and the other lacks any intervention securing that good. -/
theorem ordinary_power_does_not_determine_restorative_control :
    ∃ (power : SustainedPower) (limited restorative : Bool → Bool → Bool → Prop),
      (∀ s e, (limited false s e ↔ power.outcome s e) ∧
        (restorative false s e ↔ power.outcome s e)) ∧
      power.alive true ∧ power.outcome true true ∧
      (∀ i s e, (limited i s e ∨ restorative i s e) → power.alive s) ∧
      (¬ ∃ i, limited i true false) ∧ ∃ i, restorative i true false := by
  obtain ⟨power, restore, succeeds, fails, _, ordinary, supported, recovered⟩ :=
    total_support_leaves_particular_restoration_open
  refine ⟨power, fun _ => power.outcome, restore, fun s e => ⟨Iff.rfl, ordinary s e⟩,
    power.effectNeedsLife _ _ succeeds, succeeds, ?_, fun ⟨_, h⟩ => fails h, true, recovered⟩
  exact fun i s e h => h.elim (power.effectNeedsLife s e) (supported i s e)

/-- An evidential judgment about a sign (4.132 to 134) distinguishes evidence
    of occurrence from evidence of significance. Created organization and
    knowledge of a mechanism are independent descriptors of this evidence. -/
structure EventEvidence where
  occurrence : Prop
  significance : Prop
  mechanismKnown : Prop
  organizedCreatedCauses : Prop

def EventEvidence.supportsSign (e : EventEvidence) : Prop :=
  e.occurrence ∧ e.significance

/-- Even with independently warranted occurrence, every fixed description
    of mechanism and organization admits opposing judgments of sign warrant. -/
theorem causal_description_underdetermines_sign (known organized : Prop) :
    ∃ e f : EventEvidence, e.occurrence ∧ f.occurrence ∧
      (e.mechanismKnown ↔ known) ∧ (f.mechanismKnown ↔ known) ∧
      (e.organizedCreatedCauses ↔ organized) ∧ (f.organizedCreatedCauses ↔ organized) ∧
      e.supportsSign ∧ ¬ f.supportsSign := by
  exact ⟨⟨True, True, known, organized⟩, ⟨True, False, known, organized⟩,
    trivial, trivial, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ⟨trivial, trivial⟩, fun h => h.2⟩

/-- Boethius's scope distinction (4.96 to 102), for a single dated event.
    A factive knower can know an event at the actual world while that event
    fails elsewhere. The same connection holds throughout the frame. -/
theorem infallible_knowledge_of_a_contingent_event :
    let F := ddfFreeCreationWitness.toModalFrame
    ∃ knows occurs : TwoWorld → Prop,
      Necessary F (fun v => knows v → occurs v) .wCreated ∧
      knows .wCreated ∧ ¬ Necessary F occurs .wCreated := by
  exact ⟨fun v => v = .wCreated, fun v => v = .wCreated, fun _ _ h => h, rfl,
    fun h => TwoWorld.noConfusion (h .wUncreated trivial)⟩

/-- Observed worlds have matching decision and force inputs. Two causal
    laws agree there on both walking and the factive report. An intervention
    holding force fixed separates decision-sensitive from compelled walking. -/
theorem factive_observations_leave_control_open :
    ∃ free forced : Bool → Bool → Bool,
      (∀ w, free w w = w ∧ forced w w = w) ∧
      (∀ w, (w = true ↔ free w w = true) ∧ (w = true ↔ forced w w = true)) ∧
      (∀ force, free false force ≠ free true force ∧ forced false force = forced true force) ∧
      (∀ decision, forced decision false ≠ forced decision true) := by
  exact ⟨fun decision _ => decision, fun _ force => force, fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ => ⟨Bool.noConfusion, rfl⟩,
    fun _ => Bool.noConfusion⟩

/-- A restoration names both the recipient and the date from which the
    promise is measured. -/
structure Restoration (Person : Type) where
  recipient : Person
  time : Nat

def EnduringFrom {Person : Type} (well : Person → Nat → Prop) (p : Person) (start : Nat) : Prop :=
  ∀ t, start ≤ t → well p t

def EnduringGood {Person : Type} (well : Person → Nat → Prop) (restored : Restoration Person) : Prop :=
  EnduringFrom well restored.recipient restored.time

theorem loss_defeats_enduring_promise {Person : Type} (well : Person → Nat → Prop)
    (restored : Restoration Person) {t : Nat} (later : restored.time ≤ t)
    (lost : ¬ well restored.recipient t) : ¬ EnduringGood well restored :=
  fun secure => lost (secure t later)

theorem recurrent_loss_defeats_enduring_promise {Person : Type}
    (well : Person → Nat → Prop) (restored : Restoration Person)
    (laterLoss : ∀ start, ∃ t, start ≤ t ∧ ¬ well restored.recipient t) :
    ¬ EnduringGood well restored := by
  obtain ⟨t, later, lost⟩ := laterLoss restored.time
  exact loss_defeats_enduring_promise well restored later lost

/-- A single lapse after the named restoration defeats its promise, even
    though the very same recipient is permanently well from time two. -/
theorem eventual_recovery_does_not_fulfill_incorruptibility :
    let restored : Restoration TwoPerson := ⟨.injuredWoman, 0⟩
    ∃ well : TwoPerson → Nat → Prop,
      well restored.recipient restored.time ∧ ¬ well restored.recipient 1 ∧
      EnduringFrom well restored.recipient 2 ∧ ¬ EnduringGood well restored := by
  let well := fun (p : TwoPerson) (t : Nat) => p = .injuredWoman ∧ t ≠ 1
  refine ⟨well, ⟨rfl, by decide⟩, fun h => h.2 rfl, fun t ht => ⟨rfl, by omega⟩, ?_⟩
  exact loss_defeats_enduring_promise well _ (t := 1) (by decide) (fun h => h.2 rfl)

theorem finite_care_leaves_enduring_promise_open (duration : Nat) :
    let restored : Restoration TwoPerson := ⟨.injuredWoman, 0⟩
    ∃ well : TwoPerson → Nat → Prop,
      (∀ t, t ≤ duration → well restored.recipient t) ∧ ¬ EnduringGood well restored := by
  let well := fun (p : TwoPerson) (t : Nat) => p = .injuredWoman ∧ t ≤ duration
  refine ⟨well, fun _ ht => ⟨rfl, ht⟩, ?_⟩
  exact loss_defeats_enduring_promise well _ (Nat.zero_le (duration+1))
    (fun h => Nat.not_succ_le_self duration h.2)

structure Petition (Person Good : Type) where
  requester : Person
  beneficiary : Person
  good : Good
  time : Nat

structure Delivery (Person Good : Type) where
  recipient : Person
  good : Good
  time : Nat

/-- The index types name actual requests and deliveries. The response
    relation records which petition occasioned a delivery. -/
structure PetitionHistory (RequestId DeliveryId Person Good : Type) where
  request : RequestId → Petition Person Good
  delivery : DeliveryId → Delivery Person Good
  inResponseTo : DeliveryId → RequestId → Prop
  recallsRequest : Person → RequestId → Nat → Prop

def PetitionHistory.answered {I D P G : Type} (H : PetitionHistory I D P G) (i : I) : Prop :=
  ∃ d, H.inResponseTo d i ∧ (H.delivery d).recipient = (H.request i).beneficiary ∧
    (H.delivery d).good = (H.request i).good ∧ (H.request i).time < (H.delivery d).time

/-- Two distinct requests for the same beneficiary and good, and one actual
    delivery. All observable features of the two requests coincide. -/
private def petitionTrial (requester recipient : TwoPerson) (good : Bool) (time : Nat)
    (reply : Option Bool) : PetitionHistory Bool Unit TwoPerson Bool where
  request _ := ⟨requester, .injuredWoman, true, 0⟩
  delivery _ := ⟨recipient, good, time⟩
  inResponseTo _ i := reply = some i
  recallsRequest p _ t := p = requester ∧ t = 0

/-- The exact verdict for every recipient, delivered good, date and response
    link in the trial. The requester may petition for somebody else. -/
theorem petition_trial_answered_iff (requester recipient : TwoPerson) (good : Bool) (time : Nat)
    (reply : Option Bool) (i : Bool) :
    (petitionTrial requester recipient good time reply).answered i ↔
      reply = some i ∧ recipient = .injuredWoman ∧ good = true ∧ 0 < time :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem forgotten_petition_can_be_answered_only_for_its_petitioner :
    let H (p : TwoPerson) := petitionTrial .injuredWoman p true 1 (some true)
    (∀ p, ((H p).request true).requester = .injuredWoman ∧
      ((H p).request true).beneficiary = .injuredWoman ∧
      (H p).recallsRequest .injuredWoman true 0 ∧ ¬ (H p).recallsRequest .injuredWoman true 1 ∧
      ((H p).delivery ()).recipient = p) ∧
    (H .injuredWoman).answered true ∧ ¬ (H .flourishingDuplicate).answered true := by
  exact ⟨fun _ => ⟨rfl, rfl, ⟨rfl, rfl⟩, fun h => Nat.noConfusion h.2, rfl⟩,
    ⟨(), rfl, rfl, rfl, by decide⟩, fun ⟨_, _, wrong, _⟩ => TwoPerson.noConfusion wrong⟩

/-- An intercessor's request can be answered. The other matching request
    stays unanswered. Removing just the response link makes the very same
    later benefit coincidental, and neither request is then answered. -/
theorem matching_benefit_requires_the_particular_petition :
    let H := petitionTrial .flourishingDuplicate .injuredWoman true 1 (some true)
    let coincidence := { H with inResponseTo := fun _ _ => False }
    H.request true = H.request false ∧ (H.request true).requester ≠ (H.request true).beneficiary ∧
    H.answered true ∧ ¬ H.answered false ∧ coincidence.delivery = H.delivery ∧
    (∀ i, ¬ coincidence.answered i) := by
  refine ⟨rfl, by decide, ⟨(), rfl, rfl, rfl, by decide⟩, ?_, rfl, ?_⟩
  · exact fun ⟨_, link, _⟩ => Bool.noConfusion (Option.some.inj link)
  · exact fun _ ⟨_, link, _⟩ => link

end DDF.Metaphysics
