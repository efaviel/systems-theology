import DDF.Reality.LayeredCategories
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# Reconstruction across explanatory layers

A reconstruction of an upper category consists of a functor back from the substrate
and a natural isomorphism from the upper round trip to the identity. Two obstructions
are a pair of identified parallel arrows and a pair of identified isomorphism classes.
For a right adjoint, restriction along the counit detects precisely its kernel on arrows.

For systems with standing and directed obligations, deleting the obligations is right
adjoint to free enrichment with an empty obligation relation. A second adjunction on
finite categories models an independent response coordinate. The two examples exhibit
different failures of reconstruction.
-/

namespace DDF.Interop.CategoryTheoreticWorldviewFunctors

open CategoryTheory DDF.Reality.LayeredCategories

universe u v

section Reconstruction

variable {Upper Lower Target : Type*} [Category Upper] [Category Lower] [Category Target]

/-- Agreement on two distinct parallel arrows is preserved under every subsequent functor. -/
theorem collision_prevents_faithful_composite (U : Upper ⥤ Lower) {X Y : Upper}
    {f g : X ⟶ Y} (distinct : f ≠ g) (forgotten : U.map f = U.map g) (R : Lower ⥤ Target) :
    ¬ (U ⋙ R).Faithful := by
  intro faithful
  exact distinct (faithful.map_injective (congrArg (fun k => R.map k) forgotten))

/-- A single collapsed pair rules out every reconstruction, including one by a faithful decoder. -/
theorem nonReduction_of_arrow_collision (U : Upper ⥤ Lower) {X Y : Upper} {f g : X ⟶ Y}
    (distinct : f ≠ g) (forgotten : U.map f = U.map g) (R : Lower ⥤ Upper) :
    ¬ Nonempty (U ⋙ R ≅ 𝟭 Upper) := by
  rintro ⟨e⟩
  exact collision_prevents_faithful_composite U distinct forgotten R
    (Functor.Faithful.of_iso e.symm)

/-- Objectwise recovery already fails at one of the two ends of an isomorphism collision.
The lower objects may be related by a change of coordinates. -/
theorem nonReduction_of_object_collision (U : Upper ⥤ Lower) (h : IsoCollision U)
    (R : Lower ⥤ Upper) : ¬ (∀ X, Nonempty (R.obj (U.obj X) ≅ X)) := by
  obtain ⟨X, Y, ⟨i⟩, separated⟩ := h
  intro recover
  obtain ⟨x⟩ := recover X
  obtain ⟨y⟩ := recover Y
  exact separated ⟨x.symm ≪≫ R.mapIso i ≪≫ y⟩

/-- The hom-set equivalence transposes these restrictions to the two projected arrows. -/
theorem counit_restriction_eq_iff {F : Lower ⥤ Upper} {U : Upper ⥤ Lower} (a : F ⊣ U)
    {X Y : Upper} (f g : X ⟶ Y) :
    a.counit.app X ≫ f = a.counit.app X ≫ g ↔ U.map f = U.map g := by
  have transpose (k : X ⟶ Y) :
      a.homEquiv (U.obj X) Y (a.counit.app X ≫ k) = U.map k := by
    rw [a.homEquiv_naturality_right]
    change a.homEquiv (U.obj X) X (a.counit.app X) ≫ U.map k = U.map k
    rw [← a.homEquiv_symm_id X, Equiv.apply_symm_apply, Category.id_comp]
  rw [← (a.homEquiv (U.obj X) Y).injective.eq_iff, transpose, transpose]

/-- Epimorphicity is local: it tests exactly the outgoing hom-sets at this object. -/
theorem counit_epi_iff_injective_from {F : Lower ⥤ Upper} {U : Upper ⥤ Lower} (a : F ⊣ U)
    (X : Upper) :
    Epi (a.counit.app X) ↔ ∀ Y, Function.Injective (U.map : (X ⟶ Y) → _) := by
  constructor
  · intro epi Y f g h
    exact epi.left_cancellation f g ((counit_restriction_eq_iff a f g).mpr h)
  · intro injective
    exact ⟨fun f g h => injective _ ((counit_restriction_eq_iff a f g).mp h)⟩

end Reconstruction

namespace Standing

/-- Systems with bearers and standing, before any directed obligations are specified. -/
def uncommitted : ObjectProperty PersonalMoralBearer.{u} :=
  fun A => ∀ s t, ¬ A.detail.owes s t

abbrev Organized := uncommitted.{u}.FullSubcategory

/-- Regard an organized system as a normative agent with no undertakings. -/
abbrev free : Organized.{u} ⥤ PersonalMoralBearer := uncommitted.ι

/-- Retain standing, bearer identity, experience, metabolism and dynamics. -/
def clear (A : PersonalMoralBearer.{u}) : Organized.{u} where
  obj := ⟨A.base, { A.detail with
    owes := fun _ _ => False
    parties := fun h => h.elim
    owes_congr := fun _ _ => Iff.rfl }⟩
  property := fun _ _ h => h

/-- Erasure keeps the same state map on each arrow. -/
def forget : PersonalMoralBearer.{u} ⥤ Organized.{u} where
  obj := clear
  map f := ObjectProperty.homMk
    ⟨f.val, f.property.identity_rel, f.property.standing, fun h => h.elim⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forget.{u}.Faithful where
  map_injective h := Subtype.ext (congrArg (fun k => k.hom.val) h)

/-- Physical realization through the organized layer retains the intrinsic dynamics. -/
abbrev substrate : Organized.{u} ⥤ PhysicalProcess := free ⋙ personToPhysics

/-- Both routes give the same physical process and the same transported state map. -/
def substrateComparison : forget.{u} ⋙ substrate ≅ personToPhysics := Iso.refl _

/-- A map out of an uncommitted system satisfies fidelity because it has no obligations. -/
def unit : 𝟭 Organized.{u} ⟶ free ⋙ forget where
  app A := ObjectProperty.homMk ⟨𝟙 A.obj.base, fun h => h, fun h => h,
    fun {s t} h => (A.property s t h).elim⟩
  naturality _ _ f := ObjectProperty.hom_ext _ (Subtype.ext (by
    change f.hom.val ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.val
    simp))

/-- This identity on stages points from the empty relation into the actual obligations. -/
def counit : forget.{u} ⋙ free ⟶ 𝟭 PersonalMoralBearer where
  app A := ⟨𝟙 A.base, fun h => h, fun h => h, fun h => h.elim⟩
  naturality _ _ f := Subtype.ext (by
    change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val
    simp)

/-- Free enrichment with no obligations is left adjoint to erasing obligations. -/
def adjunction : free.{u} ⊣ forget where
  unit := unit
  counit := counit
  left_triangle_components A := Subtype.ext (Category.id_comp (𝟙 A.obj.base))
  right_triangle_components A := ObjectProperty.hom_ext _ (Subtype.ext (Category.id_comp (𝟙 A.base)))

/-- Even a one-sided map back to the empty relation requires all actual obligations to vanish. -/
theorem counit_iso_iff (A : PersonalMoralBearer.{u}) :
    IsIso (counit.app A) ↔ uncommitted A := by
  constructor
  · intro iso s t owes
    exact (inv (counit.app A)).property.fidelity owes
  · intro empty
    let back : A ⟶ free.obj (forget.obj A) :=
      ⟨𝟙 A.base, fun h => h, fun h => h, fun {s t} h => (empty s t h).elim⟩
    exact ⟨⟨back, Subtype.ext (Category.id_comp _), Subtype.ext (Category.id_comp _)⟩⟩

open DDF.Reality.LayeredCategories.RepairState

/-- The same organized system supports reciprocal and one-way undertakings. -/
theorem commitment_separation :
    FiberSeparation forget reciprocalCommunity.{u} unilateralCommunity :=
  ⟨rfl, reciprocal_unilateral_no_map⟩

/-- The erasure is faithful and fails to be full. The identity downstairs cannot lift
from the reciprocal community to the unilateral community. -/
theorem forget_not_full : ¬ forget.{u}.Full := commitment_separation.not_full

/-- Even objectwise, no assignment by a functor on physical processes recovers every agent. -/
theorem no_physical_reconstruction (R : PhysicalProcess.{u} ⥤ PersonalMoralBearer.{u}) :
    ¬ ∀ A, Nonempty (R.obj (personToPhysics.obj A) ≅ A) :=
  nonReduction_of_object_collision personToPhysics
    (personal_fiber_separation.postcompose experienceToPhysics).isoCollision R

/-- An epimorphic counit can still omit obligations, even on a realized interpersonal network. -/
theorem reciprocal_counit_epi_noninvertible :
    Epi (counit.app reciprocalCommunity.{u}) ∧ ¬ IsIso (counit.app reciprocalCommunity.{u}) := by
  refine ⟨(counit_epi_iff_injective_from adjunction _).mpr (fun _ => forget.map_injective), ?_⟩
  obtain ⟨s, t, owes, _⟩ := witnessed_communities.{u}.1
  exact fun iso => (counit_iso_iff _).mp iso s t owes

end Standing

namespace Response

/-- An idle register records only its baseline. A binary register also records a response. -/
inductive Register
  | idle
  | binary
  deriving DecidableEq

open Register

instance : Fintype Register where
  elems := {idle, binary}
  complete := by
    intro r
    cases r <;> decide

def State : Register → Type
  | idle => Unit
  | binary => Bool

def baseline : (X : Register) → State X
  | idle => ()
  | binary => false

instance : SmallCategory Register where
  Hom X Y := {f : State X → State Y // f (baseline X) = baseline Y}
  id _ := ⟨id, rfl⟩
  comp f g := ⟨g.val ∘ f.val, by rw [Function.comp_apply, f.property, g.property]⟩

private instance stateFintype (X : Register) : Fintype (State X) := by
  cases X <;> unfold State <;> infer_instance

private instance stateDecidableEq (X : Register) : DecidableEq (State X) := by
  cases X <;> unfold State <;> infer_instance

instance : FinCategory Register where
  fintypeHom X Y := inferInstanceAs (Fintype {f : State X → State Y // f (baseline X) = baseline Y})

/-- Discard a response and return the baseline of the target register. -/
def reset (X Y : Register) : X ⟶ Y := ⟨fun _ => baseline Y, rfl⟩

/-- The identity and reset are separated by testing one nonbaseline input. -/
theorem binary_id_ne_reset : 𝟙 binary ≠ reset binary binary := by
  intro h
  exact Bool.false_ne_true (congrArg (fun k : binary ⟶ binary => k.val true) h).symm

/-- From the idle register, every baseline-preserving operation is forced. -/
instance (Y : Register) : Subsingleton (idle ⟶ Y) where
  allEq f g := Subtype.ext (funext (fun () => f.property.trans g.property.symm))

/-- There are exactly two operations only when both registers are binary. -/
theorem register_hom_card (X Y : Register) :
    Fintype.card (X ⟶ Y) = if X = binary ∧ Y = binary then 2 else 1 := by
  cases X <;> cases Y <;> decide

section OneCoordinate

variable (B : Type u) [Category.{v} B]

/-- Enrichment introduces an idle coordinate. Projection forgets its entire response map. -/
abbrev enrich : B ⥤ B × Register := CategoryTheory.Prod.sectL B idle

abbrev project : B × Register ⥤ B := CategoryTheory.Prod.fst B Register

/-- Every lower arrow lifts between free enrichments in a unique way. -/
def enrichFullyFaithful : (enrich B).FullyFaithful where
  preimage f := f.1
  map_preimage _ := CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim (α := idle ⟶ idle) _ _)

instance : (enrich B).Full := (enrichFullyFaithful B).full
instance : (enrich B).Faithful := (enrichFullyFaithful B).faithful

/-- An arbitrary lower arrow lifts between arbitrary enrichments by resetting the extra register. -/
instance : (project B).Full where
  map_surjective {X Y} f := ⟨(f, reset X.2 Y.2), rfl⟩

/-- Projection after free enrichment preserves both objects and arrows definitionally. -/
def sectionIso : enrich B ⋙ project B ≅ 𝟭 B := Iso.refl _

def unit : 𝟭 B ⟶ enrich B ⋙ project B := (sectionIso B).inv

/-- The counit includes the baseline in the actual extra register over the identity of the base. -/
def counit : project B ⋙ enrich B ⟶ 𝟭 (B × Register) where
  app X := (𝟙 X.1, reset idle X.2)
  naturality _ Y f := CategoryTheory.Prod.hom_ext
    ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (Subsingleton.elim (α := idle ⟶ Y.2) _ _)

/-- Both triangle identities hold componentwise, including the retained base arrow. -/
def adjunction : enrich B ⊣ project B where
  unit := unit B
  counit := counit B
  left_triangle_components X := CategoryTheory.Prod.hom_ext
    (Category.id_comp (𝟙 X)) (Subsingleton.elim (α := idle ⟶ idle) _ _)
  right_triangle_components X := Category.id_comp (𝟙 X.1)

/-- There is a natural retraction of the baseline inclusion because the idle state is unique. -/
def discard : 𝟭 (B × Register) ⟶ project B ⋙ enrich B where
  app X := (𝟙 X.1, reset X.2 idle)
  naturality _ _ f := CategoryTheory.Prod.hom_ext
    ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (Subtype.ext (funext (fun _ => Subsingleton.elim (α := Unit) _ _)))

/-- The two orders of composition recover the free system and reset the extra coordinate
of the actual system. In both cases the base component is exactly the identity. -/
theorem counit_discard_composites (X : B × Register) :
    (counit B).app X ≫ (discard B).app X = 𝟙 ((enrich B).obj X.1) ∧
    (discard B).app X ≫ (counit B).app X = (𝟙 X.1, reset X.2 X.2) :=
  ⟨CategoryTheory.Prod.hom_ext (Category.id_comp _) (Subsingleton.elim (α := idle ⟶ idle) _ _),
   CategoryTheory.Prod.hom_ext (Category.id_comp _) (Subtype.ext rfl)⟩

variable {B}

/-- Over a specified base arrow the entire fiber is the set of response operations. -/
def liftsEquiv {X Y : B × Register} (f : X.1 ⟶ Y.1) :
    {k : X ⟶ Y // (project B).map k = f} ≃ (X.2 ⟶ Y.2) where
  toFun k := k.val.2
  invFun r := ⟨(f, r), rfl⟩
  left_inv k := Subtype.ext (CategoryTheory.Prod.hom_ext k.property.symm rfl)
  right_inv _ := rfl

/-- Counting the fiber needs no finiteness assumption on the base category. -/
theorem lifts_card {X Y : B × Register} (f : X.1 ⟶ Y.1) :
    Nat.card {k : X ⟶ Y // (project B).map k = f} =
      if X.2 = binary ∧ Y.2 = binary then 2 else 1 := by
  rw [Nat.card_congr (liftsEquiv f), Nat.card_eq_fintype_card, register_hom_card]

/-- At any binary coordinate the identity and reset have the same projected action. -/
theorem binary_collision (b : B) :
    ∃ f g : (b, binary) ⟶ (b, binary), f ≠ g ∧ (project B).map f = (project B).map g := by
  refine ⟨𝟙 _, (𝟙 b, reset binary binary), ?_, rfl⟩
  exact fun h => binary_id_ne_reset (congrArg Prod.snd h)

/-- The counit is epic exactly where there is no nonbaseline response to test. -/
theorem counit_epi_iff (X : B × Register) : Epi ((counit B).app X) ↔ X.2 = idle := by
  rcases X with ⟨b, r⟩
  cases r with
  | idle =>
    refine ⟨fun _ => rfl, fun _ => (counit_epi_iff_injective_from (adjunction B) _).mpr ?_⟩
    exact fun _ _ _ h => CategoryTheory.Prod.hom_ext h (Subsingleton.elim _ _)
  | binary =>
    obtain ⟨f, g, distinct, same⟩ := binary_collision b
    exact ⟨fun epi => (distinct (((counit_epi_iff_injective_from (adjunction B) _).mp epi _)
      same)).elim, fun h => Register.noConfusion h⟩

/-- In the idle case the counit is the identity. In the binary case it even fails to be epic. -/
theorem counit_iso_iff (X : B × Register) : IsIso ((counit B).app X) ↔ X.2 = idle := by
  refine ⟨fun _ => (counit_epi_iff X).mp inferInstance, ?_⟩
  rintro h
  rcases X with ⟨b, r⟩
  change r = idle at h
  subst r
  have e : (counit B).app (b, idle) = 𝟙 (b, idle) :=
    CategoryTheory.Prod.hom_ext rfl (Subsingleton.elim (α := idle ⟶ idle) _ _)
  rw [e]
  exact inferInstanceAs (IsIso (𝟙 (b, idle)))

end OneCoordinate

/-- Independent registers for substrate state, organized response and normative response. -/
abbrev Substrate := Register
abbrev Organized := Substrate × Register
abbrev Agency := Organized × Register

@[instance_reducible] private def productFinite (B : Type) [SmallCategory B] [FinCategory B] :
    FinCategory (B × Register) where
  fintypeHom X Y := inferInstanceAs (Fintype ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

instance : FinCategory Organized := productFinite Substrate
instance : FinCategory Agency := productFinite Organized

/-- Two successive free enrichments are left adjoint to forgetting both extra coordinates. -/
def towerAdjunction :
    enrich Substrate ⋙ enrich Organized ⊣ project Organized ⋙ project Substrate :=
  (adjunction Substrate).comp (adjunction Organized)

/-- Over each substrate map, choosing a lift amounts to choosing the two upper operations
independently. The same calculation applies between different source and target profiles. -/
def towerLiftsEquiv {X Y : Agency} (f : X.1.1 ⟶ Y.1.1) :
    {k : X ⟶ Y // (project Organized ⋙ project Substrate).map k = f} ≃
      ((X.1.2 ⟶ Y.1.2) × (X.2 ⟶ Y.2)) where
  toFun k := (k.val.1.2, k.val.2)
  invFun p := ⟨((f, p.1), p.2), rfl⟩
  left_inv k := Subtype.ext (CategoryTheory.Prod.hom_ext
    (CategoryTheory.Prod.hom_ext k.property.symm rfl) rfl)
  right_inv _ := rfl

/-- Each forgotten coordinate doubles the fiber exactly when both endpoints support a response. -/
theorem tower_lifts_card {X Y : Agency} (f : X.1.1 ⟶ Y.1.1) :
    Nat.card {k : X ⟶ Y // (project Organized ⋙ project Substrate).map k = f} =
      (if X.1.2 = binary ∧ Y.1.2 = binary then 2 else 1) *
      (if X.2 = binary ∧ Y.2 = binary then 2 else 1) := by
  rw [Nat.card_congr (towerLiftsEquiv f), Nat.card_eq_fintype_card, Fintype.card_prod,
    register_hom_card, register_hom_card]

/-- On a fully responsive agent the two upper coordinates can independently preserve
or reset their response, even over the identity on the substrate. -/
theorem tower_identity_lifts_card :
    let X : Agency := ((binary, binary), binary)
    Nat.card {k : X ⟶ X // (project Organized ⋙ project Substrate).map k = 𝟙 binary} = 4 := by
  dsimp only
  rw [tower_lifts_card]
  decide

/-- Any proposed reconstruction fails on the finite agency category, including the fully
faithful free enrichment supplied by the adjunction. -/
theorem no_tower_reconstruction (R : Substrate ⥤ Agency) :
    ¬ Nonempty ((project Organized ⋙ project Substrate) ⋙ R ≅ 𝟭 Agency) := by
  obtain ⟨f, g, distinct, same⟩ := binary_collision ((binary, binary) : Organized)
  exact nonReduction_of_arrow_collision _ distinct
    (congrArg (fun k => (project Substrate).map k) same) R

end Response

end DDF.Interop.CategoryTheoreticWorldviewFunctors
