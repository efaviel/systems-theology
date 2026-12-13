import DDF.Interop.CategoryTheoreticWorldviewFunctors
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Indexed state families and the cost of projection

A context names the sites at which an explanatory layer specifies states. A map
of contexts can omit sites and can name the same site more than once. These two
effects have different signatures on global models, arrows, and the counit of
free enrichment. All index types and state spaces may be empty.
-/

namespace DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Classical

universe u v w

set_option linter.checkUnivs false in
/-- Strict indexed presentation over an arbitrary category of strata. -/
abbrev StratifiedRealityFibration (Base : Type*) [Category* Base] :=
  Baseᵒᵖ ⥤ Cat.{v,w}

namespace StratifiedRealityFibration

variable {Base : Type*} [Category* Base] (F : StratifiedRealityFibration.{v,w} Base)

/-- The category of theories at a stratum. -/
abbrev Fiber (s : Base) := F.obj (op s)

/-- Restrict theories and theory morphisms along a change of stratum. -/
abbrev reidx {s t : Base} (p : s ⟶ t) := (F.map p.op).toFunctor

theorem reidx_id (s : Base) : F.reidx (𝟙 s) = 𝟭 (F.Fiber s) :=
  congrArg Cat.Hom.toFunctor (F.map_id (op s))

theorem reidx_comp {r s t : Base} (p : r ⟶ s) (q : s ⟶ t) :
    F.reidx (p ≫ q) = F.reidx q ⋙ F.reidx p :=
  congrArg Cat.Hom.toFunctor (F.map_comp q.op p.op)

/-- The total category has cartesian lifts over every incoming base arrow. -/
abbrev totalProjection := Pseudofunctor.CoGrothendieck.forget F.toPseudofunctor'

theorem total_isFibered : F.totalProjection.IsFibered := inferInstance

/-- A collision survives every proposed decoder, even up to natural isomorphism. -/
theorem collision_obstructs_recovery {s t : Base} (p : s ⟶ t) {X Y : F.Fiber t}
    {f g : X ⟶ Y} (hne : f ≠ g) (h : (F.reidx p).map f = (F.reidx p).map g)
    (R : F.Fiber s ⥤ F.Fiber t) : ¬ Nonempty (F.reidx p ⋙ R ≅ 𝟭 _) :=
  DDF.Interop.CategoryTheoreticWorldviewFunctors.nonReduction_of_arrow_collision _ hne h R

end StratifiedRealityFibration

/-- A theory assigns a state space to each site of its context. -/
abbrev Profile (J : Type u) := J → Type u

variable {I J K : Type u}

/-- Restriction reads the state and its transition map at each named site. -/
abbrev restrict (p : I → J) : Profile J ⥤ Profile I :=
  CategoryTheory.Pi.comap (fun _ => Type u) p

/-- One indexed category for all observation maps, including repeated names. -/
def stateFibration : StratifiedRealityFibration.{u,u+1} (Type u) where
  obj J := Cat.of (Profile J.unop)
  map f := (restrict f.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluating the indexed category at a context map gives the restriction used below. -/
theorem stateFibration_reidx (p : I → J) :
    stateFibration.reidx (TypeCat.ofHom p) = restrict p := rfl

/-- A reading at a site carries the name used to obtain it. -/
abbrev Site (p : I → J) (j : J) := {i : I // p i = j}

/-- Hidden sites are precisely those with no observation name. -/
abbrev Hidden (p : I → J) := {j : J // ¬ Nonempty (Site p j)}

section Descent

variable (p : I → J) (X : Profile J)

/-- A global state assigns a state to every site. -/
abbrev Sections {L : Type u} (Y : Profile L) := ∀ j, Y j

/-- The map on sections induced by reindexing. -/
abbrev observe : Sections X ⟶ Sections ((restrict p).obj X) :=
  TypeCat.ofHom fun s i => s (p i)

variable (x : Sections ((restrict p).obj X))

/-- Global states realizing prescribed readings, with no agreement assumed. -/
abbrev Extensions := {s : Sections X // observe p X s = x}

def reading {j : J} (a : Site p j) : X j := a.property ▸ x a.val

/-- The kernel-pair matching condition includes all repeated names of a site. -/
def Matching : Prop := ∀ j (a b : Site p j), reading p X x a = reading p X x b

private theorem reading_of_extension (s : Extensions p X x) {j : J} (a : Site p j) :
    reading p X x a = s.val j := by
  rcases a with ⟨i, rfl⟩
  exact (congrFun s.property i).symm

theorem matching_of_extension (s : Extensions p X x) : Matching p X x :=
  fun _ a b => (reading_of_extension p X x s a).trans (reading_of_extension p X x s b).symm

/-- Extend by the common reading on the image and by prescribed states off it. -/
noncomputable def glue (h : Matching p X x) (hidden : ∀ j : Hidden p, X j.val) :
    Extensions p X x := by
  classical
  let s (j : J) : X j := if seen : Nonempty (Site p j) then
    reading p X x seen.some else hidden ⟨j, seen⟩
  refine ⟨s, funext fun i => ?_⟩
  change s (p i) = x i
  have seen : Nonempty (Site p (p i)) := ⟨⟨i, rfl⟩⟩
  dsimp only [s]
  rw [dite_eq_left seen]
  exact h (p i) seen.some ⟨i, rfl⟩

/-- All residual freedom is indexed by the omitted sites. The inverse explicitly
glues the hidden choices to the observations. -/
noncomputable def extensionsEquiv (h : Matching p X x) :
    Extensions p X x ≃ (∀ j : Hidden p, X j.val) where
  toFun s j := s.val j.val
  invFun := glue p X x h
  left_inv s := by
    classical
    apply Subtype.ext
    funext j
    by_cases seen : Nonempty (Site p j)
    · simpa only [glue, dite_eq_left seen] using reading_of_extension p X x s seen.some
    · simp only [glue, dite_eq_right seen]
  right_inv hidden := by
    classical
    funext j
    simp only [glue, dite_eq_right j.property]

/-- This criterion also detects an empty hidden state space. -/
theorem exists_extension_iff : Nonempty (Extensions p X x) ↔
    Matching p X x ∧ ∀ j : Hidden p, Nonempty (X j.val) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨matching_of_extension p X x s, fun j => ⟨s.val j.val⟩⟩
  · rintro ⟨h, hidden⟩
    exact ⟨glue p X x h (fun j => (hidden j).some)⟩

/-- The compatibility diagram intersects global restrictions with the specified datum. -/
abbrev datum : PUnit.{u+1} ⟶ Sections ((restrict p).obj X) := TypeCat.ofHom fun _ => x

/-- For every presentation of the pullback, its points are the actual models.
The map is induced by the universal property and preserves the global state. -/
noncomputable def modelsOfLimit {c : PullbackCone (observe p X) (datum p X x)} (hc : IsLimit c) :
    c.pt ≃ Extensions p X x :=
  (PullbackCone.IsLimit.equivPullbackObj hc).trans
    { toFun := fun z => ⟨z.val.1, z.property⟩
      invFun := fun s => ⟨(s.val, PUnit.unit), s.property⟩
      left_inv := fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun _ => rfl }

/-- Joint consistency is equivalent to a global element of any limiting cone,
including when the context, set of names, or a state space is empty. -/
theorem global_section_iff {c : PullbackCone (observe p X) (datum p X x)} (hc : IsLimit c) :
    Nonempty (PUnit.{u+1} ⟶ c.pt) ↔
      Matching p X x ∧ ∀ j : Hidden p, Nonempty (X j.val) := by
  rw [← exists_extension_iff]
  constructor
  · rintro ⟨s⟩
    exact ⟨modelsOfLimit p X x hc (s PUnit.unit)⟩
  · rintro ⟨s⟩
    exact ⟨TypeCat.ofHom fun _ => (modelsOfLimit p X x hc).symm s⟩

/-- Exact finite ambiguity, including incompatible input and zero factors.
The identity also holds with the convention that `Nat.card` of an infinite type is zero. -/
theorem extension_count [Fintype (Hidden p)] :
    Nat.card (Extensions p X x) =
      if Matching p X x then ∏ j : Hidden p, Nat.card (X j.val) else 0 := by
  classical
  split_ifs with h
  · exact (Nat.card_congr (extensionsEquiv p X x h)).trans Nat.card_pi
  · have : IsEmpty (Extensions p X x) := ⟨fun s => h (matching_of_extension p X x s)⟩
    simp

end Descent

section JointModels

variable {L : Type u} (names : L → Type u) (site : ∀ s, names s → J)
    (X : Profile J) (localState : Profile L)
    (report : ∀ s, localState s → ∀ i, X (site s i))

/-- Local theories may impose arbitrary constraints among their own readings.
The disjoint union remembers which stratum supplied each observation name. -/
abbrev jointSites : (Σ s, names s) → J := fun a => site a.1 a.2

abbrev jointReport : Sections localState ⟶ Sections ((restrict (jointSites names site)).obj X) :=
  TypeCat.ofHom fun d a => report a.1 (d a.1) a.2

local notation "ρ" => jointSites names site
local notation "readings" => jointReport names site X localState report

/-- A joint model chooses one local theory per stratum and a global state
realizing all of them. In any limiting cone these choices factor exactly into
a matching tuple of local theories and an independent choice at each hidden site. -/
noncomputable def jointLimitEquiv {c : PullbackCone (observe ρ X) readings} (hc : IsLimit c) :
    c.pt ≃ {d : Sections localState // Matching ρ X (readings d)} × (∀ j : Hidden ρ, X j.val) :=
  (PullbackCone.IsLimit.equivPullbackObj hc).trans
    { toFun := fun z =>
        let s : Extensions ρ X (readings z.val.2) := ⟨z.val.1, z.property⟩
        (⟨z.val.2, matching_of_extension ρ X _ s⟩, fun j => s.val j.val)
      invFun := fun z =>
        let s := (extensionsEquiv ρ X _ z.1.property).symm z.2
        ⟨(s.val, z.1.val), s.property⟩
      left_inv := fun z => by
        let s : Extensions ρ X (readings z.val.2) := ⟨z.val.1, z.property⟩
        let h := matching_of_extension ρ X _ s
        exact Subtype.ext (Prod.ext
          (congrArg Subtype.val ((extensionsEquiv ρ X _ h).symm_apply_apply s)) rfl)
      right_inv := fun ⟨⟨d, h⟩, k⟩ =>
        Prod.ext (Subtype.ext rfl) ((extensionsEquiv ρ X (readings d) h).apply_symm_apply k) }

/-- The multi-stratum test separates disagreement of local theories from the
absence of possible states at unobserved sites. -/
theorem joint_consistency_iff {c : PullbackCone (observe ρ X) readings} (hc : IsLimit c) :
    Nonempty (PUnit.{u+1} ⟶ c.pt) ↔ (∃ d, Matching ρ X (readings d)) ∧
      ∀ j : Hidden ρ, Nonempty (X j.val) := by
  let e := jointLimitEquiv names site X localState report hc
  constructor
  · rintro ⟨point⟩
    let z := e (point PUnit.unit)
    exact ⟨⟨z.1.val, z.1.property⟩, fun j => ⟨z.2 j⟩⟩
  · rintro ⟨⟨d, h⟩, hidden⟩
    exact ⟨TypeCat.ofHom fun _ => e.symm (⟨d, h⟩, fun j => (hidden j).some)⟩

/-- Each matching tuple contributes the same number of global completions.
With finite choices the formula counts the joint models, including the empty case. -/
theorem joint_model_count [Fintype (Hidden ρ)]
    {c : PullbackCone (observe ρ X) readings} (hc : IsLimit c) :
    Nat.card c.pt = Nat.card {d : Sections localState // Matching ρ X (readings d)} *
      ∏ j : Hidden ρ, Nat.card (X j.val) := by
  rw [Nat.card_congr (jointLimitEquiv names site X localState report hc), Nat.card_prod, Nat.card_pi]

end JointModels

section Reconstruction

variable (p : I → J)

/-- Prescribing a local transition is another descent problem, now for the
profile of hom-sets. Hidden transition maps are independent choices. -/
noncomputable def transitionLiftsEquiv {X Y : Profile J}
    (k : (restrict p).obj X ⟶ (restrict p).obj Y)
    (h : Matching p (fun j => X j ⟶ Y j) k) :
    {f : X ⟶ Y // (restrict p).map f = k} ≃ (∀ j : Hidden p, X j.val ⟶ Y j.val) :=
  extensionsEquiv p (fun j => X j ⟶ Y j) k h

/-- A missed site supports a two-valued experiment invisible after restriction. -/
theorem missed_site_collision (j : Hidden p) :
    let B : Profile J := fun _ => ULift.{u} Bool
    ∃ f g : B ⟶ B, f ≠ g ∧ (restrict p).map f = (restrict p).map g := by
  classical
  let B : Profile J := fun _ => ULift.{u} Bool
  let f : B ⟶ B := fun _ => TypeCat.ofHom fun _ => ⟨false⟩
  let g : B ⟶ B := fun t => TypeCat.ofHom fun _ => ⟨decide (t = j.val)⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro e
    have test := congrArg (fun k : B ⟶ B => ((k j.val) ⟨false⟩).down) e
    simp [f, g] at test
  · funext i
    have absent : p i ≠ j.val := fun e => j.property ⟨⟨i, e⟩⟩
    change TypeCat.ofHom (fun _ : B (p i) => (⟨false⟩ : ULift Bool)) = _
    simp [g, absent, CategoryTheory.Pi.comap]

theorem restrict_faithful_iff : (restrict p).Faithful ↔ Function.Surjective p := by
  constructor
  · intro hf j
    by_contra missed
    obtain ⟨f, g, ne, eq⟩ := missed_site_collision p ⟨j, fun ⟨a⟩ => missed ⟨a.val, a.property⟩⟩
    exact ne (hf.map_injective eq)
  · intro surj
    refine ⟨fun {X Y} {f g} e => funext fun j => ?_⟩
    obtain ⟨i, rfl⟩ := surj j
    exact congrFun e i

/-- Choosing one name per site decodes all global objects and maps. -/
def recoveryIso (q : J → I) (hq : Function.RightInverse q p) :
    restrict p ⋙ restrict q ≅ 𝟭 (Profile J) := by
  have comp : restrict p ⋙ restrict q = restrict (p ∘ q) := rfl
  have identity : p ∘ q = id := funext hq
  exact eqToIso (comp.trans ((congrArg restrict identity).trans (by rfl)))

/-- Arbitrary functorial recovery needs coverage, even when some sites have
several names. The decoder is allowed to choose a representative. -/
theorem decoder_iff :
    (∃ R : Profile I ⥤ Profile J, Nonempty (restrict p ⋙ R ≅ 𝟭 _)) ↔
      Function.Surjective p := by
  constructor
  · rintro ⟨_, ⟨e⟩⟩
    exact (restrict_faithful_iff p).mp e.faithful_of_comp
  · intro h
    exact ⟨_, ⟨recoveryIso p (Function.surjInv h) (Function.rightInverse_surjInv h)⟩⟩

/-- Two tests for fullness use maps from singleton states. Naming each site by
one of its preimages tests coverage. Naming each reading by itself tests aliasing. -/
theorem restrict_full_iff : (restrict p).Full ↔ Function.Bijective p := by
  constructor
  · intro full
    let one : Profile J := fun _ => PUnit
    let names : Profile J := fun _ => I
    let label : (restrict p).obj one ⟶ (restrict p).obj names :=
      fun i => TypeCat.ofHom fun _ => i
    obtain ⟨f, hf⟩ := full.map_surjective label
    have recovers (i : I) : (f (p i)) PUnit.unit = i :=
      congrArg (fun k : (restrict p).obj one ⟶ (restrict p).obj names => (k i) PUnit.unit) hf
    let witness : (restrict p).obj one ⟶ (restrict p).obj (Site p) :=
      fun i => TypeCat.ofHom fun _ => ⟨i, rfl⟩
    obtain ⟨g, _⟩ := full.map_surjective witness
    exact ⟨Function.LeftInverse.injective (g := fun j => (f j) PUnit.unit) recovers,
      fun j => let a := (g j) PUnit.unit; ⟨a.val, a.property⟩⟩
  · intro h
    let q := Function.surjInv h.2
    have : (restrict q).Faithful :=
      (restrict_faithful_iff q).mpr (Function.leftInverse_surjInv h).surjective
    exact Functor.Full.of_comp_faithful_iso (recoveryIso p q (Function.rightInverse_surjInv h.2))

/-- Requiring the decoder to be faithful upgrades coverage to bijectivity. -/
theorem faithful_decoder_iff :
    (∃ R : Profile I ⥤ Profile J, R.Faithful ∧ Nonempty (restrict p ⋙ R ≅ 𝟭 _)) ↔
      Function.Bijective p := by
  constructor
  · rintro ⟨R, faithful, ⟨e⟩⟩
    exact (restrict_full_iff p).mp (Functor.Full.of_comp_faithful_iso e)
  · intro h
    let q := Function.surjInv h.2
    exact ⟨restrict q, (restrict_faithful_iff q).mpr (Function.leftInverse_surjInv h).surjective,
      ⟨recoveryIso p q (Function.rightInverse_surjInv h.2)⟩⟩

theorem fully_faithful_decoder_iff :
    (∃ R : Profile I ⥤ Profile J, R.Full ∧ R.Faithful ∧ Nonempty (restrict p ⋙ R ≅ 𝟭 _)) ↔
      Function.Bijective p := by
  constructor
  · rintro ⟨R, _, faithful, recovery⟩
    exact (faithful_decoder_iff p).mp ⟨R, faithful, recovery⟩
  · intro h
    let q := Function.surjInv h.2
    have bij : Function.Bijective q :=
      ⟨Function.injective_surjInv h.2, (Function.leftInverse_surjInv h).surjective⟩
    exact ⟨restrict q, (restrict_full_iff q).mpr bij, (restrict_faithful_iff q).mpr bij.2,
      ⟨recoveryIso p q (Function.rightInverse_surjInv h.2)⟩⟩

end Reconstruction

section Enrichment

variable (p : I → J)

/-- Free enrichment puts one tagged copy of a substrate state at each of its
declared sites. At an unrepresented site the free state space is empty. -/
def liftProfile : Profile I ⥤ Profile J where
  obj X j := Σ a : Site p j, X a.val
  map f _ := TypeCat.ofHom fun z => ⟨z.1, (f z.1.val) z.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A physical state supplies its own name on passage to the free profile. -/
def liftUnit : 𝟭 (Profile I) ⟶ liftProfile p ⋙ restrict p where
  app _ i := TypeCat.ofHom fun x => ⟨⟨i, rfl⟩, x⟩
  naturality _ _ _ := rfl

/-- At an actual enriched state the counit forgets the name that presented it. -/
def liftCounit : restrict p ⋙ liftProfile p ⟶ 𝟭 (Profile J) where
  app _ _ := TypeCat.ofHom fun z => z.1.property ▸ z.2
  naturality X Y f := by
    funext j
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨i, rfl⟩, x⟩
    rfl

/-- Dependent sum along the observation map is left adjoint to projection. -/
def emergenceProjection : liftProfile p ⊣ restrict p where
  unit := liftUnit p
  counit := liftCounit p
  left_triangle_components X := by
    funext j
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨i, rfl⟩, x⟩
    rfl
  right_triangle_components _ := rfl

/-- For a specified output state the complete ambiguity of the counit is the
fiber of the naming map. This equivalence works without a finiteness hypothesis. -/
def counitPreimages (X : Profile J) (j : J) (y : X j) :
    {z // ((emergenceProjection p).counit.app X j) z = y} ≃ Site p j where
  toFun z := z.val.1
  invFun a := ⟨⟨a, cast (congrArg X a.property).symm y⟩, by rcases a with ⟨i, rfl⟩; rfl⟩
  left_inv z := by
    rcases z with ⟨⟨⟨i, rfl⟩, x⟩, rfl⟩
    rfl
  right_inv _ := rfl

theorem counit_multiplicity (X : Profile J) (j : J) (y : X j) :
    Nat.card {z // ((emergenceProjection p).counit.app X j) z = y} = Nat.card (Site p j) :=
  Nat.card_congr (counitPreimages p X j y)

/-- A site is covered by the counit exactly when each of its states has a name. -/
theorem counit_component_epi_iff (X : Profile J) (j : J) :
    Epi ((emergenceProjection p).counit.app X j) ↔ (Nonempty (X j) → Nonempty (Site p j)) := by
  rw [CategoryTheory.epi_iff_surjective]
  constructor
  · rintro onto ⟨y⟩
    obtain ⟨z, hz⟩ := onto y
    exact ⟨counitPreimages p X j y ⟨z, hz⟩⟩
  · intro covered y
    obtain ⟨a⟩ := covered ⟨y⟩
    let z := (counitPreimages p X j y).symm a
    exact ⟨z.val, z.property⟩

/-- The counit is invertible precisely on profiles with one name at every
inhabited site. Any number of names is harmless at an empty state space. -/
theorem counit_iso_iff (X : Profile J) :
    IsIso ((emergenceProjection p).counit.app X) ↔
      ∀ j, Nonempty (X j) → ∃! i, p i = j := by
  rw [isIso_pi_iff]
  constructor
  · rintro iso j ⟨y⟩
    have bij := (CategoryTheory.isIso_iff_bijective _).mp (iso j)
    obtain ⟨z, hz, unique⟩ := bij.existsUnique y
    let e := counitPreimages p X j y
    let a := e ⟨z, hz⟩
    refine ⟨a.val, a.property, fun i hi => ?_⟩
    let b := e.symm ⟨i, hi⟩
    have equal : b = ⟨z, hz⟩ := Subtype.ext (unique b.val b.property)
    exact congrArg Subtype.val ((e.apply_symm_apply ⟨i, hi⟩).symm.trans (congrArg e equal))
  · intro names j
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    apply (Function.bijective_iff_existsUnique _).mpr
    intro y
    obtain ⟨i, hi, unique⟩ := names j ⟨y⟩
    let e := counitPreimages p X j y
    let z := e.symm ⟨i, hi⟩
    refine ⟨z.val, z.property, fun w hw => ?_⟩
    have equal : e ⟨w, hw⟩ = ⟨i, hi⟩ :=
      Subtype.ext (unique _ (e ⟨w, hw⟩).property)
    exact congrArg Subtype.val (e.injective (equal.trans (e.apply_symm_apply _).symm))

end Enrichment

section Supplement

variable (p : I → J)

/-- Extra observations restore faithfulness exactly when they cover the old holes. -/
theorem supplement_iff (q : K → J) :
    (restrict (Sum.elim p q)).Faithful ↔ ∀ j : Hidden p, ∃ k, q k = j.val := by
  rw [restrict_faithful_iff]
  constructor
  · intro onto j
    obtain ⟨i | k, h⟩ := onto j.val
    · exact (j.property ⟨⟨i, h⟩⟩).elim
    · exact ⟨k, h⟩
  · intro fill j
    by_cases covered : Nonempty (Site p j)
    · obtain ⟨i, hi⟩ := covered.some
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨k, hk⟩ := fill ⟨j, covered⟩
      exact ⟨Sum.inr k, hk⟩

/-- Every successful repair contains a copy of the hidden sites respecting their labels. -/
noncomputable def supplementEmbedding (q : K → J) (faithful : (restrict (Sum.elim p q)).Faithful) :
    {e : Hidden p ↪ K // ∀ j, q (e j) = j.val} := by
  have fill := (supplement_iff p q).mp faithful
  let name (j : Hidden p) := (fill j).choose
  have law (j : Hidden p) : q (name j) = j.val := (fill j).choose_spec
  refine ⟨⟨name, ?_⟩, law⟩
  intro j k equal
  exact Subtype.ext ((law j).symm.trans ((congrArg q equal).trans (law k)))

/-- One independent name per hidden site is a sharp lower bound, even if the
old context is infinite. The second conjunct supplies an attaining supplement. -/
theorem optimal_supplement :
    (∀ {K : Type u} [Finite K] (q : K → J), (restrict (Sum.elim p q)).Faithful →
      Nat.card (Hidden p) ≤ Nat.card K) ∧
    (restrict (Sum.elim p (Subtype.val : Hidden p → J))).Faithful := by
  constructor
  · intro K _ q faithful
    let e := (supplementEmbedding p q faithful).val
    exact Nat.card_le_card_of_injective e e.injective
  · exact (supplement_iff p _).mpr (fun j => ⟨j, rfl⟩)

/-- At full reconstruction strength the supplement is rigid: its names must
enumerate the hidden sites exactly once, and an old alias cannot be repaired by
adding observations. The equivalence respects the labels in the base. -/
theorem full_supplement_iff (q : K → J) :
    (restrict (Sum.elim p q)).Full ↔ Function.Injective p ∧
      ∃ e : K ≃ Hidden p, ∀ k, (e k).val = q k := by
  rw [restrict_full_iff]
  constructor
  · rintro ⟨inj, onto⟩
    have injOld : Function.Injective p := fun _ _ h => Sum.inl.inj
      (inj (a₁ := Sum.inl _) (a₂ := Sum.inl _) h)
    have hidden (k : K) : ¬ Nonempty (Site p (q k)) := by
      rintro ⟨⟨i, hi⟩⟩
      cases inj (a₁ := Sum.inl i) (a₂ := Sum.inr k) hi
    let f (k : K) : Hidden p := ⟨q k, hidden k⟩
    have injNew : Function.Injective f := by
      intro a b h
      exact Sum.inr.inj (inj (a₁ := Sum.inr a) (a₂ := Sum.inr b) (congrArg Subtype.val h))
    have surjNew : Function.Surjective f := by
      intro j
      obtain ⟨i | k, eq⟩ := onto j.val
      · exact (j.property ⟨⟨i, eq⟩⟩).elim
      · exact ⟨k, Subtype.ext eq⟩
    exact ⟨injOld, Equiv.ofBijective f ⟨injNew, surjNew⟩, fun _ => rfl⟩
  · rintro ⟨inj, e, he⟩
    have separate (i : I) (k : K) (eq : p i = q k) : False :=
      (e k).property ⟨⟨i, eq.trans (he k).symm⟩⟩
    constructor
    · rintro (i | k) (i' | k') eq
      · exact congrArg Sum.inl (inj eq)
      · exact (separate i k' eq).elim
      · exact (separate i' k eq.symm).elim
      · exact congrArg Sum.inr (e.injective (Subtype.ext ((he k).trans (eq.trans (he k').symm))))
    · apply (restrict_faithful_iff _).mp
      apply (supplement_iff p q).mpr
      intro j
      exact ⟨e.symm j, (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply j))⟩

/-- At the minimum budget, every successful repair gives full reconstruction
exactly when the original observations have no aliases. -/
theorem minimum_budget_rigidity [Finite K] (q : K → J)
    (faithful : (restrict (Sum.elim p q)).Faithful) (budget : Nat.card K ≤ Nat.card (Hidden p)) :
    (restrict (Sum.elim p q)).Full ↔ Function.Injective p := by
  rw [full_supplement_iff]
  refine ⟨And.left, fun inj => ⟨inj, ?_⟩⟩
  let chosen := supplementEmbedding p q faithful
  let e := Equiv.ofBijective chosen.val (chosen.val.injective.bijective_of_nat_card_le budget)
  refine ⟨e.symm, fun k => ?_⟩
  exact (chosen.property (e.symm k)).symm.trans (congrArg q (e.apply_symm_apply k))

end Supplement

namespace PhysicalExample

open DDF.Reality.LayeredCategories

/-- Two independent readings of the substrate use different names for the same
physical site. The remaining sites describe possible enrichments. -/
def sensors (m : ℕ) (_ : Bool) : Option (Fin m) := none

/-- Physical states at the measured site and a finite response alphabet at each latent site. -/
def enrichedStates (P : PhysicalProcess.{0}) (m q : ℕ) : Profile (Option (Fin m))
  | none => P.State
  | some _ => Fin q

/-- The inverse builds every completion of a pair of agreeing physical readings. -/
def physicalCompletions (P : PhysicalProcess.{0}) (m q : ℕ) (x : Bool → P.State)
    (agree : x false = x true) :
    Extensions (sensors m) (enrichedStates P m q) x ≃ (Fin m → Fin q) where
  toFun s k := s.val (some k)
  invFun hidden := ⟨(fun | none => x false | some k => hidden k), by
    funext b
    cases b with
    | false => rfl
    | true => exact agree⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    cases j with
    | none => exact (congrFun s.property false).symm
    | some _ => rfl
  right_inv _ := rfl

/-- Two agreeing readings leave exactly q^m joint models. Disagreement leaves
zero even if every individual state space is inhabited. This includes q = m = 0. -/
theorem physical_model_count (P : PhysicalProcess.{0}) (m q : ℕ) (x : Bool → P.State) :
    Nat.card (Extensions (sensors m) (enrichedStates P m q) x) =
      if x false = x true then q ^ m else 0 := by
  classical
  split_ifs with agree
  · rw [Nat.card_congr (physicalCompletions P m q x agree), Nat.card_fun]
    simp
  · have : IsEmpty (Extensions (sensors m) (enrichedStates P m q) x) := by
      refine ⟨fun s => agree ((congrFun s.property false).symm.trans (congrFun s.property true))⟩
    simp

/-- Both names survive in the free reconstruction of a measured physical state. -/
theorem physical_counit_multiplicity (P : PhysicalProcess.{0}) (m q : ℕ) (y : P.State) :
    Nat.card {z // ((emergenceProjection (sensors m)).counit.app (enrichedStates P m q) none) z = y}
      = 2 := by
  refine (counit_multiplicity (sensors m) (enrichedStates P m q) none y).trans ?_
  let e : Site (sensors m) none ≃ Bool :=
    ⟨Subtype.val, fun b => ⟨b, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Nat.card_congr e).trans (by simp)

/-- With no hidden sites the two sensors permit reconstruction, yet every
faithful decoder fails. Repeated names alone separate the two requirements. -/
theorem duplicate_readings_separate_decoders :
    (∃ R, Nonempty (restrict (sensors 0) ⋙ R ≅ 𝟭 _)) ∧
    ¬ (∃ R, R.Faithful ∧ Nonempty (restrict (sensors 0) ⋙ R ≅ 𝟭 _)) := by
  rw [decoder_iff, faithful_decoder_iff]
  constructor
  · rintro (_ | k)
    · exact ⟨false, rfl⟩
    · exact Fin.elim0 k
  · intro bij
    exact Bool.false_ne_true (bij.1 (a₁ := false) (a₂ := true) rfl)

/-- Physical realization of inconsistent local readings, with the same charge,
lineage branch and injury. The independently reported supply bits disagree. -/
theorem incompatible_repair_readings (m q : ℕ) :
    let x := fun b => RepairState.sample.{0} false b 1
    (x false).charge = (x true).charge ∧
      IsEmpty (Extensions (sensors m) (enrichedStates RepairState.process m q) x) := by
  refine ⟨rfl, ⟨fun s => ?_⟩⟩
  have equal := (congrFun s.property false).symm.trans (congrFun s.property true)
  exact Bool.false_ne_true (congrArg RepairState.supplied equal)

/-- Physical processes themselves form a base category. A process morphism
reindexes theories by its map on states, which respects evolution and charge. -/
abbrev processFibration : StratifiedRealityFibration.{u,u+1} PhysicalProcess.{u} :=
  physStates.op ⋙ stateFibration

/-- The free lift over a physical process morphism is adjoint to its cartesian restriction. -/
def processAdjunction {P Q : PhysicalProcess.{u}} (f : P ⟶ Q) :
    liftProfile (physStates.map f) ⊣ processFibration.reidx f :=
  emergenceProjection (physStates.map f)

open RepairState

/-- For this dynamics, one time step is itself a charge-preserving process morphism. -/
def repairStep : process.{0} ⟶ process := by
  let r : syntaxSystem.{0} ⟶ syntaxSystem :=
    ⟨tick, fun {a b} h => (tick_charge a).trans (h.trans (tick_charge b).symm)⟩
  exact ⟨r, fun _ => rfl, tick_charge⟩

/-- A state with no supply has exactly two predecessor histories, distinguished
by the previous supply bit. The supplied predecessor has one more unit of injury. -/
def dryPredecessors (s : RepairState.{0}) (dry : s.supplied = false) :
    Site tick s ≃ Bool where
  toFun a := a.val.supplied
  invFun
    | false => ⟨s, by simp [tick, dry]⟩
    | true => ⟨{ s with supplied := true, injury := s.injury + 1 }, by
        calc
          _ = { s with supplied := false } := by simp [tick]
          _ = s := by rw [← dry]⟩
  left_inv a := by
    rcases a with ⟨⟨c, g, b, supply, injury⟩, rfl⟩
    apply Subtype.ext
    cases supply <;> cases injury <;> simp_all [tick]
    exact Bool.false_ne_true dry.symm
  right_inv b := by cases b <;> simp [dry]

private theorem supplied_predecessor_iff (s z : RepairState.{0}) (wet : s.supplied = true) :
    tick z = s ↔ z = s ∧ s.injury = 0 := by
  constructor
  · rintro rfl
    rcases z with ⟨c, g, b, supply, injury⟩
    cases supply <;> cases injury <;> simp_all [tick]
  · rintro ⟨rfl, healthy⟩
    simp [tick, healthy]

/-- Exact counit multiplicity over a charge-preserving physical transition.
A dry output has two histories. A supplied output has one at zero injury and
none at positive injury. This holds for every theory and every realized value. -/
theorem repair_counit_spectrum (X : Profile process.{0}.State) (s : RepairState.{0}) (y : X s) :
    Nat.card {z // ((processAdjunction repairStep).counit.app X s) z = y} =
      if s.supplied then (if s.injury = 0 then 1 else 0) else 2 := by
  refine (counit_multiplicity tick X s y).trans ?_
  cases wet : s.supplied with
  | false =>
    simp [Nat.card_congr (dryPredecessors s wet)]
  | true =>
    by_cases healthy : s.injury = 0
    · let a : Site tick s := ⟨s, (supplied_predecessor_iff s s wet).mpr ⟨rfl, healthy⟩⟩
      let e : Site tick s ≃ Unit :=
        ⟨fun _ => (), fun _ => a,
          fun b => Subtype.ext ((supplied_predecessor_iff s b.val wet).mp b.property).1.symm,
          fun _ => rfl⟩
      simp [healthy, Nat.card_congr e]
    · have : IsEmpty (Site tick s) :=
        ⟨fun b => healthy ((supplied_predecessor_iff s b.val wet).mp b.property).2⟩
      simp [healthy]

/-- The supplied injured state is an explicit missed site. Restrictions along
this time step cannot have a left inverse, even up to a natural isomorphism. -/
theorem repair_no_decoder (R : Profile process.{0}.State ⥤ Profile process.State) :
    ¬ Nonempty (processFibration.reidx repairStep ⋙ R ≅ 𝟭 _) := by
  intro recovery
  have onto := (decoder_iff tick.{0}).mp ⟨R, recovery⟩
  let s := sample.{0} false true 1
  obtain ⟨z, hz⟩ := onto s
  exact Nat.one_ne_zero ((supplied_predecessor_iff s z rfl).mp hz).2

end PhysicalExample

end DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality

/- The check ranges over this module's declarations, including private proof helpers. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    let used ← collectAxioms decl
    for dep in used do
      unless allowed.contains dep do
        throwError "{decl} depends on {dep}"
