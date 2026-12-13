import DDF.Foundations.ModalAndOntology
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Atoms
import Mathlib.Order.WellFounded

/-!
# Grounding, relational unity, choice, and individual identity

An arrow of sustenance points from source to dependent. It need not order the
events of a history. Worlds record variations in existence or choice. Personal
origins, proper parts, and bearer identity have independent representations.
-/

namespace DDF.Reality.GroundAndContingency

open Relation
open DDF.Foundations.ModalAndOntology (KripkeFrame exists_root_of_acc)

section Grounding

variable {World Entity : Type*}

/-- The domain includes possible entities. Actuality is evaluated at a designated world. -/
structure GroundingFrame (World Entity : Type*) where
  actual : World
  existsAt : World → Entity → Prop
  sustains : Entity → Entity → Prop

variable (F : GroundingFrame World Entity)

def DependsOn (dependent source : Entity) : Prop := F.sustains source dependent

def Contingent (x : Entity) : Prop := F.existsAt F.actual x ∧ ∃ w, ¬ F.existsAt w x

def existenceSet (x : Entity) : Set World := {w | F.existsAt w x}

/-- The entity exists here and is absent at an accessible alternative. -/
def contingentAt (frame : KripkeFrame World) (D : GroundingFrame World Entity)
    (w : World) (x : Entity) : Prop :=
  w ∈ existenceSet D x ∧ w ∈ frame.dia (existenceSet D x)ᶜ

theorem contingent_iff_universal_contingentAt (x : Entity) :
    Contingent F x ↔ contingentAt (KripkeFrame.universal World) F F.actual x := by
  rw [contingentAt, KripkeFrame.mem_universal_dia]
  rfl

def SelfExistentGround (g : Entity) : Prop :=
  (∀ w, F.existsAt w g) ∧ ∀ y, ¬ DependsOn F g y

/-- Each actual contingent has an explanation. Each sustaining edge transmits
existence from the dependent back to the source at every world. -/
structure GroundingAdequacy : Prop where
  explains : ∀ x, Contingent F x → ∃ g, DependsOn F x g
  supports : ∀ {g x}, F.sustains g x → ∀ w, F.existsAt w x → F.existsAt w g

theorem dependsOn_asymmetric (wf : WellFounded F.sustains) {x y}
    (h : DependsOn F x y) : ¬ DependsOn F y x := wf.asymmetric _ _ h

theorem necessary_of_ungrounded (law : GroundingAdequacy F) {x}
    (actual : F.existsAt F.actual x) (root : ∀ y, ¬ DependsOn F x y) :
    ∀ w, F.existsAt w x := by
  intro w
  by_contra absent
  obtain ⟨y, hy⟩ := law.explains x ⟨actual, w, absent⟩
  exact root y hy

theorem GroundingAdequacy.supports_path (law : GroundingAdequacy F) {g x : Entity}
    (path : ReflTransGen F.sustains g x) (w : World) :
    F.existsAt w x → F.existsAt w g := by
  induction path with
  | refl => exact id
  | tail _ edge ih => exact fun hx => ih (law.supports edge w hx)

/-- Accessibility at the particular dependent suffices, even in a disconnected frame. -/
theorem accessible_reaches_ground (law : GroundingAdequacy F) {x}
    (access : Acc F.sustains x) (actual : F.existsAt F.actual x) :
    ∃ g, SelfExistentGround F g ∧ ReflTransGen F.sustains g x := by
  obtain ⟨g, root, path⟩ := exists_root_of_acc access
  have present := law.supports_path F path F.actual actual
  exact ⟨g, ⟨necessary_of_ungrounded F law present root, root⟩, path⟩

theorem contingentAt_reaches_ground (frame : KripkeFrame World) (law : GroundingAdequacy F)
    {x} (access : Acc F.sustains x) (hx : contingentAt frame F F.actual x) :
    ∃ g, SelfExistentGround F g ∧ TransGen F.sustains g x := by
  obtain ⟨present, v, _, absent⟩ := hx
  obtain ⟨y, edge⟩ := law.explains x ⟨present, v, absent⟩
  obtain ⟨g, hg, path⟩ := accessible_reaches_ground F law (access.inv edge)
    (law.supports edge _ present)
  exact ⟨g, hg, TransGen.tail' path edge⟩

/-- The path has positive length for a contingent dependent. -/
theorem contingent_reaches_ground (law : GroundingAdequacy F) (wf : WellFounded F.sustains)
    {x} (hx : Contingent F x) : ∃ g, SelfExistentGround F g ∧ TransGen F.sustains g x := by
  exact contingentAt_reaches_ground F _ law (wf.apply x)
    ((contingent_iff_universal_contingentAt F x).mp hx)

theorem finite_contingent_reaches_ground [Finite Entity] (law : GroundingAdequacy F)
    (acyclic : ∀ x, ¬ TransGen F.sustains x x) {x} (hx : Contingent F x) :
    ∃ g, SelfExistentGround F g ∧ TransGen F.sustains g x := by
  let : Std.Irrefl (TransGen F.sustains) := ⟨acyclic⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (TransGen F.sustains)
  exact contingent_reaches_ground F law (wf.mono fun _ _ => TransGen.single) hx

/-- All recipients of sustenance, including any necessarily existing recipients. -/
def DerivativeSeries : Set Entity := {x | ∃ g, DependsOn F x g}

/-- A common source external to a specified series, connected to every member. -/
def ExternalGround (series : Set Entity) (g : Entity) : Prop :=
  g ∉ series ∧ ∀ x ∈ series, TransGen F.sustains g x

theorem whole_series_ground_is_selfExistent (law : GroundingAdequacy F)
    {g x} (whole : ExternalGround F (DerivativeSeries F) g)
    (member : x ∈ DerivativeSeries F) (actual : F.existsAt F.actual x) :
    SelfExistentGround F g := by
  have root : ∀ y, ¬ DependsOn F g y := fun y h => whole.1 ⟨y, h⟩
  have existsAtSource := law.supports_path F (whole.2 x member).to_reflTransGen F.actual actual
  exact ⟨necessary_of_ungrounded F law existsAtSource root, root⟩

/-- Two dependent levels and a single permanent source. Only adjacent levels sustain. -/
def finiteHierarchy : GroundingFrame Bool (Fin 3) where
  actual := true
  existsAt w x := w = true ∨ x = 0
  sustains g x := g.val + 1 = x.val

theorem finiteHierarchy_grounding :
    GroundingAdequacy finiteHierarchy ∧ WellFounded finiteHierarchy.sustains ∧
    Contingent finiteHierarchy 2 ∧ SelfExistentGround finiteHierarchy 0 ∧
    TransGen finiteHierarchy.sustains 0 2 ∧ ¬ DependsOn finiteHierarchy 2 0 := by
  constructor
  · constructor
    · rintro ⟨n, hn⟩ ⟨_, w, absent⟩
      cases n with
      | zero => exact (absent (Or.inr rfl)).elim
      | succ n => exact ⟨⟨n, by omega⟩, rfl⟩
    · intro g x edge w hx
      rcases hx with hw | rfl
      · exact Or.inl hw
      · exact Nat.noConfusion edge
  · refine ⟨((measure Fin.val).wf).mono (fun g x edge => ?_), ?_⟩
    · show g.val < x.val
      change g.val + 1 = x.val at edge
      omega
    · refine ⟨⟨Or.inl rfl, false, ?_⟩, ⟨fun _ => Or.inr rfl, ?_⟩,
        (TransGen.single (r := finiteHierarchy.sustains) (a := 0) (b := 1) rfl).tail rfl, ?_⟩
      · change ¬ (false = true ∨ (2 : Fin 3) = 0)
        decide
      · intro g edge
        exact Nat.noConfusion edge
      · change ¬ (0 + 1 = (2 : ℕ))
        decide

/-- A brute contingent tests the explanatory premise at a well-founded isolated point. -/
def bruteContingent : GroundingFrame Bool Unit where
  actual := true
  existsAt w _ := w = true
  sustains _ _ := False

theorem brute_contingency_without_ground :
    WellFounded bruteContingent.sustains ∧ Contingent bruteContingent () ∧
    ¬ GroundingAdequacy bruteContingent ∧ ¬ ∃ g, SelfExistentGround bruteContingent g := by
  have hc : Contingent bruteContingent () := ⟨rfl, false, Bool.noConfusion⟩
  refine ⟨⟨fun x => .intro x fun _ h => h.elim⟩, hc, ?_, ?_⟩
  · intro law
    obtain ⟨_, h⟩ := law.explains () hc
    exact h
  · rintro ⟨_, h, _⟩
    exact Bool.noConfusion (h false)

/-- The three arrows form an oriented cycle. No pair depends on one another
in both directions, yet each member has a predecessor. -/
def cyclicDependence : GroundingFrame Bool (Fin 3) where
  actual := true
  existsAt w _ := w = true
  sustains g x := g = x + 1

theorem finite_asymmetric_cycle_without_ground :
    GroundingAdequacy cyclicDependence ∧
    (∀ x y, DependsOn cyclicDependence x y → ¬ DependsOn cyclicDependence y x) ∧
    (∀ x, Contingent cyclicDependence x) ∧ ¬ WellFounded cyclicDependence.sustains ∧
    ¬ ∃ g, SelfExistentGround cyclicDependence g := by
  have pred (x : Fin 3) : DependsOn cyclicDependence x (x + 1) := rfl
  refine ⟨⟨fun x _ => ⟨_, pred x⟩, fun _ _ existsAt => existsAt⟩, ?_,
    fun _ => ⟨rfl, false, Bool.noConfusion⟩,
    fun wf => wf.not_rightTotal (fun x => ⟨_, pred x⟩), ?_⟩
  · change ∀ x y : Fin 3, y = x + 1 → ¬ x = y + 1
    decide
  · rintro ⟨g, _, root⟩
    exact root _ (pred g)

/-- Higher natural numbers support lower ones, without a last source. -/
def endlessRegress : GroundingFrame Bool ℕ where
  actual := true
  existsAt w _ := w = true
  sustains g x := x < g

theorem endless_regress_without_ground :
    GroundingAdequacy endlessRegress ∧
    (∀ {x y}, DependsOn endlessRegress x y → ¬ DependsOn endlessRegress y x) ∧
    (∀ x, Contingent endlessRegress x) ∧ ¬ WellFounded endlessRegress.sustains ∧
    (¬ ∃ g, SelfExistentGround endlessRegress g) ∧
    ¬ ∃ g, ExternalGround endlessRegress (DerivativeSeries endlessRegress) g := by
  have succEdge (n : ℕ) : DependsOn endlessRegress n (n + 1) := Nat.lt_succ_self n
  refine ⟨⟨fun x _ => ⟨_, succEdge x⟩, fun _ _ hx => hx⟩, fun h => Nat.lt_asymm h,
    fun _ => ⟨rfl, false, Bool.noConfusion⟩, ?_, ?_, ?_⟩
  · intro wf
    exact (wellFounded_iff_isEmpty_descending_chain.mp wf).false ⟨id, succEdge⟩
  · rintro ⟨g, _, root⟩
    exact root _ (succEdge g)
  · rintro ⟨g, outside, _⟩
    exact outside ⟨_, succEdge g⟩

/-- Adjoining a common external source leaves every internal step of the regress intact. -/
def sustainedRegress : GroundingFrame Bool (Option ℕ) where
  actual := true
  existsAt w x := w = true ∨ x = none
  sustains
    | _, none => False
    | none, some _ => True
    | some g, some x => x < g

theorem sustained_regress_with_ground :
    GroundingAdequacy sustainedRegress ∧
    (∀ n, Contingent sustainedRegress (some n)) ∧
    ExternalGround sustainedRegress (DerivativeSeries sustainedRegress) none ∧
    SelfExistentGround sustainedRegress none ∧ ¬ WellFounded sustainedRegress.sustains := by
  refine ⟨⟨?_, ?_⟩, fun n => ⟨Or.inl rfl, false, by simp [sustainedRegress]⟩,
    ⟨?_, ?_⟩, ⟨fun _ => Or.inr rfl, fun y => by cases y <;> exact id⟩, ?_⟩
  · rintro (_ | n) ⟨_, w, absent⟩
    · exact (absent (Or.inr rfl)).elim
    · exact ⟨none, trivial⟩
  · rintro g (_ | n) edge w (hw | hx)
    · exact Or.inl hw
    · cases g <;> exact edge.elim
    · exact Or.inl hw
    · cases hx
  · rintro ⟨(_ | g), edge⟩ <;> exact edge
  · rintro (_ | n) ⟨(_ | g), edge⟩
    all_goals first | exact False.elim edge | exact .single trivial
  · intro wf
    exact (wellFounded_iff_isEmpty_descending_chain.mp wf).false
      ⟨some, fun n => Nat.lt_succ_self n⟩

end Grounding

section RelationalUnity

inductive OriginMode
  | generation
  | procession
  deriving DecidableEq

variable {Pole Part : Type*}

/-- An exhaustive fork with two typed arrows. Its endpoints may coincide. -/
structure OriginDiagram (Pole : Type*) where
  source : Pole
  target : OriginMode → Pole
  covers : ∀ p, p = source ∨ ∃ k, p = target k

namespace OriginDiagram

variable (D : OriginDiagram Pole)

def Edge (k : OriginMode) (p q : Pole) : Prop := p = D.source ∧ q = D.target k

def AsymmetricOrigin : Prop := ∀ k l p q, D.Edge k p q → ¬ D.Edge l q p

def ExclusiveOrigins : Prop := ∀ p q, D.Edge .generation p q → ¬ D.Edge .procession p q

def DistinctPoles : Prop :=
  D.source ≠ D.target .generation ∧ D.source ≠ D.target .procession ∧
  D.target .generation ≠ D.target .procession

/-- Direction distinguishes the source from either recipient. Exclusive incidence
distinguishes the recipients from one another. -/
theorem origin_laws_iff_distinct : D.AsymmetricOrigin ∧ D.ExclusiveOrigins ↔ D.DistinctPoles := by
  constructor
  · rintro ⟨asymm, exclusive⟩
    have away (k) : D.source ≠ D.target k := fun h =>
      asymm k k _ _ ⟨rfl, h⟩ ⟨rfl, h⟩
    exact ⟨away _, away _, fun h => exclusive _ _ ⟨rfl, rfl⟩ ⟨rfl, h⟩⟩
  · rintro ⟨hg, hp, hgp⟩
    constructor
    · intro k l p q forward reverse
      have loop := reverse.1.symm.trans forward.2
      cases k with
      | generation => exact hg loop
      | procession => exact hp loop
    · intro p q gen proc
      exact hgp (gen.2.symm.trans proc.2)

/-- Even an endomorphism preserving the typed incidences fixes every pole. -/
theorem origin_preserving_map_eq_id (f : Pole → Pole)
    (preserves : ∀ k p q, D.Edge k p q → D.Edge k (f p) (f q)) : f = id := by
  have fixed (k) := preserves k D.source (D.target k) ⟨rfl, rfl⟩
  funext p
  rcases D.covers p with rfl | ⟨k, rfl⟩
  · exact (fixed .generation).1
  · exact (fixed k).2

/-- Agreement on the generating edges propagates to every pair by connectivity. -/
theorem constant_of_edge_agreement {Value : Type*} (f : Pole → Value)
    (agrees : ∀ k p q, D.Edge k p q → f p = f q) (p q : Pole) : f p = f q := by
  have toSource (x) : f x = f D.source := by
    rcases D.covers x with rfl | ⟨k, rfl⟩
    · rfl
    · exact (agrees k _ _ ⟨rfl, rfl⟩).symm
  exact (toSource p).trans (toSource q).symm

end OriginDiagram

variable [PartialOrder Part] [OrderBot Part]

/-- Parts are ordered by inclusion or any other supplied mereology. An atom
has no nonzero proper part. Sharing is an equality of concrete wholes on edges. -/
structure RelationalUnity (D : OriginDiagram Pole) (Part : Type*) [PartialOrder Part]
    [OrderBot Part] where
  asymmetricOrigin : D.AsymmetricOrigin
  exclusiveOrigins : D.ExclusiveOrigins
  nature : Pole → Part
  undivided : IsAtom (nature D.source)
  shared : ∀ k p q, D.Edge k p q → nature p = nature q

/-- Rank and the token of outward action are supplied at the level of nature.
Both may vary freely across different natures or circumstances. -/
theorem relational_unity_noncollapse {D : OriginDiagram Pole} (U : RelationalUnity D Part)
    {Rank Circumstance Act : Type*} (rank : Part → Rank) (act : Part → Circumstance → Act) :
    D.DistinctPoles ∧
    (∃! e, IsAtom e ∧ ∀ p, U.nature p = e) ∧
    (∀ p a, a ≤ U.nature p → a = ⊥ ∨ a = U.nature p) ∧
    (∀ p q, rank (U.nature p) = rank (U.nature q)) ∧
    ∀ p q c, act (U.nature p) c = act (U.nature q) c := by
  have eqNature := D.constant_of_edge_agreement U.nature U.shared
  refine ⟨D.origin_laws_iff_distinct.mp ⟨U.asymmetricOrigin, U.exclusiveOrigins⟩,
    ⟨U.nature D.source, ⟨U.undivided, fun p => eqNature p D.source⟩,
      fun e he => (he.2 D.source).symm⟩, ?_, ?_, ?_⟩
  · intro p
    rw [eqNature p D.source]
    exact fun a => U.undivided.le_iff.mp
  · exact fun p q => congrArg rank (eqNature p q)
  · exact fun p q c => congrArg (fun e => act e c) (eqNature p q)

/-- This tests whether a proposed pole-indexed rank, power, or family of act
tokens can actually be assigned at the level of the common nature. -/
theorem essential_factorization_iff {D : OriginDiagram Pole} (U : RelationalUnity D Part)
    {Value : Type*} (observe : Pole → Value) :
    (∃ essential : Part → Value, observe = essential ∘ U.nature) ↔
    ∀ p q, observe p = observe q := by
  constructor
  · rintro ⟨essential, rfl⟩ p q
    exact congrArg essential (D.constant_of_edge_agreement U.nature U.shared p q)
  · intro agrees
    exact ⟨fun _ => observe D.source, funext (fun p => agrees p D.source)⟩

theorem personal_identity_does_not_factor_through_nature {D : OriginDiagram Pole}
    (U : RelationalUnity D Part) : ¬ ∃ identify : Part → Pole, id = identify ∘ U.nature := by
  intro factors
  have collapsed := (essential_factorization_iff U id).mp factors D.source (D.target .generation)
  exact (D.origin_laws_iff_distinct.mp ⟨U.asymmetricOrigin, U.exclusiveOrigins⟩).1 collapsed

inductive RelationalPole
  | source
  | generated
  | proceeding
  deriving DecidableEq

def personalOrigins : OriginDiagram RelationalPole where
  source := .source
  target
    | .generation => .generated
    | .procession => .proceeding
  covers
    | .source => Or.inl rfl
    | .generated => Or.inr ⟨.generation, rfl⟩
    | .proceeding => Or.inr ⟨.procession, rfl⟩

theorem personalOrigins_distinct : personalOrigins.DistinctPoles :=
  ⟨by decide, by decide, by decide⟩

def sharedAtomicNature : RelationalUnity personalOrigins (Set Bool) where
  asymmetricOrigin := (personalOrigins.origin_laws_iff_distinct.mpr personalOrigins_distinct).1
  exclusiveOrigins := (personalOrigins.origin_laws_iff_distinct.mpr personalOrigins_distinct).2
  nature _ := {true}
  undivided := Set.isAtom_singleton true
  shared _ _ _ _ := rfl

/-- A nature grants the requests in its extension. -/
noncomputable def giftAction (nature : Set Bool) (request : Bool) : Option Unit := by
  classical
  exact if request ∈ nature then some () else none

/-- The same shared nature grants one request and declines the other. -/
theorem shared_action_varies_with_request (p q : RelationalPole) :
    giftAction (sharedAtomicNature.nature p) true = some () ∧
    giftAction (sharedAtomicNature.nature q) false = none := by
  simp [giftAction, sharedAtomicNature]

/-- A fixed request distinguishes two atomic natures. -/
theorem shared_action_depends_on_nature (p : RelationalPole) :
    IsAtom ({false} : Set Bool) ∧
    giftAction (sharedAtomicNature.nature p) true ≠ giftAction {false} true := by
  exact ⟨Set.isAtom_singleton _, by simp [giftAction, sharedAtomicNature]⟩

/-- Forgetting the origin labels permits both relations to terminate at one pole. -/
def mergedOrigins : OriginDiagram Bool where
  source := false
  target _ := true
  covers
    | false => Or.inl rfl
    | true => Or.inr ⟨.generation, rfl⟩

theorem asymmetric_origins_can_merge :
    mergedOrigins.AsymmetricOrigin ∧ ¬ mergedOrigins.ExclusiveOrigins ∧
    ¬ mergedOrigins.DistinctPoles := by
  refine ⟨fun _ _ _ _ forward reverse => Bool.noConfusion (reverse.1.symm.trans forward.2),
    fun exclusive => exclusive false true ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, fun h => h.2.2 rfl⟩

/-- Perfectly coordinated agents can have distinct atomic natures and distinct
act tokens with identical observable effects in every circumstance. -/
theorem concord_with_separate_natures :
    ∃ (nature : RelationalPole → Set RelationalPole) (act : RelationalPole → Bool → RelationalPole × Bool),
      (∀ p, IsAtom (nature p)) ∧ Function.Injective nature ∧
      (∀ p q c, (act p c).2 = (act q c).2) ∧
      (∀ p q c, act p c = act q c → p = q) ∧
      (act .source false).2 ≠ (act .source true).2 := by
  refine ⟨fun p => {p}, fun p c => (p, c), Set.isAtom_singleton, ?_,
    fun _ _ _ => rfl, fun _ _ _ h => congrArg Prod.fst h, Bool.noConfusion⟩
  exact fun _ _ h => Set.singleton_injective h

end RelationalUnity

section ModalCreation

variable {World Gift : Type*}

abbrev Necessarily (access : World → World → Prop) (w : World) (P : World → Prop) : Prop :=
  w ∈ (⟨access⟩ : KripkeFrame World).box {v | P v}

abbrev Possibly (access : World → World → Prop) (w : World) (P : World → Prop) : Prop :=
  w ∈ (⟨access⟩ : KripkeFrame World).dia {v | P v}

/-- A gift specifies the creation in full at the chosen level of description.
`none` represents refraining. Intention and outcome are independently specified. -/
structure CreativeAgency (World Gift : Type*) where
  frame : KripkeFrame World
  perfect : Set World
  wills : World → Option Gift
  outcome : World → Option Gift

abbrev CreativeAgency.access (A : CreativeAgency World Gift) := A.frame.access

variable (A : CreativeAgency World Gift) (w : World) (fitting : Option Gift → Prop)

theorem necessary_iff_mem_box (P : Set World) :
    Necessarily A.access w (· ∈ P) ↔ w ∈ A.frame.box P := Iff.rfl

theorem possible_iff_mem_dia (P : Set World) :
    Possibly A.access w (· ∈ P) ↔ w ∈ A.frame.dia P := Iff.rfl

/-- The caller supplies the fitting options. Soundness and realizability compare
that specification with the choices. Independence from the choices must come
from how the caller specifies fittingness. Efficacy relates choices to outcomes. -/
structure CreativeFreedom : Prop where
  sound : ∀ v, A.access w v → v ∈ A.perfect → fitting (A.wills v)
  realizable : ∀ o, fitting o → w ∈ A.frame.dia {v | A.wills v = o}
  effective : w ∈ A.frame.box {v | A.outcome v = A.wills v}

/-- An accessible perfect choice attains a fitting option in both intention and outcome. -/
theorem CreativeFreedom.attained_fitting (laws : CreativeFreedom A w fitting)
    (perfect : w ∈ A.frame.box A.perfect) (available : ∃ v, A.access w v) :
    ∃ o, fitting o ∧ w ∈ A.frame.dia {v | A.wills v = o ∧ A.outcome v = o} := by
  obtain ⟨v, hv⟩ := available
  exact ⟨A.wills v, laws.sound v hv (perfect v hv), v, hv, rfl, laws.effective v hv⟩

/-- At a self-accessible world the actual intention is fitting and takes effect. -/
theorem CreativeFreedom.actual_choice (laws : CreativeFreedom A w fitting)
    (here : A.access w w) (perfect : w ∈ A.frame.box A.perfect) :
    fitting (A.wills w) ∧ A.outcome w = A.wills w :=
  ⟨laws.sound w here (perfect w here), laws.effective w here⟩

/-- For a designated gift, efficacy transfers both necessity and possibility. -/
theorem designated_gift_modalities (laws : CreativeFreedom A w fitting) (gift : Gift) :
    (w ∈ A.frame.box {v | A.wills v = some gift} ↔ w ∈ A.frame.box {v | A.outcome v = some gift}) ∧
    (w ∈ A.frame.dia {v | A.wills v = some gift} ↔ w ∈ A.frame.dia {v | A.outcome v = some gift}) := by
  have agrees (v) (hv : A.access w v) : A.wills v = some gift ↔ A.outcome v = some gift := by
    rw [laws.effective v hv]
  exact ⟨⟨fun h v hv => (agrees v hv).mp (h v hv), fun h v hv => (agrees v hv).mpr (h v hv)⟩,
    exists_congr fun v => and_congr_right (agrees v)⟩

/-- An effect holds at every successor exactly when it holds for every fitting option. -/
theorem necessary_effect_iff_all_fitting (laws : CreativeFreedom A w fitting)
    (perfect : w ∈ A.frame.box A.perfect) (P : Option Gift → Prop) :
    Necessarily A.access w (fun v => P (A.outcome v)) ↔ ∀ o, fitting o → P o := by
  constructor
  · intro necessary o fits
    obtain ⟨v, accessible, choice⟩ := laws.realizable o fits
    have chosen : A.wills v = o := choice
    have effect : A.outcome v = A.wills v := laws.effective v accessible
    exact (effect.trans chosen) ▸ (show P (A.outcome v) from necessary v accessible)
  · intro allFit v accessible
    change P (A.outcome v)
    rw [laws.effective v accessible]
    exact allFit _ (laws.sound v accessible (perfect v accessible))

/-- With a fixed intrinsic state, a determinate intention forces the actual
choice in every accessible world. This criterion needs no menu of fitting goods. -/
theorem necessary_actual_choice_iff_intrinsic_determination {Intrinsic : Type*}
    (intrinsic : World → Intrinsic) (here : A.access w w)
    (fixed : Necessarily A.access w (fun v => intrinsic v = intrinsic w))
    (effective : Necessarily A.access w (fun v => A.outcome v = A.wills v)) :
    Necessarily A.access w (fun v => A.outcome v = A.wills w) ↔
    ∀ u v, A.access w u → A.access w v → intrinsic u = intrinsic v → A.wills u = A.wills v := by
  constructor
  · intro necessary u v hu hv _
    exact ((effective u hu).symm.trans (necessary u hu)).trans
      ((necessary v hv).symm.trans (effective v hv))
  · intro determined v hv
    exact (effective v hv).trans (determined v w hv here (fixed v hv))

theorem necessary_creation_iff_refraining_unfitting (laws : CreativeFreedom A w fitting)
    (perfect : w ∈ A.frame.box A.perfect) (available : ∃ v, A.access w v) :
    (w ∈ A.frame.box {v | A.outcome v ≠ none} ∧
      ∃ g, fitting (some g) ∧ w ∈ A.frame.dia {v | A.outcome v = some g}) ↔ ¬ fitting none := by
  have criterion := necessary_effect_iff_all_fitting A w fitting laws perfect (· ≠ none)
  constructor
  · rintro ⟨necessary, _⟩ fits
    exact criterion.mp necessary none fits rfl
  · intro excludes
    refine ⟨criterion.mpr (fun _ fits eq => excludes (eq ▸ fits)), ?_⟩
    obtain ⟨o, fits, v, hv, _, actualized⟩ := laws.attained_fitting A w fitting perfect available
    cases o with
    | none => exact (excludes fits).elim
    | some g => exact ⟨g, fits, v, hv, actualized⟩

theorem necessary_particular_creation_iff (laws : CreativeFreedom A w fitting)
    (perfect : w ∈ A.frame.box A.perfect) (gift : Gift)
    (available : ∃ v, A.access w v) :
    Necessarily A.access w (fun v => A.outcome v = some gift) ↔
      {o | fitting o} = ({some gift} : Set (Option Gift)) := by
  rw [necessary_effect_iff_all_fitting A w fitting laws perfect (· = some gift)]
  constructor
  · intro unique
    obtain ⟨_, fits, _⟩ := laws.attained_fitting A w fitting perfect available
    have giftFits : fitting (some gift) := unique _ fits ▸ fits
    exact Set.ext fun o => ⟨fun h => unique o h, fun h => (show o = some gift from h) ▸ giftFits⟩
  · intro eqSet o fits
    exact (Set.ext_iff.mp eqSet o).mp fits

/-- Given an accessible choice, necessary creation is equivalent to a feasible
strict improvement over refraining. Soundness supplies an attained maximum. -/
theorem maximizing_requires_creation_iff {Value : Type*} [LinearOrder Value]
    (menu : Set (Option Gift)) (value : Option Gift → Value) (refrain : none ∈ menu)
    (laws : CreativeFreedom A w (fun o => o ∈ menu ∧ IsMaxOn value menu o))
    (perfect : w ∈ A.frame.box A.perfect) (available : ∃ v, A.access w v) :
    Necessarily A.access w (fun v => A.outcome v ≠ none) ↔
    ∃ gift, some gift ∈ menu ∧ value none < value (some gift) := by
  have criterion := necessary_effect_iff_all_fitting A w _ laws perfect (· ≠ none)
  constructor
  · intro necessary
    obtain ⟨o, ⟨member, maximum⟩, v, hv, _, hvout⟩ := laws.attained_fitting A w _ perfect available
    cases o with
    | none => exact (necessary v hv hvout).elim
    | some g =>
      refine ⟨g, member, lt_of_not_ge fun noBetter => ?_⟩
      have refrainMax := isMaxOn_iff.mpr fun x hx => (isMaxOn_iff.mp maximum x hx).trans noBetter
      exact criterion.mp necessary none ⟨refrain, refrainMax⟩ rfl
  · rintro ⟨g, member, better⟩
    apply criterion.mpr
    rintro _ ⟨_, maximum⟩ rfl
    exact (not_le_of_gt better) (isMaxOn_iff.mp maximum _ member)

/-- If every feasible option can be improved, a perfect accessible chooser
cannot satisfy the maximizing specification, even on an infinite menu. -/
theorem improvable_menu_excludes_maximizing_freedom {Value : Type*} [Preorder Value]
    (menu : Set (Option Gift)) (value : Option Gift → Value)
    (improvable : ∀ o ∈ menu, ∃ better ∈ menu, value o < value better)
    (perfect : w ∈ A.frame.box A.perfect) (available : ∃ v, A.access w v) :
    ¬ CreativeFreedom A w (fun o => o ∈ menu ∧ IsMaxOn value menu o) := by
  intro laws
  obtain ⟨o, ⟨member, maximum⟩, _⟩ := laws.attained_fitting A w _ perfect available
  obtain ⟨better, feasible, improvement⟩ := improvable o member
  exact improvement.not_ge (isMaxOn_iff.mp maximum better feasible)

/-- Personal subjects exist, and each has a distinct beloved who reciprocates. -/
def ReciprocalLove {Person : Type*} (loves : Person → Person → Prop) : Prop :=
  Nonempty Person ∧ ∀ p, ∃ q, p ≠ q ∧ loves p q ∧ loves q p

theorem ReciprocalLove.exists_pair {Person : Type*} {loves : Person → Person → Prop}
    (h : ReciprocalLove loves) : ∃ p q, p ≠ q ∧ loves p q ∧ loves q p := by
  obtain ⟨⟨p⟩, reciprocal⟩ := h
  exact ⟨p, reciprocal p⟩

theorem mutual_love_of_distinct_poles : ReciprocalLove (fun p q : RelationalPole => p ≠ q) := by
  refine ⟨⟨.source⟩, fun p => ?_⟩
  suffices h : ∃ q, p ≠ q by
    obtain ⟨q, hq⟩ := h
    exact ⟨q, hq, hq, Ne.symm hq⟩
  cases p with
  | source => exact ⟨.generated, by decide⟩
  | generated => exact ⟨.proceeding, by decide⟩
  | proceeding => exact ⟨.source, by decide⟩

/-- A two-world interpretation with universal access and intrinsic interpersonal
love in both worlds. The choice of external gift remains a parameter. -/
def lovingChoice (choose : Bool → Option Gift) : CreativeAgency Bool Gift where
  frame := KripkeFrame.twoWorld
  perfect := {_w | ReciprocalLove (fun p q : RelationalPole => p ≠ q)}
  wills := choose
  outcome := choose

def optionalGift (w : Bool) : Option Unit := if w then some () else none

/-- Both options are permitted independently of any world's choice. -/
def optionalGiftMenu : Set (Option Unit) := {none, some ()}

theorem free_creation_with_personal_love (w : Bool) :
    let A := lovingChoice optionalGift
    CreativeFreedom A w (· ∈ optionalGiftMenu) ∧ w ∈ A.frame.box A.perfect ∧
    Possibly A.access w (fun v => A.outcome v = some ()) ∧
    Possibly A.access w (fun v => A.outcome v = none) ∧
    ¬ Necessarily A.access w (fun v => A.outcome v ≠ none) := by
  refine ⟨⟨?_, ?_, fun _ _ => rfl⟩,
    fun _ _ => mutual_love_of_distinct_poles,
    ⟨true, trivial, rfl⟩, ⟨false, trivial, rfl⟩, fun h => h false trivial rfl⟩
  · intro v _ _
    cases v <;> simp [lovingChoice, optionalGiftMenu, optionalGift]
  · rintro (_ | ⟨⟩) _
    · exact ⟨false, trivial, rfl⟩
    · exact ⟨true, trivial, rfl⟩

/-- The very same intrinsic love relation occurs at both worlds, so no
function of that relation alone can recover the free external intention. -/
theorem free_gift_does_not_factor_through_love :
    ¬ ∃ determine : (RelationalPole → RelationalPole → Prop) → Option Unit,
      ∀ w, (lovingChoice optionalGift).wills w = determine (fun p q => p ≠ q) := by
  rintro ⟨determine, h⟩
  exact (Option.some_ne_none ()) ((h true).trans (h false).symm)

/-- The necessity of giving something can coexist with freedom over which gift. -/
theorem necessary_creation_with_alternative_gifts (w : Bool) :
    let A := lovingChoice (some : Bool → Option Bool)
    CreativeFreedom A w (· ≠ none) ∧ w ∈ A.frame.box A.perfect ∧
    Necessarily A.access w (fun v => A.outcome v ≠ none) ∧
    ∀ g, ¬ Necessarily A.access w (fun v => A.outcome v = some g) := by
  refine ⟨⟨fun _ _ _ => Option.some_ne_none _, ?_, fun _ _ => rfl⟩,
    fun _ _ => mutual_love_of_distinct_poles, fun _ _ => Option.some_ne_none _, ?_⟩
  · rintro (_ | g) hg
    · exact (hg rfl).elim
    · exact ⟨g, trivial, rfl⟩
  · intro g h
    have eq := (h false trivial).trans (h true trivial).symm
    exact Bool.noConfusion (Option.some.inj eq)

/-- A unique fitting gift forces that very gift, compatibly with the same
intrinsic love as in the free model. -/
theorem unique_fitting_gift_is_necessary (w : Bool) :
    let A := lovingChoice (fun _ => some ())
    CreativeFreedom A w (· = some ()) ∧ w ∈ A.frame.box A.perfect ∧
    Necessarily A.access w (fun v => A.outcome v = some ()) := by
  exact ⟨⟨fun _ _ _ => rfl, fun _ h => ⟨w, trivial, h.symm⟩, fun _ _ => rfl⟩,
    fun _ _ => mutual_love_of_distinct_poles, fun _ _ => rfl⟩

/-- If permission outruns realizability, a fitting alternative can remain absent
from every accessible world, despite perfect choices and full efficacy. -/
theorem fitting_refrain_can_be_unrealized (w : Bool) :
    let A := lovingChoice (fun _ => some ())
    none ∈ optionalGiftMenu ∧
      (∀ v, A.access w v → v ∈ A.perfect → A.wills v ∈ optionalGiftMenu) ∧
      w ∈ A.frame.box A.perfect ∧
      Necessarily A.access w (fun v => A.outcome v = A.wills v) ∧
      Necessarily A.access w (fun v => A.outcome v ≠ none) ∧
      ¬ Possibly A.access w (fun v => A.wills v = none) ∧
      ¬ CreativeFreedom A w (· ∈ optionalGiftMenu) := by
  have absent : ¬ Possibly (lovingChoice (fun _ => some ())).access w
      (fun v => (lovingChoice (fun _ => some ())).wills v = none) := by
    rintro ⟨v, _, impossible⟩
    exact (Option.some_ne_none ()) impossible
  refine ⟨by simp [optionalGiftMenu], fun _ _ _ => by simp [lovingChoice, optionalGiftMenu],
    fun _ _ => mutual_love_of_distinct_poles, fun _ _ => rfl,
    fun _ _ => Option.some_ne_none _, absent, fun laws => ?_⟩
  exact absent (laws.realizable none (by simp [optionalGiftMenu]))

/-- The giver sustains a recipient in the series based at `actual` when the gift
is realized there or at an accessible world. Existence itself is world-indexed. -/
def CreativeAgency.recipientGrounding (A : CreativeAgency World Gift) (actual : World) :
    GroundingFrame World (Unit ⊕ Gift) where
  actual := actual
  existsAt w
    | .inl _ => True
    | .inr g => A.outcome w = some g
  sustains
    | .inl _, .inr g => A.outcome actual = some g ∨ actual ∈ A.frame.dia {v | A.outcome v = some g}
    | _, _ => False

theorem recipient_mem_derivative_iff (g : Gift) :
    Sum.inr g ∈ DerivativeSeries (A.recipientGrounding w) ↔
      A.outcome w = some g ∨ w ∈ A.frame.dia {v | A.outcome v = some g} := by
  constructor
  · rintro ⟨giver | other, edge⟩
    · exact edge
    · exact edge.elim
  · exact fun realized => ⟨.inl (), realized⟩

theorem recipient_not_mem_of_never_realized (g : Gift) (absent : ∀ v, A.outcome v ≠ some g) :
    Sum.inr g ∉ DerivativeSeries (A.recipientGrounding w) := by
  intro member
  rcases (recipient_mem_derivative_iff A w g).mp member with actual | ⟨v, _, realized⟩
  · exact absent w actual
  · exact absent v realized

theorem recipientGrounding_adequate : GroundingAdequacy (A.recipientGrounding w) := by
  constructor
  · rintro (giver | gift) ⟨present, v, absent⟩
    · exact (absent trivial).elim
    · exact ⟨.inl (), Or.inl present⟩
  · rintro (giver | gift) (other | recipient) edge v _
    all_goals first | exact trivial | exact False.elim edge

/-- The same modal existence facts permit a rival without any sustaining edges. -/
theorem recipient_contingency_leaves_dependence_open :
    let received := (lovingChoice optionalGift).recipientGrounding true
    let brute := { received with sustains := fun _ _ => False }
    received.actual = brute.actual ∧ received.existsAt = brute.existsAt ∧
    Contingent received (.inr ()) ∧ Contingent brute (.inr ()) ∧
    DependsOn received (.inr ()) (.inl ()) ∧ (∀ y, ¬ DependsOn brute (.inr ()) y) ∧
    GroundingAdequacy received ∧ ¬ GroundingAdequacy brute := by
  intro received brute
  have contingent : Contingent received (.inr ()) := ⟨rfl, false, fun h => (Option.some_ne_none ()) h.symm⟩
  exact ⟨rfl, rfl, contingent, contingent, Or.inl rfl, fun _ => id,
    recipientGrounding_adequate _ _, fun law => by
      obtain ⟨_, edge⟩ := law.explains (.inr ()) contingent
      exact edge⟩

/-- In one model a contingent recipient has a self-existent source. The fixed
action agrees across poles, varies across worlds, and distinguishes natures
at a fixed world. Universal access preserves the alternative to giving. -/
theorem free_creation_from_shared_nature :
    let A := lovingChoice optionalGift
    let F := A.recipientGrounding true
    GroundingAdequacy F ∧ SelfExistentGround F (.inl ()) ∧ Contingent F (.inr ()) ∧
    DependsOn F (.inr ()) (.inl ()) ∧ personalOrigins.DistinctPoles ∧
    (∀ p w, giftAction (sharedAtomicNature.nature p) w = A.outcome w) ∧
    (∀ p, giftAction (sharedAtomicNature.nature p) true ≠ giftAction {false} true) ∧
    A.outcome false ≠ A.outcome true ∧ Equivalence A.frame.access ∧
    ¬ (∀ P : Set Bool, P ⊆ A.frame.box P) := by
  refine ⟨recipientGrounding_adequate _ _, ⟨fun _ => trivial, fun y => by cases y <;> exact id⟩,
    ⟨rfl, false, fun h => (Option.some_ne_none ()) h.symm⟩, Or.inl rfl, personalOrigins_distinct, ?_,
    fun p => (shared_action_depends_on_nature p).2, fun h => (Option.some_ne_none ()) h.symm,
    KripkeFrame.twoWorld_equivalence, ?_⟩
  · intro p w
    cases w with
    | false => exact (shared_action_varies_with_request p p).2
    | true => exact (shared_action_varies_with_request p p).1
  · intro collapse
    exact Bool.noConfusion (KripkeFrame.twoWorld.collapse_iff.mp collapse true false trivial)

end ModalCreation

section Particularity

universe u

export DDF.Foundations.ModalAndOntology
  (QualitativeIso qualitativeSetoid QualitativeProfile qualitativeView qualitativeView_eq_iff
   qualitative_factorization_iff qualitative_maxima_agree ContainsObservation)

open CategoryTheory in
/-- Preserving observations is precisely an isomorphism over the observation type. -/
def qualitativeIsoEquivOverIso {B C O : Type u} (left : B → O) (right : C → O) :
    QualitativeIso left right ≃ (Over.mk (TypeCat.ofHom left) ≅ Over.mk (TypeCat.ofHom right)) where
  toFun e := Over.isoMk e.val.toIso (by ext x; exact e.property x)
  invFun i := ⟨((Over.forget O).mapIso i).toEquiv,
    fun x => ConcreteCategory.congr_hom (Over.w i.hom) x⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv _ := Iso.ext (Over.OverMorphism.ext rfl)

variable {Bearer Observation Value : Type*}

inductive Condition
  | injured
  | painless
  deriving DecidableEq

variable [DecidableEq Bearer]

/-- One surviving bearer, with no occupant at the other possible identities. -/
def singleBearer (owner : Bearer) (quality : Observation) (b : Bearer) : Option Observation :=
  if b = owner then some quality else none

theorem singleBearer_ne_of_distinct {a b : Bearer} (distinct : a ≠ b) (quality : Observation) :
    singleBearer a quality ≠ singleBearer b quality := by
  intro same
  have atOriginal := congrFun same a
  simp [singleBearer, distinct] at atOriginal

def singleBearerIso (a b : Bearer) (quality : Observation) :
    QualitativeIso (singleBearer a quality) (singleBearer b quality) := by
  let swap := Equiv.swap a b
  refine ⟨swap, fun x => ?_⟩
  have hit : swap x = b ↔ x = a := by
    have sends : swap a = b := Equiv.swap_apply_left a b
    rw [← sends, swap.injective.eq_iff]
  simp only [singleBearer, hit]

def Restores (b : Bearer) (before after : Bearer → Option Condition) : Prop :=
  before b = some .injured ∧ after b = some .painless

/-- If healing is a feasible maximizer, replacement also maximizes exactly
when the menu includes it. Recovery of the original bearer separates them. -/
theorem healing_and_replacement {a b : Bearer} (distinct : a ≠ b) [Preorder Value]
    (score : QualitativeProfile Bearer (Option Condition) → Value)
    (menu : Set (Bearer → Option Condition)) :
    let past := singleBearer a Condition.injured
    let healed := singleBearer a Condition.painless
    let replaced := singleBearer b Condition.painless
    score (qualitativeView healed) = score (qualitativeView replaced) ∧
    (healed ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu healed →
      ((replaced ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu replaced) ↔ replaced ∈ menu)) ∧
    Restores a past healed ∧ ¬ Restores a past replaced := by
  have iso := singleBearerIso a b Condition.painless
  have tie := qualitative_maxima_agree score menu iso
  exact ⟨congrArg score (qualitativeView_eq_iff.mpr ⟨iso⟩),
    fun winner => ⟨And.left, fun member => ⟨member, tie.mp winner.2⟩⟩,
    by simp [Restores, singleBearer], by simp [Restores, singleBearer, distinct]⟩

/-- With healing as the only feasible outcome, replacement matches its score
and satisfies the score bound even though the menu excludes it. -/
theorem singleton_healing_excludes_replacement {a b : Bearer} (distinct : a ≠ b) [Preorder Value]
    (score : QualitativeProfile Bearer (Option Condition) → Value) :
    let healed := singleBearer a Condition.painless
    let replaced := singleBearer b Condition.painless
    let menu := ({healed} : Set (Bearer → Option Condition))
    (healed ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu healed) ∧
    replaced ∉ menu ∧ IsMaxOn (score ∘ qualitativeView) menu replaced := by
  intro healed replaced menu
  have optimal : IsMaxOn (score ∘ qualitativeView) menu healed := by
    exact isMaxOn_iff.mpr fun _ member => (Set.mem_singleton_iff.mp member) ▸ le_rfl
  exact ⟨⟨Set.mem_singleton _, optimal⟩,
    fun member => singleBearer_ne_of_distinct distinct _ (Set.mem_singleton_iff.mp member).symm,
    (qualitative_maxima_agree score menu (singleBearerIso a b .painless)).mp optimal⟩

/-- Every qualitative score attains its maximum at both members of this menu. -/
theorem recovery_menu_maximizers (a b : Bearer) [Preorder Value]
    (score : QualitativeProfile Bearer (Option Condition) → Value) :
    let healed := singleBearer a Condition.painless
    let replaced := singleBearer b Condition.painless
    let menu : Set (Bearer → Option Condition) := {healed, replaced}
    ∀ x, (x ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu x) ↔ x = healed ∨ x = replaced := by
  intro healed replaced menu
  have tie : (score ∘ qualitativeView) healed = (score ∘ qualitativeView) replaced :=
    congrArg score (qualitativeView_eq_iff.mpr ⟨singleBearerIso a b Condition.painless⟩)
  have maximal : IsMaxOn (score ∘ qualitativeView) menu healed := by
    apply isMaxOn_iff.mpr
    rintro y (rfl | hy)
    · exact le_rfl
    · exact (show y = replaced from hy) ▸ tie.ge
  intro x
  constructor
  · exact fun winner => winner.1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, maximal⟩
    · exact ⟨Or.inr rfl, (qualitative_maxima_agree score menu (singleBearerIso a b .painless)).mp maximal⟩

/-- On the feasible pair itself, no qualitative objective has a unique maximizer. -/
theorem recovery_menu_has_no_unique_maximizer {a b : Bearer} (distinct : a ≠ b)
    [Preorder Value] (score : QualitativeProfile Bearer (Option Condition) → Value) :
    let healed := singleBearer a Condition.painless
    let replaced := singleBearer b Condition.painless
    let menu : Set (Bearer → Option Condition) := {healed, replaced}
    ¬ ∃! x, x ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu x := by
  dsimp only
  rintro ⟨winner, _, unique⟩
  have healed := unique _ ((recovery_menu_maximizers a b score _).mpr (Or.inl rfl))
  have replaced := unique _ ((recovery_menu_maximizers a b score _).mpr (Or.inr rfl))
  exact singleBearer_ne_of_distinct distinct _ (healed.trans replaced.symm)

/-- A nonconstant endpoint evaluator detects relief and makes both painless
outcomes maxima, even against the entire space of alternative populations. -/
theorem painless_presence_has_tied_maxima (a b : Bearer) (distinct : a ≠ b) :
    let score := ContainsObservation (S := Bearer) (some Condition.painless)
    let menu := (Set.univ : Set (Bearer → Option Condition))
    let past := singleBearer a Condition.injured
    let healed := singleBearer a Condition.painless
    let replaced := singleBearer b Condition.painless
    healed ≠ replaced ∧ ¬ score (qualitativeView past) ∧ score (qualitativeView healed) ∧
    score (qualitativeView replaced) ∧
    (healed ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu healed) ∧
    (replaced ∈ menu ∧ IsMaxOn (score ∘ qualitativeView) menu replaced) := by
  have present (x : Bearer) : ContainsObservation (some Condition.painless)
      (qualitativeView (singleBearer x Condition.painless)) := ⟨x, by simp [singleBearer]⟩
  refine ⟨singleBearer_ne_of_distinct distinct _, ?_, present a, present b,
    ⟨Set.mem_univ _, isMaxOn_iff.mpr (fun _ _ _ => present a)⟩,
    ⟨Set.mem_univ _, isMaxOn_iff.mpr (fun _ _ _ => present b)⟩⟩
  rintro ⟨x, hx⟩
  by_cases h : x = a <;> simp [singleBearer, h] at hx

/-- At a fixed past, a promise to the original bearer cannot factor through the
unlabelled endpoint, regardless of how sophisticated its assessor is. -/
theorem restoration_has_no_endpoint_factor {a b : Bearer} (distinct : a ≠ b) :
    ¬ ∃ f : QualitativeProfile Bearer (Option Condition) → Prop,
      ∀ after, f (qualitativeView after) ↔ Restores a (singleBearer a .injured) after := by
  rintro ⟨f, correct⟩
  have tie := congrArg f (qualitativeView_eq_iff.mpr ⟨singleBearerIso a b Condition.painless⟩)
  have healed := (correct (singleBearer a .painless)).mpr (by simp [Restores, singleBearer])
  have replaced := (correct (singleBearer b .painless)).mp (tie ▸ healed)
  simp [Restores, singleBearer, distinct] at replaced

/-- A single relabeling of a whole history must respect both times. The
existence of an injured-then-painless life already separates these histories. -/
theorem recovery_histories_are_distinguishable {a b : Bearer} (distinct : a ≠ b) :
    let history (survivor x : Bearer) :=
      (singleBearer a Condition.injured x, singleBearer survivor Condition.painless x)
    qualitativeView (history a) ≠ qualitativeView (history b) := by
  dsimp only
  intro same
  let observation := (some Condition.injured, some Condition.painless)
  have recovered : ContainsObservation observation (qualitativeView
      (fun x => (singleBearer a Condition.injured x, singleBearer a Condition.painless x))) :=
    ⟨a, by simp [observation, singleBearer]⟩
  rw [same] at recovered
  obtain ⟨x, hx⟩ := recovered
  by_cases h : x = a
  · subst x
    simp [observation, singleBearer, distinct] at hx
  · simp [observation, singleBearer, h] at hx

end Particularity

end DDF.Reality.GroundAndContingency
