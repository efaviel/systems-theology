import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Positivity, rigidity, and modal collapse

Following Christoph Benzmüller's analysis (doi:10.1007/s11787-026-00432-7),
positivity takes an intensional property as its argument. At each world its
truth depends on membership of the local extension in a filter of sets of
individuals. The domain of properties is full. In particular, every proposition
on worlds gives a property independent of the individual.

The finite model interprets the contingent atom by existence of a particular
dependent in a grounding hierarchy. The quantifiers range over a fixed type of
possible individuals. Existence at a world is a separate predicate on that type.
Necessary existence below means that this predicate holds throughout the
accessible worlds.
-/

namespace DDF.Interop.BenzmuellerModalUltrafilter

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.GroundAndContingency

universe u v t

variable {W : Type u} {E : Type v}

/-- An intensional property assigns a predicate on individuals to each world. -/
abbrev Property (W : Type u) (E : Type v) := W → E → Prop

/-- An individual-independent property can still distinguish worlds. -/
def liftProposition (q : Set W) : Property W E := fun w _ => w ∈ q

/-- Mathlib filters supply truth, upward closure, and binary intersection at
each world. Properness and maximality are expressed by separate hypotheses. -/
structure PositivityFilter (W : Type u) (E : Type v) where
  fiber : W → Filter E

namespace PositivityFilter

variable (P : PositivityFilter W E)

def Positive (w : W) (X : Property W E) : Prop := {x | X w x} ∈ P.fiber w

/-- In Mathlib's reverse inclusion order, an atom is a maximal proper filter. -/
def IsModalUltrafilter : Prop := ∀ w, IsAtom (P.fiber w)

/-- A proposed principal generator tests the entire intensional language. -/
def GeneratesAt (w : W) (g : E) : Prop :=
  ∀ X : Property W E, P.Positive w X ↔ X w g

/-- One individual generates a modal ultrafilter at every world. -/
def IsPrincipalModalUltrafilter (g : E) : Prop :=
  P.IsModalUltrafilter ∧ ∀ w, P.GeneratesAt w g

/-- An individual is Godlike at a world if it has every positive property there. -/
def Godlike (w : W) (g : E) : Prop := ∀ X : Property W E, P.Positive w X → X w g

/-- The local interpretation of positivity as a bundled Mathlib ultrafilter. -/
def ultrafilterAt (hU : P.IsModalUltrafilter) (w : W) : Ultrafilter E :=
  Ultrafilter.ofAtom (P.fiber w) (hU w)

/-- Positivity decides complements exclusively, even when the property varies by world. -/
theorem positive_compl_iff (hU : P.IsModalUltrafilter) (w : W) (X : Property W E) :
    P.Positive w (fun v x => ¬ X v x) ↔ ¬ P.Positive w X := by
  change {x | X w x}ᶜ ∈ P.ultrafilterAt hU w ↔ {x | X w x} ∉ P.ultrafilterAt hU w
  exact Ultrafilter.compl_mem_iff_notMem

/-- Testing every intension at an individual characterizes a point filter. -/
theorem generatesAt_iff_fiber_eq_pure (w : W) (g : E) :
    P.GeneratesAt w g ↔ P.fiber w = pure g := by
  constructor
  · intro h
    exact Filter.ext fun s => h (fun _ x => x ∈ s)
  · intro h X
    change {x | X w x} ∈ P.fiber w ↔ X w g
    simp only [h, Filter.mem_pure, Set.mem_ofPred_eq]

/-- A Godlike individual's point filter refines the positive filter.
Maximality identifies the two, so the individual also generates positivity. -/
theorem godlike_iff_generatesAt (hU : P.IsModalUltrafilter) (w : W) (g : E) :
    P.Godlike w g ↔ P.GeneratesAt w g := by
  constructor
  · intro hg
    have hle : (pure g : Filter E) ≤ P.fiber w :=
      fun s hs => hg (fun _ x => x ∈ s) hs
    exact (P.generatesAt_iff_fiber_eq_pure w g).mpr
      ((P.ultrafilterAt hU w).unique hle).symm
  · exact fun h X => (h X).mp

/-- Distinct individuals are separated by their singleton properties. -/
theorem godlike_unique (hU : P.IsModalUltrafilter) {w : W} {x y : E}
    (hx : P.Godlike w x) (hy : P.Godlike w y) : x = y := by
  have eqPure (g : E) (hg : P.Godlike w g) : P.fiber w = pure g :=
    (P.generatesAt_iff_fiber_eq_pure w g).mp ((P.godlike_iff_generatesAt hU w g).mp hg)
  exact Filter.pure_injective ((eqPure x hx).symm.trans (eqPure y hy))

/-- Finite domains force each local ultrafilter to have a unique Godlike individual.
The witness obtained this way may depend on the world. -/
theorem existsUnique_godlike_of_finite [Finite E] (hU : P.IsModalUltrafilter) (w : W) :
    ∃! g, P.Godlike w g := by
  obtain ⟨g, hg⟩ := Ultrafilter.eq_pure_of_finite (P.ultrafilterAt hU w)
  have gen := (P.generatesAt_iff_fiber_eq_pure w g).mpr (congrArg Ultrafilter.toFilter hg)
  have god := (P.godlike_iff_generatesAt hU w g).mpr gen
  exact ⟨g, god, fun _ h => P.godlike_unique hU h god⟩

/-- Godlikeness generates exactly the positive properties when a generator exists. -/
theorem positive_iff_all_godlike {w : W} {g : E} (gen : P.GeneratesAt w g)
    (X : Property W E) : P.Positive w X ↔ ∀ x, P.Godlike w x → X w x :=
  ⟨fun h _ hx => hx X h, fun h => (gen X).mpr (h g (fun Y => (gen Y).mp))⟩

/-- A principal fiber is closed under conjunctions indexed by an arbitrary type. -/
theorem positive_forall_iff {w : W} {g : E} (gen : P.GeneratesAt w g)
    {ι : Type t} (X : ι → Property W E) :
    P.Positive w (fun v x => ∀ i, X i v x) ↔ ∀ i, P.Positive w (X i) := by
  rw [gen]
  exact forall_congr' fun i => (gen (X i)).symm

/-- Closure under the conjunction of any set of locally positive intensions. -/
def ClosedUnderConjunctionsAt (w : W) : Prop :=
  ∀ S : Set (Property W E), (∀ X ∈ S, P.Positive w X) →
    P.Positive w (fun v x => ∀ X ∈ S, X v x)

/-- In an arbitrary domain, closure under all conjunctions precisely
characterizes point generation. Intersecting all positive properties produces
a positive property whose extension consists of the Godlike individuals. -/
theorem exists_generator_iff_conjunctions (hU : P.IsModalUltrafilter) (w : W) :
    (∃ g, P.GeneratesAt w g) ↔ P.ClosedUnderConjunctionsAt w := by
  constructor
  · rintro ⟨g, gen⟩ S allPos
    exact (gen _).mpr (fun X hX => (gen X).mp (allPos X hX))
  · intro closed
    let S : Set (Property W E) := {X | P.Positive w X}
    have pos := closed S (fun _ hX => hX)
    have common : {g | ∀ X ∈ S, X w g} ∈ P.ultrafilterAt hU w := pos
    obtain ⟨g, hg⟩ := Ultrafilter.nonempty_of_mem common
    exact ⟨g, (P.godlike_iff_generatesAt hU w g).mp hg⟩

/-- A proper filter reads a lifted proposition as its truth value at this world. -/
theorem positive_lift_iff (w : W) (proper : (P.fiber w).NeBot) (q : Set W) :
    P.Positive w (liftProposition q) ↔ w ∈ q := by
  exact @Filter.eventually_const E (P.fiber w) proper (w ∈ q)

/-- The same individual may generate different judgments on the same intension. -/
def principal (g : E) : PositivityFilter W E := ⟨fun _ => pure g⟩

theorem principal_isPrincipalModalUltrafilter (g : E) :
    (principal (W := W) g).IsPrincipalModalUltrafilter g :=
  ⟨fun _ => Filter.isAtom_pure, fun _ _ => Iff.rfl⟩

end PositivityFilter

/-- Global validity of the schema taking each truth to its necessity. -/
def ModalCollapse (F : KripkeFrame W) : Prop := ∀ q : Set W, q ⊆ F.box q

/-- A positive intension stays positive as one passes to any accessible world. -/
def PositivityRigid (F : KripkeFrame W) (P : PositivityFilter W E) : Prop :=
  ∀ (X : Property W E), {w | P.Positive w X} ⊆ F.box {w | P.Positive w X}

/-- Full comprehension embeds all propositions into positivity even for proper
filters. Persistence can therefore be tested on individual-independent properties. -/
theorem modal_collapse_iff_rigidity_of_proper (F : KripkeFrame W) (P : PositivityFilter W E)
    (proper : ∀ w, (P.fiber w).NeBot) : ModalCollapse F ↔ PositivityRigid F P := by
  constructor
  · exact fun collapse X => collapse {w | P.Positive w X}
  · intro rigid q w hw v hwv
    have pos := (P.positive_lift_iff w (proper w) q).mpr hw
    exact (P.positive_lift_iff v (proper v) q).mp (rigid (liftProposition q) pos v hwv)

/-- Collapse and rigidity coincide for a modal ultrafilter on an arbitrary frame. -/
theorem modal_collapse_iff_positivity_rigidity (F : KripkeFrame W) (P : PositivityFilter W E)
    (hU : P.IsModalUltrafilter) : ModalCollapse F ↔ PositivityRigid F P :=
  modal_collapse_iff_rigidity_of_proper F P (fun w => ⟨(hU w).1⟩)

/-- Rigidity permits exactly those edges whose endpoints coincide. Reflexivity
is unnecessary, so a dead end satisfies the condition vacuously. -/
theorem positivity_rigid_iff_access_le_eq (F : KripkeFrame W) (P : PositivityFilter W E)
    (hU : P.IsModalUltrafilter) : PositivityRigid F P ↔ F.access ≤ Eq :=
  (modal_collapse_iff_positivity_rigidity F P hU).symm.trans F.collapse_iff

/-- De re necessary existence of a specified possible individual. -/
def NecessarilyExists (F : KripkeFrame W) (existsAt : Property W E) (w : W) (x : E) : Prop :=
  w ∈ F.box {v | existsAt v x}

/-- With arbitrary conjunctions and positive existence at each world, every
world necessarily contains exactly one existing Godlike individual. The
quantifier inside the box allows the individual to vary between worlds. -/
theorem necessarily_existsUnique_godlike (F : KripkeFrame W) (P : PositivityFilter W E)
    (existsAt : Property W E) (hU : P.IsModalUltrafilter)
    (closed : ∀ w, P.ClosedUnderConjunctionsAt w) (present : ∀ w, P.Positive w existsAt)
    (w : W) : w ∈ F.box {v | ∃! x, existsAt v x ∧ P.Godlike v x} := by
  intro v _
  obtain ⟨g, gen⟩ := (P.exists_generator_iff_conjunctions hU v).mpr (closed v)
  have god := (P.godlike_iff_generatesAt hU v g).mpr gen
  exact ⟨g, ⟨(gen existsAt).mp (present v), god⟩, fun _ hx => P.godlike_unique hU hx.2 god⟩

/-- Local entailment among existing individuals preserves positivity exactly
when the filter contains the set of existing individuals. -/
theorem positive_existence_iff_local_entailment (P : PositivityFilter W E)
    (existsAt : Property W E) (w : W) :
    P.Positive w existsAt ↔ ∀ X Y : Property W E,
      (∀ x, existsAt w x → X w x → Y w x) → P.Positive w X → P.Positive w Y := by
  constructor
  · intro present X Y entails hx
    exact Filter.mem_of_superset (Filter.inter_mem present hx)
      (fun x h => entails x h.1 h.2)
  · intro mono
    exact mono (fun _ _ => True) existsAt (fun _ hx _ => hx) Filter.univ_mem

/-- On a reflexive world, necessary entailment can be applied at the world itself. -/
theorem positive_of_necessary_entailment (F : KripkeFrame W) (P : PositivityFilter W E)
    {existsAt : Property W E} {w : W} (self : F.access w w)
    (present : P.Positive w existsAt) {X Y : Property W E}
    (entails : w ∈ F.box {v | ∀ x, existsAt v x → X v x → Y v x})
    (hx : P.Positive w X) : P.Positive w Y :=
  (positive_existence_iff_local_entailment P existsAt w).mp present X Y (entails w self) hx

section FiniteHierarchy

/-- Both worlds quantify over the three individuals in the grounding hierarchy. -/
def hierarchyPositivity : PositivityFilter Bool (Fin 3) := .principal 0

/-- The atomic sentence asserting that the dependent at level two exists. -/
def createdAtom : Set Bool := existenceSet finiteHierarchy 2

/-- The hierarchy validates both conjunction closure and necessary entailment
with quantification restricted to the individuals existing at each world. -/
theorem hierarchy_conjunctions_and_entailment (w : Bool) :
    hierarchyPositivity.ClosedUnderConjunctionsAt w ∧
    ∀ X Y : Property Bool (Fin 3), w ∈ KripkeFrame.twoWorld.box
      {v | ∀ x, finiteHierarchy.existsAt v x → X v x → Y v x} →
      hierarchyPositivity.Positive w X → hierarchyPositivity.Positive w Y := by
  have h := PositivityFilter.principal_isPrincipalModalUltrafilter (W := Bool) (0 : Fin 3)
  have present : hierarchyPositivity.Positive w finiteHierarchy.existsAt :=
    (h.2 w _).mpr (Or.inr rfl)
  exact ⟨(hierarchyPositivity.exists_generator_iff_conjunctions h.1 w).mp ⟨0, h.2 w⟩,
    fun _ _ => positive_of_necessary_entailment KripkeFrame.twoWorld hierarchyPositivity
      trivial present⟩

/-- Actuality and the alternative have opposite valuations of the created atom. -/
theorem mem_createdAtom_iff (w : Bool) : w ∈ createdAtom ↔ w = true := by
  change (w = true ∨ (2 : Fin 3) = 0) ↔ w = true
  exact or_iff_left (by decide)

/-- The named dependent is absent at a particular accessible alternative. -/
theorem createdAtom_counterexample :
    finiteHierarchy.actual ∈ createdAtom ∧
      finiteHierarchy.actual ∈ KripkeFrame.twoWorld.dia createdAtomᶜ ∧
      finiteHierarchy.actual ∉ KripkeFrame.twoWorld.box createdAtom := by
  have absent : false ∉ createdAtom := fun h => Bool.noConfusion ((mem_createdAtom_iff false).mp h)
  exact ⟨(mem_createdAtom_iff true).mpr rfl, ⟨false, trivial, absent⟩,
    fun necessary => absent (necessary false trivial)⟩

/-- Every Godlike individual in either world is the named root. -/
theorem hierarchy_godlike_iff (w : Bool) (x : Fin 3) : hierarchyPositivity.Godlike w x ↔ x = 0 := by
  have h := PositivityFilter.principal_isPrincipalModalUltrafilter (W := Bool) (0 : Fin 3)
  have root := (hierarchyPositivity.godlike_iff_generatesAt h.1 w 0).mpr (h.2 w)
  exact ⟨fun hx => hierarchyPositivity.godlike_unique h.1 hx root, fun hx => hx ▸ root⟩

/-- Inspecting existence in the alternative world singles out the permanent individual. -/
theorem hierarchy_necessarilyExists_iff (w : Bool) (x : Fin 3) :
    NecessarilyExists KripkeFrame.twoWorld finiteHierarchy.existsAt w x ↔ x = 0 := by
  constructor
  · intro h
    have atFalse : false = true ∨ x = 0 := h false trivial
    exact atFalse.resolve_left (by decide)
  · rintro rfl v _
    exact Or.inr rfl

/-- The division into permanent and contingent individuals is exhaustive in this hierarchy. -/
theorem hierarchy_contingent_iff (x : Fin 3) : Contingent finiteHierarchy x ↔ x ≠ 0 := by
  constructor
  · rintro ⟨_, v, absent⟩ rfl
    exact absent (Or.inr rfl)
  · intro hx
    exact ⟨Or.inl rfl, false, fun h => hx (h.resolve_left (by decide))⟩

/-- For the lifted atom the positive verdict itself changes across one S5 edge. -/
theorem hierarchy_positivity_changes :
    hierarchyPositivity.Positive true (liftProposition createdAtom) ∧
      ¬ hierarchyPositivity.Positive false (liftProposition createdAtom) := by
  exact ⟨(mem_createdAtom_iff true).mpr rfl,
    fun h => Bool.noConfusion ((mem_createdAtom_iff false).mp h)⟩

/-- A two-world S5 countermodel with a fixed principal generator and a grounded
atomic witness to failure of collapse. The unique individual exists and is
Godlike throughout every world's accessible alternatives. -/
theorem s5_godlike_contingent_atom_model :
    Equivalence KripkeFrame.twoWorld.access ∧
    hierarchyPositivity.IsPrincipalModalUltrafilter 0 ∧
    (∀ w : Bool, ∃! x : Fin 3, w ∈ KripkeFrame.twoWorld.box
      {v | finiteHierarchy.existsAt v x ∧ hierarchyPositivity.Godlike v x}) ∧
    (finiteHierarchy.actual ∈ createdAtom ∧
      finiteHierarchy.actual ∉ KripkeFrame.twoWorld.box createdAtom) ∧
    ¬ PositivityRigid KripkeFrame.twoWorld hierarchyPositivity ∧
    ¬ ModalCollapse KripkeFrame.twoWorld := by
  obtain ⟨actual, _, fails⟩ := createdAtom_counterexample
  refine ⟨KripkeFrame.twoWorld_equivalence, PositivityFilter.principal_isPrincipalModalUltrafilter 0,
    ?_, ⟨actual, fails⟩, ?_, fun collapse => fails (collapse createdAtom actual)⟩
  · intro w
    refine ⟨0, fun v _ => ⟨Or.inr rfl, (hierarchy_godlike_iff v 0).mpr rfl⟩, ?_⟩
    exact fun x hx => (hierarchy_godlike_iff w x).mp (hx w trivial).2
  · intro rigid
    exact hierarchy_positivity_changes.2
      (rigid (liftProposition createdAtom) hierarchy_positivity_changes.1 false trivial)

/-- The same point is characterized by Godlikeness, necessary existence, and
being an independent ground. Every contingent is sustained by a nonempty path
from that point. In particular, level two has a mediated dependence on it. -/
theorem finiteHierarchy_grounding_compatibility :
    GroundingAdequacy finiteHierarchy ∧ WellFounded finiteHierarchy.sustains ∧
    (∀ w x, (hierarchyPositivity.Godlike w x ↔
      NecessarilyExists KripkeFrame.twoWorld finiteHierarchy.existsAt w x) ∧
      (hierarchyPositivity.Godlike w x ↔ SelfExistentGround finiteHierarchy x)) ∧
    (∀ x, Contingent finiteHierarchy x → Relation.TransGen finiteHierarchy.sustains 0 x) ∧
    contingentAt KripkeFrame.twoWorld finiteHierarchy finiteHierarchy.actual 2 ∧
    DependsOn finiteHierarchy 2 1 ∧ DependsOn finiteHierarchy 1 0 ∧
    ¬ DependsOn finiteHierarchy 2 0 := by
  obtain ⟨law, wf, contingent, root, _, indirect⟩ := finiteHierarchy_grounding
  have root_iff (x : Fin 3) : SelfExistentGround finiteHierarchy x ↔ x = 0 := by
    constructor
    · intro h
      exact (hierarchy_necessarilyExists_iff true x).mp (fun v _ => h.1 v)
    · rintro rfl
      exact root
  refine ⟨law, wf, fun w x => ⟨(hierarchy_godlike_iff w x).trans
    (hierarchy_necessarilyExists_iff w x).symm, (hierarchy_godlike_iff w x).trans (root_iff x).symm⟩,
    ?_, (contingent_iff_universal_contingentAt finiteHierarchy 2).mp contingent, rfl, rfl, indirect⟩
  intro x hx
  obtain ⟨g, hg, path⟩ := contingent_reaches_ground finiteHierarchy law wf hx
  exact (root_iff g).mp hg ▸ path

end FiniteHierarchy

end DDF.Interop.BenzmuellerModalUltrafilter
