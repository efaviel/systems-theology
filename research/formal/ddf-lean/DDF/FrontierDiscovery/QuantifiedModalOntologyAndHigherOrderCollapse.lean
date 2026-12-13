import DDF.Interop.BenzmuellerModalUltrafilter
import DDF.Interop.HigherOrderModalLogicQuantifiers
import DDF.Meta.ModalCollapseMasterTaxonomy
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

/-!
# Exact profiles of actualist domains and intensional positivity

A model has a designated world and an ultrafilter at each world supported on
the individuals actual there. Positivity takes every world-dependent property
as an argument. Rigidity transports judgments on the same intension along an
edge. Maximality makes positivity decide every property against its complement.
Full comprehension includes every proposition as an individual-independent
property, so even a proper filter detects changes of world under rigidity.

The switches record truth values, so a false switch requires a counterexample.
Accessibility is directed. The finite witnesses even have reflexive, transitive,
antisymmetric accessibility. Necessary creation means persistence of each
existing individual. Contingent creation requires an actual witness of possible
absence. Neither predicate introduces a causal relation.
-/

namespace DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Interop.HigherOrderModalLogicQuantifiers (VaryingDomainFrame rigidIdentity)
open DDF.Interop.BenzmuellerModalUltrafilter
open DDF.Meta.ModalCollapseMasterTaxonomy (CreationModel)

universe u v

/-- Support on actuality makes positivity insensitive to the values of a
property on individuals absent at the evaluation world. -/
structure Model (W : Type u) (E : Type v) extends VaryingDomainFrame W E where
  actual : W
  positivity : PositivityFilter W E
  ultra : positivity.IsModalUltrafilter
  support : ∀ w, existsAt w ∈ positivity.fiber w

namespace Model

variable {W : Type u} {E : Type v} (M : Model W E)

/-- This translation counts every resident, including any common generator. -/
def creation : CreationModel W E := ⟨M.toKripkeFrame, M.existsAt⟩

/-- Count only residents distinct from `g`, on the same frame and domains. -/
def creaturesExcept (g : E) : CreationModel W {x : E // x ≠ g} :=
  ⟨M.toKripkeFrame, fun w => Subtype.val ⁻¹' M.existsAt w⟩

/-- Support in a proper filter supplies a resident at every successor. -/
theorem creation_l2 (w : W) : M.creation.L2 w := fun v _ =>
  Ultrafilter.nonempty_of_mem (f := M.positivity.ultrafilterAt M.ultra v) (M.support v)

theorem creation_not_l0 (w : W) : ¬ M.creation.L0 w :=
  fun h => M.creation.l0_excludes_l2 w h (M.creation_l2 w)

def DistinctEdge : Prop := ∃ w v, M.access w v ∧ w ≠ v

def Rigid : Prop := PositivityRigid M.toKripkeFrame M.positivity

/-- The actualist existential of identity can occur under the box with its
free individual fixed by the outer actualist universal. -/
def NecessaryCreation : Prop :=
  ∀ w, w ∈ M.allActual (fun x => M.box (M.exActual (rigidIdentity x)))

def ActualGodlike (w : W) (x : E) : Prop :=
  x ∈ M.existsAt w ∧ M.positivity.Godlike w x

def DeReGodlike (w : W) (x : E) : Prop :=
  M.ActualGodlike w x ∧ w ∈ M.box {v | M.ActualGodlike v x}

/-- One individual is Godlike at actuality and at each of its successors.
The actuality conjunct also applies when there are no successors. -/
def LocallyNecessaryGodlike : Prop := ∃! x, M.DeReGodlike M.actual x

/-- A single rigid designation works at every base world and its successors. -/
def UniqueNecessaryGodlike : Prop := ∃! x, ∀ w, M.DeReGodlike w x

def GodlikeWithContingentCreation : Prop :=
  M.UniqueNecessaryGodlike ∧ ∃ x, M.creation.ContingentCreature M.actual x

def OrderedAccess : Prop :=
  (∀ w, M.access w w) ∧ (∀ w v z, M.access w v → M.access v z → M.access w z) ∧
    (∀ w v, M.access w v → M.access v w → w = v)

theorem positive_congr_actual (w : W) (X Y : Property W E)
    (agree : ∀ x ∈ M.existsAt w, X w x ↔ Y w x) :
    M.positivity.Positive w X ↔ M.positivity.Positive w Y := by
  have mono := (positive_existence_iff_local_entailment M.positivity
    (fun v x => x ∈ M.existsAt v) w).mp (M.support w)
  exact ⟨mono X Y (fun x hx => (agree x hx).mp), mono Y X (fun x hx => (agree x hx).mpr)⟩

/-- This concerns arbitrary supported ultrafilters, including nonprincipal ones. -/
theorem collapse_iff_rigid : ModalCollapse M.toKripkeFrame ↔ M.Rigid :=
  modal_collapse_iff_positivity_rigidity _ _ M.ultra

theorem rigid_iff_no_distinct_edge : M.Rigid ↔ ¬ M.DistinctEdge := by
  rw [Rigid, positivity_rigid_iff_access_le_eq _ _ M.ultra]
  constructor
  · rintro diagonal ⟨w, v, edge, ne⟩
    exact ne (diagonal w v edge)
  · intro h w v edge
    by_contra ne
    exact h ⟨w, v, edge, ne⟩

theorem both_barcan_of_no_distinct_edge (h : ¬ M.DistinctEdge) :
    M.BarcanValid ∧ M.ConverseBarcanValid := by
  apply M.toVaryingDomainFrame.both_valid_iff.mpr
  intro w v edge
  have eq : w = v := by
    by_contra ne
    exact h ⟨w, v, edge, ne⟩
  exact congrArg M.existsAt eq

theorem necessary_creation_iff_converse_barcan :
    M.NecessaryCreation ↔ M.ConverseBarcanValid := by
  simp only [NecessaryCreation, M.toVaryingDomainFrame.exActual_identity]
  rw [M.toVaryingDomainFrame.converseBarcanValid_iff_expanding]
  exact ⟨fun h w v e x hx => h w x hx v e, fun h w x hx v e => h e hx⟩

theorem loss_iff_not_expanding :
    (∃ w x, M.creation.ContingentCreature w x) ↔ ¬ M.Expanding := by
  constructor
  · rintro ⟨_, _, here, _, edge, absent⟩ grows
    exact absent (grows edge here)
  · intro fails
    by_contra none
    apply fails
    intro w v edge x here
    by_contra absent
    exact none ⟨w, x, here, v, edge, absent⟩

theorem gain_iff_not_shrinking :
    (∃ w v, M.access w v ∧ ∃ x, x ∉ M.existsAt w ∧ x ∈ M.existsAt v) ↔
      ¬ M.Shrinking := by
  constructor
  · rintro ⟨_, _, edge, _, absent, there⟩ shrinks
    exact absent (shrinks edge there)
  · intro fails
    by_contra none
    apply fails
    intro w v edge x there
    by_contra absent
    exact none ⟨w, v, edge, x, absent, there⟩

/-- Support makes existence one of the positive properties at the world. -/
theorem actualGodlike_iff_generatesAt (w : W) (g : E) :
    M.ActualGodlike w g ↔ M.positivity.GeneratesAt w g := by
  constructor
  · exact fun h => (M.positivity.godlike_iff_generatesAt M.ultra w g).mp h.2
  · intro gen
    exact ⟨(gen (fun v x => x ∈ M.existsAt v)).mp (M.support w),
      (M.positivity.godlike_iff_generatesAt M.ultra w g).mpr gen⟩

theorem locally_necessary_of_unique_necessary (h : M.UniqueNecessaryGodlike) :
    M.LocallyNecessaryGodlike := by
  obtain ⟨g, hg, _⟩ := h
  exact ⟨g, hg M.actual, fun _ hx =>
    M.positivity.godlike_unique M.ultra hx.1.2 (hg M.actual).1.2⟩

/-- A global de re witness is exactly one principal generator shared by all fibers.
Support supplies its actual existence. The designated world supplies uniqueness. -/
theorem unique_necessary_iff_common_generator :
    M.UniqueNecessaryGodlike ↔ ∃ g, ∀ w, M.positivity.GeneratesAt w g := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨g, fun w => (M.actualGodlike_iff_generatesAt w g).mp (hg w).1⟩
  · rintro ⟨g, gen⟩
    have localGod (w : W) : M.ActualGodlike w g :=
      (M.actualGodlike_iff_generatesAt w g).mpr (gen w)
    exact ⟨g, fun w => ⟨localGod w, fun v _ => localGod v⟩,
      fun _ hx => M.positivity.godlike_unique M.ultra (hx M.actual).1.2 (localGod M.actual).2⟩

/-- Finiteness of the actual population suffices even for an infinite outer carrier. -/
theorem local_generator_of_finite (w : W) (small : (M.existsAt w).Finite) :
    ∃ g ∈ M.existsAt w, M.positivity.GeneratesAt w g := by
  obtain ⟨g, present, pureAt⟩ := Ultrafilter.eq_pure_of_finite_mem
    (f := M.positivity.ultrafilterAt M.ultra w) small (M.support w)
  exact ⟨g, present, (M.positivity.generatesAt_iff_fiber_eq_pure w g).mpr
    (congrArg Ultrafilter.toFilter pureAt)⟩

/-- Finiteness world by world supplies a necessary de dicto uniqueness verdict. -/
theorem boxed_unique_of_finite_populations (small : ∀ w, (M.existsAt w).Finite) (w : W) :
    w ∈ M.box {v | ∃! g, M.ActualGodlike v g} := by
  intro v _
  obtain ⟨g, here, gen⟩ := M.local_generator_of_finite v (small v)
  have god := (M.positivity.godlike_iff_generatesAt M.ultra v g).mpr gen
  exact ⟨g, ⟨here, god⟩, fun _ hp => M.positivity.godlike_unique M.ultra hp.2 god⟩

/-- One finite actual population suffices to turn equality of extensional
fibers into a common de re witness, even when other populations are infinite. -/
theorem unique_necessary_iff_equal_fibers (small : (M.existsAt M.actual).Finite) :
    M.UniqueNecessaryGodlike ↔ ∀ w, M.positivity.fiber w = M.positivity.fiber M.actual := by
  rw [M.unique_necessary_iff_common_generator]
  constructor
  · rintro ⟨g, gen⟩ w
    have pureAt (v : W) := (M.positivity.generatesAt_iff_fiber_eq_pure v g).mp (gen v)
    exact (pureAt w).trans (pureAt M.actual).symm
  · intro eq
    obtain ⟨g, _, gen⟩ := M.local_generator_of_finite M.actual small
    exact ⟨g, fun w => (M.positivity.generatesAt_iff_fiber_eq_pure w g).mpr
      ((eq w).trans ((M.positivity.generatesAt_iff_fiber_eq_pure M.actual g).mp gen))⟩

end Model

/-! ## Higher types

At each successor type, the actual extensions form the powerset of the
preceding domain. The Barcan schemata quantify over arbitrary world-dependent
predicates on the resulting type, at every finite rank.
-/

def ExtensionType (E : Type v) : Nat → Type v
  | 0 => E
  | n + 1 => Set (ExtensionType E n)

def extensionFrame {W : Type u} {E : Type v} (D : VaryingDomainFrame W E) :
    (n : Nat) → VaryingDomainFrame W (ExtensionType E n)
  | 0 => D
  | n + 1 => (extensionFrame D n).propertyFrame

theorem barcan_schemata_at_every_rank {W : Type u} {E : Type v}
    (D : VaryingDomainFrame W E) (n : Nat) :
    ((extensionFrame D n).ConverseBarcanValid ↔ D.Expanding) ∧
    ((extensionFrame D n).BarcanValid ↔ D.Shrinking) := by
  induction n with
  | zero => exact ⟨D.converseBarcanValid_iff_expanding, D.barcanValid_iff_shrinking⟩
  | succ n ih =>
    obtain ⟨barcan, converse⟩ := (extensionFrame D n).propertyFrame_correspondence
    exact ⟨converse.trans ih.1, barcan.trans ih.2⟩

/-- An intensional property can also be quantified as a whole function. Under
the local support convention it is actual at w when its extension there is
contained in the individual domain at w. -/
def intensionFrame {W : Type u} {E : Type v} (D : VaryingDomainFrame W E) :
    VaryingDomainFrame W (W → Set E) :=
  ⟨D.toKripkeFrame, fun w => {X | X w ⊆ D.existsAt w}⟩

/-- Off the diagonal a property can be empty at its source and contain any
chosen individual at its target. This recovers the entire target domain. -/
theorem intension_domain_inclusion {W : Type u} {E : Type v}
    (D : VaryingDomainFrame W E) (w v : W) :
    (intensionFrame D).existsAt w ⊆ (intensionFrame D).existsAt v ↔
      w = v ∨ D.existsAt v = Set.univ := by
  classical
  constructor
  · intro inc
    by_cases eq : w = v
    · exact Or.inl eq
    · right
      apply Set.eq_univ_of_forall
      intro x
      let X (t : W) : Set E := if t = v then {x} else ∅
      have here : X w ⊆ D.existsAt w := by simp [X, eq]
      have there : X v ⊆ D.existsAt v := inc (a := X) here
      exact there (by simp [X])
  · rintro (rfl | full)
    · exact Set.Subset.rfl
    · intro X _
      change X v ⊆ D.existsAt v
      rw [full]
      exact Set.subset_univ _

/-- The two schemata on locally supported intensions test opposite endpoints
of every strict edge. The extensional powerset tower instead tests inclusion. -/
theorem intension_barcan_criteria {W : Type u} {E : Type v} (D : VaryingDomainFrame W E) :
    ((intensionFrame D).ConverseBarcanValid ↔
      ∀ w v, D.access w v → w ≠ v → D.existsAt v = Set.univ) ∧
    ((intensionFrame D).BarcanValid ↔
      ∀ w v, D.access w v → w ≠ v → D.existsAt w = Set.univ) := by
  rw [(intensionFrame D).converseBarcanValid_iff_expanding,
    (intensionFrame D).barcanValid_iff_shrinking]
  constructor
  · constructor
    · exact fun h w v edge ne => ((intension_domain_inclusion D w v).mp (h edge)).resolve_left ne
    · intro h w v edge
      exact (intension_domain_inclusion D w v).mpr (or_iff_not_imp_left.mpr (h w v edge))
  · constructor
    · exact fun h w v edge ne => ((intension_domain_inclusion D v w).mp (h edge)).resolve_left ne.symm
    · intro h w v edge
      exact (intension_domain_inclusion D v w).mpr
        (or_iff_not_imp_left.mpr fun ne => h w v edge (fun eq => ne eq.symm))

structure Switches where
  rigid : Bool
  expands : Bool
  shrinks : Bool
  distinct : Bool
  deriving DecidableEq, Fintype, Repr

namespace Switches

/-- Each switch specifies both its positive and its negative case. -/
structure Realized (s : Switches) {W : Type u} {E : Type v} (M : Model W E) : Prop where
  rigidity : M.Rigid ↔ s.rigid = true
  expansion : M.Expanding ↔ s.expands = true
  shrinkage : M.Shrinking ↔ s.shrinks = true
  edge : M.DistinctEdge ↔ s.distinct = true

def Admissible (s : Switches) : Prop :=
  s.rigid = !s.distinct ∧ (s.distinct = false → s.expands = true ∧ s.shrinks = true)

instance (s : Switches) : Decidable s.Admissible := by unfold Admissible; infer_instance

def Consistent (s : Switches) : Prop :=
  ∃ (W E : Type) (M : Model W E), s.Realized M

/-- Consequence with an inhabited class of models, also meaningful as a query
on an inconsistent input profile. -/
def Forces (s : Switches) (Q : {W E : Type} → Model W E → Prop) : Prop :=
  s.Consistent ∧ ∀ {W E : Type} (M : Model W E), s.Realized M → Q M

def Allows (s : Switches) (Q : {W E : Type} → Model W E → Prop) : Prop :=
  ∃ (W E : Type) (M : Model W E), s.Realized M ∧ Q M

theorem Realized.admissible {s : Switches} {W : Type u} {E : Type v}
    {M : Model W E} (h : s.Realized M) : s.Admissible := by
  have relation := h.rigidity.symm.trans (M.rigid_iff_no_distinct_edge.trans h.edge.not)
  constructor
  · cases hr : s.rigid <;> cases hd : s.distinct <;> simp_all
  · intro hd
    have none : ¬ M.DistinctEdge := fun edge => by simpa [hd] using h.edge.mp edge
    obtain ⟨hs, he⟩ := M.both_barcan_of_no_distinct_edge none
    exact ⟨h.expansion.mp (M.toVaryingDomainFrame.converseBarcanValid_iff_expanding.mp he),
      h.shrinkage.mp (M.toVaryingDomainFrame.barcanValid_iff_shrinking.mp hs)⟩

/-- All realized profiles control quantified validity at every finite rank. -/
theorem Realized.outcomes {s : Switches} {W : Type u} {E : Type v}
    {M : Model W E} (h : s.Realized M) (n : Nat) :
    (ModalCollapse M.toKripkeFrame ↔ s.rigid = true) ∧
    (M.NecessaryCreation ↔ s.expands = true) ∧
    ((extensionFrame M.toVaryingDomainFrame n).ConverseBarcanValid ↔ s.expands = true) ∧
    ((extensionFrame M.toVaryingDomainFrame n).BarcanValid ↔ s.shrinks = true) := by
  obtain ⟨he, hs⟩ := barcan_schemata_at_every_rank M.toVaryingDomainFrame n
  exact ⟨M.collapse_iff_rigid.trans h.rigidity, M.necessary_creation_iff_converse_barcan.trans
    (M.toVaryingDomainFrame.converseBarcanValid_iff_expanding.trans h.expansion),
    he.trans h.expansion, hs.trans h.shrinkage⟩

end Switches

/-! ## Finite realizations -/

namespace Witness

def pointed {W : Type u} {E : Type v} (D : VaryingDomainFrame W E)
    (actual : W) (g : E) (present : ∀ w, g ∈ D.existsAt w) : Model W E where
  toVaryingDomainFrame := D
  actual := actual
  positivity := .principal g
  ultra := (PositivityFilter.principal_isPrincipalModalUltrafilter g).1
  support := present

theorem pointed_deReGodlike {W : Type u} {E : Type v} (D : VaryingDomainFrame W E)
    (a : W) (g : E) (p : ∀ w, g ∈ D.existsAt w) (w : W) :
    (pointed D a g p).DeReGodlike w g := by
  have here (v : W) := ((pointed D a g p).actualGodlike_iff_generatesAt v g).mpr
    ((PositivityFilter.principal_isPrincipalModalUltrafilter g).2 v)
  exact ⟨here w, fun v _ => here v⟩

theorem pointed_godlike {W : Type u} {E : Type v} (D : VaryingDomainFrame W E)
    (a : W) (g : E) (p : ∀ w, g ∈ D.existsAt w) :
    (pointed D a g p).UniqueNecessaryGodlike := by
  apply (pointed D a g p).unique_necessary_iff_common_generator.mpr
  exact ⟨g, (PositivityFilter.principal_isPrincipalModalUltrafilter g).2⟩

/-- Oppy's separation. On a fixed principal model, an agent who causes
something distinct qualifies as the common Godlike witness exactly when the
independently interpreted agency and causation predicates hold of the chosen
resident. Interpreting both predicates as empty leaves the generator in place. -/
theorem oppy_separation {W : Type u} {E : Type v} (D : VaryingDomainFrame W E)
    (a : W) (g : E) (p : ∀ w, g ∈ D.existsAt w)
    (agent : E → Prop) (causes : E → E → Prop) :
    (∃ x, (∀ w, (pointed D a g p).DeReGodlike w x) ∧
      agent x ∧ ∃ y, y ≠ x ∧ causes x y) ↔ (agent g ∧ ∃ y, y ≠ g ∧ causes g y) := by
  constructor
  · rintro ⟨x, hx, powers⟩
    have eq := (pointed D a g p).positivity.godlike_unique (pointed D a g p).ultra
      (hx a).1.2 (pointed_deReGodlike D a g p a).1.2
    exact eq ▸ powers
  · exact fun powers => ⟨g, pointed_deReGodlike D a g p, powers⟩

/-- Only the forward edge is optional. Individual zero persists. Individual
one can leave and individual two can enter, independently on the same edge. -/
def stages (s : Switches) : VaryingDomainFrame Bool (Fin 3) where
  access w v := w = v ∨ s.distinct = true ∧ w = false ∧ v = true
  existsAt w := {x | x = 0 ∨ (x = 1 ∧ (w = false ∨ s.expands = true)) ∨
    (x = 2 ∧ (w = true ∨ s.shrinks = true))}

def model (s : Switches) := pointed (stages s) false 0 (fun _ => Or.inl rfl)

theorem order_access (s : Switches) : (model s).OrderedAccess := by
  simp only [Model.OrderedAccess, model, pointed, stages]
  grind

theorem edge_iff (s : Switches) : (model s).DistinctEdge ↔ s.distinct = true := by
  constructor
  · rintro ⟨_, _, eq | ⟨on, _, _⟩, ne⟩
    · exact (ne eq).elim
    · exact on
  · exact fun on => ⟨false, true, Or.inr ⟨on, rfl, rfl⟩, Bool.false_ne_true⟩

private theorem inclusion_bits (s : Switches) (h : s.Admissible) :
    ((model s).Expanding ↔ s.expands = true) ∧ ((model s).Shrinking ↔ s.shrinks = true) := by
  have edgeOrBoth : s.distinct = true ∨ (s.expands = true ∧ s.shrinks = true) := by
    cases hd : s.distinct with
    | false => exact Or.inr (h.2 hd)
    | true => exact Or.inl rfl
  constructor
  · constructor
    · intro grows
      rcases edgeOrBoth with on | both
      · have keeps : (1 : Fin 3) ∈ (stages s).existsAt true :=
          grows (w := false) (v := true) (Or.inr ⟨on, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        simpa [stages] using keeps
      · exact both.1
    · intro on w v edge x hx
      rcases edge with rfl | ⟨_, rfl, rfl⟩
      · exact hx
      · simp [model, pointed, stages, on] at hx ⊢
        exact hx.imp_right (Or.imp_right And.left)
  · constructor
    · intro shrinks
      rcases edgeOrBoth with on | both
      · have returns : (2 : Fin 3) ∈ (stages s).existsAt false :=
          shrinks (w := false) (v := true) (Or.inr ⟨on, rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
        simpa [stages] using returns
      · exact both.2
    · intro on w v edge x hx
      rcases edge with rfl | ⟨_, rfl, rfl⟩
      · exact hx
      · simp [model, pointed, stages, on] at hx ⊢
        exact hx.imp_right (Or.imp_left And.left)

theorem realizes (s : Switches) (h : s.Admissible) : s.Realized (model s) := by
  obtain ⟨grows, shrinks⟩ := inclusion_bits s h
  refine ⟨(model s).rigid_iff_no_distinct_edge.trans ((edge_iff s).not.trans ?_),
    grows, shrinks, edge_iff s⟩
  rw [h.1]
  cases s.distinct <;> decide

theorem mixed_iff (s : Switches) (h : s.Admissible) :
    (model s).GodlikeWithContingentCreation ↔ s.expands = false := by
  constructor
  · rintro ⟨_, x, hx⟩
    have lost := ((model s).loss_iff_not_expanding.mp ⟨_, x, hx⟩)
    cases he : s.expands with
    | false => rfl
    | true => exact (lost ((realizes s h).expansion.mpr he)).elim
  · intro off
    have on : s.distinct = true := by
      cases hd : s.distinct with
      | true => rfl
      | false => exact Bool.noConfusion (off.symm.trans (h.2 hd).1)
    refine ⟨pointed_godlike .., 1, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩),
      true, Or.inr ⟨on, rfl, rfl⟩, ?_⟩
    simp [Model.creation, model, pointed, stages, off]

/-- Keep the very same accessibility and domains. The two fibers now pick
different existing individuals, one at the source and zero at the target. -/
def moving (s : Switches) : Model Bool (Fin 3) where
  toVaryingDomainFrame := stages s
  actual := false
  positivity := ⟨fun w => pure (if w then 0 else 1)⟩
  ultra := fun _ => Filter.isAtom_pure
  support := by
    intro w
    cases w with
    | false => exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    | true => exact Or.inl rfl

theorem moving_spec (s : Switches) (h : s.Admissible) :
    s.Realized (moving s) ∧
    (∀ w, w ∈ (moving s).box {v | ∃! g, (moving s).ActualGodlike v g}) ∧
    ¬ (moving s).UniqueNecessaryGodlike := by
  have hr := realizes s h
  refine ⟨⟨(moving s).rigid_iff_no_distinct_edge.trans
    ((model s).rigid_iff_no_distinct_edge.symm.trans hr.rigidity),
    hr.expansion, hr.shrinkage, hr.edge⟩,
    (moving s).boxed_unique_of_finite_populations (fun _ => Set.toFinite _), ?_⟩
  intro common
  have same := ((moving s).unique_necessary_iff_equal_fibers (Set.toFinite _)).mp common true
  exact (by decide : (0 : Fin 3) ≠ 1) (Filter.pure_injective same)

/-- Both worlds have the same residents. Each sees only itself, and its
resident generator is one at false and zero at true. -/
def disconnected := moving ⟨true, true, true, false⟩

theorem disconnected_local_not_global :
    (∀ w v, disconnected.access w v ↔ w = v) ∧
    (∀ w : Bool, disconnected.DeReGodlike w (if w then 0 else 1)) ∧
    disconnected.LocallyNecessaryGodlike ∧ ¬ disconnected.UniqueNecessaryGodlike := by
  have diagonal (w v : Bool) : disconnected.access w v ↔ w = v := by
    simp [disconnected, moving, stages]
  have localAt (w : Bool) : disconnected.DeReGodlike w (if w then 0 else 1) := by
    have here := (disconnected.actualGodlike_iff_generatesAt w (if w then 0 else 1)).mpr
      ((disconnected.positivity.generatesAt_iff_fiber_eq_pure w _).mpr rfl)
    refine ⟨here, fun v edge => ?_⟩
    obtain rfl := (diagonal w v).mp edge
    exact here
  exact ⟨diagonal, localAt,
    ⟨1, localAt false, fun _ hx => disconnected.positivity.godlike_unique disconnected.ultra
      hx.1.2 (localAt false).1.2⟩, (moving_spec ⟨true, true, true, false⟩ (by decide)).2.2⟩

/-- The strict edge is 0 to 1. The isolated third world contains every possible
individual, including those missing on the edge when `full` is false. -/
def testFrame (full : Bool) : VaryingDomainFrame (Fin 3) Bool where
  access w v := w = v ∨ w = 0 ∧ v = 1
  existsAt w := {x | x = false ∨ full = true ∨ w = 2}

def testModel (full : Bool) := pointed (testFrame full) 0 false (fun _ => Or.inl rfl)

/-- Identical four-bit profiles and exhaustive outer carriers, with opposite
Barcan verdicts for quantification over locally supported intensions. -/
theorem intension_separation (full : Bool) :
    Switches.Realized ⟨false, true, true, true⟩ (testModel full) ∧
    (∀ x, ∃ w, x ∈ (testFrame full).existsAt w) ∧
    ((intensionFrame (testFrame full)).ConverseBarcanValid ↔ full = true) ∧
    ((intensionFrame (testFrame full)).BarcanValid ↔ full = true) := by
  let D := testFrame full
  have strict : D.access 0 1 := Or.inr ⟨rfl, rfl⟩
  have ne : (0 : Fin 3) ≠ 1 := by decide
  have edge : (testModel full).DistinctEdge := ⟨0, 1, strict, ne⟩
  have equal : ∀ ⦃w v⦄, D.access w v → D.existsAt w = D.existsAt v := by
    rintro w v (rfl | ⟨rfl, rfl⟩)
    · rfl
    · ext x
      simp [D, testFrame]
  have bits : Switches.Realized ⟨false, true, true, true⟩ (testModel full) :=
    ⟨by simp [(testModel full).rigid_iff_no_distinct_edge, edge],
      ⟨fun _ => rfl, fun _ _ _ e => (equal e).le⟩,
      ⟨fun _ => rfl, fun _ _ _ e => (equal e).ge⟩, ⟨fun _ => rfl, fun _ => edge⟩⟩
  have total (w : Fin 3) : D.existsAt w = Set.univ ↔ full = true ∨ w = 2 := by
    constructor
    · intro all
      have present : true ∈ D.existsAt w := all.symm ▸ Set.mem_univ true
      simpa [D, testFrame] using present
    · intro h
      exact Set.eq_univ_of_forall (fun _ => Or.inr h)
  obtain ⟨forward, backward⟩ := intension_barcan_criteria D
  refine ⟨bits, fun x => ⟨2, Or.inr (Or.inr rfl)⟩, forward.trans ⟨?_, ?_⟩,
    backward.trans ⟨?_, ?_⟩⟩
  · exact fun h => ((total 1).mp (h 0 1 strict ne)).resolve_right (by decide)
  · exact fun on _ v _ _ => (total v).mpr (Or.inl on)
  · exact fun h => ((total 0).mp (h 0 1 strict ne)).resolve_right (by decide)
  · exact fun on w _ _ _ => (total w).mpr (Or.inl on)

end Witness

namespace Switches

theorem consistent_iff (s : Switches) : s.Consistent ↔ s.Admissible := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h.admissible
  · exact fun h => ⟨_, _, Witness.model s, Witness.realizes s h⟩

private theorem forces_iff_bit (s : Switches) (bit : Bool)
    (Q : {W E : Type} → Model W E → Prop)
    (exactBit : ∀ {W E : Type} (M : Model W E), s.Realized M → (Q M ↔ bit = true)) :
    s.Forces Q ↔ s.Admissible ∧ bit = true := by
  constructor
  · rintro ⟨⟨W, E, M, h⟩, allModels⟩
    exact ⟨h.admissible, (exactBit M h).mp (allModels M h)⟩
  · rintro ⟨ha, on⟩
    exact ⟨(s.consistent_iff).mpr ha, fun M h => (exactBit M h).mpr on⟩

/-- A source witness of loss is incompatible with persistence, while the
finite realization places the loss precisely at the designated world. -/
theorem allows_mixed_iff (s : Switches) :
    s.Allows Model.GodlikeWithContingentCreation ↔ s.Admissible ∧ s.expands = false := by
  constructor
  · rintro ⟨_, _, M, hr, _, x, loss⟩
    have fails := M.loss_iff_not_expanding.mp ⟨_, x, loss⟩
    exact ⟨hr.admissible, by cases he : s.expands <;> simp_all [hr.expansion]⟩
  · rintro ⟨ha, off⟩
    exact ⟨_, _, Witness.model s, Witness.realizes s ha, (Witness.mixed_iff s ha).mpr off⟩

end Switches

/-- Joint classification for all Boolean inputs. The last clause returns the
explicit finite realization for each inhabited cell, including a single common
Godlike witness regardless of whether contingent creation is possible there. -/
theorem homl_sixteen_configuration_classification (s : Switches) :
    (s.Consistent ↔ s.Admissible) ∧
    (s.Forces (fun M => ModalCollapse M.toKripkeFrame) ↔ s.Admissible ∧ s.rigid = true) ∧
    (s.Forces Model.NecessaryCreation ↔ s.Admissible ∧ s.expands = true) ∧
    (s.Allows Model.GodlikeWithContingentCreation ↔ s.Admissible ∧ s.expands = false) ∧
    (s.Admissible → s.Realized (Witness.model s) ∧ (Witness.model s).UniqueNecessaryGodlike ∧
      ((Witness.model s).GodlikeWithContingentCreation ↔ s.expands = false) ∧
      s.Realized (Witness.moving s) ∧ ¬ (Witness.moving s).UniqueNecessaryGodlike) := by
  exact ⟨s.consistent_iff, s.forces_iff_bit _ _ (fun _ h => (h.outcomes 0).1),
    s.forces_iff_bit _ _ (fun _ h => (h.outcomes 0).2.1), s.allows_mixed_iff,
    fun h => ⟨Witness.realizes s h, Witness.pointed_godlike .., Witness.mixed_iff s h,
      (Witness.moving_spec s h).1, (Witness.moving_spec s h).2.2⟩⟩

/-- Counts are computed over the four Boolean fields, after semantic consistency
has been proved equivalent to the finite test. -/
theorem configuration_counts :
    let cells := Finset.univ.filter Switches.Admissible
    Fintype.card Switches = 16 ∧ cells.card = 5 ∧ (cells.filter (·.rigid = true)).card = 1 ∧
    (cells.filter (·.expands = true)).card = 3 ∧ (cells.filter (·.expands = false)).card = 2 ∧
    ∀ s, s ∈ cells ↔ s.Consistent := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun s => ?_⟩
  simp [s.consistent_iff]

/-! ## Size of a model with both kinds of domain change

Bounds count worlds and possible individuals separately. On an ordered frame
a single optional individual cannot both leave and enter on the only strict
edge of a two-world model. A third world or a third individual suffices.
-/

namespace Size

def mixed : Switches := ⟨false, false, false, true⟩

private theorem mixed_of_changes {W E : Type*} (M : Model W E)
    (loss : ¬ M.Expanding) (gain : ¬ M.Shrinking) : mixed.Realized M := by
  have edge : M.DistinctEdge := by
    by_contra none
    exact loss (M.toVaryingDomainFrame.converseBarcanValid_iff_expanding.mp
      (M.both_barcan_of_no_distinct_edge none).2)
  exact ⟨by simp [mixed, M.rigid_iff_no_distinct_edge, edge], by simp [mixed, loss],
    by simp [mixed, gain], by simp [mixed, edge]⟩

/-- At world zero only the common generator exists. Worlds one and two each
add the resident with the same index as the world. All three are accessible. -/
def creatureAlternatives : Model (Fin 3) (Fin 3) :=
  Witness.pointed ⟨KripkeFrame.universal _, fun w => {x | x = 0 ∨ x = w}⟩
    1 0 (fun _ => Or.inl rfl)

/-- Profile 0001 allows an accessible world containing the Godlike individual
alone. Counting all residents gives L2 and excludes L0. Counting the other
residents gives L0 at every world, with the same accessibility and positivity. -/
theorem mixed_allows_creature_l0 :
    mixed.Allows (fun M => M.UniqueNecessaryGodlike ∧ ∃ g,
      (∀ w, M.DeReGodlike w g) ∧ (∃ v, M.access M.actual v ∧ M.existsAt v = {g}) ∧
      ∀ w, M.creation.L2 w ∧ ¬ M.creation.L0 w ∧ (M.creaturesExcept g).L0 w) := by
  let M := creatureAlternatives
  have onlyGenerator : M.existsAt 0 = {0} := by
    ext x
    change (x = 0 ∨ x = 0) ↔ x = 0
    simp
  have oneAbsent : (1 : Fin 3) ∉ M.existsAt 0 := by
    rw [onlyGenerator]
    decide
  have onePresent : (1 : Fin 3) ∈ M.existsAt 1 := Or.inr rfl
  have loss := M.loss_iff_not_expanding.mp ⟨1, 1, onePresent, 0, trivial, oneAbsent⟩
  have gain := M.gain_iff_not_shrinking.mp ⟨0, 1, trivial, 1, oneAbsent, onePresent⟩
  refine ⟨_, _, M, mixed_of_changes M loss gain, Witness.pointed_godlike .., 0,
    (fun w => Witness.pointed_deReGodlike _ _ _ _ w), ⟨0, trivial, onlyGenerator⟩, fun w =>
    ⟨M.creation_l2 w, M.creation_not_l0 w, ?_⟩⟩
  let C := M.creaturesExcept 0
  have mem (v : Fin 3) (c : {x : Fin 3 // x ≠ 0}) :
      c ∈ C.population v ↔ c.val = v := or_iff_right c.property
  let a : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let b : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have ha := (mem 1 a).mpr rfl
  refine ⟨⟨0, trivial, Set.eq_empty_iff_forall_notMem.mpr (fun c h => c.property ((mem 0 c).mp h))⟩,
    1, 2, trivial, trivial, ⟨a, ha⟩, ⟨b, (mem 2 b).mpr rfl⟩, ?_⟩
  intro same
  exact (by decide : (1 : Fin 3) ≠ 2) ((mem 2 a).mp (same ▸ ha))

/-- The disjunction uses only antisymmetry. Gain and loss may occur on
different edges. If their individual is the same, two worlds would force
those edges to reverse one another. -/
theorem mixed_lower_bound {W E : Type*} [Fintype W] [Fintype E] (M : Model W E)
    (anti : ∀ w v, M.access w v → M.access v w → w = v)
    (h : mixed.Realized M) (god : M.UniqueNecessaryGodlike) :
    2 ≤ Fintype.card W ∧ 2 ≤ Fintype.card E ∧
      (3 ≤ Fintype.card W ∨ 3 ≤ Fintype.card E) := by
  obtain ⟨g, hg, _⟩ := god
  obtain ⟨a, x, ha, b, ab, hb⟩ := M.loss_iff_not_expanding.mpr
    (fun grows => Bool.noConfusion (h.expansion.mp grows))
  obtain ⟨c, d, cd, y, hc, hd⟩ := M.gain_iff_not_shrinking.mpr
    (fun shrinks => Bool.noConfusion (h.shrinkage.mp shrinks))
  change x ∈ M.existsAt a at ha
  change x ∉ M.existsAt b at hb
  have abNe : a ≠ b := fun eq => hb (eq ▸ ha)
  have gx : g ≠ x := fun eq => hb (eq ▸ (hg b).1.1)
  have gy : g ≠ y := fun eq => hc (eq ▸ (hg c).1.1)
  refine ⟨Fintype.one_lt_card_iff.mpr ⟨a, b, abNe⟩, Fintype.one_lt_card_iff.mpr ⟨g, x, gx⟩, ?_⟩
  by_cases xy : x = y
  · subst y
    have ac : a ≠ c := fun eq => hc (eq ▸ ha)
    have bd : b ≠ d := fun eq => hb (eq.symm ▸ hd)
    by_cases bc : b = c
    · by_cases ad : a = d
      · subst c
        subst d
        exact (abNe (anti a b ab cd)).elim
      · exact Or.inl (Fintype.two_lt_card_iff.mpr ⟨a, b, d, abNe, ad, bd⟩)
    · exact Or.inl (Fintype.two_lt_card_iff.mpr ⟨a, b, c, abNe, ac, bc⟩)
  · exact Or.inr (Fintype.two_lt_card_iff.mpr ⟨g, x, y, gx, gy, xy⟩)

/-- The optional individual exists only at the middle stage of a three-world chain. -/
def pulseFrame : VaryingDomainFrame (Fin 3) Bool where
  access := (· ≤ ·)
  existsAt w := {x | x = false ∨ w = 1}

def pulse := Witness.pointed pulseFrame 1 false (fun _ => Or.inl rfl)

theorem pulse_spec : mixed.Realized pulse ∧ pulse.GodlikeWithContingentCreation ∧
    pulse.OrderedAccess := by
  have loss : pulse.creation.ContingentCreature 1 true :=
    ⟨Or.inr rfl, 2, show (1 : Fin 3) ≤ 2 by decide,
      show ¬ (true = false ∨ (2 : Fin 3) = 1) by decide⟩
  have gain : ¬ pulse.Shrinking := pulse.gain_iff_not_shrinking.mp
    ⟨0, 1, show (0 : Fin 3) ≤ 1 by decide, true,
      show ¬ (true = false ∨ (0 : Fin 3) = 1) by decide, Or.inr rfl⟩
  exact ⟨mixed_of_changes pulse (pulse.loss_iff_not_expanding.mp ⟨1, true, loss⟩) gain,
    ⟨Witness.pointed_godlike .., true, loss⟩, fun _ => le_rfl, fun _ _ _ => le_trans,
    fun _ _ => le_antisymm⟩

/-- Cardinal budgets are upper bounds. Unused individuals and worlds are
unnecessary for attainment at larger budgets. -/
def WithinOrderedBudget (worlds individuals : Nat) : Prop :=
  ∃ (W E : Type) (fw : Fintype W) (fe : Fintype E) (M : Model W E),
    @Fintype.card W fw ≤ worlds ∧ @Fintype.card E fe ≤ individuals ∧
      mixed.Realized M ∧ M.GodlikeWithContingentCreation ∧ M.OrderedAccess

/-- The two minimal budgets for the mixed cell are (2,3) and (3,2). -/
theorem ordered_mixed_budget_iff (worlds individuals : Nat) :
    WithinOrderedBudget worlds individuals ↔ 2 ≤ worlds ∧ 2 ≤ individuals ∧
      (3 ≤ worlds ∨ 3 ≤ individuals) := by
  constructor
  · rintro ⟨W, E, fw, fe, M, hw, he, realized, coexist, order⟩
    let _ : Fintype W := fw
    let _ : Fintype E := fe
    obtain ⟨w, e, w3 | e3⟩ := mixed_lower_bound M order.2.2 realized coexist.1
    · exact ⟨w.trans hw, e.trans he, Or.inl (w3.trans hw)⟩
    · exact ⟨w.trans hw, e.trans he, Or.inr (e3.trans he)⟩
  · rintro ⟨w, e, w3 | e3⟩
    · exact ⟨Fin 3, Bool, inferInstance, inferInstance, pulse, by simpa using w3,
        by simpa using e, pulse_spec⟩
    · have ha : mixed.Admissible := by decide
      exact ⟨Bool, Fin 3, inferInstance, inferInstance, Witness.model mixed, by simpa using w,
        by simpa using e3, Witness.realizes mixed ha, (Witness.mixed_iff mixed ha).mpr rfl,
        Witness.order_access mixed⟩

/-- With a reverse edge the same individual witnesses loss and gain. -/
def reversibleFrame : VaryingDomainFrame Bool Bool :=
  ⟨KripkeFrame.universal Bool, fun w => {x | x = false ∨ w = true}⟩

def reversible := Witness.pointed reversibleFrame true false (fun _ => Or.inl rfl)

theorem reversible_two_by_two : Equivalence reversible.access ∧ mixed.Realized reversible ∧
    reversible.GodlikeWithContingentCreation := by
  have loss : reversible.creation.ContingentCreature true true :=
    ⟨Or.inr rfl, false, trivial, show ¬ (true = false ∨ false = true) by decide⟩
  have gain := reversible.gain_iff_not_shrinking.mp
    ⟨false, true, trivial, true, show ¬ (true = false ∨ false = true) by decide, Or.inr rfl⟩
  exact ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    mixed_of_changes reversible (reversible.loss_iff_not_expanding.mp ⟨true, true, loss⟩) gain,
    Witness.pointed_godlike .., true, loss⟩

end Size

/- Reject any theorem in this module with a transitive logical dependency
outside the three standard foundations. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut checkedMain := false
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
      count := count + 1
      if name == ``homl_sixteen_configuration_classification then checkedMain := true
  unless checkedMain do throwError "The classification theorem is missing from the audit"
  logInfo m!"Checked the foundations of {count} theorem declarations."

end DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse
