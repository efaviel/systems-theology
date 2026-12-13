import DDF.Reality.GroundAndContingency
import Mathlib.Data.Finset.Card

/-!
# Modal quantification over changing domains

A predicate assigns a set of worlds to each possible individual. Quantification
at a world can range over the entire carrier or over the individuals present
there. Predicates have truth values even where their arguments are absent.
This permits rigid equality and world-relative existence in the same semantics.

The Barcan correspondences below quantify over all such predicates. Their
necessity proofs use two particular predicates: membership in the source
domain, held fixed across worlds, and membership in the evaluation domain.
-/

namespace DDF.Interop.HigherOrderModalLogicQuantifiers

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.GroundAndContingency (GroundingFrame contingentAt)

universe u v

variable {W : Type u} {D : Type v}

/-- The outer domain supplies the assignments for free variables. -/
structure VaryingDomainFrame (W : Type u) (D : Type v) extends KripkeFrame W where
  existsAt : W → Set D

/-- Fixed-domain universal quantification, also available at higher types. -/
def possibilistAll {ι : Sort v} (P : ι → Set W) : Set W := {w | ∀ x, w ∈ P x}

/-- Fixed-domain existential quantification. -/
def possibilistEx {ι : Sort v} (P : ι → Set W) : Set W := {w | ∃ x, w ∈ P x}

/-- A fixed range lets both the universal and existential binders commute with
their respective modalities. No inhabitant of the range is required. -/
theorem possibilist_commutation {ι : Sort v} (F : KripkeFrame W) (P : ι → Set W) :
    F.box (possibilistAll P) = possibilistAll (fun x => F.box (P x)) ∧
    F.dia (possibilistEx P) = possibilistEx (fun x => F.dia (P x)) := by
  refine ⟨Set.ext (F.box_forall P), Set.ext fun w => ?_⟩
  constructor
  · rintro ⟨v, edge, x, hx⟩
    exact ⟨x, v, edge, hx⟩
  · rintro ⟨x, v, edge, hx⟩
    exact ⟨v, edge, x, hx⟩

/-- Identity of two rigidly designated members of the outer domain. -/
def rigidIdentity (x y : D) : Set W := {_w | x = y}

namespace VaryingDomainFrame

variable (M : VaryingDomainFrame W D)

abbrev box := M.toKripkeFrame.box
abbrev diamond := M.toKripkeFrame.dia

def allActual (P : D → Set W) : Set W := {w | ∀ x ∈ M.existsAt w, w ∈ P x}

def exActual (P : D → Set W) : Set W := {w | ∃ x ∈ M.existsAt w, w ∈ P x}

def existence (x : D) : Set W := {w | x ∈ M.existsAt w}

def constant (F : KripkeFrame W) (s : Set D) : VaryingDomainFrame W D := ⟨F, fun _ => s⟩

/-- In a constant domain the two actualist binders range over a fixed subtype.
Choosing the entire carrier recovers unrestricted quantification. -/
theorem constant_quantifiers (F : KripkeFrame W) (s : Set D) (P : D → Set W) :
    (constant F s).allActual P = possibilistAll (fun x : s => P x.val) ∧
    (constant F s).exActual P = possibilistEx (fun x : s => P x.val) := by
  constructor
  · exact Set.ext fun _ => ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x, hx⟩⟩
  · refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, hx, hp⟩
      exact ⟨⟨x, hx⟩, hp⟩
    · rintro ⟨⟨x, hx⟩, hp⟩
      exact ⟨x, hx, hp⟩

/-- Every actual individual necessarily satisfies its predicate, hence
necessarily every actual individual satisfies its predicate. -/
def BarcanAt (w : W) : Prop :=
  ∀ P : D → Set W, w ∈ M.allActual (fun x => M.box (P x)) → w ∈ M.box (M.allActual P)

/-- Every predicate necessary of the whole actual domain is necessary of
each individual actual here. -/
def ConverseBarcanAt (w : W) : Prop :=
  ∀ P : D → Set W, w ∈ M.box (M.allActual P) → w ∈ M.allActual (fun x => M.box (P x))

def BarcanValid : Prop := ∀ w, M.BarcanAt w
def ConverseBarcanValid : Prop := ∀ w, M.ConverseBarcanAt w

def Shrinking : Prop := ∀ ⦃w v⦄, M.access w v → M.existsAt v ⊆ M.existsAt w
def Expanding : Prop := ∀ ⦃w v⦄, M.access w v → M.existsAt w ⊆ M.existsAt v

/-- Freeze the source domain as a predicate. Its necessary universality at
the source forces every successor's individuals to belong to that domain. -/
theorem barcanAt_iff (w : W) :
    M.BarcanAt w ↔ ∀ v, M.access w v → M.existsAt v ⊆ M.existsAt w := by
  constructor
  · intro valid v edge x hx
    let P (a : D) : Set W := {_v | a ∈ M.existsAt w}
    exact valid P (fun _ ha _ _ => ha) v edge x hx
  · intro shrinking P h v edge x hx
    exact h x (shrinking v edge hx) v edge

/-- At every world all actual individuals exist there. Applying the converse
schema to existence forces the source individuals to persist along each edge. -/
theorem converseBarcanAt_iff (w : W) :
    M.ConverseBarcanAt w ↔ ∀ v, M.access w v → M.existsAt w ⊆ M.existsAt v := by
  constructor
  · intro valid v edge x hx
    exact valid M.existence (fun _ _ _ ha => ha) x hx v edge
  · intro expanding P h x hx v edge
    exact h v edge x (expanding v edge hx)

theorem barcanValid_iff_shrinking : M.BarcanValid ↔ M.Shrinking :=
  ⟨fun h w v => (M.barcanAt_iff w).mp (h w) v,
   fun h w => (M.barcanAt_iff w).mpr fun _ edge => h edge⟩

theorem converseBarcanValid_iff_expanding : M.ConverseBarcanValid ↔ M.Expanding :=
  ⟨fun h w v => (M.converseBarcanAt_iff w).mp (h w) v,
   fun h w => (M.converseBarcanAt_iff w).mpr fun _ edge => h edge⟩

/-- Joint validity requires equal domains along edges. Disconnected worlds
can still have different domains. -/
theorem both_valid_iff :
    (M.BarcanValid ∧ M.ConverseBarcanValid) ↔
      ∀ ⦃w v⦄, M.access w v → M.existsAt w = M.existsAt v := by
  rw [M.barcanValid_iff_shrinking, M.converseBarcanValid_iff_expanding]
  exact ⟨fun ⟨hs, he⟩ _ _ edge => Set.Subset.antisymm (he edge) (hs edge),
    fun h => ⟨fun _ _ edge => (h edge).ge, fun _ _ edge => (h edge).le⟩⟩

/-- The existential dual of Barcan transports a possible witness back to the
source. A rigid singleton tests whether a particular individual can return. -/
theorem barcanAt_iff_diamond_ex (w : W) :
    M.BarcanAt w ↔ ∀ P : D → Set W,
      w ∈ M.diamond (M.exActual P) → w ∈ M.exActual (fun x => M.diamond (P x)) := by
  rw [M.barcanAt_iff]
  constructor
  · rintro h P ⟨v, edge, x, hx, hp⟩
    exact ⟨x, h v edge hx, v, edge, hp⟩
  · intro h v edge x hx
    obtain ⟨y, hy, _, _, hxy⟩ := h (rigidIdentity x) ⟨v, edge, x, hx, rfl⟩
    exact (show x = y from hxy) ▸ hy

/-- The converse existential dual transports a source witness to the chosen
successor. The test predicate specifies both its individual and its world. -/
theorem converseBarcanAt_iff_ex_diamond (w : W) :
    M.ConverseBarcanAt w ↔ ∀ P : D → Set W,
      w ∈ M.exActual (fun x => M.diamond (P x)) → w ∈ M.diamond (M.exActual P) := by
  rw [M.converseBarcanAt_iff]
  constructor
  · rintro h P ⟨x, hx, v, edge, hp⟩
    exact ⟨v, edge, x, h v edge hx, hp⟩
  · intro h v edge x hx
    let P (y : D) : Set W := {z | y = x ∧ z = v}
    obtain ⟨z, _, y, hy, hp⟩ := h P ⟨x, hx, v, edge, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := (show y = x ∧ z = v from hp)
    exact hy

/-- At the next type level a property extension exists at a world when all
its members exist there. A valuation on these extensions may vary by world. -/
def propertyFrame : VaryingDomainFrame W (Set D) :=
  ⟨M.toKripkeFrame, fun w => (M.existsAt w).powerset⟩

/-- The powerset operation preserves and reflects inclusion. Consequently
validity at the property level detects exactly the same changes of domain. -/
theorem propertyFrame_correspondence :
    (M.propertyFrame.BarcanValid ↔ M.BarcanValid) ∧
    (M.propertyFrame.ConverseBarcanValid ↔ M.ConverseBarcanValid) := by
  rw [M.propertyFrame.barcanValid_iff_shrinking, M.barcanValid_iff_shrinking,
    M.propertyFrame.converseBarcanValid_iff_expanding, M.converseBarcanValid_iff_expanding]
  constructor <;> exact
    ⟨fun h _ _ edge => Set.powerset_mono.mp (h edge),
     fun h _ _ edge => Set.powerset_mono.mpr (h edge)⟩

/-- Actualist existential quantification of identity expresses existence. -/
theorem exActual_identity (x : D) : M.exActual (rigidIdentity x) = M.existence x := by
  refine Set.ext fun _ => ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hxy⟩
  exact (show x = y from hxy) ▸ hy

/-- At a dead end necessity holds even of a false identity. A single successor
suffices to recover equality from necessary identity. -/
theorem box_identity_iff (w : W) (x y : D) :
    w ∈ M.box (rigidIdentity x y) ↔ ((∃ v, M.access w v) → x = y) :=
  ⟨fun h ⟨v, edge⟩ => h v edge, fun h v edge => h ⟨v, edge⟩⟩

/-- Necessary identity licenses substitution even in world-dependent
predicates. Conversely the predicate of being identical to `x` detects
any failure of necessary identity. -/
theorem box_identity_iff_substitution (w : W) (x y : D) :
    w ∈ M.box (rigidIdentity x y) ↔
      ∀ P : D → Set W, w ∈ M.box {v | v ∈ P x ↔ v ∈ P y} := by
  constructor
  · intro ident P v edge
    change v ∈ P x ↔ v ∈ P y
    rw [show x = y from ident v edge]
  · intro subst v edge
    exact (subst (rigidIdentity x) v edge).mp rfl

/-- Identity and existence separate exactly when the rigid terms coincide,
the individual exists here, and an accessible world omits it. -/
theorem necessary_identity_contingent_existence_iff (w : W) (x y : D) :
    (w ∈ M.box (rigidIdentity x y) ∧ w ∈ M.existence x ∧ w ∉ M.box (M.existence x)) ↔
      x = y ∧ w ∈ M.existence x ∧ w ∈ M.diamond (M.existence x)ᶜ := by
  constructor
  · rintro ⟨ident, here, fails⟩
    change ¬ ∀ v, M.access w v → x ∈ M.existsAt v at fails
    obtain ⟨v, hv⟩ := Classical.not_forall.mp fails
    obtain ⟨edge, absent⟩ := Classical.not_imp.mp hv
    exact ⟨ident v edge, here, v, edge, absent⟩
  · rintro ⟨rfl, here, v, edge, absent⟩
    exact ⟨fun _ _ => rfl, here, fun necessary => absent (necessary v edge)⟩

/-- The existence domains of a grounding structure, with accessibility
supplied independently of the sustaining relation. -/
def ofGrounding (F : KripkeFrame W) (G : GroundingFrame W D) : VaryingDomainFrame W D :=
  ⟨F, fun w => {x | G.existsAt w x}⟩

/-- Failure of Converse Barcan has exactly the grounding semantics' witness
of contingency: someone present here is absent at a successor. -/
theorem ofGrounding_not_converseBarcanAt_iff (F : KripkeFrame W) (G : GroundingFrame W D)
    (w : W) :
    ¬ (ofGrounding F G).ConverseBarcanAt w ↔ ∃ x, contingentAt F G w x := by
  rw [(ofGrounding F G).converseBarcanAt_iff]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Classical.not_forall.mp h
    obtain ⟨edge, fails⟩ := Classical.not_imp.mp hv
    obtain ⟨x, here, absent⟩ := Set.not_subset.mp fails
    exact ⟨x, here, v, edge, absent⟩
  · rintro ⟨x, here, v, edge, absent⟩ expanding
    exact absent (expanding v edge here)

/-- An explicitly enumerated population at each world. -/
def ofFinsets (F : KripkeFrame W) (s : W → Finset D) : VaryingDomainFrame W D :=
  ⟨F, fun w => ↑(s w)⟩

/-- At fixed finite population size, either schema forces the other. The
inclusion supplied by one schema rules out replacing equally many individuals. -/
theorem ofFinsets_barcan_iff_converse_of_card_eq (F : KripkeFrame W) (s : W → Finset D)
    (size : ∀ ⦃w v⦄, F.access w v → (s w).card = (s v).card) :
    (ofFinsets F s).BarcanValid ↔ (ofFinsets F s).ConverseBarcanValid := by
  rw [(ofFinsets F s).barcanValid_iff_shrinking, (ofFinsets F s).converseBarcanValid_iff_expanding]
  constructor
  · intro shrinking w v edge
    have eq : s v = s w :=
      Finset.eq_of_subset_of_card_le (show s v ⊆ s w from shrinking edge) (size edge).le
    exact eq.ge
  · intro expanding w v edge
    have eq : s w = s v :=
      Finset.eq_of_subset_of_card_le (show s w ⊆ s v from expanding edge) (size edge).ge
    exact eq.ge

end VaryingDomainFrame

namespace Countermodels

open VaryingDomainFrame

/-- Each stage sees itself, and the initial stage also sees the final one. -/
def stages : KripkeFrame Bool := ⟨fun w v => w = v ∨ w = false ∧ v = true⟩

def population : Bool → Finset Bool
  | false => {false}
  | true => Finset.univ

def growth : VaryingDomainFrame Bool Bool := ofFinsets stages population
def loss : VaryingDomainFrame Bool Bool := ofFinsets stages (fun w => population (!w))

private theorem forward : stages.access false true := Or.inr ⟨rfl, rfl⟩

/-- The individual named `false` exists everywhere in both models. -/
theorem common_resident (w : Bool) : w ∈ growth.existence false ∧ w ∈ loss.existence false := by
  cases w <;> simp [growth, loss, existence, ofFinsets, population]

/-- From the initial stage the newcomer is absent, possibly present, and
possibly absent. The two possibilities are witnessed by different stages. -/
theorem newcomer_contingent :
    false ∉ growth.existence true ∧ false ∈ growth.diamond (growth.existence true) ∧
    false ∈ growth.diamond (growth.existence true)ᶜ := by
  have absent : true ∉ population false := by simp [population]
  have born : true ∈ population true := Finset.mem_univ true
  exact ⟨absent, ⟨true, forward, born⟩, false, Or.inl rfl, absent⟩

/-- At the first stage all actual individuals are necessarily original
residents. The newcomer falsifies that predicate at the final stage. -/
theorem growth_refutes_barcan :
    let original := fun x : Bool => {_w : Bool | x ∈ population false}
    false ∈ growth.allActual (fun x => growth.box (original x)) ∧
    false ∉ growth.box (growth.allActual original) := by
  intro original
  refine ⟨fun _ hx _ _ => hx, fun h => ?_⟩
  have impossible : true ∈ population false := h true forward true (Finset.mem_univ _)
  simp [population] at impossible

/-- The newcomer breaks just Barcan. Every individual present before the
transition remains present afterward. -/
theorem growth_validities : ¬ growth.BarcanValid ∧ growth.ConverseBarcanValid := by
  refine ⟨fun h => growth_refutes_barcan.2 (h false _ growth_refutes_barcan.1),
    growth.converseBarcanValid_iff_expanding.mpr ?_⟩
  intro w v edge
  rcases edge with rfl | ⟨rfl, rfl⟩
  · exact Set.Subset.rfl
  · exact fun x _ => Finset.mem_univ x

/-- All actual individuals exist at every stage of evaluation. The initial
resident named `true` nevertheless fails to persist at the final stage. -/
theorem loss_refutes_converseBarcan :
    false ∈ loss.box (loss.allActual loss.existence) ∧
    false ∉ loss.allActual (fun x => loss.box (loss.existence x)) := by
  refine ⟨fun _ _ _ hx => hx, fun h => ?_⟩
  have impossible : true ∈ population false := h true (Finset.mem_univ _) true forward
  simp [population] at impossible

/-- Loss breaks just Converse Barcan. Every final resident was present
at the initial stage. -/
theorem loss_validities : loss.BarcanValid ∧ ¬ loss.ConverseBarcanValid := by
  refine ⟨loss.barcanValid_iff_shrinking.mpr ?_,
    fun h => loss_refutes_converseBarcan.2 (h false _ loss_refutes_converseBarcan.1)⟩
  intro w v edge
  rcases edge with rfl | ⟨rfl, rfl⟩
  · exact Set.Subset.rfl
  · exact fun x _ => Finset.mem_univ x

/-- The disappearing individual has necessary self-identity and actual
existence at the initial stage, with an explicit witness to possible absence. -/
theorem loss_separates_identity_and_existence :
    false ∈ loss.box (rigidIdentity true true) ∧
    false ∈ loss.existence true ∧ false ∉ loss.box (loss.existence true) := by
  apply (loss.necessary_identity_contingent_existence_iff false true true).mpr
  refine ⟨rfl, (show true ∈ population true from Finset.mem_univ true), true, forward, ?_⟩
  change true ∉ population false
  simp [population]

/-- Replacing the sole resident preserves the population count but invalidates
both schemata. The two names witness the failures in opposite directions. -/
theorem equal_size_replacement :
    let residents := fun w : Bool => ({w} : Finset Bool)
    let M := ofFinsets stages residents
    (∀ w, (residents w).card = 1) ∧ ¬ M.BarcanValid ∧ ¬ M.ConverseBarcanValid := by
  intro residents M
  refine ⟨fun _ => Finset.card_singleton _, ?_, ?_⟩
  · intro valid
    have shrinking := M.barcanValid_iff_shrinking.mp valid
    have missing : true ∈ residents false := shrinking forward (Finset.mem_singleton_self true)
    simp [residents] at missing
  · intro valid
    have expanding := M.converseBarcanValid_iff_expanding.mp valid
    have missing : false ∈ residents true := expanding forward (Finset.mem_singleton_self false)
    simp [residents] at missing

end Countermodels

end DDF.Interop.HigherOrderModalLogicQuantifiers
