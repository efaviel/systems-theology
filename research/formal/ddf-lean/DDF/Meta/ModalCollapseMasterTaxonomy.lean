import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import DDF.Rivals.ClassicalThomisticSimplicity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option

/-!
# Modal collapse and the population of a creation

A proposition can distinguish two worlds with the same creatures. A population is
a set of individuals, so it can distinguish two equally numerous creations. The
five predicates below use the same accessibility relation and the same individuals.
Only L4 quantifies over every proposition and every base world.

At a populated actuality L4 implies L3, and L3 makes each actual creature
necessary. L1 also requires a creature that can be lost. This makes L1 and L3
incompatible. The finite models at the end classify all implications among the
five predicates under the population hypothesis.
-/

namespace DDF.Meta.ModalCollapseMasterTaxonomy

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.GroundAndContingency (CreativeAgency CreativeFreedom)
open DDF.Rivals.ClassicalThomisticSimplicity
  (Agency ModalCollapse DivineSimplicity CreativeLaws IntrinsicContent)

variable {W C : Type*}

/-- The carrier of possible creatures is fixed. Its realized subset can vary. -/
structure CreationModel (W C : Type*) where
  frame : KripkeFrame W
  population : W → Set C

namespace CreationModel

variable (M : CreationModel W C) (w : W)

/-- Global collapse tests the full powerset of the world type. -/
def L4 : Prop := ∀ P : Set W, P ⊆ M.frame.box P

def thisCreationActual : Set W := {v | M.population v = M.population w}

/-- Every successor has exactly the actual population. -/
def L3 : Prop := w ∈ M.frame.box (M.thisCreationActual w)

/-- Each successor contains at least one creature. Its identity can vary. -/
def L2 : Prop := w ∈ M.frame.box {v | (M.population v).Nonempty}

/-- Presence is required at actuality as well as throughout its successors. -/
def NecessaryCreature (c : C) : Prop :=
  c ∈ M.population w ∧ w ∈ M.frame.box {v | c ∈ M.population v}

/-- Actual presence together with an accessible witness of absence. -/
def ContingentCreature (c : C) : Prop :=
  c ∈ M.population w ∧ w ∈ M.frame.dia {v | c ∉ M.population v}

/-- Local necessity with genuine variation elsewhere in the actual population. -/
def L1 : Prop := (∃ c, M.NecessaryCreature w c) ∧ ∃ d, M.ContingentCreature w d

/-- Refraining and two different inhabited populations are all accessible. -/
def L0 : Prop :=
  w ∈ M.frame.dia {v | M.population v = ∅} ∧
    ∃ u v, M.frame.access w u ∧ M.frame.access w v ∧
      (M.population u).Nonempty ∧ (M.population v).Nonempty ∧ M.population u ≠ M.population v

theorem l4_implies_l3 (h : M.L4) : M.L3 w :=
  h (M.thisCreationActual w) (show w ∈ M.thisCreationActual w from rfl)

/-- L3 is precisely persistence of all truths expressible about the population. -/
theorem l3_iff_population_predicates :
    M.L3 w ↔ ∀ Q : Set (Set C), M.population w ∈ Q → w ∈ M.frame.box (M.population ⁻¹' Q) := by
  constructor
  · intro h Q hQ v hv
    change M.population v ∈ Q
    rwa [show M.population v = M.population w from h v hv]
  · intro h
    exact h {M.population w} (Set.mem_singleton _)

/-- When the population identifies its world, determinism at every world recovers
global collapse. Injectivity supplies precisely the step from equal profiles to equal worlds. -/
theorem l4_iff_all_l3_of_injective (distinguishes : Function.Injective M.population) :
    M.L4 ↔ ∀ u, M.L3 u := by
  refine ⟨fun h u => M.l4_implies_l3 u h, fun h => M.frame.collapse_iff.mpr ?_⟩
  intro u v huv
  exact distinguishes (show M.population v = M.population u from h u v huv).symm

theorem l3_necessary_of_mem (h : M.L3 w) {c : C} (hc : c ∈ M.population w) :
    M.NecessaryCreature w c := by
  refine ⟨hc, fun v hv => ?_⟩
  change c ∈ M.population v
  rwa [show M.population v = M.population w from h v hv]

theorem necessary_implies_l2 {c : C} (h : M.NecessaryCreature w c) : M.L2 w :=
  fun v hv => ⟨c, h.2 v hv⟩

theorem l3_implies_l2 (populated : (M.population w).Nonempty) (h : M.L3 w) : M.L2 w := by
  obtain ⟨c, hc⟩ := populated
  exact M.necessary_implies_l2 w (M.l3_necessary_of_mem w h hc)

/-- One successor suffices to recover actual population from L2 under L3. -/
theorem l2_iff_actual_nonempty_of_l3 (h : M.L3 w) (available : ∃ v, M.frame.access w v) :
    M.L2 w ↔ (M.population w).Nonempty := by
  refine ⟨?_, fun pop => M.l3_implies_l2 w pop h⟩
  obtain ⟨v, hv⟩ := available
  intro h₂
  exact (show M.population v = M.population w from h v hv) ▸ h₂ v hv

theorem l1_implies_l2 (h : M.L1 w) : M.L2 w := by
  obtain ⟨⟨c, hc⟩, _⟩ := h
  exact M.necessary_implies_l2 w hc

theorem necessary_ne_contingent {c d : C} (hc : M.NecessaryCreature w c)
    (hd : M.ContingentCreature w d) : c ≠ d := by
  rintro rfl
  obtain ⟨v, hv, absent⟩ := hd.2
  exact absent (hc.2 v hv)

theorem l3_excludes_l1 (h : M.L3 w) : ¬ M.L1 w := by
  rintro ⟨_, d, hd⟩
  exact M.necessary_ne_contingent w (M.l3_necessary_of_mem w h hd.1) hd rfl

theorem l0_excludes_l2 (h : M.L0 w) : ¬ M.L2 w := by
  obtain ⟨v, hv, empty⟩ := h.1
  intro h₂
  exact (h₂ v hv).ne_empty empty

theorem l0_excludes_l3 (h : M.L0 w) : ¬ M.L3 w := by
  obtain ⟨u, v, hu, hv, _, _, distinct⟩ := h.2
  intro fixed
  exact distinct ((fixed u hu).trans (fixed v hv).symm)

/-- One empty successor witnesses the contingency of every actual individual at once. -/
theorem l0_all_actual_contingent (h : M.L0 w) {c : C} (hc : c ∈ M.population w) :
    M.ContingentCreature w c := by
  obtain ⟨v, hv, empty⟩ := h.1
  refine ⟨hc, v, hv, ?_⟩
  change c ∉ M.population v
  rw [show M.population v = ∅ from empty]
  exact Set.notMem_empty _

end CreationModel

section Grounding

open DDF.Reality.GroundAndContingency
  (GroundingFrame GroundingAdequacy SelfExistentGround contingentAt contingentAt_reaches_ground)

variable {E : Type*}

/-- Restrict existence to the designated creatures. A sustaining ground can lie outside this set. -/
def ofGrounding (K : KripkeFrame W) (D : GroundingFrame W E) (creatures : Set E) :
    CreationModel W creatures where
  frame := K
  population w := {c | D.existsAt w c.val}

/-- The contingent witness in L1 has a positive sustaining path from a self-existent
ground under grounding adequacy and well-founded dependence. -/
theorem l1_grounded_witness (K : KripkeFrame W) (D : GroundingFrame W E) (creatures : Set E)
    (law : GroundingAdequacy D) (wf : WellFounded D.sustains)
    (mixed : (ofGrounding K D creatures).L1 D.actual) :
    ∃ c d : creatures, c ≠ d ∧ (ofGrounding K D creatures).NecessaryCreature D.actual c ∧
      contingentAt K D D.actual d.val ∧
      ∃ g, SelfExistentGround D g ∧ Relation.TransGen D.sustains g d.val := by
  obtain ⟨⟨c, hc⟩, d, hd⟩ := mixed
  have contingent : contingentAt K D D.actual d.val := hd
  exact ⟨c, d, (ofGrounding K D creatures).necessary_ne_contingent D.actual hc hd, hc,
    contingent, contingentAt_reaches_ground D K law (wf.apply d.val) contingent⟩

end Grounding

section Agency

variable {Act : Type*}

/-- Every creative outcome in this agency specifies either no gift or one whole gift. -/
def ofCreativeAgency (A : CreativeAgency W C) : CreationModel W C where
  frame := A.frame
  population w := {c | A.outcome w = some c}

private theorem gift_population_nonempty (o : Option C) :
    ({c | o = some c} : Set C).Nonempty ↔ o ≠ none := by
  cases o <;> simp [Set.Nonempty]

/-- When the fitting menu is realized, necessary creation is exactly exclusion of refraining. -/
theorem l2_iff_refraining_unfitting (A : CreativeAgency W C) (w : W)
    (fitting : Option C → Prop) (laws : CreativeFreedom A w fitting)
    (perfect : w ∈ A.frame.box A.perfect) :
    (ofCreativeAgency A).L2 w ↔ ¬ fitting none := by
  have criterion := DDF.Reality.GroundAndContingency.necessary_effect_iff_all_fitting
    A w fitting laws perfect (· ≠ none)
  constructor
  · intro h fits
    exact criterion.mp (fun v hv => (gift_population_nonempty _).mp (h v hv)) none fits rfl
  · intro excludes v hv
    apply (gift_population_nonempty _).mpr
    exact criterion.mpr (fun o fits eq => excludes (eq ▸ fits)) v hv

/-- A whole-gift model cannot exhibit L1. Its two actual witnesses would be the same gift. -/
theorem single_gift_excludes_l1 (A : CreativeAgency W C) (w : W) :
    ¬ (ofCreativeAgency A).L1 w := by
  rintro ⟨⟨c, hc⟩, d, hd⟩
  have same : some c = some d := hc.1.symm.trans hd.1
  exact (ofCreativeAgency A).necessary_ne_contingent w hc hd (Option.some.inj same)

/-- The agency quantifies over all worlds, so its corresponding frame has universal access. -/
def ofAgency (A : Agency W Act C) : CreationModel W C where
  frame := KripkeFrame.universal W
  population w := {c | A.created w c}

/-- With universal access, equality to one designated population captures
the agency's persistence of positive creation facts from every candidate actuality. -/
theorem l3_iff_agency_collapse (A : Agency W Act C) (w : W) :
    (ofAgency A).L3 w ↔ ModalCollapse A := by
  constructor
  · intro h u c hc v
    have same : (ofAgency A).population u = (ofAgency A).population v :=
      (h u trivial).trans (h v trivial).symm
    exact (Set.ext_iff.mp same c).mp hc
  · intro h v _
    exact Set.ext fun c => ⟨fun hc => h v c hc w, fun hc => h w c hc v⟩

theorem l3_iff_intrinsic_content (A : Agency W Act C) (w : W)
    (simple : DivineSimplicity A) (laws : CreativeLaws A) :
    (ofAgency A).L3 w ↔ IntrinsicContent A :=
  (l3_iff_agency_collapse A w).trans
    (DDF.Rivals.ClassicalThomisticSimplicity.modalCollapse_iff_intrinsicContent simple laws)

end Agency

/-! ## Finite populations and accessible outcomes -/

/-- A finite set gives the successors of each world and another gives its population. -/
structure FinitePresentation (W C : Type*) where
  successors : W → Finset W
  roster : W → Finset C

namespace FinitePresentation

variable (T : FinitePresentation W C) (w : W)

def toModel : CreationModel W C where
  frame := ⟨fun u v => v ∈ T.successors u⟩
  population u := T.roster u

theorem l3_iff_rosters :
    T.toModel.L3 w ↔ ∀ v ∈ T.successors w, T.roster v = T.roster w :=
  ⟨fun h v hv => Finset.coe_inj.mp (h v hv), fun h v hv => Finset.coe_inj.mpr (h v hv)⟩

variable [DecidableEq C]

/-- Equal outcomes at different successors count once. -/
def outcomes : Finset (Finset C) := (T.successors w).image T.roster

theorem mem_outcomes {s : Finset C} : s ∈ T.outcomes w ↔ ∃ v ∈ T.successors w, T.roster v = s :=
  Finset.mem_image

theorem l2_iff_empty_notMem : T.toModel.L2 w ↔ ∅ ∉ T.outcomes w := by
  constructor
  · intro h empty
    obtain ⟨v, hv, eq⟩ := (T.mem_outcomes w).mp empty
    exact (Finset.nonempty_iff_ne_empty.mp (h v hv)) eq
  · intro h v hv
    apply Finset.nonempty_iff_ne_empty.mpr
    exact fun eq => h ((T.mem_outcomes w).mpr ⟨v, hv, eq⟩)

/-- The intersection of the actual roster with every accessible roster. -/
def persistentRoster : Finset C :=
  (T.roster w).filter fun c => ∀ v ∈ T.successors w, c ∈ T.roster v

/-- Exactly the mixed case has a positive, proper number of persistent actual creatures. -/
theorem l1_iff_persistent_count :
    T.toModel.L1 w ↔ 0 < (T.persistentRoster w).card ∧
      (T.persistentRoster w).card < (T.roster w).card := by
  have mem (c : C) : c ∈ T.persistentRoster w ↔ T.toModel.NecessaryCreature w c :=
    Finset.mem_filter
  constructor
  · rintro ⟨⟨c, hc⟩, d, hd⟩
    refine ⟨Finset.card_pos.mpr ⟨c, (mem c).mpr hc⟩, Finset.card_lt_card ?_⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun eq => ?_⟩
    have present : d ∈ T.persistentRoster w := eq ▸ hd.1
    exact T.toModel.necessary_ne_contingent w ((mem d).mp present) hd rfl
  · rintro ⟨positive, fewer⟩
    obtain ⟨c, hc⟩ := Finset.card_pos.mp positive
    obtain ⟨d, hd, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
    refine ⟨⟨c, (mem c).mp hc⟩, d, hd, ?_⟩
    by_contra noLoss
    apply missing
    refine (mem d).mpr ⟨hd, fun v hv => ?_⟩
    by_contra absent
    exact noLoss ⟨v, hv, absent⟩

/-- Count inhabited outcomes after erasing the empty roster. Counting worlds
instead would count two copies of one creation as alternative creations. -/
theorem l0_iff_outcome_count :
    T.toModel.L0 w ↔ ∅ ∈ T.outcomes w ∧ 1 < ((T.outcomes w).erase ∅).card := by
  constructor
  · rintro ⟨⟨e, he, empty⟩, u, v, hu, hv, pu, pv, distinct⟩
    have mem (x) (hx : x ∈ T.successors w) : T.roster x ∈ T.outcomes w :=
      (T.mem_outcomes w).mpr ⟨x, hx, rfl⟩
    refine ⟨(T.mem_outcomes w).mpr ⟨e, he, Finset.coe_inj.mp ?_⟩, Finset.one_lt_card.mpr ?_⟩
    · change (T.roster e : Set C) = ∅ at empty
      simpa only [Finset.coe_empty] using empty
    · exact ⟨_, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp pu, mem u hu⟩,
        _, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp pv, mem v hv⟩,
        fun eq => distinct (Finset.coe_inj.mpr eq)⟩
  · rintro ⟨empty, many⟩
    obtain ⟨e, he, eq⟩ := (T.mem_outcomes w).mp empty
    obtain ⟨s, hs, t, ht, distinct⟩ := Finset.one_lt_card.mp many
    obtain ⟨ps, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨pt, ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨u, hu, rfl⟩ := (T.mem_outcomes w).mp hs
    obtain ⟨v, hv, rfl⟩ := (T.mem_outcomes w).mp ht
    refine ⟨⟨e, he, ?_⟩, u, v, hu, hv, Finset.nonempty_iff_ne_empty.mpr ps,
      Finset.nonempty_iff_ne_empty.mpr pt, fun same => distinct (Finset.coe_inj.mp same)⟩
    change (T.roster e : Set C) = ∅
    simp [eq]

/-- L0 needs three accessible worlds even if several worlds share a population. -/
theorem three_successors_of_l0 (free : T.toModel.L0 w) : 3 ≤ (T.successors w).card := by
  obtain ⟨empty, many⟩ := (T.l0_iff_outcome_count w).mp free
  have withEmpty := Finset.card_erase_add_one empty
  have imageBound : (T.outcomes w).card ≤ (T.successors w).card := Finset.card_image_le
  omega

end FinitePresentation

/-! ## Exact implications and finite separating models -/

inductive Level
  | globalCollapse | determinate | existence | localNecessity | contingency
  deriving DecidableEq, Repr

namespace Level

def Holds (a : Level) (M : CreationModel W C) (w : W) : Prop :=
  match a with
  | .globalCollapse => M.L4
  | .determinate => M.L3 w
  | .existence => M.L2 w
  | .localNecessity => M.L1 w
  | .contingency => M.L0 w

/-- The implication relation at populated actualities, including reflexive consequences. -/
def Entails (a b : Level) : Prop :=
  a = b ∨ (a = .globalCollapse ∧ b = .determinate) ∨
    (b = .existence ∧ (a = .globalCollapse ∨ a = .determinate ∨ a = .localNecessity))

theorem entails_sound {a b : Level} (M : CreationModel W C) (w : W)
    (pop : (M.population w).Nonempty) (edge : Entails a b) : Holds a M w → Holds b M w := by
  rcases edge with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · exact id
  · exact M.l4_implies_l3 w
  · exact fun h => M.l3_implies_l2 w pop (M.l4_implies_l3 w h)
  · exact M.l3_implies_l2 w pop
  · exact M.l1_implies_l2 w

end Level

namespace Countermodels

open Level

/-- Each model designates the same inhabited alternative. -/
def actual : Option Bool := some false

/-- Fixed, exchanging, overlapping, and optionally empty populations on three worlds. -/
def roster : Level → Option Bool → Finset Bool
  | .existence, some true => {true}
  | .localNecessity, some false => {false, true}
  | .contingency, none => ∅
  | .contingency, some c => {c}
  | _, _ => {false}

/-- Only the global example restricts access to the diagonal. -/
def model (a : Level) : FinitePresentation (Option Bool) Bool where
  successors w := if a = .globalCollapse then {w} else Finset.univ
  roster := roster a

theorem populated (a : Level) : ((model a).toModel.population actual).Nonempty := by
  refine ⟨false, ?_⟩
  change false ∈ roster a actual
  cases a <;> decide

theorem equivalence_access (a : Level) : Equivalence (model a).toModel.frame.access := by
  by_cases h : a = .globalCollapse
  · have diagonal : (model a).toModel.frame.access = Eq := by
      funext u v
      simp [model, FinitePresentation.toModel, h, eq_comm]
    rw [diagonal]
    exact ⟨Eq.refl, Eq.symm, Eq.trans⟩
  · have allAccess (u v : Option Bool) : (model a).toModel.frame.access u v := by
      simp [model, FinitePresentation.toModel, h]
    exact ⟨fun u => allAccess u u, fun _ => allAccess _ _, fun _ _ => allAccess _ _⟩

/-- Each row realizes exactly the consequences of its named predicate. Computation
checks individual membership, accessible edges, and distinct populated outcomes. -/
theorem exact_row (a b : Level) : Holds b (model a).toModel actual ↔ Entails a b := by
  cases b with
  | globalCollapse =>
    change (∀ P : Set (Option Bool), P ⊆ (model a).toModel.frame.box P) ↔ _
    rw [KripkeFrame.collapse_iff]
    change (∀ u v, v ∈ (model a).successors u → u = v) ↔ _
    cases a <;> unfold Entails <;> decide
  | determinate =>
    rw [Holds, FinitePresentation.l3_iff_rosters]
    cases a <;> unfold Entails <;> decide
  | existence =>
    rw [Holds, FinitePresentation.l2_iff_empty_notMem]
    cases a <;> unfold Entails <;> decide
  | localNecessity =>
    rw [Holds, FinitePresentation.l1_iff_persistent_count]
    cases a <;> unfold Entails <;> decide
  | contingency =>
    rw [Holds, FinitePresentation.l0_iff_outcome_count]
    cases a <;> unfold Entails <;> decide

/-- Every failed implication has a populated finite equivalence-frame countermodel. -/
theorem separate {a b : Level} (missing : ¬ Entails a b) :
    Holds a (model a).toModel actual ∧ ¬ Holds b (model a).toModel actual :=
  ⟨(exact_row a a).mpr (Or.inl rfl), fun h => missing ((exact_row a b).mp h)⟩

/-- Accessible singleton populations can all be inhabited while sharing no individual. -/
theorem exchanging_individuals :
    (model .existence).toModel.L2 actual ∧
      ¬ ∃ c, (model .existence).toModel.NecessaryCreature actual c := by
  refine ⟨(exact_row .existence .existence).mpr (Or.inl rfl), ?_⟩
  rintro ⟨c, _, necessary⟩
  have present (v : Option Bool) : c ∈ roster .existence v := necessary v (by
    change v ∈ (Finset.univ : Finset (Option Bool))
    exact Finset.mem_univ v)
  cases c with
  | false => exact (by decide : false ∉ roster .existence (some true)) (present (some true))
  | true => exact (by decide : true ∉ roster .existence actual) (present actual)

/-- Population alone cannot supply a contingent second creature, even with two
distinct creatures present at every world. -/
theorem fixed_pair_without_l1 :
    let T : FinitePresentation Bool Bool := ⟨fun _ => Finset.univ, fun _ => {false, true}⟩
    T.toModel.L3 false ∧ false ∈ T.toModel.population false ∧
      true ∈ T.toModel.population false ∧ ¬ T.toModel.L1 false := by
  dsimp only
  have fixed : (FinitePresentation.toModel
      (⟨fun _ => Finset.univ, fun _ => {false, true}⟩ : FinitePresentation Bool Bool)).L3 false :=
    fun _ _ => rfl
  exact ⟨fixed, show false ∈ ({false, true} : Finset Bool) by decide,
    show true ∈ ({false, true} : Finset Bool) by decide, CreationModel.l3_excludes_l1 _ _ fixed⟩

/-- Dropping population breaks even L4 to L2 on a reflexive one-world frame. -/
theorem empty_creation_boundary :
    let M : CreationModel Unit Bool := ⟨KripkeFrame.universal Unit, fun _ => ∅⟩
    M.L4 ∧ M.L3 () ∧ ¬ M.L2 () ∧ ¬ M.L0 () := by
  dsimp only
  refine ⟨(KripkeFrame.universal Unit).collapse_of_subsingleton, fun _ _ => rfl,
    fun h => Set.not_nonempty_empty (h () trivial), ?_⟩
  rintro ⟨_, u, v, _, _, _, _, distinct⟩
  exact distinct rfl

/-- With just one possible nonempty creation, choosing between creating and
refraining realizes none of the five predicates, even at the populated world. -/
theorem single_optional_creation :
    let T : FinitePresentation Bool Unit :=
      ⟨fun _ => Finset.univ, fun created => if created then {()} else ∅⟩
    (T.toModel.population true).Nonempty ∧ ∀ a : Level, ¬ a.Holds T.toModel true := by
  let T : FinitePresentation Bool Unit :=
    ⟨fun _ => Finset.univ, fun created => if created then {()} else ∅⟩
  change (T.toModel.population true).Nonempty ∧ ∀ a : Level, ¬ a.Holds T.toModel true
  have pop : (T.toModel.population true).Nonempty := ⟨(), Finset.mem_singleton_self ()⟩
  have canRefrain : ¬ T.toModel.L2 true := (T.l2_iff_empty_notMem true).not.mpr (by decide)
  have varies : ¬ T.toModel.L3 true := fun h => canRefrain (T.toModel.l3_implies_l2 true pop h)
  refine ⟨pop, fun a => ?_⟩
  cases a with
  | globalCollapse => exact fun h => varies (T.toModel.l4_implies_l3 true h)
  | determinate => exact varies
  | existence => exact canRefrain
  | localNecessity => exact fun h => canRefrain (T.toModel.l1_implies_l2 true h)
  | contingency => exact (T.l0_iff_outcome_count true).not.mpr (by decide)

end Countermodels

/-- Validity over all small populated models is equivalent to membership in the
stated implication relation. A single finite example per antecedent proves completeness. -/
theorem implication_iff (a b : Level) :
    (∀ (W C : Type) (M : CreationModel W C) (w : W),
      (M.population w).Nonempty → a.Holds M w → b.Holds M w) ↔ a.Entails b := by
  constructor
  · intro valid
    have ha := (Countermodels.exact_row a a).mpr (Or.inl rfl)
    exact (Countermodels.exact_row a b).mp
      (valid _ _ _ _ (Countermodels.populated a) ha)
  · exact fun edge _ _ M w pop => Level.entails_sound M w pop edge

end DDF.Meta.ModalCollapseMasterTaxonomy
