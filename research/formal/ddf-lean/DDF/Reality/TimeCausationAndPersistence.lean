import DDF.Foundations.ModalAndOntology
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Relation

/-!
# Time, causal history, and persistence

A stage is an occurrence. A bearer is an equivalence class of stages. A directed
history can witness persistence when its transitions have the appropriate warrant.
Time, qualitative organization, and the attribution of an earlier act can each
be observed independently. The finite and infinite models below make these
distinctions testable.
-/

namespace DDF.Reality.TimeCausationAndPersistence

open CategoryTheory Function Relation
open DDF.Foundations
open CausalGraphsAndProvenance (RankedDAG)

universe u v

/-- The clock may be partially ordered. Each causal transition advances it. -/
structure CausalHistory (Stage Time : Type*) [Preorder Time] where
  step : Stage → Stage → Prop
  date : Stage → Time
  advances : ∀ {s t}, step s t → date s < date t

/-- The rank of a dependency graph serves as a clock for its causal history. -/
def _root_.DDF.Foundations.CausalGraphsAndProvenance.RankedDAG.toCausalHistory
    {S : Type*} (g : RankedDAG S) : CausalHistory S ℕ where
  step := g.edges
  date := g.rank
  advances := g.rank_lt _ _

theorem CausalHistory.earlier_of_ancestry {S T : Type*} [Preorder T]
    (h : CausalHistory S T) {s t : S} (path : TransGen h.step s t) : h.date s < h.date t :=
  CausalGraphsAndProvenance.rank_lt_of_transGen h.date (fun _ _ => h.advances) path

theorem CausalHistory.no_return {S T : Type*} [Preorder T] (h : CausalHistory S T)
    {s t : S} (path : TransGen h.step s t) : ¬ TransGen h.step t s :=
  fun back => lt_asymm (h.earlier_of_ancestry path) (h.earlier_of_ancestry back)

namespace CausalHistory

variable {S T : Type*} [Preorder T] (h : CausalHistory S T)

/-- Objects of the history's thin category. The wrapper leaves any order on
the client's original stage type available for independent use. -/
@[ext] structure Occurrence (h : CausalHistory S T) where
  stage : S

instance : PartialOrder h.Occurrence where
  le a b := ReflTransGen h.step a.stage b.stage
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm a b forward back := by
    rcases reflTransGen_iff_eq_or_transGen.mp forward with equal | path
    · exact Occurrence.ext equal.symm
    rcases reflTransGen_iff_eq_or_transGen.mp back with equal | reverse
    · exact Occurrence.ext equal
    · exact False.elim (h.no_return path reverse)

/-- Forget the causal warrant of an arrow and keep its chronological order. -/
def clockFunctor : h.Occurrence ⥤ T :=
  (show Monotone (fun o : h.Occurrence => h.date o.stage) from by
    intro a b arrow
    rcases reflTransGen_iff_eq_or_transGen.mp arrow with equal | path
    · exact le_of_eq (congrArg h.date equal.symm)
    · exact (h.earlier_of_ancestry path).le).functor

end CausalHistory

/-- A bearer has at most one stage at a given time. On a preordered clock,
mutual precedence expresses simultaneity even for different date values. -/
class PersistenceModel (Stage : Type u) (Time : outParam (Type v)) [Preorder Time] where
  date : Stage → Time
  identity : Setoid Stage
  separates : ∀ {s t}, date s ≤ date t → date t ≤ date s → identity.r s t → s = t

variable {S T : Type*}

/-- Numerical identity across stage descriptions. -/
def SameBearer [Preorder T] [m : PersistenceModel S T] (s t : S) : Prop := m.identity.r s t

/-- A bearer on which clients can index rights, authorship, or other predicates. -/
abbrev Bearer (S : Type*) {T : Type*} [Preorder T] [m : PersistenceModel S T] := Quotient m.identity

def bearerOf [Preorder T] [m : PersistenceModel S T] (s : S) : Bearer S := Quotient.mk m.identity s

/-- Quotient extensionality for all predicates on bearers. Equality to the
source class is one such predicate. -/
theorem accountability_iff_sameBearer [Preorder T] [m : PersistenceModel S T] (s t : S) :
    (∀ claim : Bearer S → Prop, claim (bearerOf s) ↔ claim (bearerOf t)) ↔ SameBearer s t := by
  constructor
  · intro allClaims
    exact Quotient.exact ((allClaims (bearerOf s = ·)).mp rfl)
  · intro same claim
    have eqClass : bearerOf s = bearerOf t := Quotient.sound same
    rw [eqClass]

/-- All predicates on the quotient transport along finite paths exactly when
each generating edge preserves its class. -/
theorem accountability_on_paths_iff [Preorder T] [PersistenceModel S T] (step : S → S → Prop) :
    (∀ ⦃s t⦄, ReflTransGen step s t →
      ∀ claim : Bearer S → Prop, claim (bearerOf s) ↔ claim (bearerOf t)) ↔
    (∀ ⦃s t⦄, step s t → SameBearer s t) := by
  constructor
  · intro paths s t edge
    exact (accountability_iff_sameBearer s t).mp (paths (.single edge))
  · intro edges s t path
    induction path with
    | refl => exact fun _ => Iff.rfl
    | tail _ edge ih =>
      exact fun claim => (ih claim).trans ((accountability_iff_sameBearer ..).mpr (edges edge) claim)

/-- The occurrence belongs to this bearer's past or present at assessment. -/
def AttributableAt [Preorder T] [m : PersistenceModel S T] (occurrence assessment : S) : Prop :=
  m.date occurrence ≤ m.date assessment ∧ SameBearer occurrence assessment

theorem attributableAt_self [Preorder T] [m : PersistenceModel S T] (s : S) : AttributableAt s s :=
  ⟨le_rfl, m.identity.refl s⟩

/-- Inclusion of the full past of one bearer in another stage's past. The
source stage itself witnesses necessity in this order lemma. -/
theorem historical_attribution_inclusion_iff [Preorder T] [m : PersistenceModel S T] (s t : S) :
    (∀ e, AttributableAt e s → AttributableAt e t) ↔ m.date s ≤ m.date t ∧ SameBearer s t := by
  constructor
  · intro keep
    exact keep s (attributableAt_self s)
  · rintro ⟨ordered, same⟩ e ⟨past, owner⟩
    exact ⟨past.trans ordered, m.identity.trans owner same⟩

/-- Two stages with the same full attribution history coincide, including
when the clock has distinct but mutually preceding readings. -/
theorem attribution_histories_equal_iff [Preorder T] [m : PersistenceModel S T] (s t : S) :
    (∀ e, AttributableAt e s ↔ AttributableAt e t) ↔ s = t := by
  constructor
  · intro agree
    obtain ⟨forward, same⟩ := (agree s).mp (attributableAt_self s)
    exact m.separates forward ((agree t).mpr (attributableAt_self t)).1 same
  · rintro rfl e
    rfl

/-- A nonempty record of a bearer's past suffices if its dates have the
assessment date as their least upper bound. This allows an unrecorded
assessment at a limit time. -/
theorem recorded_attribution_inclusion_iff [Preorder T] [m : PersistenceModel S T]
    (recorded : Set S) (s t : S) (witness : ∃ e ∈ recorded, AttributableAt e s)
    (coverage : IsLUB (m.date '' {e | e ∈ recorded ∧ AttributableAt e s}) (m.date s)) :
    (∀ e ∈ recorded, AttributableAt e s → AttributableAt e t) ↔ AttributableAt s t := by
  constructor
  · intro keep
    obtain ⟨e, logged, past⟩ := witness
    refine ⟨coverage.2 ?_, m.identity.trans (m.identity.symm past.2) (keep e logged past).2⟩
    rintro _ ⟨a, ⟨ha, fromSource⟩, rfl⟩
    exact (keep a ha fromSource).1
  · intro past e _ earlier
    exact (historical_attribution_inclusion_iff s t).mpr past e earlier

/-- A complete invariant for the equivalence closure of directed continuations.
Every stage has a path from its representative, and each edge preserves its origin. -/
theorem lineage_iff_common_origin {B : Type*} (step : S → S → Prop) (origin : S → B)
    (root : B → S) (conserved : ∀ ⦃s t⦄, step s t → origin s = origin t)
    (reachable : ∀ s, ReflTransGen step (root (origin s)) s) (s t : S) :
    EqvGen step s t ↔ origin s = origin t := by
  constructor
  · intro h
    induction h with
    | rel _ _ edge => exact conserved edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ left right => exact left.trans right
  · intro h
    have fromRoot := EqvGen.reflTransGen_le_eqvGen step _ _ (reachable s)
    rw [h] at fromRoot
    exact .trans _ _ _ (.symm _ _ fromRoot) (EqvGen.reflTransGen_le_eqvGen step _ _ (reachable t))

section Duplication

/-- This argument uses just symmetry and transitivity of the proposed identity. -/
theorem separated_successors_cannot_both_persist (I : Setoid S) {p x y : S}
    (distinct : ¬ I.r x y) : ¬ (I.r p x ∧ I.r p y) :=
  ModalAndOntology.not_both_related I.iseqv distinct p

theorem distinct_contemporaries_cannot_both_persist [Preorder T] [m : PersistenceModel S T]
    {p x y : S} (xy : m.date x ≤ m.date y) (yx : m.date y ≤ m.date x) (distinct : x ≠ y) :
    ¬ (SameBearer p x ∧ SameBearer p y) :=
  separated_successors_cannot_both_persist m.identity (fun same => distinct (m.separates xy yx same))

/-- The verdict depends only on the description of the pair. The world can
vary the other candidates present. -/
def IntrinsicVerdict {W X Q : Type*} (description : W → X → Q) (verdict : W → X → Prop) :=
  ∀ w v x y, description w x = description v y → (verdict w x ↔ verdict v y)

/-- Observable symmetries act on the immediate successors of the source.
The predecessor may have the very same description as both copies. -/
theorem symmetric_copies_excluded [Preorder T] [m : PersistenceModel S T] {Q : Type*}
    (h : CausalHistory S T) (quality : S → Q) {p x y : S}
    (left : h.step p x) (right : h.step p y) (together : m.date x = m.date y) (distinct : x ≠ y)
    (copies : quality x = quality y)
    (intrinsic : ModalAndOntology.ObservableInvariant
      (fun a : {s // h.step p s} => quality a.val) {a | SameBearer p a.val}) :
    ¬ SameBearer p x ∧ ¬ SameBearer p y := by
  have equiv := ModalAndOntology.indifference intrinsic (x := ⟨x, left⟩) (y := ⟨y, right⟩) copies
  have fork := distinct_contemporaries_cannot_both_persist (p := p) together.le together.ge distinct
  exact ⟨fun hx => fork ⟨hx, equiv.mp hx⟩, fun hy => fork ⟨equiv.mpr hy, hy⟩⟩

/-- Eligibility already incorporates the matching test. The remaining
uniqueness test counts the candidates eligible in this world. -/
abbrev SoleCandidate {W X : Type*} (eligible : W → X → Prop) (w : W) (x : X) : Prop :=
  ModalAndOntology.UniqueContinuation (fun _ _ => True) {y | eligible w y} x x

/-- Adding an eligible rival can reverse a uniqueness-based verdict while
preserving the entire intrinsic description of the original pair. -/
theorem rival_defeats_intrinsic_uniqueness {W X Q : Type*} (describe : W → X → Q)
    (eligible : W → X → Prop) {w v : W} {x y : X} (single : SoleCandidate eligible w x)
    (unchanged : describe w x = describe v x) (stillEligible : eligible v x)
    (rival : eligible v y) (distinct : y ≠ x) :
    eligible v x ∧ ¬ IntrinsicVerdict describe (SoleCandidate eligible) := by
  refine ⟨stillEligible, fun rule => ?_⟩
  have alone := (rule w v x x unchanged).mp single
  exact distinct (alone.2 ⟨rival, trivial⟩ alone.1)

namespace TwinComparison

/-- Record zero has a different qualitative description from the two copies. -/
def describe (_ : Bool) (x : Fin 3) : Bool := decide (x = 0)

def candidates : Bool → Set (Fin 3)
  | false => {1}
  | true => {1, 2}

def eligible (w : Bool) (x : Fin 3) : Prop := x ∈ candidates w

end TwinComparison

open TwinComparison in
theorem adding_a_twin_changes_the_verdict :
    describe false 1 = describe true 1 ∧ describe true 1 = describe true 2 ∧
      1 ∈ candidates false ∧ 1 ∈ candidates true ∧
      2 ∉ candidates false ∧ 2 ∈ candidates true ∧
      SoleCandidate eligible false 1 ∧ ¬ SoleCandidate eligible true 1 := by
  have verdicts := ModalAndOntology.uniquenessGate_changes_on_branch
    (dup := fun _ _ : Fin 3 => True) (p := 1) (x := 1) (y := 2) trivial trivial (by decide)
  exact ⟨rfl, rfl, rfl, by simp [candidates], (by decide : (2 : Fin 3) ≠ 1),
    by simp [candidates], verdicts⟩

open TwinComparison in
theorem twin_uniqueness_is_not_intrinsic : ¬ IntrinsicVerdict describe (SoleCandidate eligible) := by
  obtain ⟨unchanged, _, _, _, _, _, alone, branched⟩ := adding_a_twin_changes_the_verdict
  exact fun rule => branched ((rule false true 1 1 unchanged).mp alone)

/-- Mere inequality of records does not separate equivalence classes. -/
theorem equivalence_can_identify_distinct_records :
    ∃ (I : Setoid (Fin 3)) (p x y : Fin 3), p ≠ x ∧ p ≠ y ∧ x ≠ y ∧ I.r p x ∧ I.r p y :=
  ⟨⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩,
    0, 1, 2, by decide, by decide, by decide, trivial, trivial⟩

end Duplication

/-! ## Functional organization through material turnover -/

/-- Slots are functional positions. Their injective occupants are material
tokens. A directed edge records that one position maintains another. -/
structure Assembly (Slot Token Role : Type*) where
  occupant : Slot ↪ Token
  role : Slot → Role
  maintains : Slot → Slot → Prop

namespace Assembly

variable {A B M N R : Type*}

def material [Fintype A] (a : Assembly A M R) : Finset M := Finset.univ.map a.occupant

/-- Observable organization at the resolution of functional roles. -/
def roleSupport (a : Assembly A M R) (r s : R) : Prop :=
  ∃ i j, a.role i = r ∧ a.role j = s ∧ a.maintains i j

/-- The complete qualitative snapshot in fixed slot coordinates. -/
def labeledSnapshot (a : Assembly A M R) : (A → R) × (A → A → Prop) := (a.role, a.maintains)

/-- A bijection of slots preserves roles and directed maintenance edges. The
occupant embeddings induce a corresponding bijection between the occupied tokens. -/
structure SnapshotIso (a : Assembly A M R) (b : Assembly B N R) where
  slots : A ≃ B
  roles : ∀ i, a.role i = b.role (slots i)
  edges : ∀ i j, a.maintains i j ↔ b.maintains (slots i) (slots j)

noncomputable def SnapshotIso.occupiedTokens {a : Assembly A M R} {b : Assembly B N R}
    (iso : SnapshotIso a b) : Set.range a.occupant ≃ Set.range b.occupant :=
  (Equiv.ofInjective a.occupant a.occupant.injective).symm.trans
    (iso.slots.trans (Equiv.ofInjective b.occupant b.occupant.injective))

theorem SnapshotIso.roleSupport_iff {a : Assembly A M R} {b : Assembly B N R}
    (iso : SnapshotIso a b) (r s : R) : a.roleSupport r s ↔ b.roleSupport r s := by
  constructor
  · rintro ⟨i, j, hi, hj, edge⟩
    exact ⟨_, _, (iso.roles i).symm.trans hi, (iso.roles j).symm.trans hj, (iso.edges i j).mp edge⟩
  · rintro ⟨i, j, hi, hj, edge⟩
    obtain ⟨i, rfl⟩ := iso.slots.surjective i
    obtain ⟨j, rfl⟩ := iso.slots.surjective j
    exact ⟨_, _, (iso.roles i).trans hi, (iso.roles j).trans hj, (iso.edges i j).mpr edge⟩

end Assembly

/-- A theory requiring a particular constituent throughout the life of each
bearer excludes persistence under total turnover. -/
theorem disjoint_material_excludes_persistence_with_core [Preorder T] [PersistenceModel S T] {Token : Type*}
    (parts : S → Finset Token) (core : Bearer S → Token)
    (present : ∀ s, core (bearerOf s) ∈ parts s) {s t : S} (apart : Disjoint (parts s) (parts t)) :
    ¬ SameBearer s t := by
  intro same
  have eqClass : bearerOf s = bearerOf t := Quotient.sound same
  exact Finset.disjoint_left.mp apart (present s) (eqClass ▸ present t)

/-- Two independently renewing stocks of material, observed on an unbounded clock. -/
structure RenewalStage where
  stock : Bool
  tick : ℕ
  deriving DecidableEq

namespace RenewalStage

def next (s : RenewalStage) : RenewalStage := ⟨s.stock, s.tick + 1⟩

def lineage : RankedDAG RenewalStage where
  edges s t := s.next = t
  rank := tick
  rank_lt := by rintro s _ rfl; exact Nat.lt_succ_self _

def history : CausalHistory RenewalStage ℕ := lineage.toCausalHistory

theorem reachable_from_birth (s : RenewalStage) :
    ReflTransGen history.step ⟨s.stock, 0⟩ s := by
  obtain ⟨stock, n⟩ := s
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (show history.step ⟨stock, n⟩ ⟨stock, n + 1⟩ from rfl)

/-- Clock order supplies only one of the two conditions for directed reachability. -/
theorem reachable_iff (s t : RenewalStage) :
    ReflTransGen history.step s t ↔ s.stock = t.stock ∧ s.tick ≤ t.tick := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨rfl, le_rfl⟩
    | tail _ edge ih =>
      obtain rfl := edge
      exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩
  · obtain ⟨a, n⟩ := s
    obtain ⟨b, m⟩ := t
    rintro ⟨rfl, h⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact .refl
    | succ d ih => exact ih.tail (show history.step ⟨a, n + d⟩ ⟨a, n + (d + 1)⟩ from rfl)

theorem lineage_iff_stock (s t : RenewalStage) : EqvGen history.step s t ↔ s.stock = t.stock :=
  lineage_iff_common_origin _ stock (fun k => ⟨k, 0⟩)
    (by rintro a _ (rfl : a.next = _); rfl) reachable_from_birth s t

instance : PersistenceModel RenewalStage ℕ where
  date := tick
  identity := EqvGen.setoid history.step
  separates := by
    rintro ⟨a, n⟩ ⟨b, m⟩ forward back same
    exact congrArg₂ RenewalStage.mk ((lineage_iff_stock _ _).mp same) (le_antisymm forward back)

/-- A birth record stays attributable at both visits, even when the proposed
transfer runs from tick two back to tick one. -/
theorem birth_record_does_not_determine_order (stock : Bool) :
    let birth : RenewalStage := ⟨stock, 0⟩
    let first : RenewalStage := ⟨stock, 1⟩
    let second : RenewalStage := ⟨stock, 2⟩
    AttributableAt birth second ∧ AttributableAt birth first ∧ ¬ AttributableAt second first := by
  exact ⟨⟨Nat.zero_le 2, (lineage_iff_stock _ _).mpr rfl⟩,
    ⟨Nat.zero_le 1, (lineage_iff_stock _ _).mpr rfl⟩, fun back => (by decide : ¬ 2 ≤ 1) back.1⟩

private def slotRole (i : Fin 3) : Bool := decide (i = 2)

/-- Three positions share two roles. A redundant self-maintenance edge at birth
disappears while reciprocal support between the two roles continues. -/
def assembly (s : RenewalStage) : Assembly (Fin 3) (Bool × ℕ) Bool where
  occupant := ⟨fun i => (s.stock, s.tick + i.val), by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Prod.snd h))⟩
  role := slotRole
  maintains i j := slotRole i ≠ slotRole j ∨
    (slotRole i = false ∧ slotRole j = false ∧ i ≠ j) ∨ (s.tick = 0 ∧ i = 0 ∧ j = 0)

theorem role_support_at_every_stage (s : RenewalStage) (r q : Bool) :
    s.assembly.roleSupport r q ↔ (r = false ∨ q = false) := by
  cases r <;> cases q
  · exact iff_of_true ⟨0, 1, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)⟩ (Or.inl rfl)
  · exact iff_of_true ⟨0, 2, rfl, rfl, Or.inl (by decide)⟩ (Or.inl rfl)
  · exact iff_of_true ⟨2, 0, rfl, rfl, Or.inl (by decide)⟩ (Or.inr rfl)
  · apply iff_of_false _ (by decide)
    rintro ⟨i, j, hi, hj, edge⟩
    change slotRole i = true at hi
    change slotRole j = true at hj
    rcases edge with h | ⟨h, _⟩ | ⟨_, rfl, _⟩
    · exact False.elim (h (hi.trans hj.symm))
    · simp [hi] at h
    · contradiction

theorem material_overlap_at_next (s : RenewalStage) :
    ∃ token, token ∈ s.assembly.material ∧ token ∈ s.next.assembly.material := by
  exact ⟨(s.stock, s.tick + 1),
    Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩,
    Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

/-- The exact turnover horizon of the three-position renewal stream. -/
theorem disjoint_material_iff (stock : Bool) {n m : ℕ} (ordered : n ≤ m) :
    Disjoint (assembly ⟨stock, n⟩).material (assembly ⟨stock, m⟩).material ↔ n + 3 ≤ m := by
  constructor
  · intro disjoint
    by_contra! early
    let i : Fin 3 := ⟨m - n, by omega⟩
    have common : (stock, m) ∈ (assembly ⟨stock, n⟩).material :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, by
        change (stock, n + (m - n)) = (stock, m)
        congr 1
        omega⟩
    exact Finset.disjoint_left.mp disjoint common
      (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  · intro apart
    apply Finset.disjoint_left.mpr
    intro token left right
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp left
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp right
    have dates : m + j.val = n + i.val := congrArg Prod.snd eq
    omega

/-- Overlapping matter cannot itself be an identity equivalence. -/
theorem material_overlap_is_not_transitive (stock : Bool) :
    let shares := fun n m => ¬ Disjoint (assembly ⟨stock, n⟩).material (assembly ⟨stock, m⟩).material
    ¬ (∀ i j k, shares i j → shares j k → shares i k) := by
  dsimp only
  intro trans
  have early := disjoint_material_iff stock (n := 0) (m := 2) (by decide)
  have late := disjoint_material_iff stock (n := 2) (m := 3) (by decide)
  have apart := (disjoint_material_iff stock (n := 0) (m := 3) (by decide)).mpr (by decide)
  exact trans 0 2 3 (fun h => (by decide : ¬ 0 + 3 ≤ 2) (early.mp h))
    (fun h => (by decide : ¬ 2 + 3 ≤ 3) (late.mp h)) apart

theorem persistence_through_complete_turnover (stock : Bool) :
    let s : RenewalStage := ⟨stock, 0⟩
    let t : RenewalStage := ⟨stock, 3⟩
    ReflTransGen history.step s t ∧ SameBearer s t ∧
      Disjoint s.assembly.material t.assembly.material ∧
      s.assembly.roleSupport = t.assembly.roleSupport := by
  refine ⟨reachable_from_birth ⟨stock, 3⟩, (lineage_iff_stock _ _).mpr rfl,
    (disjoint_material_iff stock (by decide)).mpr (by decide), ?_⟩
  funext r q
  exact propext ((role_support_at_every_stage _ r q).trans (role_support_at_every_stage _ r q).symm)

/-- Fraction of the tokens present at birth that still occupy a slot at tick
`n`. The denominator counts the actual initial occupants. -/
noncomputable def initialMaterialFraction (stock : Bool) (n : ℕ) : ℝ :=
  let initial := (assembly ⟨stock, 0⟩).material
  let current := (assembly ⟨stock, n⟩).material
  ((initial ∩ current).card : ℝ) / initial.card

/-- The same bearer loses its last original token by tick three. Every
exponential tracer with unit initial amount is still positive at that tick. -/
theorem turnover_observables_separate (stock : Bool) :
    initialMaterialFraction stock 0 = 1 ∧ initialMaterialFraction stock 3 = 0 ∧
      SameBearer (RenewalStage.mk stock 0) ⟨stock, 3⟩ ∧
      ¬ ∃ k : ℝ, ∀ n : ℕ,
        initialMaterialFraction stock n = DynamicalSystemsAndControl.decay 1 k n := by
  obtain ⟨_, same, disjoint, _⟩ := persistence_through_complete_turnover stock
  have exhausted : initialMaterialFraction stock 3 = 0 := by
    simp [initialMaterialFraction, Finset.disjoint_iff_inter_eq_empty.mp disjoint]
  refine ⟨by simp [initialMaterialFraction, Assembly.material], exhausted, same, ?_⟩
  rintro ⟨k, fits⟩
  exact (DynamicalSystemsAndControl.decay_pos zero_lt_one k (3 : ℕ)).ne'
    ((fits 3).symm.trans exhausted)

theorem persistence_without_snapshot_equality (stock : Bool) :
    let s : RenewalStage := ⟨stock, 0⟩
    let t : RenewalStage := ⟨stock, 3⟩
    SameBearer s t ∧ ¬ Nonempty (s.assembly.SnapshotIso t.assembly) := by
  refine ⟨(lineage_iff_stock _ _).mpr rfl, ?_⟩
  rintro ⟨iso⟩
  have edge := (iso.edges 0 0).mp (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  rcases edge with h | ⟨_, _, h⟩ | ⟨h, _⟩
  · exact h rfl
  · exact h rfl
  · contradiction

theorem snapshot_equality_without_persistence :
    let s : RenewalStage := ⟨false, 1⟩
    let t : RenewalStage := ⟨true, 3⟩
    Nonempty (s.assembly.SnapshotIso t.assembly) ∧ ¬ SameBearer s t := by
  refine ⟨⟨⟨Equiv.refl _, fun _ => rfl, ?_⟩⟩, fun same => Bool.noConfusion ((lineage_iff_stock _ _).mp same)⟩
  intro i j
  simp [assembly]

theorem identical_labeled_snapshots_on_independent_histories :
    let s : RenewalStage := ⟨false, 1⟩
    let t : RenewalStage := ⟨true, 3⟩
    s.assembly.labeledSnapshot = t.assembly.labeledSnapshot ∧ s.tick < t.tick ∧
      ¬ ReflTransGen history.step s t ∧ ¬ SameBearer s t := by
  refine ⟨?_, by decide, fun h => Bool.noConfusion ((reachable_iff _ _).mp h).1,
    snapshot_equality_without_persistence.2⟩
  simp [Assembly.labeledSnapshot, assembly]

/-- A time arrow between unrelated histories has no causal lift. -/
theorem clock_arrows_can_lack_causal_lifts :
    let s : history.Occurrence := ⟨⟨false, 1⟩⟩
    let t : history.Occurrence := ⟨⟨true, 3⟩⟩
    Nonempty (history.clockFunctor.obj s ⟶ history.clockFunctor.obj t) ∧ ¬ Nonempty (s ⟶ t) := by
  refine ⟨⟨homOfLE (by decide : 1 ≤ 3)⟩, ?_⟩
  rintro ⟨arrow⟩
  exact identical_labeled_snapshots_on_independent_histories.2.2.1 (leOfHom arrow)

end RenewalStage

/-! ## When can a proposed return relation be numerical identity? -/

/-- A return relation may be partial on both sides. No bearer can split or fuse. -/
structure PartialMatching {A B : Type*} (returns : A → B → Prop) : Prop where
  noSplit : ∀ ⦃a x y⦄, returns a x → returns a y → x = y
  noFusion : ∀ ⦃a b x⦄, returns a x → returns b x → a = b

private def matchedStages {A B : Type*} (returns : A → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => a = b
  | .inl a, .inr y => returns a y
  | .inr x, .inl b => returns b x
  | .inr x, .inr y => x = y

def PartialMatching.stageIdentity {A B : Type*} {returns : A → B → Prop}
    (matching : PartialMatching returns) : Setoid (A ⊕ B) where
  r := matchedStages returns
  iseqv := {
    refl := by intro a; cases a <;> rfl
    symm := by
      intro a b h
      cases a <;> cases b <;> first | exact Eq.symm h | exact h
    trans := by
      intro a b c h k
      cases a <;> cases b <;> cases c <;> simp only [matchedStages] at *
      all_goals first | exact matching.noFusion h k | exact matching.noSplit h k | grind
  }

/-- Exact extension theorem for two time slices. This allows permanent loss
and genuinely new subjects, with no assumption that every stage has a partner. -/
theorem realizable_return_iff_partial_matching {A B : Type*} (returns : A → B → Prop) :
    (∃ I : Setoid (A ⊕ B),
      (∀ a b, I.r (.inl a) (.inl b) → a = b) ∧
      (∀ x y, I.r (.inr x) (.inr y) → x = y) ∧
      (∀ a y, I.r (.inl a) (.inr y) ↔ returns a y)) ↔ PartialMatching returns := by
  constructor
  · rintro ⟨I, early, late, across⟩
    constructor
    · intro a x y h k
      exact late x y (I.trans (I.symm ((across ..).mpr h)) ((across ..).mpr k))
    · intro a b x h k
      exact early a b (I.trans ((across ..).mpr h) (I.symm ((across ..).mpr k)))
  · intro matching
    exact ⟨matching.stageIdentity, fun _ _ h => h, fun _ _ h => h, fun _ _ => Iff.rfl⟩

/-- In a restricted population, a qualitative criterion can work. For two copies
of the same population the exact condition is injectivity of the description. -/
theorem qualitative_matching_iff_injective {A Q : Type*} (quality : A → Q) :
    PartialMatching (fun a b => quality a = quality b) ↔ Injective quality := by
  constructor
  · intro matching a b eq
    exact matching.noSplit (a := a) rfl eq
  · intro separates
    constructor
    · intro a x y h k
      exact separates (h.symm.trans k)
    · intro a b x h k
      exact separates (h.trans k.symm)

/-- Raw production causes between two time slices, including production of
replicas. Clients independently specify which continuations carry a bearer. -/
def productionHistory {A B : Type*} (produces : A → B → Prop) : CausalHistory (A ⊕ B) ℕ where
  date := Sum.elim (fun _ => 0) (fun _ => 1)
  step
    | .inl a, .inr b => produces a b
    | _, _ => False
  advances := by rintro (a | x) (b | y) edge <;> first | contradiction | exact Nat.zero_lt_one

/-- Explicit structures allow competing identities on the very same history. -/
@[instance_reducible] def PartialMatching.persistence {A B : Type*} {returns : A → B → Prop}
    (matching : PartialMatching returns) : PersistenceModel (A ⊕ B) ℕ where
  date := Sum.elim (fun _ => 0) (fun _ => 1)
  identity := matching.stageIdentity
  separates := by
    intro s t forward back same
    have simultaneous := le_antisymm forward back
    cases s <;> cases t <;> first
      | exact congrArg Sum.inl same
      | exact congrArg Sum.inr same
      | cases simultaneous

theorem PartialMatching.empty (A B : Type*) : PartialMatching (fun (_ : A) (_ : B) => False) := by
  constructor <;> intros <;> contradiction

/-- Each source produces its unique exact copy. On this shared, inhabited
history one interpretation preserves exactly the matching pairs and the
other replaces the whole population. -/
theorem solitary_causal_copy_underdetermines_identity (A : Type*) [Nonempty A] :
    let h := productionHistory (@Eq A)
    ∃ keep replace : PersistenceModel (A ⊕ A) ℕ,
      keep.date = h.date ∧ replace.date = h.date ∧
      (∃ a : A, h.step (.inl a) (.inr a)) ∧
      (∀ a y, h.step (.inl a) y ↔ y = .inr a) ∧
      (∀ a b, @SameBearer _ _ _ keep (.inl a) (.inr b) ↔ a = b) ∧
      (∀ a b, ¬ @SameBearer _ _ _ replace (.inl a) (.inr b)) := by
  have keep : PartialMatching (@Eq A) := (qualitative_matching_iff_injective id).mpr injective_id
  obtain ⟨source⟩ := ‹Nonempty A›
  refine ⟨keep.persistence, (PartialMatching.empty A A).persistence, rfl, rfl, ⟨source, rfl⟩,
    ?_, fun _ _ => Iff.rfl, fun _ _ => id⟩
  rintro a (b | b)
  · simp [productionHistory]
  · simp [productionHistory, eq_comm]

/-- Each source produces two distinct copies of its own quality. The source
persists as itself, and rejection of both copies is invariant among its actual
successors. Both qualitative values occur in the population. -/
theorem perfect_copy_fork_with_equal_predecessor :
    let h := productionHistory (fun (a : Bool) (b : Bool × Bool) => a = b.1)
    let quality : Bool ⊕ (Bool × Bool) → Bool := Sum.elim id Prod.fst
    ∃ m : PersistenceModel (Bool ⊕ (Bool × Bool)) ℕ, m.date = h.date ∧ ∀ label : Bool,
      let p := Sum.inl label
      let copy := fun b : Bool => Sum.inr (label, b)
      (∀ b, h.step p (copy b) ∧ quality p = quality (copy b)) ∧
        ModalAndOntology.ObservableInvariant (fun a : {s // h.step p s} => quality a.val)
          {a | @SameBearer _ _ _ m p a.val} ∧
        @SameBearer _ _ _ m p p ∧
        ¬ @SameBearer _ _ _ m p (copy false) ∧ ¬ @SameBearer _ _ _ m p (copy true) := by
  intro h quality
  let m := (PartialMatching.empty Bool (Bool × Bool)).persistence
  refine ⟨m, rfl, ?_⟩
  intro label p copy
  have rejected (a : {s // h.step p s}) : ¬ SameBearer p a.val := by
    rcases a with ⟨s | s, edge⟩
    · exact False.elim edge
    · exact id
  have inv : ModalAndOntology.ObservableInvariant (fun a : {s // h.step p s} => quality a.val)
      {a | SameBearer p a.val} := fun e a => iff_of_false (rejected a) (rejected (e.val a))
  refine ⟨fun _ => ⟨rfl, rfl⟩, inv, m.identity.refl p, ?_⟩
  exact symmetric_copies_excluded h quality (p := p) (x := copy false) (y := copy true)
    rfl rfl rfl (by simp [copy]) rfl inv

/-- A genuine causal fork with identical qualitative descriptions. One branch
can be selected consistently, at the cost of intrinsicness relative to that description. -/
theorem causal_fork_admits_extrinsic_selection :
    let h := productionHistory (fun (_ : Unit) (_ : Bool) => True)
    ∃ m : PersistenceModel (Unit ⊕ Bool) ℕ, m.date = h.date ∧
      (∀ b, h.step (.inl ()) (.inr b)) ∧
      @SameBearer _ _ _ m (.inl ()) (.inr false) ∧ ¬ @SameBearer _ _ _ m (.inl ()) (.inr true) ∧
      ¬ IntrinsicVerdict (fun (_ : Unit) (_ : Bool) => ())
        (fun _ b => @SameBearer _ _ _ m (.inl ()) (.inr b)) := by
  have matching : PartialMatching (fun (_ : Unit) (b : Bool) => b = false) := by
    constructor
    · intro _ x y hx hy
      exact hx.trans hy.symm
    · intros
      exact Subsingleton.elim _ _
  refine ⟨matching.persistence, rfl, fun _ => trivial, rfl, Bool.noConfusion, ?_⟩
  intro intrinsic
  exact Bool.noConfusion ((intrinsic () () false true rfl).mp rfl)

/-! ## Rival mechanisms of persistence across disruption -/

/-- These are hypotheses about particular transitions. A direct reconstitution
has no intermediate subject. Its clock can record zero or more vacant ticks.
An intermediate support can have a different type from the endpoint bodies. -/
inductive ContinuityRoute (Body : Type u) : Type (u + 1)
  | continuousEmbodiment
  | reconstitution (vacantTicks : ℕ) (resume : Body ≃ Body)
  | intermediateState (Support : Type u) (enter : Body ≃ Support) (leave : Support ≃ Body)

namespace ContinuityRoute

variable {B : Type u}

def Interior : ContinuityRoute B → Type u
  | .continuousEmbodiment => B
  | .reconstitution .. => PEmpty
  | .intermediateState support .. => support

def destination : ContinuityRoute B → B ≃ B
  | .continuousEmbodiment => Equiv.refl _
  | .reconstitution _ resume => resume
  | .intermediateState _ enter leave => enter.trans leave

end ContinuityRoute

/-- The type of an interval stage records what that route allows to exist. -/
inductive DisruptionStage {B : Type u} (route : ContinuityRoute B)
  | before (body : B)
  | during (support : route.Interior)
  | after (body : B)

namespace DisruptionStage

variable {B : Type u} {r : ContinuityRoute B}

def date : DisruptionStage r → ℕ
  | .before _ => 0
  | .during _ => 1
  | .after _ => match r with
    | .reconstitution vacant _ => vacant + 1
    | _ => 2

def Embodied : DisruptionStage r → Prop
  | .before _ | .after _ => True
  | .during _ => match r with
    | .continuousEmbodiment => True
    | _ => False

/-- Generators for the three hypotheses. There is no common postulated
identity tag on stages. The relation on endpoints is computed from these edges. -/
inductive Continuation : {r : ContinuityRoute B} → DisruptionStage r → DisruptionStage r → Prop
  | sustain (b : B) : Continuation (r := .continuousEmbodiment) (.before b) (.during b)
  | renew (b : B) : Continuation (r := .continuousEmbodiment) (.during b) (.after b)
  | reconstitute (n : ℕ) (f : B ≃ B) (b : B) :
      Continuation (r := .reconstitution n f) (.before b) (.after (f b))
  | enter {F : Type u} (e : B ≃ F) (l : F ≃ B) (b : B) :
      Continuation (r := .intermediateState F e l) (.before b) (.during (e b))
  | leave {F : Type u} (e : B ≃ F) (l : F ≃ B) (s : F) :
      Continuation (r := .intermediateState F e l) (.during s) (.after (l s))

def history (r : ContinuityRoute B) : CausalHistory (DisruptionStage r) ℕ where
  step := Continuation
  date := date
  advances := by intro _ _ edge; cases edge <;> simp [date]

def origin (r : ContinuityRoute B) : DisruptionStage r → B
  | .before b => b
  | .after b => r.destination.symm b
  | .during s => match r with
    | .continuousEmbodiment => s
    | .reconstitution .. => nomatch s
    | .intermediateState _ enter _ => enter.symm s

theorem origin_conserved {s t : DisruptionStage r} (edge : Continuation s t) :
    origin r s = origin r t := by
  cases edge <;> simp [origin, ContinuityRoute.destination]

theorem reachable_from_origin (s : DisruptionStage r) :
    ReflTransGen Continuation (.before (origin r s)) s := by
  cases r with
  | continuousEmbodiment =>
    cases s with
    | before b => exact .refl
    | during b => exact .single (.sustain b)
    | after b => exact (ReflTransGen.single (Continuation.sustain b)).tail (.renew b)
  | reconstitution n f =>
    cases s with
    | before b => exact .refl
    | during absent => exact nomatch absent
    | after b =>
      have path := ReflTransGen.single (Continuation.reconstitute n f (f.symm b))
      simpa [origin, ContinuityRoute.destination] using path
  | intermediateState F e l =>
    cases s with
    | before b => exact .refl
    | during s =>
      change F at s
      obtain ⟨b, rfl⟩ := e.surjective s
      change ReflTransGen Continuation (before (route := .intermediateState F e l) (e.symm (e b)))
        (during (e b))
      rw [e.symm_apply_apply]
      exact .single (.enter e l b)
    | after b =>
      have first := ReflTransGen.single (Continuation.enter e l (e.symm (l.symm b)))
      simp only [Equiv.apply_symm_apply] at first
      have path := first.tail (Continuation.leave e l (l.symm b))
      simpa [origin, ContinuityRoute.destination] using path

theorem lineage_iff_origin (s t : DisruptionStage r) :
    EqvGen Continuation s t ↔ origin r s = origin r t :=
  lineage_iff_common_origin _ _ before (by intro _ _ h; exact origin_conserved h) reachable_from_origin s t

instance : PersistenceModel (DisruptionStage r) ℕ where
  date := date
  identity := EqvGen.setoid Continuation
  separates := by
    intro s t forward back same
    have when := le_antisymm forward back
    clear forward back
    have key := (lineage_iff_origin s t).mp same
    cases r <;> cases s <;> cases t <;>
      simp_all [date, origin, ContinuityRoute.destination]
    all_goals first | exact PEmpty.elim (by assumption) | exact Equiv.injective _ key

/-- Endpoint identity follows the route's transport, including a permutation
of the final body descriptions. -/
theorem sameBearer_before_after_iff (r : ContinuityRoute B) (a b : B) :
    SameBearer (before (route := r) a) (after b) ↔ r.destination a = b := by
  exact (lineage_iff_origin _ _).trans r.destination.eq_symm_apply

/-- Quotient extensionality applied to the endpoint classification. The
quantifier ranges over the entire predicate space of the quotient. -/
theorem transferred_claims_iff_destination (r : ContinuityRoute B) (a b : B) :
    (∀ claim : Bearer (DisruptionStage r) → Prop,
      claim (bearerOf (.before a)) ↔ claim (bearerOf (.after b))) ↔ r.destination a = b :=
  (accountability_iff_sameBearer ..).trans (sameBearer_before_after_iff r a b)

/-- Endpoint tests distinguish exactly the composite transport of each route.
Factorizations through the interval can differ even under complete endpoint agreement. -/
theorem endpoint_agreement_iff (first second : ContinuityRoute B) :
    (∀ a b, SameBearer (before (route := first) a) (after b) ↔
      SameBearer (before (route := second) a) (after b)) ↔ first.destination = second.destination := by
  simp only [sameBearer_before_after_iff]
  constructor
  · intro agreement
    exact Equiv.ext fun a => ((agreement a _).mp rfl).symm
  · intro equal
    simp [equal]

theorem three_routes_agree_on_returns {F : Type u} (passage : B ≃ F) (wait : ℕ) :
    let embodied := ContinuityRoute.continuousEmbodiment (Body := B)
    let direct := ContinuityRoute.reconstitution wait (Equiv.refl B)
    let supported := ContinuityRoute.intermediateState F passage passage.symm
    (∀ a b, SameBearer (before (route := embodied) a) (after b) ↔
      SameBearer (before (route := direct) a) (after b)) ∧
    (∀ a b, SameBearer (before (route := embodied) a) (after b) ↔
      SameBearer (before (route := supported) a) (after b)) := by
  constructor <;> apply (endpoint_agreement_iff ..).mpr
  · rfl
  · ext a
    simp [ContinuityRoute.destination]

/-- An embodied subject occurs strictly between the endpoints, with causal
transitions on both sides. -/
theorem embodied_interval (b : B) :
    ∃ s : DisruptionStage (.continuousEmbodiment (Body := B)),
      Continuation (.before b) s ∧ Continuation s (.after b) ∧ Embodied s ∧
      date (.before b : DisruptionStage .continuousEmbodiment) < date s ∧
      date s < date (.after b : DisruptionStage .continuousEmbodiment) :=
  ⟨.during b, .sustain b, .renew b, trivial, by simp [date], by simp [date]⟩

theorem supported_interval {F : Type u} (enter : B ≃ F) (leave : F ≃ B) (b : B) :
    let r := ContinuityRoute.intermediateState F enter leave
    ∃ s : DisruptionStage r, Continuation (.before b) s ∧
      Continuation s (.after (leave (enter b))) ∧ ¬ Embodied s ∧
      SameBearer (.before b) s :=
  ⟨.during (enter b), .enter enter leave b, .leave enter leave _, id,
    EqvGen.rel _ _ (.enter enter leave b)⟩

/-- A direct identity-bearing transition can cross a genuinely unoccupied clock interval. -/
theorem reconstitution_without_intervening_stage (n : ℕ) (f : B ≃ B) (b : B) :
    let r := ContinuityRoute.reconstitution n f
    Continuation (r := r) (.before b) (.after (f b)) ∧ SameBearer (before (route := r) b) (after (f b)) ∧
      ∀ s : DisruptionStage r, ¬ (0 < date s ∧ date s < n + 1) := by
  refine ⟨.reconstitute n f b, EqvGen.rel _ _ (.reconstitute n f b), ?_⟩
  intro s
  cases s with
  | before | after => simp [date]
  | during absent => exact nomatch absent

theorem immediate_reconstitution (f : B ≃ B) (b : B) :
    let r := ContinuityRoute.reconstitution 0 f
    SameBearer (before (route := r) b) (after (f b)) ∧
      date (after (route := r) (f b)) = date (before (route := r) b) + 1 :=
  ⟨EqvGen.rel _ _ (.reconstitute 0 f b), rfl⟩

/-- The same initial and final body labels, with identical elapsed time, give
opposite attributions in two coherent return histories. Each model has a unique
continuation from each source. -/
theorem matching_body_labels_underdetermine_accountability :
    let straight := ContinuityRoute.reconstitution 0 (Equiv.refl Bool)
    let exchanged := ContinuityRoute.reconstitution 0 Equiv.boolNot
    SameBearer (before (route := straight) false) (after false) ∧
      ¬ SameBearer (before (route := exchanged) false) (after false) ∧
      SameBearer (before (route := exchanged) false) (after true) := by
  exact ⟨(sameBearer_before_after_iff ..).mpr rfl,
    fun h => Bool.noConfusion ((sameBearer_before_after_iff ..).mp h),
    (sameBearer_before_after_iff ..).mpr rfl⟩

end DisruptionStage

end DDF.Reality.TimeCausationAndPersistence
