import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Density
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

/-!
# Ranked dependencies, diploid descent, and record provenance

Edges point from supplier to recipient. A positive path witnesses a strict dependency.
The forward cone also contains its root, so it can bound the effects of revising the root.
Pedigree slots record choices of parent. Block traces additionally record choices of
parental homolog at each locus. A copy path records the history of one delivery.
An ordered list of copy operations can publish to several branches of a graph.
-/

namespace DDF.Foundations.CausalGraphsAndProvenance

open Relation

universe u v w

/-- Any strictly advancing clock orders the endpoints of a positive path. -/
theorem rank_lt_of_transGen {V : Type u} {T : Type v} [Preorder T] {edges : V → V → Prop}
    (rank : V → T) (advances : ∀ a b, edges a b → rank a < rank b) {a b : V}
    (path : TransGen edges a b) : rank a < rank b := by
  induction path with
  | single edge => exact advances _ _ edge
  | tail _ edge ih => exact lt_trans ih (advances _ _ edge)

/-- A directed graph with a natural number rank strictly increasing along each edge. -/
structure RankedDAG (V : Type u) where
  edges : V → V → Prop
  rank : V → ℕ
  rank_lt : ∀ a b, edges a b → rank a < rank b

/-- A set of vertices containing every immediate successor of each of its members. -/
def ForwardClosed {V : Type u} (edges : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ ⦃a b⦄, S a → edges a b → S b

theorem ForwardClosed.mem_of_path {V : Type u} {edges : V → V → Prop} {S : V → Prop}
    (closed : ForwardClosed edges S) {a b : V} (ha : S a) (path : ReflTransGen edges a b) :
    S b := by
  induction path with
  | refl => exact ha
  | tail _ edge ih => exact closed ih edge

/-- Isolation needs closure alone. It also holds for graphs with cycles. -/
theorem closedCone_isolation {V : Type u} {edges : V → V → Prop} {S : V → Prop}
    (closed : ForwardClosed edges S) {a b : V} (ha : S a) (hb : ¬ S b) :
    ¬ TransGen edges a b :=
  fun path => hb (closed.mem_of_path ha path.to_reflTransGen)

namespace RankedDAG

variable {V : Type u} (G : RankedDAG V)

/-- Positive reachability takes at least one edge. -/
abbrev Pos := TransGen G.edges

/-- Reflexive reachability includes the source itself. -/
abbrev Reach := ReflTransGen G.edges

theorem rank_lt_of_path {a b : V} (path : G.Pos a b) : G.rank a < G.rank b :=
  rank_lt_of_transGen G.rank G.rank_lt path

theorem wellFounded : WellFounded G.edges :=
  Subrelation.wf (fun {a b} => G.rank_lt a b) (measure G.rank).wf

theorem acyclic (a : V) : ¬ TransGen G.edges a a :=
  fun path => (Nat.lt_irrefl _) (G.rank_lt_of_path path)

theorem pos_iff_reach_ne (a b : V) : G.Pos a b ↔ G.Reach a b ∧ a ≠ b := by
  constructor
  · exact fun path => ⟨path.to_reflTransGen, fun h => G.acyclic a (h ▸ path)⟩
  · rintro ⟨path, ne⟩
    exact (reflTransGen_iff_eq_or_transGen.mp path).resolve_left ne.symm

/-- Inputs visible to a local rule are indexed by the actual incoming edges. -/
abbrev Rule (Value : Type v) (a : V) := ((p : {p // G.edges p a}) → Value) → Value

/-- Rank recursion evaluates even an infinite graph, with no finiteness assumption on fan-in. -/
def evaluate {Value : Type v} (rule : ∀ a, G.Rule Value a) (a : V) : Value :=
  rule a (fun p => evaluate rule p.1)
termination_by G.rank a
decreasing_by exact G.rank_lt _ _ p.2

/-- A revision of one local rule can change a computed value only inside its forward cone.
Taking `Value = Option α` also models deletion as a revision to the constant missing value. -/
theorem blastRadius_sound {Value : Type v} (before after : ∀ a, G.Rule Value a) (root : V)
    (same : ∀ a, a ≠ root → before a = after a) (a : V)
    (changed : G.evaluate before a ≠ G.evaluate after a) : ReflTransGen G.edges root a := by
  classical
  by_contra outside
  apply changed
  rw [evaluate, evaluate, same a (fun h => outside (h ▸ ReflTransGen.refl))]
  congr 1
  funext p
  by_contra diff
  exact outside ((blastRadius_sound before after root same p.1 diff).tail p.2)
termination_by G.rank a
decreasing_by exact G.rank_lt _ _ p.2

/-- Excise a vertex and its incident edges, retaining the ranks of the surviving vertices. -/
def deleteVertex (root : V) : RankedDAG {v : V // v ≠ root} where
  edges p q := G.edges p.1 q.1
  rank p := G.rank p.1
  rank_lt _ _ edge := G.rank_lt _ _ edge

/-- Outside the deleted vertex's forward cone, all reachability queries to the target
from surviving sources have the same answer in the induced subgraph. -/
theorem path_deleteVertex_iff {root : V} (a b : {v : V // v ≠ root})
    (outside : ¬ ReflTransGen G.edges root b.1) :
    ReflTransGen (G.deleteVertex root).edges a b ↔ ReflTransGen G.edges a.1 b.1 := by
  constructor
  · exact ReflTransGen.lift Subtype.val (fun _ _ edge => edge) a b
  · intro path
    suffices liftPath : ∀ {z : V}, ReflTransGen G.edges a.1 z → (¬ ReflTransGen G.edges root z) →
        ∀ hz : z ≠ root, ReflTransGen (G.deleteVertex root).edges a ⟨z, hz⟩ by
      exact liftPath path outside b.2
    intro z toZ
    induction toZ with
    | refl => exact fun _ _ => .refl
    | @tail p q _ edge ih =>
      intro hq _
      have hp : ¬ ReflTransGen G.edges root p := fun hit => hq (hit.tail edge)
      exact (ih hp (fun e => hp (e ▸ ReflTransGen.refl))).tail edge

/-- An executable closure certificate for a Boolean vertex predicate on a finite graph. -/
def closedB [Fintype V] [DecidableRel G.edges] (s : V → Bool) : Bool :=
  decide (∀ a b, s a = true → G.edges a b → s b = true)

@[simp] theorem closedB_eq_true [Fintype V] [DecidableRel G.edges] (s : V → Bool) :
    G.closedB s = true ↔ ForwardClosed G.edges (fun a => s a = true) := by
  simp only [closedB, decide_eq_true_eq]
  rfl

/-- A candidate cone contains its root and is closed under outgoing edges. -/
def ClosedCone (root : V) (s : V → Bool) : Prop :=
  s root = true ∧ ForwardClosed G.edges (fun a => s a = true)

theorem closedConeB_spec [Fintype V] [DecidableRel G.edges] (root : V) (s : V → Bool) :
    (s root && G.closedB s) = true ↔ G.ClosedCone root s := by
  simp [ClosedCone]

instance [Fintype V] [DecidableRel G.edges] (root : V) (s : V → Bool) :
    Decidable (G.ClosedCone root s) :=
  decidable_of_iff _ (G.closedConeB_spec root s)

/-- Predecessor support certifies that every marked vertex belongs to the root's cone.
Strict rank descent terminates the search for a path back to the root. -/
theorem exactCone_of_supported {root : V} {s : V → Bool} (closed : G.ClosedCone root s)
    (support : ∀ b, s b = true → b ≠ root → ∃ a, s a = true ∧ G.edges a b) (b : V) :
    s b = true ↔ G.Reach root b := by
  refine ⟨fun hb => ?_, closed.2.mem_of_path closed.1⟩
  induction b using G.wellFounded.induction with
  | h b ih =>
    by_cases atRoot : b = root
    · exact atRoot ▸ ReflTransGen.refl
    · obtain ⟨a, ha, edge⟩ := support b hb atRoot
      exact (ih a edge ha).tail edge

/-- Checking a complete edge list works for sparse graphs and permits repeated edges. -/
theorem closedOnEdges_iff (es : List (V × V)) (listed : ∀ a b, G.edges a b ↔ (a, b) ∈ es)
    (s : V → Bool) :
    es.all (fun e => !s e.1 || s e.2) = true ↔ ForwardClosed G.edges (fun v => s v = true) := by
  rw [List.all_eq_true]
  constructor
  · intro checked a b ha edge
    simpa [ha] using checked (a, b) ((listed a b).mp edge)
  · intro closed ⟨a, b⟩ mem
    cases ha : s a with
    | false => rfl
    | true => exact closed ha ((listed a b).mpr mem)

/-- Executable membership in the reflexive forward cone, computed from predecessor values. -/
def inConeB [Fintype V] [DecidableEq V] [DecidableRel G.edges] (root : V) (a : V) : Bool :=
  G.evaluate (fun v pred => decide (v = root ∨ ∃ p, pred p = true)) a

theorem inConeB_eq_true [Fintype V] [DecidableEq V] [DecidableRel G.edges] (root a : V) :
    G.inConeB root a = true ↔ ReflTransGen G.edges root a := by
  unfold inConeB
  rw [evaluate]
  simp only [decide_eq_true_eq]
  change (a = root ∨ ∃ p : {p // G.edges p a}, G.inConeB root p.1 = true) ↔ _
  constructor
  · rintro (rfl | ⟨p, hp⟩)
    · exact .refl
    · exact ((inConeB_eq_true root p.1).1 hp).tail p.2
  · intro path
    rcases path.cases_tail with h | ⟨p, hp, edge⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨p, edge⟩, (inConeB_eq_true root p).2 hp⟩
termination_by G.rank a
decreasing_by
  · exact G.rank_lt _ _ p.2
  · exact G.rank_lt _ _ edge

theorem closedB_isolation [Fintype V] [DecidableEq V] [DecidableRel G.edges] (s : V → Bool)
    (closed : G.closedB s = true) {a b : V} (ha : s a = true) (hb : s b = false) :
    G.inConeB a b = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have inside := ((G.closedB_eq_true s).1 closed).mem_of_path ha ((G.inConeB_eq_true a b).1 hit)
  simp [hb] at inside

end RankedDAG

/-- A generational pedigree. Each child has two distinct parents in the previous cohort.
At each locus each parent supplies one of its own two homologs to the child. The selector
can vary by child, parental side, and locus. -/
structure PedigreeGraph (Person : ℕ → Type u) (Locus : Type v) where
  parent : ∀ {n}, Person (n + 1) → Bool → Person n
  distinct : ∀ {n} (x : Person (n + 1)), Function.Injective (parent x)
  homolog : ∀ {n}, Person (n + 1) → Bool → Locus → Bool

namespace PedigreeGraph

variable {Person : ℕ → Type u} {Locus : Type v} (P : PedigreeGraph Person Locus)

/-- A pedigree edge retains the generation of both endpoints even when cohort types coincide. -/
inductive ParentEdge : (Σ n, Person n) → (Σ n, Person n) → Prop
  | ofParent {n} (x : Person (n + 1)) (side : Bool) : ParentEdge ⟨n, P.parent x side⟩ ⟨n + 1, x⟩

/-- The ordinary parent-to-child DAG of the pedigree. -/
def toRankedDAG : RankedDAG (Σ n, Person n) where
  edges := P.ParentEdge
  rank := Sigma.fst
  rank_lt := by
    rintro _ _ ⟨x, side⟩
    exact Nat.lt_succ_self _

/-- At a fixed locus, an edge identifies the parental homolog transmitted to a child copy. -/
inductive CopyEdge (locus : Locus) : ((Σ n, Person n) × Bool) → ((Σ n, Person n) × Bool) → Prop
  | inherited {n} (x : Person (n + 1)) (side : Bool) :
      CopyEdge locus (⟨n, P.parent x side⟩, P.homolog x side locus) (⟨n + 1, x⟩, side)

theorem CopyEdge.parentEdge {locus : Locus} {a b} (edge : P.CopyEdge locus a b) :
    P.ParentEdge a.1 b.1 := by
  cases edge with
  | inherited x side => exact .ofParent x side

/-- Homolog transmission at a locus has the same generation rank as the pedigree. -/
def copyDAG (locus : Locus) : RankedDAG ((Σ n, Person n) × Bool) where
  edges := P.CopyEdge locus
  rank a := a.1.1
  rank_lt _ _ edge := P.toRankedDAG.rank_lt _ _ edge.parentEdge

theorem parentPath_of_copyPath {locus : Locus} {a b} (path : (P.copyDAG locus).Pos a b) :
    P.toRankedDAG.Pos a.1 b.1 :=
  TransGen.lift Prod.fst (fun _ _ edge => CopyEdge.parentEdge P edge) a b path

/-- The person reached by a slot, read from the child towards the ancestral cohort. -/
def ancestorAt {n : ℕ} : (g : ℕ) → Person (n + g) → (Fin g → Bool) → Person n
  | 0, x, _ => x
  | g + 1, x, slot => ancestorAt g (P.parent x (slot 0)) (Fin.tail slot)

theorem ancestor_path {n : ℕ} (g : ℕ) (x : Person (n + g)) (slot : Fin g → Bool) :
    ReflTransGen P.toRankedDAG.edges ⟨n, P.ancestorAt g x slot⟩ ⟨n + g, x⟩ := by
  induction g with
  | zero => exact .refl
  | succ g ih => exact (ih _ (Fin.tail slot)).tail (.ofParent x (slot 0))

/-- If every parent of a member stays in the population at each generation, every
ancestral slot of each member stays in it as well. -/
theorem ancestorAt_mem_of_parents_mem (member : ∀ n, Person n → Prop)
    (parents_mem : ∀ {n} (x : Person (n + 1)), member (n + 1) x → ∀ side, member n (P.parent x side))
    {n : ℕ} (g : ℕ) (x : Person (n + g)) (hx : member (n + g) x) (slot : Fin g → Bool) :
    member n (P.ancestorAt g x slot) := by
  induction g with
  | zero => exact hx
  | succ g ih => exact ih _ (parents_mem x hx (slot 0)) (Fin.tail slot)

/-- Distinct ancestors in the cohort exactly `g` generations before `x`. -/
def ancestors {n : ℕ} [DecidableEq (Person n)] (g : ℕ) (x : Person (n + g)) : Finset (Person n) :=
  Finset.univ.image (P.ancestorAt g x)

theorem card_slots (g : ℕ) : Fintype.card (Fin g → Bool) = 2 ^ g := by
  simp

theorem card_ancestors_le {n : ℕ} [DecidableEq (Person n)] (g : ℕ) (x : Person (n + g)) :
    (P.ancestors g x).card ≤ 2 ^ g := by
  simpa only [ancestors, ← card_slots, Finset.card_univ] using
    (Finset.card_image_le (s := Finset.univ) (f := P.ancestorAt g x))

/-- The deficit in the number of people occurs exactly when two different slots coincide. -/
theorem pedigreeCollapse_iff {n : ℕ} [DecidableEq (Person n)] (g : ℕ) (x : Person (n + g)) :
    (P.ancestors g x).card < 2 ^ g ↔
      ∃ s t, s ≠ t ∧ P.ancestorAt g x s = P.ancestorAt g x t := by
  have slots : (Finset.univ : Finset (Fin g → Bool)).card = 2 ^ g := card_slots g
  rw [← slots, ancestors]
  constructor
  · intro deficit
    obtain ⟨s, _, t, _, ne, he⟩ := Finset.exists_ne_map_eq_of_card_image_lt deficit
    exact ⟨s, t, ne, he⟩
  · rintro ⟨s, t, ne, he⟩
    apply lt_of_le_of_ne Finset.card_image_le
    intro equal
    exact ne ((Finset.card_image_iff.mp equal) (Finset.mem_univ s) (Finset.mem_univ t) he)

/-- All slots occupied by one ancestor in a fixed cohort. Their density gives that
person's exact share when a single lineage is sampled uniformly over the slots. -/
def slotsOf {n : ℕ} [DecidableEq (Person n)] (g : ℕ) (x : Person (n + g)) (a : Person n) :
    Finset (Fin g → Bool) :=
  Finset.univ.filter fun slot => P.ancestorAt g x slot = a

/-- For a person occupying exactly one slot, the uniform share is the reciprocal of
`2 ^ g`. A genetic expectation interpretation requires a uniform lineage law. -/
theorem uniformShare_of_unique_slot {n : ℕ} [DecidableEq (Person n)] (g : ℕ)
    (x : Person (n + g)) (a : Person n) (unique : ∃! slot, P.ancestorAt g x slot = a) :
    (P.slotsOf g x a).dens = ((2 : ℚ≥0) ^ g)⁻¹ := by
  obtain ⟨slot, hit, only⟩ := unique
  have fiber : P.slotsOf g x a = {slot} := by
    ext t
    simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨only t, fun h => h ▸ hit⟩
  rw [fiber, Finset.dens_singleton, card_slots]
  norm_cast

/-- The source person and homolog of a single child copy at one locus, traced back `g` times. -/
def blockSource {n : ℕ} : (g : ℕ) → Person (n + g) → Bool → Locus → Person n × Bool
  | 0, x, copy, _ => (x, copy)
  | g + 1, x, copy, locus =>
    blockSource g (P.parent x copy) (P.homolog x copy locus) locus

/-- The distinct-parent field makes the child copy from each parent unique at every locus. -/
theorem directParent_one_homolog {n : ℕ} (x : Person (n + 1)) (side : Bool) (locus : Locus) :
    ∃! copy, (P.blockSource 1 x copy locus).1 = P.parent x side :=
  ⟨side, rfl, fun _ h => P.distinct x h⟩

/-- The one-generation trace unfolds to the parent and homolog specified by the selectors. -/
theorem directParent_source {n : ℕ} (x : Person (n + 1)) (side : Bool) (locus : Locus) :
    P.blockSource 1 x side locus = (P.parent x side, P.homolog x side locus) := rfl

/-- Iterating the homolog selector constructs an actual transmission path at the given locus. -/
theorem blockSource_path {n : ℕ} (g : ℕ) (x : Person (n + g)) (copy : Bool) (locus : Locus) :
    let origin := P.blockSource g x copy locus
    (P.copyDAG locus).Reach (⟨n, origin.1⟩, origin.2) (⟨n + g, x⟩, copy) := by
  induction g generalizing copy with
  | zero => exact .refl
  | succ g ih => exact (ih (P.parent x copy) (P.homolog x copy locus)).tail (.inherited x copy)

/-- Every block trace follows a genealogical slot in the same pedigree. -/
theorem blockSource_has_slot {n : ℕ} (g : ℕ) (x : Person (n + g)) (copy : Bool) (locus : Locus) :
    ∃ slot, P.ancestorAt g x slot = (P.blockSource g x copy locus).1 := by
  induction g generalizing copy with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ g ih =>
    obtain ⟨slot, h⟩ := ih (P.parent x copy) (P.homolog x copy locus)
    exact ⟨Fin.cons copy slot, by simpa [ancestorAt, blockSource] using h⟩

/-- Loci for which at least one of the two copies traces to `ancestor`. -/
def inheritedBlocks {n : ℕ} [DecidableEq (Person n)] [Fintype Locus]
    (g : ℕ) (x : Person (n + g)) (ancestor : Person n) : Finset Locus :=
  Finset.univ.filter fun locus => ∃ copy, (P.blockSource g x copy locus).1 = ancestor

/-- The set of loci inherited from a direct parent equals the whole panel, even when it is empty. -/
theorem directParent_inheritedBlocks_eq_univ {n : ℕ} [DecidableEq (Person n)] [Fintype Locus]
    (x : Person (n + 1)) (side : Bool) :
    P.inheritedBlocks 1 x (P.parent x side) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro locus
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.directParent_one_homolog x side locus).exists⟩

theorem directParent_inheritedBlocks_nonempty {n : ℕ} [DecidableEq (Person n)] [Fintype Locus]
    [Nonempty Locus] (x : Person (n + 1)) (side : Bool) :
    (P.inheritedBlocks 1 x (P.parent x side)).Nonempty := by
  rw [P.directParent_inheritedBlocks_eq_univ]
  exact Finset.univ_nonempty

/-- With a nonempty panel, an occupied slot with no transmitted locus has depth at least two. -/
theorem two_le_of_slot_zero_blocks {n g : ℕ} [DecidableEq (Person n)] [Fintype Locus]
    [Nonempty Locus] (x : Person (n + g)) (slot : Fin g → Bool)
    (zero : P.inheritedBlocks g x (P.ancestorAt g x slot) = ∅) : 2 ≤ g := by
  cases g with
  | zero =>
    obtain ⟨locus⟩ := ‹Nonempty Locus›
    have hit : locus ∈ P.inheritedBlocks 0 x (P.ancestorAt 0 x slot) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨false, rfl⟩⟩
    simp [zero] at hit
  | succ g =>
    cases g with
    | zero => exact ((P.directParent_inheritedBlocks_nonempty x (slot 0)).ne_empty zero).elim
    | succ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

/-- The descendant cohort is inhabited and this person occupies a slot for each of its members. -/
def UniversalAncestor {n : ℕ} (g : ℕ) (ancestor : Person n) : Prop :=
  Nonempty (Person (n + g)) ∧ ∀ x : Person (n + g), ∃ slot, P.ancestorAt g x slot = ancestor

theorem universalAncestor_iff_forall {n g : ℕ} [Nonempty (Person (n + g))] (a : Person n) :
    P.UniversalAncestor g a ↔ ∀ x : Person (n + g), ∃ slot, P.ancestorAt g x slot = a :=
  ⟨And.right, fun occupied => ⟨inferInstance, occupied⟩⟩

theorem UniversalAncestor.exists_descendant {n g : ℕ} {a : Person n}
    (universal : P.UniversalAncestor g a) :
    ∃ x : Person (n + g), ∃ slot, P.ancestorAt g x slot = a :=
  universal.1.elim fun x => ⟨x, universal.2 x⟩

/-- Four people per cohort. A child's second coordinate selects its pair of parents.
Every meiosis transmits the parent's second homolog throughout the tracked loci. -/
def fourPerson (Locus : Type v) : PedigreeGraph (fun _ => Bool × Bool) Locus where
  parent x side := (x.2, side)
  distinct _ := fun _ _ h => congrArg Prod.snd h
  homolog _ _ _ := true

private theorem fourPerson_false_slot (Locus : Type v) (k : ℕ) (x : Bool × Bool) :
    (fourPerson Locus).ancestorAt (n := 0) (k + 2) x (fun _ => false) = (false, false) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (x.2, false)

private theorem fourPerson_second_copy {Locus : Type v} (k : ℕ) (x : Bool × Bool) (locus : Locus) :
    ((fourPerson Locus).blockSource (n := 0) (k + 1) x true locus).1.2 = true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (x.2, true)

/-- At every depth of at least two the same founder is genealogically universal and supplies
zero tracked loci to every member of the four-person cohort, including for nonempty panels. -/
theorem universalAncestor_zero_blocks (Locus : Type v) [Fintype Locus] (g : ℕ) (hg : 2 ≤ g) :
    (fourPerson Locus).UniversalAncestor (n := 0) g (false, false) ∧
      ∀ x, (fourPerson Locus).inheritedBlocks (n := 0) g x (false, false) = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Nat.add_comm 2 k]
  refine ⟨⟨inferInstance, fun x => ⟨_, fourPerson_false_slot Locus k x⟩⟩, ?_⟩
  intro x
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro locus h
  obtain ⟨copy, hc⟩ := (Finset.mem_filter.mp h).2
  have ht := fourPerson_second_copy k (x.2, copy) locus
  change ((fourPerson Locus).blockSource (n := 0) (k + 1) (x.2, copy) true locus).1 =
    (false, false) at hc
  simp [hc] at ht

/-- On a nonempty panel, two generations is the sharp threshold in the four-person pedigree. -/
theorem fourPerson_universal_zero_blocks_iff (Locus : Type v) [Fintype Locus] [Nonempty Locus]
    (g : ℕ) :
    ((fourPerson Locus).UniversalAncestor (n := 0) g (false, false) ∧
      ∀ x, (fourPerson Locus).inheritedBlocks (n := 0) g x (false, false) = ∅) ↔ 2 ≤ g := by
  refine ⟨?_, universalAncestor_zero_blocks Locus g⟩
  rintro ⟨universal, zero⟩
  obtain ⟨x, slot, hit⟩ := universal.exists_descendant
  exact (fourPerson Locus).two_le_of_slot_zero_blocks x slot (hit ▸ zero x)

end PedigreeGraph

namespace DataLineage

variable {Site : Type u} {Record : Type v} {Verdict : Type w}

/-- A decision selects one operative store and interprets its record. -/
structure DecisionRule (Site : Type u) (Record : Type v) (Verdict : Type w) where
  consult : Site
  interpret : Record → Verdict

/-- Evaluate the rule on the records currently held at the sites. -/
def DecisionRule.run (rule : DecisionRule Site Record Verdict) (store : Site → Record) : Verdict :=
  rule.interpret (store rule.consult)

variable [DecidableEq Site]

/-- A single copy path, indexed by its last site and final store. Each step copies from
the record currently held at the previous step's destination. The empty path stays at the root. -/
inductive Propagation (G : RankedDAG Site) (root : Site) (initial : Site → Record) :
    Site → (Site → Record) → Prop
  | start : Propagation G root initial root initial
  | copy {p q store} : Propagation G root initial p store → G.edges p q →
      Propagation G root initial q (Function.update store q (store p))

theorem Propagation.value_at_last {G : RankedDAG Site} {root last : Site} {initial final : Site → Record}
    (chain : Propagation G root initial last final) : final last = initial root := by
  induction chain with
  | start => rfl
  | copy _ _ ih => simpa using ih

theorem Propagation.reachable {G : RankedDAG Site} {root last : Site} {initial final : Site → Record}
    (chain : Propagation G root initial last final) : ReflTransGen G.edges root last := by
  induction chain with
  | start => exact .refl
  | copy _ edge ih => exact ih.tail edge

/-- The source retains its initial record because a positive path cannot return to it. -/
theorem Propagation.value_at_root {G : RankedDAG Site} {root last : Site} {initial final : Site → Record}
    (chain : Propagation G root initial last final) : final root = initial root := by
  induction chain with
  | start => rfl
  | @copy p q store chain edge ih =>
    have ne := ((G.pos_iff_reach_ne root q).mp (TransGen.tail' chain.reachable edge)).2
    exact (Function.update_of_ne ne _ _).trans ih

/-- Each copy has a local write footprint. Stores outside the source cone retain
their initial contents after the whole sequence of copies. -/
theorem Propagation.agrees_outside {G : RankedDAG Site} {root last : Site} {initial final : Site → Record}
    (chain : Propagation G root initial last final) (s : Site) (outside : ¬ ReflTransGen G.edges root s) :
    final s = initial s := by
  induction chain with
  | start => rfl
  | @copy p q store chain edge ih =>
    have ne : s ≠ q := fun e => outside (e ▸ chain.reachable.tail edge)
    exact (Function.update_of_ne ne _ _).trans ih

/-- Every write on a single delivery path can reach the last site along its remaining edges. -/
theorem Propagation.agrees_unless_reaches_last {G : RankedDAG Site} {root last : Site}
    {initial final : Site → Record} (chain : Propagation G root initial last final)
    (s : Site) (outside : ¬ G.Reach s last) : final s = initial s := by
  induction chain with
  | start => rfl
  | @copy p q store _ edge ih =>
    have ne : s ≠ q := fun h => outside (h ▸ ReflTransGen.refl)
    exact (Function.update_of_ne ne _ _).trans (ih fun path => outside (path.tail edge))

/-- A sequence of actual copy operations exists exactly for the sites in the forward cone. -/
theorem propagation_iff_reachable (G : RankedDAG Site) (initial : Site → Record) (root last : Site) :
    (∃ final, Propagation G root initial last final) ↔ ReflTransGen G.edges root last := by
  constructor
  · exact fun ⟨_, chain⟩ => chain.reachable
  · intro path
    induction path with
    | refl => exact ⟨initial, .start⟩
    | tail _ edge ih =>
      obtain ⟨store, chain⟩ := ih
      exact ⟨_, chain.copy edge⟩

/-- An executable schedule of copies along certified edges. Each instruction reads the
store produced by the preceding instructions and may start on a different branch. -/
def applyCopies (G : RankedDAG Site) (store : Site → Record)
    (steps : List {e : Site × Site // G.edges e.1 e.2}) : Site → Record :=
  steps.foldl (fun current step => Function.update current step.1.2 (current step.1.1)) store

theorem Propagation.exists_schedule {G : RankedDAG Site} {root last : Site} {initial final : Site → Record}
    (chain : Propagation G root initial last final) : ∃ steps, applyCopies G initial steps = final := by
  induction chain with
  | start => exact ⟨[], rfl⟩
  | @copy p q store _ edge ih =>
    obtain ⟨steps, executed⟩ := ih
    refine ⟨steps ++ [⟨(p, q), edge⟩], ?_⟩
    simp only [applyCopies, List.foldl_append, List.foldl_cons, List.foldl_nil] at executed ⊢
    rw [executed]

/-- Publish a source record to a list of its direct replicas, in the supplied order. -/
def publishReplicas (G : RankedDAG Site) (source : Site) (store : Site → Record)
    (replicas : List {q // G.edges source q}) : Site → Record :=
  applyCopies G store (replicas.map fun q => ⟨(source, q.1), q.2⟩)

/-- All listed replicas receive the source value. Every unlisted site keeps its old value. -/
theorem publishReplicas_apply (G : RankedDAG Site) (source : Site) (store : Site → Record)
    (replicas : List {q // G.edges source q}) (s : Site) :
    publishReplicas G source store replicas s =
      if s ∈ replicas.map Subtype.val then store source else store s := by
  induction replicas generalizing store with
  | nil => simp [publishReplicas, applyCopies]
  | cons dest rest ih =>
    let next := Function.update store dest.1 (store source)
    change publishReplicas G source next rest s = _
    have ne := ((G.pos_iff_reach_ne source dest.1).mp (.single dest.2)).2
    have sourceValue : next source = store source := Function.update_of_ne ne _ _
    rw [ih, sourceValue]
    simp only [List.map_cons, List.mem_cons]
    by_cases listed : s ∈ rest.map Subtype.val
    · rw [ite_eq_left listed, ite_eq_left (Or.inr listed)]
    · rw [ite_eq_right listed]
      by_cases atDest : s = dest.1
      · rw [ite_eq_left (Or.inl atDest), atDest]
        exact Function.update_self ..
      · rw [ite_eq_right (not_or_intro atDest listed)]
        exact Function.update_of_ne atDest _ _

/-- Updating another store leaves fixed consultation observationally unchanged. -/
theorem run_update_elsewhere (rule : DecisionRule Site Record Verdict) (store : Site → Record)
    {source : Site} (apart : rule.consult ≠ source) (value : Record) :
    rule.run (Function.update store source value) = rule.run store :=
  congrArg rule.interpret (Function.update_of_ne apart value store)

/-- Verdict repair for an arbitrary initial store. The source write leaves the consulted
replica stale. Every copy path ending there repairs its verdict, as does rerouting the same
interpreter to the source in the corrected store. The source may already hold the value. -/
theorem stale_replica_repair (G : RankedDAG Site) (rule : DecisionRule Site Record Verdict)
    (store : Site → Record) (source : Site) (value : Record) (intended : Verdict)
    (path : TransGen G.edges source rule.consult) (stale : rule.run store ≠ intended)
    (correct : rule.interpret value = intended) :
    let corrected := Function.update store source value
    rule.run corrected ≠ intended ∧
      (∃ final, Propagation G source corrected rule.consult final) ∧
      (∀ final, Propagation G source corrected rule.consult final → rule.run final = intended) ∧
      ({rule with consult := source}).run corrected = intended := by
  dsimp only
  have apart := ((G.pos_iff_reach_ne source rule.consult).mp path).2.symm
  refine ⟨(run_update_elsewhere rule store apart value) ▸ stale,
    (propagation_iff_reachable G _ _ _).2 path.to_reflTransGen, ?_, ?_⟩
  · intro final chain
    simpa [DecisionRule.run, chain.value_at_last] using correct
  · simpa [DecisionRule.run] using correct

/-- A prior delivery to a distinct replica witnesses its provenance. If the old source
gave a wrong verdict, correction changes the source record while the replica retains
the delivered record. A new delivery or a change of consultation repairs the verdict. -/
theorem stale_replica_repair_of_prior_copy (G : RankedDAG Site) (rule : DecisionRule Site Record Verdict)
    (initial store : Site → Record) (source : Site) (value : Record) (intended : Verdict)
    (prior : Propagation G source initial rule.consult store) (apart : source ≠ rule.consult)
    (wrong : rule.interpret (initial source) ≠ intended) (correct : rule.interpret value = intended) :
    let corrected := Function.update store source value
    corrected rule.consult = initial source ∧ corrected source ≠ store source ∧
      rule.run corrected ≠ intended ∧
      (∃ final, Propagation G source corrected rule.consult final ∧ rule.run final = intended) ∧
      ({rule with consult := source}).run corrected = intended := by
  dsimp only
  have path := (G.pos_iff_reach_ne source rule.consult).2 ⟨prior.reachable, apart⟩
  have stale : rule.run store ≠ intended := by
    simpa only [DecisionRule.run, prior.value_at_last] using wrong
  obtain ⟨persists, ⟨final, chain⟩, delivered, rerouted⟩ :=
    stale_replica_repair G rule store source value intended path stale correct
  refine ⟨(Function.update_of_ne apart.symm _ _).trans prior.value_at_last, ?_,
    persists, ⟨final, chain, delivered final chain⟩, rerouted⟩
  rw [Function.update_self, prior.value_at_root]
  exact fun eq => wrong (eq ▸ correct)

end DataLineage

/-! ## Empty cohorts, empty panels, and a fork with two replicas -/

namespace BoundaryChecks

open PedigreeGraph DataLineage

private def cohort : ℕ → Type
  | 0 => Bool
  | _ + 1 => Empty

private def terminalPedigree : PedigreeGraph cohort Unit where
  parent x := nomatch x
  distinct x := nomatch x
  homolog x := nomatch x

example (a : Bool) : ¬ terminalPedigree.UniversalAncestor (n := 0) 1 a :=
  fun h => h.1.elim Empty.elim

example (x : Bool × Bool) (side : Bool) :
    (fourPerson (Fin 0)).inheritedBlocks (n := 0) 1 x ((fourPerson (Fin 0)).parent (n := 0) x side) = ∅ := by
  rw [directParent_inheritedBlocks_eq_univ]
  decide

example : (fourPerson Unit).UniversalAncestor (n := 0) 2 (false, false) ∧
    ∀ x, (fourPerson Unit).inheritedBlocks (n := 0) 2 x (false, false) = ∅ :=
  (fourPerson_universal_zero_blocks_iff Unit 2).2 (by decide)

private def forkGraph : RankedDAG (Option Bool) where
  edges a b := a = none ∧ b.isSome = true
  rank a := a.isSome.toNat
  rank_lt := by
    rintro _ b ⟨rfl, present⟩
    rw [present]
    decide

local instance : DecidableRel forkGraph.edges := fun a b =>
  inferInstanceAs (Decidable (a = none ∧ b.isSome = true))

example : forkGraph.closedB (· == none) = false ∧ forkGraph.closedB (· == some false) = true := by
  decide

#guard forkGraph.inConeB none (some false) && !forkGraph.inConeB (some false) (some true)

example : Function.update (Option.isNone (α := Bool)) none true = Option.isNone ∧
    ¬ ∃ initial, Propagation forkGraph none initial (some false) Option.isNone := by
  refine ⟨Function.update_eq_self .., ?_⟩
  rintro ⟨initial, chain⟩
  exact Bool.noConfusion (chain.value_at_root.trans chain.value_at_last.symm)

example : ∃ store, Propagation forkGraph none Option.isSome (some false) store ∧
    let rule : DecisionRule (Option Bool) Bool Bool := ⟨some false, id⟩
    let corrected := Function.update store none true
    rule.run corrected ≠ true ∧ ({rule with consult := none}).run corrected = true ∧
      ∃ final, Propagation forkGraph none corrected rule.consult final ∧ rule.run final = true := by
  let rule : DecisionRule (Option Bool) Bool Bool := ⟨some false, id⟩
  let store := Function.update (Option.isSome (α := Bool)) (some false) false
  have prior : Propagation forkGraph none Option.isSome rule.consult store := .copy .start ⟨rfl, rfl⟩
  obtain ⟨_, _, persists, delivery, rerouted⟩ :=
    stale_replica_repair_of_prior_copy forkGraph rule Option.isSome store none true true prior
      (by decide) (by decide) rfl
  exact ⟨store, prior, persists, rerouted, delivery⟩

private def published : Option Bool → Bool :=
  publishReplicas forkGraph none Option.isNone [⟨some false, rfl, rfl⟩, ⟨some true, rfl, rfl⟩]

example : published (some false) = true ∧ published (some true) = true ∧
    ¬ ∃ last, Propagation forkGraph none Option.isNone last published := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨last, chain⟩
  have fixed (b : Bool) (ne : some b ≠ last) : published (some b) = false := by
    apply chain.agrees_unless_reaches_last
    intro path
    have eq := (reflTransGen_iff_eq (r := forkGraph.edges) (a := some b)
      (fun _ edge => Option.some_ne_none b edge.1)).mp path
    exact ne eq.symm
  by_cases left : last = some false
  · subst last
    exact Bool.noConfusion (fixed true (by decide))
  · exact Bool.noConfusion (fixed false (Ne.symm left))

end BoundaryChecks

end DDF.Foundations.CausalGraphsAndProvenance
