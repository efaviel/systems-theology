import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.ModalAndOntology
import Mathlib.Tactic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Constitutive Bearer, Two-Clock Restoration, Stage-Relative Privation, and Canon-Boundary Provenance

This standalone module formalizes three interconnected mathematical structures:

## Part I: Constitutive Bearer, Historical Occasion vs. Sustaining Condition, and Two-Clock Restoration
1. **Causal DAG Partition and Excision (`historical_occasion_not_sustaining_of_excision`,
   `historical_occasion_not_sustaining_after_excision`)**:
   A personal history is modeled as a finite directed acyclic causal graph (`CausalDAG`) whose
   active configuration partitions into a constitutive bearer identity `b`, essential capacities `E`,
   and mutable acquired scaffolding `A` containing a corrupted subset `D ⊆ A` and preserved
   genuine goods `G` disjoint from `D`. We separate `HistoricalOccasion H s g` (directed path
   reachability in the immutable historical DAG `H`) from `SustainingCondition S' s g` (active
   parent dependency in the post-repair sustaining DAG `S'`). Under the restoration operator
   `C* = Q(C \ D) ∪ N`, excising `D` and re-grounding surviving elements preserves `b`, `E`, and `G`
   while eliminating every sustaining edge and sustaining path from `D`.
2. **Two-Clock Non-Falsification and Reception-Capacity Circularity
   (`closed_self_update_cannot_cross_threshold`, `two_clock_preserves_truth_and_breaks_circularity`,
   `witness_two_clock_breaks_circularity`)**:
   Pairing an immutable historical-record clock (`histClock`, `histGraph`) with a mutable
   living-restoration state (`livingConfig`, `sustainingGraph`) proves that strict preservation of
   historical truth is compatible with complete post-excision renewal `C*`. When a damaged agent's
   reception capacity lies strictly below the self-repair threshold (`cap s₀ < τ`), no closed
   self-update orbit `C_{t+1} = F_internal(C_t)` can cross `τ`, whereas any external enabling
   restoration whose supply raises `cap C*` strictly above `τ` breaks circularity without
   falsifying `histGraph` (proved unconditionally on the concrete 5-node witness model in
   `witness_two_clock_breaks_circularity`).
3. **Bounded Essential Attainment with Unbounded Open Discovery
   (`bounded_essential_completion_with_infinite_discovery`)**:
   Maximal attainment of any finite essential capacity set `E` is jointly consistent with an
   infinite strictly increasing chain of future epistemic and relational discoveries
   `D_0 ⊂ D_1 ⊂ D_2 ⊂ ...` of unbounded cardinality.

## Part II: 3-Axis Developmental Orthogonality and Transformation-vs-Resurrection Factorization
1. **Stage-Relative Privation and 3-Axis Orthogonality (`stageAligned_iff_subset`,
   `future_incompletion_not_privation`, `three_axis_developmental_orthogonality`)**:
   Given a monotone developmental curriculum `dueAt : ℕ → Finset Cap`, `Privation curr possessed s`
   is defined as absence of a capacity due at the current stage `s` (`∃ c ∈ dueAt s, c ∉ possessed`),
   never mere absence of a strictly future-stage capacity. We prove orthogonality across the three
   axes `Formation × Stage-Relative Alignment × Consummation`: early finite agents can be 100%
   stage-aligned without defect, advanced-formation agents can suffer privation, and stage-aligned
   growth across stages does not collapse `Formation` into `Consummation`.
2. **Transformation-vs-Resurrection Route Factorization (`vitalPath_mortal_to_transformed_eq`,
   `death_not_necessary_for_transformation`, `resurrection_conditional_on_rupture`)**:
   In the free path category on `VitalState` with generating morphisms `directTransform`,
   `rupture`, `resurrect`, and `postResTransform`, every path from `mortalUnconsummated` to
   `transformedIncorruptible` equals either the death-free `directRoute` (length 1) or the
   rupture-conditioned `resurrectionRoute` (length 3, factoring through `dead` and `livingRestored`).
   Thus mortality rupture is not necessary for consummation, and `resurrect` is invoked if and only
   if rupture occurred.

## Part III: Canon-Boundary Entailment, Authorship-vs-Authority, Lost-Source Provenance, and Address Modes
1. **Canon-Boundary Conditional Entailment (`entails_mono_corpus`,
   `boundary_sensitivity_of_independent_premise`,
   `entailment_monotone_in_canon_and_sensitive_to_boundary`)**:
   Semantic entailment is monotone in corpus inclusion (`C₁ ⊆ C₂`), yet strictly boundary-sensitive:
   there exist `C₁ ⊂ C₂` and propositions `p` entailed by `C₂` while semantically underdetermined
   under `C₁`.
2. **Authorship-vs-Authority Dissociation (`no_functional_dependence_of_full_quadrant`,
   `authorship_and_authority_independent`)**:
   `NamedAuthorKnown : Doc → Bool` and `CommunityReceptionAuthority : Doc → Bool` realize all four
   truth combinations, proving neither property is a function of the other.
3. **Multi-Hop Lost-Source Provenance Bound (`chainFidelity_le_minHop`,
   `chainFidelity_strict_drop_of_lossy_extension`, `multiBranchRecovery_bounds`,
   `lost_source_chain_preserves_lower_bound_and_uncertainty`)**:
   Along a transmission chain `S_0 -> S_1 -> ... -> S_k` with lost intermediates and hop fidelities
   `p_i ∈ (0, 1]`, end-to-end fidelity equals `∏ p_i`, drops strictly whenever any hop is `< 1`,
   never exceeds the weakest hop `min_i p_i`, and is strictly lower-bounded above the strongest
   individual branch when independent extant branches witness `S_0`, while strictly preserving
   residual uncertainty (`< 1`) across finitely many lossy branches.
4. **3-Mode Address Decomposition and Defensive-Means Decoupling
   (`three_mode_address_non_collapsible`, `minimal_harm_excludes_lethal_and_retaliatory`,
   `defensive_means_decouples_from_lethal_intent`)**:
   Communicative address decomposes into `universalDeclarative`, `covenantalVocational`, and
   `situationalParticular`, forming a strict three-level scope chain that cannot collapse into any
   two-valued classification without merging distinct scopes. Harm-minimizing protective means
   selection strictly excludes both lethal force and retaliatory intent whenever a non-lethal,
   non-retaliatory sufficient restraint exists.
-/

namespace DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation

open DDF.Foundations

/-! ============================================================================
## Part I: Constitutive Bearer, Two-Clock Restoration, and Open Discovery
============================================================================ -/

/-! ### Section 1.1: Finite Causal DAGs and Historical Occasion vs. Sustaining Condition -/

/-- A finite directed acyclic causal graph (DAG) with vertex finset `nodes`, edge relation
`edge`, containment of edge endpoints inside `nodes`, and a strict topological rank witnessing
acyclicity (`edge u v → rank u < rank v`). -/
structure CausalDAG (V : Type*) where
  nodes : Finset V
  edge : V → V → Prop
  edge_mem_left : ∀ {u v : V}, edge u v → u ∈ nodes
  edge_mem_right : ∀ {u v : V}, edge u v → v ∈ nodes
  rank : V → ℕ
  rank_lt_of_edge : ∀ {u v : V}, edge u v → rank u < rank v

private def CausalDAG.toRankedDAG {V : Type*} (G : CausalDAG V) :
    CausalGraphsAndProvenance.RankedDAG V where
  edges := G.edge
  rank := G.rank
  rank_lt _ _ h := G.rank_lt_of_edge h

/-- Every nonempty directed path in a `CausalDAG` strictly increases topological rank. -/
theorem CausalDAG.rank_lt_of_path {V : Type*} (G : CausalDAG V) {u v : V}
    (h : Relation.TransGen G.edge u v) : G.rank u < G.rank v :=
  G.toRankedDAG.rank_lt_of_path h

/-- A `CausalDAG` has no nonempty directed cycle from any vertex to itself. -/
theorem CausalDAG.irrefl_path {V : Type*} (G : CausalDAG V) (u : V) :
    ¬ Relation.TransGen G.edge u u :=
  G.toRankedDAG.acyclic u

/-- Directed reachability in a `CausalDAG` is asymmetric. -/
theorem CausalDAG.acyclic {V : Type*} (G : CausalDAG V) {u v : V}
    (huv : Relation.TransGen G.edge u v) : ¬ Relation.TransGen G.edge v u :=
  fun hvu => G.toRankedDAG.acyclic u (huv.trans hvu)

/-- The source of any nonempty directed path lies in `G.nodes`. -/
theorem CausalDAG.left_mem_of_path {V : Type*} (G : CausalDAG V) {u v : V}
    (h : Relation.TransGen G.edge u v) : u ∈ G.nodes := by
  induction h with
  | single huv => exact G.edge_mem_left huv
  | tail _ _ ih => exact ih

/-- The target of any nonempty directed path lies in `G.nodes`. -/
theorem CausalDAG.right_mem_of_path {V : Type*} (G : CausalDAG V) {u v : V}
    (h : Relation.TransGen G.edge u v) : v ∈ G.nodes := by
  induction h with
  | single huv => exact G.edge_mem_right huv
  | tail _ hbc _ => exact G.edge_mem_right hbc

/-- `HistoricalOccasion H s g` holds iff node `s` is a strict causal ancestor of `g` in the
immutable historical causal DAG `H` (there is a nonempty directed path from `s` to `g`). -/
def HistoricalOccasion {V : Type*} (H : CausalDAG V) (s g : V) : Prop :=
  Relation.TransGen H.edge s g

/-- `SustainingCondition S' s g` holds iff `s` is an active direct sustaining parent of `g`
in the post-repair sustaining DAG `S'`. -/
def SustainingCondition {V : Type*} (S' : CausalDAG V) (s g : V) : Prop :=
  S'.edge s g

/-- `SustainingAncestor S' s g` holds iff `s` lies anywhere upstream of `g` in the active
post-repair sustaining DAG `S'`. -/
def SustainingAncestor {V : Type*} (S' : CausalDAG V) (s g : V) : Prop :=
  Relation.TransGen S'.edge s g

/-! ### Section 1.2: Personal Partition and Two-Clock Restoration Operator `C* = Q(C \ D) ∪ N` -/

/-- Partition of a person's active pre-restoration configuration into:
- constitutive bearer identity `bearer`,
- essential capacities `essential`,
- mutable acquired scaffolding `acquired`,
- corrupted acquired subset `corrupted ⊆ acquired`, and
- genuine preserved goods `preservedGoods` disjoint from `corrupted`. -/
structure PersonalPartition (V : Type*) [DecidableEq V] where
  bearer : V
  essential : Finset V
  acquired : Finset V
  corrupted : Finset V
  preservedGoods : Finset V
  bearer_notMem_essential : bearer ∉ essential
  bearer_notMem_acquired : bearer ∉ acquired
  essential_disjoint_acquired : Disjoint essential acquired
  corrupted_subset_acquired : corrupted ⊆ acquired
  goods_subset_config : preservedGoods ⊆ insert bearer (essential ∪ acquired)
  goods_disjoint_corrupted : Disjoint preservedGoods corrupted

/-- Total pre-restoration configuration `C = {b} ∪ E ∪ A`. -/
def PersonalPartition.config {V : Type*} [DecidableEq V] (P : PersonalPartition V) : Finset V :=
  insert P.bearer (P.essential ∪ P.acquired)

theorem PersonalPartition.bearer_notMem_corrupted {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) : P.bearer ∉ P.corrupted := by
  intro h
  exact P.bearer_notMem_acquired (P.corrupted_subset_acquired h)

theorem PersonalPartition.bearer_mem_surviving {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) : P.bearer ∈ P.config \ P.corrupted := by
  rw [Finset.mem_sdiff]
  exact ⟨Finset.mem_insert_self P.bearer (P.essential ∪ P.acquired), P.bearer_notMem_corrupted⟩

theorem PersonalPartition.essential_subset_surviving {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) : P.essential ⊆ P.config \ P.corrupted := by
  intro x hx
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left P.acquired hx), ?_⟩
  intro hxc
  exact Finset.disjoint_left.mp P.essential_disjoint_acquired hx (P.corrupted_subset_acquired hxc)

theorem PersonalPartition.goods_subset_surviving {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) : P.preservedGoods ⊆ P.config \ P.corrupted := by
  intro x hx
  rw [Finset.mem_sdiff]
  exact ⟨P.goods_subset_config hx, Finset.disjoint_left.mp P.goods_disjoint_corrupted hx⟩

/-- Restoration operator acting on a configuration relative to excised corrupted subset `D`:
- `reground` (`Q`) re-grounds surviving components `C \ D` without dropping them or
  reintroducing any element of `D`;
- `newSupply` (`N`) supplies fresh non-corrupt sustaining grounds disjoint from `D`. -/
structure RestorationOperator (V : Type*) [DecidableEq V] (D : Finset V) where
  reground : Finset V → Finset V
  newSupply : Finset V
  reground_preserves : ∀ S, S ⊆ reground S
  reground_disjoint_corrupted : ∀ S, Disjoint S D → Disjoint (reground S) D
  newSupply_disjoint_corrupted : Disjoint newSupply D

/-- Post-restoration living configuration `C* = Q(C \ D) ∪ N`. -/
def RestorationOperator.restoredConfig {V : Type*} [DecidableEq V] {D : Finset V}
    (R : RestorationOperator V D) (C : Finset V) : Finset V :=
  R.reground (C \ D) ∪ R.newSupply

theorem RestorationOperator.restoredConfig_disjoint_corrupted {V : Type*} [DecidableEq V]
    {D : Finset V} (R : RestorationOperator V D) (C : Finset V) :
    Disjoint (R.restoredConfig C) D := by
  have hsdiff : Disjoint (C \ D) D := by
    rw [Finset.disjoint_left]
    intro x hx
    exact (Finset.mem_sdiff.mp hx).2
  exact Finset.disjoint_union_left.mpr
    ⟨R.reground_disjoint_corrupted (C \ D) hsdiff, R.newSupply_disjoint_corrupted⟩

theorem RestorationOperator.corrupted_inter_restoredConfig_eq_empty {V : Type*} [DecidableEq V]
    {D : Finset V} (R : RestorationOperator V D) (C : Finset V) :
    D ∩ R.restoredConfig C = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  have hmem := Finset.mem_inter.mp hx
  exact Finset.disjoint_left.mp (R.restoredConfig_disjoint_corrupted C) hmem.2 hmem.1

theorem RestorationOperator.preserves_bearer {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) (R : RestorationOperator V P.corrupted) :
    P.bearer ∈ R.restoredConfig P.config := by
  exact Finset.mem_union_left R.newSupply (R.reground_preserves _ P.bearer_mem_surviving)

theorem RestorationOperator.preserves_essential {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) (R : RestorationOperator V P.corrupted) :
    P.essential ⊆ R.restoredConfig P.config := by
  intro x hx
  exact Finset.mem_union_left R.newSupply
    (R.reground_preserves _ (P.essential_subset_surviving hx))

theorem RestorationOperator.preserves_goods {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) (R : RestorationOperator V P.corrupted) :
    P.preservedGoods ⊆ R.restoredConfig P.config := by
  intro x hx
  exact Finset.mem_union_left R.newSupply
    (R.reground_preserves _ (P.goods_subset_surviving hx))

theorem RestorationOperator.contains_newSupply {V : Type*} [DecidableEq V]
    {D : Finset V} (R : RestorationOperator V D) (C : Finset V) :
    R.newSupply ⊆ R.restoredConfig C := by
  intro x hx
  exact Finset.mem_union_right (R.reground (C \ D)) hx

/-- General excision theorem: whenever `S'` is a post-repair sustaining DAG on vertex set
`C* = Q(C \ D) ∪ N`, no excised corrupted node `s ∈ D` can remain a sustaining parent or
sustaining ancestor of any node `g` (regardless of whether `s` was a historical occasion of `g`
in an immutable historical DAG `H`), while constitutive bearer `b`, essential capacities `E`,
and every preserved good `g ∈ G` persist intact in `C*`. -/
theorem historical_occasion_not_sustaining_of_excision {V : Type*} [DecidableEq V]
    (S' : CausalDAG V) (P : PersonalPartition V) (R : RestorationOperator V P.corrupted)
    (hS' : S'.nodes = R.restoredConfig P.config)
    {s g : V} (hs : s ∈ P.corrupted) (hg : g ∈ P.preservedGoods) :
    ¬ SustainingCondition S' s g ∧
    ¬ SustainingAncestor S' s g ∧
    P.bearer ∈ R.restoredConfig P.config ∧
    P.essential ⊆ R.restoredConfig P.config ∧
    g ∈ R.restoredConfig P.config ∧
    P.corrupted ∩ R.restoredConfig P.config = ∅ := by
  have hnoAnc : ¬ SustainingAncestor S' s g := by
    intro hpath
    have hsNode : s ∈ S'.nodes := S'.left_mem_of_path hpath
    rw [hS'] at hsNode
    exact Finset.disjoint_left.mp (R.restoredConfig_disjoint_corrupted P.config) hsNode hs
  have hnoCond : ¬ SustainingCondition S' s g := by
    intro hedge
    exact hnoAnc (Relation.TransGen.single hedge)
  exact ⟨hnoCond, hnoAnc, R.preserves_bearer P, R.preserves_essential P, R.preserves_goods P hg,
    R.corrupted_inter_restoredConfig_eq_empty P.config⟩

/-! ### Section 1.3: Explicit DAG and Excision Witness -/

/-- Canonical 5-node witness type separating constitutive bearer, essential capacity,
corrupted acquired scaffolding, preserved genuine good, and freshly supplied ground. -/
inductive WitnessNode
  | bearerNode
  | essentialNode
  | corruptCause
  | genuineGood
  | freshGround
  deriving DecidableEq

/-- Topological rank assignment shared by the historical DAG and the post-repair DAG. -/
def witnessRank : WitnessNode → ℕ
  | .bearerNode => 0
  | .essentialNode => 1
  | .freshGround => 1
  | .corruptCause => 2
  | .genuineGood => 3

/-- Directed edges of the pre-restoration historical DAG:
`bearerNode -> essentialNode -> corruptCause -> genuineGood`. -/
def witnessHistEdge : WitnessNode → WitnessNode → Prop
  | .bearerNode, .essentialNode => True
  | .essentialNode, .corruptCause => True
  | .corruptCause, .genuineGood => True
  | _, _ => False

/-- Directed edges of the post-repair sustaining DAG:
`bearerNode -> essentialNode`, `bearerNode -> freshGround -> genuineGood`. -/
def witnessSustEdge : WitnessNode → WitnessNode → Prop
  | .bearerNode, .essentialNode => True
  | .bearerNode, .freshGround => True
  | .freshGround, .genuineGood => True
  | _, _ => False

/-- Concrete historical causal DAG witnessing `corruptCause` as a strict ancestor of
`genuineGood`. -/
def witnessHistoricalDAG : CausalDAG WitnessNode where
  nodes := {.bearerNode, .essentialNode, .corruptCause, .genuineGood}
  edge := witnessHistEdge
  edge_mem_left := by
    intro u v h
    cases u <;> cases v <;> simp only [witnessHistEdge] at h <;> first | exact False.elim h | simp
  edge_mem_right := by
    intro u v h
    cases u <;> cases v <;> simp only [witnessHistEdge] at h <;> first | exact False.elim h | simp
  rank := witnessRank
  rank_lt_of_edge := by
    intro u v h
    cases u <;> cases v <;> simp only [witnessHistEdge] at h <;>
      first | exact False.elim h | (dsimp only [witnessRank]; omega)

/-- Concrete personal partition of the 4-node pre-restoration configuration. -/
def witnessPartition : PersonalPartition WitnessNode where
  bearer := .bearerNode
  essential := {.essentialNode}
  acquired := {.corruptCause, .genuineGood}
  corrupted := {.corruptCause}
  preservedGoods := {.genuineGood}
  bearer_notMem_essential := by simp
  bearer_notMem_acquired := by simp
  essential_disjoint_acquired := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_singleton, Finset.mem_insert] at hx hy
    subst hx
    rcases hy with h | h <;> cases h
  corrupted_subset_acquired := by
    intro x hx
    simp only [Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    exact Or.inl hx
  goods_subset_config := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp
  goods_disjoint_corrupted := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_singleton] at hx hy
    rw [hx] at hy
    cases hy

/-- Concrete restoration operator excising `corruptCause`, retaining surviving nodes via `id`,
and supplying `freshGround`. -/
def witnessRestoration : RestorationOperator WitnessNode witnessPartition.corrupted where
  reground := id
  newSupply := {.freshGround}
  reground_preserves := fun S => Finset.Subset.refl S
  reground_disjoint_corrupted := fun _ h => h
  newSupply_disjoint_corrupted := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [witnessPartition, Finset.mem_singleton] at hx hy
    rw [hx] at hy
    cases hy

/-- Concrete post-repair sustaining DAG re-grounding `genuineGood` in `freshGround` with
`corruptCause` completely absent. -/
def witnessSustainingDAG : CausalDAG WitnessNode where
  nodes := {.bearerNode, .essentialNode, .genuineGood, .freshGround}
  edge := witnessSustEdge
  edge_mem_left := by
    intro u v h
    cases u <;> cases v <;> simp only [witnessSustEdge] at h <;> first | exact False.elim h | simp
  edge_mem_right := by
    intro u v h
    cases u <;> cases v <;> simp only [witnessSustEdge] at h <;> first | exact False.elim h | simp
  rank := witnessRank
  rank_lt_of_edge := by
    intro u v h
    cases u <;> cases v <;> simp only [witnessSustEdge] at h <;>
      first | exact False.elim h | (dsimp only [witnessRank]; omega)

theorem witnessSustainingDAG_nodes_eq :
    witnessSustainingDAG.nodes = witnessRestoration.restoredConfig witnessPartition.config := by
  apply Finset.ext
  intro x
  simp only [witnessSustainingDAG, witnessRestoration, RestorationOperator.restoredConfig,
    witnessPartition, PersonalPartition.config, id_eq,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  cases x <;> simp

/-- **Part I, Theorem 1 (`historical_occasion_not_sustaining_after_excision`)**:
Exhibits an explicit finite causal DAG, personal partition, restoration operator
`C* = Q(C \ D) ∪ N`, and post-repair sustaining DAG `S'` such that:
1. `corruptCause ∈ D` is a strict historical occasion of genuine good `genuineGood ∈ G`;
2. after excising `D` and re-grounding via `Q` and `N`, `corruptCause` is neither a direct
   sustaining condition nor any sustaining ancestor of `genuineGood`;
3. `genuineGood` is actively re-grounded in the fresh non-corrupt supply `freshGround ∈ N`;
4. constitutive bearer `bearerNode`, essential capacities `E`, and genuine good `genuineGood`
   persist intact in `C*`;
5. `D ∩ C* = ∅`. -/
theorem historical_occasion_not_sustaining_after_excision :
    WitnessNode.corruptCause ∈ witnessPartition.corrupted ∧
    WitnessNode.genuineGood ∈ witnessPartition.preservedGoods ∧
    HistoricalOccasion witnessHistoricalDAG .corruptCause .genuineGood ∧
    ¬ SustainingCondition witnessSustainingDAG .corruptCause .genuineGood ∧
    ¬ SustainingAncestor witnessSustainingDAG .corruptCause .genuineGood ∧
    SustainingCondition witnessSustainingDAG .freshGround .genuineGood ∧
    witnessPartition.bearer ∈ witnessRestoration.restoredConfig witnessPartition.config ∧
    witnessPartition.essential ⊆ witnessRestoration.restoredConfig witnessPartition.config ∧
    WitnessNode.genuineGood ∈ witnessRestoration.restoredConfig witnessPartition.config ∧
    witnessPartition.corrupted ∩ witnessRestoration.restoredConfig witnessPartition.config = ∅ := by
  have hs : WitnessNode.corruptCause ∈ witnessPartition.corrupted := by
    simp [witnessPartition]
  have hg : WitnessNode.genuineGood ∈ witnessPartition.preservedGoods := by
    simp [witnessPartition]
  have hHist : HistoricalOccasion witnessHistoricalDAG .corruptCause .genuineGood :=
    Relation.TransGen.single (by trivial)
  obtain ⟨hNoCond, hNoAnc, hBearer, hEss, hGood, hDisj⟩ :=
    historical_occasion_not_sustaining_of_excision
      witnessSustainingDAG witnessPartition witnessRestoration
      witnessSustainingDAG_nodes_eq hs hg
  have hReGround : SustainingCondition witnessSustainingDAG .freshGround .genuineGood := by
    trivial
  exact ⟨hs, hg, hHist, hNoCond, hNoAnc, hReGround, hBearer, hEss, hGood, hDisj⟩

/-! ### Section 1.4: Two-Clock Non-Falsification and Reception-Capacity Circularity -/

/-- Two-clock state pairing an immutable historical-record clock (`histClock`, `histGraph`)
with a mutable living-restoration configuration and active sustaining DAG. -/
structure TwoClockState (V : Type*) [DecidableEq V] where
  histClock : ℕ
  histGraph : CausalDAG V
  livingConfig : Finset V
  sustainingGraph : CausalDAG V
  sustaining_nodes_eq : sustainingGraph.nodes = livingConfig

/-- Transition under a restoration operator: the historical clock strictly advances while the
historical DAG remains verbatim unchanged (zero falsification of past events), and the living
configuration transitions to `C* = Q(C \ D) ∪ N` with active sustaining DAG `S'`. -/
def TwoClockState.applyRestoration {V : Type*} [DecidableEq V]
    (st : TwoClockState V) {D : Finset V} (R : RestorationOperator V D)
    (S' : CausalDAG V) (hS' : S'.nodes = R.restoredConfig st.livingConfig) :
    TwoClockState V where
  histClock := st.histClock + 1
  histGraph := st.histGraph
  livingConfig := R.restoredConfig st.livingConfig
  sustainingGraph := S'
  sustaining_nodes_eq := hS'

/-- Reception-capacity circularity dynamical system:
- `cap : State → ℚ` measures active reception and self-repair capacity;
- `repairThreshold : ℚ` is the capacity required to self-generate sustaining supply `N`;
- `internalStep : State → State` models a closed internal self-update trapped strictly below
  `repairThreshold` whenever the current state is strictly sub-threshold. -/
structure ReceptionCircularitySystem (State : Type*) where
  cap : State → ℚ
  repairThreshold : ℚ
  internalStep : State → State
  subthreshold_trapped : ∀ s, cap s < repairThreshold → cap (internalStep s) < repairThreshold

/-- Discrete-time orbit `C_t` generated by iterating `internalStep` from initial state `s₀`. -/
def closedOrbit {State : Type*} (sys : ReceptionCircularitySystem State)
    (s₀ : State) : ℕ → State
  | 0 => s₀
  | t + 1 => sys.internalStep (closedOrbit sys s₀ t)

/-- Any sub-threshold non-increasing internal update satisfies the trapping condition. -/
def ReceptionCircularitySystem.ofNonIncreasing {State : Type*}
    (cap : State → ℚ) (repairThreshold : ℚ) (internalStep : State → State)
    (hnoninc : ∀ s, cap s < repairThreshold → cap (internalStep s) ≤ cap s) :
    ReceptionCircularitySystem State where
  cap := cap
  repairThreshold := repairThreshold
  internalStep := internalStep
  subthreshold_trapped := fun s hs => lt_of_le_of_lt (hnoninc s hs) hs

/-- Reception-capacity circularity theorem: if `cap s₀ < repairThreshold`, no finite number `t`
of closed internal self-updates can reach or cross `repairThreshold`. -/
theorem closed_self_update_cannot_cross_threshold {State : Type*}
    (sys : ReceptionCircularitySystem State) (s₀ : State)
    (h₀ : sys.cap s₀ < sys.repairThreshold) (t : ℕ) :
    sys.cap (closedOrbit sys s₀ t) < sys.repairThreshold := by
  induction t with
  | zero => exact h₀
  | succ n ih => exact sys.subthreshold_trapped (closedOrbit sys s₀ n) ih

/-- **Part I, Theorem 2 (`two_clock_preserves_truth_and_breaks_circularity`)**:
Historical-record immutability is strictly compatible with post-excision renewal `C*`, while
reception-capacity circularity traps every closed internal self-update strictly below threshold;
whenever the external enabling restoration supplies capacity strictly above threshold
(`hSupplyBreaks`), the post-restoration living state crosses above threshold with `histGraph`
preserved verbatim (instantiated unconditionally in `witness_two_clock_breaks_circularity`). -/
theorem two_clock_preserves_truth_and_breaks_circularity {V : Type*} [DecidableEq V]
    (P : PersonalPartition V) (R : RestorationOperator V P.corrupted)
    (st : TwoClockState V) (hCfg : st.livingConfig = P.config)
    (S' : CausalDAG V) (hS' : S'.nodes = R.restoredConfig st.livingConfig)
    (sys : ReceptionCircularitySystem (Finset V))
    (hDamaged : sys.cap st.livingConfig < sys.repairThreshold)
    (hSupplyBreaks : sys.repairThreshold < sys.cap (R.restoredConfig st.livingConfig)) :
    let st' := st.applyRestoration R S' hS'
    st'.histGraph = st.histGraph ∧
    (∀ u v : V, HistoricalOccasion st'.histGraph u v ↔ HistoricalOccasion st.histGraph u v) ∧
    st.histClock < st'.histClock ∧
    P.bearer ∈ st'.livingConfig ∧
    P.essential ⊆ st'.livingConfig ∧
    P.preservedGoods ⊆ st'.livingConfig ∧
    P.corrupted ∩ st'.livingConfig = ∅ ∧
    (∀ t : ℕ, sys.cap (closedOrbit sys st.livingConfig t) < sys.repairThreshold) ∧
    sys.repairThreshold < sys.cap st'.livingConfig := by
  dsimp only [TwoClockState.applyRestoration]
  have hBearer : P.bearer ∈ R.restoredConfig st.livingConfig := by
    rw [hCfg]
    exact R.preserves_bearer P
  have hEss : P.essential ⊆ R.restoredConfig st.livingConfig := by
    rw [hCfg]
    exact R.preserves_essential P
  have hGoods : P.preservedGoods ⊆ R.restoredConfig st.livingConfig := by
    rw [hCfg]
    exact R.preserves_goods P
  have hDisj : P.corrupted ∩ R.restoredConfig st.livingConfig = ∅ := by
    rw [hCfg]
    exact R.corrupted_inter_restoredConfig_eq_empty P.config
  refine ⟨rfl, ?_, Nat.lt_succ_self st.histClock, hBearer, hEss, hGoods, hDisj, ?_, hSupplyBreaks⟩
  · intro u v
    exact Iff.rfl
  · intro t
    exact closed_self_update_cannot_cross_threshold sys st.livingConfig hDamaged t

/-- Concrete rational capacity functional on `Finset WitnessNode` demonstrating non-vacuity of
`two_clock_preserves_truth_and_breaks_circularity`. -/
def witnessCap (S : Finset WitnessNode) : ℚ :=
  (if WitnessNode.bearerNode ∈ S then (1 / 2 : ℚ) else 0) +
  (if WitnessNode.essentialNode ∈ S then (1 / 4 : ℚ) else 0) +
  (if WitnessNode.corruptCause ∈ S then (-1 / 2 : ℚ) else 0) +
  (if WitnessNode.genuineGood ∈ S then (1 / 4 : ℚ) else 0) +
  (if WitnessNode.freshGround ∈ S then (1 : ℚ) else 0)

/-- Closed internal update that cannot synthesize the external ground `freshGround`. -/
def witnessInternalStep (S : Finset WitnessNode) : Finset WitnessNode :=
  S.erase .freshGround

theorem witnessCap_internalStep_le (S : Finset WitnessNode) :
    witnessCap (witnessInternalStep S) ≤ witnessCap S := by
  have hb : WitnessNode.bearerNode ∈ S.erase .freshGround ↔ WitnessNode.bearerNode ∈ S := by
    simp
  have he : WitnessNode.essentialNode ∈ S.erase .freshGround ↔ WitnessNode.essentialNode ∈ S := by
    simp
  have hc : WitnessNode.corruptCause ∈ S.erase .freshGround ↔ WitnessNode.corruptCause ∈ S := by
    simp
  have hg : WitnessNode.genuineGood ∈ S.erase .freshGround ↔ WitnessNode.genuineGood ∈ S := by
    simp
  have hf : WitnessNode.freshGround ∉ S.erase .freshGround := by
    simp
  have h1 : (if WitnessNode.bearerNode ∈ S.erase .freshGround then (1 / 2 : ℚ) else 0) =
      (if WitnessNode.bearerNode ∈ S then (1 / 2 : ℚ) else 0) := by
    by_cases h : WitnessNode.bearerNode ∈ S
    · rw [ite_eq_left (hb.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hb.mp h), ite_eq_right h]
  have h2 : (if WitnessNode.essentialNode ∈ S.erase .freshGround then (1 / 4 : ℚ) else 0) =
      (if WitnessNode.essentialNode ∈ S then (1 / 4 : ℚ) else 0) := by
    by_cases h : WitnessNode.essentialNode ∈ S
    · rw [ite_eq_left (he.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt he.mp h), ite_eq_right h]
  have h3 : (if WitnessNode.corruptCause ∈ S.erase .freshGround then (-1 / 2 : ℚ) else 0) =
      (if WitnessNode.corruptCause ∈ S then (-1 / 2 : ℚ) else 0) := by
    by_cases h : WitnessNode.corruptCause ∈ S
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]
  have h4 : (if WitnessNode.genuineGood ∈ S.erase .freshGround then (1 / 4 : ℚ) else 0) =
      (if WitnessNode.genuineGood ∈ S then (1 / 4 : ℚ) else 0) := by
    by_cases h : WitnessNode.genuineGood ∈ S
    · rw [ite_eq_left (hg.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hg.mp h), ite_eq_right h]
  have h5 : (if WitnessNode.freshGround ∈ S.erase .freshGround then (1 : ℚ) else 0) ≤
      (if WitnessNode.freshGround ∈ S then (1 : ℚ) else 0) := by
    rw [ite_eq_right hf]
    by_cases h : WitnessNode.freshGround ∈ S
    · rw [ite_eq_left h]
      norm_num
    · rw [ite_eq_right h]
  dsimp only [witnessCap, witnessInternalStep]
  linarith

/-- Concrete `ReceptionCircularitySystem` on `Finset WitnessNode` with repair threshold `1`. -/
def witnessCircularitySystem : ReceptionCircularitySystem (Finset WitnessNode) :=
  ReceptionCircularitySystem.ofNonIncreasing witnessCap 1 witnessInternalStep
    (fun S _ => witnessCap_internalStep_le S)

theorem witnessCap_damaged_eq : witnessCap witnessPartition.config = 1 / 2 := by
  have h1 : WitnessNode.bearerNode ∈ witnessPartition.config := by
    simp [witnessPartition, PersonalPartition.config]
  have h2 : WitnessNode.essentialNode ∈ witnessPartition.config := by
    simp [witnessPartition, PersonalPartition.config]
  have h3 : WitnessNode.corruptCause ∈ witnessPartition.config := by
    simp [witnessPartition, PersonalPartition.config]
  have h4 : WitnessNode.genuineGood ∈ witnessPartition.config := by
    simp [witnessPartition, PersonalPartition.config]
  have h5 : WitnessNode.freshGround ∉ witnessPartition.config := by
    simp [witnessPartition, PersonalPartition.config]
  dsimp only [witnessCap]
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5]
  norm_num

theorem witnessCap_restored_eq :
    witnessCap (witnessRestoration.restoredConfig witnessPartition.config) = 2 := by
  rw [← witnessSustainingDAG_nodes_eq]
  have h1 : WitnessNode.bearerNode ∈ witnessSustainingDAG.nodes := by
    simp [witnessSustainingDAG]
  have h2 : WitnessNode.essentialNode ∈ witnessSustainingDAG.nodes := by
    simp [witnessSustainingDAG]
  have h3 : WitnessNode.corruptCause ∉ witnessSustainingDAG.nodes := by
    simp [witnessSustainingDAG]
  have h4 : WitnessNode.genuineGood ∈ witnessSustainingDAG.nodes := by
    simp [witnessSustainingDAG]
  have h5 : WitnessNode.freshGround ∈ witnessSustainingDAG.nodes := by
    simp [witnessSustainingDAG]
  dsimp only [witnessCap]
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left h5]
  norm_num

/-- Initial pre-restoration two-clock witness state for the concrete 5-node model. -/
def witnessInitialState : TwoClockState WitnessNode where
  histClock := 0
  histGraph := witnessHistoricalDAG
  livingConfig := witnessPartition.config
  sustainingGraph := witnessHistoricalDAG
  sustaining_nodes_eq := by
    apply Finset.ext
    intro x
    simp only [witnessHistoricalDAG, witnessPartition, PersonalPartition.config,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]

/-- Non-vacuous instantiation of `two_clock_preserves_truth_and_breaks_circularity` on the
concrete 5-node witness model (damaged capacity `1/2 < 1`, restored capacity `2 > 1`). -/
theorem witness_two_clock_breaks_circularity :
    let st' := witnessInitialState.applyRestoration
      witnessRestoration witnessSustainingDAG witnessSustainingDAG_nodes_eq
    witnessInitialState.livingConfig = witnessPartition.config ∧
    (∀ t : ℕ, witnessCircularitySystem.cap
      (closedOrbit witnessCircularitySystem witnessInitialState.livingConfig t) < 1) ∧
    (1 : ℚ) < witnessCircularitySystem.cap st'.livingConfig ∧
    HistoricalOccasion st'.histGraph .corruptCause .genuineGood ∧
    ¬ SustainingCondition st'.sustainingGraph .corruptCause .genuineGood := by
  have hDam : witnessCircularitySystem.cap witnessInitialState.livingConfig <
      witnessCircularitySystem.repairThreshold := by
    change witnessCap witnessPartition.config < 1
    rw [witnessCap_damaged_eq]
    norm_num
  have hSup : witnessCircularitySystem.repairThreshold <
      witnessCircularitySystem.cap
        (witnessRestoration.restoredConfig witnessInitialState.livingConfig) := by
    change (1 : ℚ) < witnessCap (witnessRestoration.restoredConfig witnessPartition.config)
    rw [witnessCap_restored_eq]
    norm_num
  obtain ⟨_, hHistIff, _, _, _, _, _, hTrapped, hAbove⟩ :=
    two_clock_preserves_truth_and_breaks_circularity
      witnessPartition witnessRestoration witnessInitialState rfl
      witnessSustainingDAG witnessSustainingDAG_nodes_eq
      witnessCircularitySystem hDam hSup
  obtain ⟨_, _, _, hNoSust, _⟩ := historical_occasion_not_sustaining_after_excision
  have hHist0 : HistoricalOccasion witnessInitialState.histGraph .corruptCause .genuineGood :=
    Relation.TransGen.single (by trivial)
  refine ⟨rfl, hTrapped, hAbove, ?_, hNoSust⟩
  exact (hHistIff .corruptCause .genuineGood).mpr hHist0

/-! ### Section 1.5: Bounded Essential Attainment with Unbounded Open Discovery -/

/-- Trajectory tracking attained essential capacities `ess t` alongside cumulative finite
epistemic and relational discoveries `disc t`. -/
structure OpenDiscoveryTrajectory (Cap Disc : Type*) where
  ess : ℕ → Finset Cap
  disc : ℕ → Finset Disc

/-- **Part I, Theorem 3 (`bounded_essential_completion_with_infinite_discovery`)**:
For every finite set `E : Finset Cap` of essential capacities and every injective sequence of
potential discoveries `f : ℕ → Disc`, maximal bounded attainment of `E` (with zero remaining
essential deficit inside `E`) is jointly consistent with an infinite strictly increasing chain
of discoveries `D_0 ⊂ D_1 ⊂ D_2 ⊂ ...` of unbounded finite cardinality. -/
theorem bounded_essential_completion_with_infinite_discovery {Cap Disc : Type*}
    (E : Finset Cap) (f : ℕ → Disc) (hf : Function.Injective f) :
    ∃ T : OpenDiscoveryTrajectory Cap Disc,
      (∀ t : ℕ, T.ess t = E ∧ (T.ess t).card = E.card ∧ ∀ S : Finset Cap, S ⊆ E → ¬ (T.ess t ⊂ S)) ∧
      (∀ t : ℕ, T.disc t ⊂ T.disc (t + 1)) ∧
      (∀ m n : ℕ, m < n → T.disc m ⊂ T.disc n) ∧
      (∀ B : ℕ, ∃ t : ℕ, B < (T.disc t).card) := by
  let emb : ℕ ↪ Disc := ⟨f, hf⟩
  let T : OpenDiscoveryTrajectory Cap Disc :=
    { ess := fun _ => E
      disc := fun t => (Finset.range t).map emb }
  have hStrict : ∀ m n : ℕ, m < n → T.disc m ⊂ T.disc n := by
    intro m n hmn
    dsimp only [T]
    rw [Finset.ssubset_def]
    constructor
    · intro x hx
      rw [Finset.mem_map] at hx ⊢
      obtain ⟨k, hk, rfl⟩ := hx
      exact ⟨k, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk) hmn), rfl⟩
    · intro hsub
      have hmemN : emb m ∈ (Finset.range n).map emb :=
        Finset.mem_map.mpr ⟨m, Finset.mem_range.mpr hmn, rfl⟩
      have hmemM : emb m ∈ (Finset.range m).map emb := hsub hmemN
      have hmRange : m ∈ Finset.range m := (Finset.mem_map' emb).mp hmemM
      exact lt_irrefl m (Finset.mem_range.mp hmRange)
  refine ⟨T, ?_, ?_, hStrict, ?_⟩
  · intro t
    refine ⟨rfl, rfl, ?_⟩
    intro S hSE hSS
    exact (Finset.ssubset_def.mp hSS).2 hSE
  · intro t
    exact hStrict t (t + 1) (Nat.lt_succ_self t)
  · intro B
    refine ⟨B + 1, ?_⟩
    show B < ((Finset.range (B + 1)).map emb).card
    rw [Finset.card_map, Finset.card_range]
    exact Nat.lt_succ_self B


/-! ============================================================================
## Part II: 3-Axis Developmental Orthogonality and Route Factorization
============================================================================ -/

/-! ### Section 2.1: Stage-Relative Privation and 3-Axis Developmental Orthogonality -/

/-- A developmental curriculum assigning to each stage `s : ℕ` a finite set `dueAt s` of
capacities normatively due at stage `s`, monotone across stages (`s₁ ≤ s₂ → dueAt s₁ ⊆ dueAt s₂`). -/
structure DevelopmentalCurriculum (Cap : Type*) where
  dueAt : ℕ → Finset Cap
  dueAt_mono : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → dueAt s₁ ⊆ dueAt s₂

/-- Stage-relative privation: absence of at least one capacity normatively due at the agent's
current stage `s` (distinct from mere absence of a capacity due only at a future stage). -/
def Privation {Cap : Type*} (curr : DevelopmentalCurriculum Cap)
    (possessed : Finset Cap) (s : ℕ) : Prop :=
  ∃ c ∈ curr.dueAt s, c ∉ possessed

/-- Stage-relative alignment: complete absence of privation at stage `s`. -/
def StageAligned {Cap : Type*} (curr : DevelopmentalCurriculum Cap)
    (possessed : Finset Cap) (s : ℕ) : Prop :=
  ¬ Privation curr possessed s

theorem stageAligned_iff_subset {Cap : Type*} (curr : DevelopmentalCurriculum Cap)
    (possessed : Finset Cap) (s : ℕ) :
    StageAligned curr possessed s ↔ curr.dueAt s ⊆ possessed := by
  constructor
  · intro h c hc
    by_contra hnc
    exact h ⟨c, hc, hnc⟩
  · intro h ⟨c, hc, hnc⟩
    exact hnc (h hc)

theorem privation_mono_stage {Cap : Type*} (curr : DevelopmentalCurriculum Cap)
    (possessed : Finset Cap) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (hpriv : Privation curr possessed s₁) : Privation curr possessed s₂ := by
  obtain ⟨c, hc, hnc⟩ := hpriv
  exact ⟨c, curr.dueAt_mono hle hc, hnc⟩

/-- Mere absence of a future-stage capacity never creates privation at an earlier stage where
all currently due capacities are present. -/
theorem future_incompletion_not_privation {Cap : Type*} (curr : DevelopmentalCurriculum Cap)
    (s s' : ℕ) (hstrict : curr.dueAt s ⊂ curr.dueAt s') :
    StageAligned curr (curr.dueAt s) s ∧
    ∃ c ∈ curr.dueAt s', c ∉ curr.dueAt s := by
  refine ⟨(stageAligned_iff_subset curr (curr.dueAt s) s).mpr (Finset.Subset.refl _), ?_⟩
  exact (Finset.ssubset_iff_of_subset (Finset.ssubset_def.mp hstrict).1).mp hstrict

/-- An agent positioned along the three developmental axes:
1. Formation (`stage` and `possessed`),
2. Stage-relative alignment (`StageAligned curr possessed stage`),
3. Consummation (`consummated : Bool`). -/
structure DevelopmentalAgent (Cap : Type*) where
  stage : ℕ
  possessed : Finset Cap
  consummated : Bool

/-- Concrete developmental capacities distinguishing foundational, intermediate, mature, and
high-power technical capacities. -/
inductive DevCap
  | foundationalTrust
  | basicAgency
  | matureIntegrity
  | highTechnicalPower
  deriving DecidableEq

/-- Monotone stage-indexed due capacities (`stage 0 ⊂ stage 1 ⊂ stage 2`). -/
def devDueAt : ℕ → Finset DevCap
  | 0 => {.foundationalTrust}
  | 1 => {.foundationalTrust, .basicAgency}
  | _ + 2 => {.foundationalTrust, .basicAgency, .matureIntegrity}

/-- Canonical monotone developmental curriculum on `DevCap`. -/
def devCurriculum : DevelopmentalCurriculum DevCap where
  dueAt := devDueAt
  dueAt_mono := by
    intro s₁ s₂ hle x hx
    match s₁, s₂ with
    | 0, 0 => exact hx
    | 0, 1 =>
      simp only [devDueAt, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      exact Or.inl hx
    | 0, _ + 2 =>
      simp only [devDueAt, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      exact Or.inl hx
    | 1, 0 => omega
    | 1, 1 => exact hx
    | 1, _ + 2 =>
      simp only [devDueAt, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact hx

private theorem devDueAt_two :
    devDueAt 2 = {.foundationalTrust, .basicAgency, .matureIntegrity} := rfl

/-- Axis 1 predicate: adult/advanced formation (reached adult stage `≥ 2` with at least two
acquired capacities). -/
def AdvancedFormation (a : DevelopmentalAgent DevCap) : Prop :=
  2 ≤ a.stage ∧ 2 ≤ a.possessed.card

/-- Axis 2 predicate: stage-relative alignment (zero privation at `a.stage`). -/
def StageAlignedAgent (a : DevelopmentalAgent DevCap) : Prop :=
  StageAligned devCurriculum a.possessed a.stage

/-- Axis 3 predicate: final consummation attained. -/
def ConsummatedAgent (a : DevelopmentalAgent DevCap) : Prop :=
  a.consummated = true

def earlyAlignedAgent : DevelopmentalAgent DevCap :=
  ⟨0, {.foundationalTrust}, false⟩

def earlyPrivationAgent : DevelopmentalAgent DevCap :=
  ⟨0, ∅, false⟩

def advancedMisalignedAgent : DevelopmentalAgent DevCap :=
  ⟨2, {.foundationalTrust, .basicAgency, .highTechnicalPower}, false⟩

def matureAlignedUnconsummatedAgent : DevelopmentalAgent DevCap :=
  ⟨2, {.foundationalTrust, .basicAgency, .matureIntegrity}, false⟩

def matureAlignedConsummatedAgent : DevelopmentalAgent DevCap :=
  ⟨2, {.foundationalTrust, .basicAgency, .matureIntegrity}, true⟩

/-- A three-stage aligned growth trajectory advancing strictly in stage and capacities while
remaining unconsummated at every stage. -/
def alignedGrowthChain (i : Fin 3) : DevelopmentalAgent DevCap :=
  ⟨i.val, devDueAt i.val, false⟩

private theorem card_advancedMisaligned :
    ({DevCap.foundationalTrust, DevCap.basicAgency, DevCap.highTechnicalPower} : Finset DevCap).card = 3 := by
  have h1 : DevCap.foundationalTrust ∉
      ({DevCap.basicAgency, DevCap.highTechnicalPower} : Finset DevCap) := by simp
  have h2 : DevCap.basicAgency ∉ ({DevCap.highTechnicalPower} : Finset DevCap) := by simp
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

private theorem card_matureAligned :
    ({DevCap.foundationalTrust, DevCap.basicAgency, DevCap.matureIntegrity} : Finset DevCap).card = 3 := by
  have h1 : DevCap.foundationalTrust ∉
      ({DevCap.basicAgency, DevCap.matureIntegrity} : Finset DevCap) := by simp
  have h2 : DevCap.basicAgency ∉ ({DevCap.matureIntegrity} : Finset DevCap) := by simp
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-- **Part II, Theorem 1 (`three_axis_developmental_orthogonality`)**:
Establishes pairwise independence across `Formation × Stage-Relative Alignment × Consummation`:
1. An early-stage finite agent is 100% stage-aligned (`¬ Privation`) while neither formed to
   adult capacity nor consummated (proving developmental finitude/incompletion is not defect);
2. An early-stage agent can also suffer privation;
3. An advanced-formation high-capability agent can suffer privation at its stage;
4. An adult-formed, stage-aligned agent can remain unconsummated, while an identically formed
   and stage-aligned agent can be consummated (separating `Formation` from `Consummation`);
5. Stage-aligned growth across stages `0 -> 1 -> 2` strictly expands capacities while keeping
   zero privation and remaining unconsummated throughout. -/
theorem three_axis_developmental_orthogonality :
    (¬ AdvancedFormation earlyAlignedAgent ∧
      StageAlignedAgent earlyAlignedAgent ∧
      ¬ ConsummatedAgent earlyAlignedAgent ∧
      (∃ c ∈ devCurriculum.dueAt 2, c ∉ earlyAlignedAgent.possessed)) ∧
    (¬ AdvancedFormation earlyPrivationAgent ∧
      Privation devCurriculum earlyPrivationAgent.possessed earlyPrivationAgent.stage ∧
      ¬ ConsummatedAgent earlyPrivationAgent) ∧
    (AdvancedFormation advancedMisalignedAgent ∧
      Privation devCurriculum advancedMisalignedAgent.possessed advancedMisalignedAgent.stage ∧
      ¬ ConsummatedAgent advancedMisalignedAgent) ∧
    (AdvancedFormation matureAlignedUnconsummatedAgent ∧
      StageAlignedAgent matureAlignedUnconsummatedAgent ∧
      ¬ ConsummatedAgent matureAlignedUnconsummatedAgent) ∧
    (AdvancedFormation matureAlignedConsummatedAgent ∧
      StageAlignedAgent matureAlignedConsummatedAgent ∧
      ConsummatedAgent matureAlignedConsummatedAgent) ∧
    ((∀ i : Fin 3, StageAlignedAgent (alignedGrowthChain i) ∧
        ¬ ConsummatedAgent (alignedGrowthChain i)) ∧
      (alignedGrowthChain 0).possessed ⊂ (alignedGrowthChain 1).possessed ∧
      (alignedGrowthChain 1).possessed ⊂ (alignedGrowthChain 2).possessed ∧
      ¬ AdvancedFormation (alignedGrowthChain 0) ∧
      AdvancedFormation (alignedGrowthChain 2)) := by
  have hEarlyNotAdv : ¬ AdvancedFormation earlyAlignedAgent := by
    intro h
    have hst : 2 ≤ (0 : ℕ) := h.1
    omega
  have hEarlyAligned : StageAlignedAgent earlyAlignedAgent :=
    (stageAligned_iff_subset devCurriculum earlyAlignedAgent.possessed earlyAlignedAgent.stage).mpr
      (Finset.Subset.refl _)
  have hEarlyNotCons : ¬ ConsummatedAgent earlyAlignedAgent := by
    simp [ConsummatedAgent, earlyAlignedAgent]
  have hEarlyMissingFuture : ∃ c ∈ devCurriculum.dueAt 2, c ∉ earlyAlignedAgent.possessed :=
    ⟨.matureIntegrity, by simp [devCurriculum, devDueAt_two], by simp [earlyAlignedAgent]⟩
  have hEarlyPrivNotAdv : ¬ AdvancedFormation earlyPrivationAgent := by
    intro h
    have hst : 2 ≤ (0 : ℕ) := h.1
    omega
  have hEarlyPriv : Privation devCurriculum earlyPrivationAgent.possessed earlyPrivationAgent.stage :=
    ⟨.foundationalTrust, by simp [devCurriculum, devDueAt, earlyPrivationAgent],
      by simp [earlyPrivationAgent]⟩
  have hEarlyPrivNotCons : ¬ ConsummatedAgent earlyPrivationAgent := by
    simp [ConsummatedAgent, earlyPrivationAgent]
  have hAdvMisForm : AdvancedFormation advancedMisalignedAgent := by
    refine ⟨le_refl 2, ?_⟩
    dsimp only [advancedMisalignedAgent]
    rw [card_advancedMisaligned]
    omega
  have hAdvMisPriv :
      Privation devCurriculum advancedMisalignedAgent.possessed advancedMisalignedAgent.stage :=
    ⟨.matureIntegrity, by simp [devCurriculum, advancedMisalignedAgent, devDueAt_two],
      by simp [advancedMisalignedAgent]⟩
  have hAdvMisNotCons : ¬ ConsummatedAgent advancedMisalignedAgent := by
    simp [ConsummatedAgent, advancedMisalignedAgent]
  have hMatUnForm : AdvancedFormation matureAlignedUnconsummatedAgent := by
    refine ⟨le_refl 2, ?_⟩
    dsimp only [matureAlignedUnconsummatedAgent]
    rw [card_matureAligned]
    omega
  have hMatUnAligned : StageAlignedAgent matureAlignedUnconsummatedAgent :=
    (stageAligned_iff_subset devCurriculum
      matureAlignedUnconsummatedAgent.possessed matureAlignedUnconsummatedAgent.stage).mpr
      (Finset.Subset.refl _)
  have hMatUnNotCons : ¬ ConsummatedAgent matureAlignedUnconsummatedAgent := by
    simp [ConsummatedAgent, matureAlignedUnconsummatedAgent]
  have hMatConForm : AdvancedFormation matureAlignedConsummatedAgent := by
    refine ⟨le_refl 2, ?_⟩
    dsimp only [matureAlignedConsummatedAgent]
    rw [card_matureAligned]
    omega
  have hMatConAligned : StageAlignedAgent matureAlignedConsummatedAgent :=
    (stageAligned_iff_subset devCurriculum
      matureAlignedConsummatedAgent.possessed matureAlignedConsummatedAgent.stage).mpr
      (Finset.Subset.refl _)
  have hMatConCons : ConsummatedAgent matureAlignedConsummatedAgent := rfl
  have hChainAll : ∀ i : Fin 3,
      StageAlignedAgent (alignedGrowthChain i) ∧ ¬ ConsummatedAgent (alignedGrowthChain i) := by
    intro i
    refine ⟨(stageAligned_iff_subset devCurriculum
        (alignedGrowthChain i).possessed (alignedGrowthChain i).stage).mpr
        (Finset.Subset.refl _), by simp [ConsummatedAgent, alignedGrowthChain]⟩
  have hSub01 : (alignedGrowthChain 0).possessed ⊂ (alignedGrowthChain 1).possessed := by
    rw [Finset.ssubset_def]
    refine ⟨devCurriculum.dueAt_mono (by omega : 0 ≤ 1), ?_⟩
    intro hsub
    have hmem : DevCap.basicAgency ∈ (alignedGrowthChain 1).possessed := by
      change DevCap.basicAgency ∈ devDueAt 1
      simp [devDueAt]
    have hbad : DevCap.basicAgency ∈ (alignedGrowthChain 0).possessed := hsub hmem
    change DevCap.basicAgency ∈ devDueAt 0 at hbad
    simp [devDueAt] at hbad
  have hSub12 : (alignedGrowthChain 1).possessed ⊂ (alignedGrowthChain 2).possessed := by
    rw [Finset.ssubset_def]
    refine ⟨devCurriculum.dueAt_mono (by omega : 1 ≤ 2), ?_⟩
    intro hsub
    have hmem : DevCap.matureIntegrity ∈ (alignedGrowthChain 2).possessed := by
      change DevCap.matureIntegrity ∈ devDueAt 2
      simp [devDueAt_two]
    have hbad : DevCap.matureIntegrity ∈ (alignedGrowthChain 1).possessed := hsub hmem
    change DevCap.matureIntegrity ∈ devDueAt 1 at hbad
    simp [devDueAt] at hbad
  refine ⟨⟨hEarlyNotAdv, hEarlyAligned, hEarlyNotCons, hEarlyMissingFuture⟩,
    ⟨hEarlyPrivNotAdv, hEarlyPriv, hEarlyPrivNotCons⟩,
    ⟨hAdvMisForm, hAdvMisPriv, hAdvMisNotCons⟩,
    ⟨hMatUnForm, hMatUnAligned, hMatUnNotCons⟩,
    ⟨hMatConForm, hMatConAligned, hMatConCons⟩,
    ⟨hChainAll, hSub01, hSub12, hEarlyNotAdv, hMatUnForm⟩⟩

/-! ### Section 2.2: Transformation-vs-Resurrection State-Transition Category and Factorization -/

/-- States of the vital-consummation transition category:
- `mortalUnconsummated`: initial finite unconsummated living state;
- `dead`: optional mortality-rupture state;
- `livingRestored`: living state restored from death;
- `transformedIncorruptible`: consummated incorruptible telos. -/
inductive VitalState
  | mortalUnconsummated
  | dead
  | livingRestored
  | transformedIncorruptible
  deriving DecidableEq

/-- Generating morphisms of the vital-consummation transition graph. -/
inductive VitalEdge : VitalState → VitalState → Type
  | directTransform :
      VitalEdge .mortalUnconsummated .transformedIncorruptible
  | rupture :
      VitalEdge .mortalUnconsummated .dead
  | resurrect :
      VitalEdge .dead .livingRestored
  | postResTransform :
      VitalEdge .livingRestored .transformedIncorruptible

/-- Free path category generated by `VitalEdge`. -/
inductive VitalPath : VitalState → VitalState → Type
  | nil {s : VitalState} : VitalPath s s
  | cons {s₁ s₂ s₃ : VitalState} :
      VitalEdge s₁ s₂ → VitalPath s₂ s₃ → VitalPath s₁ s₃

/-- Path composition in the free path category. -/
def VitalPath.comp : {s₁ s₂ s₃ : VitalState} →
    VitalPath s₁ s₂ → VitalPath s₂ s₃ → VitalPath s₁ s₃
  | _, _, _, .nil, q => q
  | _, _, _, .cons e rest, q => .cons e (rest.comp q)

theorem VitalPath.nil_comp {s₁ s₂ : VitalState} (p : VitalPath s₁ s₂) :
    VitalPath.nil.comp p = p := rfl

theorem VitalPath.comp_nil : ∀ {s₁ s₂ : VitalState} (p : VitalPath s₁ s₂),
    p.comp .nil = p
  | _, _, .nil => rfl
  | _, _, .cons e rest => congrArg (VitalPath.cons e) (VitalPath.comp_nil rest)

theorem VitalPath.comp_assoc : ∀ {s₁ s₂ s₃ s₄ : VitalState}
    (p : VitalPath s₁ s₂) (q : VitalPath s₂ s₃) (r : VitalPath s₃ s₄),
    (p.comp q).comp r = p.comp (q.comp r)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons e rest, q, r => congrArg (VitalPath.cons e) (VitalPath.comp_assoc rest q r)

/-- Number of atomic transitions along a path. -/
def VitalPath.length : {s₁ s₂ : VitalState} → VitalPath s₁ s₂ → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ rest => rest.length + 1

theorem VitalPath.length_comp : ∀ {s₁ s₂ s₃ : VitalState}
    (p : VitalPath s₁ s₂) (q : VitalPath s₂ s₃),
    (p.comp q).length = p.length + q.length
  | _, _, _, .nil, q => by
      simp [VitalPath.comp, VitalPath.length]
  | _, _, _, .cons _ rest, q => by
      simp only [VitalPath.comp, VitalPath.length, VitalPath.length_comp rest q]
      omega

/-- True iff the path visits the mortality-rupture state `VitalState.dead`. -/
def VitalPath.visitsDead : {s₁ s₂ : VitalState} → VitalPath s₁ s₂ → Prop
  | s, _, .nil => s = .dead
  | s₁, _, .cons _ rest => s₁ = .dead ∨ rest.visitsDead

/-- True iff the path invokes the `rupture` morphism. -/
def VitalPath.usesRupture : {s₁ s₂ : VitalState} → VitalPath s₁ s₂ → Prop
  | _, _, .nil => False
  | _, _, .cons .directTransform rest => rest.usesRupture
  | _, _, .cons .rupture _ => True
  | _, _, .cons .resurrect rest => rest.usesRupture
  | _, _, .cons .postResTransform rest => rest.usesRupture

/-- True iff the path invokes the `resurrect` morphism. -/
def VitalPath.usesResurrect : {s₁ s₂ : VitalState} → VitalPath s₁ s₂ → Prop
  | _, _, .nil => False
  | _, _, .cons .directTransform rest => rest.usesResurrect
  | _, _, .cons .rupture rest => rest.usesResurrect
  | _, _, .cons .resurrect _ => True
  | _, _, .cons .postResTransform rest => rest.usesResurrect

/-- Death-free direct transformation route from `mortalUnconsummated` to
`transformedIncorruptible`. -/
def directRoute : VitalPath .mortalUnconsummated .transformedIncorruptible :=
  .cons .directTransform .nil

/-- Rupture-and-resurrection route factoring through `dead` and `livingRestored`. -/
def resurrectionRoute : VitalPath .mortalUnconsummated .transformedIncorruptible :=
  .cons .rupture (.cons .resurrect (.cons .postResTransform .nil))

theorem resurrectionRoute_factorizes :
    resurrectionRoute =
      (VitalPath.cons .rupture .nil).comp
        ((VitalPath.cons .resurrect .nil).comp (VitalPath.cons .postResTransform .nil)) := rfl

private theorem vitalPath_from_transformed :
    ∀ p : VitalPath .transformedIncorruptible .transformedIncorruptible, p = .nil
  | .nil => rfl
  | .cons e _ => by cases e

private theorem vitalPath_from_living :
    ∀ p : VitalPath .livingRestored .transformedIncorruptible,
      p = .cons .postResTransform .nil
  | .cons .postResTransform rest =>
      congrArg (VitalPath.cons .postResTransform) (vitalPath_from_transformed rest)

private theorem vitalPath_from_dead :
    ∀ p : VitalPath .dead .transformedIncorruptible,
      p = .cons .resurrect (.cons .postResTransform .nil)
  | .cons .resurrect rest =>
      congrArg (VitalPath.cons .resurrect) (vitalPath_from_living rest)

/-- Exact classification of all paths from `mortalUnconsummated` to `transformedIncorruptible`:
every path equals either `directRoute` or `resurrectionRoute`. -/
theorem vitalPath_mortal_to_transformed_eq :
    ∀ p : VitalPath .mortalUnconsummated .transformedIncorruptible,
      p = directRoute ∨ p = resurrectionRoute
  | .cons .directTransform rest =>
      Or.inl (congrArg (VitalPath.cons .directTransform) (vitalPath_from_transformed rest))
  | .cons .rupture rest =>
      Or.inr (congrArg (VitalPath.cons .rupture) (vitalPath_from_dead rest))

/-- **Part II, Theorem 2 (`death_not_necessary_for_transformation`)**:
`transformedIncorruptible` is reachable from `mortalUnconsummated` via a death-free,
rupture-free, resurrection-free path of minimum length `1` (strictly shorter than the
rupture-conditioned route of length `3`), proving mortality rupture is not a necessary
precondition for consummation. -/
theorem death_not_necessary_for_transformation :
    ∃ p : VitalPath .mortalUnconsummated .transformedIncorruptible,
      ¬ p.visitsDead ∧
      ¬ p.usesRupture ∧
      ¬ p.usesResurrect ∧
      p.length = 1 ∧
      p.length < resurrectionRoute.length ∧
      (∀ q : VitalPath .mortalUnconsummated .transformedIncorruptible, p.length ≤ q.length) := by
  refine ⟨directRoute, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rintro (h | h) <;> cases h
  · intro h
    exact h
  · intro h
    exact h
  · show (1 : ℕ) < 3
    omega
  · intro q
    rcases vitalPath_mortal_to_transformed_eq q with rfl | rfl
    · exact le_refl 1
    · show (1 : ℕ) ≤ 3
      omega

/-- **Part II, Theorem 3 (`resurrection_conditional_on_rupture`)**:
Along every path (and in particular every minimal path) from `mortalUnconsummated` to
`transformedIncorruptible`, `resurrect` is invoked if and only if a mortality rupture occurred
(equivalently, if and only if `dead` was visited), and the route uniquely factorizes into
`directRoute` (absent rupture) or `rupture ≫ resurrect ≫ postResTransform` (given rupture). -/
theorem resurrection_conditional_on_rupture
    (p : VitalPath .mortalUnconsummated .transformedIncorruptible) :
    (p.usesResurrect ↔ p.usesRupture) ∧
    (p.usesResurrect ↔ p.visitsDead) ∧
    (p.usesRupture → p = resurrectionRoute) ∧
    (¬ p.usesRupture → p = directRoute) := by
  rcases vitalPath_mortal_to_transformed_eq p with rfl | rfl
  · have hnoDead : ¬ directRoute.visitsDead := by
      rintro (h | h) <;> cases h
    refine ⟨?_, ?_, ?_, fun _ => rfl⟩
    · constructor <;> intro h <;> exact h
    · constructor
      · intro h
        exact False.elim h
      · intro h
        exact False.elim (hnoDead h)
    · intro h
      exact False.elim h
  · have hDead : resurrectionRoute.visitsDead := Or.inr (Or.inl rfl)
    refine ⟨?_, ?_, fun _ => rfl, ?_⟩
    · constructor <;> intro _ <;> trivial
    · constructor
      · intro _
        exact hDead
      · intro _
        trivial
    · intro h
      exact False.elim (h trivial)


/-! ============================================================================
## Part III: Canon Boundaries, Authorship-vs-Authority, Provenance, and Modes
============================================================================ -/

/-! ### Section 3.1: Canon-Boundary Conditional Entailment -/

/-- A semantic entailment frame pairing a model class `M`, a proposition type `P`, and a
satisfaction relation `sat : M → P → Prop`. -/
structure EntailmentFrame (M P : Type*) where
  sat : M → P → Prop

/-- Model `m` satisfies premise set (corpus) `C : Set P` iff it satisfies every `q ∈ C`. -/
def SatisfiesCorpus {M P : Type*} (F : EntailmentFrame M P) (m : M) (C : Set P) : Prop :=
  ∀ q ∈ C, F.sat m q

/-- Semantic entailment relative to corpus boundary `C`. -/
def Entails {M P : Type*} (F : EntailmentFrame M P) (C : Set P) (p : P) : Prop :=
  ∀ m : M, SatisfiesCorpus F m C → F.sat m p

/-- Semantic underdetermination of `p` by corpus `C`: `C` is jointly consistent with both
`p` and `¬ p`. -/
def Underdetermined {M P : Type*} (F : EntailmentFrame M P) (C : Set P) (p : P) : Prop :=
  (∃ m₁ : M, SatisfiesCorpus F m₁ C ∧ F.sat m₁ p) ∧
  (∃ m₂ : M, SatisfiesCorpus F m₂ C ∧ ¬ F.sat m₂ p)

/-- General monotonicity of semantic entailment under corpus expansion (`C₁ ⊆ C₂`). -/
theorem entails_mono_corpus {M P : Type*} (F : EntailmentFrame M P)
    {C₁ C₂ : Set P} (hsub : C₁ ⊆ C₂) {p : P} (h : Entails F C₁ p) :
    Entails F C₂ p := by
  intro m hm
  exact h m (fun q hq => hm q (hsub hq))

/-- Any proposition semantically underdetermined by `C` is not entailed by `C`. -/
theorem not_entails_of_underdetermined {M P : Type*} (F : EntailmentFrame M P)
    {C : Set P} {p : P} (hu : Underdetermined F C p) : ¬ Entails F C p := by
  intro hent
  obtain ⟨m₂, hm₂, hnp⟩ := hu.2
  exact hnp (hent m₂ hm₂)

/-- General boundary sensitivity: adding an independent premise `p` to `C₁` produces a strict
superset `C₂` that entails `p` while `C₁` leaves `p` semantically underdetermined. -/
theorem boundary_sensitivity_of_independent_premise {M P : Type*} (F : EntailmentFrame M P)
    {C₁ C₂ : Set P} (hsub : C₁ ⊆ C₂) {p : P} (hpC₂ : p ∈ C₂) (hpNotC₁ : p ∉ C₁)
    (hu : Underdetermined F C₁ p) :
    C₁ ⊂ C₂ ∧ Entails F C₂ p ∧ ¬ Entails F C₁ p ∧ Underdetermined F C₁ p := by
  refine ⟨Set.ssubset_iff_exists.mpr ⟨hsub, p, hpC₂, hpNotC₁⟩, ?_,
    not_entails_of_underdetermined F hu, hu⟩
  intro m hm
  exact hm p hpC₂

/-- Propositions for the canonical narrow-vs-broad corpus boundary witness. -/
inductive CanonProp
  | sharedCore
  | boundaryPremise
  | derivedClaim
  deriving DecidableEq

/-- Two models agreeing on `sharedCore` and diverging on `boundaryPremise` and `derivedClaim`. -/
inductive CanonModel
  | withBoundary
  | withoutBoundary
  deriving DecidableEq

def canonSat : CanonModel → CanonProp → Prop
  | .withBoundary, .sharedCore => True
  | .withBoundary, .boundaryPremise => True
  | .withBoundary, .derivedClaim => True
  | .withoutBoundary, .sharedCore => True
  | .withoutBoundary, .boundaryPremise => False
  | .withoutBoundary, .derivedClaim => False

def canonFrame : EntailmentFrame CanonModel CanonProp := ⟨canonSat⟩

def narrowCanon : Set CanonProp := {.sharedCore}
def broadCanon : Set CanonProp := {.sharedCore, .boundaryPremise}

/-- **Part III, Theorem 1 (`entailment_monotone_in_canon_and_sensitive_to_boundary`)**:
Semantic entailment is universally monotone under corpus inclusion (`C₁ ⊆ C₂`), yet strictly
boundary-sensitive: there exist explicit corpora `C₁ ⊂ C₂` and a derived proposition `p`
entailed by `C₂` and semantically underdetermined under `C₁`. -/
theorem entailment_monotone_in_canon_and_sensitive_to_boundary :
    (∀ {M P : Type} (F : EntailmentFrame M P) (C₁ C₂ : Set P),
      C₁ ⊆ C₂ → ∀ p, Entails F C₁ p → Entails F C₂ p) ∧
    (narrowCanon ⊂ broadCanon ∧
      Entails canonFrame broadCanon .derivedClaim ∧
      ¬ Entails canonFrame narrowCanon .derivedClaim ∧
      Underdetermined canonFrame narrowCanon .derivedClaim) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M P F C₁ C₂ hsub p h
    exact entails_mono_corpus F hsub h
  · rw [Set.ssubset_iff_exists]
    refine ⟨?_, .boundaryPremise, ?_, ?_⟩
    · intro x hx
      simp only [narrowCanon, Set.mem_singleton_iff] at hx
      subst hx
      simp [broadCanon]
    · simp [broadCanon]
    · simp [narrowCanon]
  · intro m hm
    cases m with
    | withBoundary => trivial
    | withoutBoundary =>
      have hbp : canonSat .withoutBoundary .boundaryPremise :=
        hm .boundaryPremise (by simp [broadCanon])
      exact False.elim hbp
  · intro h
    have hsat : SatisfiesCorpus canonFrame .withoutBoundary narrowCanon := by
      intro q hq
      simp only [narrowCanon, Set.mem_singleton_iff] at hq
      subst hq
      trivial
    exact h .withoutBoundary hsat
  · refine ⟨⟨.withBoundary, ?_, trivial⟩, ⟨.withoutBoundary, ?_, fun h => h⟩⟩
    · intro q hq
      simp only [narrowCanon, Set.mem_singleton_iff] at hq
      subst hq
      trivial
    · intro q hq
      simp only [narrowCanon, Set.mem_singleton_iff] at hq
      subst hq
      trivial

/-! ### Section 3.2: Authorship-vs-Authority Dissociation -/

/-- Abstract corpus equipping documents with two Boolean observables: known named authorship and
community-reception canonical authority. -/
structure TextualCorpus (Doc : Type*) where
  namedAuthorKnown : Doc → Bool
  communityReceptionAuthority : Doc → Bool

/-- General dissociation lemma: whenever all four Boolean pairs are realized in a corpus,
neither observable is a function of the other. -/
theorem no_functional_dependence_of_full_quadrant {Doc : Type*} (C : TextualCorpus Doc)
    (hfull : ∀ a b : Bool, ∃ d : Doc,
      C.namedAuthorKnown d = a ∧ C.communityReceptionAuthority d = b) :
    (¬ ∃ f : Bool → Bool, ∀ d : Doc, C.communityReceptionAuthority d = f (C.namedAuthorKnown d)) ∧
    (¬ ∃ g : Bool → Bool, ∀ d : Doc, C.namedAuthorKnown d = g (C.communityReceptionAuthority d)) := by
  obtain ⟨both, hNamed, hReceived⟩ := hfull true true
  constructor
  · obtain ⟨namedOnly, hNamedOnly, hUnreceived⟩ := hfull true false
    rintro ⟨f, hf⟩
    exact ModalAndOntology.no_functional_of_fiber_separation
      (obs := C.namedAuthorKnown) (target := C.communityReceptionAuthority)
      (x := both) (y := namedOnly) (hNamed.trans hNamedOnly.symm)
      (by simp [hReceived, hUnreceived]) ⟨f, fun d => (hf d).symm⟩
  · obtain ⟨receivedOnly, hUnnamed, hReceivedOnly⟩ := hfull false true
    rintro ⟨g, hg⟩
    exact ModalAndOntology.no_functional_of_fiber_separation
      (obs := C.communityReceptionAuthority) (target := C.namedAuthorKnown)
      (x := both) (y := receivedOnly) (hReceived.trans hReceivedOnly.symm)
      (by simp [hNamed, hUnnamed]) ⟨g, fun d => (hg d).symm⟩

/-- Concrete four-document corpus witnessing all four combinations of known authorship and
community-reception authority. -/
inductive WitnessDoc
  | namedAuthoritative
  | anonymousAuthoritative
  | namedNonAuthoritative
  | anonymousNonAuthoritative
  deriving DecidableEq

def NamedAuthorKnown : WitnessDoc → Bool
  | .namedAuthoritative => true
  | .anonymousAuthoritative => false
  | .namedNonAuthoritative => true
  | .anonymousNonAuthoritative => false

def CommunityReceptionAuthority : WitnessDoc → Bool
  | .namedAuthoritative => true
  | .anonymousAuthoritative => true
  | .namedNonAuthoritative => false
  | .anonymousNonAuthoritative => false

def witnessTextualCorpus : TextualCorpus WitnessDoc :=
  ⟨NamedAuthorKnown, CommunityReceptionAuthority⟩

/-- **Part III, Theorem 2 (`authorship_and_authority_independent`)**:
All four truth combinations of `(NamedAuthorKnown, CommunityReceptionAuthority)` are realizable:
anonymous texts can carry canonical authority, named texts can lack it, and neither predicate
factors functionally through the other. -/
theorem authorship_and_authority_independent :
    (∀ a b : Bool, ∃ d : WitnessDoc,
      NamedAuthorKnown d = a ∧ CommunityReceptionAuthority d = b) ∧
    (∃ d : WitnessDoc, NamedAuthorKnown d = false ∧ CommunityReceptionAuthority d = true) ∧
    (∃ d : WitnessDoc, NamedAuthorKnown d = true ∧ CommunityReceptionAuthority d = false) ∧
    (¬ ∃ f : Bool → Bool, ∀ d : WitnessDoc,
      CommunityReceptionAuthority d = f (NamedAuthorKnown d)) ∧
    (¬ ∃ g : Bool → Bool, ∀ d : WitnessDoc,
      NamedAuthorKnown d = g (CommunityReceptionAuthority d)) := by
  have hfull : ∀ a b : Bool, ∃ d : WitnessDoc,
      NamedAuthorKnown d = a ∧ CommunityReceptionAuthority d = b := by
    intro a b
    cases a <;> cases b
    · exact ⟨.anonymousNonAuthoritative, rfl, rfl⟩
    · exact ⟨.anonymousAuthoritative, rfl, rfl⟩
    · exact ⟨.namedNonAuthoritative, rfl, rfl⟩
    · exact ⟨.namedAuthoritative, rfl, rfl⟩
  have hnoFun := no_functional_dependence_of_full_quadrant witnessTextualCorpus hfull
  exact ⟨hfull, ⟨.anonymousAuthoritative, rfl, rfl⟩, ⟨.namedNonAuthoritative, rfl, rfl⟩,
    hnoFun.1, hnoFun.2⟩

/-! ### Section 3.3: Multi-Hop Lost-Source Provenance Bound -/

/-- A multi-hop transmission chain `S_0 -> S_1 -> ... -> S_k` whose intermediate nodes
`S_1, ..., S_{k-1}` are lost and whose `k` hops carry per-hop fidelity `p_i ∈ (0, 1]`. -/
structure TransmissionChain where
  hops : List ℚ
  hop_pos : ∀ p ∈ hops, (0 : ℚ) < p
  hop_le_one : ∀ p ∈ hops, p ≤ 1

/-- Exact end-to-end multiplicative fidelity `∏ p_i` along a transmission chain. -/
def chainFidelity (hops : List ℚ) : ℚ :=
  hops.prod

/-- End-to-end multiplicative fidelity of a bundled `TransmissionChain`. -/
def TransmissionChain.fidelity (c : TransmissionChain) : ℚ :=
  chainFidelity c.hops

/-- Weakest (minimum) hop fidelity along a nonempty transmission chain `p :: ps`. -/
def minHop : ℚ → List ℚ → ℚ
  | p, [] => p
  | p, q :: qs => min p (minHop q qs)

/-- Survival probability that at least one of two independent extant branches preserves `S_0`. -/
def twoBranchRecovery (f₁ f₂ : ℚ) : ℚ :=
  1 - (1 - f₁) * (1 - f₂)

/-- Survival probability that at least one of finitely many independent extant branches with
end-to-end fidelities `fs` preserves `S_0`. -/
def multiBranchRecovery (fs : List ℚ) : ℚ :=
  1 - (fs.map (fun f => 1 - f)).prod

theorem chainFidelity_pos (hops : List ℚ) (hpos : ∀ p ∈ hops, (0 : ℚ) < p) :
    0 < chainFidelity hops := by
  induction hops with
  | nil =>
    simp [chainFidelity]
  | cons p ps ih =>
    simp only [chainFidelity, List.prod_cons]
    have hp : 0 < p := hpos p (List.mem_cons.mpr (Or.inl rfl))
    have hps : 0 < chainFidelity ps :=
      ih (fun q hq => hpos q (List.mem_cons.mpr (Or.inr hq)))
    exact mul_pos hp hps

theorem chainFidelity_le_one (hops : List ℚ)
    (hpos : ∀ p ∈ hops, (0 : ℚ) < p) (hle : ∀ p ∈ hops, p ≤ 1) :
    chainFidelity hops ≤ 1 := by
  induction hops with
  | nil =>
    simp [chainFidelity]
  | cons p ps ih =>
    simp only [chainFidelity, List.prod_cons]
    have hpPos : 0 < p := hpos p (List.mem_cons.mpr (Or.inl rfl))
    have hpLe : p ≤ 1 := hle p (List.mem_cons.mpr (Or.inl rfl))
    have hpsPos : 0 < chainFidelity ps :=
      chainFidelity_pos ps (fun q hq => hpos q (List.mem_cons.mpr (Or.inr hq)))
    have hpsLe : chainFidelity ps ≤ 1 :=
      ih (fun q hq => hpos q (List.mem_cons.mpr (Or.inr hq)))
         (fun q hq => hle q (List.mem_cons.mpr (Or.inr hq)))
    change p * chainFidelity ps ≤ 1
    nlinarith

theorem TransmissionChain.fidelity_pos (c : TransmissionChain) : 0 < c.fidelity :=
  chainFidelity_pos c.hops c.hop_pos

theorem TransmissionChain.fidelity_le_one (c : TransmissionChain) : c.fidelity ≤ 1 :=
  chainFidelity_le_one c.hops c.hop_pos c.hop_le_one

theorem chainFidelity_le_mem (hops : List ℚ)
    (hpos : ∀ q ∈ hops, (0 : ℚ) < q) (hle : ∀ q ∈ hops, q ≤ 1)
    {p : ℚ} (hp : p ∈ hops) :
    chainFidelity hops ≤ p := by
  induction hops with
  | nil =>
    simp at hp
  | cons q qs ih =>
    simp only [chainFidelity, List.prod_cons]
    have hqPos : 0 < q := hpos q (List.mem_cons.mpr (Or.inl rfl))
    have hqLe : q ≤ 1 := hle q (List.mem_cons.mpr (Or.inl rfl))
    have hqsPos : 0 < chainFidelity qs :=
      chainFidelity_pos qs (fun r hr => hpos r (List.mem_cons.mpr (Or.inr hr)))
    have hqsLe : chainFidelity qs ≤ 1 :=
      chainFidelity_le_one qs
        (fun r hr => hpos r (List.mem_cons.mpr (Or.inr hr)))
        (fun r hr => hle r (List.mem_cons.mpr (Or.inr hr)))
    rcases List.mem_cons.mp hp with hpq | hpin
    · rw [hpq]
      change q * chainFidelity qs ≤ q
      nlinarith
    · have hih : chainFidelity qs ≤ p :=
        ih (fun r hr => hpos r (List.mem_cons.mpr (Or.inr hr)))
           (fun r hr => hle r (List.mem_cons.mpr (Or.inr hr)))
           hpin
      change q * chainFidelity qs ≤ p
      nlinarith

theorem minHop_mem (p : ℚ) (ps : List ℚ) : minHop p ps ∈ p :: ps := by
  induction ps generalizing p with
  | nil =>
    simp [minHop]
  | cons q qs ih =>
    dsimp only [minHop]
    rcases le_total p (minHop q qs) with h | h
    · rw [min_eq_left_iff.mpr h]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [min_eq_right_iff.mpr h]
      exact List.mem_cons.mpr (Or.inr (ih q))

theorem minHop_le_mem (p : ℚ) (ps : List ℚ) : ∀ x ∈ p :: ps, minHop p ps ≤ x := by
  induction ps generalizing p with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | cons q qs ih =>
    intro x hx
    dsimp only [minHop]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih q x hx')

/-- End-to-end chain fidelity is bounded above by the weakest hop `min_i p_i`. -/
theorem chainFidelity_le_minHop (p : ℚ) (ps : List ℚ)
    (hpos : ∀ q ∈ p :: ps, (0 : ℚ) < q) (hle : ∀ q ∈ p :: ps, q ≤ 1) :
    chainFidelity (p :: ps) ≤ minHop p ps :=
  chainFidelity_le_mem (p :: ps) hpos hle (minHop_mem p ps)

/-- If any hop in a valid chain has fidelity strictly below `1`, end-to-end fidelity is strictly
below `1`. -/
theorem chainFidelity_lt_one_of_exists_lt_one (hops : List ℚ)
    (hpos : ∀ q ∈ hops, (0 : ℚ) < q) (hle : ∀ q ∈ hops, q ≤ 1)
    (hloss : ∃ r ∈ hops, r < 1) :
    chainFidelity hops < 1 := by
  obtain ⟨r, hr, hrlt⟩ := hloss
  exact lt_of_le_of_lt (chainFidelity_le_mem hops hpos hle hr) hrlt

theorem chainFidelity_append_eq (l₁ l₂ : List ℚ) :
    chainFidelity (l₁ ++ l₂) = chainFidelity l₁ * chainFidelity l₂ := by
  simp [chainFidelity, List.prod_append]

/-- Appending any suffix containing a lossy hop (`< 1`) strictly decreases chain fidelity. -/
theorem chainFidelity_strict_drop_of_lossy_extension (l₁ l₂ : List ℚ)
    (hpos₁ : ∀ q ∈ l₁, (0 : ℚ) < q)
    (hpos₂ : ∀ q ∈ l₂, (0 : ℚ) < q) (hle₂ : ∀ q ∈ l₂, q ≤ 1)
    (hloss₂ : ∃ r ∈ l₂, r < 1) :
    chainFidelity (l₁ ++ l₂) < chainFidelity l₁ := by
  rw [chainFidelity_append_eq]
  have h1Pos : 0 < chainFidelity l₁ := chainFidelity_pos l₁ hpos₁
  have h2Lt : chainFidelity l₂ < 1 := chainFidelity_lt_one_of_exists_lt_one l₂ hpos₂ hle₂ hloss₂
  nlinarith

theorem twoBranchRecovery_strict_improvement_and_uncertainty {f₁ f₂ : ℚ}
    (hf₁Pos : 0 < f₁) (hf₁Lt : f₁ < 1) (hf₂Pos : 0 < f₂) (hf₂Lt : f₂ < 1) :
    max f₁ f₂ < twoBranchRecovery f₁ f₂ ∧ twoBranchRecovery f₁ f₂ < 1 := by
  have h1 : f₁ < twoBranchRecovery f₁ f₂ := by
    have hprod : 0 < f₂ * (1 - f₁) := mul_pos hf₂Pos (by linarith)
    have hid : twoBranchRecovery f₁ f₂ = f₁ + f₂ * (1 - f₁) := by
      dsimp only [twoBranchRecovery]
      ring
    linarith
  have h2 : f₂ < twoBranchRecovery f₁ f₂ := by
    have hprod : 0 < f₁ * (1 - f₂) := mul_pos hf₁Pos (by linarith)
    have hid : twoBranchRecovery f₁ f₂ = f₂ + f₁ * (1 - f₂) := by
      dsimp only [twoBranchRecovery]
      ring
    linarith
  have hlt1 : twoBranchRecovery f₁ f₂ < 1 := by
    have hprod : 0 < (1 - f₁) * (1 - f₂) := mul_pos (by linarith) (by linarith)
    dsimp only [twoBranchRecovery]
    linarith
  exact ⟨max_lt_iff.mpr ⟨h1, h2⟩, hlt1⟩

private theorem prod_one_sub_nonneg (fs : List ℚ) (hle : ∀ f ∈ fs, f ≤ 1) :
    0 ≤ (fs.map (fun f => 1 - f)).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf : 0 ≤ 1 - f := by
      have := hle f (List.mem_cons.mpr (Or.inl rfl))
      linarith
    have hrest : 0 ≤ (rest.map (fun f => 1 - f)).prod :=
      ih (fun x hx => hle x (List.mem_cons.mpr (Or.inr hx)))
    exact mul_nonneg hf hrest

private theorem prod_one_sub_pos (fs : List ℚ) (hlt : ∀ f ∈ fs, f < 1) :
    0 < (fs.map (fun f => 1 - f)).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf : 0 < 1 - f := by
      have := hlt f (List.mem_cons.mpr (Or.inl rfl))
      linarith
    have hrest : 0 < (rest.map (fun f => 1 - f)).prod :=
      ih (fun x hx => hlt x (List.mem_cons.mpr (Or.inr hx)))
    exact mul_pos hf hrest

private theorem prod_one_sub_le_one (fs : List ℚ)
    (hnonneg : ∀ f ∈ fs, (0 : ℚ) ≤ f) (hle : ∀ f ∈ fs, f ≤ 1) :
    (fs.map (fun f => 1 - f)).prod ≤ 1 := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf0 : 0 ≤ f := hnonneg f (List.mem_cons.mpr (Or.inl rfl))
    have hf1 : f ≤ 1 := hle f (List.mem_cons.mpr (Or.inl rfl))
    have hr0 : 0 ≤ (rest.map (fun f => 1 - f)).prod :=
      prod_one_sub_nonneg rest (fun x hx => hle x (List.mem_cons.mpr (Or.inr hx)))
    have hr1 : (rest.map (fun f => 1 - f)).prod ≤ 1 :=
      ih (fun x hx => hnonneg x (List.mem_cons.mpr (Or.inr hx)))
         (fun x hx => hle x (List.mem_cons.mpr (Or.inr hx)))
    nlinarith

private theorem prod_one_sub_le_mem (fs : List ℚ)
    (hnonneg : ∀ f ∈ fs, (0 : ℚ) ≤ f) (hle : ∀ f ∈ fs, f ≤ 1)
    {g : ℚ} (hg : g ∈ fs) :
    (fs.map (fun f => 1 - f)).prod ≤ 1 - g := by
  induction fs with
  | nil => simp at hg
  | cons f rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hf0 : 0 ≤ f := hnonneg f (List.mem_cons.mpr (Or.inl rfl))
    have hf1 : f ≤ 1 := hle f (List.mem_cons.mpr (Or.inl rfl))
    have hr0 : 0 ≤ (rest.map (fun f => 1 - f)).prod :=
      prod_one_sub_nonneg rest (fun x hx => hle x (List.mem_cons.mpr (Or.inr hx)))
    have hr1 : (rest.map (fun f => 1 - f)).prod ≤ 1 :=
      prod_one_sub_le_one rest
        (fun x hx => hnonneg x (List.mem_cons.mpr (Or.inr hx)))
        (fun x hx => hle x (List.mem_cons.mpr (Or.inr hx)))
    rcases List.mem_cons.mp hg with rfl | hgin
    · nlinarith
    · have hih : (rest.map (fun f => 1 - f)).prod ≤ 1 - g :=
        ih (fun x hx => hnonneg x (List.mem_cons.mpr (Or.inr hx)))
           (fun x hx => hle x (List.mem_cons.mpr (Or.inr hx)))
           hgin
      nlinarith

/-- General multi-branch provenance lower bound and uncertainty preservation across any finite
set of independent extant branches witnessing a lost common source `S_0`. -/
theorem multiBranchRecovery_bounds (fs : List ℚ)
    (hpos : ∀ f ∈ fs, (0 : ℚ) < f) (hlt : ∀ f ∈ fs, f < 1) :
    (∀ g ∈ fs, g ≤ multiBranchRecovery fs) ∧
    multiBranchRecovery fs < 1 ∧
    (∀ newF : ℚ, 0 < newF → multiBranchRecovery fs < multiBranchRecovery (newF :: fs)) := by
  have hnonneg : ∀ f ∈ fs, (0 : ℚ) ≤ f := fun f hf => le_of_lt (hpos f hf)
  have hle : ∀ f ∈ fs, f ≤ 1 := fun f hf => le_of_lt (hlt f hf)
  have hPpos : 0 < (fs.map (fun f => 1 - f)).prod := prod_one_sub_pos fs hlt
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    have hmem := prod_one_sub_le_mem fs hnonneg hle hg
    dsimp only [multiBranchRecovery]
    linarith
  · dsimp only [multiBranchRecovery]
    linarith
  · intro newF hnewPos
    dsimp only [multiBranchRecovery]
    simp only [List.map_cons, List.prod_cons]
    have hgain : 0 < newF * (fs.map (fun f => 1 - f)).prod := mul_pos hnewPos hPpos
    have hid : (1 - (1 - newF) * (fs.map (fun f => 1 - f)).prod) -
        (1 - (fs.map (fun f => 1 - f)).prod) =
        newF * (fs.map (fun f => 1 - f)).prod := by
      ring
    linarith

/-- **Part III, Theorem 3 (`lost_source_chain_preserves_lower_bound_and_uncertainty`)**:
Given two independent nonempty lost-source transmission chains `p₁ :: ps₁` and `p₂ :: ps₂`
with hop fidelities in `(0, 1]` and at least one lossy hop (`< 1`) on each branch:
1. each branch has exact multiplicative fidelity `chainFidelity = ∏ p_i` strictly in `(0, 1)`,
   bounded above by its weakest hop `minHop`;
2. extending either chain by any lossy hop strictly decreases its fidelity;
3. independent extant multi-branch recovery is strictly lower-bounded above the strongest
   individual branch (`max F₁ F₂ < twoBranchRecovery F₁ F₂`) while strictly preserving residual
   uncertainty (`twoBranchRecovery F₁ F₂ < 1`). -/
theorem lost_source_chain_preserves_lower_bound_and_uncertainty
    (p₁ : ℚ) (ps₁ : List ℚ) (p₂ : ℚ) (ps₂ : List ℚ)
    (hpos₁ : ∀ q ∈ p₁ :: ps₁, (0 : ℚ) < q) (hle₁ : ∀ q ∈ p₁ :: ps₁, q ≤ 1)
    (hloss₁ : ∃ r ∈ p₁ :: ps₁, r < 1)
    (hpos₂ : ∀ q ∈ p₂ :: ps₂, (0 : ℚ) < q) (hle₂ : ∀ q ∈ p₂ :: ps₂, q ≤ 1)
    (hloss₂ : ∃ r ∈ p₂ :: ps₂, r < 1) :
    let F₁ := chainFidelity (p₁ :: ps₁)
    let F₂ := chainFidelity (p₂ :: ps₂)
    (0 < F₁ ∧ F₁ ≤ minHop p₁ ps₁ ∧ F₁ < 1) ∧
    (0 < F₂ ∧ F₂ ≤ minHop p₂ ps₂ ∧ F₂ < 1) ∧
    (∀ q : ℚ, 0 < q → q < 1 → chainFidelity ((p₁ :: ps₁) ++ [q]) < F₁) ∧
    (∀ q : ℚ, 0 < q → q < 1 → chainFidelity ((p₂ :: ps₂) ++ [q]) < F₂) ∧
    (max F₁ F₂ < twoBranchRecovery F₁ F₂ ∧ twoBranchRecovery F₁ F₂ < 1) := by
  dsimp only
  have hF₁Pos : 0 < chainFidelity (p₁ :: ps₁) := chainFidelity_pos (p₁ :: ps₁) hpos₁
  have hF₁Min : chainFidelity (p₁ :: ps₁) ≤ minHop p₁ ps₁ :=
    chainFidelity_le_minHop p₁ ps₁ hpos₁ hle₁
  have hF₁Lt : chainFidelity (p₁ :: ps₁) < 1 :=
    chainFidelity_lt_one_of_exists_lt_one (p₁ :: ps₁) hpos₁ hle₁ hloss₁
  have hF₂Pos : 0 < chainFidelity (p₂ :: ps₂) := chainFidelity_pos (p₂ :: ps₂) hpos₂
  have hF₂Min : chainFidelity (p₂ :: ps₂) ≤ minHop p₂ ps₂ :=
    chainFidelity_le_minHop p₂ ps₂ hpos₂ hle₂
  have hF₂Lt : chainFidelity (p₂ :: ps₂) < 1 :=
    chainFidelity_lt_one_of_exists_lt_one (p₂ :: ps₂) hpos₂ hle₂ hloss₂
  have hDrop₁ : ∀ q : ℚ, 0 < q → q < 1 →
      chainFidelity ((p₁ :: ps₁) ++ [q]) < chainFidelity (p₁ :: ps₁) := by
    intro q hqPos hqLt
    refine chainFidelity_strict_drop_of_lossy_extension (p₁ :: ps₁) [q] hpos₁ ?_ ?_ ?_
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hqPos
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_of_lt hqLt
    · exact ⟨q, by simp, hqLt⟩
  have hDrop₂ : ∀ q : ℚ, 0 < q → q < 1 →
      chainFidelity ((p₂ :: ps₂) ++ [q]) < chainFidelity (p₂ :: ps₂) := by
    intro q hqPos hqLt
    refine chainFidelity_strict_drop_of_lossy_extension (p₂ :: ps₂) [q] hpos₂ ?_ ?_ ?_
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hqPos
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_of_lt hqLt
    · exact ⟨q, by simp, hqLt⟩
  have hBranch := twoBranchRecovery_strict_improvement_and_uncertainty hF₁Pos hF₁Lt hF₂Pos hF₂Lt
  exact ⟨⟨hF₁Pos, hF₁Min, hF₁Lt⟩, ⟨hF₂Pos, hF₂Min, hF₂Lt⟩, hDrop₁, hDrop₂, hBranch⟩

/-! ### Section 3.4: 3-Mode Address Decomposition and Defensive-Means Decoupling -/

/-- Three orthogonal modes of communicative address:
- `universalDeclarative`: binding across all agents and contexts;
- `covenantalVocational`: binding across contexts for members of a vocational role;
- `situationalParticular`: binding only for a particular addressee in a particular context. -/
inductive AddressMode
  | universalDeclarative
  | covenantalVocational
  | situationalParticular
  deriving DecidableEq

/-- Binding scope of each communicative address mode over `(Agent × Context)`. -/
def modeScope {Agent Context : Type*} (inVocation : Agent → Bool)
    (targetA : Agent) (targetC : Context) : AddressMode → Set (Agent × Context)
  | .universalDeclarative => Set.univ
  | .covenantalVocational => {p | inVocation p.1 = true}
  | .situationalParticular => {p | p.1 = targetA ∧ p.2 = targetC}

/-- Whenever a population contains both a vocational addressee `a₀` and a non-vocational
agent `a₁`, and at least two distinct contexts `c₀ ≠ c₁`, the three address modes determine
a strict 3-level hierarchy of scopes. -/
theorem three_mode_scope_strict_chain {Agent Context : Type*}
    (inVocation : Agent → Bool) (a₀ a₁ : Agent) (c₀ c₁ : Context)
    (ha₀ : inVocation a₀ = true) (ha₁ : inVocation a₁ = false) (hc : c₀ ≠ c₁) :
    modeScope inVocation a₀ c₀ .situationalParticular ⊂
      modeScope inVocation a₀ c₀ .covenantalVocational ∧
    modeScope inVocation a₀ c₀ .covenantalVocational ⊂
      modeScope inVocation a₀ c₀ .universalDeclarative ∧
    (∀ m₁ m₂ : AddressMode, m₁ ≠ m₂ →
      modeScope inVocation a₀ c₀ m₁ ≠ modeScope inVocation a₀ c₀ m₂) := by
  have hSC : modeScope inVocation a₀ c₀ .situationalParticular ⊂
      modeScope inVocation a₀ c₀ .covenantalVocational := by
    rw [Set.ssubset_iff_exists]
    refine ⟨?_, (a₀, c₁), ha₀, ?_⟩
    · intro p hp
      change p.1 = a₀ ∧ p.2 = c₀ at hp
      change inVocation p.1 = true
      rw [hp.1]
      exact ha₀
    · intro hbad
      exact hc hbad.2.symm
  have hCU : modeScope inVocation a₀ c₀ .covenantalVocational ⊂
      modeScope inVocation a₀ c₀ .universalDeclarative := by
    rw [Set.ssubset_iff_exists]
    refine ⟨Set.subset_univ _, (a₁, c₀), trivial, ?_⟩
    intro hbad
    change inVocation a₁ = true at hbad
    rw [ha₁] at hbad
    cases hbad
  have hSU : modeScope inVocation a₀ c₀ .situationalParticular ⊂
      modeScope inVocation a₀ c₀ .universalDeclarative := by
    rw [Set.ssubset_iff_exists]
    refine ⟨Set.subset_univ _, (a₀, c₁), trivial, ?_⟩
    intro hbad
    exact hc hbad.2.symm
  have hneSC : modeScope inVocation a₀ c₀ .situationalParticular ≠
      modeScope inVocation a₀ c₀ .covenantalVocational :=
    (Set.ssubset_iff_subset_ne.mp hSC).2
  have hneCU : modeScope inVocation a₀ c₀ .covenantalVocational ≠
      modeScope inVocation a₀ c₀ .universalDeclarative :=
    (Set.ssubset_iff_subset_ne.mp hCU).2
  have hneSU : modeScope inVocation a₀ c₀ .situationalParticular ≠
      modeScope inVocation a₀ c₀ .universalDeclarative :=
    (Set.ssubset_iff_subset_ne.mp hSU).2
  refine ⟨hSC, hCU, ?_⟩
  intro m₁ m₂ hne
  cases m₁ <;> cases m₂
  · exact False.elim (hne rfl)
  · exact hneCU.symm
  · exact hneSU.symm
  · exact hneCU
  · exact False.elim (hne rfl)
  · exact hneSC.symm
  · exact hneSU
  · exact hneSC
  · exact False.elim (hne rfl)

/-- **Part III, Theorem 4 (`three_mode_address_non_collapsible`)**:
1. The three modes form a strict three-level semantic scope chain whenever vocational and
   contextual variation exists;
2. No two-valued collapse `f : AddressMode → Bool` can preserve the distinct semantic scopes of
   all three modes (every binary collapse merges two distinct modes with unequal scopes);
3. All eight Boolean presence profiles `(b_u, b_c, b_s)` across the three modes are independently
   realizable by mode indicator profiles `AddressMode → Bool`. -/
theorem three_mode_address_non_collapsible {Agent Context : Type*}
    (inVocation : Agent → Bool) (a₀ a₁ : Agent) (c₀ c₁ : Context)
    (ha₀ : inVocation a₀ = true) (ha₁ : inVocation a₁ = false) (hc : c₀ ≠ c₁) :
    (modeScope inVocation a₀ c₀ .situationalParticular ⊂
      modeScope inVocation a₀ c₀ .covenantalVocational ∧
     modeScope inVocation a₀ c₀ .covenantalVocational ⊂
      modeScope inVocation a₀ c₀ .universalDeclarative) ∧
    (∀ f : AddressMode → Bool, ∃ m₁ m₂ : AddressMode,
      m₁ ≠ m₂ ∧ f m₁ = f m₂ ∧
      modeScope inVocation a₀ c₀ m₁ ≠ modeScope inVocation a₀ c₀ m₂) ∧
    (∀ b_u b_c b_s : Bool, ∃ prof : AddressMode → Bool,
      prof .universalDeclarative = b_u ∧
      prof .covenantalVocational = b_c ∧
      prof .situationalParticular = b_s) := by
  have hChain := three_mode_scope_strict_chain inVocation a₀ a₁ c₀ c₁ ha₀ ha₁ hc
  have hUC : AddressMode.universalDeclarative ≠ .covenantalVocational := by intro h; cases h
  have hUS : AddressMode.universalDeclarative ≠ .situationalParticular := by intro h; cases h
  have hCS : AddressMode.covenantalVocational ≠ .situationalParticular := by intro h; cases h
  refine ⟨⟨hChain.1, hChain.2.1⟩, ?_, ?_⟩
  · intro f
    cases hU : f .universalDeclarative <;>
    cases hC : f .covenantalVocational <;>
    cases hS : f .situationalParticular
    · exact ⟨.universalDeclarative, .covenantalVocational, hUC,
        by rw [hU, hC], hChain.2.2 .universalDeclarative .covenantalVocational hUC⟩
    · exact ⟨.universalDeclarative, .covenantalVocational, hUC,
        by rw [hU, hC], hChain.2.2 .universalDeclarative .covenantalVocational hUC⟩
    · exact ⟨.universalDeclarative, .situationalParticular, hUS,
        by rw [hU, hS], hChain.2.2 .universalDeclarative .situationalParticular hUS⟩
    · exact ⟨.covenantalVocational, .situationalParticular, hCS,
        by rw [hC, hS], hChain.2.2 .covenantalVocational .situationalParticular hCS⟩
    · exact ⟨.covenantalVocational, .situationalParticular, hCS,
        by rw [hC, hS], hChain.2.2 .covenantalVocational .situationalParticular hCS⟩
    · exact ⟨.universalDeclarative, .situationalParticular, hUS,
        by rw [hU, hS], hChain.2.2 .universalDeclarative .situationalParticular hUS⟩
    · exact ⟨.universalDeclarative, .covenantalVocational, hUC,
        by rw [hU, hC], hChain.2.2 .universalDeclarative .covenantalVocational hUC⟩
    · exact ⟨.universalDeclarative, .covenantalVocational, hUC,
        by rw [hU, hC], hChain.2.2 .universalDeclarative .covenantalVocational hUC⟩
  · intro b_u b_c b_s
    refine ⟨fun m => match m with
      | .universalDeclarative => b_u
      | .covenantalVocational => b_c
      | .situationalParticular => b_s, rfl, rfl, rfl⟩

/-- Candidate protective or retaliatory action evaluated along sufficiency to stop the threat,
lethality, retaliatory intent, and nonnegative harm cost. -/
structure DefensiveAction where
  stopsThreat : Bool
  isLethal : Bool
  retaliatoryIntent : Bool
  harmCost : ℚ
  harmCost_nonneg : 0 ≤ harmCost

/-- Harm-minimizing sufficient protective selection: `a` belongs to the available action set,
neutralizes the active threat, and incurs minimal harm among all threat-stopping actions. -/
def MinimalHarmSufficient (Avail : Set DefensiveAction) (a : DefensiveAction) : Prop :=
  a ∈ Avail ∧
  a.stopsThreat = true ∧
  ∀ b ∈ Avail, b.stopsThreat = true → a.harmCost ≤ b.harmCost

/-- General decoupling theorem: whenever an available threat-stopping option `u` has strictly
smaller harm footprint than every lethal or retaliatory option in `Avail` (which itself forces
`u` to be non-lethal and non-retaliatory), every harm-minimizing sufficient protective choice
must be both non-lethal and free of retaliatory intent. -/
theorem minimal_harm_excludes_lethal_and_retaliatory
    (Avail : Set DefensiveAction) (u : DefensiveAction)
    (huMem : u ∈ Avail) (huStops : u.stopsThreat = true)
    (huExcess : ∀ b ∈ Avail, (b.isLethal = true ∨ b.retaliatoryIntent = true) →
      u.harmCost < b.harmCost) :
    ∀ a : DefensiveAction, MinimalHarmSufficient Avail a →
      a.stopsThreat = true ∧ a.isLethal = false ∧ a.retaliatoryIntent = false := by
  intro a ha
  refine ⟨ha.2.1, ?_, ?_⟩
  · cases hL : a.isLethal
    · rfl
    · have hlt : u.harmCost < a.harmCost := huExcess a ha.1 (Or.inl hL)
      have hle : a.harmCost ≤ u.harmCost := ha.2.2 u huMem huStops
      linarith
  · cases hR : a.retaliatoryIntent
    · rfl
    · have hlt : u.harmCost < a.harmCost := huExcess a ha.1 (Or.inr hR)
      have hle : a.harmCost ≤ u.harmCost := ha.2.2 u huMem huStops
      linarith

def nonLethalRestraint : DefensiveAction :=
  ⟨true, false, false, 1, by norm_num⟩

def lethalDefenseNoRetaliation : DefensiveAction :=
  ⟨true, true, false, 10, by norm_num⟩

def retaliatoryStrike : DefensiveAction :=
  ⟨true, true, true, 15, by norm_num⟩

def ineffectiveRetaliation : DefensiveAction :=
  ⟨false, false, true, 5, by norm_num⟩

def witnessDefensiveSet : Set DefensiveAction :=
  {nonLethalRestraint, lethalDefenseNoRetaliation, retaliatoryStrike, ineffectiveRetaliation}

/-- **Part III, Theorem 5 (`defensive_means_decouples_from_lethal_intent`)**:
1. Universally, whenever a lower-harm sufficient restraint exists below every lethal or
   retaliatory option, every harm-minimizing protective selection excludes both lethal force and
   retaliatory intent;
2. In the concrete 4-option defensive scenario, `nonLethalRestraint` is the unique
   harm-minimizing protective choice while lethal defense, retaliatory strike, and ineffective
   retaliation are ruled out;
3. Protective sufficiency (`stopsThreat`) and retaliatory intent (`retaliatoryIntent`) are
   independently realizable in opposite combinations. -/
theorem defensive_means_decouples_from_lethal_intent :
    (∀ (Avail : Set DefensiveAction) (u : DefensiveAction),
      u ∈ Avail → u.stopsThreat = true →
      (∀ b ∈ Avail, (b.isLethal = true ∨ b.retaliatoryIntent = true) → u.harmCost < b.harmCost) →
      ∀ a, MinimalHarmSufficient Avail a →
        a.stopsThreat = true ∧ a.isLethal = false ∧ a.retaliatoryIntent = false) ∧
    (MinimalHarmSufficient witnessDefensiveSet nonLethalRestraint ∧
      (∀ a, MinimalHarmSufficient witnessDefensiveSet a → a = nonLethalRestraint) ∧
      ¬ MinimalHarmSufficient witnessDefensiveSet lethalDefenseNoRetaliation ∧
      ¬ MinimalHarmSufficient witnessDefensiveSet retaliatoryStrike ∧
      ¬ MinimalHarmSufficient witnessDefensiveSet ineffectiveRetaliation) ∧
    ((nonLethalRestraint.stopsThreat = true ∧ nonLethalRestraint.isLethal = false ∧
        nonLethalRestraint.retaliatoryIntent = false) ∧
     (ineffectiveRetaliation.stopsThreat = false ∧
        ineffectiveRetaliation.retaliatoryIntent = true)) := by
  have hNonLethalMin : MinimalHarmSufficient witnessDefensiveSet nonLethalRestraint := by
    refine ⟨by simp [witnessDefensiveSet], rfl, ?_⟩
    intro b hb _
    simp only [witnessDefensiveSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · dsimp only [nonLethalRestraint]; norm_num
    · dsimp only [nonLethalRestraint, lethalDefenseNoRetaliation]; norm_num
    · dsimp only [nonLethalRestraint, retaliatoryStrike]; norm_num
    · dsimp only [nonLethalRestraint, ineffectiveRetaliation]; norm_num
  have hExcess : ∀ b ∈ witnessDefensiveSet,
      (b.isLethal = true ∨ b.retaliatoryIntent = true) →
        nonLethalRestraint.harmCost < b.harmCost := by
    intro b hb hlr
    simp only [witnessDefensiveSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · dsimp only [nonLethalRestraint] at hlr
      rcases hlr with h | h <;> cases h
    · dsimp only [nonLethalRestraint, lethalDefenseNoRetaliation]; norm_num
    · dsimp only [nonLethalRestraint, retaliatoryStrike]; norm_num
    · dsimp only [nonLethalRestraint, ineffectiveRetaliation]; norm_num
  have hNotLethal : ¬ MinimalHarmSufficient witnessDefensiveSet lethalDefenseNoRetaliation := by
    intro h
    have hdec := minimal_harm_excludes_lethal_and_retaliatory
      witnessDefensiveSet nonLethalRestraint (by simp [witnessDefensiveSet]) rfl hExcess
      lethalDefenseNoRetaliation h
    have hcontra : (true : Bool) = false := hdec.2.1
    cases hcontra
  have hNotRetal : ¬ MinimalHarmSufficient witnessDefensiveSet retaliatoryStrike := by
    intro h
    have hdec := minimal_harm_excludes_lethal_and_retaliatory
      witnessDefensiveSet nonLethalRestraint (by simp [witnessDefensiveSet]) rfl hExcess
      retaliatoryStrike h
    have hcontra : (true : Bool) = false := hdec.2.1
    cases hcontra
  have hNotIneff : ¬ MinimalHarmSufficient witnessDefensiveSet ineffectiveRetaliation := by
    intro h
    have hcontra : (false : Bool) = true := h.2.1
    cases hcontra
  have hUnique : ∀ a, MinimalHarmSufficient witnessDefensiveSet a → a = nonLethalRestraint := by
    intro a ha
    have hmem := ha.1
    simp only [witnessDefensiveSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (hNotLethal ha)
    · exact False.elim (hNotRetal ha)
    · exact False.elim (hNotIneff ha)
  refine ⟨fun Avail u huMem huStops huEx =>
      minimal_harm_excludes_lethal_and_retaliatory Avail u huMem huStops huEx,
    ⟨hNonLethalMin, hUnique, hNotLethal, hNotRetal, hNotIneff⟩,
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- Minimal-harm restraint excludes lethal force and retaliation under the cost gap. The three
address scopes remain distinct under vocational and contextual variation, and restoration
preserves the constitutive bearer. -/
theorem defensive_restraint_three_mode_address_and_bearer_preservation.{u, v, w} :
    (type_of% defensive_means_decouples_from_lethal_intent) ∧
    (type_of% (@three_mode_address_non_collapsible.{u, v})) ∧
    (type_of% (@RestorationOperator.preserves_bearer.{w})) :=
  ⟨defensive_means_decouples_from_lethal_intent,
   @three_mode_address_non_collapsible.{u, v},
   @RestorationOperator.preserves_bearer.{w}⟩

end DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation
