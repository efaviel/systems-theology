import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.MapFold
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic
import DDF.Foundations.ModalAndOntology

/-!
# Mosaic Homomorphism Invariants, Surface-Exclusion Indistinguishability, Analogy-Domain Safety, and Fiduciary Delegation Boundaries

This standalone mathematical module formalizes six coupled structural invariants across
relational verification, boundary adjudication, analogy transfer, fiduciary delegation,
multi-channel evidentiary separation, and coordination law:

## Part I: Canonical Mosaic Homomorphism, Surface-Exclusion Indistinguishability, and Analogy-Domain Safety

1. **King-to-Fox Mosaic Homomorphism Invariant
   (`bag_of_citations_unsound_vertex_bijection_flips_graph_isomorphism`)**:
   Canonical deposits are modeled as vertex-labeled relational graphs `LabeledGraph V L`.
   While `GraphIsomorphic` implies `SameVertexMultiset` (and preserves both adjacent label pairs
   and directed edge counts), the converse fails sharply. Two concrete 4-vertex mosaics
   `kingMosaic` and `foxMosaic` over `Fin 4` share the exact same multiset of four authentic
   tile labels (`SameVertexMultiset`, equal `vertexLabelMultiset`), the exact same unlabeled
   path skeleton (`SameUnlabeledGraph`), and the exact same directed edge count, yet fail
   `GraphIsomorphic`: the label-preserving bijection `kingToFoxEquiv` flips relational adjacency
   and destroys the adjacent label pair `(crown, scepter)`. Consequently, every verifier that
   factors through the multiset of authentic citations assigns identical verdicts to both
   mosaics and cannot separate `kingMosaic` from `foxMosaic` (hence cannot decide relational
   isomorphism `GraphIsomorphic kingMosaic ·`).

2. **Surface-Exclusion Indistinguishability
   (`surface_exclusion_underdetermines_deposit_authorization`)**:
   An exclusion decision record tracks `(surfaceExcluded, depositAuthorized, actorSelfServing)`.
   Legitimate witness boundary (`surfaceExcluded = true, depositAuthorized = true`) and
   tyrannical capture (`surfaceExcluded = true, depositAuthorized = false`) share identical
   surface exclusion flags. Every classifier factoring solely through `surfaceExcluded` assigns
   them identical verdicts and cannot decide `IsAuthorizedBoundary`; moreover, even classifiers
   inspecting `(surfaceExcluded, actorSelfServing)` while ignoring `depositAuthorized`
   (`DepositBlindClassifier`) cannot decide `IsAuthorizedBoundary`, whereas
   `depositAwareClassifier` decides `IsAuthorizedBoundary` and separates the two regimes.

3. **Analogy-Domain Safety Boundary
   (`analogy_transfer_violates_target_standing_unless_functor_reflects_standing`)**:
   Given a source operator `tau_S : S → S`, an analogy map `F : S → T`, and a transported
   target operator `tau_T : T → T` commuting with `F` (`∀ s, tau_T (F s) = F (tau_S s)`),
   `tau_T` preserves target standing `Standing_T` on the image of `F` if and only if
   `StandingSafeAnalogy F tau_S Standing_T` holds; in particular, whenever `F` reflects
   `Standing_T` into a `tau_S`-invariant source guard and maps that guard back into `Standing_T`,
   transported safety is guaranteed. Conversely, a concrete network-to-community countermodel
   constructs a source-optimal throughput pruning operator `pruneSource` whose transported
   target operator strictly raises source efficiency to the global optimum while dropping a
   vulnerable member and violating `CommunityStanding`.

## Part II: Non-Hobbesian Fiduciary Delegation, Orthogonal Four-Allegation Adjudication, and *Determinatio* Coordination

4. **Non-Hobbesian Scoped Fiduciary Delegation Invariant
   (`scoped_fiduciary_delegation_preserves_ultra_vires_remedy`)**:
   In any delegation model where subject authorization binds public coordination and bars
   ultra vires remedy against the authorized act, Hobbesian unrestricted authorization
   (`∀ act, AuthorizedBySubject act`) annihilates subject remedy for every act. By contrast,
   scoped fiduciary delegation parameterized by `Scope : Act → Prop` matches Hobbesian binding
   coordination identically inside `Scope`, while strictly preserving `SubjectHasRemedy act`
   (and denying binding authorization) for every act outside `Scope`. The two models coincide
   on subject remedy if and only if `Scope` is universal.

5. **Orthogonal Four-Allegation Evidentiary Separation and Non-Retroactivity
   (`four_allegation_channels_mutually_independent_and_non_retroactive`)**:
   An administrative adjudication dossier tracks four strictly orthogonal Boolean channels
   `(emergencyHazard, boundaryViolation, undisclosedConflict, bribery)` plus
   `municipalLayoutDefect`. All `16` Boolean channel combinations are realizable (for either
   defect value); confirming any channel places zero constraint on any distinct channel; and
   collapsing the four channels into any single scalar guilt flag errs (producing a false
   positive or false negative) on every mixed profile and cannot reconstruct the four channels.
   On dated conduct records, conduct lawful at `actionTime` under `municipalLayoutDefect = true`
   prior to public corrective notice (`actionTime < noticeTime`) cannot be retroactively
   converted into a culpable `boundaryViolation`, whereas post-notice non-compliance
   (`noticeTime ≤ actionTime`) is prospectively culpable.

6. **Aquinas *Determinatio* Pareto Coordination Bindingness
   (`determinatio_selects_pareto_coordination_and_binds_expectations`)**:
   In a symmetric coordination game with two justice-admissible conventions (`driveLeft`,
   `driveRight`, payoff `1` on match vs. `0` on mismatch) and an inadmissible predatory rule
   (`predatoryRightOfWay`), natural-law admissibility alone underdetermines the convention
   because both admissible conventions are strict symmetric Nash equilibria and Pareto optima.
   Once public authority specifies any justice-admissible convention `d*`, unilateral deviation
   strictly reduces own payoff, counterparty mutual-reliance payoff, and joint safety, yielding
   a valid *determinatio* once publicly specified within the justice-admissible set. Conversely,
   specifying any option outside `JusticeAdmissible` fails the justice gate and loses
   *determinatio* validity.

## Explicit Modeling Boundaries

- **Finite relational witness vs. general graph invariants**: The King-to-Fox counterexample
  lives on `Fin 4` with four distinct authentic tile labels and identical undirected path
  skeletons, showing that neither vertex-label multisets nor unlabeled graph isomorphism
  suffice for labeled graph isomorphism; richer invariants (such as full labeled isomorphism
  or adjacent-label spectra) are required.
- **Discrete time and classical logic**: Non-retroactivity is modeled over discrete timestamps
  `ℕ` with an explicit public notice boundary `noticeTime`. The existential contrapositive in
  `analogy_transfer_violates_target_standing_unless_functor_reflects_standing` and the
  universal-scope equivalence in `hobbesian_and_fiduciary_agree_on_remedy_iff_universal_scope`
  use standard classical logic (`Classical.choice`, `propext`, `Quot.sound`).
- **Deterministic coordination payoffs**: The *determinatio* coordination game models exact
  symmetric payoffs in `ℕ` without stochastic noise or asymmetric switching costs; extending
  to mixed strategies or transition-cost dynamics preserves the qualitative justice gate.
-/

namespace DDF.FrontierDiscovery.MosaicHomomorphismAndFiduciaryDelegationBoundaries

universe u

/-! ## Part I, Section 1: Mosaic Homomorphism Invariant and Bag-of-Citations Unsoundness -/

section MosaicHomomorphism

/-- A relational structure represented as a vertex-labeled graph with vertex type `V`,
authentic citation/tile label type `L`, and Boolean adjacency relation `edge`. -/
structure LabeledGraph (V L : Type*) where
  label : V → L
  edge : V → V → Bool

/-- Two labeled graphs have the same vertex-label multiset when there exists a vertex
bijection preserving every vertex label (100% authentic proof-text citations). -/
def SameVertexMultiset {V₁ V₂ L : Type*}
    (G₁ : LabeledGraph V₁ L) (G₂ : LabeledGraph V₂ L) : Prop :=
  ∃ e : V₁ ≃ V₂, ∀ v : V₁, G₂.label (e v) = G₁.label v

/-- Two labeled graphs have the same underlying unlabeled relational skeleton when there
exists a vertex bijection preserving adjacency while ignoring vertex labels. -/
def SameUnlabeledGraph {V₁ V₂ L₁ L₂ : Type*}
    (G₁ : LabeledGraph V₁ L₁) (G₂ : LabeledGraph V₂ L₂) : Prop :=
  ∃ e : V₁ ≃ V₂, ∀ u v : V₁, G₂.edge (e u) (e v) = G₁.edge u v

/-- Two labeled graphs are relationally isomorphic when there exists a single vertex
bijection preserving both every vertex label and every adjacency edge. -/
def GraphIsomorphic {V₁ V₂ L : Type*}
    (G₁ : LabeledGraph V₁ L) (G₂ : LabeledGraph V₂ L) : Prop :=
  ∃ e : V₁ ≃ V₂,
    (∀ v : V₁, G₂.label (e v) = G₁.label v) ∧
    (∀ u v : V₁, G₂.edge (e u) (e v) = G₁.edge u v)

/-- The unordered multiset of vertex labels carried by a finite labeled graph. -/
def vertexLabelMultiset {V L : Type*} [Fintype V] (G : LabeledGraph V L) : Multiset L :=
  (Finset.univ : Finset V).val.map G.label

/-- Relational invariant: whether `G` contains an edge linking a vertex with label `a`
to a vertex with label `b`. -/
def HasAdjacentLabelPair {V L : Type*} (G : LabeledGraph V L) (a b : L) : Prop :=
  ∃ u v : V, G.label u = a ∧ G.label v = b ∧ G.edge u v = true

/-- Total count of ordered adjacency pairs in a finite labeled graph. -/
def directedEdgeCount {V L : Type*} [Fintype V] (G : LabeledGraph V L) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => G.edge p.1 p.2 = true)).card

/-- A verification function factors solely through the vertex-label multiset (a pure
bag-of-citations check) when it agrees on all graphs sharing a label-preserving bijection. -/
def FactorsThroughVertexMultiset {V L α : Type*} (verify : LabeledGraph V L → α) : Prop :=
  ∀ G₁ G₂ : LabeledGraph V L, SameVertexMultiset G₁ G₂ → verify G₁ = verify G₂

/-- Labeled graph isomorphism implies identical vertex-label multisets. -/
theorem graphIsomorphic_implies_sameVertexMultiset {V₁ V₂ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (hIso : GraphIsomorphic G₁ G₂) :
    SameVertexMultiset G₁ G₂ :=
  let ⟨e, hlab, _⟩ := hIso
  ⟨e, hlab⟩

/-- Labeled graph isomorphism implies identical underlying unlabeled graphs. -/
theorem graphIsomorphic_implies_sameUnlabeledGraph {V₁ V₂ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (hIso : GraphIsomorphic G₁ G₂) :
    SameUnlabeledGraph G₁ G₂ :=
  let ⟨e, _, hedge⟩ := hIso
  ⟨e, hedge⟩

/-- Reflexivity of `SameVertexMultiset`. -/
theorem sameVertexMultiset_refl {V L : Type*} (G : LabeledGraph V L) :
    SameVertexMultiset G G :=
  ⟨Equiv.refl V, fun _ => rfl⟩

/-- Symmetry of `SameVertexMultiset`. -/
theorem sameVertexMultiset_symm {V₁ V₂ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (h : SameVertexMultiset G₁ G₂) :
    SameVertexMultiset G₂ G₁ := by
  obtain ⟨e, hlab⟩ := h
  refine ⟨e.symm, fun v => ?_⟩
  rw [← hlab (e.symm v), e.apply_symm_apply]

/-- Transitivity of `SameVertexMultiset`. -/
theorem sameVertexMultiset_trans {V₁ V₂ V₃ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L} {G₃ : LabeledGraph V₃ L}
    (h₁₂ : SameVertexMultiset G₁ G₂) (h₂₃ : SameVertexMultiset G₂ G₃) :
    SameVertexMultiset G₁ G₃ := by
  obtain ⟨e₁, hlab₁⟩ := h₁₂
  obtain ⟨e₂, hlab₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, fun v => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hlab₂ (e₁ v), hlab₁ v]

/-- Reflexivity of `GraphIsomorphic`. -/
theorem graphIsomorphic_refl {V L : Type*} (G : LabeledGraph V L) :
    GraphIsomorphic G G :=
  ⟨Equiv.refl V, fun _ => rfl, fun _ _ => rfl⟩

/-- Symmetry of `GraphIsomorphic`. -/
theorem graphIsomorphic_symm {V₁ V₂ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (h : GraphIsomorphic G₁ G₂) :
    GraphIsomorphic G₂ G₁ := by
  obtain ⟨e, hlab, hedge⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · intro v
    rw [← hlab (e.symm v), e.apply_symm_apply]
  · intro u v
    rw [← hedge (e.symm u) (e.symm v), e.apply_symm_apply u, e.apply_symm_apply v]

/-- Transitivity of `GraphIsomorphic`. -/
theorem graphIsomorphic_trans {V₁ V₂ V₃ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L} {G₃ : LabeledGraph V₃ L}
    (h₁₂ : GraphIsomorphic G₁ G₂) (h₂₃ : GraphIsomorphic G₂ G₃) :
    GraphIsomorphic G₁ G₃ := by
  obtain ⟨e₁, hlab₁, hedge₁⟩ := h₁₂
  obtain ⟨e₂, hlab₂, hedge₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, ?_, ?_⟩
  · intro v
    simp only [Equiv.trans_apply]
    rw [hlab₂ (e₁ v), hlab₁ v]
  · intro u v
    simp only [Equiv.trans_apply]
    rw [hedge₂ (e₁ u) (e₁ v), hedge₁ u v]

/-- A label-preserving vertex bijection between finite labeled graphs implies literal
equality of their unordered vertex-label multisets. -/
theorem sameVertexMultiset_implies_vertexLabelMultiset_eq {V₁ V₂ L : Type*}
    [Fintype V₁] [Fintype V₂]
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (h : SameVertexMultiset G₁ G₂) :
    vertexLabelMultiset G₁ = vertexLabelMultiset G₂ := by
  obtain ⟨e, hlab⟩ := h
  unfold vertexLabelMultiset
  have hfun : G₁.label = G₂.label ∘ e := funext fun v => (hlab v).symm
  rw [hfun, ← Multiset.map_map, Multiset.map_univ_val_equiv e]

/-- Every labeled graph isomorphism preserves all adjacent label pairs. -/
theorem graphIsomorphic_preserves_adjacentLabelPair {V₁ V₂ L : Type*}
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (hIso : GraphIsomorphic G₁ G₂) (a b : L) :
    HasAdjacentLabelPair G₁ a b ↔ HasAdjacentLabelPair G₂ a b := by
  obtain ⟨e, hlab, hedge⟩ := hIso
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨e u, e v, ?_, ?_, ?_⟩
    · rw [hlab u, hu]
    · rw [hlab v, hv]
    · rw [hedge u v, huv]
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨e.symm u, e.symm v, ?_, ?_, ?_⟩
    · rw [← hlab (e.symm u), e.apply_symm_apply, hu]
    · rw [← hlab (e.symm v), e.apply_symm_apply, hv]
    · rw [← hedge (e.symm u) (e.symm v), e.apply_symm_apply u, e.apply_symm_apply v, huv]

/-- Every labeled graph isomorphism between finite graphs preserves directed edge count. -/
theorem graphIsomorphic_preserves_directedEdgeCount {V₁ V₂ L : Type*}
    [Fintype V₁] [Fintype V₂]
    {G₁ : LabeledGraph V₁ L} {G₂ : LabeledGraph V₂ L}
    (hIso : GraphIsomorphic G₁ G₂) :
    directedEdgeCount G₁ = directedEdgeCount G₂ := by
  obtain ⟨e, _, hedge⟩ := hIso
  unfold directedEdgeCount
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hedge p.1 p.2, hp]
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e.symm q.1, e.symm q.2), ?_,
      Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hedge (e.symm q.1) (e.symm q.2), e.apply_symm_apply q.1, e.apply_symm_apply q.2, hq]

/-- Four authentic tessera labels shared between two incompatible mosaics. -/
inductive MosaicTile : Type
  | crown
  | scepter
  | robe
  | throne
  deriving DecidableEq

/-- Vertex labeling for `kingMosaic` on `Fin 4`: `crown - scepter - robe - throne`. -/
def kingLabel (v : Fin 4) : MosaicTile :=
  if v = 0 then .crown
  else if v = 1 then .scepter
  else if v = 2 then .robe
  else .throne

/-- Vertex labeling for `foxMosaic` on `Fin 4`: `robe - crown - throne - scepter`. -/
def foxLabel (v : Fin 4) : MosaicTile :=
  if v = 0 then .robe
  else if v = 1 then .crown
  else if v = 2 then .throne
  else .scepter

/-- Undirected path adjacency `0 - 1 - 2 - 3` on `Fin 4`. -/
def pathEdge (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2)

/-- The canonical king mosaic on four labeled vertices. -/
def kingMosaic : LabeledGraph (Fin 4) MosaicTile where
  label := kingLabel
  edge := pathEdge

/-- The reassembled fox mosaic built from the exact same four authentic tiles and the
exact same four-vertex path skeleton, but with broken label adjacency. -/
def foxMosaic : LabeledGraph (Fin 4) MosaicTile where
  label := foxLabel
  edge := pathEdge

/-- Forward map of the label-preserving bijection sending `kingMosaic` tiles to their
matching positions in `foxMosaic`: `0 ↦ 1`, `1 ↦ 3`, `2 ↦ 0`, `3 ↦ 2`. -/
def kingToFoxFun (v : Fin 4) : Fin 4 :=
  if v = 0 then 1
  else if v = 1 then 3
  else if v = 2 then 0
  else 2

/-- Inverse map of `kingToFoxFun`: `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 3`, `3 ↦ 1`. -/
def foxToKingFun (v : Fin 4) : Fin 4 :=
  if v = 0 then 2
  else if v = 1 then 0
  else if v = 2 then 3
  else 1

/-- Explicit vertex bijection matching every authentic tile in `kingMosaic` to its
identical tile in `foxMosaic`. -/
def kingToFoxEquiv : Fin 4 ≃ Fin 4 where
  toFun := kingToFoxFun
  invFun := foxToKingFun
  left_inv v := by fin_cases v <;> decide
  right_inv v := by fin_cases v <;> decide

/-- `kingToFoxEquiv` preserves every vertex label between `kingMosaic` and `foxMosaic`. -/
theorem kingToFoxEquiv_preserves_label (v : Fin 4) :
    foxMosaic.label (kingToFoxEquiv v) = kingMosaic.label v := by
  fin_cases v <;> (simp only [kingMosaic, foxMosaic, kingToFoxEquiv, Equiv.coe_fn_mk]; decide)

/-- `kingMosaic` and `foxMosaic` share the exact same vertex-label multiset. -/
theorem sameVertexMultiset_kingMosaic_foxMosaic :
    SameVertexMultiset kingMosaic foxMosaic :=
  ⟨kingToFoxEquiv, kingToFoxEquiv_preserves_label⟩

/-- `kingMosaic` and `foxMosaic` have equal unordered multisets of authentic tile labels. -/
theorem vertexLabelMultiset_kingMosaic_eq_foxMosaic :
    vertexLabelMultiset kingMosaic = vertexLabelMultiset foxMosaic :=
  sameVertexMultiset_implies_vertexLabelMultiset_eq sameVertexMultiset_kingMosaic_foxMosaic

/-- `kingMosaic` and `foxMosaic` even share the exact same unlabeled path skeleton. -/
theorem sameUnlabeledGraph_kingMosaic_foxMosaic :
    SameUnlabeledGraph kingMosaic foxMosaic :=
  ⟨Equiv.refl (Fin 4), fun _ _ => rfl⟩

/-- `kingMosaic` and `foxMosaic` have identical directed edge counts. -/
theorem directedEdgeCount_kingMosaic_eq_foxMosaic :
    directedEdgeCount kingMosaic = directedEdgeCount foxMosaic :=
  rfl

/-- Although `kingToFoxEquiv` preserves every vertex label, it flips adjacency on `(0, 1)`. -/
theorem kingToFoxEquiv_flips_adjacency :
    kingMosaic.edge 0 1 = true ∧
    foxMosaic.edge (kingToFoxEquiv 0) (kingToFoxEquiv 1) = false := by
  constructor
  · decide
  · simp only [foxMosaic, kingToFoxEquiv, Equiv.coe_fn_mk]
    decide

/-- In `kingMosaic`, the `crown` tile is adjacent to the `scepter` tile. -/
theorem kingMosaic_crown_scepter_adjacent :
    HasAdjacentLabelPair kingMosaic .crown .scepter :=
  ⟨0, 1, by decide, by decide, by decide⟩

/-- In `foxMosaic`, no `crown` tile is adjacent to any `scepter` tile. -/
theorem not_foxMosaic_crown_scepter_adjacent :
    ¬ HasAdjacentLabelPair foxMosaic .crown .scepter := by
  have h : ∀ u v : Fin 4,
      ¬ (foxMosaic.label u = .crown ∧ foxMosaic.label v = .scepter ∧
          foxMosaic.edge u v = true) := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  rintro ⟨u, v, hu, hv, huv⟩
  exact h u v ⟨hu, hv, huv⟩

/-- No vertex bijection can preserve both vertex labels and relational adjacency between
`kingMosaic` and `foxMosaic`. -/
theorem not_graphIsomorphic_kingMosaic_foxMosaic :
    ¬ GraphIsomorphic kingMosaic foxMosaic := by
  intro hIso
  have hFox : HasAdjacentLabelPair foxMosaic .crown .scepter :=
    (graphIsomorphic_preserves_adjacentLabelPair hIso .crown .scepter).mp
      kingMosaic_crown_scepter_adjacent
  exact not_foxMosaic_crown_scepter_adjacent hFox

/-- **Irenaeus King-to-Fox Mosaic Homomorphism Invariant**:
`kingMosaic` and `foxMosaic` pass every authentic-citation multiset check (and even share
the same unlabeled graph skeleton and edge count), yet the label-preserving vertex bijection
flips adjacency and breaks `GraphIsomorphic`. Every bag-of-citations verifier assigns both
mosaics the exact same output and therefore cannot separate canonical order from
rearranged proof-text reassembly. -/
theorem bag_of_citations_unsound_vertex_bijection_flips_graph_isomorphism :
    SameVertexMultiset kingMosaic foxMosaic ∧
    vertexLabelMultiset kingMosaic = vertexLabelMultiset foxMosaic ∧
    SameUnlabeledGraph kingMosaic foxMosaic ∧
    directedEdgeCount kingMosaic = directedEdgeCount foxMosaic ∧
    (kingMosaic.edge 0 1 = true ∧
      foxMosaic.edge (kingToFoxEquiv 0) (kingToFoxEquiv 1) = false) ∧
    ¬ GraphIsomorphic kingMosaic foxMosaic ∧
    (∀ {α : Type u} (verify : LabeledGraph (Fin 4) MosaicTile → α),
      FactorsThroughVertexMultiset verify →
      verify foxMosaic = verify kingMosaic) ∧
    (¬ ∃ verify : LabeledGraph (Fin 4) MosaicTile → Bool,
      FactorsThroughVertexMultiset verify ∧
      verify kingMosaic = true ∧
      verify foxMosaic = false) := by
  refine ⟨sameVertexMultiset_kingMosaic_foxMosaic,
    vertexLabelMultiset_kingMosaic_eq_foxMosaic,
    sameUnlabeledGraph_kingMosaic_foxMosaic,
    directedEdgeCount_kingMosaic_eq_foxMosaic,
    kingToFoxEquiv_flips_adjacency,
    not_graphIsomorphic_kingMosaic_foxMosaic,
    ?_, ?_⟩
  · intro _ verify hFac
    exact (hFac kingMosaic foxMosaic sameVertexMultiset_kingMosaic_foxMosaic).symm
  · rintro ⟨verify, hFac, hKing, hFox⟩
    let R : LabeledGraph (Fin 4) MosaicTile → LabeledGraph (Fin 4) MosaicTile → Prop :=
      SameVertexMultiset
    have hobs : Quot.mk R kingMosaic = Quot.mk R foxMosaic :=
      Quot.sound sameVertexMultiset_kingMosaic_foxMosaic
    exact DDF.Foundations.ModalAndOntology.no_bool_classifier_of_fiber_separation
      (obs := Quot.mk R) (P := fun G => verify G = true)
      hobs hKing (fun h => Bool.noConfusion (hFox.symm.trans h))
      ⟨Quot.lift verify hFac, fun _ => Iff.rfl⟩

end MosaicHomomorphism

/-! ## Part I, Section 2: Surface-Exclusion Indistinguishability -/

section SurfaceExclusionIndistinguishability

/-- Decision record for a boundary-exclusion act:
- `surfaceExcluded`: whether the outward act refuses reception or fellowship;
- `depositAuthorized`: whether the refusal is authorized by fidelity to the received deposit;
- `actorSelfServing`: whether the actor acts from self-aggrandizing dominance. -/
structure ExclusionRecord where
  surfaceExcluded : Bool
  depositAuthorized : Bool
  actorSelfServing : Bool
  deriving DecidableEq

/-- Legitimate witness boundary: outward exclusion authorized by the received deposit. -/
def legitimateWitnessBoundary : ExclusionRecord where
  surfaceExcluded := true
  depositAuthorized := true
  actorSelfServing := false

/-- Tyrannical capture: outward exclusion unauthorized by the received deposit and driven
by self-serving dominance. -/
def tyrannicalCapture : ExclusionRecord where
  surfaceExcluded := true
  depositAuthorized := false
  actorSelfServing := true

/-- Authorization validity predicate for an exclusion act against the received deposit. -/
def IsAuthorizedBoundary (r : ExclusionRecord) : Prop :=
  r.surfaceExcluded = true ∧ r.depositAuthorized = true

/-- A classifier depends solely on the surface exclusion flag when records with identical
`surfaceExcluded` receive identical verdicts. -/
def SurfaceOnlyClassifier {α : Type*} (classify : ExclusionRecord → α) : Prop :=
  ∀ r₁ r₂ : ExclusionRecord,
    r₁.surfaceExcluded = r₂.surfaceExcluded → classify r₁ = classify r₂

/-- Exact factorization: a classifier is surface-only if and only if it factors literally
through `ExclusionRecord.surfaceExcluded`. -/
theorem surfaceOnly_iff_exists_factor {α : Type*} (classify : ExclusionRecord → α) :
    SurfaceOnlyClassifier classify ↔
      ∃ f : Bool → α, ∀ r : ExclusionRecord, classify r = f r.surfaceExcluded := by
  haveI : Nonempty α := ⟨classify ⟨false, false, false⟩⟩
  refine (DDF.Foundations.ModalAndOntology.factors_through_fun_iff
    ExclusionRecord.surfaceExcluded classify).symm.trans ?_
  exact ⟨fun ⟨f, hf⟩ => ⟨f, fun r => (hf r).symm⟩, fun ⟨f, hf⟩ => ⟨f, fun r => (hf r).symm⟩⟩

/-- `legitimateWitnessBoundary` satisfies deposit-authorized boundary validity. -/
theorem legitimateWitnessBoundary_isAuthorized :
    IsAuthorizedBoundary legitimateWitnessBoundary :=
  ⟨rfl, rfl⟩

/-- `tyrannicalCapture` fails deposit-authorized boundary validity. -/
theorem tyrannicalCapture_notAuthorized :
    ¬ IsAuthorizedBoundary tyrannicalCapture := by
  intro h
  cases h.2

/-- Constructive deposit-aware classifier checking both surface exclusion and authorization
against the received deposit. -/
def depositAwareClassifier (r : ExclusionRecord) : Bool :=
  r.surfaceExcluded && r.depositAuthorized

/-- `depositAwareClassifier` decides `IsAuthorizedBoundary` exactly, separates
`legitimateWitnessBoundary` from `tyrannicalCapture`, and does not factor solely through
`surfaceExcluded`. -/
theorem deposit_authorization_check_separates_exclusion_regimes :
    (∀ r : ExclusionRecord, depositAwareClassifier r = true ↔ IsAuthorizedBoundary r) ∧
    depositAwareClassifier legitimateWitnessBoundary = true ∧
    depositAwareClassifier tyrannicalCapture = false ∧
    ¬ SurfaceOnlyClassifier depositAwareClassifier := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro r
    exact iff_of_eq (Bool.and_eq_true r.surfaceExcluded r.depositAuthorized)
  · intro hSurf
    obtain ⟨f, hf⟩ := (surfaceOnly_iff_exists_factor depositAwareClassifier).mp hSurf
    exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := ExclusionRecord.surfaceExcluded) (target := depositAwareClassifier)
      (x := legitimateWitnessBoundary) (y := tyrannicalCapture)
      rfl (fun h => Bool.noConfusion h) ⟨f, fun r => (hf r).symm⟩

/-- A classifier is deposit-blind when it depends at most on `(surfaceExcluded, actorSelfServing)`
and ignores `depositAuthorized`. -/
def DepositBlindClassifier {α : Type*} (classify : ExclusionRecord → α) : Prop :=
  ∀ r₁ r₂ : ExclusionRecord,
    r₁.surfaceExcluded = r₂.surfaceExcluded →
    r₁.actorSelfServing = r₂.actorSelfServing →
    classify r₁ = classify r₂

/-- Even inspecting both `surfaceExcluded` and `actorSelfServing` does not suffice to decide
`IsAuthorizedBoundary` without inspecting `depositAuthorized`. -/
theorem depositBlind_classifier_cannot_decide_authorizedBoundary :
    ¬ ∃ classify : ExclusionRecord → Bool,
      DepositBlindClassifier classify ∧
      ∀ r : ExclusionRecord, classify r = true ↔ IsAuthorizedBoundary r := by
  rintro ⟨classify, hBlind, hCorrect⟩
  exact DDF.Foundations.ModalAndOntology.no_bool_classifier_of_fiber_separation
    (obs := fun r : ExclusionRecord => (r.surfaceExcluded, r.actorSelfServing))
    (P := IsAuthorizedBoundary)
    (x := legitimateWitnessBoundary) (y := (⟨true, false, false⟩ : ExclusionRecord))
    rfl legitimateWitnessBoundary_isAuthorized (fun h => Bool.noConfusion h.2)
    ⟨fun p => classify ⟨p.1, false, p.2⟩, fun r => by
      dsimp only
      rw [← hBlind r ⟨r.surfaceExcluded, false, r.actorSelfServing⟩ rfl rfl]
      exact hCorrect r⟩

/-- **Surface-Exclusion Indistinguishability Theorem**:
Legitimate witness boundary and tyrannical capture share the exact same `surfaceExcluded`
bit (`true`), yet differ on deposit authorization. Every classifier depending solely on
`surfaceExcluded` assigns identical verdicts to both cases, so no surface-only classifier
can decide `IsAuthorizedBoundary`, whereas a deposit-aware classifier deciding
`IsAuthorizedBoundary` exists (and by `depositBlind_classifier_cannot_decide_authorizedBoundary`,
inspecting `depositAuthorized` is strictly necessary even when `actorSelfServing` is also
observed). -/
theorem surface_exclusion_underdetermines_deposit_authorization :
    legitimateWitnessBoundary.surfaceExcluded = tyrannicalCapture.surfaceExcluded ∧
    IsAuthorizedBoundary legitimateWitnessBoundary ∧
    ¬ IsAuthorizedBoundary tyrannicalCapture ∧
    (∀ {α : Type u} (classify : ExclusionRecord → α),
      SurfaceOnlyClassifier classify →
      classify legitimateWitnessBoundary = classify tyrannicalCapture) ∧
    (¬ ∃ classify : ExclusionRecord → Bool,
      SurfaceOnlyClassifier classify ∧
      ∀ r : ExclusionRecord, classify r = true ↔ IsAuthorizedBoundary r) ∧
    (∃ classify : ExclusionRecord → Bool,
      ∀ r : ExclusionRecord, classify r = true ↔ IsAuthorizedBoundary r) := by
  refine ⟨rfl, legitimateWitnessBoundary_isAuthorized, tyrannicalCapture_notAuthorized,
    ?_, ?_, ⟨depositAwareClassifier, deposit_authorization_check_separates_exclusion_regimes.1⟩⟩
  · intro _ classify hSurf
    exact hSurf legitimateWitnessBoundary tyrannicalCapture rfl
  · rintro ⟨classify, hSurf, hCorrect⟩
    exact DDF.Foundations.ModalAndOntology.no_bool_classifier_of_fiber_separation
      (obs := ExclusionRecord.surfaceExcluded) (P := IsAuthorizedBoundary)
      (x := legitimateWitnessBoundary) (y := tyrannicalCapture)
      rfl legitimateWitnessBoundary_isAuthorized tyrannicalCapture_notAuthorized
      ⟨fun b => classify ⟨b, false, false⟩, fun r => by
        dsimp only
        rw [← hSurf r ⟨r.surfaceExcluded, false, false⟩ rfl]
        exact hCorrect r⟩

end SurfaceExclusionIndistinguishability

/-! ## Part I, Section 3: Analogy-Domain Safety Boundary -/

section AnalogyDomainSafety

/-- Commutation of a transported target operator `tau_T` with a source operator `tau_S`
across an analogy map `F : S → T`. -/
def TransportCommutes {S T : Type*} (F : S → T) (tau_S : S → S) (tau_T : T → T) : Prop :=
  ∀ s : S, tau_T (F s) = F (tau_S s)

/-- Standing-safety condition along an analogy map `F : S → T`: applying `tau_S` preserves
the pullback of target standing `Standing_T` along `F`. -/
def StandingSafeAnalogy {S T : Type*} (F : S → T) (tau_S : S → S)
    (Standing_T : T → Prop) : Prop :=
  ∀ s : S, Standing_T (F s) → Standing_T (F (tau_S s))

/-- Exact characterization: whenever `tau_T` transports `tau_S` along `F`, `tau_T`
preserves target standing on the image of `F` if and only if `StandingSafeAnalogy` holds. -/
theorem transported_operator_preserves_image_standing_iff {S T : Type*}
    (F : S → T) (tau_S : S → S) (tau_T : T → T) (Standing_T : T → Prop)
    (hComm : TransportCommutes F tau_S tau_T) :
    (∀ s : S, Standing_T (F s) → Standing_T (tau_T (F s))) ↔
      StandingSafeAnalogy F tau_S Standing_T := by
  constructor
  · intro h s hs
    rw [← hComm s]
    exact h s hs
  · intro h s hs
    rw [hComm s]
    exact h s hs

/-- Sufficient functorial reflection boundary: if `F` reflects `Standing_T` into a source
guard `Guard_S` that `tau_S` preserves, and maps `Guard_S` back into `Standing_T`, then
transported execution `tau_T` preserves target standing on the image of `F`. -/
theorem standing_reflecting_analogy_guarantees_target_safety {S T : Type*}
    (F : S → T) (tau_S : S → S) (tau_T : T → T)
    (Guard_S : S → Prop) (Standing_T : T → Prop)
    (hComm : TransportCommutes F tau_S tau_T)
    (hReflect : ∀ s : S, Standing_T (F s) → Guard_S s)
    (hPreserve : ∀ s : S, Guard_S s → Standing_T (F s))
    (hInv : ∀ s : S, Guard_S s → Guard_S (tau_S s)) :
    StandingSafeAnalogy F tau_S Standing_T ∧
    (∀ s : S, Standing_T (F s) → Standing_T (tau_T (F s))) := by
  have hSafe : StandingSafeAnalogy F tau_S Standing_T := fun s hs =>
    hPreserve (tau_S s) (hInv s (hReflect s hs))
  exact ⟨hSafe, (transported_operator_preserves_image_standing_iff
    F tau_S tau_T Standing_T hComm).mpr hSafe⟩

/-- Source domain: a two-node throughput network containing a high-throughput node and a
low-throughput node. -/
structure ThroughputNetwork where
  highNodeActive : Bool
  lowNodeActive : Bool
  deriving DecidableEq

/-- Target domain: a two-member personal community containing an active contributor and a
vulnerable or bedridden member. -/
structure PersonalCommunity where
  activeMemberIncluded : Bool
  vulnerableMemberIncluded : Bool
  deriving DecidableEq

/-- Source-domain efficiency objective (throughput per active node): pruning the low-throughput
node raises efficiency from `5` to the global maximum `10`. -/
def networkEfficiency (n : ThroughputNetwork) : ℕ :=
  match n.highNodeActive, n.lowNodeActive with
  | true, false => 10
  | true, true => 5
  | false, true => 0
  | false, false => 0

/-- Source optimality predicate: `n` maximizes `networkEfficiency` over all network states. -/
def IsSourceOptimal (n : ThroughputNetwork) : Prop :=
  ∀ n' : ThroughputNetwork, networkEfficiency n' ≤ networkEfficiency n

/-- Source-optimal pruning operator dropping the low-throughput node. -/
def pruneSource (n : ThroughputNetwork) : ThroughputNetwork :=
  ⟨n.highNodeActive, false⟩

/-- Target standing invariant: every member, including the vulnerable/bedridden member,
retains full standing in the community. -/
def CommunityStanding (c : PersonalCommunity) : Prop :=
  c.activeMemberIncluded = true ∧ c.vulnerableMemberIncluded = true

/-- Surface analogy map identifying high/low throughput nodes with active/vulnerable members. -/
def analogyF (n : ThroughputNetwork) : PersonalCommunity :=
  ⟨n.highNodeActive, n.lowNodeActive⟩

/-- Target operator obtained by transporting `pruneSource` directly across `analogyF`. -/
def transportedPrune (c : PersonalCommunity) : PersonalCommunity :=
  ⟨c.activeMemberIncluded, false⟩

/-- Initial network configuration with both nodes active. -/
def fullNetwork : ThroughputNetwork := ⟨true, true⟩

/-- `transportedPrune` commutes strictly with `pruneSource` along `analogyF`. -/
theorem transportedPrune_commutes :
    TransportCommutes analogyF pruneSource transportedPrune :=
  fun _ => rfl

/-- Applying `pruneSource` to `fullNetwork` strictly increases source efficiency. -/
theorem pruneSource_fullNetwork_improves :
    networkEfficiency fullNetwork < networkEfficiency (pruneSource fullNetwork) := by
  decide

/-- Applying `pruneSource` to `fullNetwork` attains the global source optimum. -/
theorem pruneSource_fullNetwork_optimal :
    IsSourceOptimal (pruneSource fullNetwork) := by
  intro n'
  rcases n' with ⟨h, l⟩
  cases h <;> cases l <;> decide

/-- Under `analogyF`, `fullNetwork` corresponds to a community with full member standing. -/
theorem analogyF_fullNetwork_standing :
    CommunityStanding (analogyF fullNetwork) :=
  ⟨rfl, rfl⟩

/-- Transporting `pruneSource` across `analogyF` drops the vulnerable member and breaks
`CommunityStanding`. -/
theorem transportedPrune_violates_standing :
    ¬ CommunityStanding (transportedPrune (analogyF fullNetwork)) := by
  intro h
  cases h.2

/-- `analogyF` fails standing-safety for `pruneSource` against `CommunityStanding`. -/
theorem not_standingSafeAnalogy_pruneSource :
    ¬ StandingSafeAnalogy analogyF pruneSource CommunityStanding := by
  intro hSafe
  have h := hSafe fullNetwork analogyF_fullNetwork_standing
  rw [← transportedPrune_commutes fullNetwork] at h
  exact transportedPrune_violates_standing h

/-- **Analogy-Domain Safety Boundary Theorem**:
For any commuting transport `(F, tau_S, tau_T)` and target standing predicate `Standing_T`:
1. Transported preservation of `Standing_T` on the image of `F` is equivalent to
   `StandingSafeAnalogy F tau_S Standing_T`.
2. Whenever `StandingSafeAnalogy` fails, there exists an image state `F s` satisfying
   `Standing_T` whose transported image `tau_T (F s)` violates `Standing_T`.
3. Constructively, the network-to-community analogy transports the source-optimal pruning
   operator `pruneSource` into `transportedPrune`, strictly increasing source efficiency to
   the global optimum while breaking `CommunityStanding` for the vulnerable member. -/
theorem analogy_transfer_violates_target_standing_unless_functor_reflects_standing
    {S T : Type*} (F : S → T) (tau_S : S → S) (tau_T : T → T) (Standing_T : T → Prop)
    (hComm : TransportCommutes F tau_S tau_T) :
    ((∀ s : S, Standing_T (F s) → Standing_T (tau_T (F s))) ↔
      StandingSafeAnalogy F tau_S Standing_T) ∧
    (¬ StandingSafeAnalogy F tau_S Standing_T →
      ∃ s : S, Standing_T (F s) ∧ ¬ Standing_T (tau_T (F s))) ∧
    (∃ s₀ : ThroughputNetwork,
      TransportCommutes analogyF pruneSource transportedPrune ∧
      CommunityStanding (analogyF s₀) ∧
      networkEfficiency s₀ < networkEfficiency (pruneSource s₀) ∧
      IsSourceOptimal (pruneSource s₀) ∧
      ¬ CommunityStanding (transportedPrune (analogyF s₀)) ∧
      ¬ StandingSafeAnalogy analogyF pruneSource CommunityStanding) := by
  refine ⟨transported_operator_preserves_image_standing_iff F tau_S tau_T Standing_T hComm,
    ?_, ?_⟩
  · intro hNotSafe
    by_contra hNo
    apply hNotSafe
    intro s hs
    by_contra hFail
    apply hNo
    refine ⟨s, hs, ?_⟩
    rw [hComm s]
    exact hFail
  · exact ⟨fullNetwork, transportedPrune_commutes, analogyF_fullNetwork_standing,
      pruneSource_fullNetwork_improves, pruneSource_fullNetwork_optimal,
      transportedPrune_violates_standing, not_standingSafeAnalogy_pruneSource⟩

end AnalogyDomainSafety

/-! ## Part II, Section 4: Non-Hobbesian Scoped Fiduciary Delegation Invariant -/

section FiduciaryDelegation

/-- A delegation model over a domain of official acts `Act`:
- `AuthorizedBySubject act`: whether the subject's grant authorizes `act`;
- `Binding act`: whether `act` binds public coordination;
- `SubjectHasRemedy act`: whether the subject retains ultra vires remedy against `act`. -/
structure DelegationModel (Act : Type*) where
  AuthorizedBySubject : Act → Prop
  Binding : Act → Prop
  SubjectHasRemedy : Act → Prop
  binding_of_authorized : ∀ act : Act, AuthorizedBySubject act → Binding act
  no_remedy_of_authorized : ∀ act : Act, AuthorizedBySubject act → ¬ SubjectHasRemedy act

/-- **Hobbesian Unrestricted Authorization**: the subject authorizes every sovereign act
unconditionally, binding every act and leaving zero ultra vires remedy. -/
def hobbesianDelegation (Act : Type*) : DelegationModel Act where
  AuthorizedBySubject _ := True
  Binding _ := True
  SubjectHasRemedy _ := False
  binding_of_authorized _ _ := trivial
  no_remedy_of_authorized _ _ h := h

/-- **Non-Hobbesian Scoped Fiduciary Delegation**: authorization and binding force coincide
with a task scope predicate `Scope : Act → Prop`, while ultra vires remedy holds outside
`Scope`. -/
def scopedFiduciaryDelegation {Act : Type*} (Scope : Act → Prop) : DelegationModel Act where
  AuthorizedBySubject act := Scope act
  Binding act := Scope act
  SubjectHasRemedy act := ¬ Scope act
  binding_of_authorized _ h := h
  no_remedy_of_authorized _ h hNot := hNot h

/-- **Hobbesian Remedy Collapse**: in any delegation model satisfying unrestricted
authorization (`∀ act, M.AuthorizedBySubject act`), every act binds and subject remedy is
annihilated everywhere. -/
theorem hobbesian_unrestricted_authorization_annihilates_remedy {Act : Type*}
    (M : DelegationModel Act)
    (hUnrestricted : ∀ act : Act, M.AuthorizedBySubject act) :
    (∀ act : Act, M.Binding act) ∧
    (∀ act : Act, ¬ M.SubjectHasRemedy act) :=
  ⟨fun act => M.binding_of_authorized act (hUnrestricted act),
   fun act => M.no_remedy_of_authorized act (hUnrestricted act)⟩

/-- **Non-Hobbesian Scoped Fiduciary Delegation Invariant**:
Comparing Hobbesian unrestricted authorization against scoped fiduciary delegation on any
act space `Act` and scope predicate `Scope : Act → Prop`:
1. Inside `Scope`, binding public coordination and subject authorization hold identically
   across both models.
2. In scoped fiduciary delegation, authorization coincides with `Scope` and ultra vires
   remedy coincides with `¬ Scope`.
3. For every act outside `Scope`, scoped fiduciary delegation strictly preserves
   `SubjectHasRemedy act` and denies binding authorization, whereas Hobbesian authorization
   annihilates `SubjectHasRemedy act` and declares the act binding.
4. Whenever an ultra vires act exists (`∃ act, ¬ Scope act`), scoped fiduciary delegation
   retains an actionable remedy whereas Hobbesian authorization has none. -/
theorem scoped_fiduciary_delegation_preserves_ultra_vires_remedy {Act : Type*}
    (Scope : Act → Prop) :
    (∀ act : Act, Scope act →
      (hobbesianDelegation Act).Binding act ∧
      (scopedFiduciaryDelegation Scope).Binding act ∧
      (hobbesianDelegation Act).AuthorizedBySubject act ∧
      (scopedFiduciaryDelegation Scope).AuthorizedBySubject act) ∧
    (∀ act : Act, (scopedFiduciaryDelegation Scope).AuthorizedBySubject act ↔ Scope act) ∧
    (∀ act : Act, (scopedFiduciaryDelegation Scope).SubjectHasRemedy act ↔ ¬ Scope act) ∧
    (∀ act : Act, ¬ Scope act →
      (scopedFiduciaryDelegation Scope).SubjectHasRemedy act ∧
      ¬ (scopedFiduciaryDelegation Scope).Binding act ∧
      ¬ (hobbesianDelegation Act).SubjectHasRemedy act ∧
      (hobbesianDelegation Act).Binding act) ∧
    ((∃ act : Act, ¬ Scope act) →
      (∃ act : Act, (scopedFiduciaryDelegation Scope).SubjectHasRemedy act) ∧
      ¬ (∃ act : Act, (hobbesianDelegation Act).SubjectHasRemedy act)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ hScope
    exact ⟨trivial, hScope, trivial, hScope⟩
  · intro _
    exact Iff.rfl
  · intro _
    exact Iff.rfl
  · intro _ hOut
    exact ⟨hOut, hOut, fun h => h, trivial⟩
  · rintro ⟨act, hOut⟩
    refine ⟨⟨act, hOut⟩, ?_⟩
    rintro ⟨_, hFalse⟩
    exact hFalse

/-- Sharp degeneracy boundary: scoped fiduciary delegation and Hobbesian unrestricted
authorization agree on subject remedy for every act if and only if the scope is universal. -/
theorem hobbesian_and_fiduciary_agree_on_remedy_iff_universal_scope {Act : Type*}
    (Scope : Act → Prop) :
    (∀ act : Act,
      (scopedFiduciaryDelegation Scope).SubjectHasRemedy act ↔
      (hobbesianDelegation Act).SubjectHasRemedy act) ↔
      (∀ act : Act, Scope act) := by
  constructor
  · intro hEq act
    by_contra hOut
    exact (hEq act).mp hOut
  · intro hAll act
    exact ⟨fun hOut => hOut (hAll act), fun hFalse => False.elim hFalse⟩

/-- Concrete two-act witness contrasting an in-scope civic coordination act against an
ultra vires act outside the fiduciary grant. -/
inductive CivicAct : Type
  | enforceSafetyStandard
  | expropriateWithoutLaw
  deriving DecidableEq

/-- Fiduciary task scope admitting lawful safety enforcement and excluding lawless
expropriation. -/
def civicFiduciaryScope : CivicAct → Prop
  | .enforceSafetyStandard => True
  | .expropriateWithoutLaw => False

/-- Concrete separation witness on `CivicAct`: inside-scope coordination binds in both
models, while outside-scope expropriation preserves remedy only in fiduciary delegation. -/
theorem civicAct_fiduciary_vs_hobbesian_separation :
    (hobbesianDelegation CivicAct).Binding .enforceSafetyStandard ∧
    (scopedFiduciaryDelegation civicFiduciaryScope).Binding .enforceSafetyStandard ∧
    (scopedFiduciaryDelegation civicFiduciaryScope).SubjectHasRemedy .expropriateWithoutLaw ∧
    ¬ (hobbesianDelegation CivicAct).SubjectHasRemedy .expropriateWithoutLaw :=
  ⟨trivial, trivial, fun h => h, fun h => h⟩

end FiduciaryDelegation

/-! ## Part II, Section 5: Orthogonal Four-Allegation Adjudication and Non-Retroactivity -/

section OrthogonalAllegationsAndNonRetroactivity

/-- Administrative adjudication dossier tracking four strictly orthogonal Boolean
allegation channels together with a municipal layout defect indicator. -/
structure AdjudicationDossier where
  emergencyHazard : Bool
  boundaryViolation : Bool
  undisclosedConflict : Bool
  bribery : Bool
  municipalLayoutDefect : Bool
  deriving DecidableEq

/-- Index type for the four orthogonal allegation channels. -/
inductive AllegationChannel : Type
  | emergencyHazard
  | boundaryViolation
  | undisclosedConflict
  | bribery
  deriving DecidableEq

/-- Readout of a single allegation channel from a dossier. -/
def channelValue (d : AdjudicationDossier) : AllegationChannel → Bool
  | .emergencyHazard => d.emergencyHazard
  | .boundaryViolation => d.boundaryViolation
  | .undisclosedConflict => d.undisclosedConflict
  | .bribery => d.bribery

/-- Four-tuple projection of all allegation channels from a dossier. -/
def allegationVector (d : AdjudicationDossier) : Bool × Bool × Bool × Bool :=
  (d.emergencyHazard, d.boundaryViolation, d.undisclosedConflict, d.bribery)

/-- Construct a dossier realizing an arbitrary channel assignment `v` and defect flag `m`. -/
def dossierOfChannels (v : AllegationChannel → Bool) (m : Bool) : AdjudicationDossier where
  emergencyHazard := v .emergencyHazard
  boundaryViolation := v .boundaryViolation
  undisclosedConflict := v .undisclosedConflict
  bribery := v .bribery
  municipalLayoutDefect := m

/-- `dossierOfChannels` reproduces every assigned channel value exactly. -/
theorem channelValue_dossierOfChannels (v : AllegationChannel → Bool) (m : Bool)
    (k : AllegationChannel) :
    channelValue (dossierOfChannels v m) k = v k := by
  cases k <;> rfl

/-- The four-channel Boolean state space has exact cardinality `16`. -/
theorem allegationVector_card_sixteen :
    Fintype.card (Bool × Bool × Bool × Bool) = 16 := by
  simp only [Fintype.card_prod, Fintype.card_bool]

/-- Every 4-channel Boolean profile is realizable for both values of `municipalLayoutDefect`. -/
theorem all_sixteen_allegation_vectors_realizable
    (v : Bool × Bool × Bool × Bool) (m : Bool) :
    ∃ d : AdjudicationDossier, allegationVector d = v ∧ d.municipalLayoutDefect = m := by
  rcases v with ⟨e, b, c, r⟩
  exact ⟨⟨e, b, c, r, m⟩, rfl, rfl⟩

/-- Confirming or refuting any single allegation channel imposes zero truth-value constraint
on any distinct allegation channel. -/
theorem confirming_one_channel_leaves_other_channels_unconstrained
    (k₁ k₂ : AllegationChannel) (hne : k₁ ≠ k₂) (b₁ b₂ : Bool) :
    ∃ d : AdjudicationDossier, channelValue d k₁ = b₁ ∧ channelValue d k₂ = b₂ := by
  refine ⟨dossierOfChannels (fun k => if k = k₁ then b₁ else b₂) false, ?_, ?_⟩
  · rw [channelValue_dossierOfChannels]
    simp
  · rw [channelValue_dossierOfChannels]
    simp [hne.symm]

/-- A dossier has a mixed allegation profile when at least one channel holds and at least
one channel fails. -/
def IsMixedProfile (d : AdjudicationDossier) : Prop :=
  (∃ k_pos : AllegationChannel, channelValue d k_pos = true) ∧
  (∃ k_neg : AllegationChannel, channelValue d k_neg = false)

/-- Collapsing the four channels into any single scalar guilt flag `scalarGuilt` produces
either a false positive (claiming guilt on a false channel) or a false negative (clearing
a true channel) on every mixed profile. -/
theorem scalar_guilt_flag_errs_on_every_mixed_profile
    (scalarGuilt : AdjudicationDossier → Bool)
    (d : AdjudicationDossier) (hMixed : IsMixedProfile d) :
    (∃ k_neg : AllegationChannel, scalarGuilt d = true ∧ channelValue d k_neg = false) ∨
    (∃ k_pos : AllegationChannel, scalarGuilt d = false ∧ channelValue d k_pos = true) := by
  rcases hMixed with ⟨⟨k_pos, hPos⟩, ⟨k_neg, hNeg⟩⟩
  cases scalarGuilt d with
  | false => exact Or.inr ⟨k_pos, rfl, hPos⟩
  | true => exact Or.inl ⟨k_neg, rfl, hNeg⟩

/-- Information-theoretic impossibility: no single-bit scalar guilt flag paired with any
decoder can reconstruct the four orthogonal allegation channels across all dossiers. -/
theorem no_scalar_guilt_flag_recovers_four_channels
    (scalarGuilt : AdjudicationDossier → Bool)
    (decode : Bool → AllegationChannel → Bool) :
    ¬ (∀ d : AdjudicationDossier, ∀ k : AllegationChannel,
        decode (scalarGuilt d) k = channelValue d k) := by
  intro hRec
  let d₀ : AdjudicationDossier := ⟨false, false, false, false, false⟩
  let d₁ : AdjudicationDossier := ⟨true, false, false, false, false⟩
  let d₂ : AdjudicationDossier := ⟨false, false, false, true, false⟩
  have hColl : scalarGuilt d₀ = scalarGuilt d₁ ∨
      scalarGuilt d₀ = scalarGuilt d₂ ∨
      scalarGuilt d₁ = scalarGuilt d₂ := by
    cases scalarGuilt d₀ <;> cases scalarGuilt d₁ <;> cases scalarGuilt d₂ <;> decide
  rcases hColl with h01 | h02 | h12
  · exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := scalarGuilt) (target := fun d => channelValue d .emergencyHazard)
      h01 (fun h => Bool.noConfusion h)
      ⟨fun b => decode b .emergencyHazard, fun d => hRec d .emergencyHazard⟩
  · exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := scalarGuilt) (target := fun d => channelValue d .bribery)
      h02 (fun h => Bool.noConfusion h)
      ⟨fun b => decode b .bribery, fun d => hRec d .bribery⟩
  · exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := scalarGuilt) (target := fun d => channelValue d .emergencyHazard)
      h12 (fun h => Bool.noConfusion h)
      ⟨fun b => decode b .emergencyHazard, fun d => hRec d .emergencyHazard⟩

/-- Dated conduct record for non-retroactive boundary adjudication. -/
structure DatedConductRecord where
  actionTime : ℕ
  noticeTime : ℕ
  lawfulAtAction : Bool
  municipalLayoutDefect : Bool
  violatesCorrectedBoundary : Bool
  deriving DecidableEq

/-- Under non-retroactive adjudication, a conduct act is a culpable boundary violation iff
it conflicts with the corrected boundary and is not shielded by prior lawfulness under an
uncorrected municipal layout defect before public corrective notice (`actionTime < noticeTime`). -/
def CulpableBoundaryViolation (r : DatedConductRecord) : Prop :=
  r.violatesCorrectedBoundary = true ∧
  (r.lawfulAtAction = false ∨
    r.municipalLayoutDefect = false ∨
    r.noticeTime ≤ r.actionTime)

/-- Consistency predicate binding an adjudication dossier's `boundaryViolation` finding and
`municipalLayoutDefect` record to non-retroactive adjudication on `r`. -/
def NonRetroactiveBoundaryAdjudication
    (r : DatedConductRecord) (d : AdjudicationDossier) : Prop :=
  d.municipalLayoutDefect = r.municipalLayoutDefect ∧
  (d.boundaryViolation = true → CulpableBoundaryViolation r)

/-- Non-retroactivity core lemma: conduct lawful at `actionTime` under
`municipalLayoutDefect = true` prior to public corrective notice (`actionTime < noticeTime`)
cannot be retroactively adjudicated as a culpable boundary violation. -/
theorem pre_notice_lawful_layout_defect_not_culpable (r : DatedConductRecord)
    (hLawful : r.lawfulAtAction = true)
    (hDefect : r.municipalLayoutDefect = true)
    (hPreNotice : r.actionTime < r.noticeTime) :
    ¬ CulpableBoundaryViolation r := by
  rintro ⟨_, hUnlawful | hNoDefect | hPostNotice⟩
  · rw [hLawful] at hUnlawful
    cases hUnlawful
  · rw [hDefect] at hNoDefect
    cases hNoDefect
  · omega

/-- Any dossier satisfying `NonRetroactiveBoundaryAdjudication` on a pre-notice lawful act
under a municipal layout defect must set `d.boundaryViolation = false`. -/
theorem pre_notice_adjudication_forces_boundaryViolation_false
    (r : DatedConductRecord) (d : AdjudicationDossier)
    (hRule : NonRetroactiveBoundaryAdjudication r d)
    (hLawful : r.lawfulAtAction = true)
    (hDefect : r.municipalLayoutDefect = true)
    (hPreNotice : r.actionTime < r.noticeTime) :
    d.boundaryViolation = false := by
  cases hb : d.boundaryViolation with
  | false => rfl
  | true =>
    exact False.elim
      (pre_notice_lawful_layout_defect_not_culpable r hLawful hDefect hPreNotice (hRule.2 hb))

/-- Prospective boundary enforcement remains effective at or after public corrective notice:
violation at `noticeTime ≤ actionTime` is prospectively culpable. -/
theorem post_notice_violation_prospectively_culpable (r : DatedConductRecord)
    (hViol : r.violatesCorrectedBoundary = true)
    (hPost : r.noticeTime ≤ r.actionTime) :
    CulpableBoundaryViolation r :=
  ⟨hViol, Or.inr (Or.inr hPost)⟩

/-- Channel separation under non-retroactivity: even when pre-notice lawfulness under a
municipal layout defect forces `boundaryViolation = false`, every combination `(e, c, b)`
of the remaining three channels (including urgent `emergencyHazard = true`) remains
realizable by a non-retroactively valid dossier. -/
theorem pre_notice_other_channels_remain_independent
    (r : DatedConductRecord) (hDefect : r.municipalLayoutDefect = true)
    (e c b : Bool) :
    ∃ d : AdjudicationDossier,
      NonRetroactiveBoundaryAdjudication r d ∧
      d.emergencyHazard = e ∧
      d.boundaryViolation = false ∧
      d.undisclosedConflict = c ∧
      d.bribery = b ∧
      d.municipalLayoutDefect = true :=
  ⟨⟨e, false, c, b, true⟩, ⟨hDefect.symm, fun h => by cases h⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **Orthogonal Four-Allegation Evidentiary Separation and Non-Retroactivity Theorem**:
1. The four allegation channels span all `16` independent Boolean profiles (for either
   `municipalLayoutDefect` flag).
2. Confirming any one channel leaves every distinct channel unconstrained.
3. Any scalar guilt flag errs on every mixed profile and cannot recover the four channels.
4. Pre-notice conduct lawful under `municipalLayoutDefect = true` cannot be retroactively
   converted into a culpable `boundaryViolation`, forcing `d.boundaryViolation = false`
   under non-retroactive adjudication, while post-notice violations remain prospectively
   culpable and the other three channels remain independently adjudicable. -/
theorem four_allegation_channels_mutually_independent_and_non_retroactive :
    (Fintype.card (Bool × Bool × Bool × Bool) = 16 ∧
      ∀ (v : Bool × Bool × Bool × Bool) (m : Bool),
        ∃ d : AdjudicationDossier, allegationVector d = v ∧ d.municipalLayoutDefect = m) ∧
    (∀ (k₁ k₂ : AllegationChannel), k₁ ≠ k₂ → ∀ b₁ b₂ : Bool,
      ∃ d : AdjudicationDossier, channelValue d k₁ = b₁ ∧ channelValue d k₂ = b₂) ∧
    ((∀ (scalarGuilt : AdjudicationDossier → Bool) (d : AdjudicationDossier),
        IsMixedProfile d →
        (∃ k_neg : AllegationChannel, scalarGuilt d = true ∧ channelValue d k_neg = false) ∨
        (∃ k_pos : AllegationChannel, scalarGuilt d = false ∧ channelValue d k_pos = true)) ∧
     (∀ (scalarGuilt : AdjudicationDossier → Bool)
        (decode : Bool → AllegationChannel → Bool),
        ¬ ∀ d k, decode (scalarGuilt d) k = channelValue d k)) ∧
    ((∀ (r : DatedConductRecord),
        r.lawfulAtAction = true →
        r.municipalLayoutDefect = true →
        r.actionTime < r.noticeTime →
        ¬ CulpableBoundaryViolation r) ∧
     (∀ (r : DatedConductRecord) (d : AdjudicationDossier),
        NonRetroactiveBoundaryAdjudication r d →
        r.lawfulAtAction = true →
        r.municipalLayoutDefect = true →
        r.actionTime < r.noticeTime →
        d.boundaryViolation = false) ∧
     (∀ (r : DatedConductRecord),
        r.violatesCorrectedBoundary = true →
        r.noticeTime ≤ r.actionTime →
        CulpableBoundaryViolation r) ∧
     (∀ (r : DatedConductRecord),
        r.municipalLayoutDefect = true →
        ∀ e c b : Bool,
          ∃ d : AdjudicationDossier,
            NonRetroactiveBoundaryAdjudication r d ∧
            d.emergencyHazard = e ∧
            d.boundaryViolation = false ∧
            d.undisclosedConflict = c ∧
            d.bribery = b ∧
            d.municipalLayoutDefect = true)) :=
  ⟨⟨allegationVector_card_sixteen, all_sixteen_allegation_vectors_realizable⟩,
   confirming_one_channel_leaves_other_channels_unconstrained,
   ⟨scalar_guilt_flag_errs_on_every_mixed_profile, no_scalar_guilt_flag_recovers_four_channels⟩,
   ⟨pre_notice_lawful_layout_defect_not_culpable,
    pre_notice_adjudication_forces_boundaryViolation_false,
    post_notice_violation_prospectively_culpable,
    pre_notice_other_channels_remain_independent⟩⟩

end OrthogonalAllegationsAndNonRetroactivity

/-! ## Part II, Section 6: Aquinas *Determinatio* Pareto Coordination Bindingness -/

section DeterminatioCoordination

/-- Candidate public coordination rules in a symmetric road-convention game:
`driveLeft` and `driveRight` are mutually symmetric justice-admissible conventions, whereas
`predatoryRightOfWay` lies outside natural-law justice admissibility. -/
inductive CoordinationRule : Type
  | driveLeft
  | driveRight
  | predatoryRightOfWay
  deriving DecidableEq

/-- Natural-law / justice admissibility gate over candidate coordination rules. -/
def JusticeAdmissible : CoordinationRule → Prop
  | .driveLeft => True
  | .driveRight => True
  | .predatoryRightOfWay => False

/-- Symmetric two-party coordination payoff: matching on either justice-admissible
convention yields payoff `1` each; mismatching or adopting the inadmissible predatory rule
yields collision/harm payoff `0`. -/
def coordPayoff : CoordinationRule → CoordinationRule → ℕ
  | .driveLeft, .driveLeft => 1
  | .driveRight, .driveRight => 1
  | _, _ => 0

/-- Joint safety (sum of both parties' coordination payoffs). -/
def jointSafety (a b : CoordinationRule) : ℕ :=
  coordPayoff a b + coordPayoff b a

/-- Strict symmetric Nash equilibrium condition: any unilateral deviation strictly lowers
the deviating party's payoff. -/
def IsStrictSymmetricNash (r : CoordinationRule) : Prop :=
  ∀ dev : CoordinationRule, dev ≠ r → coordPayoff dev r < coordPayoff r r

/-- Pareto optimality of an action profile `(a, b)`: no alternative profile weakly improves
both parties while strictly improving at least one. -/
def IsParetoOptimal (a b : CoordinationRule) : Prop :=
  ¬ ∃ a' b' : CoordinationRule,
    coordPayoff a b ≤ coordPayoff a' b' ∧
    coordPayoff b a ≤ coordPayoff b' a' ∧
    (coordPayoff a b < coordPayoff a' b' ∨ coordPayoff b a < coordPayoff b' a')

/-- Aquinas *determinatio* validity over any rule space `R`, justice-admissibility predicate
`Admissible`, and coordination payoff `payoff`: a public specification `dStar` is a valid
*determinatio* when it satisfies the justice gate `Admissible dStar` and forms a strict
symmetric coordination equilibrium. -/
def ValidDeterminatio {R : Type*} (Admissible : R → Prop)
    (payoff : R → R → ℕ) (dStar : R) : Prop :=
  Admissible dStar ∧
  ∀ dev : R, dev ≠ dStar → payoff dev dStar < payoff dStar dStar

/-- Symmetry of `coordPayoff`. -/
theorem coordPayoff_symm (a b : CoordinationRule) :
    coordPayoff a b = coordPayoff b a := by
  cases a <;> cases b <;> rfl

/-- Uniform upper bound `coordPayoff a b ≤ 1`. -/
theorem coordPayoff_le_one (a b : CoordinationRule) :
    coordPayoff a b ≤ 1 := by
  cases a <;> cases b <;> decide

/-- `driveLeft` is a strict symmetric Nash equilibrium. -/
theorem driveLeft_strictSymmetricNash : IsStrictSymmetricNash .driveLeft := by
  intro dev hne
  cases dev with
  | driveLeft => exact absurd rfl hne
  | driveRight => decide
  | predatoryRightOfWay => decide

/-- `driveRight` is a strict symmetric Nash equilibrium. -/
theorem driveRight_strictSymmetricNash : IsStrictSymmetricNash .driveRight := by
  intro dev hne
  cases dev with
  | driveLeft => decide
  | driveRight => exact absurd rfl hne
  | predatoryRightOfWay => decide

/-- `(.driveLeft, .driveLeft)` is Pareto-optimal. -/
theorem driveLeft_paretoOptimal : IsParetoOptimal .driveLeft .driveLeft := by
  rintro ⟨a', b', _, _, hlt | hlt⟩
  · have hle := coordPayoff_le_one a' b'
    change 1 < coordPayoff a' b' at hlt
    omega
  · have hle := coordPayoff_le_one b' a'
    change 1 < coordPayoff b' a' at hlt
    omega

/-- `(.driveRight, .driveRight)` is Pareto-optimal. -/
theorem driveRight_paretoOptimal : IsParetoOptimal .driveRight .driveRight := by
  rintro ⟨a', b', _, _, hlt | hlt⟩
  · have hle := coordPayoff_le_one a' b'
    change 1 < coordPayoff a' b' at hlt
    omega
  · have hle := coordPayoff_le_one b' a'
    change 1 < coordPayoff b' a' at hlt
    omega

/-- General justice-gate boundary: any command outside `Admissible` fails `ValidDeterminatio`
unconditionally, regardless of the coordination payoff structure. -/
theorem inadmissible_command_fails_determinatio_validity {R : Type*}
    (Admissible : R → Prop) (payoff : R → R → ℕ) (u : R)
    (hInadm : ¬ Admissible u) :
    ¬ ValidDeterminatio Admissible payoff u :=
  fun hVal => hInadm hVal.1

/-- General bindingness of a valid symmetric *determinatio*: any unilateral deviation
strictly reduces own payoff, counterparty mutual-reliance payoff, and joint safety. -/
theorem validDeterminatio_penalizes_unilateral_deviation {R : Type*}
    (Admissible : R → Prop) (payoff : R → R → ℕ)
    (hSymm : ∀ a b : R, payoff a b = payoff b a)
    {dStar : R} (hDet : ValidDeterminatio Admissible payoff dStar)
    {dev : R} (hne : dev ≠ dStar) :
    payoff dev dStar < payoff dStar dStar ∧
    payoff dStar dev < payoff dStar dStar ∧
    payoff dev dStar + payoff dStar dev < payoff dStar dStar + payoff dStar dStar := by
  have hOwn : payoff dev dStar < payoff dStar dStar := hDet.2 dev hne
  have hOther : payoff dStar dev < payoff dStar dStar := by
    rw [hSymm dStar dev]
    exact hOwn
  exact ⟨hOwn, hOther, by omega⟩

/-- Every justice-admissible rule in `CoordinationRule` yields a valid *determinatio*. -/
theorem justiceAdmissible_implies_validDeterminatio (dStar : CoordinationRule)
    (hAdm : JusticeAdmissible dStar) :
    ValidDeterminatio JusticeAdmissible coordPayoff dStar := by
  cases dStar with
  | driveLeft => exact ⟨trivial, driveLeft_strictSymmetricNash⟩
  | driveRight => exact ⟨trivial, driveRight_strictSymmetricNash⟩
  | predatoryRightOfWay => exact False.elim hAdm

/-- **Aquinas *Determinatio* Pareto Coordination Bindingness Theorem**:
1. **Underdetermination by justice admissibility alone**: at least two distinct
   justice-admissible conventions (`driveLeft ≠ driveRight`) are simultaneously strict
   symmetric Nash equilibria and Pareto optima with equal equilibrium payoff.
2. **Binding coordination obligation from public specification**: once public authority
   specifies any `dStar` satisfying `JusticeAdmissible dStar`, `ValidDeterminatio` holds and
   every unilateral deviation strictly reduces own payoff, counterparty mutual reliance, and
   joint safety.
3. **Justice-gate boundary**: any specification outside `JusticeAdmissible` (witnessed
   explicitly by `predatoryRightOfWay`) fails the justice gate and loses *determinatio*
   validity. -/
theorem determinatio_selects_pareto_coordination_and_binds_expectations :
    (∃ d₁ d₂ : CoordinationRule,
      d₁ ≠ d₂ ∧
      JusticeAdmissible d₁ ∧
      JusticeAdmissible d₂ ∧
      IsStrictSymmetricNash d₁ ∧
      IsStrictSymmetricNash d₂ ∧
      IsParetoOptimal d₁ d₁ ∧
      IsParetoOptimal d₂ d₂ ∧
      coordPayoff d₁ d₁ = coordPayoff d₂ d₂) ∧
    (∀ dStar : CoordinationRule, JusticeAdmissible dStar →
      ValidDeterminatio JusticeAdmissible coordPayoff dStar ∧
      ∀ dev : CoordinationRule, dev ≠ dStar →
        coordPayoff dev dStar < coordPayoff dStar dStar ∧
        coordPayoff dStar dev < coordPayoff dStar dStar ∧
        jointSafety dev dStar < jointSafety dStar dStar) ∧
    ((∀ u : CoordinationRule, ¬ JusticeAdmissible u →
        ¬ ValidDeterminatio JusticeAdmissible coordPayoff u) ∧
      ¬ JusticeAdmissible .predatoryRightOfWay ∧
      ¬ ValidDeterminatio JusticeAdmissible coordPayoff .predatoryRightOfWay) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨.driveLeft, .driveRight, by decide, trivial, trivial,
      driveLeft_strictSymmetricNash, driveRight_strictSymmetricNash,
      driveLeft_paretoOptimal, driveRight_paretoOptimal, rfl⟩
  · intro dStar hAdm
    have hDet := justiceAdmissible_implies_validDeterminatio dStar hAdm
    refine ⟨hDet, fun dev hne => ?_⟩
    exact validDeterminatio_penalizes_unilateral_deviation
      JusticeAdmissible coordPayoff coordPayoff_symm hDet hne
  · exact ⟨fun u hInadm =>
      inadmissible_command_fails_determinatio_validity JusticeAdmissible coordPayoff u hInadm,
      fun h => h,
      inadmissible_command_fails_determinatio_validity JusticeAdmissible coordPayoff
        .predatoryRightOfWay (fun h => h)⟩

end DeterminatioCoordination

/-! ## Unified Synthesis -/

section UnifiedSynthesis

/-- Capstone synthesis uniting all six structural governance and relational-verification
boundaries proved in this module. -/
theorem mosaic_homomorphism_and_fiduciary_delegation_boundaries_synthesis :
    (SameVertexMultiset kingMosaic foxMosaic ∧ ¬ GraphIsomorphic kingMosaic foxMosaic) ∧
    (legitimateWitnessBoundary.surfaceExcluded = tyrannicalCapture.surfaceExcluded ∧
      IsAuthorizedBoundary legitimateWitnessBoundary ∧
      ¬ IsAuthorizedBoundary tyrannicalCapture) ∧
    (CommunityStanding (analogyF fullNetwork) ∧
      IsSourceOptimal (pruneSource fullNetwork) ∧
      ¬ CommunityStanding (transportedPrune (analogyF fullNetwork))) ∧
    ((hobbesianDelegation CivicAct).Binding .enforceSafetyStandard ∧
      (scopedFiduciaryDelegation civicFiduciaryScope).Binding .enforceSafetyStandard ∧
      (scopedFiduciaryDelegation civicFiduciaryScope).SubjectHasRemedy .expropriateWithoutLaw ∧
      ¬ (hobbesianDelegation CivicAct).SubjectHasRemedy .expropriateWithoutLaw) ∧
    (Fintype.card (Bool × Bool × Bool × Bool) = 16 ∧
      ∀ (r : DatedConductRecord),
        r.lawfulAtAction = true →
        r.municipalLayoutDefect = true →
        r.actionTime < r.noticeTime →
        ¬ CulpableBoundaryViolation r) ∧
    ((∃ d₁ d₂ : CoordinationRule,
        d₁ ≠ d₂ ∧ JusticeAdmissible d₁ ∧ JusticeAdmissible d₂ ∧
        IsParetoOptimal d₁ d₁ ∧ IsParetoOptimal d₂ d₂) ∧
      ¬ ValidDeterminatio JusticeAdmissible coordPayoff .predatoryRightOfWay) := by
  have hMos := bag_of_citations_unsound_vertex_bijection_flips_graph_isomorphism.{0}
  have hSurf := surface_exclusion_underdetermines_deposit_authorization.{0}
  have hAlg := four_allegation_channels_mutually_independent_and_non_retroactive
  have hDet := determinatio_selects_pareto_coordination_and_binds_expectations
  obtain ⟨d₁, d₂, hne, ha1, ha2, _, _, hp1, hp2, _⟩ := hDet.1
  exact ⟨⟨hMos.1, hMos.2.2.2.2.2.1⟩,
    ⟨hSurf.1, hSurf.2.1, hSurf.2.2.1⟩,
    ⟨analogyF_fullNetwork_standing, pruneSource_fullNetwork_optimal,
      transportedPrune_violates_standing⟩,
    civicAct_fiduciary_vs_hobbesian_separation,
    ⟨hAlg.1.1, hAlg.2.2.2.1⟩,
    ⟨⟨d₁, d₂, hne, ha1, ha2, hp1, hp2⟩, hDet.2.2.2.2⟩⟩

end UnifiedSynthesis

end DDF.FrontierDiscovery.MosaicHomomorphismAndFiduciaryDelegationBoundaries
