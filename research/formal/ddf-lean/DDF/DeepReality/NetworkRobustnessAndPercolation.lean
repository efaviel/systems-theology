import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Tauto

/-!
# Directed reporting paths under vertex capture

A reporter and an independent authority are protected endpoints. Capturing a
gatekeeper removes every edge incident to that vertex. A route records its
intermediate vertices in order, so its exposure can be read off the route.

The counting argument charges each blocked member of a path packing to a
different captured vertex. Two networks on the same offices show how the
placement of a supervisor changes the minimum cut.
-/

namespace DDF.DeepReality.NetworkRobustnessAndPercolation

open DDF.Reality.InstitutionsPowerAndAccountability (ReviewRoutes)

variable {V : Type*}

/-- A finite directed graph with a designated reporting pair. -/
structure Network (V : Type*) [Fintype V] where
  edge : V → V → Prop
  reporter : V
  authority : V
  distinct : reporter ≠ authority

/-- Follow the indicated edges in order, ending with an edge to the target. -/
def Follows (E : V → V → Prop) (s t : V) : List V → Prop
  | [] => E s t
  | v :: vs => E s v ∧ Follows E v t vs

theorem Follows.reachable {E : V → V → Prop} {s t : V} {vs : List V}
    (h : Follows E s t vs) : Relation.TransGen E s t := by
  induction vs generalizing s with
  | nil => exact .single h
  | cons v vs ih => exact (ih h.2).head h.1

namespace Network

variable [Fintype V] (G : Network V)

/-- Simplicity applies to the whole vertex sequence, including both endpoints. -/
structure Path where
  via : List V
  follows : Follows G.edge G.reporter G.authority via
  simple : (G.reporter :: (via ++ [G.authority])).Nodup

theorem Path.reachable (p : G.Path) : Relation.TransGen G.edge G.reporter G.authority :=
  p.follows.reachable

variable [DecidableEq V]

/-- Exactly the vertices where this path is exposed to internal capture. -/
def Path.gates {G : Network V} (p : G.Path) : Finset V := p.via.toFinset

def Permitted (C : Finset V) : Prop := G.reporter ∉ C ∧ G.authority ∉ C

theorem Path.permitted_gates (p : G.Path) : G.Permitted p.gates := by
  have h := List.nodup_cons.mp p.simple
  have hd := (List.nodup_append'.mp h.2).2.2
  constructor
  · simpa [Path.gates] using fun hm : G.reporter ∈ p.via =>
      h.1 (List.mem_append_left _ hm)
  · simpa [Path.gates] using fun hm : G.authority ∈ p.via =>
      List.disjoint_left.mp hd hm (by simp)

def Path.Survives {G : Network V} (p : G.Path) (C : Finset V) : Prop :=
  Disjoint p.gates C

instance {G : Network V} (p : G.Path) (C : Finset V) : Decidable (p.Survives C) :=
  inferInstanceAs (Decidable (Disjoint p.gates C))

def Communicates (C : Finset V) : Prop := ∃ p : G.Path, p.Survives C

def IsCut (C : Finset V) : Prop := G.Permitted C ∧ ¬ G.Communicates C

theorem communicates_empty_iff : G.Communicates ∅ ↔ Nonempty G.Path :=
  ⟨fun ⟨p, _⟩ => ⟨p⟩, fun ⟨p⟩ => ⟨p, disjoint_bot_right⟩⟩

/-- The graph available for delivery after all edges incident to capture are removed. -/
def afterCapture (C : Finset V) : Network V :=
  { G with edge := fun a b => G.edge a b ∧ a ∉ C ∧ b ∉ C }

omit [DecidableEq V] in
private theorem follows_afterCapture_iff (C : Finset V) (a b : V) (vs : List V) :
    Follows (G.afterCapture C).edge a b vs ↔
      Follows G.edge a b vs ∧ a ∉ C ∧ b ∉ C ∧ ∀ v ∈ vs, v ∉ C := by
  induction vs generalizing a with
  | nil => simp [Follows, afterCapture]
  | cons v vs ih =>
    simp only [Follows, ih, List.forall_mem_cons]
    change ((G.edge a v ∧ a ∉ C ∧ v ∉ C) ∧ _) ↔ _
    tauto

/-- A surviving route is precisely a path in the damaged graph for a permitted capture. -/
theorem communicates_iff_afterCapture {C : Finset V} (hc : G.Permitted C) :
    G.Communicates C ↔ Nonempty (G.afterCapture C).Path := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨⟨p.via, (G.follows_afterCapture_iff ..).2 ⟨p.follows, hc.1, hc.2, ?_⟩, p.simple⟩⟩
    exact fun _ hm => Finset.disjoint_left.mp hp (List.mem_toFinset.mpr hm)
  · rintro ⟨p⟩
    obtain ⟨edges, _, _, avoids⟩ := (G.follows_afterCapture_iff ..).1 p.follows
    refine ⟨⟨p.via, edges, p.simple⟩, Finset.disjoint_left.mpr ?_⟩
    exact fun _ hm => avoids _ (List.mem_toFinset.mp hm)

/-- Interpret every graph path as an eligible institutional review route. -/
def reviewRoutes : ReviewRoutes G.Path V where
  eligible := Set.univ
  exposure p := ↑p.gates

theorem review_available_iff (C : Finset V) :
    G.reviewRoutes.Available (C : Set V) ↔ G.Communicates C := by
  simp [ReviewRoutes.Available, reviewRoutes, Communicates, Path.Survives, Finset.disjoint_coe]

/-- A direct reporting channel is immune to every internal capture. -/
theorem direct_channel_survives (edge : G.edge G.reporter G.authority) (C : Finset V) :
    G.Communicates C := by
  let p : G.Path := ⟨[], edge, by simp [G.distinct]⟩
  exact ⟨p, by simp [Path.Survives, Path.gates, p]⟩

/-- Without a direct edge, some internal vertex is the first hop of any path. -/
theorem Path.first_gate {G : Network V} (p : G.Path) (h : ¬ G.edge G.reporter G.authority) :
    ∃ v ∈ p.gates, G.edge G.reporter v := by
  rcases p with ⟨vs, edges, simple⟩
  cases vs with
  | nil => exact (h edges).elim
  | cons v vs => exact ⟨v, by simp [Path.gates], edges.1⟩

/-- An embedding counts distinct paths even when one has an empty interior. -/
structure Packing (k : ℕ) where
  path : Fin k ↪ G.Path
  separate : Pairwise (fun i j => Disjoint (path i).gates (path j).gates)

namespace Packing

variable {G : Network V} {k : ℕ} (P : G.Packing k)

/-- Filter the supplied route indices by testing their gates against the capture. -/
def survivingIndices (C : Finset V) : Finset (Fin k) :=
  Finset.univ.filter fun i => (P.path i).Survives C

@[simp] theorem mem_survivingIndices {C : Finset V} {i : Fin k} :
    i ∈ P.survivingIndices C ↔ (P.path i).Survives C := by simp [survivingIndices]

/-- Charge a blocked path to a captured gate on it. Disjointness makes the charge injective. -/
theorem blocked_card_le {C : Finset V} (B : Finset (Fin k))
    (blocked : ∀ i ∈ B, ¬ (P.path i).Survives C) : B.card ≤ C.card := by
  have hits (i : B) : ∃ b : C, (b : V) ∈ (P.path i.val).gates := by
    obtain ⟨b, hb, hc⟩ := Finset.not_disjoint_iff.mp (blocked i i.property)
    exact ⟨⟨b, hc⟩, hb⟩
  choose gate onPath using hits
  apply Finset.card_le_card_of_injective (f := gate)
  intro i j heq
  apply Subtype.ext
  by_contra different
  exact Finset.disjoint_left.mp (P.separate different) (onPath i) (heq ▸ onPath j)

/-- Capturing a budget of vertices leaves at least the packing size minus the budget. -/
theorem surviving_card_lower_bound (C : Finset V) :
    k - C.card ≤ (P.survivingIndices C).card := by
  let B := Finset.univ \ P.survivingIndices C
  have bound : B.card ≤ C.card := P.blocked_card_le B fun i hi hs =>
    (Finset.mem_sdiff.mp hi).2 (P.mem_survivingIndices.mpr hs)
  have partition : B.card + (P.survivingIndices C).card = k := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P.survivingIndices C))
  omega

/-- Select the least surviving index by finite search, with its avoidance certificate. -/
def selectSurvivor {C : Finset V} (budget : C.card < k) :
    {i : Fin k // (P.path i).Survives C} :=
  have live : (P.survivingIndices C).Nonempty := by
    have bound := P.surviving_card_lower_bound C
    exact Finset.card_pos.mp (by omega)
  ⟨(P.survivingIndices C).min' live, P.mem_survivingIndices.mp (Finset.min'_mem _ live)⟩

/-- Weak directed vertex Menger, with a surviving member of the supplied packing. -/
theorem exists_surviving_index {C : Finset V} (budget : C.card < k) :
    ∃ i, (P.path i).Survives C :=
  ⟨(P.selectSurvivor budget).val, (P.selectSurvivor budget).property⟩

end Packing

/-- Every permitted capture smaller than the packing leaves an end-to-end path. -/
theorem disjoint_path_capture_lower_bound {k : ℕ} (P : G.Packing k) (C : Finset V)
    (hc : G.Permitted C) (budget : C.card < k) : Nonempty (G.afterCapture C).Path := by
  obtain ⟨i, hi⟩ := P.exists_surviving_index budget
  exact (G.communicates_iff_afterCapture hc).mp ⟨P.path i, hi⟩

theorem cut_card_lower_bound {k : ℕ} (P : G.Packing k) {C : Finset V} (cut : G.IsCut C) :
    k ≤ C.card := by
  by_contra! small
  obtain ⟨i, hi⟩ := P.exists_surviving_index small
  exact cut.2 ⟨P.path i, hi⟩

/-- A singleton cut has a structural characterization by the interiors of all paths. -/
theorem singleton_cut_iff (b : V) (hs : b ≠ G.reporter) (ht : b ≠ G.authority) :
    G.IsCut {b} ↔ ∀ p : G.Path, b ∈ p.gates := by
  have permitted : G.Permitted {b} := by simp [Permitted, Ne.symm hs, Ne.symm ht]
  simp [IsCut, permitted, Communicates, Path.Survives]

/-- A live channel with a mandatory internal gate has an exact one-vertex failure. -/
theorem single_point_of_failure (b : V) (live : Nonempty G.Path)
    (mandatory : ∀ p : G.Path, b ∈ p.gates) :
    G.Communicates ∅ ∧ G.IsCut {b} ∧ ({b} : Finset V).card = 1 ∧
      IsEmpty (G.afterCapture {b}).Path := by
  obtain ⟨p⟩ := live
  have hb := mandatory p
  have safe := p.permitted_gates
  have cut := (G.singleton_cut_iff b (fun e => safe.1 (e ▸ hb))
    (fun e => safe.2 (e ▸ hb))).mpr mandatory
  refine ⟨G.communicates_empty_iff.mpr ⟨p⟩, cut, Finset.card_singleton _, ⟨?_⟩⟩
  exact fun q => cut.2 ((G.communicates_iff_afterCapture cut.1).mpr ⟨q⟩)

end Network

namespace Examples

/-- Both designs use the same offices and the same independent authority. -/
inductive Office (k : ℕ)
  | reporter
  | supervisor
  | relay (i : Fin k)
  | authority
  deriving DecidableEq, Fintype

open Office
open Network

variable {k : ℕ}

def parallelEdge : Office k → Office k → Prop
  | .reporter, .relay _ => True
  | .relay _, .authority => True
  | _, _ => False

def parallel (k : ℕ) : Network (Office k) :=
  ⟨parallelEdge, reporter, authority, by simp⟩

/-- The route through a named relay is a concrete two-edge path. -/
def parallelPath (i : Fin k) : (parallel k).Path where
  via := [relay i]
  follows := ⟨trivial, trivial⟩
  simple := by simp [parallel]

def parallelPacking (k : ℕ) : (parallel k).Packing k where
  path := ⟨parallelPath, fun _ _ h => by simpa [parallelPath] using congrArg Path.via h⟩
  separate := by
    intro i j different
    change Disjoint ({relay i} : Finset (Office k)) {relay j}
    simpa using different

def relays (k : ℕ) : Finset (Office k) := Finset.univ.image relay

@[simp] theorem card_relays (k : ℕ) : (relays k).card = k := by
  rw [relays, Finset.card_image_of_injective _ (fun _ _ h => Office.relay.inj h)]
  simp

theorem permitted_relays (k : ℕ) : (parallel k).Permitted (relays k) := by
  simp [Permitted, parallel, relays]

/-- Any uncaptured relay gives an explicit survivor. Covering all relays hits every path. -/
theorem parallel_cut_iff {C : Finset (Office k)} (hc : (parallel k).Permitted C) :
    (parallel k).IsCut C ↔ relays k ⊆ C := by
  constructor
  · intro cut v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    by_contra missed
    exact cut.2 ⟨parallelPath i, by simpa [Path.Survives, Path.gates, parallelPath] using missed⟩
  · intro covers
    refine ⟨hc, ?_⟩
    rintro ⟨p, survives⟩
    obtain ⟨v, hv, edge⟩ := p.first_gate (fun h => h)
    apply Finset.disjoint_left.mp survives hv
    apply covers
    cases v with
    | relay i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    | _ => exact False.elim edge

/-- For every width, including zero, the packing and the smallest cut have equal size. -/
theorem parallel_sharp (k : ℕ) :
    (parallel k).IsCut (relays k) ∧ (relays k).card = k ∧
      ∀ C, (parallel k).IsCut C → k ≤ C.card :=
  ⟨(parallel_cut_iff (permitted_relays k)).mpr (fun _ h => h), card_relays k,
    fun _ cut => (parallel k).cut_card_lower_bound (parallelPacking k) cut⟩

def supervisedEdge : Office k → Office k → Prop
  | .reporter, .supervisor => True
  | .supervisor, .relay _ => True
  | .relay _, .authority => True
  | _, _ => False

def supervised (k : ℕ) : Network (Office k) :=
  ⟨supervisedEdge, reporter, authority, by simp⟩

/-- Every named downstream channel has a different itinerary. -/
def supervisedPaths (k : ℕ) : Fin k ↪ (supervised k).Path where
  toFun i := {
    via := [supervisor, relay i]
    follows := ⟨trivial, trivial, trivial⟩
    simple := by simp [supervised] }
  inj' := by
    intro i j h
    simpa using congrArg Path.via h

theorem supervisor_mandatory (p : (supervised k).Path) : supervisor ∈ p.gates := by
  obtain ⟨v, hv, edge⟩ := p.first_gate (fun h => h)
  cases v with
  | supervisor => exact hv
  | _ => exact False.elim edge

/-- Arbitrarily many distinct live itineraries fail together at one upstream gate. -/
theorem supervised_collapse (k : ℕ) :
    (supervised (k + 1)).Communicates ∅ ∧
    (supervised (k + 1)).IsCut {supervisor} ∧
    ({supervisor} : Finset (Office (k + 1))).card = 1 ∧
    IsEmpty ((supervised (k + 1)).afterCapture {supervisor}).Path :=
  (supervised (k + 1)).single_point_of_failure supervisor
    ⟨supervisedPaths _ 0⟩ supervisor_mandatory

/-- With a mandatory supervisor even two internally disjoint paths are impossible. -/
theorem supervised_packing_le_one {m : ℕ} (P : (supervised k).Packing m) : m ≤ 1 := by
  have cut := ((supervised k).singleton_cut_iff supervisor (by simp [supervised])
    (by simp [supervised])).mpr
    supervisor_mandatory
  simpa using (supervised k).cut_card_lower_bound P cut

end Examples

end DDF.DeepReality.NetworkRobustnessAndPercolation
