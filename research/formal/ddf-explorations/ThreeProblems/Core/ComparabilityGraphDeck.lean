import Core.SeventeenReduction
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Forgetting orientations transports an ordinary induced deck to the
comparability graph. For a connected height-two source the only two
possible orientations of a fixed comparability graph are reversals. -/

namespace ThreeProblems.Core.ComparabilityDeck

open Finset DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {V W : Type}
abbrev adj (r : V → V → Prop) (x y : V) := r x y ∨ r y x

def graph (P : CausalSet V) : SimpleGraph V where
  Adj := adj P.before
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (P.irrefl x) (P.irrefl x)⟩

def forgetShape : Deletion.Shape → Deletion.Shape :=
  Quotient.map (fun p => ⟨p.carrier,adj p.rel⟩) (by
    rintro p q ⟨e⟩
    exact ⟨⟨e.toEquiv,or_congr e.map_rel_iff e.map_rel_iff⟩⟩)

theorem forget_induced (r : V → V → Prop) (S : Finset V) (k : ℕ) :
    (Deletion.induced r S k).map forgetShape=Deletion.induced (adj r) S k := by
  unfold Deletion.induced
  rw [Multiset.map_map]
  rfl

theorem graph_decks {k n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) : SameDeck (adj r) (adj s) k := by
  apply Deletion.sameDeck_of_induced
  rw [←forget_induced,←forget_induced,Deletion.induced_of_sameDeck deck]

/-- At most two points occur on any strict chain. -/
def TwoLevels (r : V → V → Prop) : Prop := ∀ x y z,r x y → ¬r y z

private abbrev starts (r : V → V → Prop) (x : V) : Prop := ∃ y,r x y

theorem two_levels_transfer {k n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (lo : 3 ≤ k) (fit : k ≤ n) (height : TwoLevels r) : TwoLevels s := by
  classical
  intro x y z xy yz
  let T : Finset (Fin n) := {x,y,z}
  have cap : T.card ≤ k := by
    have h := card_insert_le x ({y,z} : Finset (Fin n))
    have g := card_insert_le y ({z} : Finset (Fin n))
    simp only [card_singleton] at g
    dsimp [T]
    omega
  obtain ⟨e,he⟩ := local_transfer (sameDeck_symm deck) fit T cap
  let a : T := ⟨x,by simp [T]⟩
  let b : T := ⟨y,by simp [T]⟩
  let c : T := ⟨z,by simp [T]⟩
  exact height (e a) (e b) (e c) ((he a b).mpr xy) ((he b c).mpr yz)

private theorem follows {r : V → V → Prop} (h : TwoLevels r) {x y} :
    r x y ↔ adj r x y ∧ starts r x := by
  constructor
  · exact fun e => ⟨.inl e,⟨y,e⟩⟩
  · rintro ⟨e,⟨z,out⟩⟩
    exact e.resolve_right (fun back => h y x z back out)

private theorem direction {r : V → V → Prop} {s : W → W → Prop}
    (hr : TwoLevels r) (hs : TwoLevels s) (conn : Connected r) (e : adj r ≃r adj s) :
    (∀ x, starts r x ↔ starts s (e x)) ∨ (∀ x, ¬(starts r x ↔ starts s (e x))) := by
  let same := fun x => (starts r x ↔ starts s (e x))
  have step (x y) (h : r x y) : same x ↔ same y := by
    have yes : starts r x := ⟨y,h⟩
    have no : ¬starts r y := fun ⟨z,g⟩ => hr x y z h g
    rcases e.map_rel_iff.mpr (show adj r x y from .inl h) with good|rev
    · have si : starts s (e x) := ⟨e y,good⟩
      have sj : ¬starts s (e y) := fun ⟨z,h⟩ => hs _ _ _ good h
      simp [same,yes,no,si,sj]
    · have sj : starts s (e y) := ⟨e x,rev⟩
      have si : ¬starts s (e x) := fun ⟨z,h⟩ => hs _ _ _ rev h
      simp [same,yes,no,si,sj]
  obtain ⟨u⟩ := conn.1
  by_cases a : same u
  · exact .inl (fun x => (walk_keeps same step (conn.2 u x)).mp a)
  · exact .inr (fun x h => a ((walk_keeps same step (conn.2 u x)).mpr h))

/-- The underlying bijection is retained, including in the reversed case. -/
theorem orient {r : V → V → Prop} {s : W → W → Prop}
    (hr : TwoLevels r) (hs : TwoLevels s) (conn : Connected r) (e : adj r ≃r adj s) :
    (∀ x y,s (e x) (e y) ↔ r x y) ∨ (∀ x y,s (e y) (e x) ↔ r x y) := by
  rcases direction hr hs conn e with keep|swap
  · left
    intro x y
    rw [follows hs,follows hr]
    exact and_congr e.map_rel_iff (keep x).symm
  · right
    intro x y
    constructor
    · intro yx
      have edge := e.map_rel_iff.mp (show adj s (e x) (e y) from .inr yx)
      apply edge.resolve_right
      intro back
      exact swap y (iff_of_true ⟨x,back⟩ ⟨e x,yx⟩)
    · intro xy
      have edge := e.map_rel_iff.mpr (show adj r x y from .inl xy)
      apply edge.resolve_left
      intro bad
      exact swap x (iff_of_true ⟨y,xy⟩ ⟨e y,bad⟩)

theorem iso_or_dual {r : V → V → Prop} {s : W → W → Prop}
    (hr : TwoLevels r) (hs : TwoLevels s) (conn : Connected r) (e : adj r ≃r adj s) :
    IsoOrDual r s := by
  rcases orient hr hs conn e with keep|swap
  · exact .inl ⟨⟨e.toEquiv,fun {x y} => keep x y⟩⟩
  · exact .inr ⟨⟨e.toEquiv,fun {x y} => swap x y⟩⟩

/-- An undirected automorphism taking the start of an edge to its end
therefore proves directed self-duality, relevant to the chiral branch. -/
theorem selfdual_of_edge_swap {r : V → V → Prop} (hr : TwoLevels r) (conn : Connected r)
    (e : adj r ≃r adj r) {x y : V} (edge : r x y) (cross : e x=y) :
    Nonempty (r ≃r flipRel r) := by
  rcases orient hr hr conn e with keep|swap
  · have more := (keep x y).mpr edge
    rw [cross] at more
    exact (hr _ _ _ edge more).elim
  · exact ⟨⟨e.toEquiv,fun {i j} => swap i j⟩⟩

/-- This is the undirected input needed by an external reconstruction
theorem. Both graphs use the ordinary multiset of isomorphism classes
of induced subgraphs. -/
def DeterminedAt [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card V=Fintype.card W →
    Deletion.induced G.Adj univ k=Deletion.induced H.Adj univ k → Nonempty (G ≃g H)

theorem transfer {n k : ℕ} (P Q : CausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 3 ≤ k) (fit : k ≤ n)
    (deck : SameDeck P.before Q.before k) (hr : TwoLevels P.before) (conn : Connected P.before)
    (known : DeterminedAt (graph P) k) : IsoOrDual P.before Q.before := by
  have raw := graph_decks deck
  have ds := Deletion.induced_of_sameDeck raw
  obtain ⟨e⟩ := known (Fin n) (graph Q) rfl ds
  exact iso_or_dual hr (two_levels_transfer deck lo fit hr) conn e

theorem bounded {n m k : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (lo : 3 ≤ k) (fit : k ≤ m) (deck : SameDeck A.before B.before k)
    (height : TwoLevels (inner A)) (connected : Connected (inner A))
    (known : DeterminedAt (graph (onInterior A)) k) : IsoOrDual A.before B.before := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,decks⟩ := Deletion.remove_bounds A B size
    (fun j hj => sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  have ht : TwoLevels P.before := by
    intro x y z xy yz
    obtain ⟨u,rfl⟩ := f.surjective x
    obtain ⟨v,rfl⟩ := f.surjective y
    obtain ⟨w,rfl⟩ := f.surjective z
    exact height _ _ _ (f.map_rel_iff.mp xy) (f.map_rel_iff.mp yz)
  let h : adj (inner A) ≃r adj P.before := ⟨f.toEquiv,or_congr f.map_rel_iff f.map_rel_iff⟩
  have kg : DeterminedAt (graph P) k := by
    intro W fw G eq same
    obtain ⟨w⟩ := known W G ((Fintype.card_congr f.toEquiv).trans eq) ((Deletion.induced_iso h k).trans same)
    exact ⟨h.symm.trans w⟩
  rcases Deletion.isoOrDual_addBounds_iff.mpr (transfer P Q lo fit (decks _ le_rfl) ht (connected_iso f connected) kg) with d|d
  · exact .inl ⟨a.trans (d.some.trans b.symm)⟩
  · exact .inr ⟨a.trans (d.some.trans (relIsoFlip b.symm))⟩

#print axioms graph_decks
#print axioms selfdual_of_edge_swap
#print axioms bounded

end
end ThreeProblems.Core.ComparabilityDeck
