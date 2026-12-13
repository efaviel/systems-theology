import DeckLocal.ComponentsDeck
import DeckLocal.DeletionHistograms
import DeckLocal.Separation

/-! Matching a chain component larger than a card by its saturated comparability degrees. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

private def neighbors (r : A → A → Prop) [DecidableRel r] (x : A) :=
  univ.filter fun y => r x y ∨ r y x

private theorem neighbor_card (P : CausalSet A) [DecidableRel P.before] (x : A) :
    (neighbors P.before x).card=outDeg P.before x+inDeg P.before x := by
  have dis : Disjoint (Separation.future P.before x) (Separation.past P.before x) :=
    disjoint_left.mpr fun y a b => P.asymm (mem_filter.mp a).2 (mem_filter.mp b).2
  have eq : neighbors P.before x=Separation.future P.before x ∪ Separation.past P.before x := by
    ext y
    simp [neighbors,Separation.future,Separation.past]
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint dis)

omit [DecidableEq A] in
private theorem degree_limit (P : CausalSet A) [DecidableRel P.before] {S : Set A}
    (cut : matchesCut False False P.before S) (half : Sᶜ.ncard ≤ S.ncard) (x : A) :
    (neighbors P.before x).card < S.ncard := by
  classical
  let N := neighbors P.before x
  have measure (W : Set A) (member : x∈W) (sub : ∀ y∈N,y∈W) : N.card < W.ncard := by
    have smaller : N ⊂ W.toFinset := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun y hy => Set.mem_toFinset.mpr (sub y hy),fun eq => by
        have hit : x∈N := eq ▸ Set.mem_toFinset.mpr member
        exact ((mem_filter.mp hit).2.elim (P.irrefl x) (P.irrefl x))⟩
    exact (card_lt_card smaller).trans_eq (Set.ncard_eq_toFinset_card' _).symm
  by_cases hx : x∈S
  · apply measure S hx
    intro y hy
    by_contra out
    exact (mem_filter.mp hy).2.elim (cut x hx y out).1.mp (cut x hx y out).2.mp
  · apply lt_of_lt_of_le (measure Sᶜ hx ?_) half
    intro y hy inside
    exact (mem_filter.mp hy).2.elim (cut y inside x hx).2.mp (cut y inside x hx).1.mp

/-- A parallel chain component occupying at least half the host is recognized
from its chain bin and joint degrees, even when the entire chain exceeds k.
The only card-size requirement is on the arbitrary remaining vertices. -/
theorem reconstruct_large_chain {n k l : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before]
    [DecidableRel Q.before] (deck : SameDeck P.before Q.before k) (cap : k ≤ n)
    (degrees : degreeProfile P.before=degreeProfile Q.before)
    (chains : chainHistogram P.before l=chainHistogram Q.before l)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S)
    (chain : (fun i j : Fin l => i < j) ≃r restrict P.before S) (half : Sᶜ.ncard ≤ S.ncard)
    (budget : Sᶜ.ncard ≤ k) : Nonempty (P.before ≃r Q.before) := by
  classical
  let p := fun i j : Fin l => i < j
  have eq := (Deletion.chainHistogram_embeddings P l).symm.trans (chains.trans (Deletion.chainHistogram_embeddings Q l))
  have hit : Nonempty (p ↪r P.before) := ⟨chain.toRelEmbedding.trans (inclusion P.before S)⟩
  have pos : 0 < Nat.card (p ↪r P.before) := Nat.card_pos_iff.mpr ⟨hit,inferInstance⟩
  have poss : 0 < Nat.card (p ↪r Q.before) := eq ▸ pos
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp poss).1
  let T := Set.range f
  let c : p ≃r restrict Q.before T := imageIso f
  let shared := chain.symm.trans c
  have size : T.ncard=S.ncard := (Nat.card_congr shared.toEquiv).symm
  obtain ⟨m,labels⟩ := Separation.degree_alignment P.before Q.before degrees
  have lim (x) : (neighbors Q.before x).card < T.ncard := by
    obtain ⟨i,rfl⟩ := m.surjective x
    rw [neighbor_card, (labels i).1,(labels i).2,←neighbor_card,size]
    exact degree_limit P cut half i
  have total (u v : T) (ne : u≠v) : Q.before u.val v.val ∨ Q.before v.val u.val := by
    obtain ⟨i,rfl⟩ := c.surjective u
    obtain ⟨j,rfl⟩ := c.surjective v
    exact (lt_or_gt_of_ne (fun eq => ne (congrArg c eq))).imp c.map_rel_iff.mpr c.map_rel_iff.mpr
  have isolated : matchesCut False False Q.before T := by
    intro x hx y hy
    have inside : T.toFinset.erase x ⊆ neighbors Q.before x := by
      intro z hz
      obtain ⟨ne,mem⟩ := mem_erase.mp hz
      have adj := total ⟨x,hx⟩ ⟨z,Set.mem_toFinset.mp mem⟩ (fun h => ne (congrArg Subtype.val h).symm)
      exact mem_filter.mpr ⟨mem_univ _,adj⟩
    have amount : (T.toFinset.erase x).card=T.ncard-1 := by
      rw [card_erase_of_mem (Set.mem_toFinset.mpr hx),←Set.ncard_eq_toFinset_card']
    have same : T.toFinset.erase x=neighbors Q.before x := eq_of_subset_of_card_le inside (by
      have bound := lim x
      omega)
    have no : ¬(Q.before x y ∨ Q.before y x) := by
      intro h
      have member : y∈neighbors Q.before x := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [←same] at member
      exact hy (Set.mem_toFinset.mp (mem_erase.mp member).2)
    exact ⟨iff_false_intro fun h => no (.inl h),iff_false_intro fun h => no (.inr h)⟩
  exact iso_with_shared_factor deck cap cut isolated shared budget

#print axioms reconstruct_large_chain

end DeckLocal.Components
