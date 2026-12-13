import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Histograms
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.DeckProof
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck

/-!
# Connected height-two counterexamples on fifteen, sixteen and eighteen events

Every antichain has at most the size of the upper rank. A common chain
partition witnesses this bound for each pair. In the last example, the only
size-ten antichain is the whole upper rank. the core combinatorics layer recovers
the remaining antichain bins from the certified directed decks.
-/

namespace DeckGraphs

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck
  (sameDeck_preserves_subposet3_and_antichain_counts)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem width_bound {n k j : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (c : Fin n → Fin k)
    (h : ∀ x y, x ≠ y → c x = c y → r x y ∨ r y x) (hj : k < j) :
    antichainHistogram r j = 0 := by
  unfold antichainHistogram
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro S hS ha
  have hi : Set.InjOn c (S : Set (Fin n)) := by
    intro x hx y hy he
    by_contra hne
    exact (h x y hne he).elim (ha x hx y hy) (ha y hy x hx)
  have hc : S.card ≤ k := by
    rw [← Finset.card_image_of_injOn hi]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (S.image c)
  exact (Nat.not_le_of_gt hj) ((Finset.mem_powersetCard.mp hS).2 ▸ hc)

private def color7 (x : Fin 15) : Fin 7 :=
  match x.val with
  | 2 => 3
  | 3 => 1
  | 4 => 0
  | 5 => 5
  | 6 => 4
  | 7 => 2
  | i => Fin.ofNat 7 (i - 8)

private def color8 (x : Fin 16) : Fin 8 :=
  match x.val with
  | 2 => 4
  | 3 => 2
  | 4 => 0
  | 5 => 3
  | 6 => 6
  | 7 => 1
  | i => Fin.ofNat 8 (i - 8)

theorem antichains7 (j : ℕ) :
    antichainHistogram (r7 false) j = antichainHistogram (r7 true) j := by
  rcases le_or_gt j 7 with hj | hj
  · exact (sameDeck_preserves_subposet3_and_antichain_counts _ _).1 j (decks7 j hj)
  · rw [width_bound (r7 false) color7 (by decide +kernel) hj,
        width_bound (r7 true) color7 (by decide +kernel) hj]

theorem antichains8 (j : ℕ) :
    antichainHistogram (r8 false) j = antichainHistogram (r8 true) j := by
  rcases le_or_gt j 8 with hj | hj
  · exact (sameDeck_preserves_subposet3_and_antichain_counts _ _).1 j (decks8 j hj)
  · rw [width_bound (r8 false) color8 (by decide +kernel) hj,
        width_bound (r8 true) color8 (by decide +kernel) hj]

theorem sameFive7 : SameFiveInvariants (pair7 false) (pair7 true) :=
  ⟨chains7, intervals7, antichains7, degrees7, triples7⟩

theorem sameFive8 : SameFiveInvariants (pair8 false) (pair8 true) :=
  ⟨chains8, intervals8, antichains8, degrees8, triples8⟩

theorem connected_fifteen : 15 ∈ ConnectedCollisionSizes 7 :=
  ⟨pair7 false, pair7 true, inferInstance, inferInstance, sameFive7,
   fun i => decks7 i (Nat.le_of_lt_succ i.isLt), separated7, connected7 false, connected7 true⟩

theorem connected_sixteen : 16 ∈ ConnectedCollisionSizes 8 :=
  ⟨pair8 false, pair8 true, inferInstance, inferInstance, sameFive8,
   fun i => decks8 i (Nat.le_of_lt_succ i.isLt), separated8, connected8 false, connected8 true⟩

theorem unrestricted_fifteen : 15 ∈ CollisionSizes 7 :=
  ⟨pair7 false, pair7 true, inferInstance, inferInstance, sameFive7,
   fun i => decks7 i (Nat.le_of_lt_succ i.isLt), separated7⟩

theorem unrestricted_sixteen : 16 ∈ CollisionSizes 8 :=
  ⟨pair8 false, pair8 true, inferInstance, inferInstance, sameFive8,
   fun i => decks8 i (Nat.le_of_lt_succ i.isLt), separated8⟩

theorem strict_seven :
    sInf (CollisionSizes 7) < 2 * 7 + 2 ∧ sInf (ConnectedCollisionSizes 7) < 2 * 7 + 2 :=
  ⟨lt_of_le_of_lt (Nat.sInf_le unrestricted_fifteen) (by decide),
   lt_of_le_of_lt (Nat.sInf_le connected_fifteen) (by decide)⟩

theorem strict_eight :
    sInf (CollisionSizes 8) < 2 * 8 + 2 ∧ sInf (ConnectedCollisionSizes 8) < 2 * 8 + 2 :=
  ⟨lt_of_le_of_lt (Nat.sInf_le unrestricted_sixteen) (by decide),
   lt_of_le_of_lt (Nat.sInf_le connected_sixteen) (by decide)⟩

private def color9 (x : Fin 18) : Fin 10 :=
  match x.val with
  | 2 => 6
  | 3 => 5
  | 4 => 3
  | 5 => 8
  | 6 => 2
  | 7 => 0
  | i => Fin.ofNat 10 (i - 8)

/-- An antichain on at least ten vertices hits every chain in the partition.
Each event outside the upper rank is comparable to an entire other chain,
so no such event can occur. -/
private theorem large9 (b : Bool) (S : Finset (Fin 18)) (hc : 10 ≤ S.card) :
    DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
      (r9 b) S ↔ S ⊆ U9 := by
  have colors : ∀ t x y, x ≠ y → color9 x = color9 y → r9 t x y ∨ r9 t y x := by
    decide +kernel
  have forced : ∀ t x, x ∉ U9 →
      ∃ i : Fin 10, ∀ y, color9 y = i → r9 t x y ∨ r9 t y x := by decide +kernel
  have upper : ∀ t, ∀ x ∈ U9, ∀ y ∈ U9, ¬ r9 t x y := by decide +kernel
  constructor
  · intro ha
    have hi : Set.InjOn color9 (S : Set (Fin 18)) := by
      intro x hx y hy he
      by_contra hne
      exact (colors b x y hne he).elim (ha x hx y hy) (ha y hy x hx)
    have allColors : S.image color9 = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn hi, Finset.card_univ, Fintype.card_fin]
      exact hc
    intro x hx
    by_contra h
    obtain ⟨i, hcomp⟩ := forced b x h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp
      (show i ∈ S.image color9 by rw [allColors]; exact Finset.mem_univ _)
    exact (hcomp y he).elim (ha x hx y hy) (ha y hy x hx)
  · exact fun h x hx y hy => upper b x (h hx) y (h hy)

theorem antichains9 (j : ℕ) :
    antichainHistogram (r9 false) j = antichainHistogram (r9 true) j := by
  rcases le_or_gt j 9 with hj | hj
  · exact (sameDeck_preserves_subposet3_and_antichain_counts _ _).1 j (decks9 j hj)
  · unfold antichainHistogram
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro S hS
    have hc : 10 ≤ S.card := by rw [(Finset.mem_powersetCard.mp hS).2]; exact hj
    exact (large9 false S hc).trans (large9 true S hc).symm

theorem sameFive9 : SameFiveInvariants (pair9 false) (pair9 true) :=
  ⟨chains9, intervals9, antichains9, degrees9, triples9⟩

theorem connected_eighteen : 18 ∈ ConnectedCollisionSizes 9 :=
  ⟨pair9 false, pair9 true, inferInstance, inferInstance, sameFive9,
   fun i => decks9 i (Nat.le_of_lt_succ i.isLt), separated9, connected9 false, connected9 true⟩

theorem unrestricted_eighteen : 18 ∈ CollisionSizes 9 :=
  ⟨pair9 false, pair9 true, inferInstance, inferInstance, sameFive9,
   fun i => decks9 i (Nat.le_of_lt_succ i.isLt), separated9⟩

theorem strict_nine :
    sInf (CollisionSizes 9) < 2 * 9 + 2 ∧ sInf (ConnectedCollisionSizes 9) < 2 * 9 + 2 :=
  ⟨lt_of_le_of_lt (Nat.sInf_le unrestricted_eighteen) (by decide),
   lt_of_le_of_lt (Nat.sInf_le connected_eighteen) (by decide)⟩

end DeckGraphs
