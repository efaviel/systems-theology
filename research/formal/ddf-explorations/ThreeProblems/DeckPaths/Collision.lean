import DeckPaths.Cards

/-!
# A strict improvement on the proposed minimum at deck size eight

Any chain misses event 2 or 3. Any antichain misses event 2 or 5.
The first three card permutations therefore match both types of subset at
every size, independently of a bound on their lengths.
-/

namespace DeckPaths

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def short (S : Finset V) : Prop := 2 ∉ S ∨ 3 ∉ S ∨ 5 ∉ S

private theorem early {S : Finset V} (h : short S) : ∃ i, i ≤ (2 : Plan) ∧ fits S i := by
  rcases h with h | h | h
  · refine ⟨0, by decide, ?_⟩
    change ∀ x ∈ S, x ∉ ({2} : Finset V)
    intro x hx he
    exact h ((Finset.mem_singleton.mp he) ▸ hx)
  · refine ⟨1, by decide, ?_⟩
    change ∀ x ∈ S, x ∉ ({3} : Finset V)
    intro x hx he
    exact h ((Finset.mem_singleton.mp he) ▸ hx)
  · refine ⟨2, le_rfl, ?_⟩
    change ∀ x ∈ S, x ∉ ({5} : Finset V)
    intro x hx he
    exact h ((Finset.mem_singleton.mp he) ▸ hx)

private theorem active {S : Finset V} (h : short S) : available S := by
  obtain ⟨i,_,hi⟩ := early h
  exact ⟨i,hi⟩

private theorem transfer (b : Bool) {S : Finset V} (h : short S) {x y : V} (hx : x ∈ S)
    (hy : y ∈ S) : r (!b) (transport S x) (transport S y) ↔ r b x y := by
  have check : ∀ i : Plan, i ≤ 2 → ∀ s x y, x ∉ omitted i → y ∉ omitted i →
      (r (!s) (move i x) (move i y) ↔ r s x y) := by decide +kernel
  obtain ⟨i,hi,hi'⟩ := early h
  have f := first S (active h)
  exact check _ (le_trans (f.2 i hi') hi) b x y (f.1 _ hx) (f.1 _ hy)

private theorem eq_transport {S T : Finset V} (hs : short S) (ht : short T)
    (he : S.image (transport S) = T.image (transport T)) : transport S = transport T := by
  apply congrArg move
  rw [← stable S (active hs), he, stable T (active ht)]

private theorem short_chain (b : Bool) (w : List V) (h : w.IsChain (r b)) : short w.toFinset := by
  let _ : IsTrans V (r b) := ⟨fun _ _ _ => (rotor b).trans⟩
  have hp := List.isChain_iff_pairwise.mp h
  have h23 : ∀ s, ¬ r s 2 3 ∧ ¬ r s 3 2 := by decide +kernel
  have all : ∀ ⦃x⦄, x ∈ w → ∀ ⦃y⦄, y ∈ w → ¬ (x = (2 : V) ∧ y = (3 : V)) := by
    apply List.Pairwise.forall_of_forall_of_flip
    · rintro _ _ ⟨rfl, h'⟩
      exact (by decide : (2 : V) ≠ 3) h'
    · exact hp.imp (by rintro x y hxy ⟨rfl, rfl⟩; exact (h23 b).1 hxy)
    · exact hp.imp (by rintro x y hxy ⟨rfl, rfl⟩; exact (h23 b).2 hxy)
  by_cases h2 : (2 : V) ∈ w.toFinset
  · exact Or.inr (Or.inl fun h3 =>
      all (List.mem_toFinset.mp h2) (List.mem_toFinset.mp h3) ⟨rfl,rfl⟩)
  · exact Or.inl h2

private theorem chains_le (b : Bool) (k : ℕ) :
    chainHistogram (r b) k ≤ chainHistogram (r (!b)) k := by
  unfold chainHistogram
  apply Finset.card_le_card_of_injOn (fun w => w.map (transport w.toFinset))
  · intro w hw
    have c := (mem_chainWords _ _ _).mp hw
    apply (mem_chainWords _ _ _).mpr
    refine ⟨by simpa only [List.length_map] using c.1, (List.isChain_map _).mpr ?_⟩
    exact c.2.imp_of_mem_imp fun _ _ hx hy hxy =>
      (transfer b (short_chain b w c.2) (List.mem_toFinset.mpr hx)
        (List.mem_toFinset.mpr hy)).mpr hxy
  · intro w hw v hv he
    have hsets : w.toFinset.image (transport w.toFinset) =
        v.toFinset.image (transport v.toFinset) := by
      have t := congrArg List.toFinset he
      have eq (l : List V) (f : V → V) : (l.map f).toFinset = l.toFinset.image f := by
        ext
        simp
      simpa only [eq] using t
    have htrans := eq_transport (short_chain b w ((mem_chainWords _ _ _).mp hw).2)
      (short_chain b v ((mem_chainWords _ _ _).mp hv).2) hsets
    dsimp only at he
    rw [htrans] at he
    exact List.map_injective_iff.mpr (transport _).injective he

theorem chains (k : ℕ) : chainHistogram (r false) k = chainHistogram (r true) k :=
  le_antisymm (chains_le false k) (chains_le true k)

private theorem short_anti (b : Bool) {S : Finset V} (h : DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain (r b) S) : short S := by
  have h25 : ∀ s, r s 2 5 := by decide +kernel
  by_cases h2 : (2 : V) ∈ S
  · exact Or.inr (Or.inr fun h5 => h 2 h2 5 h5 (h25 b))
  · exact Or.inl h2

private theorem antichains_le (b : Bool) (k : ℕ) :
    antichainHistogram (r b) k ≤ antichainHistogram (r (!b)) k := by
  unfold antichainHistogram
  apply Finset.card_le_card_of_injOn (fun S => S.image (transport S))
  · intro S hS
    obtain ⟨hk,ha⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (transport _).injective]
      exact (Finset.mem_powersetCard.mp hk).2
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact fun h => ha u hu v hv ((transfer b (short_anti b ha) hu hv).mp h)
  · intro S hs T ht he
    have htrans := eq_transport (short_anti b (Finset.mem_filter.mp hs).2)
      (short_anti b (Finset.mem_filter.mp ht).2) he
    dsimp only at he
    rw [htrans] at he
    exact Finset.image_injective (transport _).injective he

theorem antichains (k : ℕ) : antichainHistogram (r false) k = antichainHistogram (r true) k :=
  le_antisymm (antichains_le false k) (antichains_le true k)

theorem five : SameFiveInvariants (rotor false) (rotor true) :=
  ⟨chains, intervals, antichains, degrees,
    sameDeck_three_preserves_subposet3Count _ _ (decks 3 (by decide))⟩

theorem connected_seventeen : 17 ∈ ConnectedCollisionSizes 8 :=
  ⟨rotor false, rotor true, inferInstance, inferInstance, five,
   fun i => decks i (Nat.le_of_lt_succ i.isLt), separated, connected false, connected true⟩

theorem unrestricted_seventeen : 17 ∈ CollisionSizes 8 :=
  ⟨rotor false, rotor true, inferInstance, inferInstance, five,
   fun i => decks i (Nat.le_of_lt_succ i.isLt), separated⟩

/-- The proposed simultaneous equalities already fail at eight. -/
theorem strict_eight :
    sInf (CollisionSizes 8) < 2 * 8 + 2 ∧ sInf (ConnectedCollisionSizes 8) < 2 * 8 + 2 :=
  ⟨lt_of_le_of_lt (Nat.sInf_le unrestricted_seventeen) (by decide),
   lt_of_le_of_lt (Nat.sInf_le connected_seventeen) (by decide)⟩

end DeckPaths


