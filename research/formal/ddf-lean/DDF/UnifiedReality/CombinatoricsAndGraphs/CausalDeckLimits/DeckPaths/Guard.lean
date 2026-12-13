import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckAlgebra.GapSwap
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# Ordered partial isomorphisms for finite directed orders

Each test specifies vertices to omit. On the remaining vertices the assigned
permutation is an isomorphism. Earlier tests can be permuted among themselves,
which makes the first successful test invariant on taking the image.
-/

namespace DeckPaths

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev Anti := @DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain

variable {n q : ℕ} {R : Bool → Fin n → Fin n → Prop}

/-- A pair of ordered lists of partial isomorphisms, one for each direction. -/
structure Schedule (R : Bool → Fin n → Fin n → Prop) (q : ℕ) where
  omitSet : Fin (q + 1) → Finset (Fin n)
  move : Bool → Fin (q + 1) → Equiv.Perm (Fin n)
  keep : ∀ b i, (∀ x, x ∉ omitSet i → move b i x ∉ omitSet i) ∧
    ∀ j, j < i → ∃ h, h < i ∧ ∀ x ∈ omitSet h, move b i x ∈ omitSet j
  compare : ∀ b i x y, x ∉ omitSet i → y ∉ omitSet i →
    (R (!b) (move b i x) (move b i y) ↔ R b x y)

namespace Schedule

variable (P : Schedule R q)

def fits (S : Finset (Fin n)) (i : Fin (q+1)) : Prop := ∀ x ∈ S, x ∉ P.omitSet i

def available (S : Finset (Fin n)) : Prop := ∃ i, P.fits S i

noncomputable def selected (S : Finset (Fin n)) : Fin (q+1) := by
  classical
  exact if h : P.available S then
    (Finset.univ.filter (P.fits S)).min' (by
      obtain ⟨i,hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    else 0

private theorem first (S : Finset (Fin n)) (h : P.available S) :
    P.fits S (P.selected S) ∧ ∀ i, P.fits S i → P.selected S ≤ i := by
  classical
  unfold selected
  rw [dite_eq_left h]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2,
    fun i hi => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

noncomputable def transport (b : Bool) (S : Finset (Fin n)) := P.move b (P.selected S)

private theorem stable (b : Bool) (S : Finset (Fin n)) (hs : P.available S) :
    P.selected (S.image (P.transport b S)) = P.selected S := by
  have f := P.first S hs
  have good : P.fits (S.image (P.transport b S)) (P.selected S) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (P.keep b _).1 _ (f.1 x hx)
  have g := P.first _ ⟨_,good⟩
  refine le_antisymm (g.2 _ good) (le_of_not_gt ?_)
  intro h
  obtain ⟨i,hi,p⟩ := (P.keep b (P.selected S)).2 _ h
  exact (not_le_of_gt hi) (f.2 i fun x hx ho =>
    g.1 _ (Finset.mem_image_of_mem _ hx) (p x ho))

private theorem transfer (b : Bool) {S : Finset (Fin n)} (h : P.available S)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) :
    R (!b) (P.transport b S x) (P.transport b S y) ↔ R b x y :=
  P.compare b _ _ _ ((P.first S h).1 _ hx) ((P.first S h).1 _ hy)

private theorem eq_transport (b : Bool) {S T : Finset (Fin n)}
    (hs : P.available S) (ht : P.available T)
    (he : S.image (P.transport b S) = T.image (P.transport b T)) :
    P.transport b S = P.transport b T := by
  apply congrArg (P.move b)
  rw [← P.stable b S hs, he, P.stable b T ht]

variable [∀ b, DecidableRel (R b)]

theorem decks (j : ℕ) (cover : ∀ S : Finset (Fin n), S.card = j → P.available S) :
    SameDeck (R false) (R true) j := by
  apply DeckAlgebra.sameDeck_of_stable_perms _ _ (P.transport false)
  · intro S hS
    exact congrArg (P.move false) (P.stable false S (cover S hS))
  · intro S hS x hx y hy
    exact P.transfer false (cover S hS) hx hy

private theorem chains_le (b : Bool) (k : ℕ)
    (cover : ∀ w : List (Fin n), w.IsChain (R b) → P.available w.toFinset) :
    chainHistogram (R b) k ≤ chainHistogram (R (!b)) k := by
  unfold chainHistogram
  apply Finset.card_le_card_of_injOn (fun w => w.map (P.transport b w.toFinset))
  · intro w hw
    have c := (mem_chainWords _ _ _).mp hw
    apply (mem_chainWords _ _ _).mpr
    refine ⟨by simpa only [List.length_map] using c.1, (List.isChain_map _).mpr ?_⟩
    exact c.2.imp_of_mem_imp fun _ _ hx hy hxy =>
      (P.transfer b (cover w c.2) (List.mem_toFinset.mpr hx)
        (List.mem_toFinset.mpr hy)).mpr hxy
  · intro w hw v hv he
    have hsets : w.toFinset.image (P.transport b w.toFinset) =
        v.toFinset.image (P.transport b v.toFinset) := by
      have t := congrArg List.toFinset he
      have eq (l : List (Fin n)) (f : Fin n → Fin n) : (l.map f).toFinset = l.toFinset.image f := by
        ext
        simp
      simpa only [eq] using t
    have htrans := P.eq_transport b (cover w ((mem_chainWords _ _ _).mp hw).2)
      (cover v ((mem_chainWords _ _ _).mp hv).2) hsets
    dsimp only at he
    rw [htrans] at he
    exact List.map_injective_iff.mpr (P.transport b _).injective he

theorem chains (cover : ∀ b, ∀ w : List (Fin n), w.IsChain (R b) → P.available w.toFinset)
    (k : ℕ) : chainHistogram (R false) k = chainHistogram (R true) k :=
  le_antisymm (P.chains_le false k (cover false)) (P.chains_le true k (cover true))

private theorem antichains_le (b : Bool) (k : ℕ)
    (cover : ∀ S : Finset (Fin n), Anti (R b) S → P.available S) :
    antichainHistogram (R b) k ≤ antichainHistogram (R (!b)) k := by
  unfold antichainHistogram
  apply Finset.card_le_card_of_injOn (fun S => S.image (P.transport b S))
  · intro S hS
    obtain ⟨hk,ha⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (P.transport b _).injective]
      exact (Finset.mem_powersetCard.mp hk).2
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact fun h => ha u hu v hv ((P.transfer b (cover S ha) hu hv).mp h)
  · intro S hs T ht he
    have htrans := P.eq_transport b (cover S (Finset.mem_filter.mp hs).2)
      (cover T (Finset.mem_filter.mp ht).2) he
    dsimp only at he
    rw [htrans] at he
    exact Finset.image_injective (P.transport b _).injective he

theorem antichains (cover : ∀ b, ∀ S : Finset (Fin n), Anti (R b) S → P.available S)
    (k : ℕ) : antichainHistogram (R false) k = antichainHistogram (R true) k :=
  le_antisymm (P.antichains_le false k (cover false)) (P.antichains_le true k (cover true))

end Schedule

end DeckPaths

