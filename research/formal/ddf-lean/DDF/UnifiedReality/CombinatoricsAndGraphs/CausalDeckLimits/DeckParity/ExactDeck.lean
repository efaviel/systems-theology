import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.DeckBridge
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Rigidity
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Size

/-!
# The opposite-sign orders on the exact finite carrier

For t ≥ 2 and k < (t − 1)L, `exact_decks` establishes the full directed
matrix-deck statement for the two concrete bounded causal sets on the claimed
number of events. The proof has no enumeration or marking hypotheses.

The distinct assertion `no_marked_core_swap` concerns core maps with specified
link and port preservation. Passing from an arbitrary isomorphism or duality
of the bounded orders to such a map is outside this deck theorem.
-/

namespace DeckParity

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {t k L : ℕ}

def orderSize (t L : ℕ) : ℕ := (t + 2) * 2 ^ t + t * L + t * (t - 1) / 2 - 1

noncomputable def enumerate (ε : Bit) (ht : 2 ≤ t) (L : ℕ) :
    Carrier t L ε ≃ Fin (orderSize t L) := by
  letI := carrier_finite ε t L
  apply Finite.equivFinOfCardEq
  unfold orderSize
  have h := carrier_count ε L ht
  omega

theorem first_ne_second (ht : 2 ≤ t) :
    (⟨0, by omega⟩ : Fin t) ≠ ⟨1, ht⟩ :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h)

noncomputable abbrev positiveOrder (ht : 2 ≤ t) (L : ℕ) :=
  bounded (enumerate 0 ht L)

noncomputable abbrev negativeOrder (ht : 2 ≤ t) (L : ℕ) :=
  bounded ((align 0 (first_ne_second ht) L).symm.trans (enumerate 0 ht L))

theorem exact_decks (ht : 2 ≤ t) (hk : k < (t - 1) * L) :
    ∀ j ≤ k, SameDeck (positiveOrder ht L).before (negativeOrder ht L).before j :=
  signed_decks 0 (first_ne_second ht) (enumerate 0 ht L) hk

end DeckParity
