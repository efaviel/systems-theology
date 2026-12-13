import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldRows
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldLocal
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldConnected

/-! All five invariants for the actual subdivided signed-face orders. -/

namespace DeckPaths.Fold

open DeckParity
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

theorem exact_five {t L : ℕ} (ht : 4 ≤ t) (hL : 2 ≤ L) :
    SameFiveInvariants (positiveOrder (by omega : 2 ≤ t) L) (negativeOrder (by omega : 2 ≤ t) L) :=
  ⟨fun j => (exact_homogeneous ht hL j).1, (exact_degrees_intervals ht hL).2,
    fun j => (exact_homogeneous ht hL j).2, (exact_degrees_intervals ht hL).1, exact_triples ht hL⟩

theorem exact_five_and_decks {t L k : ℕ} (ht : 4 ≤ t) (hL : 2 ≤ L) (hk : k < (t-1)*L) :
    SameFiveInvariants (positiveOrder (by omega : 2 ≤ t) L) (negativeOrder (by omega : 2 ≤ t) L) ∧
    ∀ j ≤ k, SameDeck (positiveOrder (by omega : 2 ≤ t) L).before
      (negativeOrder (by omega : 2 ≤ t) L).before j :=
  ⟨exact_five ht hL, exact_decks (by omega) hk⟩

/-- Intrinsic separation is the one remaining input for the connected witness. -/
theorem exact_collision_of_separated {t L k : ℕ} (ht : 4 ≤ t) (hL : 2 ≤ L) (hk : k < (t-1)*L)
    (hsep : ¬ IsoOrDual (positiveOrder (by omega : 2 ≤ t) L).before
      (negativeOrder (by omega : 2 ≤ t) L).before) : orderSize t L ∈ ConnectedCollisionSizes k :=
  ⟨positiveOrder (by omega) L,negativeOrder (by omega) L,inferInstance,inferInstance,exact_five ht hL,
    fun j => exact_decks (by omega) hk j (Nat.le_of_lt_succ j.isLt),hsep,
    exact_connected (by omega) hL⟩

end DeckPaths.Fold
