import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Order
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Unmarked

/-! Isomorphism and order duality both force an impossible unmarked graph map. -/

namespace DeckSeparation

open DeckParity
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

theorem numbered_separation {t L n : ℕ} {ε : Bit} (ht : 4 ≤ t) (hL : 2 ≤ L)
    (e : Carrier t L ε ≃ Fin n) (g : Carrier t L (ε+1) ≃ Fin n) :
    ¬IsoOrDual (bounded e).before (bounded g).before := by
  intro order
  obtain ⟨_,_,h⟩ := raw_of_numbered e g order
  exact no_graph ht (by omega) (strip h) (strip_tr h (by omega) hL)

theorem exact_separation {t L : ℕ} (ht : 4 ≤ t) (hL : 2 ≤ L) :
    ¬IsoOrDual (positiveOrder (by omega : 2 ≤ t) L).before
      (negativeOrder (by omega : 2 ≤ t) L).before :=
  numbered_separation ht hL (enumerate 0 (by omega) L)
    ((align 0 (first_ne_second (by omega)) L).symm.trans (enumerate 0 (by omega) L))

end DeckSeparation

