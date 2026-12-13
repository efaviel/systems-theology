import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldAsymptotic
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldLogRate

/-! The quantitative excess estimate for the ordinary and connected causal-deck minima. -/

namespace DeckPaths.Fold

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

theorem causal_deck_minimum_log_rates (m : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      m * Nat.log 2 k * (sInf (CollisionSizes k)-k) ≤ (m+1)*k ∧
      m * Nat.log 2 k * (sInf (ConnectedCollisionSizes k)-k) ≤ (m+1)*k := by
  obtain ⟨K,hK⟩ := log_rate_of_uniform_sizes (fun k => sInf (ConnectedCollisionSizes k))
    (fun _ _ ht hk => (signed_fixed_bound ht hk).2) m
  refine ⟨K,fun k hk => ⟨?_,hK k hk⟩⟩
  have h := (connected_five_invariant_causal_deck_linear_bounds.1 k).2.1
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h k)).trans (hK k hk)

end DeckPaths.Fold
