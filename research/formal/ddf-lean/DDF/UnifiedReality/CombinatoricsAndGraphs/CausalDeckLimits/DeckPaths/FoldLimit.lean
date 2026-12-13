import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldFive
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldRatio

/-! Separation of the long-arm orders is sufficient for convergence of both minima. -/

namespace DeckPaths.Fold

open DeckParity Filter
open scoped Topology
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-- Both thresholds may be enlarged when applying a geometric rigidity theorem. -/
def EventuallySeparated : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ ht : 4 ≤ t, ∃ L₀ : ℕ, ∀ L ≥ L₀,
    ¬ IsoOrDual (positiveOrder (by omega : 2 ≤ t) L).before (negativeOrder (by omega : 2 ≤ t) L).before

theorem longArms_of_separation (sep : EventuallySeparated) : LongArms := by
  obtain ⟨T,hT⟩ := sep
  refine ⟨max T 4,?_⟩
  intro t ht
  have ht' : 4 ≤ t := by omega
  obtain ⟨L₀,hL⟩ := hT t (by omega) ht'
  exact ⟨max L₀ 2,fun L hl k hk => exact_collision_of_separated ht' (by omega) hk
    (hL L (by omega))⟩

theorem ratios_of_separation (sep : EventuallySeparated) :
    Tendsto (fun k : ℕ => ((sInf (CollisionSizes k) : ℕ) : ℝ) / k) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => ((sInf (ConnectedCollisionSizes k) : ℕ) : ℝ) / k) atTop (𝓝 1) :=
  ratio_of_longArms (longArms_of_separation sep)

end DeckPaths.Fold
