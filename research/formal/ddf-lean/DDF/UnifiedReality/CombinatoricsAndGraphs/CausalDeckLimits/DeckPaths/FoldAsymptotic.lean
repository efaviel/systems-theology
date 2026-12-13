import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldLimit
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Separation

/-! The signed-face family attains the asymptotically smallest possible leading coefficient. -/

namespace DeckPaths.Fold

open DeckParity Filter
open scoped Topology
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

theorem signed_family_mem {t L k : ℕ} (ht : 4 ≤ t) (hL : 2 ≤ L) (hk : k < (t-1)*L) :
    orderSize t L ∈ ConnectedCollisionSizes k :=
  exact_collision_of_separated ht hL hk (DeckSeparation.exact_separation ht hL)

theorem signed_fixed_bound {t k : ℕ} (ht : 4 ≤ t) (hk : t-1 ≤ k) :
    sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
    sInf (ConnectedCollisionSizes k) ≤ orderSize t (k/(t-1)+1) := by
  have hd : 0 < t-1 := by omega
  have hlen : 1 ≤ k/(t-1) := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hk)
  have hcut : k < (t-1)*(k/(t-1)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have he := Nat.div_add_mod k (t-1)
    have hm := Nat.mod_lt k hd
    omega
  exact ⟨(connected_five_invariant_causal_deck_linear_bounds.1 k).2.1,
    Nat.sInf_le (signed_family_mem ht (by omega) hcut)⟩

theorem causal_deck_minimum_ratios :
    Tendsto (fun k : ℕ => ((sInf (CollisionSizes k) : ℕ) : ℝ) / k) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => ((sInf (ConnectedCollisionSizes k) : ℕ) : ℝ) / k) atTop (𝓝 1) :=
  ratios_of_separation ⟨4,fun _ _ ht => ⟨2,fun _ hL => DeckSeparation.exact_separation ht hL⟩⟩

end DeckPaths.Fold
