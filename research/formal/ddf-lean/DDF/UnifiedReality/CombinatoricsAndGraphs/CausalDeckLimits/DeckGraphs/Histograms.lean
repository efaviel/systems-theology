import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Certificates

/-! # Fixed-size chain and three-point counts for the height-two witnesses -/

namespace DeckGraphs

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem chains {n : ℕ} (r s : Fin n → Fin n → Prop)
    [DecidableRel r] [DecidableRel s]
    (hs : ∀ i : Fin 5, chainHistogram r i.val = chainHistogram s i.val)
    (hr5 : chainWords r 5 = ∅) (hs5 : chainWords s 5 = ∅) (j : ℕ) :
    chainHistogram r j = chainHistogram s j := by
  by_cases h : j < 5
  · exact hs ⟨j,h⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    unfold chainHistogram
    rw [chainWords_empty_above _ hr5 d, chainWords_empty_above _ hs5 d]

theorem chains7 (j : ℕ) : chainHistogram (r7 false) j = chainHistogram (r7 true) j :=
  chains _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) j

theorem chains8 (j : ℕ) : chainHistogram (r8 false) j = chainHistogram (r8 true) j :=
  chains _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) j

theorem triples7 (t : Subposet3) : subposet3Count (r7 false) t = subposet3Count (r7 true) t := by
  cases t <;> decide +kernel

theorem triples8 (t : Subposet3) : subposet3Count (r8 false) t = subposet3Count (r8 true) t := by
  cases t <;> decide +kernel

theorem chains9 (j : ℕ) : chainHistogram (r9 false) j = chainHistogram (r9 true) j :=
  chains _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) j

theorem triples9 (t : Subposet3) : subposet3Count (r9 false) t = subposet3Count (r9 true) t := by
  cases t <;> decide +kernel

end DeckGraphs
