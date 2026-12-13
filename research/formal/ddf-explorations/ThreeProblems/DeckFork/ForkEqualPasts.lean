import DeckFork.ForkResidual

/-! With the same strict past on the two branches, any oriented full table of
the peripheral incidences is reconstructible, including tied disjoint futures. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

theorem reconstruct_same_branch_pasts (F : MiddleFork P) {T : EdgeTable} (base : OrientedBase F T)
    (pasts : ∀ x, P.before x F.left ↔ P.before x F.right)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  by_cases full : k=m+1
  · subst k
    exact whole_iso P Q deck
  by_cases pivot : FuturePivot F
  · exact reconstruct_future_pivot F base pivot deck hkn hk five
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨b,g,tags,levels⟩ := align_layers F G deck hkn hk five
  exact reconstruct_from_exclusive_rows F G base pivot deck (by omega) hk b g tags levels
    (fun x _ different => (different (pasts x)).elim)

#print axioms reconstruct_same_branch_pasts
end DeckFork
