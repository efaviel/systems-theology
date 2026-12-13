import Core.NineDecision
import Core.CollisionExtension

/-! Excluding a surviving pair at seventeen suffices for exact equality
at eighteen, without a census hypothesis. -/

namespace ThreeProblems.Core.CollisionExtension

open DeckLocal DeckLocal.Components Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

/-- Excluding connected pairs at seventeen would already exclude every
unrestricted pair on sixteen or fewer events. -/
theorem below_seventeen {n : ℕ} (small : n ≤ 16) (pair : n∈CollisionSizes 9) :
    17∈ConnectedCollisionSizes 9 :=
  successor_connected (by decide) (extend_to (by decide) pair small)

/-- Once connected pairs at seventeen are excluded, any surviving pair
there attains the unrestricted minimum. -/
theorem minimal_after_connected_exclusion (noConnected : 17∉ConnectedCollisionSizes 9)
    (atSeventeen : 17∈CollisionSizes 9) : sInf (CollisionSizes 9)=17 := by
  have upper := Nat.sInf_le atSeventeen
  have least := Nat.sInf_mem (show (CollisionSizes 9).Nonempty from ⟨17,atSeventeen⟩)
  have lower : 16<sInf (CollisionSizes 9) := by
    by_contra! le
    exact noConnected (below_seventeen le least)
  omega

/-- For the disconnected member of such a pair there are only two to
five points outside a single connected component of the interior. -/
theorem disconnected_remainder (noConnected : 17∉ConnectedCollisionSizes 9)
    (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (nine : SameDeck A.before B.before 9)
    (apart : ¬IsoOrDual A.before B.before) (disconnected : ¬InteriorConnected A) :
    ∃ S,IsComponent (inner A) S ∧ 10 ≤ S.ncard ∧ 2 ≤ Sᶜ.ncard ∧ Sᶜ.ncard ≤ 5 := by
  have decks (j : ℕ) (hj : j ≤ 9) := DeckLocal.sameDeck_down nine (by decide) hj
  have collision : 17∈CollisionSizes 9 := ⟨A,B,inferInstance,inferInstance,five,
    fun j => decks j (Nat.le_of_lt_succ j.isLt),apart⟩
  exact nine_minimum_disconnected A B (Or.inr rfl)
    (minimal_after_connected_exclusion noConnected collision).symm five decks apart disconnected

/-- A single unrestricted seventeen-event exclusion settles both ninth
minima. The proof uses the checked eighteen-event witnesses. -/
theorem eighteen_iff_seventeen :
    (sInf (CollisionSizes 9)=18 ∧ sInf (ConnectedCollisionSizes 9)=18) ↔ ¬NineResults.SurvivingPair 17 := by
  have ah := Nat.sInf_le DeckGraphs.unrestricted_eighteen
  have bh := Nat.sInf_le DeckGraphs.connected_eighteen
  have mid := (connected_five_invariant_causal_deck_linear_bounds.1 9).2.1
  constructor
  · rintro ⟨eqn,_⟩ h
    have upper := Nat.sInf_le ((NineResults.surviving_iff (Or.inr rfl)).1 h)
    omega
  · intro no
    have least := Nat.sInf_mem (show (CollisionSizes 9).Nonempty from ⟨18,DeckGraphs.unrestricted_eighteen⟩)
    have high : 17<sInf (CollisionSizes 9) := by
      by_contra! le
      exact no ((NineResults.surviving_iff (Or.inr rfl)).2 (extend_to (by decide) least le))
    omega

#print axioms successor_connected
#print axioms below_seventeen
#print axioms disconnected_remainder
#print axioms eighteen_iff_seventeen

end
end ThreeProblems.Core.CollisionExtension
