import DeckLocal.ComponentsInteriorProfiles
import DeckLocal.ComponentsOrdinalEnd

/-! Two ordinally indecomposable factors in the actual interior of a bounded order. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

/-- For any budget above half the interior, two indecomposable ordinal
factors fitting individually in that budget are reconstructible from the
one bounded directed deck and the joint degree profile. -/
theorem bounded_two_ordinal {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m) (room : m<2*k)
    (decks : SameDeck A.before B.before k) (degrees : degreeProfile A.before=degreeProfile B.before)
    {S : Set {x | IsInterior A x}} (cut : matchesCut True False (inner A) S)
    (left : Connected (incomparable (restrict (inner A) S))) (right : Connected (incomparable (restrict (inner A) Sᶜ)))
    (a : S.ncard ≤ k) (b : Sᶜ.ncard ≤ k) : Nonempty (A.before ≃r B.before) := by
  obtain ⟨count,profile,finish⟩ := bounded_interior_data A B size cap decks degrees
  obtain ⟨_,_,_,⟨f⟩⟩ := BoundedCausalSet.exists_iso_addBounds ((Fintype.card_fin _).trans size) A
  have cm := (Nat.card_congr (innerIso A f).toEquiv).trans (Nat.card_fin m)
  exact finish (reconstruct_two_ordinal_counts count profile cut left right a b (cm.trans_lt room))

theorem nine_two_ordinal {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=16 ∨ n=17)
    (decks : SameDeck A.before B.before 9) (degrees : degreeProfile A.before=degreeProfile B.before)
    {S : Set {x | IsInterior A x}} (cut : matchesCut True False (inner A) S)
    (left : Connected (incomparable (restrict (inner A) S))) (right : Connected (incomparable (restrict (inner A) Sᶜ)))
    (a : S.ncard ≤ 9) (b : Sᶜ.ncard ≤ 9) : Nonempty (A.before ≃r B.before) :=
  bounded_two_ordinal (m:=n-2) A B (by omega) (by omega) (by omega) decks degrees cut left right a b

#print axioms nine_two_ordinal

end DeckLocal.Components
