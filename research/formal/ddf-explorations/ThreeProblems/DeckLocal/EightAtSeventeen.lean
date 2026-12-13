import DeckLocal.EightAtSeventeenNamed
import DeckLocal.EightAtSeventeenCycle

/-! The ordinary directed nine-deck reconstructs a connected fifteen-point
strict order with eight two-sided twin classes. The competitor is arbitrary.
Removing and restoring the canonical bounds gives the seventeen-event form. -/

namespace DeckLocal.EightAtSeventeen

open DeckLocal.RigidCore DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

theorem connected_eight {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (irr : ∀ x, ¬ r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (conn : Connected r) (eight : Fintype.card (Classes r) = 8) : Nonempty (r ≃r s) := by
  exact connected_given_cycle @Cycle.reconstruct deck irr trans conn eight

theorem bounded_seventeen (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (deck : SameDeck A.before B.before 9) (conn : InteriorConnected A)
    (eight : Fintype.card (Classes (inner A)) = 8) : Nonempty (A.before ≃r B.before) :=
  reduce_bounds (fun h irr trans c d => connected_eight h irr trans c d) A B deck conn eight

#print axioms connected_eight
#print axioms bounded_seventeen

end DeckLocal.EightAtSeventeen
