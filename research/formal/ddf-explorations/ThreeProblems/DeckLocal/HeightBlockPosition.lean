import DeckLocal.HeightBlocks
import DeckLocal.HeightPencilPosition

/-! A single ordinary deck recovers the number of directed comparisons in
every ordered pair of degree classes. Mixed class incidences are included. -/

namespace DeckLocal.Height

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem block_table_of_cost {n k : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (deck : SameDeck A.before B.before k)
    (hkn : k≤n) (hn : 0<n) (cost : ∀ t∈unresolvedKeys A.before,directedCost (middleColors A) (orderedCode n) t+2≤k)
    (p q : Degree) : classEdges A.before p q=classEdges B.before p q := by
  obtain ⟨keys,sep,ord⟩ := ordered_metadata A
  exact block_table_of_windows A B profile (momentData_of_sameDeck deck hkn hn) (middleColors A) (orderedCode n)
    keys sep ord (fun v hv => pencil_window _ _ _ _ (cost _ (mem_image_of_mem _ hv))) p q

theorem block_table_general_position {n k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (deck : SameDeck A.before B.before k)
    (hkn : k≤n) (hn : 2≤n) (room : n+1≤2*k) (gp : NoThreeCollinear (middleColors A))
    (p q : Degree) : classEdges A.before p q=classEdges B.before p q := by
  obtain ⟨keys,sep,ord⟩ := ordered_metadata A
  have total := palette_size A hn
  exact block_table_of_windows A B profile (momentData_of_sameDeck deck hkn (by omega)) (middleColors A) (orderedCode n)
    keys sep ord (fun v hv => no_three_window _ _ k _ _ (keys v hv).1 (keys v hv).2 (ord v hv) gp (by omega)) p q

#print axioms block_table_of_cost
#print axioms block_table_general_position

end DeckLocal.Height

