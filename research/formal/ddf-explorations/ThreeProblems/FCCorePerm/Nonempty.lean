import FCCorePerm.First
import FCCorePerm.Last
import FCCorePerm.Table

namespace ThreeProblems.FCNineCover.Double

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCCorePerm

/-- Index nine is the empty core. Both deletions of a sixteen-block family
cannot have at least nine blocks when their common core is empty. -/
theorem core_moves_of_ne_nine (i j : Fin cores.size) (p : Equiv.Perm (Fin 7))
    (h : rename p (unpack 7 cores[i]) = unpack 7 cores[j]) (hi : i.val≠9) :
    i=j ∧ ∃ w∈groups[i.val]?.getD #[], ∃ hv : valid 7 w, permutation hv=p := by
  apply moves_of_row i j p h
  have bound : i.val < 61 := i.isLt
  by_cases low : i.val < 9
  · exact page_at first_page (by omega) (by omega)
  exact page_at last_page (by omega) (by omega)

end ThreeProblems.FCNineCover.Double
