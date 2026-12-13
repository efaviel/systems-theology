import FCCorePerm.WindowsLow
import FCCorePerm.WindowsHigh

/-! All 5,040 point permutations of the empty core occur in the supplied table. -/

namespace ThreeProblems.FCCorePerm

open ThreeProblems.FCNineCover.Double ThreeProblems.FCExact.Catalogue

private theorem allWindows (x y : Fin 7) : windowOK x.val y.val := by
  fin_cases x
  · exact windows0 y
  · exact windows1 y
  · exact windows2 y
  · exact windows3 y
  · exact windows4 y
  · exact windows5 y
  · exact windows6 y

theorem empty_contains (p : Equiv.Perm (Fin 7)) :
    ∃ w∈groups[9]?.getD #[], ∃ hv : valid 7 w, permutation hv=p :=
  empty_contains_of_windows allWindows p

end ThreeProblems.FCCorePerm
