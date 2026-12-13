import FCSearch.Augment

/-! Decomposition by the two final marked points, in ascending order of their labels. -/

namespace ThreeProblems.FCDeletePair

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCSearch.Augment

/-- The four entries omit both marks, contain just 7, contain just 8, or contain both. -/
def pairFamily (C Y X W : Family (Fin 7)) : Family (Fin 9) :=
  restore (restore C Y) (restore X W)

end ThreeProblems.FCDeletePair
