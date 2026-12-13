import FCExact.WideHer10
import FCExact.WideHer11
import FCExact.WideHer12
import FCExact.WeakAnchors

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem ten_of_wide (seed : Covers 8 9 rows) : Covers 8 10 layer10.toList :=
  L10.next (by simpa [layer9] using seed)

theorem eleven_of_wide (seed : Covers 8 9 rows) : Covers 8 11 layer11.toList :=
  L11.next (ten_of_wide seed)

theorem twelve_of_wide (seed : Covers 8 9 rows) : Covers 8 12 residual8 := by
  have same : layer12.toList=residual8 := by decide +kernel
  rw [←same]
  exact L12.next (eleven_of_wide seed)

theorem exact_of_wide (seed : Covers 8 9 rows) : fcFour 8=12 :=
  eight_of_residual (twelve_of_wide seed)

#print axioms exact_of_wide

end ThreeProblems.FCExact.Weak
