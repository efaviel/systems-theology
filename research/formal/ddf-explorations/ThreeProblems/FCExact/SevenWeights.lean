import FCBulk.SevenFive
import FCBulk.SevenCard7
import FCBulk.SevenCard10

/-! The ten-, seven- and five-block positive rows are already certified. -/

namespace ThreeProblems.FCExact.Seven

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def SixPositive : Prop := ∀ r∈positive, r.length=6 → ¬HasDeficientExtension (unpack 7 r)

theorem all_of_six (six : SixPositive) : ∀ r∈positive, ¬HasDeficientExtension (unpack 7 r) := by
  have sizes : positive.toList.all (fun r => decide (r.length=5 ∨ r.length=6 ∨ r.length=7 ∨ r.length=10)) := by
    decide +kernel
  intro r hr
  rcases of_decide_eq_true (List.all_eq_true.mp sizes r (by simpa using hr)) with h|h|h|h
  · exact ThreeProblems.FCBulk.seven_five_checked r hr h
  · exact six r hr h
  · exact ThreeProblems.FCBulk.seven_7_checked r hr h
  · exact ThreeProblems.FCBulk.seven_10_checked r hr h

#print axioms all_of_six

end ThreeProblems.FCExact.Seven
