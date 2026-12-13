import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1565
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1565
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1565 (by decide +kernel)
end FCBulk.Priority1565

namespace FCBulk.Priority1618
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1618
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1618 (by decide +kernel)
end FCBulk.Priority1618

namespace FCBulk.Priority1637
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1637
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1637 (by decide +kernel)
end FCBulk.Priority1637

namespace FCBulk.Priority1692
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1692
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1692 (by decide +kernel)
end FCBulk.Priority1692

namespace FCBulk.Priority1993
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1993
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1993 (by decide +kernel)
end FCBulk.Priority1993

namespace ThreeProblems.FCBulk.PriorityPart30
def ids : List Nat := [1565,1618,1637,1692,1993]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart30
