import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1023
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1023
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1023 (by decide +kernel)
end FCBulk.Priority1023

namespace FCBulk.Priority1029
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1029
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1029 (by decide +kernel)
end FCBulk.Priority1029

namespace FCBulk.Priority1054
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1054
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1054 (by decide +kernel)
end FCBulk.Priority1054

namespace FCBulk.Priority1055
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1055
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1055 (by decide +kernel)
end FCBulk.Priority1055

namespace FCBulk.Priority1072
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1072
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1072 (by decide +kernel)
end FCBulk.Priority1072

namespace FCBulk.Priority1086
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1086
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1086 (by decide +kernel)
end FCBulk.Priority1086

namespace FCBulk.Priority1093
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1093
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1093 (by decide +kernel)
end FCBulk.Priority1093

namespace FCBulk.Priority1103
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1103
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1103 (by decide +kernel)
end FCBulk.Priority1103

namespace FCBulk.Priority1107
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1107
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1107 (by decide +kernel)
end FCBulk.Priority1107

namespace ThreeProblems.FCBulk.PriorityPart25
def ids : List Nat := [1023,1029,1054,1055,1072,1086,1093,1103,1107]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart25
