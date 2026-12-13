import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1091
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1091
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1091 (by decide +kernel)
end FCBulk.Priority1091

namespace FCBulk.Priority1092
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1092
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1092 (by decide +kernel)
end FCBulk.Priority1092

namespace FCBulk.Priority1097
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1097
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1097 (by decide +kernel)
end FCBulk.Priority1097

namespace FCBulk.Priority1099
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1099
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1099 (by decide +kernel)
end FCBulk.Priority1099

namespace FCBulk.Priority1111
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1111
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1111 (by decide +kernel)
end FCBulk.Priority1111

namespace FCBulk.Priority1114
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1114
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1114 (by decide +kernel)
end FCBulk.Priority1114

namespace FCBulk.Priority1118
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1118
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1118 (by decide +kernel)
end FCBulk.Priority1118

namespace FCBulk.Priority1121
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1121
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1121 (by decide +kernel)
end FCBulk.Priority1121

namespace FCBulk.Priority1139
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1139
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1139 (by decide +kernel)
end FCBulk.Priority1139

namespace ThreeProblems.FCBulk.PriorityPart12
def ids : List Nat := [1091,1092,1097,1099,1111,1114,1118,1121,1139]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart12
