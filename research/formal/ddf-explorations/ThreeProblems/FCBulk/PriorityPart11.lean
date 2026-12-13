import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1026
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1026
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1026 (by decide +kernel)
end FCBulk.Priority1026

namespace FCBulk.Priority1032
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1032
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1032 (by decide +kernel)
end FCBulk.Priority1032

namespace FCBulk.Priority1042
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1042
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1042 (by decide +kernel)
end FCBulk.Priority1042

namespace FCBulk.Priority1045
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1045
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1045 (by decide +kernel)
end FCBulk.Priority1045

namespace FCBulk.Priority1064
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1064
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1064 (by decide +kernel)
end FCBulk.Priority1064

namespace FCBulk.Priority1077
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1077
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1077 (by decide +kernel)
end FCBulk.Priority1077

namespace FCBulk.Priority1078
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1078
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1078 (by decide +kernel)
end FCBulk.Priority1078

namespace FCBulk.Priority1083
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1083
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1083 (by decide +kernel)
end FCBulk.Priority1083

namespace FCBulk.Priority1084
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1084
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1084 (by decide +kernel)
end FCBulk.Priority1084

namespace ThreeProblems.FCBulk.PriorityPart11
def ids : List Nat := [1026,1032,1042,1045,1064,1077,1078,1083,1084]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart11
