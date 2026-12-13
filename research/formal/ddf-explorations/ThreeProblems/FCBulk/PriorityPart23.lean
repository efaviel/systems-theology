import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0892
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 892
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 892 (by decide +kernel)
end FCBulk.Priority0892

namespace FCBulk.Priority0897
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 897
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 897 (by decide +kernel)
end FCBulk.Priority0897

namespace FCBulk.Priority0899
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 899
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 899 (by decide +kernel)
end FCBulk.Priority0899

namespace FCBulk.Priority0907
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 907
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 907 (by decide +kernel)
end FCBulk.Priority0907

namespace FCBulk.Priority0910
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 910
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 910 (by decide +kernel)
end FCBulk.Priority0910

namespace FCBulk.Priority0926
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 926
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 926 (by decide +kernel)
end FCBulk.Priority0926

namespace FCBulk.Priority0935
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 935
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 935 (by decide +kernel)
end FCBulk.Priority0935

namespace FCBulk.Priority0955
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 955
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 955 (by decide +kernel)
end FCBulk.Priority0955

namespace FCBulk.Priority0958
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 958
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 958 (by decide +kernel)
end FCBulk.Priority0958

namespace ThreeProblems.FCBulk.PriorityPart23
def ids : List Nat := [892,897,899,907,910,926,935,955,958]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart23
