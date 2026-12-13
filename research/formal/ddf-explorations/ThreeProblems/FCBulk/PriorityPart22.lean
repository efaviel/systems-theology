import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0856
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 856
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 856 (by decide +kernel)
end FCBulk.Priority0856

namespace FCBulk.Priority0861
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 861
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 861 (by decide +kernel)
end FCBulk.Priority0861

namespace FCBulk.Priority0862
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 862
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 862 (by decide +kernel)
end FCBulk.Priority0862

namespace FCBulk.Priority0865
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 865
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 865 (by decide +kernel)
end FCBulk.Priority0865

namespace FCBulk.Priority0868
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 868
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 868 (by decide +kernel)
end FCBulk.Priority0868

namespace FCBulk.Priority0869
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 869
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 869 (by decide +kernel)
end FCBulk.Priority0869

namespace FCBulk.Priority0873
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 873
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 873 (by decide +kernel)
end FCBulk.Priority0873

namespace FCBulk.Priority0886
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 886
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 886 (by decide +kernel)
end FCBulk.Priority0886

namespace FCBulk.Priority0887
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 887
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 887 (by decide +kernel)
end FCBulk.Priority0887

namespace ThreeProblems.FCBulk.PriorityPart22
def ids : List Nat := [856,861,862,865,868,869,873,886,887]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart22
