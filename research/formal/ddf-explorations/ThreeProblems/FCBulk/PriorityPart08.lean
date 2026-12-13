import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0793
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 793
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 793 (by decide +kernel)
end FCBulk.Priority0793

namespace FCBulk.Priority0825
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 825
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 825 (by decide +kernel)
end FCBulk.Priority0825

namespace FCBulk.Priority0841
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 841
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 841 (by decide +kernel)
end FCBulk.Priority0841

namespace FCBulk.Priority0846
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 846
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 846 (by decide +kernel)
end FCBulk.Priority0846

namespace FCBulk.Priority0851
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 851
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 851 (by decide +kernel)
end FCBulk.Priority0851

namespace FCBulk.Priority0879
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 879
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 879 (by decide +kernel)
end FCBulk.Priority0879

namespace FCBulk.Priority0883
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 883
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 883 (by decide +kernel)
end FCBulk.Priority0883

namespace FCBulk.Priority0891
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 891
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 891 (by decide +kernel)
end FCBulk.Priority0891

namespace FCBulk.Priority0894
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 894
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 894 (by decide +kernel)
end FCBulk.Priority0894

namespace ThreeProblems.FCBulk.PriorityPart08
def ids : List Nat := [793,825,841,846,851,879,883,891,894]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart08
