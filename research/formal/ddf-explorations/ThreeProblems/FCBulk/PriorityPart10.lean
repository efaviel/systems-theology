import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0957
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 957
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 957 (by decide +kernel)
end FCBulk.Priority0957

namespace FCBulk.Priority0962
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 962
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 962 (by decide +kernel)
end FCBulk.Priority0962

namespace FCBulk.Priority0964
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 964
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 964 (by decide +kernel)
end FCBulk.Priority0964

namespace FCBulk.Priority0984
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 984
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 984 (by decide +kernel)
end FCBulk.Priority0984

namespace FCBulk.Priority0995
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 995
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 995 (by decide +kernel)
end FCBulk.Priority0995

namespace FCBulk.Priority0998
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 998
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 998 (by decide +kernel)
end FCBulk.Priority0998

namespace FCBulk.Priority0999
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 999
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 999 (by decide +kernel)
end FCBulk.Priority0999

namespace FCBulk.Priority1005
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1005
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1005 (by decide +kernel)
end FCBulk.Priority1005

namespace FCBulk.Priority1025
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1025
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1025 (by decide +kernel)
end FCBulk.Priority1025

namespace ThreeProblems.FCBulk.PriorityPart10
def ids : List Nat := [957,962,964,984,995,998,999,1005,1025]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart10
