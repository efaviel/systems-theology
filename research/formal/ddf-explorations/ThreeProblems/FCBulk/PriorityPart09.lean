import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0918
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 918
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 918 (by decide +kernel)
end FCBulk.Priority0918

namespace FCBulk.Priority0919
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 919
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 919 (by decide +kernel)
end FCBulk.Priority0919

namespace FCBulk.Priority0932
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 932
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 932 (by decide +kernel)
end FCBulk.Priority0932

namespace FCBulk.Priority0939
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 939
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 939 (by decide +kernel)
end FCBulk.Priority0939

namespace FCBulk.Priority0943
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 943
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 943 (by decide +kernel)
end FCBulk.Priority0943

namespace FCBulk.Priority0944
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 944
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 944 (by decide +kernel)
end FCBulk.Priority0944

namespace FCBulk.Priority0951
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 951
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 951 (by decide +kernel)
end FCBulk.Priority0951

namespace FCBulk.Priority0952
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 952
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 952 (by decide +kernel)
end FCBulk.Priority0952

namespace FCBulk.Priority0956
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 956
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 956 (by decide +kernel)
end FCBulk.Priority0956

namespace ThreeProblems.FCBulk.PriorityPart09
def ids : List Nat := [918,919,932,939,943,944,951,952,956]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart09
