import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0963
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 963
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 963 (by decide +kernel)
end FCBulk.Priority0963

namespace FCBulk.Priority0976
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 976
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 976 (by decide +kernel)
end FCBulk.Priority0976

namespace FCBulk.Priority0987
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 987
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 987 (by decide +kernel)
end FCBulk.Priority0987

namespace FCBulk.Priority0988
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 988
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 988 (by decide +kernel)
end FCBulk.Priority0988

namespace FCBulk.Priority1004
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1004
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1004 (by decide +kernel)
end FCBulk.Priority1004

namespace FCBulk.Priority1009
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1009
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1009 (by decide +kernel)
end FCBulk.Priority1009

namespace FCBulk.Priority1010
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1010
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1010 (by decide +kernel)
end FCBulk.Priority1010

namespace FCBulk.Priority1011
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1011
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1011 (by decide +kernel)
end FCBulk.Priority1011

namespace FCBulk.Priority1014
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1014
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1014 (by decide +kernel)
end FCBulk.Priority1014

namespace ThreeProblems.FCBulk.PriorityPart24
def ids : List Nat := [963,976,987,988,1004,1009,1010,1011,1014]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart24
