import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0724
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 724
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 724 (by decide +kernel)
end FCBulk.Priority0724

namespace FCBulk.Priority0732
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 732
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 732 (by decide +kernel)
end FCBulk.Priority0732

namespace FCBulk.Priority0747
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 747
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 747 (by decide +kernel)
end FCBulk.Priority0747

namespace FCBulk.Priority0749
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 749
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 749 (by decide +kernel)
end FCBulk.Priority0749

namespace FCBulk.Priority0752
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 752
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 752 (by decide +kernel)
end FCBulk.Priority0752

namespace FCBulk.Priority0769
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 769
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 769 (by decide +kernel)
end FCBulk.Priority0769

namespace FCBulk.Priority0774
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 774
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 774 (by decide +kernel)
end FCBulk.Priority0774

namespace FCBulk.Priority0776
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 776
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 776 (by decide +kernel)
end FCBulk.Priority0776

namespace FCBulk.Priority0779
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 779
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 779 (by decide +kernel)
end FCBulk.Priority0779

namespace ThreeProblems.FCBulk.PriorityPart07
def ids : List Nat := [724,732,747,749,752,769,774,776,779]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart07
