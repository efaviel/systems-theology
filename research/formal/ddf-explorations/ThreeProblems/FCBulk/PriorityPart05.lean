import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0582
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 582
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 582 (by decide +kernel)
end FCBulk.Priority0582

namespace FCBulk.Priority0584
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 584
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 584 (by decide +kernel)
end FCBulk.Priority0584

namespace FCBulk.Priority0585
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 585
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 585 (by decide +kernel)
end FCBulk.Priority0585

namespace FCBulk.Priority0599
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 599
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 599 (by decide +kernel)
end FCBulk.Priority0599

namespace FCBulk.Priority0610
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 610
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 610 (by decide +kernel)
end FCBulk.Priority0610

namespace FCBulk.Priority0616
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 616
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 616 (by decide +kernel)
end FCBulk.Priority0616

namespace FCBulk.Priority0620
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 620
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 620 (by decide +kernel)
end FCBulk.Priority0620

namespace FCBulk.Priority0621
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 621
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 621 (by decide +kernel)
end FCBulk.Priority0621

namespace FCBulk.Priority0622
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 622
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 622 (by decide +kernel)
end FCBulk.Priority0622

namespace ThreeProblems.FCBulk.PriorityPart05
def ids : List Nat := [582,584,585,599,610,616,620,621,622]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart05
