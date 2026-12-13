import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0461
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 461
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 461 (by decide +kernel)
end FCBulk.Priority0461

namespace FCBulk.Priority0464
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 464
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 464 (by decide +kernel)
end FCBulk.Priority0464

namespace FCBulk.Priority0466
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 466
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 466 (by decide +kernel)
end FCBulk.Priority0466

namespace FCBulk.Priority0471
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 471
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 471 (by decide +kernel)
end FCBulk.Priority0471

namespace FCBulk.Priority0472
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 472
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 472 (by decide +kernel)
end FCBulk.Priority0472

namespace FCBulk.Priority0480
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 480
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 480 (by decide +kernel)
end FCBulk.Priority0480

namespace FCBulk.Priority0483
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 483
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 483 (by decide +kernel)
end FCBulk.Priority0483

namespace FCBulk.Priority0484
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 484
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 484 (by decide +kernel)
end FCBulk.Priority0484

namespace FCBulk.Priority0485
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 485
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 485 (by decide +kernel)
end FCBulk.Priority0485

namespace ThreeProblems.FCBulk.PriorityPart02
def ids : List Nat := [461,464,466,471,472,480,483,484,485]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart02
