import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Signed
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment04

namespace FCPositive.Transfer04

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem positive : ¬ HasDeficientExtension (maskFamily 9 generators) :=
  transferPositive (w := weights) (group := group) (codes := code) (tables := table) (seed := seed)
    (by decide +kernel) replayed

end FCPositive.Transfer04
