import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Semantic
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Run01

namespace FCPositive.Case01

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def code (p : Nat) := group[p]?.getD 0

theorem positive : ¬ HasDeficientExtension (maskFamily 9 generators) :=
  checkedTables (codes := code) (w := weights) (by decide +kernel) replayed

end FCPositive.Case01
