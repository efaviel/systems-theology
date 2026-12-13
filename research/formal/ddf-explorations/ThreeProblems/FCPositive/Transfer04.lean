import FCPositive.Signed
import FCPositive.Fragment04

namespace FCPositive.Transfer04

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem positive : ¬ HasDeficientExtension (maskFamily 9 generators) :=
  transferPositive (w := weights) (group := group) (codes := code) (tables := table) (seed := seed)
    (by decide +kernel) replayed

#print axioms positive

end FCPositive.Transfer04
