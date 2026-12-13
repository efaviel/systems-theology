import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Subjects
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Claim00
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Claim01
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment02
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment03
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Transfer04
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment05
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment06
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment07
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment08
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Transfer09
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment10
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment11
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Fragment12

/-! Every surviving twenty-block family has a checked FC subfamily. -/

namespace FCPositive

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem ninePatterns_positive (i : Fin 13) :
    ¬ HasDeficientExtension (maskFamily 9 (ninePatterns i)) := by
  fin_cases i
  · exact Case00.positive
  · exact Case01.positive
  · exact Transfer02.positive
  · exact Transfer03.positive
  · exact Transfer04.positive
  · exact Transfer05.positive
  · exact Transfer06.positive
  · exact Transfer07.positive
  · exact Transfer08.positive
  · exact Transfer09.positive
  · exact Transfer10.positive
  · exact Transfer11.positive
  · exact Transfer12.positive

theorem all_survivors_positive :
    ∀ A ∈ survivors, ¬ HasDeficientExtension (maskFamily 10 A) :=
  survivors_positive ninePatterns_positive

end FCPositive

