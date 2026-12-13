import FCPositive.Subjects
import FCPositive.Claim00
import FCPositive.Claim01
import FCPositive.Fragment02
import FCPositive.Fragment03
import FCPositive.Transfer04
import FCPositive.Fragment05
import FCPositive.Fragment06
import FCPositive.Fragment07
import FCPositive.Fragment08
import FCPositive.Transfer09
import FCPositive.Fragment10
import FCPositive.Fragment11
import FCPositive.Fragment12

/-! Every surviving twenty-block family has a checked FC subfamily. -/

namespace FCPositive

open ThreeProblems.FCDual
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

#print axioms all_survivors_positive

end FCPositive

