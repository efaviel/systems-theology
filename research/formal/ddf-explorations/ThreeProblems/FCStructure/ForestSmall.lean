import FCStructure.PriceBarrierLocal

/-! Kernel-checked strictly deficient tests for the loose triple components. -/

namespace ThreeProblems.FCStructure.ForestSmall

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual (maskFamily)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def oneTriple := maskFamily 3 [7]
def twoTriples := maskFamily 5 [7,25]
def triplePath := maskFamily 7 [13,19,98]

theorem oneTriple_separator : HasStrictSeparator oneTriple :=
  ⟨3, cutTest oneTriple, ![1,1,1], cut_stable _, by decide +kernel⟩

theorem twoTriples_separator : HasStrictSeparator twoTriples :=
  ⟨5, cutTest twoTriples, ![2,1,1,1,1], cut_stable _, by decide +kernel⟩

theorem triplePath_separator : HasStrictSeparator triplePath :=
  ⟨7, cutTest triplePath, ![5,5,2,2,3,2,2], cut_stable _, by decide +kernel⟩

#print axioms oneTriple_separator
#print axioms twoTriples_separator
#print axioms triplePath_separator

end ThreeProblems.FCStructure.ForestSmall
