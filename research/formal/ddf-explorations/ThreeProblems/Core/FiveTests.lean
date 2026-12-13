import Core.FivePrefix
import Core.FiveLookup
import Core.FiveOrderRows8
import Core.FiveOrderRows9
import DeckParity.FiveDegrees
import DeckGraphs.FivePairDef

namespace ThreeProblems.FiveOrder

open DeckParity.FiveDegrees
open ThreeProblems.FiveLookup

def test8 := ThreeProblems.FivePrefix.rowOK 16999 FiveRows.get8 sorted8 rank8 record8
  (fastDegree 4 8) (fastE 8) (DeckGraphs.fastP 8) (fastW 8)
def test9 := ThreeProblems.FivePrefix.rowOK 183231 FiveRows.get9 sorted9 rank9 record9
  (fastDegree 4 9) (fastE 9) (DeckGraphs.fastP 9) (fastW 9)

end ThreeProblems.FiveOrder
