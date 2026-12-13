import FCBulk.ConeRadix
import FCBulk.ConeRegistry
import FCDual.WeightCase0001
import FCBulk.SevenRows00
import FCBulk.RegularRows
import FCBulk.EightLargest
import FCDual.WeightCase1284

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace ThreeProblems.FCBulk.ConePriorProofs
def ids : List Nat := [1,344,1165,1239,1283,1284]
theorem checked : goodSources ids :=
  (addSource _root_.FCDual.WeightCase0001.positive
    (addSource _root_.FCBulk.Checked0344.positive
    (addSource _root_.FCBulk.Checked1165.positive
    (addSource _root_.FCBulk.Checked1239.positive
    (addSource _root_.FCBulk.Checked1283.positive
    (addSource _root_.FCDual.WeightCase1284.positive
    noSources))))))
#print axioms checked
end ThreeProblems.FCBulk.ConePriorProofs
