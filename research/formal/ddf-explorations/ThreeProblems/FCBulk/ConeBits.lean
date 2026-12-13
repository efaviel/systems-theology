import FCBulk.ConeOrder
import FCDual.Tree

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual.Residual

def rowsIncluded (wanted available : List Nat) : Bool :=
  (maskOf wanted &&& maskOf available) == maskOf wanted

theorem maskedSources {available wanted : List Nat} (h : goodSources available)
    (ok : rowsIncluded wanted available = true) : goodSources wanted := by
  intro i hi
  apply h i
  apply (maskOf_bit available i).mp
  have present := (maskOf_bit wanted i).mpr hi
  have equality : maskOf wanted &&& maskOf available = maskOf wanted := beq_iff_eq.mp ok
  have tested := congrArg (fun u : Nat => u.testBit i) equality
  simpa only [Nat.testBit_and,present,Bool.true_and] using tested

end ThreeProblems.FCBulk
