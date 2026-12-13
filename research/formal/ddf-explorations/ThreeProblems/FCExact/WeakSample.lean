import FCExact.WeakSeed
import FCSeedEight.Marked6_020

/-! Reuse of published packet evidence for the widened boundary. -/

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact ThreeProblems.FCSeedEight

theorem widened53 (b7 : Bad7) (b8 : LowPositive) :
    SmallCoverage.Row 9 3 codes ((Seven.keep6[53]?).getD []) :=
  packet_row Bounded.evidence6_53 b7 b8

theorem widened54 (b7 : Bad7) (b8 : LowPositive) :
    SmallCoverage.Row 9 3 codes ((Seven.keep6[54]?).getD []) :=
  packet_row Bounded.evidence6_54 b7 b8

#print axioms widened53

end ThreeProblems.FCExact.Weak
