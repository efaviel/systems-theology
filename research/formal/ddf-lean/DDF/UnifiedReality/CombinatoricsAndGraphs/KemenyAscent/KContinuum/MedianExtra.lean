import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianExceptions

/-!
# The second zero at the 54 exceptional triples

Each triple has at most five admissible ranks for its second zero. The
kernel evaluates the rational inequalities at all 169 choices of rank.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

private def extraTest (x : ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  let (R, q, G) := x
  decide (r < medRank q) ||
    decide (0 < medBound R q (medRank q) G (medCut R) +
      max (medSecond R q (medRank q) G r) 0)

private def extraRow (x : ℕ × ℕ × ℕ) : Bool :=
  (List.range (x.2.1 + 1)).all (extraTest x)

private theorem checked : medianExceptions.all extraRow = true := by decide +kernel

theorem med_exception (R q G r : ℕ) (hex : (R, q, G) ∈ medianExceptions)
    (hr : medRank q ≤ r) (hs : r ≤ q) :
    0 < medBound R q (medRank q) G (medCut R) +
      max (medSecond R q (medRank q) G r) 0 := by
  have hrow := List.all_eq_true.mp checked (R, q, G) hex
  have hh : r ∈ List.range (q + 1) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hrow r hh
  simpa only [extraTest, decide_eq_false (not_lt.mpr hr), Bool.false_or, decide_eq_true_eq] using h

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
