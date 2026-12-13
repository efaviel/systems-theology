import DeckParity.FiveDegrees

/-!
Kernel replay on the first 256 nine-event census rows. The two expected sums
were evaluated independently from the triangular masks in the census.
-/

namespace DeckParity.FiveDegrees

private def checksum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => checksum f n + f (FiveRows.get9 n)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000000
set_option profiler.threshold 1
set_option profiler true in
example : checksum (fastD 9) 256 = 27985166844759 := by decide +kernel

set_option profiler true in
example : checksum (fastE 9) 256 = 2769785733535606 := by decide +kernel

end DeckParity.FiveDegrees
