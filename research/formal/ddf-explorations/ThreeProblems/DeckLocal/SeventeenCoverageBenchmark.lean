import DeckLocal.SeventeenCoverageWords

namespace DeckLocal.SeventeenCoverage

set_option maxRecDepth 500000
set_option maxHeartbeats 20000000

theorem lowest_word : wordScore 15 5461 = 1911402 := by decide +kernel
theorem opposite_low_word : wordScore 15 10922 = 1950672 := by decide +kernel
theorem highest_word : wordScore 15 0 = 36722470179112 := by decide +kernel

#print axioms highest_word

end DeckLocal.SeventeenCoverage

