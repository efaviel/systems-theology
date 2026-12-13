import DeckLocal.EightAtSeventeenUniverseRuns

namespace DeckLocal.EightAtSeventeen.Universe

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem ok16384 : run 16384 64 = true := by decide +kernel
private theorem ok16448 : run 16448 64 = true := by decide +kernel
private theorem ok16512 : run 16512 64 = true := by decide +kernel
private theorem ok16576 : run 16576 64 = true := by decide +kernel
private theorem ok16640 : run 16640 64 = true := by decide +kernel
private theorem ok16704 : run 16704 64 = true := by decide +kernel
private theorem ok16768 : run 16768 64 = true := by decide +kernel
private theorem ok16832 : run 16832 64 = true := by decide +kernel
private theorem ok16896 : run 16896 64 = true := by decide +kernel
private theorem ok16960 : run 16960 39 = true := by decide +kernel

theorem range4 (i : ℕ) (lo : 16384 ≤ i) (hi : i < 16999) : rowOK i = true := by
  by_cases h2 : i < 16704
  · by_cases h4 : i < 16512
    · by_cases h6 : i < 16448
      · exact from_run ok16384 (by omega) (by omega)
      · exact from_run ok16448 (by omega) (by omega)
    · by_cases h6 : i < 16576
      · exact from_run ok16512 (by omega) (by omega)
      · by_cases h8 : i < 16640
        · exact from_run ok16576 (by omega) (by omega)
        · exact from_run ok16640 (by omega) (by omega)
  · by_cases h4 : i < 16832
    · by_cases h6 : i < 16768
      · exact from_run ok16704 (by omega) (by omega)
      · exact from_run ok16768 (by omega) (by omega)
    · by_cases h6 : i < 16896
      · exact from_run ok16832 (by omega) (by omega)
      · by_cases h8 : i < 16960
        · exact from_run ok16896 (by omega) (by omega)
        · exact from_run ok16960 (by omega) (by omega)

end DeckLocal.EightAtSeventeen.Universe
