import DeckFour.FiveBatch9_0
import DeckFour.FiveBatch9_1
import DeckFour.FiveBatch9_2
import DeckFour.FiveBatch9_3
import DeckFour.FiveBatch9_4
import DeckFour.FiveBatch9_5
import DeckFour.FiveBatch9_6
import DeckFour.FiveBatch9_7
import DeckFour.FiveBatch9_8

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem allRows9 : Section checkRow9 0 16999 :=
  (combine_sections (combine_sections (combine_sections range_9_0 range_9_1) (combine_sections range_9_2 range_9_3)) (combine_sections (combine_sections range_9_4 range_9_5) (combine_sections range_9_6 (combine_sections range_9_7 range_9_8))))

end FiveCover
