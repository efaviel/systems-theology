import DeckLocal.EightAtSeventeenCycleAliases
import DeckLocal.EightAtSeventeenCycleWords

namespace DeckLocal.EightAtSeventeen.Cycle

open DeckLocal.EightAtSeventeen.Cubic Evidence

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem decoder_checked : (compositions 8 7).all (agrees group decode) = true :=
  decode_aliases word score all_words all_assigned

#print axioms decoder_checked

end DeckLocal.EightAtSeventeen.Cycle
