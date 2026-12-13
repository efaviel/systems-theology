import DeckFour.FiveVisit
import DeckFour.FiveData9
import DeckFour.FiveSection

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def checkRow9 (i : Nat) :=
  checked 8 (FiveRows.get8 i) 183231 FiveRows.get9 perms9 (certs9 i)

end FiveCover
