import DeckFour.FiveVisit
import DeckFour.FiveData8
import DeckFour.FiveSection

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def checkRow8 (i : Nat) :=
  checked 7 (FiveRows.get7 i) 16999 FiveRows.get8 perms8 (certs8 i)

end FiveCover
