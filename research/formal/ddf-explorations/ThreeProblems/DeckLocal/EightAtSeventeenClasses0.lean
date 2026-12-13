import DeckLocal.EightAtSeventeenPackets

namespace DeckLocal.EightAtSeventeen.Packets

set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

def rows0_0 : List Packet := [
  ⟨110,6493320,7,1745443,[16434824,16201857]⟩,
  ⟨122,6591562,7,218785,[16434824,16205000]⟩,
  ⟨139,6625344,7,1743056,[16434824,16205000]⟩,
  ⟨146,6853714,7,219289,[16434824,16197384]⟩,
  ⟨167,10588296,7,254746,[16434824,14571088]⟩,
  ⟨193,10783816,7,218890,[16434824,12306000]⟩,
  ⟨194,10784136,7,219338,[16434824,12306000]⟩,
  ⟨219,12759232,7,780357,[16434824,14599809]⟩]
private theorem rows0_0_accepted : rows0_0.all accepted = true := by decide +kernel

def batch0 : List Packet := rows0_0
theorem batch0_accepted : batch0.all accepted = true := by
  exact rows0_0_accepted

end DeckLocal.EightAtSeventeen.Packets
