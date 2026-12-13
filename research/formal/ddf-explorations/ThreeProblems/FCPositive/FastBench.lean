import FCPositive.FastReplay
import FCPositive.Run01

namespace FCPositive.Case01

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem paged_replay :
    Fast.check data action tree {} indexes {} budget = true := by decide +kernel

end FCPositive.Case01

