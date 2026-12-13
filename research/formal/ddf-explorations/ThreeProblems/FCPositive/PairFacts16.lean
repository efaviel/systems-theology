import FCPositive.PairData
import FCPositive.PairModel

namespace FCPositive.Paired

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem genuine192 : Genuine mark192 := by
  constructor <;> decide +kernel

theorem pair192 : ∀ j : Fin 198, checkPair mark192 (root j) = true := by
  decide +kernel

theorem genuine193 : Genuine mark193 := by
  constructor <;> decide +kernel

theorem pair193 : ∀ j : Fin 198, checkPair mark193 (root j) = true := by
  decide +kernel

theorem genuine194 : Genuine mark194 := by
  constructor <;> decide +kernel

theorem pair194 : ∀ j : Fin 198, checkPair mark194 (root j) = true := by
  decide +kernel

theorem genuine195 : Genuine mark195 := by
  constructor <;> decide +kernel

theorem pair195 : ∀ j : Fin 198, checkPair mark195 (root j) = true := by
  decide +kernel

theorem genuine196 : Genuine mark196 := by
  constructor <;> decide +kernel

theorem pair196 : ∀ j : Fin 198, checkPair mark196 (root j) = true := by
  decide +kernel

theorem genuine197 : Genuine mark197 := by
  constructor <;> decide +kernel

theorem pair197 : ∀ j : Fin 198, checkPair mark197 (root j) = true := by
  decide +kernel

end FCPositive.Paired
