import FCBulk.ConeSevenFoundation
import FCExact.SevenWeights

namespace ThreeProblems.FCBulk.SevenForces

theorem six : FCExact.Seven.SixPositive :=
  fun A hm _ => ConeSevenFoundation.checked A hm

#print axioms six
end ThreeProblems.FCBulk.SevenForces
