import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.EndpointCore
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongBound

/-!
# Positive outer endpoints for the variable deletion rank
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

theorem endpoint_one (t R q h : ℚ)
    (ht : 30 ≤ t) (hR : 900 ≤ R) (hq : 2 ≤ q) (hqr : 3*q ≤ R)
    (hh : 0 ≤ h) (hhi : h ≤ 7*q^2/(R*t)) (hlo : 7*q^2/(R*t) ≤ h+3/2) :
    0 < roughBound R q h 1 (R*t/2) :=
  endpoint_one_scalar t R q h ht hR hq hqr hh hhi hlo

theorem endpoint_twoR (t R q h : ℚ)
    (ht : 30 ≤ t) (hR : 900 ≤ R) (hq : 2 ≤ q) (hqr : 3*q ≤ R)
    (hh : 0 ≤ h) (hhi : h ≤ 7*q^2/(R*t)) (hq32 : h=0 ∨ 32 ≤ q) :
    0 < roughBound R q h (2*R) (R*t/2) :=
  endpoint_twoR_scalar t R q h ht hR hq hqr hh hhi hq32

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
