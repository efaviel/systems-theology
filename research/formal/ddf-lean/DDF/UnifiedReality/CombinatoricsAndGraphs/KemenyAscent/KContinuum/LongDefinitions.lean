import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.ChargeBound

/-!
# Local polynomial for a variable rank after a long initial run

For Q = R+1 and H = j+K, write y for the coordinate of an earlier
zero and e = H-y-1. The comparison uses the initial insertion rate
exactly. Its residual can have either sign. Clearing denominators after
subtracting the required lower bound leaves the polynomial below.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

def longPoly (Q q y r K e P : ℚ) : ℚ :=
  let H := y+1+e
  let j := H-K
  let h := q-K
  let c := y-Q
  (Q+1)*(q-1)*gapPoly Q q y r K e P 1 -
    j*H*r^2*(r-1)*(y-1)*(Q-5*q+1)*(q-1) -
    5*r*(r-1)*(y-1)*(Q+1)*
    (q*(q-1)*Q*(5*e-c)/2 - (Q-4*q)*H*h*(q-1) - Q*y*h*(e+1))

def longTrial (k x w v c e endpoint : ℚ) : ℚ :=
  let K := k+x+w+2
  let r := K+x
  let q := r+w
  let Q := 3*q+1+v
  let y := Q+c
  longPoly Q q y r K e (tri (Q-r-1) + endpoint*c*w)

def LongTrials : Prop :=
  ∀ k x w v c e : ℚ, 0 ≤ k → 0 ≤ x → 0 ≤ w → 0 ≤ v → 0 ≤ c → 0 ≤ e →
    0 ≤ longTrial k x w v c e 0 ∧ 0 ≤ longTrial k x w v c e 1

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
