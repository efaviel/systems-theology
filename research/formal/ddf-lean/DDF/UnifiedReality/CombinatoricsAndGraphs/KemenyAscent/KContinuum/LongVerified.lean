import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongCharge
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongLower
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongUpper

/-!
# Verified per-zero inequality for a long initial one-run

The rank K is allowed to vary from the upper median to q. Only the
inequalities 2 ≤ K ≤ q and q ≤ 2K-2 are used. The coefficients of
both endpoint polynomials were checked by the Lean kernel.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

theorem longTrials_verified : LongTrials := by
  intro k x w v c e hk hx hw hv hc he
  exact ⟨longLower k x w v c e hk hx hw hv hc he, longUpper k x w v c e hk hx hw hv hc he⟩

theorem long_gap_charge (R q K j S : ℚ) (g : Gap)
    (hK : 2 ≤ K) (hq : q ≤ 2*K-2) (hr : K ≤ g.r) (hrq : g.r ≤ q)
    (hR : 3*q ≤ R) (hy : R+1 ≤ g.h) (he : g.h+1 ≤ j+K)
    (hp : tri (R+1-g.r-1) ≤ g.p)
    (hp' : g.p ≤ tri (R+1-g.r-1)+(g.h-(R+1))*(q-g.r))
    (hs : g.p + g.r*gapPos g + tri g.r + K*(j+K-g.h-1) ≤ S) :
    let Q := R+1
    let H := j+K
    let y := g.h
    let h := q-K
    let c := y-Q
    let e := H-y-1
    let C := j*(Q-q+1)/(q*Q*(Q+1))
    Q*(5*e-c)/2-(Q-4*q)*H*h/q-Q*y*h*(e+1)/(q*(q-1)) ≤
      y*(y+1)*(gapCorrection S j g - charge Q H K C g) :=
  long_gap_charge_of_trials longTrials_verified R q K j S g hK hq hr hrq hR hy he hp hp' hs

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
