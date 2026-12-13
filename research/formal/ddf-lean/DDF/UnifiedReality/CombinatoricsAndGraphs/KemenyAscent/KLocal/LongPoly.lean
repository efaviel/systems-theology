import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Median

/-!
# Denominator-cleared certificate for the long-run slope

The variables are K-2-h, h, Q-3q-1 and G-1. After this substitution
each coefficient of the cleared numerator is nonnegative.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

def longPoly (Q q K G : ℚ) : ℚ :=
  let h := q-K
  let H := Q+G
  let j := H-K
  let Z := (K-1)*(H-1)*H*q*Q*(q-1)*(Q-1)*(Q+1)
  let A := (Q-K-1)*(Q-K)*q*Q*(q-1)*(Q-1)*(Q+1)
  let B := 2*j*G*(K-1)*(H-1)*(q-1)*(Q-1)*(Q+1)
  let C := (Q-q-1)*(Q-q)*G*(q*Q*H-(q-1)*(Q-1)*(H-1))*(K-1)*(Q+1)
  let D := j*(Q-q+1)*(K-1)*(H-1)*H*(q-1)*(Q-1)
  4*q^2*H*(A+B+C-D) - Z*Q*(2*h+2*G+1)

theorem long_poly_pos (k h v g : ℚ) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hv : 0 ≤ v) (hg : 0 ≤ g) :
    let K := k+h+2
    let q := K+h
    0 ≤ longPoly (3*q+1+v) q K (g+1) := by
  dsimp only [longPoly]
  ring_nf
  positivity

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
