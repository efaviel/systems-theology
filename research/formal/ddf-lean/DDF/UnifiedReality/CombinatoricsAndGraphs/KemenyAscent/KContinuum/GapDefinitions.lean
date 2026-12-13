import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianGain

/-!
# Polynomial verification for an earlier zero

The scale d permits a homogeneous interpolation in Q. At d = 1,
the expression is the local correction minus the required charge,
multiplied by the positive denominator
5 q r (r-1) (y-1) y (y+1).
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def strongRate (R q j : ℚ) : ℚ :=
  4*j/(5*q*(R+1))

def gapPoly (Q q y r K e P d : ℚ) : ℚ :=
  let z := y-r*d
  let H := y+(1+e)*d
  let j := H-K*d
  let M := z*(z-d)/2-P
  let U := r*z + (tri r + K*e)*d
  let coef := (2*K*e+2*K*r-2*e*r+r^2-3*r)*y +
    (4*K*e*r-2*K*e+2*K*r-2*e*r+2*r^3+r^2-5*r)*d
  let gain := P*coef + (r-1)*(2*j*(U+r*(r+1)*d)*(y-d) +
    r^2/2*((3*r+1)*y-(2*r^2+r+1)*d)*d^2)
  let fee := (Q*H/2+(2*y+2*d+K*d)*z)*(y-d)-2*(y+(K+1)*d)*M
  5*q*(gain - r*(r-1)*fee) -
    4*r^2*(r-1)*(y-d)*j*H

def trial (x w c u v e parity endpoint : ℚ) : ℚ :=
  let K := x+w+parity
  let r := K+x
  let q := r+w
  let d := u+v
  let Q := (q+2)*u+(3*q+1)*v
  let y := Q+c*d
  let P := (Q-r*d)*(Q-(r+1)*d)/2+endpoint*c*w*d^2
  gapPoly Q q y r K e P d

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum


