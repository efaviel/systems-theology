import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianQuartic

/-! # Denominator clearing at the first gap of a median comparison -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def scale (R q : ℚ) : ℚ := 10*q*(q-1)*R*(R+1)*(R+2)

def frontNum (R q j : ℚ) : ℚ :=
  10*((R-q)*(R+1-q))*(R+2*q) + 2*(q-1)*R*(5*q-R+8)*j

def mainNum (R q K H j : ℚ) : ℚ :=
  let Q := R+1
  let X := R+2
  let T := R*Q
  let P := (R-q)*(Q-q)
  5*q*X*(P*T-(P-q*(q-1))^2) + 5*(q-1)*R*(-P*T+(P-q*(q+1))^2) -
    10*q*(q-1)*R*(2*Q+2+K)*(Q-q) +
    (-10*q*X*P+10*q*(q-1)*R*Q)*j - 5*q*(q-1)*R*Q*H - 8*q*(q-1)*R*j*H

private theorem front_num_aux (R q j : ℚ) (hR : 0 < R) (hq : 1 < q) :
    scale R q * (j*(5*q-R-2)/(5*q*(R+1)*(R+2)) +
       correctionSlope j (medFirst R q)) = frontNum R q j := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  dsimp only [medFirst,correctionSlope,tri,scale,frontNum]
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem front_num (R q K G : ℚ) (hR : 0 < R) (hq : 1 < q) :
    scale R q * medFront R q K G = frontNum R q (R+1+G-K) :=
  front_num_aux R q _ hR hq

private theorem main_num_aux (R q K H j U : ℚ) (hR : 0 < R) (hq : 1 < q) :
    scale R q * (-(j*(R+q+2)/((R+1)*(R+2))) +
      j*(5*q-R-2)/(5*q*(R+1)*(R+2))*U + gapCorrection (tri R+U) j (medFirst R q) -
      charge (R+1) H K (strongRate R q j) (medFirst R q)) =
    mainNum R q K H j + frontNum R q j * U := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  dsimp only [medFirst, gapCorrection, zeroTerm, charge, strongRate, missing, gapPos, tri,
    scale, frontNum, mainNum]
  simp only [add_sub_cancel_right, sub_add_cancel]
  field_simp
  ring

theorem main_num (R q K G U : ℚ) (hR : 0 < R) (hq : 1 < q) :
    let Q := R+1
    let H := Q+G
    let j := H-K
    scale R q * medMain R q K G U = scale R q * ((-j)*K/(H*(H-1))) +
      mainNum R q K H j + frontNum R q j * U := by
  dsimp only [medMain, medCredit]
  linear_combination main_num_aux R q K _ _ U hR hq

theorem back_num (R q K G : ℚ) (hR : 0 < R) (hq : 1 < q)
    (hK : 1 < K) (hg : 1 ≤ G) :
    let H := R+1+G
    let j := H-K
    scale R q * (K-1) * H * (R+G) * medBack R q K G =
      scale R q * ((R-K)*(R-K+1)) + 20*(q-1)*R*(R+2)*(K-1)*j*G*(R+G) -
      10*(q-1)*R*(R-q+2)*(K-1)*j*H*(R+G) := by
  have hq0 : 0 < q := by linarith
  have hK1 : 0 < K-1 := by linarith
  have hH : 0 < R+1+G := by linarith
  have hY : 0 < R+G := by linarith
  dsimp only [medBack, scale]
  rw [show R+1+G-1 = R+G by ring]
  field_simp
  ring

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median
