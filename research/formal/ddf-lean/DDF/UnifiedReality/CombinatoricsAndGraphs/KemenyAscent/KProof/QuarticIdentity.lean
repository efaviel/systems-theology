import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Quartic
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongRank

/-!
# Clearing denominators in the quartic certificate

The factor is M times H times (H - 1), with H = R + 1 + G. Using
independent symbols for the factors in the first two identities keeps
the polynomial expansion small. The final comparison allows either
branch of the positive part, or any other valid lower bound.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem expand_quartic (R Q K J q D w G M A B C a b c d : ℚ) :
    let Y := Q*R
    let X := Q+R
    let L3 := w*(b-d)
    let L2 := w*(b*(J+R)+c*(q*Q-(q-1)*R)-d*(X+J))
    let L1 := w*(b*J*R+c*(q*Q*Q-(q-1)*R*R)-d*(Y+J*X))
    let L0 := w*(a-d*J*Y)
    eval ⟨-B-q*L3, M-A-B*(X+1)-C+D*L3-q*L2,
      M*(R-1)-A*X-B*(Y+X)-C*(X+J)+D*L2-q*L1,
      -M*R-(A+B)*Y-M*K-C*(Y+J*X)+D*L1-q*L0,
      -M*K*J-C*J*Y+D*L0⟩ G =
    (M*G*(G-1)*(R+G) - A*G*(Q+G)*(R+G) - B*G*(G+1)*(Q+G)*(R+G)) -
    (M*K*(J+G) + C*(J+G)*(Q+G)*(R+G)) +
    (a + b*(J+G)*G*(R+G) + c*G*(q*Q*(Q+G)-(q-1)*R*(R+G)) -
      d*(J+G)*(Q+G)*(R+G)) * (w*(D-q*G)) := by
  dsimp only [eval]
  ring

private theorem clear_value (R Q K H Y q h G j z : ℚ)
    (hR : 0 < R) (hQ : 0 < Q) (hK : 1 < K) (hH : 0 < H)
    (hY : 0 < Y) (hq : 1 < q) :
    let M := 2*q*(q-1)*Q*(Q+1)*R*(K-1)
    let A := 2*(q-1)*(Q+1)*R*(K-1)*(Q-4*q)*h
    let B := Q*(Q+1)*R*(K-1)*h
    let C := 2*q*(q-1)*R*(K-1)*(Q+q+1)
    let a := 2*q*(q-1)*Q*(Q+1)*R*(Q-K-1)*(Q-K)
    let b := 4*(q-1)*R*(K-1)*(Q+1)
    let c := 2*(Q-q-1)*(Q-q)*(K-1)*(Q+1)
    let d := 2*(q-1)*R*(K-1)*(Q-q+1)
    (M*G*(G-1)*Y - A*G*H*Y - B*G*(G+1)*H*Y) -
    (M*K*j + C*j*H*Y) +
    (a + b*j*G*Y + c*G*(q*Q*H-(q-1)*R*Y) - d*j*H*Y) * z =
    M*H*Y * ((G*(G-1)/H - (1-4*q/Q)*h*G/q - h*G*(G+1)/(2*q*(q-1))) -
      (j*K/(H*Y) + (Q+q+1)*j/(Q*(Q+1))) +
      ((Q-K-1)*(Q-K)/((K-1)*Y*H) + 2*j*G/(q*Q*H) +
        (Q-q-1)*(Q-q)*(G/((q-1)*R*Y)-G/(q*Q*H)) - j*(Q-q+1)/(q*Q*(Q+1))) * z) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hK1 : 0 < K-1 := by linarith
  dsimp only
  field_simp
  ring

private theorem row_value (R q h d w G : ℚ) (hR : 3*q ≤ R)
    (hq : 2 ≤ q) (hk : 2*h ≤ q-2) (hG : 1 ≤ G) :
    let Q := R+1
    let K := q-h
    let H := Q+G
    let M := 2*q*(q-1)*Q*(Q+1)*R*(K-1)
    eval (row R q h d w) G =
      M*H*(R+G) * (summedBound Q H q (q-K) - packedCost Q H q K +
        longSlope Q q K H G * (w*(d-q*G))) := by
  have hR0 : 0 < R := by linarith
  have hK : 1 < q-h := by linarith
  have hQ : 0 < R+1 := by linarith
  have hH : 0 < R+1+G := by linarith
  have hY : 0 < R+G := by linarith
  have hq1 : 1 < q := by linarith
  dsimp only [row, summedBound, packedCost, longSlope]
  rw [expand_quartic, clear_value _ _ _ _ _ _ _ _ _ _ hR0 hQ hK hH hY hq1]
  rw [sub_sub_cancel, add_sub_cancel_left, add_sub_cancel_right,
    show R+1+G-1 = R+G by ring,
    show R+1+G-(q-h) = R+1-(q-h)+G by ring]

theorem row_sign (R q h d w G D : ℚ)
    (hR : 3*q ≤ R) (hq : 2 ≤ q) (hh : 0 ≤ h) (hk : 2*h ≤ q-2) (hG : 1 ≤ G)
    (hm : w*(d-q*G) ≤ max (D-q*G) 0)
    (hp : 0 < eval (row R q h d w) G) :
    0 < fineBound R q (q-h) G D (longSlope (R+1) q (q-h) (R+1+G) G) := by
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hK1 : 0 < q-h-1 := by linarith
  have hG0 : 0 < G := by linarith
  have hn : 0 ≤ q-(q-h)+G+1/2 := by linarith
  have hs : 0 ≤ longSlope (R+1) q (q-h) (R+1+G) G :=
    le_trans (by positivity) (long_slope_estimate _ _ _ _ (by linarith)
      (by linarith) (by linarith) (by linarith) hG)
  rw [row_value _ _ _ _ _ _ hR hq hk hG] at hp
  dsimp only [fineBound]
  exact (pos_of_mul_pos_right hp (by positivity)).trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_left hm hs) _)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite
