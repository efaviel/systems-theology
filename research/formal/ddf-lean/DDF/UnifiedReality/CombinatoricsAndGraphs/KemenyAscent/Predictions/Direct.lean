import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.ShortScores

/-!
# Exact formula for the first two ranks

The initial zero is kept separately. Every subsequent zero before the
target has the same prefix sum and remaining rank. Both fractions in the
gap correction then telescope, with the final deletion extending the
first sum by one step.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private theorem gap_double (S j P K t : ℚ) :
    2 * gapCorrection S j ⟨P,K,t⟩ =
      up (2*S) j (2*P) K / ((K-1)*(t-1)*t) +
      down (2*S) j (2*P) K / (K*t*(t+1)) := by
  dsimp only [gapCorrection, zeroTerm, up, down, tri]
  rw [sub_add_cancel, sub_add_cancel]
  ring

private theorem step (u k t w : ℚ) (hk : 0 < k) (ht : 0 < t) (hw : 0 ≤ w) :
    u / (k*t*(t+1)) + w*u / (k*(t+1)*(t+1+w)) =
      (w+1)*u / (k*t*(t+1+w)) := by
  field_simp
  ring

def window (u v k t w : ℚ) : ℚ :=
  (w+1)*u / ((k-1)*(t-1)*(t+w)) + w*v / (k*t*(t+w))

private theorem window_step (u v k t w : ℚ) (hk : 1 < k) (ht : 1 < t) (hw : 0 ≤ w) :
    u / ((k-1)*(t-1)*t) + v / (k*t*(t+1)) + window u v k (t+1) w =
      window u v k t (w+1) := by
  have h₁ := step u (k-1) (t-1) (w+1) (by linarith) (by linarith) (by linarith)
  have h₂ := step v k t w (by linarith) (by linarith) hw
  rw [sub_add_cancel, show t + (w+1) = t+1+w by ring] at h₁
  unfold window
  rw [add_sub_cancel_right, show t + (w+1) = t+1+w by ring]
  linear_combination h₁ + h₂

theorem run_double (S j : ℚ) (i k p w : ℕ) (hk : 1 < (k : ℚ)) :
    let t : ℚ := (i : ℚ) + k
    2 * (zeroTerm (S-j) p ((k : ℚ)-1) (t+w-1) +
      ((traceGaps i k p (List.replicate w false)).map (gapCorrection S j)).sum) =
        window (up (2*S) j (2*p) k) (down (2*S) j (2*p) k) k t w := by
  dsimp only
  induction w generalizing i with
  | zero =>
    simp only [List.replicate_zero, traceGaps, List.map_nil, List.sum_nil, Nat.cast_zero,
      add_zero, window, zero_mul, zero_div]
    dsimp only [zeroTerm, up, tri]
    rw [sub_add_cancel, sub_add_cancel]
    ring
  | succ w ih =>
    have hi := ih (i+1)
    have ht : 1 < (i : ℚ)+k := by linarith [Nat.cast_nonneg (α := ℚ) i]
    have hw := window_step (up (2*S) j (2*p) k) (down (2*S) j (2*p) k) k
      ((i : ℚ)+k) w hk ht (Nat.cast_nonneg _)
    simp only [List.replicate_succ, traceGaps, List.map_cons, List.sum_cons, Nat.cast_succ]
    rw [Nat.cast_add, Nat.cast_one, show (i : ℚ)+1+k = (i : ℚ)+k+1 by ring] at hi
    rw [show (i : ℚ)+k+(w+1) = (i : ℚ)+k+1+w by ring]
    linear_combination hi + hw + gap_double S j p k ((i : ℚ)+k)

private theorem positive_clear (Q H q K c u v y z : ℚ)
    (hQ : 1 < Q) (hH : 0 < H) (hq : 1 < q) (hK : 1 < K)
    (hc : 0 < clearTerms Q H q K c u v y z) :
    0 < c + u/((q-1)*(Q-1)*Q) + v/(q*Q*(Q+1)) + y/((K-1)*Q*H) + z/(K*(Q+1)*H) := by
  have h₁ : 0 < q-1 := by linarith
  have h₂ : 0 < K-1 := by linarith
  have h₃ : 0 < Q-1 := by linarith
  have hq' : 0 < q := by linarith
  have hK' : 0 < K := by linarith
  have hQ' : 0 < Q := by linarith
  have hm : 0 < q*(q-1)*K*(K-1)*(Q-1)*Q*(Q+1)*H := by positivity
  apply pos_of_mul_pos_right _ hm.le
  convert hc using 1
  unfold clearTerms
  field_simp

private theorem threshold_double (R q D j : ℚ) (hR : 0 < R) (hq : 0 < q) :
    2*j * firstThreshold R q (tri R + D) =
      3*j + 2*j*(q*(R+q+2)+D*(R-q+2))/(q*(R+1)*(R+1+1)) := by
  unfold firstThreshold
  rw [add_sub_cancel_left, show R+1+1=R+2 by ring]
  field_simp

/-- The direct score works at any tested volume, including one lower than
the actual volume. The latter is handled by monotonicity in the next file. -/
theorem direct_positive (R q h D j P K A : ℚ) (w i k p : ℕ) (gs : List Gap)
    (hR : 0 < R) (hq : 1 < q) (hK : 1 < K) (hj : 0 < j)
    (hk : K = q-h) (ha : 2*A = (R-q)*(R-q+1))
    (hp : 2*P = 2*A+2*h*(R-q+2))
    (hj' : j+K = R+1+w+1) (hi : (i : ℚ)+k = R+1+1)
    (hk' : (k : ℚ) = K) (hp' : (p : ℚ) = P)
    (hg : gs = ⟨A,q,R+1⟩ :: traceGaps i k p (List.replicate w false))
    (hs : 0 < score R q h w D) :
    0 < pairTest R q K j P (tri R + D) gs := by
  let S := tri R + D
  have hs' : 2*S = R*(R+1)+2*D := by dsimp only [S,tri]; ring
  have hh : 0 < R+1+(w : ℚ)+1 := by positivity
  dsimp only [score] at hs
  rw [← hk, ← ha, ← hp, ← hs', show R+1+(w : ℚ)+1-K = j by linarith only [hj']] at hs
  have hb := positive_clear _ _ _ _ _ _ _ _ _ (by linarith only [hR]) hh hq hK hs
  have hc := run_double S j i k p w (by rw [hk']; exact hK)
  dsimp only [window] at hc
  rw [hi, hp', hk', add_sub_cancel_right, show R+1+1+(w : ℚ)=R+1+w+1 by ring] at hc
  have he := gap_double S j A q (R+1)
  have ht := threshold_double R q D j hR (by linarith)
  change 2*j * firstThreshold R q S = _ at ht
  change 0 < pairTest R q K j P S gs
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*j by positivity)
  unfold pairTest deleteThreshold
  rw [mul_sub, mul_assoc (2:ℚ) j, mul_div_cancel₀ _ hj.ne', hg, List.map_cons,
    List.sum_cons, hj']
  linear_combination hb - hc - he + ht

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions
