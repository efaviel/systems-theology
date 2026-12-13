import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.PackedSum
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongCharge

/-!
# From the local rank inequalities to an explicit finite-dimensional bound

The local estimate is summed at the smallest possible volume. The exact
affine slope then transfers the resulting estimate to the observed volume.
The two bounds keep, respectively, the supplied slope and its simpler
lower estimate. They are multiplied by the deletion position j.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 5000000

def packedCost (Q H q K : ℚ) : ℚ :=
  (H - K) * K / (H * (H - 1)) + (Q + q + 1) * (H - K) / (Q * (Q + 1))

def fineBound (R q K G D L : ℚ) : ℚ :=
  let Q := R + 1
  let H := Q + G
  summedBound Q H q (q - K) - packedCost Q H q K + L * max (D - q * G) 0

def roughBound (R q h G D : ℚ) : ℚ :=
  let Q := R + 1
  let H := Q + G
  G * (G - 1) / H - (1 - 3 * q / R) * h * G / q -
    h * G * (G + 1) / (2 * q * (q - 1)) - 4 * H / (3 * Q) +
    Q * (h + G + 1 / 2) / (2 * q ^ 2 * H) * max (D - q * G) 0

theorem cost_bound (Q H q K : ℚ) (hK : 2 ≤ K) (hk : K ≤ q)
    (hQ : 3 * q ≤ Q) (hH : Q ≤ H) :
    packedCost Q H q K ≤ 4 * H / (3 * Q) := by
  have hQ0 : 0 < Q := by linarith
  have hH0 : 0 < H := by linarith
  have h1 : 0 < H - 1 := by linarith
  have hK0 : 0 < K := by linarith
  have hJ : 0 < H - K := by linarith
  have hL : (H - K) * K / (H * (H - 1)) ≤ K / Q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha := mul_le_mul (by linarith : H - K ≤ H - 1) hH hQ0.le h1.le
    linear_combination K * ha
  have hU : (Q + q + 1) * (H - K) / (Q * (Q + 1)) ≤
      4 * (H - K) / (3 * Q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : 3 * (Q + q + 1) ≤ 4 * (Q + 1) := by linarith
    linear_combination Q * (H - K) * ha
  unfold packedCost
  refine le_trans (add_le_add hL hU) ?_
  field_simp
  linarith

theorem rough_le_fine (R q K G D L : ℚ)
    (hK : 2 ≤ K) (hk : K ≤ q) (hR : 3 * q ≤ R) (hG : 1 ≤ G)
    (hL : (R + 1) * (q - K + G + 1 / 2) / (2 * q ^ 2 * (R + 1 + G)) ≤ L) :
    roughBound R q (q - K) G D ≤ fineBound R q K G D L := by
  have hq : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hG0 : 0 < G := by linarith
  have hh : 0 ≤ q - K := by linarith
  have hr : 1 - 4 * q / (R + 1) ≤ 1 - 3 * q / R := by
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hz := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hh) hG0.le) hq.le
  have hcost := cost_bound (R + 1) (R + 1 + G) q K hK hk (by linarith) (by linarith)
  have hs := mul_le_mul_of_nonneg_right hL (le_max_right (D - q * G) 0)
  dsimp only [roughBound, fineBound, summedBound]
  rw [add_sub_cancel_left]
  linarith only [hz, hcost, hs]

private theorem at_packed (ht : LongTrials) (R q K j P S : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2) :
    let S₀ := tri (j + K - 1) - (gs.map gapPos).sum
    summedBound (R + 1) (j + K) q (q - K) - packedCost (R + 1) (j + K) q K ≤
      j * pairTest R q K j P S₀ gs := by
  have hK := hs.hK
  have hk := hs.hq
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hlen := hs.hj
  have hj : 0 < j := by linarith
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  let C := j * (R + 1 - q + 1) / (q * (R + 1) * (R + 1 + 1))
  have hC : 0 ≤ C := by
    have ht' : 0 < R + 1 - q + 1 := by linarith
    dsimp only [C]
    positivity
  have hp := packed_sum (R + 1) (j + K) K C q (q - K) gs
    (by linarith) (by linarith) (by linarith) hC (by linarith) (by linarith) hlen.symm (by
      intro n g hn
      have hg := hs.earlier n g hn
      have hy : R + 1 ≤ g.h := by rw [hg.height]; simp
      refine ⟨hg.height, hg.prev, hy, by linarith [hg.before], hg.excessLow, ?_⟩
      rw [add_sub_cancel_right]
      exact long_gap_charge_of_trials ht R q K j _ g hK hq hg.low hg.high hR hy
        hg.before hg.massLow hg.massHigh hg.packedLow)
  dsimp only at hp ⊢
  rw [add_sub_cancel_right, ← hs.hpref] at hp
  let S₀ := tri (j + K - 1) - (gs.map gapPos).sum
  have hh :
      j * firstThreshold R q S₀ =
        j * (3 / 2 - K / ((j + K) * (j + K - 1))) +
        C * excess (R + 1) (j + K) (gs.map gapPos).sum +
        packedCost (R + 1) (j + K) q K := by
    dsimp only [firstThreshold, packedCost, C, S₀, excess]
    rw [add_sub_cancel_right, add_sub_cancel_right,
      show R + 1 + 1 = R + 2 by ring]
    field_simp
    ring
  unfold pairTest deleteThreshold
  rw [mul_sub, mul_div_cancel₀ _ hj.ne']
  linarith only [hh, hp]

theorem long_fine_bound (ht : LongTrials) (R q K j P S L : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2)
    (hL0 : 0 ≤ L) (hL : L ≤ j * pairSlope R q K j P gs) :
    fineBound R q K gs.length (S - tri R) L ≤ j * pairTest R q K j P S gs := by
  let S₀ := tri (j + K - 1) - (gs.map gapPos).sum
  have hp := at_packed ht R q K j P S gs hs hR hq
  have hh := pair_affine R q K j P S₀ (S - S₀) gs
  rw [show S₀ + (S - S₀) = S by ring] at hh
  have hmax : max (S - tri R - q * gs.length) 0 ≤ S - S₀ := by
    apply max_le
    · dsimp only [S₀]
      linarith only [hs.packed_max]
    · exact sub_nonneg.mpr hs.hvol
  have hm := mul_le_mul hL hmax (le_max_right _ 0) (hL0.trans hL)
  dsimp only [fineBound]
  rw [← hs.hj]
  dsimp only at hp
  linear_combination hp + hm - j * hh

theorem long_rough_bound (ht : LongTrials) (R q K j P S L : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2)
    (hL0 : (R + 1) * (q - K + gs.length + 1 / 2) /
      (2 * q ^ 2 * (R + 1 + gs.length)) ≤ L)
    (hL : L ≤ j * pairSlope R q K j P gs) :
    roughBound R q (q - K) gs.length (S - tri R) ≤ j * pairTest R q K j P S gs := by
  have hK := hs.hK
  have hk := hs.hq
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hn : 0 < q - K + gs.length + 1 / 2 := by linarith
  exact (rough_le_fine R q K gs.length (S - tri R) L hK hk hR hG hL0).trans
    (long_fine_bound ht R q K j P S L gs hs hR hq (le_trans (by positivity) hL0) hL)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

