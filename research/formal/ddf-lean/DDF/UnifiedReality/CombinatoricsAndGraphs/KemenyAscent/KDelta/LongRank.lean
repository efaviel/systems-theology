import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongBound
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.LongSlope

/-!
# Variable-rank comparison for long initial runs

The exact local charge and the variable-rank slope provide both lower
bounds. Only the two positivity certificates in LongTrials remain as an
explicit input. The rank corollaries allow an interval check over the
number of zeros before the deletion.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 4000000

private theorem shape_slope (R q K j P S : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2) :
    let L := longSlope (R + 1) q K (j + K) gs.length
    0 ≤ L ∧ (R + 1) * (q - K + gs.length + 1 / 2) /
      (2 * q ^ 2 * (R + 1 + gs.length)) ≤ L := by
  have hk := hs.hq
  have hK := hs.hK
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hn : 0 < q - K + gs.length + 1 / 2 := by linarith
  have he := long_slope_estimate (R + 1) q K gs.length hK hk hq (by linarith) hG
  dsimp only
  rw [hs.hj]
  exact ⟨le_trans (by positivity) he, he⟩

theorem long_fine (ht : LongTrials) (R q K j P S : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2) :
    fineBound R q K gs.length (S - tri R) (longSlope (R + 1) q K (j + K) gs.length) ≤
      j * pairTest R q K j P S gs :=
  long_fine_bound ht R q K j P S _ gs hs hR hq
    (shape_slope R q K j P S gs hs hR hq).1 (long_slope_lower R q K j P S gs hs)

theorem long_rough (ht : LongTrials) (R q K j P S : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2) :
    roughBound R q (q - K) gs.length (S - tri R) ≤ j * pairTest R q K j P S gs :=
  long_rough_bound ht R q K j P S _ gs hs hR hq
    (shape_slope R q K j P S gs hs hR hq).2 (long_slope_lower R q K j P S gs hs)

theorem rough_rank (ht : LongTrials) (R q K S : ℚ)
    (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2)
    (h : ∀ G : ℚ, 1 ≤ G → K * G ≤ S - tri R →
      0 < roughBound R q (q - K) G (S - tri R)) : UniversalRank R q K S := by
  intro j P gs hs
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hb := h gs.length hG (hs.packed_min.trans (by linarith only [hs.hvol]))
  have hj : 0 < j := by linarith [hs.hj, hs.hq, hs.hR]
  exact pos_of_mul_pos_right (hb.trans_le (long_rough ht R q K j P S gs hs hR hq)) hj.le

theorem fine_rank (ht : LongTrials) (R q K S : ℚ)
    (hR : 3 * q ≤ R) (hq : q ≤ 2 * K - 2)
    (h : ∀ G : ℕ, 1 ≤ G → K * G ≤ S - tri R →
      0 < fineBound R q K G (S - tri R) (longSlope (R + 1) q K (R + 1 + G) G)) :
    UniversalRank R q K S := by
  intro j P gs hs
  have hb := h gs.length hs.hpos (hs.packed_min.trans (by linarith only [hs.hvol]))
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hj : 0 < j := by linarith [hs.hj, hs.hq, hs.hR]
  rw [← hs.hj] at hb
  exact pos_of_mul_pos_right (hb.trans_le (long_fine ht R q K j P S gs hs hR hq)) hj.le

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

