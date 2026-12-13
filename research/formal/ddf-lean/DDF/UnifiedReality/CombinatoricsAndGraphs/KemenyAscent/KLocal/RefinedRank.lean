import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.RankBridge
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedOuter
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedMiddle

/-!
# A variable rank certificate for every R at least 225

Use the first later one when D is at least qR. Otherwise the three
endpoint inequalities apply to h = floor((23/4)q²/(Rt)) for t=2D/R.
All quantities in the comparison are rational.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

set_option maxHeartbeats 3000000

theorem refined_rank (R q S : ℚ) (hR : 225 ≤ R) (hq : 2 ≤ q) (hqr : 3*q ≤ R)
    (hD : 0 ≤ S-tri R) (he : R^3 < 4*(S-tri R)^2) :
    ∃ h : ℕ, 2*(h : ℚ) ≤ q-2 ∧ UniversalRank R q (q-h) S := by
  rcases le_or_gt (q*R) (S-tri R) with hu | hu
  · refine ⟨0, by simp; linarith, ?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact first_rank R q S (by linarith) hq hqr hu
  let t := 2*(S-tri R)/R
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have htR : R ≤ t^2 := by
    dsimp only [t]
    field_simp
    linarith only [he]
  have ht : 15 ≤ t := by nlinarith
  have htpos : 0 < t := by linarith
  have hd : R*t/2 = S-tri R := by dsimp only [t]; field_simp
  have h45 := mul_le_mul hqr ht (by norm_num) hR0.le
  have hd1 : q ≤ R*t/2 := by linarith only [h45, hq]
  let u := 23/4*q^2/(R*t)
  let h := ⌊u⌋₊
  have hh : 0 ≤ (h : ℚ) := Nat.cast_nonneg h
  have hhi : (h : ℚ) ≤ u := Nat.floor_le (by dsimp only [u]; positivity)
  have hlo : u ≤ (h : ℚ)+1 := (Nat.lt_floor_add_one u).le
  have hq24 : (h : ℚ)=0 ∨ 24 ≤ q := by
    by_cases hz : h = 0
    · exact Or.inl (by simp [hz])
    right
    have hh1 : (1 : ℚ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hu1 := hh1.trans hhi
    dsimp only [u] at hu1
    rw [le_div_iff₀ (by positivity)] at hu1
    have hRt := mul_le_mul hR ht (by norm_num) hR0.le
    nlinarith
  have hk : 2*(h : ℚ) ≤ q-2 := by
    have hl : u ≤ (23/180)*q := by
      dsimp only [u]
      rw [div_le_iff₀ (by positivity)]
      linear_combination (23/180)*q*h45
    rcases hq24 with hz|h24 <;> linarith
  exact ⟨h, hk, rank_of_endpoints R q h S (R*t/2) hq hqr hh hk hd1 hd.le hu.le
    (refined_one t R q h ht hR htR hq hqr hh hhi hlo)
    (refined_middle t R q h ht hR htR hq hqr hhi hq24)
    (refined_twoR t R q h ht hR hq hqr hh hhi hq24)⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
