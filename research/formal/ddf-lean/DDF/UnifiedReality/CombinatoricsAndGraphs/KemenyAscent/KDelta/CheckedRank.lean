import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.ReplayBase
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongRank
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.QuarticIdentity
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongVerified
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Bernstein

/-!
# From integer quartic witnesses to a universally valid rank

The observed excess D and the zero count G are natural numbers. The first
quartic controls G at most floor(d/q), where d is the certified lower bound
on D. The second covers the remaining G through floor((qR-1)/(q-h)).
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 2000000

theorem rank_of_check (R q D d h : ℕ) (hq : 2 ≤ q) (hr : 3*q ≤ R)
    (hd : R^3 < 4*D^2) (hc : D < q*R) (he : check R q d h = true) :
    2*h ≤ q-2 ∧ UniversalRank R q ((q : ℚ) - h) (tri R + D) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨hd0, hh⟩, hl⟩, hu⟩
  have hd1 : d ≤ D := by
    by_contra! hn
    have hs := Nat.pow_le_pow_left (show D ≤ d - 1 by omega) 2
    omega
  have hk : h ≤ q := by omega
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hr' : 3 * (q : ℚ) ≤ R := by exact_mod_cast hr
  have hh' : 2 * (h : ℚ) ≤ q - 2 := by
    have ha : 2 * (h : ℚ) + 2 ≤ q := by exact_mod_cast (show 2*h+2 ≤ q by omega)
    linarith only [ha]
  refine ⟨hh, fine_rank longTrials_verified R q ((q : ℚ) - h) (tri R + D)
    hr' (by linarith only [hh']) ?_⟩
  intro G hG hvol
  rw [add_sub_cancel_left] at hvol ⊢
  have hg : (1 : ℚ) ≤ G := by exact_mod_cast hG
  by_cases hlo : G ≤ d / q
  · apply row_sign R q h d 1 G D hr' hq' (by positivity) hh' hg
    · rw [one_mul]
      have ha : (d : ℚ) ≤ D := by exact_mod_cast hd1
      apply le_trans _ (le_max_left _ _)
      linarith only [ha]
    · have hv := passes_pos R q h d 1 1 (d / q : ℕ) G hl
        (by exact_mod_cast hG) (by exact_mod_cast hlo)
      simpa only [Int.cast_natCast, Int.cast_one] using hv
  · have hhi : G ≤ (q*R-1) / (q-h) := by
      have hx : (((q-h : ℕ) : ℚ) * G) ≤ D := by
        rw [Nat.cast_sub hk]
        exact hvol
      have hy : (q-h) * G ≤ D := by exact_mod_cast hx
      apply (Nat.le_div_iff_mul_le (by omega : 0 < q-h)).mpr
      rw [Nat.mul_comm]
      omega
    apply row_sign R q h d 0 G D hr' hq' (by positivity) hh' hg
    · rw [zero_mul]
      exact le_max_right _ _
    · have hv := passes_pos R q h d 0 (d/q+1 : ℕ) ((q*R-1)/(q-h) : ℕ) G hu
        (by exact_mod_cast (show d/q+1 ≤ G by omega)) (by exact_mod_cast hhi)
      simpa only [Int.cast_natCast, Int.cast_zero] using hv

theorem rank_of_rows (hrows : Covers 10 225) (R q D : ℕ) (hR : 10 ≤ R)
    (hu : R < 225) (hq : 2 ≤ q) (hr : 3*q ≤ R) (hn : ¬ Exceptional R q)
    (hd : R^3 < 4*D^2) (hc : D < q*R) :
    ∃ h : ℕ, 2*h ≤ q-2 ∧ UniversalRank R q ((q : ℚ) - h) (tri R + D) := by
  obtain ⟨d, packed, hrow⟩ := hrows R hR hu
  have he := entry_of_upto R d packed (R / 3) q hrow (by omega) (by omega)
  exact ⟨_, rank_of_check R q D d _ hq hr hd hc
    (check_of_entry R q D d packed hq hn hd hc he)⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

