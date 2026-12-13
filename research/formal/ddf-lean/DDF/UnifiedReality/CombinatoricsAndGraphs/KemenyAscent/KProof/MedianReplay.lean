import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianIdentity
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianRows
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianExtra

/-! # Kernel verification of the finite median comparisons with two or more zeros -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

set_option maxHeartbeats 3000000

private theorem low_iff (q K d G : ℕ) (hK : 0 < K) (hG : 2 ≤ G) :
    G ≤ cut q K d ↔ medMin q K G ≤ (d : ℚ) := by
  have hG1 : (1 : ℕ) ≤ G := by omega
  have hx : ((G-1 : ℕ) : ℚ) = (G : ℚ)-1 := Nat.cast_sub hG1
  have hpos : 0 < (G-1)*K := Nat.mul_pos (by omega) hK
  constructor
  · intro hg
    have hm : G-1 ≤ (d-q)/K := by dsimp only [cut] at hg; omega
    have hh := (Nat.le_div_iff_mul_le hK).mp hm
    have hn : q+K*(G-1) ≤ d := by rw [Nat.mul_comm K]; omega
    dsimp only [medMin]
    rw [← hx]
    exact_mod_cast hn
  · intro hm
    dsimp only [medMin] at hm
    rw [← hx] at hm
    have hn : q+K*(G-1) ≤ d := by exact_mod_cast hm
    have ha : G-1 ≤ (d-q)/K := by
      apply (Nat.le_div_iff_mul_le hK).mpr
      rw [Nat.mul_comm K] at hn
      omega
    dsimp only [cut]
    omega

theorem several_checks : SeveralChecks := by
  intro R q G r h10 h65 hrq hqr hG hgu hr hs
  by_cases he : (R,q,G) ∈ medianExceptions
  · exact med_exception R q G r he hr hs
  apply add_pos_of_pos_of_nonneg _ (le_max_right _ _)
  have ht := median_covered R q h10 (by omega) hrq hqr
  simp only [tests, Bool.and_eq_true] at ht
  obtain ⟨⟨hf,hb⟩,hu⟩ := ht
  let K := medRank q
  let d := medCut R
  let m := cut q K d
  let L := medMin q K G
  have hq : 2 ≤ q := by omega
  have hk : 2 ≤ K := by dsimp only [K,medRank]; omega
  have hK' : (1 : ℚ) < K := by exact_mod_cast (show 1 < K by omega)
  have hR0 : (0 : ℚ) < R := by exact_mod_cast (show 0 < R by omega)
  have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hG' : (1 : ℚ) ≤ G := by exact_mod_cast (show 1 ≤ G by omega)
  change 0 < medMain R q K G L + min (medFront R q K G) (medBack R q K G) *
    max ((d : ℚ)-L) 0
  by_cases hlo : G ≤ m
  · have hl := (low_iff q K d G (by omega) hG).mp hlo
    rw [max_eq_left (sub_nonneg.mpr hl)]
    have hf' : 0 < eval (coeff (R : ℚ) q K d 1 0) G := by
      simpa only [Int.cast_one, Int.cast_zero] using
        interval_coeff R q K d G 2 m 1 0 hf hG hlo he
    have hb' : 0 < eval (coeff (R : ℚ) q K d 0 1) G := by
      simpa only [Int.cast_one, Int.cast_zero] using
        interval_coeff R q K d G 2 m 0 1 hb hG hlo he
    rcases le_total (medFront R q K G) (medBack R q K G) with hf | hb
    · rw [min_eq_left hf]
      simpa only [one_mul,zero_mul,add_zero] using
        coeff_sign R q K d 1 0 G hR0 hq' hK' hG' hf'
    · rw [min_eq_right hb]
      simpa only [one_mul,zero_mul,zero_add] using
        coeff_sign R q K d 0 1 G hR0 hq' hK' hG' hb'
  · have hl : ¬ L ≤ (d : ℚ) := fun h => hlo ((low_iff q K d G (by omega) hG).mpr h)
    rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hl).le), mul_zero, add_zero]
    have hu' : 0 < eval (coeff (R : ℚ) q K d 0 0) G := by
      simpa only [Int.cast_zero] using
        interval_coeff R q K d G (m+1) (3*(R+1)) 0 0 hu (by omega) hgu he
    simpa only [zero_mul,zero_add,add_zero] using
      coeff_sign R q K d 0 0 G hR0 hq' hK' hG' hu'

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median
