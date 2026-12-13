import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.ZeroPositions

/-!
# Endpoint bounds for a variable prefix sum

Both terms are concave quadratics in the prefix sum. Their chord deficits
factor into the three interval lengths and a nonnegative coefficient.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.SmallGap

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

private theorem chord_min (f : ℚ → ℚ) (P lo hi : ℚ)
    (hl : lo ≤ P) (hu : P ≤ hi)
    (hc : 0 ≤ (hi-lo)*f P - (hi-P)*f lo - (P-lo)*f hi) :
    min (f lo) (f hi) ≤ f P := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]
    exact min_le_left _ _
  have hw := sub_pos.mpr (h.trans_le hu)
  have hh := mul_le_mul_of_nonneg_left (min_le_left (f lo) (f hi)) (sub_nonneg.mpr hu)
  have hh' := mul_le_mul_of_nonneg_left (min_le_right (f lo) (f hi)) (sub_nonneg.mpr h.le)
  apply le_of_mul_le_mul_left _ hw
  linarith only [hh, hh', hc]

theorem zero_min (S P r y lo hi : ℚ) (hr : 0 < r) (hy : 0 < y)
    (hl : lo ≤ P) (hu : P ≤ hi) :
    min (zeroTerm S lo r y) (zeroTerm S hi r y) ≤ zeroTerm S P r y := by
  apply chord_min (fun u => zeroTerm S u r y) _ _ _ hl hu
  have he : (hi-lo)*zeroTerm S P r y - (hi-P)*zeroTerm S lo r y -
      (P-lo)*zeroTerm S hi r y =
      (hi-lo)*(P-lo)*(hi-P)*2/(r*y*(y+1)) := by
    unfold zeroTerm
    ring
  rw [he]
  have h1 := sub_nonneg.mpr (hl.trans hu)
  have h2 := sub_nonneg.mpr hl
  have h3 := sub_nonneg.mpr hu
  positivity

theorem corr_min (S j P r y lo hi : ℚ) (hr : 1 < r) (hy : 1 < y)
    (hl : lo ≤ P) (hu : P ≤ hi) :
    min (gapCorrection S j ⟨lo,r,y⟩) (gapCorrection S j ⟨hi,r,y⟩) ≤
      gapCorrection S j ⟨P,r,y⟩ := by
  apply chord_min (fun u => gapCorrection S j ⟨u,r,y⟩) _ _ _ hl hu
  have he : (hi-lo)*gapCorrection S j ⟨P,r,y⟩ - (hi-P)*gapCorrection S j ⟨lo,r,y⟩ -
      (P-lo)*gapCorrection S j ⟨hi,r,y⟩ =
      (hi-lo)*(P-lo)*(hi-P)*(2/((r-1)*(y-1)*y) - 2/(r*y*(y+1))) := by
    dsimp only [gapCorrection, zeroTerm]
    rw [sub_add_cancel]
    ring
  rw [he]
  have hr0 : 0 < r := by linarith
  have hy0 : 0 < y := by linarith
  have hr1 : 0 < r-1 := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hh : 2/(r*y*(y+1)) ≤ 2/((r-1)*(y-1)*y) := by gcongr <;> linarith
  have h1 := sub_nonneg.mpr (hl.trans hu)
  have h2 := sub_nonneg.mpr hl
  have h3 := sub_nonneg.mpr hu
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (sub_nonneg.mpr hh)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.SmallGap
