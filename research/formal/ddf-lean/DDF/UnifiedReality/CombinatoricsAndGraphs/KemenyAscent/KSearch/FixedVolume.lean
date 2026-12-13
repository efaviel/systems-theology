import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.RankBridge

/-!
# A fixed comparison at excess 2100

For 66 ≤ R ≤ 224 and 3q ≤ R round q²/700 down to choose the deletion.
The right endpoint scores are positive throughout [28,448]. This interval
contains the junction 2100/q and 2R whenever 2100 ≤ D < qR.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

set_option maxHeartbeats 2000000

private theorem fixed_right (Q A B x : ℚ) (hQ : 67 ≤ Q) (hu : Q ≤ 225)
    (ha : 0 ≤ A) (hA : A ≤ 27/1000) (hb : 0 ≤ B) (hB : B ≤ 3/4000)
    (hl : 28 ≤ x) (hx : x ≤ 448) : 0 < rightValue Q A B (4/(3*Q)) x := by
  have hp : 0 < Q := by linarith
  apply right_positive Q A B _ 28 x 448 hp.le ha hb (by positivity) (by norm_num) hl hx
  · have hc : 4/(3*Q)*(1+Q/28)^2 ≤ 1/2 := by
      have he : 4/(3*Q)*(1+Q/28)^2 = 4/3*(1/Q + 2/28 + Q/784) := by
        field_simp
        ring
      have hh : 1/Q ≤ 1/67 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
      rw [he]
      linarith only [hh,hu]
    have h₁ := mul_le_mul hA (show 1+Q/28 ≤ 1+225/28 by linarith) (by positivity)
      (by norm_num)
    have h₂ := mul_le_mul hB (show Q+28 ≤ 253 by linarith) (by positivity) (by norm_num)
    dsimp only [rightValue]
    linarith only [h₁,h₂,hc]
  · have hc : 4/(3*Q)*(1+Q/448)^2 ≤ 1/50*2^2 := by
      have hc' : 4/(3*Q) ≤ 1/50 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hx' : 1+Q/448 ≤ 2 := by linarith
      gcongr
    have h₁ := mul_le_mul hA (show 1+Q/448 ≤ 2 by linarith) (by positivity) (by norm_num)
    have h₂ := mul_le_mul hB (show Q+448 ≤ 673 by linarith) (by positivity) (by norm_num)
    dsimp only [rightValue]
    linarith only [h₁,h₂,hc]

private theorem fixed_left (Q q h A B : ℚ) (hQ : 67 ≤ Q) (hq : 2 ≤ q)
    (hu : q ≤ 75) (hh : q^2/700 ≤ h+1) (hA : A ≤ 27/1000) (hB : B ≤ 3/4000) :
    0 < leftValue Q A B (4/(3*Q)) (Q/(2*q^2)) (h+1/2) q 2100 1 := by
  have hp : 0 < Q := by linarith
  have hq0 : 0 < q := by linarith
  have hterm : 2025/1400*Q ≤ Q/(2*q^2)*(1+(h+1/2))*(2100-q*1) := by
    have h1 : q^2/700 ≤ 1+(h+1/2) := by linarith
    have h2 : 2025 ≤ 2100-q*1 := by linarith
    calc
      _ = Q/(2*q^2)*(q^2/700)*2025 := by field_simp; ring
      _ ≤ _ := by
        gcongr
        exact mul_nonneg (by positivity) (le_trans (by positivity) h1)
  have hc : 4/(3*Q)*(Q+1) ≤ 41/30 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ Q+1 by positivity)
  have ha := mul_le_mul_of_nonneg_right hA (show 0 ≤ Q+1 by positivity)
  have hb := mul_le_mul_of_nonneg_right hB (show 0 ≤ Q+1 by positivity)
  dsimp only [leftValue]
  linarith only [hterm,hc',ha,hb,hQ]

theorem fixed_volume_rank (R q S : ℚ) (hR : 66 ≤ R) (hu : R ≤ 224)
    (hq : 2 ≤ q) (hqr : 3*q ≤ R) (hD : 2100 ≤ S - tri R) :
    ∃ h : ℕ, 2*(h : ℚ) ≤ q-2 ∧ UniversalRank R q (q-h) S := by
  rcases le_or_gt (q*R) (S-tri R) with hv | hv
  · refine ⟨0, by simp; linarith, ?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact first_rank R q S (by linarith) hq hqr hv
  let h := ⌊q^2/700⌋₊
  have hr : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have h75 : q ≤ 75 := by linarith
  have hh : 0 ≤ (h : ℚ) := Nat.cast_nonneg _
  have hhi : (h : ℚ) ≤ q^2/700 := Nat.floor_le (by positivity)
  have hlo : q^2/700 ≤ (h : ℚ)+1 := (Nat.lt_floor_add_one _).le
  have hwide : (h : ℚ) = 0 ∨ 21 ≤ q := by
    by_cases hz : h = 0
    · exact Or.inl (by simp [hz])
    have hpos : (1 : ℚ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    right
    nlinarith
  have hk : 2*(h : ℚ) ≤ q-2 := by
    rcases hwide with hz | hw
    · linarith
    nlinarith
  let A := (1-3*q/R)*(h : ℚ)/q
  let B := (h : ℚ)/(2*q*(q-1))
  have hm : 0 ≤ 1-3*q/R := by rw [sub_nonneg, div_le_iff₀ hr, one_mul]; exact hqr
  have ha : 0 ≤ A := by dsimp only [A]; positivity
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  have hA : A ≤ 27/1000 := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hm) hq0.le) ?_
    field_simp
    nlinarith only [sq_nonneg (6*q-R), mul_le_mul_of_nonneg_left hu hr.le, hr]
  have hB : B ≤ 3/4000 := by
    rcases hwide with hz | hw
    · dsimp only [B]
      rw [hz]
      norm_num
    refine le_trans (div_le_div_of_nonneg_right hhi (show 0 ≤ 2*q*(q-1) by positivity)) ?_
    field_simp
    nlinarith
  have hQ : 67 ≤ R+1 := by linarith
  have hU : R+1 ≤ 225 := by linarith
  have hx : 28 ≤ 2100/q := by rw [le_div_iff₀ hq0]; linarith
  have hj : 2100/q ≤ R := by rw [div_le_iff₀ hq0]; linarith
  refine ⟨h, hk, rank_of_endpoints R q h S 2100 hq hqr hh hk (by linarith) hD hv.le ?_ ?_ ?_⟩
  · apply (left_iff _ _ _ _ _ hr (by linarith) (by norm_num) (by linarith)).mpr
    exact fixed_left (R+1) q h A B hQ hq h75 hlo hA hB
  · apply (right_iff _ _ _ _ _ hr (by linarith) (by positivity) le_rfl).mpr
    exact fixed_right (R+1) A B _ hQ hU ha hA hb hB hx (by linarith)
  · apply (right_iff _ _ _ _ _ hr (by linarith) (by positivity) (by linarith)).mpr
    exact fixed_right (R+1) A B _ hQ hU ha hA hb hB (by linarith) (by linarith)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
