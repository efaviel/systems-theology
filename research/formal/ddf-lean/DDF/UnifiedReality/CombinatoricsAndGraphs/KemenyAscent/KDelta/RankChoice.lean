import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks

/-!
# Rational deletion-rank selection

The variable t is twice the excess divided by the count of ones. Its
square exceeds R, so the rank can be chosen with the natural-number
floor on a rational input. No approximation of a square root is needed.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

theorem choose_rank (R q D : ℚ)
    (hR : 900 ≤ R) (hq : 2 ≤ q) (hrq : 3 * q ≤ R) (hD : 0 ≤ D)
    (hs : R ^ 3 < 4 * D ^ 2) (hd : D < q * R) :
    ∃ (t : ℚ) (h : ℕ), 30 ≤ t ∧ R ≤ t ^ 2 ∧ D = R * t / 2 ∧
      2 * (h : ℚ) ≤ q - 2 ∧ (h : ℚ) ≤ 7 * q ^ 2 / (R * t) ∧
      7 * q ^ 2 / (R * t) ≤ (h : ℚ) + 3 / 2 ∧ (h = 0 ∨ 32 ≤ q) := by
  let t := 2 * D / R
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hs' : R < t ^ 2 := by
    dsimp only [t]
    field_simp
    linarith only [hs]
  have ht : 30 ≤ t := by nlinarith
  have ht' : t < 2 * q := by
    dsimp only [t]
    rw [div_lt_iff₀ hR0]
    linarith only [hd]
  have htpos : 0 < t := by linarith
  have he : D = R * t / 2 := by dsimp only [t]; field_simp
  let u := 7 * q ^ 2 / (R * t)
  let h := ⌊u - 1 / 2⌋₊
  have hu0 : 0 < u := by dsimp only [u]; positivity
  have hfloor : (h : ℚ) ≤ u := by
    by_cases hp : 0 ≤ u - 1 / 2
    · exact le_trans (Nat.floor_le hp) (by linarith)
    · have hz : h = 0 := Nat.floor_of_nonpos (by linarith)
      rw [hz, Nat.cast_zero]
      exact hu0.le
  have hup : u ≤ (h : ℚ) + 3 / 2 := by
    have hh : u - 1 / 2 < (h : ℚ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hu : u ≤ 7 * q / 90 := by
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hf := mul_le_mul hrq ht (by norm_num) hR0.le
    linear_combination 7 * q * hf
  refine ⟨t, h, ht, hs'.le, he, by linarith only [ht, ht', hfloor, hu], hfloor, hup, ?_⟩
  by_cases hz : h = 0
  · exact Or.inl hz
  right
  have hh1 : (1 : ℚ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hh := hh1.trans hfloor
  dsimp only [u] at hh
  rw [le_div_iff₀ (by positivity)] at hh
  have hRt := mul_le_mul hR ht (by norm_num) hR0.le
  nlinarith

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
