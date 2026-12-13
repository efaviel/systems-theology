import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Quartic

/-!
# Certifying quartic positivity on an interval

The active variable is a rational gap count. Homogenizing with the two
distances to the endpoints gives the five integer tests in passes.
The argument includes intervals consisting of one point.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

set_option maxHeartbeats 3000000

private def castRow (p : Row ℤ) : Row ℚ := ⟨p.a, p.b, p.c, p.d, p.e⟩

private theorem cast_row (R q h d w : ℤ) :
    castRow (row R q h d w) = row (R : ℚ) q h d w := by
  simp [castRow,row]

theorem quartic_bernstein (p : Row ℚ) (x y G : ℚ) :
    (y-x)^4 * eval p G =
      (y-G)^4 * eval p x + (y-G)^3*(G-x) * mixed p x y +
      (y-G)^2*(G-x)^2 * middle p x y + (y-G)*(G-x)^3 * mixed p y x +
      (G-x)^4 * eval p y := by
  unfold eval mixed middle
  ring

theorem interval_pos (p : Row ℚ) (x y G : ℚ) (hx : x ≤ G) (hy : G ≤ y)
    (h1 : 0 < eval p x) (h2 : 0 < eval p y) (h3 : 0 < mixed p x y)
    (h4 : 0 < mixed p y x) (h5 : 0 < middle p x y) : 0 < eval p G := by
  rcases hx.eq_or_lt with h | h
  · rwa [← h]
  rcases hy.eq_or_lt with k | k
  · rwa [k]
  have hleft := sub_pos.mpr h
  have hright := sub_pos.mpr k
  have hwidth := sub_pos.mpr (h.trans k)
  apply pos_of_mul_pos_right _ (show 0 ≤ (y-x)^4 by positivity)
  rw [quartic_bernstein p x y G]
  positivity

theorem passes_row_pos (p : Row ℤ) (x y : ℤ) (G : ℚ)
    (hp : passes p x y = true) (hx : (x : ℚ) ≤ G) (hy : G ≤ (y : ℚ)) :
    0 < eval (castRow p) G := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := hp
  apply interval_pos (castRow p) x y G hx hy
  · unfold eval at a ⊢
    dsimp only [castRow]
    exact_mod_cast a
  · unfold eval at b ⊢
    dsimp only [castRow]
    exact_mod_cast b
  · unfold mixed at c ⊢
    dsimp only [castRow]
    exact_mod_cast c
  · unfold mixed at d ⊢
    dsimp only [castRow]
    exact_mod_cast d
  · unfold middle at e ⊢
    dsimp only [castRow]
    exact_mod_cast e

theorem passes_pos (R q h d w x y : ℤ) (G : ℚ)
    (hp : passes (row R q h d w) x y = true)
    (hx : (x : ℚ) ≤ G) (hy : G ≤ (y : ℚ)) :
    0 < eval (row (R : ℚ) q h d w) G := by
  rw [← cast_row]
  exact passes_row_pos _ _ _ _ hp hx hy

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
