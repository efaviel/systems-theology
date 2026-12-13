import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallValues
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.SmallGapBounds

/-!
# Passing from endpoint inequalities to a paired Kemeny comparison

All indices are zero based. For each preceding zero we compare its exact
correction with the smaller of two endpoint values at the same rank.
The argument sums these inequalities over the actual list of zeros.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.SmallGap

private theorem range_sum_bound {α : Type} (xs : List α) (f : ℕ → ℚ) (v : α → ℚ) (t : ℕ)
    (h : ∀ n a, xs[n]? = some a → f (t+n) ≤ v a) :
    ((List.range' t xs.length).map f).sum ≤ (xs.map v).sum := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]
    refine add_le_add (by simpa using h 0 x rfl) (ih (t+1) ?_)
    intro n a ha
    have hx := h (n+1) a (by simpa using ha)
    simpa only [show t+1+n = t+(n+1) by omega] using hx

theorem small_value_transfer (R q K G : ℕ) (j P S D : ℚ) (gs : List Gap)
    (hK : 2 ≤ K) (hKq : K ≤ q) (hqR : q < R)
    (hlen : G = gs.length) (hj : j = (R:ℚ)+1+G-K)
    (hPl : tri ((R:ℚ)-K)+((q:ℚ)-K) ≤ P)
    (hPu : P ≤ tri ((R:ℚ)-K)+(G:ℚ)*((q:ℚ)-K))
    (hh : ∀ (g : ℕ) (gap : Gap), gs[g]? = some gap →
      ∃ r : ℕ, (if g=0 then q else K) ≤ r ∧ r ≤ q ∧ gap.r = r ∧
        gap.h = (R:ℚ)+1+g ∧ tri ((R:ℚ)-r) ≤ gap.p ∧
        gap.p ≤ tri ((R:ℚ)-r)+(g:ℚ)*((q:ℚ)-r))
    (hD : S = tri R + D) (hval : 0 < smallValue R q K G D) :
    0 < pairTest R q K j P S gs := by
  have hk2 : (2:ℚ) ≤ K := by exact_mod_cast hK
  have hKR : (K:ℚ) < R := by exact_mod_cast (lt_of_le_of_lt hKq hqR)
  have hJ : 0 < j := by linarith [Nat.cast_nonneg (α := ℚ) G]
  have ht : j+(K:ℚ) = (R:ℚ)+1+G := by linarith
  have hT := zero_min (S-j) P ((K:ℚ)-1) (j+K-1) _ _ (by linarith) (by linarith) hPl hPu
  have hsum : ((List.range G).map (fun g => smallGapBound R q K g S j)).sum ≤
      (gs.map (gapCorrection S j)).sum := by
    rw [hlen, List.range_eq_range']
    apply range_sum_bound
    intro n a ha
    obtain ⟨r, hlo, hhi, hr, hy, hl, hu⟩ := hh n a ha
    have hrK : K ≤ r := by split at hlo <;> omega
    have hrpos : (1:ℚ) < r := by exact_mod_cast (show 1 < r by omega)
    have h := corr_min S j a.p r ((R:ℚ)+1+n) _ _ hrpos (by linarith [Nat.cast_nonneg (α := ℚ) n]) hl hu
    change smallGapBound R q K (0+n) S j ≤ _
    rw [Nat.zero_add]
    refine (smallGapBound_le R q K n r S j hlo hhi).trans ?_
    simpa only [smallGapAt, ← hy, ← hr] using h
  rw [ht] at hT
  dsimp only [smallValue] at hval
  rw [← hj, ← hD] at hval
  unfold pairTest deleteThreshold
  rw [sub_pos, lt_div_iff₀ hJ, ht]
  linarith only [hval,hT,hsum]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks
