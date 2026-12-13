import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Preserve

/-!
# Small-order excess thresholds

For each R from five through nine the entries are indexed by suffix one
counts q = 2, ..., R-1. Below the listed excess a deletion suffices.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

def smallCut (R q : ℕ) : ℕ :=
  let row := match R with
    | 5 => [5, 7, 6]
    | 6 => [5, 8, 7, 9]
    | 7 => [5, 8, 12, 10, 8]
    | 8 => [5, 10, 11, 11, 9, 8]
    | 9 => [5, 14, 12, 11, 11, 9, 10]
    | _ => []
  row[q - 2]?.getD 0

def smallHeadBound (R q D : ℚ) : ℚ :=
  gapFloor (R-1) q (R*(R-1)/2+q+D) + 2*(D-q)^2/(R+2)*(1-1/q)

private theorem cut_max : ∀ (R : Fin 10) (q : Fin 9), smallCut R.val q.val ≤ 14 := by
  decide +kernel

private theorem small_rows : ∀ (R : Fin 10) (q : Fin 9) (d : Fin 14),
    5 ≤ R.val → 2 ≤ q.val → q.val < R.val → d.val < smallCut R.val q.val →
      (q.val + 1 < R.val → smallHeadBound R.val q.val d.val < 0) ∧
      (q.val + 1 = R.val →
        4*d.val^2 ≤ R.val^3 ∨ (R.val = 6 ∧ q.val = 5 ∧ d.val = 8)) := by
  decide +kernel

theorem small_low_bounds (R q d : ℕ) (hR : 5 ≤ R) (h9 : R ≤ 9) (hq : 2 ≤ q)
    (hr : q < R) (hd : d < smallCut R q) :
    (q + 1 < R → smallHeadBound R q d < 0) ∧
      (q + 1 = R → 4*d^2 ≤ R^3 ∨ (R = 6 ∧ q = 5 ∧ d = 8)) := by
  have hm := cut_max ⟨R, by omega⟩ ⟨q, by omega⟩
  change smallCut R q ≤ 14 at hm
  exact small_rows ⟨R, by omega⟩ ⟨q, by omega⟩ ⟨d, by omega⟩ hR hq hr hd

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
