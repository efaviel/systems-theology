import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.SmallCut
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Median

/-!
# Scalar lower bound for the small orders

Each earlier zero contributes the smaller endpoint correction at a given
rank. Taking the minimum over the admissible ranks bounds its contribution.
The sum is concave in the excess because each endpoint correction is affine.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

def smallRank (R q : ℕ) : ℕ :=
  let row := match R with
    | 5 => [2, 2, 2]
    | 6 => [2, 2, 2, 3]
    | 7 => [2, 2, 3, 3, 3]
    | 8 => [2, 2, 3, 3, 3, 3]
    | 9 => [2, 2, 3, 3, 3, 3, 4]
    | _ => []
  row[q - 2]?.getD 0

def smallMaxD (R : ℕ) : ℕ :=
  (if 8 ≤ R then R*(R+1) else R*(R+2))-1-R*(R+1)/2

def rankMinimum (f : ℕ → ℚ) (lo : ℕ) : ℕ → ℚ
  | 0 => f lo
  | n+1 => min (rankMinimum f lo n) (f (lo+n+1))

private theorem rankMinimum_le (f : ℕ → ℚ) (lo n r : ℕ) (hl : lo ≤ r) (hu : r ≤ lo+n) :
    rankMinimum f lo n ≤ f r := by
  induction n with
  | zero =>
    have he : r = lo := by omega
    simp [he,rankMinimum]
  | succ n ih =>
    by_cases h : r ≤ lo+n
    · exact (min_le_left _ _).trans (ih h)
    · have he : r = lo+n+1 := by omega
      rw [he]
      exact min_le_right _ _

def smallGapAt (R q g r : ℕ) (S j : ℚ) : ℚ :=
  let p := tri ((R : ℚ)-r)
  let y := (R : ℚ)+1+g
  min (gapCorrection S j ⟨p, r, y⟩)
    (gapCorrection S j ⟨p+(g : ℚ)*((q : ℚ)-r), r, y⟩)

def smallGapBound (R q K g : ℕ) (S j : ℚ) : ℚ :=
  let lo := if g = 0 then q else K
  rankMinimum (fun r => smallGapAt R q g r S j) lo (q-lo)

theorem smallGapBound_le (R q K g r : ℕ) (S j : ℚ)
    (hl : (if g=0 then q else K) ≤ r) (hu : r ≤ q) :
    smallGapBound R q K g S j ≤ smallGapAt R q g r S j := by
  dsimp only [smallGapBound]
  exact rankMinimum_le _ _ _ _ hl (by omega)

def smallValue (R q K G : ℕ) (D : ℚ) : ℚ :=
  let Q := (R : ℚ)+1
  let H := Q+G
  let j := H-K
  let S := tri R+D
  let Plo := tri ((R : ℚ)-K)+((q : ℚ)-K)
  let Phi := tri ((R : ℚ)-K)+(G : ℚ)*((q : ℚ)-K)
  Q/2 - j*firstThreshold R q S +
    min (zeroTerm (S-j) Plo ((K : ℚ)-1) (H-1)) (zeroTerm (S-j) Phi ((K : ℚ)-1) (H-1)) +
    ((List.range G).map (fun g => smallGapBound R q K g S j)).sum

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
