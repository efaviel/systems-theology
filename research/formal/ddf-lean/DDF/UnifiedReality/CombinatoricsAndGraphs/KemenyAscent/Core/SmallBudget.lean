import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallValues
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Finite

/-! Natural-number budgets used in the finite rank certificate. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

theorem small_rank_bounds (R q : ℕ) (h5 : 5 ≤ R) (h9 : R ≤ 9) (h2 : 2 ≤ q) (hr : q < R) :
    2 ≤ smallRank R q ∧ smallRank R q ≤ q := by
  interval_cases R <;> interval_cases q <;> decide +kernel

theorem discrete_budget (R S d : ℕ) (h5 : 5 ≤ R) (h9 : R ≤ 9)
    (hd : (d : ℚ) = (S : ℚ) - tri R)
    (hs : (S : ℚ) < (R : ℚ) * (R + (2 : ℚ)))
    (hu : 8 ≤ R → (S : ℚ) < (R : ℚ) * (R + (1 : ℚ))) : d ≤ smallMaxD R := by
  have ht : ((R*(R+1)/2 : ℕ) : ℚ) = tri R := by
    interval_cases R <;> norm_num [tri]
  have he : d + R*(R+1)/2 = S := by
    exact_mod_cast (show (d : ℚ) + ((R*(R+1)/2 : ℕ) : ℚ) = (S : ℚ) by rw [ht]; linarith)
  unfold smallMaxD
  split
  · rename_i h
    have h' : S < R*(R+1) := by exact_mod_cast hu h
    omega
  · have h' : S < R*(R+2) := by exact_mod_cast hs
    omega

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks
