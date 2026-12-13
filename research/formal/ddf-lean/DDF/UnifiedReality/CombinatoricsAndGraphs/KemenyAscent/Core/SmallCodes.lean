import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.SmallTransfer
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.SmallBudget
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.SmallShape
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.SmallHead
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Assembly

/-!
# The five remaining small ranks

A list with the chosen number of later ones splits at the selected deletion
position. Its actual prefix masses satisfy the endpoint bounds. Both flips
in the resulting comparison preserve the second and final bits.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions

def HighCells : Prop :=
  ∀ R q G d : ℕ, 5 ≤ R → R ≤ 9 → 2 ≤ q → q < R →
    DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.smallCut R q ≤ d → d ≤ smallMaxD R → 1 ≤ G →
    q+smallRank R q*(G-1) ≤ d → 0 < smallValue R q (smallRank R q) G d

theorem small_actual_positive (verified : HighCells) (R q K G d : ℕ) (j P S : ℚ)
    (gs : List Gap) (shape : SmallShape R q K G j P S gs)
    (h5 : 5 ≤ R) (h9 : R ≤ 9) (h2 : 2 ≤ q) (hq : q < R)
    (hK : K = smallRank R q) (hlo : DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.smallCut R q ≤ d)
    (hhi : d ≤ smallMaxD R) (hd : (d : ℚ) = S-tri R) : 0 < pairTest R q K j P S gs := by
  subst K
  obtain ⟨hk,hkq⟩ := small_rank_bounds R q h5 h9 h2 hq
  have hu : q+smallRank R q*(G-1) ≤ d := by
    exact_mod_cast (show (q:ℚ)+(smallRank R q:ℚ)*((G-1:ℕ):ℚ) ≤ d by
      rw [Nat.cast_sub shape.hG, Nat.cast_one, hd]
      exact shape.hvol)
  exact small_value_transfer R q (smallRank R q) G j P S d gs hk hkq hq shape.hlen shape.hj
    shape.hPlo shape.hPhi shape.earlier (by linarith) (verified _ _ _ _ h5 h9 h2 hq hlo hhi shape.hG hu)

theorem five_nine_from_cells (verified : HighCells) : FiveNine := by
  intro a tail ha hl hq R S h5 h9 high2 high1
  set q := tail.count true with hqdef
  have haR : R = a+q := rfl
  have hqR : q < R := by omega
  obtain ⟨d,hd⟩ := natural_excess R _ (nonnegative_excess a tail)
  change (d : ℚ) = S-tri R at hd
  have hu := discrete_budget R (onePositionsFrom 1 (gapCode a tail).tail).sum d h5 h9 hd high2 high1
  by_cases low : d < DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.smallCut R q
  · apply DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.small_head_ascent a tail ha hl hq h5 h9
    rw [← hd]
    exact_mod_cast low
  let K := smallRank R q
  obtain ⟨hk,hkq⟩ := small_rank_bounds R q h5 h9 hq hqR
  change 2 ≤ K at hk
  change K ≤ q at hkq
  obtain ⟨xs,ys,ht,hc⟩ := split_ones tail (q-K) (by rw [← hqdef]; omega)
  have hcount : q = xs.count true + ys.count true + 1 := by
    rw [hqdef,ht]
    simp [add_assoc]
  have hy : 1 ≤ ys.count true := by omega
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hlast : ys.getLast? = some true := by
    rwa [ht,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_cons_of_ne_nil hne] at hl
  have hk' : ys.count true+1 = K := by omega
  have hq' : xs.count true+K = q := by omega
  let x := a+1
  let j := x+1+xs.length
  let p := prefixSumFrom 1 (List.replicate a true)
  let v := p+prefixSumFrom (x+1) xs
  let s : ℚ := (v : ℚ)+j+prefixSumFrom (j+1) ys
  let gs := before x p (ys.count true) xs
  have hvol : S = s := by
    change ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) = _
    rw [ht]
    exact segment_sum a xs ys
  have shape := small_segment_shape a xs ys ha hy
  change SmallShape (a + (xs.count true + (ys.count true + 1)))
    (xs.count true + (ys.count true + 1)) (ys.count true+1) gs.length j v s gs at shape
  rw [hk',hq',←haR] at shape
  have pos := small_actual_positive verified R q K gs.length d j v s gs shape h5 h9 hq hqR rfl
    (by omega) hu (hvol ▸ hd)
  apply preserving_of_pair a (q-K) tail ha
  refine ⟨xs,ys,ht,hc,hlast,?_⟩
  change 0 < pairTest ((a:ℚ)+(xs.count true + ys.count true + 1 : ℕ))
    (xs.count true + ys.count true + 1 : ℕ) ((ys.count true:ℚ)+1) j v s gs
  rw [← hcount,← show (R:ℚ) = (a:ℚ)+q by exact_mod_cast haR,
      ← show (K:ℚ) = (ys.count true:ℚ)+1 by exact_mod_cast hk'.symm]
  exact pos

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks
