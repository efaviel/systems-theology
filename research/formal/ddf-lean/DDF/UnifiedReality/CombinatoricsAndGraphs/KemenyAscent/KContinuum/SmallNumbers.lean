import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallValues

/-!
# Kernel checks at the two endpoint excesses

For the tabulated rank of each (R,q), G preceding gaps account for at
least q+K(G-1) excess. The upper bound comes from the first-gap volume
test. Only nonempty intervals require evaluation.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 35000000
set_option maxRecDepth 65536

def smallLowD (R q G : ℕ) : ℕ :=
  max (smallCut R q) (q + smallRank R q * (G-1))

private def testG (R q g : ℕ) : Bool :=
  let G := g+1
  let K := smallRank R q
  let lo := smallLowD R q G
  let hi := smallMaxD R
  decide (hi < lo) ||
    (decide (0 < smallValue R q K G lo) && decide (0 < smallValue R q K G hi))

private def runG (R q : ℕ) : Bool :=
  (List.range (1+(smallMaxD R-q)/smallRank R q)).all (testG R q)

def smallTestQ (R : ℕ) : Bool :=
  ((List.range (R-2)).map (2+·)).all (runG R)

private theorem rank_ok : ∀ (R : Fin 10) (q : Fin 9), 5 ≤ R.val → 2 ≤ q.val →
    q.val < R.val → 2 ≤ smallRank R.val q.val ∧ smallRank R.val q.val ≤ q.val := by decide +kernel

theorem smallRank_bounds (R q : ℕ) (h5 : 5 ≤ R) (h9 : R ≤ 9) (h2 : 2 ≤ q) (hq : q < R) :
    2 ≤ smallRank R q ∧ smallRank R q ≤ q :=
  rank_ok ⟨R, by omega⟩ ⟨q, by omega⟩ h5 h2 hq

theorem smallValue_endpoints (R q G : ℕ) (hpass : smallTestQ R = true) (h5 : 5 ≤ R) (h9 : R ≤ 9) (h2 : 2 ≤ q) (hq : q < R)
    (hG : 1 ≤ G) (hfeas : smallLowD R q G ≤ smallMaxD R) :
    0 < smallValue R q (smallRank R q) G (smallLowD R q G) ∧
      0 < smallValue R q (smallRank R q) G (smallMaxD R) := by
  have hm : q ∈ (List.range (R-2)).map (2+·) :=
    List.mem_map.mpr ⟨q-2,List.mem_range.mpr (by omega),by omega⟩
  have hp := List.all_eq_true.mp hpass q hm
  have hk : 0 < smallRank R q := lt_of_lt_of_le (by decide : 0 < 2) (smallRank_bounds R q h5 h9 h2 hq).1
  have hd : smallRank R q * (G-1) ≤ smallMaxD R - q := by
    have hl := (le_max_right (smallCut R q) (q + smallRank R q * (G-1))).trans hfeas
    omega
  have hquot : G-1 ≤ (smallMaxD R-q)/smallRank R q :=
    (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hd)
  have hcert := List.all_eq_true.mp hp (G-1) (List.mem_range.mpr (by omega))
  have hG' : G-1+1 = G := by omega
  simpa only [testG,hG',decide_eq_false (not_lt.mpr hfeas),Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] using hcert

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
