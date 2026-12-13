import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianScalar

/-!
# Finite median test when exactly one zero precedes the chosen deletion

The first zero fixes the prefix mass and rank. At each admissible (R,q)
the kernel checks the paired comparison at the least permitted excess.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 14000000
set_option maxRecDepth 65536

private def singleTest (R q : ℕ) : Bool :=
  decide (3*q < R) || decide (0 < medSingle R q (medRank q) (medCut R))

private def singleRow (R : ℕ) : Bool :=
  (List.range R).all (singleTest R)

private def singleBlock (lo len : ℕ) : Bool :=
  ((List.range len).map (lo+·)).all singleRow

private theorem of_single_block (lo len : ℕ) (ht : singleBlock lo len = true)
    (R q : ℕ) (hl : lo ≤ R) (hu : R < lo+len) (hq : R ≤ 3*q) (hr : q < R) :
    0 < medSingle R q (medRank q) (medCut R) := by
  have hmem : R ∈ (List.range len).map (lo+·) :=
    List.mem_map.mpr ⟨R-lo,List.mem_range.mpr (by omega),by omega⟩
  have hrow := List.all_eq_true.mp ht R hmem
  have h := List.all_eq_true.mp hrow q (List.mem_range.mpr hr)
  simpa only [singleTest,decide_eq_false (not_lt.mpr hq),Bool.false_or,decide_eq_true_eq] using h

private theorem block₁ : singleBlock 10 6 = true := by decide +kernel

private theorem block₂ : singleBlock 16 10 = true := by decide +kernel
private theorem block₃ : singleBlock 26 10 = true := by decide +kernel
private theorem block₄ : singleBlock 36 10 = true := by decide +kernel
private theorem block₅ : singleBlock 46 10 = true := by decide +kernel
private theorem block₆ : singleBlock 56 10 = true := by decide +kernel

theorem single_verified : SingleChecks := by
  intro R q hl hu hq hqr
  rcases lt_or_ge R 16 with h | h
  · exact of_single_block 10 6 block₁ R q hl h hq hqr
  rcases lt_or_ge R 26 with h₂ | h₂
  · exact of_single_block 16 10 block₂ R q h h₂ hq hqr
  rcases lt_or_ge R 36 with h₃ | h₃
  · exact of_single_block 26 10 block₃ R q h₂ h₃ hq hqr
  rcases lt_or_ge R 46 with h₄ | h₄
  · exact of_single_block 36 10 block₄ R q h₃ h₄ hq hqr
  rcases lt_or_ge R 56 with h₅ | h₅
  · exact of_single_block 46 10 block₅ R q h₄ h₅ hq hqr
  exact of_single_block 56 10 block₆ R q h₅ (by omega) hq hqr

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
