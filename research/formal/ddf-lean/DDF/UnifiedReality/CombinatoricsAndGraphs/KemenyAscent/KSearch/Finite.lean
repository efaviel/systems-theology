import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Preserving
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongAscent

/-!
# Reduction to three finite ranges

The long initial run needs a separate computation only below the cutoff
and with excess below qR. The interface for a finite rank calculation
uses natural numbers throughout, including the excess.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

set_option maxHeartbeats 2500000

def LongHeadBelow (cutoff : ℕ) : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let q := tail.count true
    let R := a + q
    let D := ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri R
    10 ≤ R → R < cutoff → 3 * q ≤ R → 0 ≤ D → (R : ℚ) ^ 3 < 4 * D ^ 2 →
      D < (q : ℚ) * R →
      ∃ h : ℕ, 2 * h ≤ q - 2 ∧ PairAt a tail h

def RanksFrom (cutoff : ℕ) : Prop :=
  ∀ (R q S : ℚ), (cutoff : ℚ) ≤ R → 2 ≤ q → 3 * q ≤ R →
    0 ≤ S - tri R → R ^ 3 < 4 * (S - tri R) ^ 2 →
      ∃ h : ℕ, 2 * (h : ℚ) ≤ q - 2 ∧ UniversalRank R q (q - h) S

theorem ranks_from_900 : RanksFrom 900 := by
  intro R q S hR
  exact long_head_rank R q S (by exact_mod_cast hR)

theorem pair_of_rank (a : ℕ) (tail : List Bool) (h : ℕ)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : h + 2 ≤ tail.count true)
    (hu : UniversalRank (a + tail.count true : ℕ) (tail.count true) ((tail.count true : ℚ) - h)
      (onePositionsFrom 1 (gapCode a tail).tail).sum) :
    PairAt a tail h := by
  obtain ⟨xs, ys, he, hm⟩ := split_ones tail h (by omega)
  subst tail
  have hcount : (xs ++ true :: ys).count true = xs.count true + ys.count true + 1 := by
    simp [add_assoc]
  rw [hcount] at hq
  have hy : 1 ≤ ys.count true := by omega
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hlast : ys.getLast? = some true := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne] at hl
  have hshape := segment_rank_shape a xs ys ha hy
  change UniversalRank _ _ _ (onePositionsFrom 1 (code a (segment false true xs ys)).tail).sum at hu
  rw [Nat.cast_add, hcount, segment_sum] at hu
  rw [show ((xs.count true + ys.count true + 1 : ℕ) : ℚ) - h =
    (ys.count true : ℚ) + 1 by rw [hm]; push_cast; ring] at hu
  exact ⟨xs, ys, rfl, hm, hlast, hu _ _ _ hshape⟩

theorem long_head_coverage (cutoff : ℕ) (bounded : LongHeadBelow cutoff)
    (unbounded : RanksFrom cutoff) : LongHeadCoverage := by
  intro a tail ha hl hq q R D hR hqr hd he
  let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
  have hq' : 2 ≤ (q : ℚ) := by exact_mod_cast hq
  have hqr' : 3 * (q : ℚ) ≤ (R : ℚ) := by exact_mod_cast hqr
  by_cases hh : (q : ℚ) * R ≤ D
  · refine ⟨0, by omega, pair_of_rank a tail 0 ha hl hq ?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact first_rank R q S (by exact_mod_cast (show 9 ≤ R by omega)) hq' hqr' hh
  by_cases hc : R < cutoff
  · exact bounded a tail ha hl hq hR hc hqr hd he (lt_of_not_ge hh)
  have hc' : (cutoff : ℚ) ≤ R := by exact_mod_cast (le_of_not_gt hc)
  obtain ⟨h, hk, hu⟩ := unbounded R q S hc' hq' hqr' hd he
  have hb : 2 * h + 2 ≤ q := by exact_mod_cast (show 2 * (h : ℚ) + 2 ≤ q by linarith)
  exact ⟨h, by omega, pair_of_rank a tail h ha hl (by omega) hu⟩

theorem natural_excess (R S : ℕ) (hd : 0 ≤ (S : ℚ) - tri R) :
    ∃ d : ℕ, (d : ℚ) = (S : ℚ) - tri R := by
  have ht : ((List.range' 1 R).sum : ℚ) = tri R := by
    rw [consecutive_sum, Nat.cast_one, tri]
    ring
  have hle : (List.range' 1 R).sum ≤ S := by
    exact_mod_cast (show ((List.range' 1 R).sum : ℚ) ≤ S by rw [ht]; linarith)
  exact ⟨S - (List.range' 1 R).sum, by rw [Nat.cast_sub hle, ht]⟩

/-- A uniform rank at each ordinary finite triple. -/
def FiniteRanks (cutoff : ℕ) (exceptional : ℕ → ℕ → Prop) : Prop :=
  ∀ (R q d : ℕ), 10 ≤ R → R < cutoff → 2 ≤ q → 3 * q ≤ R → ¬ exceptional R q →
    R ^ 3 < 4 * d ^ 2 → d < q * R →
      ∃ h : ℕ, 2 * h ≤ q - 2 ∧ UniversalRank R q ((q : ℚ) - h) (tri R + d)

/-- The remaining finite pairs may select a rank using the actual prefix. -/
def ExceptionalPairs (cutoff : ℕ) (exceptional : ℕ → ℕ → Prop) : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let q := tail.count true
    let R := a + q
    let D := ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri R
    10 ≤ R → R < cutoff → 3 * q ≤ R → exceptional R q → 0 ≤ D → (R : ℚ) ^ 3 < 4 * D ^ 2 →
      D < (q : ℚ) * R →
      ∃ h : ℕ, 2 * h ≤ q - 2 ∧ PairAt a tail h

theorem finite_long_head (cutoff : ℕ) (exceptional : ℕ → ℕ → Prop)
    (ranks : FiniteRanks cutoff exceptional) (special : ExceptionalPairs cutoff exceptional) :
    LongHeadBelow cutoff := by
  intro a tail ha hl hq q R D hR hc hqr hd he hu
  by_cases hx : exceptional R q
  · exact special a tail ha hl hq hR hc hqr hx hd he hu
  obtain ⟨d, hd'⟩ := natural_excess R (onePositionsFrom 1 (gapCode a tail).tail).sum hd
  change (d : ℚ) = D at hd'
  rw [← hd'] at he hu
  obtain ⟨h, hk, hp⟩ := ranks R q d hR hc hq hqr hx (by exact_mod_cast he) (by exact_mod_cast hu)
  have hs : tri R + d = ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) := by
    rw [hd']
    dsimp only [D]
    ring
  rw [hs] at hp
  exact ⟨h, hk, pair_of_rank a tail h ha hl (by omega) hp⟩

theorem finite_preserving_ascent (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadBelow 900) (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) :=
  all_orders_preserving_ascent small med (long_head_coverage 900 long ranks_from_900)
    c hn hv h01 hnp

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
