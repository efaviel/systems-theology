import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.Budget
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.ChargeBound
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapPolynomial
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapEven
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ascent
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.RawSlope

/-!
# Single-bit ascent for a large range of non-pineapple codes

Let R be the number of ones, q the count after the first zero gap, and
D the sum of all one positions less the packed sum R(R+1)/2. The median
comparison is positive whenever R ≥ 66, R ≤ 3q and 4D² > R³.
The last hypothesis is used only in the scalar budget calculation.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 5000000

theorem trials_verified : TrialBounds := by
  intro x w c u v e hx hw hc hu hv he z hz
  rcases hz with rfl | rfl
  · exact ⟨lowerOdd x w c u v e hx hw hc hu hv he, upperOdd x w c u v e hx hw hc hu hv he⟩
  · exact ⟨lowerEven x w c u v e hx hw hc hu hv he, upperEven x w c u v e hx hw hc hu hv he⟩

theorem packed_four_fifths (R q K j P S : ℚ) (gs : List Gap)
    (ha : Admissible R q K j P S gs) (hu : R ≤ 3*q) :
    let M := (gs.map gapPos).sum
    let S₀ := tri (j+K-1) - M
    j*(3/2-K/((j+K)*(j+K-1))) + strongRate R q j * excess (R+1) (j+K) M ≤
      (R+1)/2 + zeroTerm (S₀-j) P (K-1) (j+K-1) +
      (gs.map (gapCorrection S₀ j)).sum := by
  have hge : 1 ≤ (gs.length : ℚ) := by exact_mod_cast ha.hpos
  have hk := ha.hK
  have hq : 2*(K-1) ≤ q := by rcases ha.hq with h|h <;> linarith
  have hR := ha.hR
  have hj := ha.hj
  have hj0 : 0 < j := by linarith
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hb := packed_bound (R+1) (j+K) K (strongRate R q j) gs
    (by linarith) (by linarith) (by unfold strongRate; positivity) hj.symm (by
      intro n g hn
      have h := ha.earlier n g hn
      have hy : R+1 ≤ g.h := by rw [h.height]; simp
      refine ⟨h.height,h.prev,by linarith,h.excessLow,?_⟩
      rw [add_sub_cancel_right]
      exact gap_charge_of_trials trials_verified R q K j _ g hk ha.hq h.low h.high
        hR hu hy h.before h.massLow h.massHigh h.packedLow)
  dsimp only at hb
  rw [add_sub_cancel_right, ← ha.hpref] at hb
  exact hb

theorem four_fifths_bound (R q K j P S : ℚ) (gs : List Gap)
    (ha : Admissible R q K j P S gs) (hR : 21 ≤ R) (hu : R ≤ 3*q) :
    (S-tri R)*(5*q-R-2)/(5*q*(R+1)*(R+2)) - K/((j+K)*(j+K-1)) -
      (R+q+2)/((R+1)*(R+2)) ≤ pairTest R q K j P S gs := by
  have hG : 1 ≤ (gs.length : ℚ) := by exact_mod_cast ha.hpos
  have hk := ha.hK
  have hq : 2*(K-1) ≤ q := by rcases ha.hq with h|h <;> linarith
  have hr := ha.hR
  have hj := ha.hj
  have hj0 : 0 < j := by linarith
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  let S₀ := tri (j+K-1) - (gs.map gapPos).sum
  have hp := packed_four_fifths R q K j P S gs ha hu
  dsimp only at hp
  have hb := gain_from_packed R q K j S₀ (S-S₀) _ _ hq0 hR0 hj0 rfl hp
  have hs := median_gain_four_fifths R q K j P S₀ (S-S₀) gs hk hq hr ha.hpos hj ha.hP
    (by
      intro n g hn
      have h := ha.earlier n g hn
      have ht : 0 < R+1-g.r-1 := by linarith [h.high]
      exact ⟨le_trans (by unfold tri; positivity) h.massLow, by linarith [h.low],
        h.high, h.height⟩) (sub_nonneg.mpr ha.hvol) hR
  rw [show S₀+(S-S₀) = S by ring] at hs hb
  exact hb.trans hs

theorem median_of_budget (R q S : ℚ) (hR : 21 ≤ R) (hu : R ≤ 3*q)
    (hb : ∀ K : ℚ, 2*K-q = 1 ∨ 2*K-q = 2 →
      5*q*(K+R+q+2) < (S-tri R)*(5*q-R-2)) :
    UniversalAt R q S := by
  intro K j P gs ha
  have hG : 1 ≤ (gs.length : ℚ) := by exact_mod_cast ha.hpos
  apply lt_of_lt_of_le _ (four_fifths_bound R q K j P S gs ha hR hu)
  exact positive_from_budget R q K j S (by linarith) (by linarith)
    (by linarith [ha.hK]) (by linarith [ha.hj]) (hb K ha.hq)

theorem large_median (R q S : ℚ) (hR : 66 ≤ R) (hu : R ≤ 3*q)
    (hd : 0 ≤ S-tri R) (he : R^3 < 4*(S-tri R)^2) :
    UniversalAt R q S := by
  intro K j P gs ha
  refine median_of_budget R q S (by linarith) hu ?_ K j P gs ha
  intro k hk
  exact budget_large R q k (S-tri R) hR hu ha.hR (by rcases hk with h|h <;> linarith) hd he

/-- One of the first-gap insertion and the median deletion strictly
improves the graph Kemeny constant throughout this parameter range. -/
theorem large_median_single_bit_ascent (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true) :
    let c := code a (false :: tail)
    let R := (a : ℚ) + tail.count true
    let S := ((onePositionsFrom 1 c.tail).sum : ℚ)
    66 ≤ R → R ≤ 3*(tail.count true : ℚ) → 0 ≤ S-tri R → R^3 < 4*(S-tri R)^2 →
      ∃ i : ℕ, 1 ≤ i ∧ i+1 < c.length ∧
        graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  intro c R S hR hu hd he
  exact universalAt_ascent a tail ha hl hq
    (large_median R (tail.count true) S hR hu hd he)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
